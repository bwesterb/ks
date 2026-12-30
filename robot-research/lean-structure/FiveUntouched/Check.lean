import FiveUntouched.Numbers

/-!
# A checker for the statements about numbers: words, choices, costs

Everything the kernel computes is about natural numbers and lists.  A monomial in fixed positive factors is a
pair of lists of exponents (above, below the bar).
-/

open Classical

namespace FiveUntouched
namespace Chk

abbrev Mono := List ℕ × List ℕ
abbrev Step := Fin 4 × Mono × ℕ

/-- First entry and rest (written with recursors, which the kernel evaluates faster). -/
def hd (a : List ℕ) : ℕ := List.rec 0 (fun x _ _ => x) a
def tl (a : List ℕ) : List ℕ := List.rec [] (fun _ r _ => r) a
def add (a : List ℕ) : List ℕ → List ℕ :=
  List.rec (fun b => b) (fun x _ ih b => Nat.add x (hd b) :: ih (tl b)) a
def sub : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a, [] => a
  | x :: a, y :: b => (x - y) :: sub a b
def mul (a b : Mono) : Mono := (add a.1 b.1, add a.2 b.2)
def inv (a : Mono) : Mono := (a.2, a.1)
/-- Cancel common factors. -/
def red (a : Mono) : Mono := (sub a.1 a.2, sub a.2 a.1)

def pv : List ℝ → List ℕ → ℝ
  | x :: f, n :: a => x ^ n * pv f a
  | _, _ => 1
/-- Value of a monomial. -/
noncomputable def val (f : List ℝ) (a : Mono) : ℝ := pv f a.1 / pv f a.2

def Pos (f : List ℝ) : Prop := ∀ x ∈ f, 0 < x

theorem pv_nil (f : List ℝ) : pv f [] = 1 := by cases f <;> rfl

theorem pv_pos {f : List ℝ} (h : Pos f) (a : List ℕ) : 0 < pv f a := by
  induction f generalizing a with
  | nil => simp [pv]
  | cons x f ih =>
    cases a with
    | nil => simp [pv]
    | cons n a => exact mul_pos (pow_pos (h x (by simp)) n) (ih (fun y hy => h y (by simp [hy])) a)

theorem pv_add (f : List ℝ) (a b : List ℕ) : pv f (add a b) = pv f a * pv f b := by
  induction f generalizing a b with
  | nil => simp [pv]
  | cons x f ih =>
    cases a with
    | nil => show pv _ b = pv _ [] * pv _ b; simp [pv]
    | cons n a =>
      show x ^ (n + hd b) * pv f (add a (tl b)) = _
      rw [ih]
      cases b with
      | nil => show x ^ (n + 0) * (pv f a * pv f []) = _; rw [pv_nil]; simp [pv]
      | cons k b => show x ^ (n + k) * (pv f a * pv f b) = x ^ n * pv f a * (x ^ k * pv f b); rw [pow_add]; ring

theorem pv_sub (f : List ℝ) (a b : List ℕ) : pv f a * pv f (sub b a) = pv f b * pv f (sub a b) := by
  induction f generalizing a b with
  | nil => simp [pv]
  | cons x f ih =>
    cases a with
    | nil => cases b <;> simp [sub, pv]
    | cons n a =>
      cases b with
      | nil => simp [sub, pv]
      | cons k b =>
        simp only [sub, pv]
        have h1 : x ^ n * x ^ (k - n) = x ^ k * x ^ (n - k) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        calc _ = (x ^ n * x ^ (k - n)) * (pv f a * pv f (sub b a)) := by ring
          _ = _ := by rw [h1, ih]; ring

section
variable {f : List ℝ} (h : Pos f)
theorem val_mul (_h : Pos f) (a b : Mono) : val f (mul a b) = val f a * val f b := by
  unfold val mul; rw [pv_add, pv_add]; exact mul_div_mul_comm _ _ _ _
include h
theorem val_pos (a : Mono) : 0 < val f a := div_pos (pv_pos h _) (pv_pos h _)
theorem val_red (a : Mono) : val f (red a) = val f a := by
  unfold val red
  rw [div_eq_div_iff (pv_pos h _).ne' (pv_pos h _).ne', mul_comm, pv_sub, mul_comm]
end
theorem val_inv (f : List ℝ) (a : Mono) : val f (inv a) = (val f a)⁻¹ := by unfold val inv; rw [inv_div]

/-! ### Words -/

def chp (a b : Fin 4) : Bool := (a == 0 && b == 2) || (a == 2 && b == 0)
theorem chp_iff : ∀ a b, chp a b = true ↔ Cheap a b := by unfold Cheap; decide

variable (D : Fin 4 → Fin 4 → Mono) (G : Fin 4 → Mono) (ls : List (Fin 4))

/-- All words with at least one more letter, of cost at most `b`. -/
def more (z : Fin 4) : ℕ → ℕ → Bool → Fin 4 → Mono → List (List Step × Mono)
  | 0, _, _, _, _ => []
  | k + 1, b, f, a, X => ls.flatMap fun l =>
      if a == l then [] else
        let Y := red (mul X (D a l))
        let c := if f && chp a l then 1 else 2
        let c' := if (f && chp a l) || chp l z then 1 else 2
        (if l == z then [] else if c' ≤ b then [([(l, Y, c')], red (mul (mul Y (D l z)) (G z)))] else []) ++
          (if c ≤ b then (more z k (b - c) false l Y).map (fun w => ((l, Y, c) :: w.1, w.2)) else [])

def words (cap : ℕ) (a z : Fin 4) : List (List Step × Mono) :=
  (if a == z then [] else [([], red (mul (mul (G a) (D a z)) (G z)))]) ++ more D G ls z cap cap true a (G a)

/-- Cost of a letter. -/
noncomputable def cst (z : Fin 4) (f : Bool) (a l : Fin 4) (L : List (Fin 4)) : ℕ :=
  if (f = true ∧ Cheap a l) ∨ (L = [] ∧ Cheap l z) then 1 else 2

noncomputable def cost (z : Fin 4) : Bool → Fin 4 → List (Fin 4) → ℕ
  | _, _, [] => 0
  | f, a, l :: L => cst z f a l L + cost z false l L

/-- The pairs met by a run. -/
noncomputable def sts (D : Fin 4 → Fin 4 → ℝ) (σ : Bool) : ℝ → Fin 4 → List (Fin 4) → List (Fin 4 × ℝ)
  | _, _, [] => []
  | X, a, l :: L => (l, sg σ (X * D a l)) :: sts D σ (X * D a l) l L

theorem sg_inj {σ : Bool} {x y : ℝ} (h : sg σ x = sg σ y) : x = y := by
  cases σ
  · exact inv_injective h
  · exact h

section shorten
variable {g : Fin 4 → ℝ} {D : Fin 4 → Fin 4 → ℝ} {m : Fin 4 → ℝ → ℕ} {σ : Bool} {z : Fin 4}

theorem run_tail : ∀ (L : List (Fin 4)) (X : ℝ) (a l : Fin 4) (Y : ℝ), Run g D m σ z X a false L →
    (l, sg σ Y) ∈ sts D σ X a L → ∃ L', L'.length < L.length ∧ Run g D m σ z Y l false L' ∧
      cst z false l l L' ≤ m l (sg σ Y) ∧ (∀ p ∈ sts D σ Y l L', p ∈ sts D σ X a L) := by
  intro L
  induction L with
  | nil => intro X a l Y _ h; simp [sts] at h
  | cons k L ih =>
    rintro X a l Y ⟨h1, h2, h3⟩ h
    simp only [sts, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, h⟩ | h
    · have := sg_inj h; subst this
      refine ⟨L, by simp, h3, ?_, fun p hp => by simp [sts, hp]⟩
      unfold cst
      simpa using h2
    · obtain ⟨L', e1, e2, e3, e4⟩ := ih _ _ _ _ h3 h
      exact ⟨L', by simp; omega, e2, e3, fun p hp => by simp [sts, e4 p hp]⟩

theorem cst_le {f : Bool} {a l : Fin 4} {L L' : List (Fin 4)} (h : L = [] → L' = []) : cst z f a l L' ≤ cst z f a l L := by
  unfold cst
  split_ifs with h1 h2 <;> first | omega | (exfalso; tauto)

theorem cst_false {f : Bool} {a l : Fin 4} {L : List (Fin 4)} : cst z f a l L ≤ cst z false l l L := by
  unfold cst
  by_cases h : L = [] ∧ Cheap l z
  · rw [ite_eq_left (Or.inr h), ite_eq_left (Or.inr h)]
  · rw [ite_eq_right (c := (false = true ∧ Cheap l l) ∨ _) (by simp only [Bool.false_eq_true, false_and, false_or]; exact h)]
    split_ifs <;> omega

/-- A run that meets a pair twice can be shortened. -/
theorem shorten : ∀ (n : ℕ) (L : List (Fin 4)) (X : ℝ) (a : Fin 4) (f : Bool), L.length ≤ n → Run g D m σ z X a f L →
    ∃ L', L'.length ≤ L.length ∧ Run g D m σ z X a f L' ∧ (sts D σ X a L').Nodup ∧
      ∀ p ∈ sts D σ X a L', p ∈ sts D σ X a L := by
  intro n
  induction n with
  | zero =>
    intro L X a f hL h
    have : L = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; exact ⟨[], le_rfl, h, by simp [sts], by simp⟩
  | succ n ih =>
    intro L X a f hL h
    cases L with
    | nil => exact ⟨[], le_rfl, h, by simp [sts], by simp⟩
    | cons l L =>
      obtain ⟨h1, h2, h3⟩ := h
      simp only [List.length_cons] at hL
      by_cases hin : (l, sg σ (X * D a l)) ∈ sts D σ (X * D a l) l L
      · obtain ⟨L', e1, e2, e3, e4⟩ := run_tail L _ _ _ _ h3 hin
        obtain ⟨L2, k1, k2, k3, k4⟩ := ih (l :: L') X a f (by simp; omega) ⟨h1, (cst_false).trans e3, e2⟩
        refine ⟨L2, by simp at k1 ⊢; omega, k2, k3, fun p hp => ?_⟩
        have := k4 p hp
        simp only [sts, List.mem_cons] at this ⊢
        exact this.imp id (e4 p)
      · obtain ⟨L2, k1, k2, k3, k4⟩ := ih L _ l false (by omega) h3
        refine ⟨l :: L2, by simp; omega, ⟨h1, le_trans (cst_le ?_) h2, k2⟩, ?_, ?_⟩
        · rintro rfl; exact List.length_eq_zero_iff.1 (by simpa using k1)
        · simp only [sts, List.nodup_cons]; exact ⟨fun h => hin (k4 _ h), k3⟩
        · intro p hp
          simp only [sts, List.mem_cons] at hp ⊢
          exact hp.imp id (k4 p)

theorem cost_le : ∀ (L : List (Fin 4)) (X : ℝ) (a : Fin 4) (f : Bool), Run g D m σ z X a f L →
    cost z f a L ≤ ((sts D σ X a L).map fun p => m p.1 p.2).sum := by
  intro L
  induction L with
  | nil => intro X a f _; simp [cost, sts]
  | cons l L ih =>
    rintro X a f ⟨-, h2, h3⟩
    simp only [cost, sts, List.map_cons, List.sum_cons]
    exact add_le_add h2 (ih _ _ _ h3)

theorem cost_bound {ls : List (Fin 4)} {n : Fin 4 → ℕ} (hb : ∀ l ∈ ls, ∀ Z : Finset ℝ, ∑ X ∈ Z, m l X ≤ n l) {L : List (Fin 4)} {X : ℝ}
    {a : Fin 4} {f : Bool} (h : Run g D m σ z X a f L) (hn : (sts D σ X a L).Nodup) (hL : ∀ l ∈ L, l ∈ ls) :
    cost z f a L ≤ ∑ l ∈ ls.toFinset, n l := by
  refine (cost_le L X a f h).trans ?_
  have mem : ∀ (L : List (Fin 4)) (X : ℝ) (a : Fin 4), ∀ p ∈ sts D σ X a L, p.1 ∈ L := by
    intro L
    induction L with
    | nil => intro X a p hp; simp [sts] at hp
    | cons l L ih =>
      intro X a p hp
      simp only [sts, List.mem_cons] at hp ⊢
      rcases hp with rfl | hp
      · exact Or.inl rfl
      · exact Or.inr (ih _ _ p hp)
  rw [← List.sum_toFinset _ hn]
  set S := (sts D σ X a L).toFinset
  calc ∑ p ∈ S, m p.1 p.2 ≤ ∑ p ∈ ls.toFinset ×ˢ S.image Prod.snd, m p.1 p.2 := by
        apply Finset.sum_le_sum_of_subset
        intro p hp
        rw [Finset.mem_product]
        exact ⟨List.mem_toFinset.2 (hL _ (mem _ _ _ p (List.mem_toFinset.1 hp))), Finset.mem_image_of_mem _ hp⟩
    _ = ∑ l ∈ ls.toFinset, ∑ X ∈ S.image Prod.snd, m l X := Finset.sum_product _ _ _
    _ ≤ _ := Finset.sum_le_sum fun l hl => hb l (List.mem_toFinset.1 hl) _
end shorten

/-! ### Completeness of the list of words -/

/-- What the numbers say about a word that is really there. -/
def True' (f : List ℝ) (m : Fin 4 → ℝ → ℕ) (σ : Bool) (w : List Step × Mono) : Prop :=
  val f w.2 = 1 ∧ ∀ s ∈ w.1, s.2.2 ≤ m s.1 (sg σ (val f s.2.1))

variable {D G ls} {f : List ℝ} (hf : Pos f) {g : Fin 4 → ℝ} {D' : Fin 4 → Fin 4 → ℝ} {m : Fin 4 → ℝ → ℕ} {σ : Bool} {z : Fin 4}
include hf

theorem more_complete (hG : g z = val f (G z)) (hz : z ∈ ls) (hD : ∀ a ∈ ls, ∀ b ∈ ls, a ≠ b → D' a b = val f (D a b)) :
    ∀ (L : List (Fin 4)) (k b : ℕ) (fl : Bool) (a : Fin 4) (X : Mono), L ≠ [] → a ∈ ls → (∀ l ∈ L, l ∈ ls) → L.length ≤ k →
      cost z fl a L ≤ b → Run g D' m σ z (val f X) a fl L → ∃ w ∈ more D G ls z k b fl a X, True' f m σ w := by
  intro L
  induction L with
  | nil => intro k b fl a X h; exact absurd rfl h
  | cons l L ih =>
    rintro k b fl a X - ha hL hk hb ⟨h1, h2, h3⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    have hl := hL l (by simp)
    have hY : val f X * D' a l = val f (red (mul X (D a l))) := by rw [val_red hf, val_mul hf, hD a ha l hl h1]
    rw [hY] at h2 h3
    simp only [cost] at hb
    simp only [more, List.mem_flatMap]
    have hal : (a == l) = false := by simpa using h1
    by_cases hL0 : L = []
    · subst hL0
      obtain ⟨k1, k2⟩ := h3
      refine ⟨([(l, red (mul X (D a l)), cst z fl a l [])], red (mul (mul (red (mul X (D a l))) (D l z)) (G z))), ⟨l, hl, ?_⟩, ?_⟩
      · have hlz : (l == z) = false := by simpa using k1
        have hc : cst z fl a l [] = if (fl && chp a l) || chp l z then 1 else 2 := by
          unfold cst; simp only [Bool.or_eq_true, Bool.and_eq_true, chp_iff, true_and]
        simp only [hal, hlz, Bool.false_eq_true, ite_false]
        rw [← hc, ite_eq_left (by omega)]
        simp
      · refine ⟨?_, ?_⟩
        · show val f (red _) = 1
          rw [val_red hf, val_mul hf, val_mul hf, ← hG, ← hD l hl z hz k1]; exact k2
        · intro s hs
          simp only [List.mem_singleton] at hs
          subst hs; exact h2
    · have hc : cst z fl a l L = if fl && chp a l then 1 else 2 := by
        unfold cst; simp only [Bool.and_eq_true, chp_iff, hL0, false_and, or_false]
      obtain ⟨w, hw, k1, k2⟩ := ih k (b - cst z fl a l L) false l _ hL0 hl (fun x hx => hL x (by simp [hx]))
        (by simp at hk; omega) (by omega) h3
      refine ⟨((l, red (mul X (D a l)), cst z fl a l L) :: w.1, w.2), ⟨l, hl, ?_⟩, k1, ?_⟩
      · simp only [hal, Bool.false_eq_true, ite_false]
        refine List.mem_append_right _ ?_
        rw [← hc, ite_eq_left (by omega)]
        exact List.mem_map.2 ⟨w, hw, rfl⟩
      · intro s hs
        rcases List.mem_cons.1 hs with rfl | hs
        · exact h2
        · exact k2 s hs

theorem words_complete {n : Fin 4 → ℕ} {cap : ℕ} (hG : ∀ l ∈ ls, l ≠ 3 → g l = val f (G l))
    (hD : ∀ a ∈ ls, ∀ b ∈ ls, a ≠ b → D' a b = val f (D a b))
    (hb : ∀ l ∈ ls, ∀ Z : Finset ℝ, ∑ X ∈ Z, m l X ≤ n l) (hcap : ∑ l ∈ ls.toFinset, n l ≤ cap)
    {a : Fin 4} (ha : a ∈ ls) (hz : z ∈ ls) (ha3 : a ≠ 3) (hz3 : z ≠ 3) {L : List (Fin 4)} (hL : ∀ l ∈ L, l ∈ ls)
    (h : Run g D' m σ z (g a) a true L) : ∃ w ∈ words D G ls cap a z, True' f m σ w := by
  obtain ⟨L', -, h1, h2, h3⟩ := shorten _ L _ a true le_rfl h
  have lt : ∀ (L : List (Fin 4)) (X : ℝ) (a : Fin 4), (sts D' σ X a L).map Prod.fst = L := by
    intro L; induction L with
    | nil => intros; rfl
    | cons l L ih => intro X a; simp only [sts, List.map_cons, ih]
  have hL' : ∀ l ∈ L', l ∈ ls := by
    intro l hl
    rw [← lt L' (g a) a] at hl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
    refine hL _ ?_
    rw [← lt L (g a) a]; exact List.mem_map_of_mem (h3 p hp)
  have hc := (cost_bound hb h1 h2 hL').trans hcap
  have hlen : ∀ (L : List (Fin 4)) (fl : Bool) (a : Fin 4), L.length ≤ cost z fl a L := by
    intro L; induction L with
    | nil => intros; simp
    | cons l L ih =>
      intro fl a
      have := ih false l
      have : 1 ≤ cst z fl a l L := by unfold cst; split_ifs <;> omega
      simp only [List.length_cons, cost]; omega
  rw [hG a ha ha3] at h1
  by_cases h0 : L' = []
  · subst h0
    obtain ⟨k1, k2⟩ := h1
    refine ⟨([], red (mul (mul (G a) (D a z)) (G z))), ?_, ?_, by simp⟩
    · have : (a == z) = false := by simpa using k1
      simp [words, this]
    · show val f (red _) = 1
      rw [val_red hf, val_mul hf, val_mul hf, ← hG z hz hz3, ← hD a ha z hz k1]; exact k2
  · obtain ⟨w, hw, h⟩ := more_complete hf (hG z hz hz3) hz hD L' cap cap true a (G a) h0 ha hL' ((hlen _ _ _).trans hc) hc h1
    exact ⟨w, List.mem_append_right _ hw, h⟩

end Chk
end FiveUntouched
