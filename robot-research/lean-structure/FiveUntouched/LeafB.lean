import FiveUntouched.Words0
import FiveUntouched.Words1
import FiveUntouched.Words2
import FiveUntouched.Words3
import FiveUntouched.Words4
import FiveUntouched.ProofA

/-!
# One further pair: what a leaf of the tree of boxes proves (math-model 024d)
-/

namespace FiveUntouched
namespace Chk

/-! ### The written-out words -/

def WL (ch : ℕ) : List (List (List Wd)) :=
  match ch with
  | 0 => wl0
  | 1 => wl1
  | 2 => wl2
  | 3 => wl3
  | _ => wl4

/-- An item: order `o`, place `side`, cap. -/
abbrev It := Fin 3 × Fin 2 × ℕ

def okI (ch : ℕ) (half : Bool) (i : It) : Bool :=
  Nat.ble 4 i.2.2 && Nat.ble i.2.2 7 && (Nat.beq i.2.1.val 0 || decide (gof ch = i.1 + 1)) && (!half || !(Nat.beq i.1.val 2))

def WB (ch : ℕ) (i : It) : List Wd := ((WL ch).getD (i.2.2 - 4) []).getD (bif Nat.beq i.2.1.val 0 then i.1.val else 3) []

theorem mkW_get (ch : ℕ) (c0 : Fin 3) : ∀ (o : Fin 3) (s : Fin 2) (cap : ℕ), 4 ≤ cap → cap ≤ 7 → s = 0 ∨ o = c0 →
    ((mkW ch c0).getD (cap - 4) []).getD (bif Nat.beq s.val 0 then o.val else 3) [] = allWords (DC ch s o) (GC ch o) four cap := by
  intro o s cap h4 h7 h
  have key : ∀ cap, cap = 4 ∨ cap = 5 ∨ cap = 6 ∨ cap = 7 →
      ((mkW ch c0).getD (cap - 4) []).getD (bif Nat.beq s.val 0 then o.val else 3) [] = allWords (DC ch s o) (GC ch o) four cap := by
    intro cap hc
    by_cases hs : s = 0
    · subst hs
      have : o = 0 ∨ o = 1 ∨ o = 2 := (by decide : ∀ o : Fin 3, o = 0 ∨ o = 1 ∨ o = 2) o
      rcases hc with rfl | rfl | rfl | rfl <;> rcases this with rfl | rfl | rfl <;> rfl
    · have ho := h.resolve_left hs
      have hs1 : s = 1 := (by decide : ∀ s : Fin 2, s ≠ 0 → s = 1) s hs
      subst hs1; subst ho
      rcases hc with rfl | rfl | rfl | rfl <;> rfl
  exact key cap (by omega)

theorem WB_eq {ch : ℕ} (hch : ch < 5) {half : Bool} {i : It} (h : okI ch half i = true) :
    WB ch i = allWords (DC ch i.2.1 i.1) (GC ch i.1) four i.2.2 := by
  unfold okI at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h4, h7⟩, h1⟩, -⟩ := h
  have h1 : i.2.1 = 0 ∨ gof ch = i.1 + 1 := h1.imp (fun h => Fin.ext (Nat.eq_of_beq_eq_true h)) id
  have hc : ∀ (g o : Fin 3), g = o + 1 → o = g - 1 := by decide
  unfold WB WL
  interval_cases ch
  · show (wl0.getD _ _).getD _ _ = _; rw [wl0_eq]; exact mkW_get 0 2 _ _ _ h4 h7 (h1.imp id (hc _ _))
  · show (wl1.getD _ _).getD _ _ = _; rw [wl1_eq]; exact mkW_get 1 0 _ _ _ h4 h7 (h1.imp id (hc _ _))
  · show (wl2.getD _ _).getD _ _ = _; rw [wl2_eq]; exact mkW_get 2 1 _ _ _ h4 h7 (h1.imp id (hc _ _))
  · show (wl3.getD _ _).getD _ _ = _; rw [wl3_eq]; exact mkW_get 3 1 _ _ _ h4 h7 (h1.imp id (hc _ _))
  · show (wl4.getD _ _).getD _ _ = _; rw [wl4_eq]; exact mkW_get 4 1 _ _ _ h4 h7 (h1.imp id (hc _ _))

/-! ### Leaves -/

def hlB (half : Bool) (o : Fin 3) (l : Fin 4) : Bool := half && (!(Nat.beq l.val 3) && Nat.beq (idx o l).val 0)
def rhB (half : Bool) : List (Fin 4) := bif half then [2, 3] else [2, 3, 0, 1]

def VB (ch : ℕ) (half : Bool) (b : List I) (i : It) : List (List ℕ) :=
  vecs (possB b (!half)) unitB (hlB half i.1) (rhB half) four i.2.2 (WB ch i)
def VX (ch : ℕ) (half : Bool) (b : List I) (i : It) : List XV :=
  vecsX (possB b (!half)) unitB (hlB half i.1) (rhB half) four i.2.2 (WB ch i)

def exK (ch : ℕ) (i : It) (e : Fin 4) : ℕ := (par (e + shift i.1 (gof ch) i.2.1)).val
def keys3 (i : It) (e : Fin 4) : List ℕ := three.map fun l => 2 * (idx i.1 l).val + (par (turns e l)).val
def keysB (ch : ℕ) (i : It) (e : Fin 4) : List ℕ := four.map fun l =>
  if l = 3 then 6 + exK ch i e else 2 * (idx i.1 l).val + (par (turns e l)).val

def leafB (ch : ℕ) (half : Bool) (b : List I) (its : List It) : Bool :=
  its.all (fun i => okI ch half i && (VB ch half b i).all fun v => Nat.ble (9 - i.2.2) (tot v)) &&
    jn 9 (its.flatMap fun i => [(keysB ch i 0, VB ch half b i), (keysB ch i 1, VB ch half b i)]) [0, 0, 0, 0, 0, 0, 2, 2]

def cs : List (Mono × ℕ) → ℕ
  | [] => 0
  | p :: U => Nat.add p.2 (cs U)
def wt (U : List (Mono × ℕ)) : ℕ := mx 2 (cs U)
def mrg (poss : Mono → Bool) (new U : List (Mono × ℕ)) : List (Mono × ℕ) :=
  (new.filter fun p => U.all fun q => !poss (mul p.1 (inv q.1)) && !poss (mul p.1 q.1)) ++ U

def jx (T : ℕ) (poss : Mono → Bool) : List (List ℕ × ℕ × List XV) → List ℕ → List (Mono × ℕ) → List (Mono × ℕ) → Bool
  | [], a, X, Y => Nat.ble (T + 1) (Nat.add (tot a) (Nat.add (wt X) (wt Y)))
  | (ks, s, V) :: r, a, X, Y => bif Nat.ble (T + 1) (Nat.add (tot a) (Nat.add (wt X) (wt Y))) then true else
      V.all fun v => bif Nat.beq s 0 then jx T poss r (updL ks v.1 a) (mrg poss v.2 X) Y else jx T poss r (updL ks v.1 a) X (mrg poss v.2 Y)

def leafX (ch : ℕ) (half : Bool) (b : List I) (its : List It) : Bool :=
  its.all (fun i => okI ch half i && (VX ch half b i).all fun v => Nat.ble (9 - i.2.2) (Nat.add (tot v.1) (wt v.2))) &&
    jx 9 (possB b (!half)) (its.flatMap fun i => [(keys3 i 0, exK ch i 0, VX ch half b i), (keys3 i 1, exK ch i 1, VX ch half b i)])
      [0, 0, 0, 0, 0, 0] [] []

/-! ### Soundness of the count with further pairs -/

section
variable {poss : Mono → Bool} {f : List ℝ} (hf : Pos f) (hp : ∀ a, val f a = 1 → poss a = true)

/-- The pairs `U` are really there on a further line; each is known only up to exchanging the two directions. -/
def Ex (f : List ℝ) (M : ℝ → ℕ) (U : List (Mono × ℕ)) : Prop :=
  ∃ ys : List ℝ, List.Forall₂ (fun p y => (y = val f p.1 ∨ y = (val f p.1)⁻¹) ∧ p.2 ≤ M y) U ys ∧ ys.Nodup

theorem cs_eq (U : List (Mono × ℕ)) : cs U = (U.map Prod.snd).sum := by
  induction U with
  | nil => rfl
  | cons p U ih => show p.2 + cs U = _; rw [ih]; simp

theorem wt_le {M : ℝ → ℕ} {N : ℕ} (hN : ∀ Z : Finset ℝ, ∑ X ∈ Z, M X ≤ N) (h2 : 2 ≤ N) {U : List (Mono × ℕ)} (h : Ex f M U) : wt U ≤ N := by
  unfold wt; rw [mx_eq, cs_eq]
  refine Nat.max_le.2 ⟨h2, ?_⟩
  obtain ⟨ys, h1, h3⟩ := h
  refine le_trans ?_ (hN ys.toFinset)
  rw [List.sum_toFinset _ h3]
  clear h3
  induction h1 with
  | nil => simp
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; exact add_le_add a.2 ih

include hf hp

theorem mrg_ex {M M' : ℝ → ℕ} {new U : List (Mono × ℕ)} (hU : Ex f M U) (h1 : (new.map fun p => val f p.1).Nodup)
    (h2 : ∀ p ∈ new, p.2 ≤ M' (val f p.1)) (h3 : (∀ X, M' X = M X) ∨ ∀ X, M' X = M X⁻¹) : Ex f M (mrg poss new U) := by
  obtain ⟨ys, k1, k2⟩ := hU
  obtain ⟨j, j1, j2, j3⟩ : ∃ j : ℝ → ℝ, Function.Injective j ∧ (∀ X, j X = X ∨ j X = X⁻¹) ∧ ∀ X, M' X = M (j X) := by
    rcases h3 with h3 | h3
    · exact ⟨id, Function.injective_id, fun X => Or.inl rfl, h3⟩
    · exact ⟨fun X => X⁻¹, inv_injective, fun X => Or.inr rfl, h3⟩
  unfold mrg
  set nw := new.filter fun p => U.all fun q => !poss (mul p.1 (inv q.1)) && !poss (mul p.1 q.1) with hnw
  refine ⟨nw.map (fun p => j (val f p.1)) ++ ys, List.rel_append ?_ k1, ?_⟩
  · rw [List.forall₂_map_right_iff, List.forall₂_same]
    intro p hp
    exact ⟨j2 _, by rw [← j3]; exact h2 p (List.mem_filter.1 hp).1⟩
  · rw [List.nodup_append]
    refine ⟨?_, k2, ?_⟩
    · have : (nw.map fun p => val f p.1).Nodup := h1.sublist (List.Sublist.map _ List.filter_sublist)
      have := this.map j1
      rwa [List.map_map] at this
    · intro a ha b hb hab
      subst hab
      obtain ⟨p, hpn, rfl⟩ := List.mem_map.1 ha
      have hall := (List.mem_filter.1 hpn).2
      rw [List.all_eq_true] at hall
      -- the partner of `b` in `U`
      have : ∀ {U : List (Mono × ℕ)} {ys : List ℝ}, List.Forall₂ (fun p y => (y = val f p.1 ∨ y = (val f p.1)⁻¹) ∧ p.2 ≤ M y) U ys →
          ∀ y ∈ ys, ∃ q ∈ U, y = val f q.1 ∨ y = (val f q.1)⁻¹ := by
        intro U ys h
        induction h with
        | nil => intro y hy; simp at hy
        | cons a _ ih =>
          intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact ⟨_, List.mem_cons_self .., a.1⟩
          · obtain ⟨q, hq, h⟩ := ih y hy; exact ⟨q, List.mem_cons_of_mem _ hq, h⟩
      obtain ⟨q, hq, hy⟩ := this k1 _ hb
      have hn := hall q hq
      rw [Bool.and_eq_true] at hn
      have q0 := (val_pos hf q.1).ne'
      have r1 : val f p.1 = val f q.1 → False := fun h => by
        rw [hp _ (by rw [val_mul hf, val_inv, h, mul_inv_cancel₀ q0])] at hn; simp at hn
      have r2 : val f p.1 = (val f q.1)⁻¹ → False := fun h => by
        rw [hp (mul p.1 q.1) (by rw [val_mul hf, h, inv_mul_cancel₀ q0])] at hn; simp at hn
      rcases j2 (val f p.1) with e | e <;> rw [e] at hy <;> rcases hy with hy | hy
      · exact r1 hy
      · exact r2 hy
      · exact r2 (by rw [← hy, inv_inv])
      · exact r1 (inv_injective hy)

theorem jx_sound {T : ℕ} {n : ℕ → ℕ} {M : Fin 2 → ℝ → ℕ} {N3 : Fin 2 → ℕ} (hM : ∀ s (Z : Finset ℝ), ∑ X ∈ Z, M s X ≤ N3 s)
    (h2 : ∀ s, 2 ≤ N3 s) : ∀ {todo : List (List ℕ × ℕ × List XV)} {a : List ℕ} {X Y : List (Mono × ℕ)}, jx T poss todo a X Y = true →
    DomN n a → Ex f (M 0) X → Ex f (M 1) Y →
    (∀ p ∈ todo, ∃ v ∈ p.2.2, List.Forall₂ (fun v k => v ≤ n k) v.1 p.1 ∧ (v.2.map fun p => val f p.1).Nodup ∧
      ∃ (s : Fin 2) (M' : ℝ → ℕ), s.val = p.2.1 ∧ (∀ q ∈ v.2, q.2 ≤ M' (val f q.1)) ∧ ((∀ X, M' X = M s X) ∨ ∀ X, M' X = M s X⁻¹)) →
    T + 1 ≤ ∑ k ∈ Finset.range a.length, n k + ∑ s, N3 s := by
  have fin : ∀ {a : List ℕ} {X Y : List (Mono × ℕ)}, Nat.ble (T + 1) (Nat.add (tot a) (Nat.add (wt X) (wt Y))) = true →
      DomN n a → Ex f (M 0) X → Ex f (M 1) Y → T + 1 ≤ ∑ k ∈ Finset.range a.length, n k + ∑ s, N3 s := by
    intro a X Y h ha hX hY
    rw [Nat.ble_eq] at h
    have a1 := domN_tot ha
    have a2 := wt_le (hM 0) (h2 0) hX
    have a3 := wt_le (hM 1) (h2 1) hY
    rw [Fin.sum_univ_two]
    change T + 1 ≤ tot a + (wt X + wt Y) at h
    omega
  intro todo
  induction todo with
  | nil => intro a X Y h ha hX hY _; exact fin h ha hX hY
  | cons p r ih =>
    obtain ⟨ks, s0, V⟩ := p
    intro a X Y h ha hX hY hp'
    simp only [jx, Bool.cond_eq_ite] at h
    split_ifs at h with h1 h0
    · exact fin h1 ha hX hY
    · obtain ⟨v, hv, k1, k2, s, M', k3, k4, k5⟩ := hp' _ (List.mem_cons_self ..)
      have hr := fun q hq => hp' q (List.mem_cons_of_mem _ hq)
      have s0' : s = 0 := Fin.ext (k3.trans (Nat.eq_of_beq_eq_true h0))
      subst s0'
      have := ih (List.all_eq_true.1 h v hv) (updL_dom ha k1) (mrg_ex hf hp hX k2 k4 k5) hY hr
      rwa [updL_len] at this
    · obtain ⟨v, hv, k1, k2, s, M', k3, k4, k5⟩ := hp' _ (List.mem_cons_self ..)
      have hr := fun q hq => hp' q (List.mem_cons_of_mem _ hq)
      have s1 : s = 1 := by
        refine (by decide : ∀ s : Fin 2, s ≠ 0 → s = 1) s ?_
        rintro rfl
        have : s0 = 0 := k3.symm
        rw [this] at h0; exact h0 (by decide)
      subst s1
      have := ih (List.all_eq_true.1 h v hv) (updL_dom ha k1) hX (mrg_ex hf hp hY k2 k4 k5) hr
      rwa [updL_len] at this
end

/-! ### The data and the leaves -/

/-- Everything `CheckB` assumes, for the gap `g`. -/
structure Hyp (c : Fin 3 → ℝ) (g : Fin 3) (x : ℝ) (N : Fin 3 → Fin 2 → ℕ) (N3 : Fin 2 → ℕ) (M : Fin 2 → ℝ → ℕ) : Prop where
  hc : Heights c
  x1 : x < 1
  h2 : ∀ s, 2 ≤ N3 s
  hM : ∀ s (Z : Finset ℝ), ∑ X ∈ Z, M s X ≤ N3 s
  h : ∀ (o : Fin 3) (e : Fin 2) (side : Fin 2), (c 0 = 1 / 2 → o ≠ 2) →
      ∃ m, Lines c N o e m ∧
        ((∀ X, m 3 X = M (par (e.castLE (by norm_num) + shift o g side)) X) ∨
          ∀ X, m 3 X = M (par (e.castLE (by norm_num) + shift o g side)) X⁻¹) ∧
        Words (c 0 = 1 / 2) True (FiveUntouched.hn c o) (dc c g x side o) m
  le : (∑ i, ∑ s, N i s) + ∑ s, N3 s ≤ 9

/-- Numbers of free rays by letter. -/
def nB (N : Fin 3 → Fin 2 → ℕ) (N3 : Fin 2 → ℕ) (ch : ℕ) (i : It) (e : Fin 4) (l : Fin 4) : ℕ :=
  if l = 3 then N3 (par (e + shift i.1 (gof ch) i.2.1)) else N (idx i.1 l) (par (turns e l))

theorem splitB (N : Fin 3 → Fin 2 → ℕ) (N3 : Fin 2 → ℕ) (ch : ℕ) (i : It) :
    (four.map (nB N N3 ch i 0)).sum + (four.map (nB N N3 ch i 1)).sum = (∑ i, ∑ s, N i s) + ∑ s, N3 s := by
  have h := split_sum N i.1
  have h3 : ∀ s : Fin 4, N3 (par (0 + s)) + N3 (par (1 + s)) = ∑ s, N3 s := by
    intro s
    rw [Fin.sum_univ_two]
    have : (par (0 + s) = 0 ∧ par (1 + s) = 1) ∨ (par (0 + s) = 1 ∧ par (1 + s) = 0) := by revert s; decide
    rcases this with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    exact Nat.add_comm _ _
  have h3 := h3 (shift i.1 (gof ch) i.2.1)
  rw [← h, ← h3]
  show (N _ _ + (N _ _ + (N _ _ + (N3 _ + 0)))) + (N _ _ + (N _ _ + (N _ _ + (N3 _ + 0)))) =
    (N _ _ + (N _ _ + (N _ _ + 0))) + (N _ _ + (N _ _ + (N _ _ + 0))) + (N3 _ + N3 _)
  ring

section
variable {c : Fin 3 → ℝ} {ch : ℕ} {x : ℝ} {N : Fin 3 → Fin 2 → ℕ} {N3 : Fin 2 → ℕ} {M : Fin 2 → ℝ → ℕ}
  (H : Hyp c (gof ch) x N N3 M) (hch : ch < 5) {half : Bool} (hh : half = true ↔ c 0 = 1 / 2)
  {y z : ℝ} (y0 : 0 < y) (z0 : 0 < z) (ht : (tx (· * ·) ch y z).1 = c 2 / c 1) (hx : (tx (· * ·) ch y z).2 = x)
  {b : List I} (hb : Bd (fR ch (c 1 / c 0) y z) b)
include H hch hh y0 z0 ht hx hb

theorem fR_form : ∃ x1 x2 : ℝ, ∃ f, fR ch (c 1 / c 0) y z = (c 1 / c 0) :: x1 :: x2 :: (1 + c 2 / c 1) :: f := by
  rw [← ht]; unfold fR tx; interval_cases ch <;> exact ⟨_, _, _, rfl⟩

theorem poss_ok (a : Mono) (ha : val (fR ch (c 1 / c 0) y z) a = 1) : possB b (!half) a = true := by
  have hf := (chart_ok H.hc hch y0 z0 H.x1 ht hx).1
  obtain ⟨x1, x2, f, e⟩ := fR_form H hch hh y0 z0 ht hx hb
  rw [e] at hf hb ha
  refine possB_sound hf hb (fun h hp => ?_) a ha
  have := hh.2 ((half_prod H.hc).1 hp); rw [this] at h; simp at h

theorem itemB {i : It} (hi : okI ch half i = true) (e : Fin 2) : ∃ m : Fin 4 → ℝ → ℕ,
    (∀ l ∈ four, ∀ Z : Finset ℝ, ∑ X ∈ Z, m l X ≤ nB N N3 ch i (e.castLE (by norm_num)) l) ∧
    ((∀ X, m 3 X = M (par (e.castLE (by norm_num) + shift i.1 (gof ch) i.2.1)) X) ∨
          ∀ X, m 3 X = M (par (e.castLE (by norm_num) + shift i.1 (gof ch) i.2.1)) X⁻¹) ∧
    ((four.map (nB N N3 ch i (e.castLE (by norm_num)))).sum ≤ i.2.2 →
      ∀ O ∈ prep (possB b (!half)) unitB (hlB half i.1) (rhB half) (WB ch i), ∃ w ∈ O, OK (fR ch (c 1 / c 0) y z) m w) := by
  obtain ⟨hf, hG, hD⟩ := chart_ok H.hc hch y0 z0 H.x1 ht hx
  have ho : c 0 = 1 / 2 → i.1 ≠ 2 := by
    intro h2 h
    unfold okI at hi
    rw [hh.2 h2, h] at hi
    simp at hi
  obtain ⟨m, m1, m2, m3⟩ := H.h i.1 e i.2.1 ho
  have hbd : ∀ l ∈ four, ∀ Z : Finset ℝ, ∑ X ∈ Z, m l X ≤ nB N N3 ch i (e.castLE (by norm_num)) l := by
    intro l _ Z
    unfold nB
    split_ifs with h
    · subst h
      rcases m2 with m2 | m2
      · simp only [m2]; exact H.hM _ Z
      · simp only [m2]
        rw [← Finset.sum_image (s := Z) (g := fun X => X⁻¹) (f := fun X => M _ X) (fun a _ b _ h => inv_injective h)]
        exact H.hM _ _
    · exact m1.bound l h Z
  refine ⟨m, hbd, m2, fun hcap => ?_⟩
  rw [WB_eq hch hi]
  refine prep_sound hf (poss_ok H hch hh y0 z0 ht hx hb) (m := m) (g := FiveUntouched.hn c i.1) (D' := dc c (gof ch) x i.2.1 i.1) ?_ ?_
    (fun l _ => hG i.1 l) (fun a _ b' _ _ => hD i.2.1 i.1 a b') (by unfold four; decide) hbd (by unfold four; decide) hcap ?_
  · intro l a hl ha
    simp only [hlB, Bool.and_eq_true] at hl
    obtain ⟨x1, x2, f, e⟩ := fR_form H hch hh y0 z0 ht hx hb
    rw [e] at hf ⊢
    exact unitB_sound hf ((half_prod H.hc).2 (hh.1 hl.1)) a ha
  · intro l hl
    simp only [hlB, Bool.and_eq_true, Bool.not_eq_true'] at hl
    refine m1.half (hh.1 hl.1) l (fun h => ?_) (Fin.ext (Nat.eq_of_beq_eq_true hl.2.2))
    rw [h] at hl; simp at hl
  · intro ρ hρ
    obtain ⟨a, z, σ, L, k1, k2, k3, k4⟩ := m3 ρ fun h5 => by
      rw [hh.2 h5] at hρ; simpa [rhB] using hρ
    exact ⟨a, z, σ, L, fun l _ => (by unfold four; decide : ∀ l : Fin 4, l ∈ four) l, k2, k3, k4⟩

/-- Both orientations are within the cap if every result needs `9 - cap`. -/
theorem capB {i : It} (hi : okI ch half i = true)
    (hmin : ∀ e : Fin 2, (four.map (nB N N3 ch i (e.castLE (by norm_num)))).sum ≤ i.2.2 →
      9 - i.2.2 ≤ (four.map (nB N N3 ch i (e.castLE (by norm_num)))).sum) (e : Fin 2) :
    (four.map (nB N N3 ch i (e.castLE (by norm_num)))).sum ≤ i.2.2 := by
  have hs := splitB N N3 ch i
  have hle := H.le
  have hi4 : 4 ≤ i.2.2 := by
    unfold okI at hi; simp only [Bool.and_eq_true, Nat.ble_eq] at hi; exact hi.1.1.1
  have h0 := hmin 0; have h1 := hmin 1
  change (four.map (nB N N3 ch i 0)).sum ≤ _ → _ ≤ (four.map (nB N N3 ch i 0)).sum at h0
  change (four.map (nB N N3 ch i 1)).sum ≤ _ → _ ≤ (four.map (nB N N3 ch i 1)).sum at h1
  fin_cases e
  · show (four.map (nB N N3 ch i 0)).sum ≤ _; omega
  · show (four.map (nB N N3 ch i 1)).sum ≤ _; omega

omit H hch hh y0 z0 ht hx hb in
/-- Numbers of free rays by line. -/
theorem lines_fn (N : Fin 3 → Fin 2 → ℕ) (N3 : Fin 2 → ℕ) : ∃ n : ℕ → ℕ, (∀ (i : Fin 3) (s : Fin 2), n (2 * i.val + s.val) = N i s) ∧
    (∀ s : Fin 2, n (6 + s.val) = N3 s) ∧ ∑ k ∈ Finset.range 6, n k = ∑ i, ∑ s, N i s ∧
    ∑ k ∈ Finset.range 8, n k = (∑ i, ∑ s, N i s) + ∑ s, N3 s := by
  let n : ℕ → ℕ := fun k => if k < 6 then N ⟨k / 2 % 3, Nat.mod_lt _ (by norm_num)⟩ ⟨k % 2, Nat.mod_lt _ (by norm_num)⟩
    else N3 ⟨k % 2, Nat.mod_lt _ (by norm_num)⟩
  have h1 : ∀ (i : Fin 3) (s : Fin 2), n (2 * i.val + s.val) = N i s := by
    intro i s
    show (if _ then _ else _) = _
    rw [ite_eq_left (by omega)]
    congr 1
    · apply Fin.ext; show (2 * i.val + s.val) / 2 % 3 = i.val; omega
    · apply Fin.ext; show (2 * i.val + s.val) % 2 = s.val; omega
  have h2 : ∀ s : Fin 2, n (6 + s.val) = N3 s := by
    intro s
    show (if _ then _ else _) = _
    rw [ite_eq_right (by omega)]
    congr 1
    apply Fin.ext; show (6 + s.val) % 2 = s.val; omega
  have h6 : ∑ k ∈ Finset.range 6, n k = ∑ i, ∑ s, N i s := by
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [← h1 0 0, ← h1 0 1, ← h1 1 0, ← h1 1 1, ← h1 2 0, ← h1 2 1]
    show n 0 + n 1 + n 2 + n 3 + n 4 + n 5 = n 0 + n 1 + (n 2 + n 3) + (n 4 + n 5); ring
  refine ⟨n, h1, h2, h6, ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ, h6, Fin.sum_univ_two, ← h2 0, ← h2 1]
  exact Nat.add_assoc _ _ _

theorem leafB_sound {its : List It} (hl : leafB ch half b its = true) : False := by
  have hf := (chart_ok H.hc hch y0 z0 H.x1 ht hx).1
  have hp := poss_ok H hch hh y0 z0 ht hx hb
  unfold leafB at hl
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.ble_eq] at hl
  obtain ⟨h1, h2⟩ := hl
  have key : ∀ i ∈ its, ∀ e : Fin 2, (four.map (nB N N3 ch i (e.castLE (by norm_num)))).sum ≤ i.2.2 →
      ∃ v ∈ VB ch half b i, Dom (nB N N3 ch i (e.castLE (by norm_num))) four v := by
    intro i hi e hcap
    obtain ⟨m, m1, -, m3⟩ := itemB H hch hh y0 z0 ht hx hb (h1 i hi).1 e
    exact vecs_sound hf hp (m := m) m1 (fun _ => H.h2 _) hcap (m3 hcap)
  have key2 : ∀ i ∈ its, ∀ e : Fin 2, ∃ v ∈ VB ch half b i, Dom (nB N N3 ch i (e.castLE (by norm_num))) four v := by
    intro i hi e
    refine key i hi e (capB H hch hh y0 z0 ht hx hb (h1 i hi).1 (fun e he => ?_) e)
    obtain ⟨v, hv, hd⟩ := key i hi e he
    exact ((h1 i hi).2 v hv).trans (dom_tot hd)
  obtain ⟨n, n1, n2, -, n8⟩ := lines_fn N N3
  have keys : ∀ (i : It) (e : Fin 4) (v : List ℕ), Dom (nB N N3 ch i e) four v → List.Forall₂ (fun v k => v ≤ n k) v (keysB ch i e) := by
    intro i e v h
    unfold keysB
    rw [List.forall₂_map_right_iff]
    refine List.Forall₂.imp (fun a l h => ?_) h
    unfold nB at h
    split_ifs at h ⊢ with h3
    · unfold exK; rw [n2]; exact h
    · rw [n1]; exact h
  have := jn_sound (n := n) h2 (by
    refine ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, ?_, ?_, trivial⟩
    · show 2 ≤ n (6 + (0 : Fin 2).val); rw [n2]; exact H.h2 0
    · show 2 ≤ n (6 + (1 : Fin 2).val); rw [n2]; exact H.h2 1) (by
    intro p hp
    obtain ⟨i, hi, hp⟩ := List.mem_flatMap.1 hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · obtain ⟨v, hv, hd⟩ := key2 i hi 0; exact ⟨v, hv, keys i 0 v hd⟩
    · obtain ⟨v, hv, hd⟩ := key2 i hi 1; exact ⟨v, hv, keys i 1 v hd⟩)
  have hle := H.le
  change 9 + 1 ≤ ∑ k ∈ Finset.range 8, n k at this
  rw [n8] at this
  omega

theorem leafX_sound {its : List It} (hl : leafX ch half b its = true) : False := by
  have hf := (chart_ok H.hc hch y0 z0 H.x1 ht hx).1
  have hp := poss_ok H hch hh y0 z0 ht hx hb
  unfold leafX at hl
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.ble_eq] at hl
  obtain ⟨h1, h2⟩ := hl
  have key : ∀ i ∈ its, ∀ e : Fin 2, (four.map (nB N N3 ch i (e.castLE (by norm_num)))).sum ≤ i.2.2 →
      ∃ v ∈ VX ch half b i, ∃ m : Fin 4 → ℝ → ℕ, OKX (fR ch (c 1 / c 0) y z) m (nB N N3 ch i (e.castLE (by norm_num))) v ∧
        (∀ Z : Finset ℝ, ∑ X ∈ Z, m 3 X ≤ nB N N3 ch i (e.castLE (by norm_num)) 3) ∧
        ((∀ X, m 3 X = M (par (e.castLE (by norm_num) + shift i.1 (gof ch) i.2.1)) X) ∨
          ∀ X, m 3 X = M (par (e.castLE (by norm_num) + shift i.1 (gof ch) i.2.1)) X⁻¹) := by
    intro i hi e hcap
    obtain ⟨m, m1, m2, m3⟩ := itemB H hch hh y0 z0 ht hx hb (h1 i hi).1 e
    obtain ⟨v, hv, h⟩ := vecsX_sound hf hp (m := m) rfl m1 (fun _ => H.h2 _) hcap (m3 hcap)
    exact ⟨v, hv, m, h, m1 3 (by unfold four; decide), m2⟩
  have key2 : ∀ i ∈ its, ∀ e : Fin 2, (four.map (nB N N3 ch i (e.castLE (by norm_num)))).sum ≤ i.2.2 := by
    intro i hi e
    refine capB H hch hh y0 z0 ht hx hb (h1 i hi).1 (fun e he => ?_) e
    obtain ⟨v, hv, m, ⟨d1, d2, d3⟩, m1, -⟩ := key i hi e he
    refine ((h1 i hi).2 v hv).trans ?_
    have a1 := dom_tot d1
    have a2 : wt v.2 ≤ nB N N3 ch i (e.castLE (by norm_num)) 3 :=
      wt_le (f := fR ch (c 1 / c 0) y z) (M := m 3) m1 (H.h2 _) ⟨v.2.map fun p => val (fR ch (c 1 / c 0) y z) p.1, by
        rw [List.forall₂_map_right_iff, List.forall₂_same]; exact fun p hp => ⟨Or.inl rfl, d3 p hp⟩, d2⟩
    show tot v.1 + wt v.2 ≤ _
    simp only [four, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at a1 ⊢
    omega
  obtain ⟨n, n1, n2, n6, -⟩ := lines_fn N N3
  have keys : ∀ (i : It) (e : Fin 4) (v : List ℕ), Dom (nB N N3 ch i e) [0, 1, 2] v → List.Forall₂ (fun v k => v ≤ n k) v (keys3 i e) := by
    intro i e v h
    match v, h with
    | [a, b, c], .cons h0 (.cons h1 (.cons h2 .nil)) =>
      exact .cons (by rw [n1]; exact h0) (.cons (by rw [n1]; exact h1) (.cons (by rw [n1]; exact h2) .nil))
  have := jx_sound hf hp (n := n) H.hM H.h2 h2 ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, trivial⟩
    ⟨[], .nil, List.nodup_nil⟩ ⟨[], .nil, List.nodup_nil⟩ (by
    intro p hp
    obtain ⟨i, hi, hp⟩ := List.mem_flatMap.1 hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · obtain ⟨v, hv, m, ⟨d1, d2, d3⟩, -, m2⟩ := key i hi 0 (key2 i hi 0)
      exact ⟨v, hv, keys i 0 v.1 d1, d2, _, m 3, rfl, d3, m2⟩
    · obtain ⟨v, hv, m, ⟨d1, d2, d3⟩, -, m2⟩ := key i hi 1 (key2 i hi 1)
      exact ⟨v, hv, keys i 1 v.1 d1, d2, _, m 3, rfl, d3, m2⟩)
  have hle := H.le
  change 9 + 1 ≤ ∑ k ∈ Finset.range 6, n k + _ at this
  rw [n6] at this
  omega
end

/-! ### Trees -/

inductive TB where
  | l (its : List It)
  | x (its : List It)
  | s (k : ℕ) (a b : TB)

def md (i : I) : ℕ := Nat.div (Nat.add i.1 i.2) 2

/-- `r = 1/(1+t)`. -/
def rH (ch : ℕ) (y z : I) : I :=
  let t := (tx iml ch y z).1
  (Nat.div 1152921504606846976 (Nat.add 1073741824 t.2), Nat.succ (Nat.div 1152921504606846976 (Nat.add 1073741824 t.1)))

def runB (ch : ℕ) (half : Bool) : TB → I → I → I → Bool
  | .l its, r, y, z => leafB ch half (bI ch (bif half then rH ch y z else r) y z) its
  | .x its, r, y, z => leafX ch half (bI ch (bif half then rH ch y z else r) y z) its
  | .s k a b, r, y, z =>
      bif Nat.beq k 0 then runB ch half a (r.1, md r) y z && runB ch half b (md r, r.2) y z
      else bif Nat.beq k 1 then runB ch half a r (y.1, md y) z && runB ch half b r (md y, y.2) z
      else runB ch half a r y (z.1, md z) && runB ch half b r y (md z, z.2)

/-- No numbers in this box. -/
def Dead (ch : ℕ) (half : Bool) (r y z : I) : Prop :=
  ∀ (c : Fin 3 → ℝ) (x : ℝ) (N : Fin 3 → Fin 2 → ℕ) (N3 : Fin 2 → ℕ) (M : Fin 2 → ℝ → ℕ) (y' z' : ℝ),
    Hyp c (gof ch) x N N3 M → (half = true ↔ c 0 = 1 / 2) → 0 < y' → 0 < z' → y' ≤ 1 → z' ≤ 1 →
    (tx (· * ·) ch y' z').1 = c 2 / c 1 → (tx (· * ·) ch y' z').2 = x →
    (half = false → RI (c 1 / c 0) r) → RI y' y → RI z' z → False

theorem RI_mid {a : ℝ} {i : I} (h : RI a i) (k : ℕ) : RI a (i.1, k) ∨ RI a (k, i.2) := by
  obtain ⟨h0, h1, h2⟩ := h
  rcases le_total (a * S) k with h | h
  · exact Or.inl ⟨h0, h1, h⟩
  · exact Or.inr ⟨h0, h, h2⟩

theorem dead_r {ch : ℕ} {half : Bool} {r y z : I} (k : ℕ) (h1 : Dead ch half (r.1, k) y z) (h2 : Dead ch half (k, r.2) y z) :
    Dead ch half r y z := by
  intro c x N N3 M y' z' H hh a1 a2 a3 a4 a5 a6 a7 a8 a9
  cases half with
  | true => exact h1 c x N N3 M y' z' H hh a1 a2 a3 a4 a5 a6 (fun h => by simp at h) a8 a9
  | false =>
    rcases RI_mid (a7 rfl) k with h | h
    · exact h1 c x N N3 M y' z' H hh a1 a2 a3 a4 a5 a6 (fun _ => h) a8 a9
    · exact h2 c x N N3 M y' z' H hh a1 a2 a3 a4 a5 a6 (fun _ => h) a8 a9

theorem dead_y {ch : ℕ} {half : Bool} {r y z : I} (k : ℕ) (h1 : Dead ch half r (y.1, k) z) (h2 : Dead ch half r (k, y.2) z) :
    Dead ch half r y z := by
  intro c x N N3 M y' z' H hh a1 a2 a3 a4 a5 a6 a7 a8 a9
  rcases RI_mid a8 k with h | h
  · exact h1 c x N N3 M y' z' H hh a1 a2 a3 a4 a5 a6 a7 h a9
  · exact h2 c x N N3 M y' z' H hh a1 a2 a3 a4 a5 a6 a7 h a9

theorem dead_z {ch : ℕ} {half : Bool} {r y z : I} (k : ℕ) (h1 : Dead ch half r y (z.1, k)) (h2 : Dead ch half r y (k, z.2)) :
    Dead ch half r y z := by
  intro c x N N3 M y' z' H hh a1 a2 a3 a4 a5 a6 a7 a8 a9
  rcases RI_mid a9 k with h | h
  · exact h1 c x N N3 M y' z' H hh a1 a2 a3 a4 a5 a6 a7 a8 h
  · exact h2 c x N N3 M y' z' H hh a1 a2 a3 a4 a5 a6 a7 a8 h

theorem box_ok {ch : ℕ} (hch : ch < 5) {half : Bool} {r y z : I} {c : Fin 3 → ℝ} (hc : Heights c) (hh : half = true ↔ c 0 = 1 / 2)
    {y' z' : ℝ} (y0 : 0 < y') (z0 : 0 < z') (y1 : y' ≤ 1) (z1 : z' ≤ 1) (ht : (tx (· * ·) ch y' z').1 = c 2 / c 1)
    (hr : half = false → RI (c 1 / c 0) r) (hy : RI y' y) (hz : RI z' z) :
    Bd (fR ch (c 1 / c 0) y' z') (bI ch (bif half then rH ch y z else r) y z) := by
  refine bd_chart ?_ hy hz y1 z1
  cases half with
  | false => exact hr rfl
  | true =>
    have h0 := hc.pos 0; have h1 := hc.pos 1; have h2 := hc.pos 2
    have e : c 1 / c 0 = (1 + c 2 / c 1)⁻¹ := eq_inv_of_mul_eq_one_left ((half_prod hc).2 (hh.1 rfl))
    refine ⟨by positivity, ?_⟩
    rw [e]
    have hT : RI (c 2 / c 1) (tx iml ch y z).1 := by
      rw [← ht]; unfold tx
      interval_cases ch
      · exact hy
      · exact hy
      · exact hy
      · exact RI_ml hz (RI_ml hz hy)
      · exact RI_ml hy (RI_ml hz hz)
    exact B_inv (by positivity) (Nat.add_pos_left (by decide) _) (B_add B_one hT.2)

/-- **Soundness of the kernel computation.** -/
theorem runB_sound {ch : ℕ} (hch : ch < 5) {half : Bool} : ∀ (t : TB) {r y z : I}, runB ch half t r y z = true → Dead ch half r y z := by
  intro t
  induction t with
  | l its =>
    intro r y z h c x N N3 M y' z' H hh a1 a2 a3 a4 a5 a6 a7 a8 a9
    exact leafB_sound H hch hh a1 a2 a5 a6 (box_ok hch H.hc hh a1 a2 a3 a4 a5 a7 a8 a9) h
  | x its =>
    intro r y z h c x N N3 M y' z' H hh a1 a2 a3 a4 a5 a6 a7 a8 a9
    exact leafX_sound H hch hh a1 a2 a5 a6 (box_ok hch H.hc hh a1 a2 a3 a4 a5 a7 a8 a9) h
  | s k a b iha ihb =>
    intro r y z h
    simp only [runB, Bool.cond_eq_ite] at h
    split_ifs at h <;> rw [Bool.and_eq_true] at h
    · exact dead_r _ (iha h.1) (ihb h.2)
    · exact dead_y _ (iha h.1) (ihb h.2)
    · exact dead_z _ (iha h.1) (ihb h.2)

end Chk
end FiveUntouched
