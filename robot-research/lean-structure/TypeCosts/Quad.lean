import TypeCosts.Family
import Mathlib.NumberTheory.Zsqrtd.ToReal

/-!
# Checking the examples of 057c: rays with coordinates `a + b √d`
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace TypeCosts

/-- A vector with coordinates in `ℤ[√d]`. -/
abbrev Vec (d : ℤ) := ℤ√d × ℤ√d × ℤ√d

variable {d : ℤ} {n : ℕ}

def qdot (u v : Vec d) : ℤ√d := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- The squares of the cross product are not all 0. -/
def qpar (u v : Vec d) : Prop := u.1 * v.2.1 = u.2.1 * v.1 ∧ u.1 * v.2.2 = u.2.2 * v.1 ∧ u.2.1 * v.2.2 = u.2.2 * v.2.1

instance (u v : Vec d) : Decidable (qpar u v) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The real vector. -/
noncomputable def real (h : 0 ≤ d) (v : Vec d) : E := toE (Zsqrtd.toReal h v.1, Zsqrtd.toReal h v.2.1, Zsqrtd.toReal h v.2.2)

theorem real_inner (h : 0 ≤ d) (u v : Vec d) : ⟪real h u, real h v⟫_ℝ = Zsqrtd.toReal h (qdot u v) := by
  unfold real; rw [toE_inner]; simp only [dot, qdot, map_add, map_mul]

/-- The graph given by lists of neighbours (binary numbers). -/
def maskGraph (n : ℕ) (N : ℕ → ℕ) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ (N a).testBit b = true ∧ (N b).testBit a = true
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (N : ℕ → ℕ) : DecidableRel (maskGraph n N).Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- What the kernel checks about the vectors `r` and the neighbours `N`. -/
def VecOK (r : Fin n → Vec d) (N : ℕ → ℕ) : Prop :=
  (∀ i, r i ≠ 0) ∧ ∀ i j, i < j → ¬qpar (r i) (r j) ∧ (qdot (r i) (r j) = 0 ↔ (N i).testBit j = true) ∧ (N j).testBit i = (N i).testBit j

instance (r : Fin n → Vec d) (N : ℕ → ℕ) : Decidable (VecOK r N) := inferInstanceAs (Decidable (_ ∧ _))

theorem toE_coord {a b c a' b' c' : ℝ} (h : toE (a, b, c) = toE (a', b', c')) : a = a' ∧ b = b' ∧ c = c' := by
  unfold toE at h
  have h0 := congrArg (fun z : E => z 0) h
  have h1 := congrArg (fun z : E => z 1) h
  have h2 := congrArg (fun z : E => z 2) h
  simp at h0 h1 h2
  exact ⟨h0, h1, h2⟩

theorem vecOK (h0 : 0 ≤ d) (hd : ∀ n : ℤ, d ≠ n * n) {r : Fin n → Vec d} {N : ℕ → ℕ} (h : VecOK r N) :
    IsRays (fun i => real h0 (r i)) ∧ orthGraph (fun i => real h0 (r i)) = maskGraph n N := by
  have inj := Zsqrtd.toReal_injective h0 hd
  have z0 : Zsqrtd.toReal h0 0 = 0 := map_zero _
  have key : ∀ i j, i < j → ¬∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧ s • real h0 (r i) = t • real h0 (r j) := by
    rintro i j hij ⟨s, t, hst, e⟩
    refine (h.2 i j hij).1 ?_
    have sm : ∀ (s : ℝ) (v : Vec d), s • real h0 v = toE (s * Zsqrtd.toReal h0 v.1, s * Zsqrtd.toReal h0 v.2.1, s * Zsqrtd.toReal h0 v.2.2) := fun s v => by
      unfold real toE; ext k; fin_cases k <;> simp
    rw [sm, sm] at e
    obtain ⟨e1, e2, e3⟩ := toE_coord e
    refine ⟨inj ?_, inj ?_, inj ?_⟩ <;> rw [map_mul, map_mul] <;> rcases hst with k | k <;> refine mul_left_cancel₀ k ?_
    · linear_combination Zsqrtd.toReal h0 (r j).2.1 * e1 - Zsqrtd.toReal h0 (r j).1 * e2
    · linear_combination Zsqrtd.toReal h0 (r i).2.1 * e1 - Zsqrtd.toReal h0 (r i).1 * e2
    · linear_combination Zsqrtd.toReal h0 (r j).2.2 * e1 - Zsqrtd.toReal h0 (r j).1 * e3
    · linear_combination Zsqrtd.toReal h0 (r i).2.2 * e1 - Zsqrtd.toReal h0 (r i).1 * e3
    · linear_combination Zsqrtd.toReal h0 (r j).2.2 * e2 - Zsqrtd.toReal h0 (r j).2.1 * e3
    · linear_combination Zsqrtd.toReal h0 (r i).2.2 * e2 - Zsqrtd.toReal h0 (r i).2.1 * e3
  constructor
  · refine ⟨fun i k => h.1 i ?_, fun i j hij s e => ?_⟩
    · have k' : toE (Zsqrtd.toReal h0 (r i).1, Zsqrtd.toReal h0 (r i).2.1, Zsqrtd.toReal h0 (r i).2.2) = toE (0, 0, 0) := by
        change real h0 (r i) = _ at k ⊢
        rw [k]; unfold toE; ext k; fin_cases k <;> simp
      obtain ⟨e1, e2, e3⟩ := toE_coord k'
      exact Prod.ext (inj (e1.trans z0.symm)) (Prod.ext (inj (e2.trans z0.symm)) (inj (e3.trans z0.symm)))
    · rcases lt_or_gt_of_ne hij with l | l
      · exact key i j l ⟨s, 1, Or.inr one_ne_zero, by rw [one_smul]; exact e.symm⟩
      · exact key j i l ⟨1, s, Or.inl one_ne_zero, by rw [one_smul]; exact e⟩
  · have lt : ∀ i j, i < j → (⟪real h0 (r i), real h0 (r j)⟫_ℝ = 0 ↔ (N i).testBit j = true ∧ (N j).testBit i = true) := fun i j hij => by
      obtain ⟨-, k1, k2⟩ := h.2 i j hij
      rw [real_inner, k2, and_self, ← k1]
      exact ⟨fun e => inj (e.trans z0.symm), fun e => by rw [e, z0]⟩
    ext i j
    rw [adj_iff]
    change _ ↔ i ≠ j ∧ _
    refine and_congr_right fun hij => ?_
    rcases lt_or_gt_of_ne hij with l | l
    · exact lt i j l
    · rw [_root_.real_inner_comm, and_comm]; exact lt j i l

/-- The members of the triples and the two terminals, computed. -/
def raysD (n : ℕ) [NeZero n] (ts : List (ℕ × ℕ × ℕ)) (u v : Fin n) : Finset (Fin n) := insert u (insert v ((tri n ts).biUnion id))

/-- One triple of numbers as a set of points. -/
def tripn (n : ℕ) [NeZero n] (s : ℕ × ℕ × ℕ) : Finset (Fin n) := {Fin.ofNat n s.1, Fin.ofNat n s.2.1, Fin.ofNat n s.2.2}

/-- The other pairs, as pairs `a < b`. -/
def otherD (n : ℕ) [NeZero n] (N : ℕ → ℕ) (ts : List (ℕ × ℕ × ℕ)) (u v : Fin n) : Finset (Fin n × Fin n) :=
  {p | p.1 < p.2 ∧ (maskGraph n N).Adj p.1 p.2 ∧ (∀ t ∈ ts, ¬(p.1 ∈ tripn n t ∧ p.2 ∈ tripn n t)) ∧ p.1 ∈ raysD n ts u v ∧ p.2 ∈ raysD n ts u v}

theorem card_other [NeZero n] (N : ℕ → ℕ) (ts : List (ℕ × ℕ × ℕ)) (u v : Fin n) :
    (extra (maskGraph n N) (tri n ts) u v).card = (otherD n N ts u v).card := by
  have mt : ∀ {t}, t ∈ tri n ts ↔ ∃ s ∈ ts, tripn n s = t := by
    intro t; unfold tri; rw [List.mem_toFinset, List.mem_map]; rfl
  have mem : ∀ a b : Fin n, s(a, b) ∈ extra (maskGraph n N) (tri n ts) u v ↔ (a ∈ raysD n ts u v ∧ b ∈ raysD n ts u v) ∧ (maskGraph n N).Adj a b ∧
      ∀ t ∈ ts, ¬(a ∈ tripn n t ∧ b ∈ tripn n t) := fun a b => by
    rw [mem_extra, rays_eq]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h t ht => h _ (mt.2 ⟨t, ht, rfl⟩), fun h t ht => ?_⟩
    obtain ⟨s, hs, rfl⟩ := mt.1 ht; exact h s hs
  symm
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [otherD, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact (mem a b).2 ⟨h.2.2.2, h.2.1, h.2.2.1⟩
  · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' e
    simp only [otherD, Finset.mem_filter, Finset.mem_univ, true_and] at h h'
    rcases Sym2.eq_iff.1 e with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exact Prod.ext k1 k2
    · simp only at k1 k2; subst k1; subst k2; exact absurd h.1 (lt_asymm h'.1)
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have k := (mem a b).1 he
      rcases lt_or_gt_of_ne k.2.1.ne with l | l
      · exact ⟨(a, b), by simp only [otherD, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨l, k.2.1, k.2.2, k.1⟩, rfl⟩
      · exact ⟨(b, a), by simp only [otherD, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨l, k.2.1.symm, fun t ht h => k.2.2 t ht h.symm, k.1.symm⟩, Sym2.eq_swap⟩

/-- The other tests on a list of triples. -/
structure ListOK (n : ℕ) [NeZero n] (N : ℕ → ℕ) (ts : List (ℕ × ℕ × ℕ)) (u v : Fin n) (f : ℕ) (w : Bool → Bool → Finset (Fin n)) (T : Finset (Bool × Bool))
    (perp full : Bool) (m k e : ℕ) : Prop where
  lt : ∀ t ∈ ts, t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n
  nok : NOK (maskGraph n N) N
  base : ∀ t ∈ ts, (maskGraph n N).Adj (Fin.ofNat n t.1) (Fin.ofNat n t.2.1) ∧ (maskGraph n N).Adj (Fin.ofNat n t.1) (Fin.ofNat n t.2.2) ∧
    (maskGraph n N).Adj (Fin.ofNat n t.2.1) (Fin.ofNat n t.2.2)
  type : ∀ p q, if (p, q) ∈ T then Good (maskGraph n N) (tri n ts) (w p q) ∧ (u ∈ w p q ↔ p = true) ∧ (v ∈ w p q ↔ q = true)
      else refute N f ts (mark N u p ||| mark N v q) = true
  perp : (maskGraph n N).Adj u v ↔ perp = true
  full : full = true → ∀ a b : Fin n, a < b → (maskGraph n N).Adj a b → ∀ c : Fin n, b < c → (maskGraph n N).Adj a c → (maskGraph n N).Adj b c →
    ((a : ℕ), (b : ℕ), (c : ℕ)) ∈ ts ∨ ¬(a ∈ raysD n ts u v ∧ b ∈ raysD n ts u v ∧ c ∈ raysD n ts u v)
  bases : (tri n ts).card = m
  count : (raysD n ts u v).card = k
  other : (otherD n N ts u v).card = e

/-- A checked example is a row of the table. -/
theorem row_of [NeZero n] (h0 : 0 ≤ d) (hd : ∀ n : ℤ, d ≠ n * n) {r : Fin n → Vec d} {N : ℕ → ℕ} (h : VecOK r N) {ts : List (ℕ × ℕ × ℕ)} {u v : Fin n}
    {f : ℕ} {w : Bool → Bool → Finset (Fin n)} {T : Finset (Bool × Bool)} {perp full : Bool} {m k e : ℕ}
    (l : ListOK n N ts u v f w T perp full m k e) :
    IsRow (fun i => real h0 (r i)) (tri n ts) u v T (perp = true) (full = true) m k e := by
  obtain ⟨hx, hG⟩ := vecOK h0 hd h
  have mt : ∀ {t}, t ∈ tri n ts ↔ ∃ s ∈ ts, ({Fin.ofNat n s.1, Fin.ofNat n s.2.1, Fin.ofNat n s.2.2} : Finset (Fin n)) = t := by
    intro t; unfold tri; rw [List.mem_toFinset, List.mem_map]
  refine ⟨hx, fun t ht => ?_, ?_, by rw [hG]; exact l.perp, fun hf t ht hs => ?_, l.bases, by rw [rays_eq]; exact l.count, by rw [hG, card_other]; exact l.other⟩
  · obtain ⟨s, hs, rfl⟩ := mt.1 ht
    unfold IsBase; rw [hG]
    obtain ⟨k1, k2, k3⟩ := l.base s hs
    exact SimpleGraph.is3Clique_iff.2 ⟨_, _, _, k1, k2, k3, rfl⟩
  · rw [hG]; exact hasType_of l.nok l.lt f w l.type
  · unfold IsBase at ht; rw [hG] at ht
    rw [rays_eq] at hs
    have go : ∀ a b c : Fin n, a < b → b < c → ({a, b, c} : Finset (Fin n)) = t → t ∈ tri n ts := by
      intro a b c h1 h2 e
      subst e
      have cl : ∀ {a' b' : Fin n}, a' ∈ ({a, b, c} : Finset (Fin n)) → b' ∈ ({a, b, c} : Finset (Fin n)) → a' ≠ b' → (maskGraph n N).Adj a' b' :=
        fun ha hb hab => ht.isClique ha hb hab
      rcases l.full hf a b h1 (cl (by simp) (by simp) h1.ne) c h2 (cl (by simp) (by simp) (h1.trans h2).ne) (cl (by simp) (by simp) h2.ne) with k | k
      · refine mt.2 ⟨_, k, ?_⟩
        simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
      · exact absurd ⟨hs (by simp), hs (by simp), hs (by simp)⟩ k
    obtain ⟨a, b, c, k1, k2, k3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
    rcases lt_or_gt_of_ne k1.ne with l1 | l1 <;> rcases lt_or_gt_of_ne k2.ne with l2 | l2 <;> rcases lt_or_gt_of_ne k3.ne with l3 | l3
    · exact go a b c l1 l3 rfl
    · exact go a c b l2 l3 (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    · exact absurd (l1.trans l3) (lt_asymm l2)
    · exact go c a b l2 l1 (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    · exact go b a c l1 l2 (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    · exact absurd (l3.trans l1) (lt_asymm l2)
    · exact go b c a l3 l2 (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    · exact go c b a l3 l1 (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)

/-- `d` is not a square: a test. -/
theorem not_square {d : ℤ} (k : ℤ) (hk : 0 ≤ k) (h1 : k * k < d) (h2 : d < (k + 1) * (k + 1)) : ∀ n : ℤ, d ≠ n * n := by
  intro n e
  subst e
  have a : k < |n| := by
    by_contra h; push Not at h
    have := abs_mul_abs_self n; nlinarith [abs_nonneg n]
  have b : |n| < k + 1 := by
    by_contra h; push Not at h
    have := abs_mul_abs_self n; nlinarith [abs_nonneg n]
  omega

/-- A vector from whole numbers. -/
def mk (a a' b b' c c' : ℤ) : Vec d := (⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩)

end TypeCosts
