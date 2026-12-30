import ThreeBowTies.Main

/-!
# Controls
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace ThreeBowTies.Examples

open EndPrices BowTies
open ThreeLoose (numExtra Pieces)

/-- 30 integer vectors: five bases, then three times a centre with two pairs of mates. -/
def vec : List (ℤ × ℤ × ℤ) :=
  [(-6, 8, 0), (0, 0, -10), (-8, -6, 0), (-2, -4, 4), (-4, 4, 2), (-4, -2, -4), (-2, -4, -4), (-4, 4, -2), (4, 2, -4), (-3, -4, -12), (12, 3, -4), (4, -12, 3), (-1, 8, 4), (-8, 1, -4), (-4, -4, 7), (3, 6, -2), (2, -3, -6), (-6, 2, -3), (-10, 1, -12), (10, -8, -9), (3, 2, 6), (6, -3, -2), (2, 6, -3), (10, 9, -8), (10, -12, -1), (3, 4, -12), (12, 3, 4), (4, -12, -3), (20, -21, -2), (20, 18, 11)]

def co (v : Fin 30) : ℤ × ℤ × ℤ := vec.getD v.1 (0, 0, 0)
def dot (v w : Fin 30) : ℤ := (co v).1 * (co w).1 + (co v).2.1 * (co w).2.1 + (co v).2.2 * (co w).2.2
/-- Not on one line. -/
def cr (v w : Fin 30) : Bool :=
  (co v).1 * (co w).2.1 != (co v).2.1 * (co w).1 || (co v).1 * (co w).2.2 != (co v).2.2 * (co w).1 ||
    (co v).2.1 * (co w).2.2 != (co v).2.2 * (co w).2.1

noncomputable def y (v : Fin 30) : E := !₂[((co v).1 : ℝ), ((co v).2.1 : ℝ), ((co v).2.2 : ℝ)]

def Lb (j : Fin 5) (a : Fin 3) : Fin 30 := ⟨3 * j.1 + a.1, by omega⟩
def Wb (i : Fin 3) (a : Fin 5) : Fin 30 := ⟨15 + 5 * i.1 + a.1, by omega⟩

lemma inner_y (v w : Fin 30) : ⟪y v, y w⟫_ℝ = (dot v w : ℤ) := by
  simp [y, dot, PiLp.inner_apply, Fin.sum_univ_three]; ring

lemma orth_iff (v w : Fin 30) : ⟪y v, y w⟫_ℝ = 0 ↔ dot v w = 0 := by rw [inner_y]; exact Int.cast_eq_zero

set_option maxRecDepth 100000 in
lemma zero_free : ∀ v : Fin 30, co v ≠ (0, 0, 0) := by decide +kernel
set_option maxRecDepth 100000 in
lemma cross_free : ∀ v w : Fin 30, v ≠ w → cr v w = true := by decide +kernel

lemma rays : IsRays y where
  ne_zero v h := zero_free v (by
    have h0 := congrArg (fun z : E => z 0) h
    have h1 := congrArg (fun z : E => z 1) h
    have h2 := congrArg (fun z : E => z 2) h
    simp [y] at h0 h1 h2
    exact Prod.ext h0 (Prod.ext h1 h2))
  not_parallel v w hne r h := by
    have c := cross_free v w hne
    have h0 : ((co w).1 : ℝ) = r * (co v).1 := by simpa [y] using congrArg (fun z : E => z 0) h
    have h1 : ((co w).2.1 : ℝ) = r * (co v).2.1 := by simpa [y] using congrArg (fun z : E => z 1) h
    have h2 : ((co w).2.2 : ℝ) = r * (co v).2.2 := by simpa [y] using congrArg (fun z : E => z 2) h
    have e1 : (co v).1 * (co w).2.1 = (co v).2.1 * (co w).1 := by
      have : ((co v).1 * (co w).2.1 : ℝ) = (co v).2.1 * (co w).1 := by rw [h0, h1]; ring
      exact_mod_cast this
    have e2 : (co v).1 * (co w).2.2 = (co v).2.2 * (co w).1 := by
      have : ((co v).1 * (co w).2.2 : ℝ) = (co v).2.2 * (co w).1 := by rw [h0, h2]; ring
      exact_mod_cast this
    have e3 : (co v).2.1 * (co w).2.2 = (co v).2.2 * (co w).2.1 := by
      have : ((co v).2.1 * (co w).2.2 : ℝ) = (co v).2.2 * (co w).2.1 := by rw [h1, h2]; ring
      exact_mod_cast this
    simp [cr, e1, e2, e3] at c

set_option maxRecDepth 100000 in
lemma bases_only : ∀ a b : Fin 30, dot a b = 0 → ∀ c, dot a c = 0 → dot b c = 0 →
    (∃ j, (∃ i, a = Lb j i) ∧ (∃ i, b = Lb j i) ∧ ∃ i, c = Lb j i) ∨
      ∃ i, ∃ h : Fin 2, (∃ k, InHalf h k ∧ a = Wb i k) ∧ (∃ k, InHalf h k ∧ b = Wb i k) ∧ ∃ k, InHalf h k ∧ c = Wb i k := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma no_extra : ∀ v w : Fin 30, v ≠ w → dot v w = 0 → ∃ r, r ≠ v ∧ r ≠ w ∧ dot v r = 0 ∧ dot w r = 0 := by decide +kernel

lemma pieces : Pieces y Lb Wb where
  base j a b h := (orth_iff _ _).2 (by revert j a b; decide +kernel)
  bowtie i := ⟨by revert i; decide +kernel, fun a b h => (orth_iff _ _).2 (by revert i a b; decide +kernel),
    fun a b h => (orth_iff _ _).2 (by revert i a b; decide +kernel)⟩
  apart_LL := by unfold Apart; decide +kernel
  apart_LW := by unfold Apart; decide +kernel
  apart_WW := by unfold Apart; decide +kernel
  cover := by decide +kernel
  only T hT := by
    have o := fun i j h => (orth_iff _ _).1 (hT i j h)
    rcases bases_only _ _ (o 0 1 (by decide)) _ (o 0 2 (by decide)) (o 1 2 (by decide)) with ⟨j, h0, h1, h2⟩ | ⟨i, h, h0, h1, h2⟩
    · exact Or.inl ⟨j, fun a => by fin_cases a; exacts [h0, h1, h2]⟩
    · exact Or.inr ⟨i, h, fun a => by fin_cases a; exacts [h0, h1, h2]⟩

/-- **"No colouring" is needed**: thirty rays with three bow-ties and five loose bases as in the theorem, no other
base, and no extra pair at all.  So everything except the colouring hypothesis can be met. -/
theorem needs_uncolourable : ∃ x : Fin 30 → E, IsRays x ∧ Pieces x Lb Wb ∧ numExtra (orthGraph x) = 0 := by
  refine ⟨y, rays, pieces, ?_⟩
  have h : ∑ v, mm (orthGraph y) v = 0 := Finset.sum_eq_zero fun v _ => Finset.card_eq_zero.2 <|
    Finset.filter_eq_empty_iff.2 fun u _ hp => by
      obtain ⟨r, h1, h2, h3, h4⟩ := no_extra v u hp.1.1 ((orth_iff _ _).1 hp.1.2)
      exact hp.2 ⟨r, ⟨h1.symm, (orth_iff _ _).2 h3⟩, ⟨h2.symm, (orth_iff _ _).2 h4⟩⟩
  have := sum_mm (G := orthGraph y)
  omega

/-- **0.180 in the row 1234 is nearly sharp**: a ring of five squared cosines with 0.188. -/
theorem double_sharp : ∃ p0 p1 a b p4 : ℝ, Boxes.Five p0 p1 a b p4 ∧ Boxes.F p1 + Boxes.F a + Boxes.F b + Boxes.F p4 < 188 / 1000 := by
  refine ⟨(1 - 177 / 400) * (1 - 177 / 400), 223 / 623, 177 / 400, 177 / 400, 223 / 623, ?_, ?_⟩
  · constructor <;> norm_num
  · unfold Boxes.F; norm_num

/-- **Where the count stops**: twice the excess of the profile 334 without deficiency is `200692` at 32 extra pairs,
and `117600 · 1.709` is more; at 33 it is `305652`, and `117600 · 2.5` is less. -/
theorem margins : (54 * 258569 + 52480 * (2 * 32 - 10) + (1244192 + 2 * 1079927) - 2 * 10 ^ 7 : ℤ) = 200692 ∧
    (54 * 258569 + 52480 * (2 * 33 - 10) + (1244192 + 2 * 1079927) - 2 * 10 ^ 7 : ℤ) = 305652 ∧
    (200692 : ℚ) < 117600 * 1.709 ∧ (117600 * 2.5 : ℚ) < 305652 := by norm_num

end ThreeBowTies.Examples
