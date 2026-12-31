import FiveLabels.FourAngles
import FiveClasses.Examples

/-!
# Controls

Conway and Kochen's 31 rays are critical and meet all hypotheses (rational squared cosines, five labels, rank 4).  Their labels are
`1, 2, 3, 5, 6`: the pattern with `a = 5`, `c = 2`, `d = 6`, `b = 3`.
-/

open scoped InnerProductSpace
open TriangleRules CosineField FiveClasses

namespace FiveLabels.Examples

open Exchange.Examples (ck ck_isKS)
open FiveClasses.Examples (zf ck_inner ck_rational ck_turnClasses ck_turnRank ck_five ck_four ck_eq)

/-- For each ray `v` a colouring of the other 30, as a binary number. -/
def masks : List ℕ := [9181262, 40055089, 4612915, 9181255, 4667431, 9335047, 9335047, 40055089, 9334855, 942375, 1342380071, 9334855, 40051121, 273094695, 9320519, 9335045, 946471, 71590707, 1346574375, 473127, 9330759, 1346574375, 604267315, 946471, 276831310, 6500659, 4612915, 276831310, 4667431, 71590707, 273094695]

def one (v a : Fin 31) : Bool := (masks.getD v.1 0).testBit a.1

theorem indep : ∀ v a b : Fin 31, one v a = true → one v b = true → a ≠ b → dot (zf a) (zf b) ≠ 0 := by decide +kernel

theorem orth_list : ∀ a b : Fin 31, a ≠ b → dot (zf a) (zf b) = 0 → ∀ d, a ≠ d → b ≠ d → dot (zf a) (zf d) = 0 → dot (zf b) (zf d) = 0 →
    ∀ v, v ≠ a → v ≠ b → v ≠ d → one v a = true ∨ one v b = true ∨ one v d = true := by decide +kernel

/-- **The 31 rays are critical**: without any one of them the others have a colouring. -/
theorem ck_critical : RayCritical ck := by
  refine ⟨ck_isKS, fun v h => ?_⟩
  obtain ⟨a, b, d, ab, ad, bd, h1, h2, h3, ha, hb, hd⟩ := h.uncolourable {w | one v w.1 = true} (fun a ha b hb ab k => by
    rw [ck_inner] at k
    exact indep v a.1 b.1 ha hb (fun e => ab (Subtype.ext e)) (by exact_mod_cast k))
  rw [ck_inner] at h1 h2 h3
  have ne : ∀ {a b : {w // w ≠ v}}, a ≠ b → a.1 ≠ b.1 := fun h e => h (Subtype.ext e)
  rcases orth_list a.1 b.1 (ne ab) (by exact_mod_cast h1) d.1 (ne ad) (ne bd) (by exact_mod_cast h2) (by exact_mod_cast h3)
    v a.2.symm b.2.symm d.2.symm with h | h | h
  exacts [ha h, hb h, hd h]

/-- **The control asked for**: the theorem on rank 4 applies to the 31 rays and gives `a = 5`. -/
theorem ck_four_angles : ∃ a, turnClasses ck = {1, 2, 3, 6, a} ∧ a = 5 := by
  obtain ⟨a, e, -, a24, -⟩ := four_angles ck_critical ck_rational ck_turnRank
  refine ⟨a, e, ?_⟩
  have : a ∈ turnClasses ck := by rw [e]; simp
  rw [ck_turnClasses] at this
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
  omega

/-- The 31 rays have the pattern with `a = 5`, `c = 2`, `d = 6`, `b = 3`. -/
theorem ck_pattern : Pattern ck 5 2 6 3 := by
  obtain ⟨a, e, -, a24, -, -, -, hp⟩ := four_angles ck_critical ck_rational ck_turnRank
  have : a ∈ turnClasses ck := by rw [e]; simp
  rw [ck_turnClasses] at this
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
  obtain rfl : a = 5 := by omega
  exact hp

/-- The whole-number vectors of the 31 rays are coordinates in the sense of `WholeCoordinates`. -/
theorem ck_coordinates : WholeCoordinates ck zf :=
  ⟨by decide +kernel, fun _ => 1, fun _ => one_ne_zero, fun v w => by rw [ck_eq]; ring⟩

/-- The two equations of 081d, section 4, do not exclude `a = 29`: `29 = 5² + 2²` and `6 = (5/3)² + 29 (1/3)²`. -/
theorem a29 : (29 : ℚ) = 5 ^ 2 + 2 ^ 2 ∧ (6 : ℚ) = (5 / 3) ^ 2 + 29 * (1 / 3) ^ 2 ∧ Squarefree 29 ∧ 29 % 24 = 5 :=
  ⟨by norm_num, by norm_num, (by norm_num : Nat.Prime 29).prime.squarefree, by norm_num⟩

/-! ### Criticality is needed -/

/-- The 31 rays and the ray `(3, 5, 11)`, which has no right angle to any of them. -/
noncomputable def more : Option (Fin 31) → E := fun o => o.elim (intRay ![3, 5, 11]) ck

theorem more_none (v : Fin 31) : ⟪more none, more (some v)⟫_ℝ ≠ 0 := by
  have h : ∀ v, dot ![3, 5, 11] (zf v) ≠ 0 := by decide +kernel
  change ⟪intRay ![3, 5, 11], ck v⟫_ℝ ≠ 0
  rw [ck_eq, intRay_inner]; exact_mod_cast h v

theorem more_self : more none ≠ 0 := fun e => more_none 0 (by rw [e, inner_zero_left])

theorem more_ks : IsKS more := by
  have nb : ∀ v : Fin 31, ∃ u, ⟪ck v, ck u⟫_ℝ = 0 := by
    have : ∀ v, ∃ u, dot (zf v) (zf u) = 0 := by decide +kernel
    intro v; obtain ⟨u, hu⟩ := this v; exact ⟨u, by rw [ck_inner, hu]; simp⟩
  refine ⟨?_, ?_, fun c hc => ?_⟩
  · rintro (_ | v)
    exacts [more_self, ck_isKS.ne_zero v]
  · rintro (_ | v) (_ | w) h r e
    · exact h rfl
    · obtain ⟨u, hu⟩ := nb w
      change ck w = r • more none at e
      rw [e, inner_smul_left] at hu
      have r0 : r ≠ 0 := by rintro rfl; rw [zero_smul] at e; exact ck_isKS.ne_zero w e
      exact more_none u ((mul_eq_zero.1 hu).resolve_left (by simpa using r0))
    · obtain ⟨u, hu⟩ := nb v
      change more none = r • ck v at e
      exact more_none u (by rw [e, inner_smul_left]; change _ * ⟪ck v, ck u⟫_ℝ = 0; rw [hu, mul_zero])
    · exact ck_isKS.not_parallel v w (fun k => h (by rw [k])) r e
  · obtain ⟨u, v, w, h1, h2, h3, h⟩ := ck_isKS.uncolourable (some ⁻¹' c) (fun v hv w hw vw => hc _ hv _ hw fun e => vw (Option.some.inj e))
    exact ⟨some u, some v, some w, fun e => h1 (Option.some.inj e), fun e => h2 (Option.some.inj e),
      fun e => h3 (Option.some.inj e), h⟩

theorem more_rational : RationalSquaredCosines more := by
  have e : more = fun o => intRay (o.elim ![3, 5, 11] zf) := by
    funext o; rcases o with _ | v
    · rfl
    · exact congrFun ck_eq v
  intro v w
  rw [e]
  refine ⟨(dot (v.elim ![3, 5, 11] zf) (w.elim ![3, 5, 11] zf) : ℚ) ^ 2 /
    (normSq (v.elim ![3, 5, 11] zf) * normSq (w.elim ![3, 5, 11] zf)), ?_⟩
  simp only [cosSq, ← real_inner_self_eq_norm_sq, intRay_inner, dot_self]
  push_cast; rfl

theorem more_turn {v y z : Option (Fin 31)} (h : IsTurn more v y z) : ∃ v' y' z', v = some v' ∧ y = some y' ∧ z = some z' := by
  have nn : ∀ y, ⟪more none, more y⟫_ℝ ≠ 0 := by
    rintro (_ | y)
    exacts [fun k => more_self (inner_self_eq_zero.1 k), more_none y]
  rcases v with _ | v
  · exact (nn y h.left).elim
  rcases y with _ | y
  · exact (nn _ (by rw [real_inner_comm]; exact h.left)).elim
  rcases z with _ | z
  · exact (nn _ (by rw [real_inner_comm]; exact h.right)).elim
  exact ⟨v, y, z, rfl, rfl, rfl⟩

/-- **Criticality is needed**: with a superfluous ray there are still five labels, but that ray has none. -/
theorem critical_needed : IsKS more ∧ RationalSquaredCosines more ∧ (turnClasses more).encard = 5 ∧ ¬∃ a c d b, Pattern more a c d b := by
  refine ⟨more_ks, more_rational, ?_, ?_⟩
  · rw [← ck_five.1]; congr 1; ext s
    constructor
    · rintro ⟨hs, v, y, z, ht, hc⟩
      obtain ⟨v, y, z, rfl, rfl, rfl⟩ := more_turn ht
      exact ⟨hs, v, y, z, ⟨ht.left, ht.right, fun e => ht.ne (by rw [e]), ht.not_orth⟩, hc⟩
    · rintro ⟨hs, v, y, z, ht, hc⟩
      exact ⟨hs, some v, some y, some z, ⟨ht.left, ht.right, fun e => ht.ne (Option.some.inj e), ht.not_orth⟩, hc⟩
  · rintro ⟨a, c, d, b, hp⟩
    obtain ⟨s, ⟨-, y, z, ht, -⟩, -⟩ := hp.label none
    obtain ⟨v, -, -, h, -⟩ := more_turn ht
    exact absurd h (by simp)

end FiveLabels.Examples
