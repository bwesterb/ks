import FourBlockers.Joint
import FourBlockers.LowPair
import FourBlockers.Check

/-!
# Main theorems

`five_outgoing`: 057m, from 037b, 057d, 057h and 057k; the estimates of sections 2 and 3 are proved (`LowPair.lean`, `Joint.lean`).
`four_blockers_impossible`: the family of ten bases alone.
Proved on the way without a hypothesis: `high_overlap` (section 3), `count_kappa` (inequality (5)), `canon`, `finals` (section 5),
`Four.missing_cross` (the slope argument), `exists_four` (section 1).
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace FourBlockers

open ThreeForced
open EndPrices
open StarBases (un norm_un)
open Polygon (Frame)
open SharedWinner (basesAt Wins)
open EndpointCaps (Sh mem_Sh)

section
variable {W : Type} [Fintype W] {y : W → E} {e : Fin 3 → E} {z u : Fin 2 → W}

local notation "𝔾" => orthGraph y

/-- The bases of a ray, as frames. -/
theorem wins_as (S : Bounded y 10) (v : W) : ∃ (r : ℕ) (B : Fin r → E × E), Bases12 (un (y v)) B ∧ (r - 1 = if v ∈ Sh 𝔾 then 1 else 0) ∧
    {p | ∃ t ∈ bases 𝔾, Wins y p t v} ⊆ RayWins (un (y v)) B := by
  have hy := S.rays
  set r := (basesAt (bases 𝔾) v).card with hr
  have r12 : r = 1 ∨ r = 2 := by have := S.flat v; unfold numBases at this; rcases this with h | h <;> [left; right] <;> exact h
  let q : Fin r ≃ {t // t ∈ basesAt (bases 𝔾) v} := (Finset.equivFinOfCardEq rfl).symm
  have fr : ∀ k, ∃ B : E × E, Frame (un (y v)) B.1 B.2 ∧ ∀ p, Wins y p (q k).1 v → ⟪p, B.1⟫_ℝ ^ 2 < ⟪p, un (y v)⟫_ℝ ^ 2 ∧ ⟪p, B.2⟫_ℝ ^ 2 < ⟪p, un (y v)⟫_ℝ ^ 2 := by
    intro k
    obtain ⟨ht, hv⟩ := mem_basesAt.1 (q k).2
    obtain ⟨a, b, h1, h2, h3, e⟩ := tri_mem (mem_bases.1 ht) hv
    refine ⟨(un (y a), un (y b)), ⟨norm_un (hy.ne_zero _), norm_un (hy.ne_zero _), norm_un (hy.ne_zero _), un_inner h1.2, un_inner h2.2, un_inner h3.2⟩, ?_⟩
    rintro p ⟨-, hw⟩
    have h4 := hw a (by rw [e]; simp) h1.1.symm
    have h5 := hw b (by rw [e]; simp) h2.1.symm
    rw [SharedWinner.share_un p (hy.ne_zero _), SharedWinner.share_un p (hy.ne_zero _)] at h4 h5
    exact ⟨h4, h5⟩
  choose B hB hB' using fr
  refine ⟨r, B, ⟨r12, hB⟩, ?_, ?_⟩
  · have : v ∈ Sh 𝔾 ↔ 1 < r := mem_Sh
    split_ifs with h
    · have := this.1 h; omega
    · have : ¬1 < r := fun h1 => h (this.2 h1)
      omega
  · rintro p ⟨t, ht, hw⟩
    let k := q.symm ⟨t, mem_basesAt.2 ⟨ht, hw.1⟩⟩
    have ek : (q k).1 = t := by simp [k]
    exact ⟨k, hB' k p (by rw [ek]; exact hw)⟩

theorem cen_eq (z : Fin 2 → W) : cen y z = (if z 0 ∈ Sh 𝔾 then 1 else 0) + (if z 1 ∈ Sh 𝔾 then 1 else 0) := by
  unfold cen; rw [Finset.card_filter, Fin.sum_univ_two]

/-- **The table of section 1 for the ten bases.** -/
theorem Four.joint_le (D : Four y e z u) {P C : ℝ} (H : LowOverlap P C) (hP : Prices P C) (g : 1 / 3 < |⟪un (y (z 0)), un (y (z 1))⟫_ℝ|) :
    10 ^ 7 * PatternRule.dir.real (WinIn (bases 𝔾) y (Fam z u)) ≤ jointCap (cen y z) (cen y u) := by
  have S := D.bounded
  obtain ⟨r₁, B₁, b₁, c₁, s₁⟩ := wins_as S (z 0)
  obtain ⟨r₂, B₂, b₂, c₂, s₂⟩ := wins_as S (z 1)
  obtain ⟨r₃, B₃, b₃, c₃, s₃⟩ := wins_as S (u 0)
  obtain ⟨r₄, B₄, b₄, c₄, s₄⟩ := wins_as S (u 1)
  have o : ∀ {v : W} {a : E}, ⟪y v, a⟫_ℝ = 0 → ⟪un (y v), a⟫_ℝ = 0 := fun h => by unfold un; rw [real_inner_smul_left, h, mul_zero]
  have o' : ∀ {v : W} {a : E}, ⟪y v, a⟫_ℝ ≠ 0 → ⟪un (y v), a⟫_ℝ ≠ 0 := fun h => by
    unfold un; rw [real_inner_smul_left]; exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (S.rays.ne_zero _))) h
  have J := joint_bound H hP D.frame b₁ b₂ b₃ b₄ (o D.orth0) (o D.orth1) (o (D.orthu 0)) (o (D.orthu 1)) (o' (D.off _ 0 1 (by decide) D.orth0))
    (o' (D.off _ 1 0 (by decide) D.orth1)) g
  rw [show ce r₁ r₂ = cen y z by unfold ce; rw [c₁, c₂, cen_eq], show ce r₃ r₄ = cen y u by unfold ce; rw [c₃, c₄, cen_eq]] at J
  refine le_trans (mul_le_mul_of_nonneg_left (MeasureTheory.measureReal_mono ?_ (MeasureTheory.measure_ne_top _ _)) (by norm_num)) J
  rintro p ⟨⟨h1, h2⟩, h3⟩
  exact ⟨⟨s₁ h1, s₂ h2⟩, h3.imp (fun h => s₃ h) fun h => s₄ h⟩

/-- **The family of ten bases alone**: on at most 27 rays, two rays that are 1 in every colouring and two of which one is 1 in every colouring cannot be the
blockers of a deleted base.  (`Four` contains the bounds of 027c, 031 and the transfer of the contact limits.) -/
theorem four_blockers_impossible {P C : ℝ} (h037b : TypeCosts.ForcedOneNeeds 23) (h057d : PentagonCut.ForcedPair 27) (h057h : Missing 7 2) (h057k : Missing 8 4)
    (h2 : LowOverlap P C) (hP : Prices P C) (hn : Fintype.card W ≤ 27) : ¬Four y e z u := fun D =>
  D.contradiction hn h037b h057h h057k (D.joint_le h2 hP (D.overlap h057d hn))

end

/-- 057m for any pair of prices that satisfies `Prices`. -/
theorem five_outgoing_of {P C : ℝ} (h037b : TypeCosts.ForcedOneNeeds 23) (h057d : PentagonCut.ForcedPair 27) (h057h : Missing 7 2) (h057k : Missing 8 4)
    (h2 : LowOverlap P C) (hP : Prices P C) : FiveOutgoing 30 := by
  intro V _ x h hn h11 t ht hp
  by_contra h4
  obtain ⟨W, _, y, e, z, u, D, hW⟩ := four_of_outgoing (main_055d h037b h057d) h hn h11 ht hp (by omega)
  exact four_blockers_impossible h037b h057d h057h h057k h2 hP (by omega) D

/-- **057m**: a Kochen-Specker system of at most thirty rays with exactly eleven bases: every base of three private rays has at least five right angles going
outside. -/
theorem five_outgoing (h037b : TypeCosts.ForcedOneNeeds 23) (h057d : PentagonCut.ForcedPair 27) (h057h : Missing 7 2) (h057k : Missing 8 4) : FiveOutgoing 30 :=
  five_outgoing_of h037b h057d h057h h057k low_pair prices

end FourBlockers
