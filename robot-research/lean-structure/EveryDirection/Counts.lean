import EveryDirection.Cells
import EveryDirection.Quadratic
import OverlapIslands.Main

/-!
# From mass to counts (section 2 of the text)
-/

open MeasureTheory Set
open Polygon PatternRule
open scoped InnerProductSpace
open Classical TriangleRules OneMistake Islands Exchange

namespace EveryDirection

open StarBases (gap g c45 un norm_un)
open OverlapIslands (c45_bounds F_one_lt')

variable {V : Type} {x : V → E} {T Q : Finset (Finset V)}

lemma good_finite (h : NoCap x T) (Q : Finset (Finset V)) (P Z : Finset E) : (good x T Q P Z).Finite :=
  (isl_finite h).subset fun _ hI => hI.1

/-- The region lies in the good islands, up to a null set. -/
lemma region_area (h : NoCap x T) (Q : Finset (Finset V)) (P Z : Finset E) :
    dir.real (region x T Q P Z) ≤ (good x T Q P Z).ncard * F 1 := by
  have fin := isl_finite h
  have cov : region x T Q P Z ⊆ ⋃ I ∈ fin.toFinset, I ∩ region x T Q P Z := by
    intro q hq
    exact mem_iUnion₂.2 ⟨Islands.island x T q, fin.mem_toFinset.2 ⟨q, hq.1, rfl⟩, mem_island hq.1, hq⟩
  have h1 := (measureReal_mono (μ := dir) cov (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
  have gf := good_finite h Q P Z
  have sub : gf.toFinset ⊆ fin.toFinset := fun I hI => fin.mem_toFinset.2 (gf.mem_toFinset.1 hI).1
  rw [← Finset.sum_subset sub fun I hI hn => ?_] at h1
  · refine h1.trans ?_
    rw [ncard_eq_toFinset_card _ gf, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun I hI => ?_
    exact (measureReal_mono inter_subset_left).trans ((islandArea x T h).2 I (gf.mem_toFinset.1 hI).1)
  · by_contra hz
    exact hn (gf.mem_toFinset.2 ⟨fin.mem_toFinset.1 hI, lt_of_le_of_ne measureReal_nonneg (Ne.symm hz)⟩)

lemma area_of_few (h : NoCap x T) {P Z : Finset E} {n : ℕ} (hn : ¬n + 1 ≤ (good x T Q P Z).ncard) :
    dir.real (region x T Q P Z) ≤ n * 0.02052948 := by
  have h1 := region_area h Q P Z
  have h2 : ((good x T Q P Z).ncard : ℝ) ≤ n := by exact_mod_cast (show (good x T Q P Z).ncard ≤ n by omega)
  exact h1.trans (mul_le_mul h2 F_one_lt'.le (F_nonneg 1) n.cast_nonneg)

/-- **From mass to count**, density `3 (p·q)²`. -/
lemma count_of {P Z : Finset E} (h : NoCap x T) {p : E} (hp : ‖p‖ = 1) {n : ℕ} {m : ℝ} (n1 : (n:ℝ) * 0.02052948 ≤ 1)
    (hm : m ≤ ∫ q in region x T Q P Z, wt p q ∂dir) (lt : 1 - (1 - (n:ℝ) * 0.02052948) ^ 3 < m) :
    n + 1 ≤ (good x T Q P Z).ncard := by
  by_contra hn
  have := mass_le (measurable_region x T Q P Z) (area_of_few h hn) n1 hp
  linarith

lemma cost_le {n : ℕ} (hn : T.card + Q.card ≤ n) : ((T.card : ℝ) + Q.card) * g ≤ n * g := by
  have : (T.card : ℝ) + Q.card ≤ n := by exact_mod_cast hn
  refine mul_le_mul_of_nonneg_right this ?_
  unfold StarBases.g; linarith [c45_bounds.1]

lemma cs_self {y : E} (hy : y ≠ 0) : cs (un y) y = 1 := by
  rw [← cs_un (norm_un hy), real_inner_self_eq_norm_sq, norm_un hy]; norm_num

/-! ### The four prescriptions -/

lemma mass_one (h : NoCap x T) (hQ : Triples x Q) {n : ℕ} (hn : T.card + Q.card ≤ n) {y : E} (hy : y ≠ 0) :
    2 - n * g - c45 / 2 ≤ ∫ q in region x T Q {y} ∅, wt (un y) q ∂dir := by
  have r := generalRule x T Q {y} ∅ h hQ (by simpa using hy) (by simp) (un y) (norm_un hy)
  rw [Finset.sum_singleton, Finset.sum_empty, cs_self hy] at r
  have := cost_le (T := T) (Q := Q) hn
  unfold ca cb at r; linarith

lemma exists_perp (z z' : E) (hz : z ≠ 0) (hz' : z' ≠ 0) : ∃ p : E, ‖p‖ = 1 ∧ cs p z = 0 ∧ cs p z' = 0 := by
  obtain ⟨b, c, f, h1, -⟩ := exists_frame (un z) (un z') (norm_un hz) (norm_un hz')
  refine ⟨c, f.nc, ?_, ?_⟩
  · rw [← cs_un f.nc, real_inner_comm, f.ac]; norm_num
  · rw [← cs_un f.nc, real_inner_comm, h1]; norm_num

lemma ca_pos : 0 < ca := by unfold ca; linarith [c45_bounds.2]

lemma mass_two (h : NoCap x T) (hQ : Triples x Q) {n : ℕ} (hn : T.card + Q.card ≤ n) {z z' : E} (hz : z ≠ 0) (hz' : z' ≠ 0) :
    ∃ p : E, ‖p‖ = 1 ∧ 2 - n * g - 2 * ca ≤ ∫ q in region x T Q ∅ {z, z'}, wt p q ∂dir := by
  obtain ⟨p, hp, h1, h2⟩ := exists_perp z z' hz hz'
  refine ⟨p, hp, ?_⟩
  have r := generalRule x T Q ∅ {z, z'} h hQ (by simp) (by simp [hz, hz']) p hp
  have := cost_le (T := T) (Q := Q) hn
  have c := ca_pos
  have s : ∑ w ∈ ({z, z'} : Finset E), (ca + cb * cs p w) ≤ 2 * ca := by
    by_cases e : z = z'
    · subst e; simp [h1]; linarith
    · rw [Finset.sum_pair e, h1, h2]; linarith
  rw [Finset.sum_empty] at r; linarith

lemma count_zero (h : NoCap x T) (hQ : Triples x Q) {n : ℕ} (hn : T.card + Q.card ≤ n) {z : E} (hz : z ≠ 0) {k : ℕ}
    (k1 : (k:ℝ) * 0.02052948 ≤ 1) (lt : (3 * ((k:ℝ) * 0.02052948) - ((k:ℝ) * 0.02052948) ^ 3) / 2 < 2 - n * g - ca) :
    k + 1 ≤ (good x T Q ∅ {z}).ncard := by
  by_contra hN
  obtain ⟨b, c, f, -⟩ := exists_frame (un z) (un z) (norm_un hz) (norm_un hz)
  have s := strip_le (measurable_region x T Q ∅ {z}) (area_of_few h hN) k1 f
  have := cost_le (T := T) (Q := Q) hn
  have r1 := generalRule x T Q ∅ {z} h hQ (by simp) (by simpa using hz) b f.nb
  have r2 := generalRule x T Q ∅ {z} h hQ (by simp) (by simpa using hz) c f.nc
  rw [Finset.sum_empty, Finset.sum_singleton, ← cs_un f.nb, real_inner_comm, f.ab] at r1
  rw [Finset.sum_empty, Finset.sum_singleton, ← cs_un f.nc, real_inner_comm, f.ac] at r2
  norm_num at r1 r2 s lt
  linarith

/-- The best direction for a one and a zero: the top eigenvalue of `y yᵀ - z zᵀ` is `√(1 - (y·z)²)`. -/
lemma top_pair {y z : E} (hy : y ≠ 0) (hz : z ≠ 0) : ∃ p : E, ‖p‖ = 1 ∧ cs p y - cs p z = √(1 - cs y z) := by
  have ny := norm_un hy
  have nz := norm_un hz
  obtain ⟨b, c, f, h1, h2⟩ := exists_frame (un y) (un z) ny nz
  set s := ⟪un z, un y⟫_ℝ with hs
  set r := ⟪un z, b⟫_ℝ with hr
  have es : cs y z = s ^ 2 := by
    have : cs y z = cs (un y) z := by unfold cs un; rw [inner_smul_left, norm_smul]; simp; field_simp
    rw [this, ← cs_un ny, real_inner_comm]
  have er : √(1 - cs y z) = |r| := by rw [es, ← h2, Real.sqrt_sq_eq_abs]
  obtain ⟨σ, σ1, σr⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ σ * r = |r| := by
    rcases le_or_gt 0 r with k | k
    · exact ⟨1, by norm_num, by rw [abs_of_nonneg k, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_neg k]; ring⟩
  set ρ := |r|
  have ρ0 : 0 ≤ ρ := abs_nonneg r
  have ρ2 : ρ ^ 2 = 1 - s ^ 2 := by rw [sq_abs, h2]
  have w0 : 0 < 2 + 2 * ρ := by linarith
  let v := (1 + ρ) • un y - (s * σ) • b
  have fy : ⟪un y, un y⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ny]; norm_num
  have fb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, f.nb]; norm_num
  have yb := f.ab
  have by' : ⟪b, un y⟫_ℝ = 0 := by rw [real_inner_comm]; exact yb
  have nv : ‖v‖ ^ 2 = 2 + 2 * ρ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [v, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, fy, fb, yb, by', conj_trivial]
    linear_combination s ^ 2 * σ1 + ρ2
  have v0 : v ≠ 0 := by intro h; rw [h] at nv; simp at nv; linarith
  have v1 : ⟪v, un y⟫_ℝ = 1 + ρ := by
    simp only [v, inner_sub_left, inner_smul_left, fy, by', conj_trivial]; ring
  have v2 : ⟪v, un z⟫_ℝ = s := by
    simp only [v, inner_sub_left, inner_smul_left, conj_trivial]
    rw [real_inner_comm, ← hs, real_inner_comm, ← hr]; linear_combination -s * σr
  refine ⟨un v, norm_un v0, ?_⟩
  have e : ∀ w : E, ⟪un v, un w⟫_ℝ ^ 2 = ⟪v, un w⟫_ℝ ^ 2 / (2 + 2 * ρ) := fun w => by
    rw [← nv]; unfold un; rw [inner_smul_left]; simp; field_simp
  rw [← cs_un (norm_un v0), ← cs_un (norm_un v0), e, e, v1, v2, er]
  field_simp; linear_combination -ρ2

lemma mass_pair (h : NoCap x T) (hQ : Triples x Q) {n : ℕ} (hn : T.card + Q.card ≤ n) {y z : E} (hy : y ≠ 0) (hz : z ≠ 0)
    {k ρ : ℝ} (hk : |⟪y, z⟫_ℝ| ≤ k * (‖y‖ * ‖z‖)) (hρ : 0 ≤ ρ) (hρk : ρ ^ 2 ≤ 1 - k ^ 2) :
    ∃ p : E, ‖p‖ = 1 ∧ 1 - n * g + cb * ρ ≤ ∫ q in region x T Q {y} {z}, wt p q ∂dir := by
  obtain ⟨p, hp, e⟩ := top_pair hy hz
  refine ⟨p, hp, ?_⟩
  have r := generalRule x T Q {y} {z} h hQ (by simpa using hy) (by simpa using hz) p hp
  have := cost_le (T := T) (Q := Q) hn
  have ny := norm_pos_iff.2 hy
  have nz := norm_pos_iff.2 hz
  have c : cs y z ≤ k ^ 2 := by
    unfold cs; rw [div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (abs_nonneg _) hk 2
    rw [sq_abs] at this; linarith
  have q : ρ ≤ √(1 - cs y z) := Real.le_sqrt_of_sq_le (by linarith)
  have b0 : 0 ≤ cb := by unfold cb; linarith [c45_bounds.1]
  have := mul_le_mul_of_nonneg_left q b0
  rw [← e] at this
  rw [Finset.sum_singleton, Finset.sum_singleton] at r
  linarith

/-! ### The table -/

/-- What the four columns need. -/
lemma row_of {n n1 n0 n00 n10 : ℕ}
    (h1 : n1 = 0 ∨ ∃ k, n1 = k + 1 ∧ (k:ℝ) * 0.02052948 ≤ 1 ∧ 1 - (1 - (k:ℝ) * 0.02052948) ^ 3 < 2 - n * g - c45 / 2)
    (h0 : n0 = 0 ∨ ∃ k, n0 = k + 1 ∧ (k:ℝ) * 0.02052948 ≤ 1 ∧
      (3 * ((k:ℝ) * 0.02052948) - ((k:ℝ) * 0.02052948) ^ 3) / 2 < 2 - n * g - ca)
    (h00 : n00 = 0 ∨ ∃ k, n00 = k + 1 ∧ (k:ℝ) * 0.02052948 ≤ 1 ∧ 1 - (1 - (k:ℝ) * 0.02052948) ^ 3 < 2 - n * g - 2 * ca)
    (h10 : n10 = 0 ∨ ∃ k, n10 = k + 1 ∧ (k:ℝ) * 0.02052948 ≤ 1 ∧
      1 - (1 - (k:ℝ) * 0.02052948) ^ 3 < 1 - n * g + cb * 0.975499) : Row n n1 n0 n00 n10 := by
  intro V x T Q h hQ hn
  refine ⟨fun y hy => ?_, fun z hz => ?_, fun z z' hz hz' => ?_, fun y z hy hz hk => ?_⟩
  · rcases h1 with rfl | ⟨k, rfl, k1, k2⟩
    · exact Nat.zero_le _
    · exact count_of h (norm_un hy) k1 (mass_one h hQ hn hy) k2
  · rcases h0 with rfl | ⟨k, rfl, k1, k2⟩
    · exact Nat.zero_le _
    · exact count_zero h hQ hn hz k1 k2
  · rcases h00 with rfl | ⟨k, rfl, k1, k2⟩
    · exact Nat.zero_le _
    · obtain ⟨p, hp, hm⟩ := mass_two h hQ hn hz hz'
      exact count_of h hp k1 hm k2
  · rcases h10 with rfl | ⟨k, rfl, k1, k2⟩
    · exact Nat.zero_le _
    · obtain ⟨p, hp, hm⟩ := mass_pair h hQ hn hy hz hk (ρ := 0.975499) (by norm_num) (by norm_num)
      exact count_of h hp k1 hm k2

end EveryDirection
