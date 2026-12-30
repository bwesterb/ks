import NoFourTies.Statement
import StrictOrder.Order

/-! # The sign test -/

open scoped InnerProductSpace
open TriangleRules

namespace NoFourTies

set_option linter.deprecated false

section
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {V : Type*} {G : SimpleGraph V} {x : V → F}

/-- 1 for a negative number, 0 otherwise. -/
noncomputable def sg (r : ℝ) : ZMod 2 := if r < 0 then 1 else 0

theorem sg_mul {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) : sg (r * s) = sg r + sg s := by
  have two : (1 : ZMod 2) + 1 = 0 := by decide
  unfold sg
  rcases lt_or_gt_of_ne hr with h | h <;> rcases lt_or_gt_of_ne hs with k | k
  · rw [if_neg (mul_pos_of_neg_of_neg h k).not_gt, if_pos h, if_pos k, two]
  · rw [if_pos (mul_neg_of_neg_of_pos h k), if_pos h, if_neg k.not_gt, add_zero]
  · rw [if_pos (mul_neg_of_pos_of_neg h k), if_neg h.not_gt, if_pos k, zero_add]
  · rw [if_neg (mul_pos h k).not_gt, if_neg h.not_gt, if_neg k.not_gt, add_zero]

/-- A nonzero vector orthogonal to two given ones. -/
theorem exists_normal (hd : Module.finrank ℝ F = 3) (u v : F) : ∃ n : F, n ≠ 0 ∧ ⟪u, n⟫_ℝ = 0 ∧ ⟪v, n⟫_ℝ = 0 := by
  have : FiniteDimensional ℝ F := FiniteDimensional.of_finrank_pos (by omega)
  let S : Submodule ℝ F := Submodule.span ℝ {u, v}
  have hS : Module.finrank ℝ S ≤ 2 := by
    classical
    have := finrank_span_finset_le_card (R := ℝ) (M := F) (insert u (singleton v) : Finset F)
    rw [Finset.coe_pair] at this
    exact this.trans Finset.card_le_two
  have h1 := S.finrank_add_finrank_orthogonal
  have hne : Sᗮ ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at h1; omega
  obtain ⟨n, hn, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨n, h0, hn u (Submodule.subset_span (by simp)), hn v (Submodule.subset_span (by simp))⟩

/-- `u ⟂ v`, `n` normal to both, `a ⟂ u`, `a` not on the line of `v`: `a = α v + β n`, `β ≠ 0`. -/
theorem normal_coord (hd : Module.finrank ℝ F = 3) {u v n a : F} (hu : u ≠ 0) (hv : v ≠ 0) (hn : n ≠ 0)
    (uv : ⟪u, v⟫_ℝ = 0) (un : ⟪u, n⟫_ℝ = 0) (vn : ⟪v, n⟫_ℝ = 0) (ua : ⟪u, a⟫_ℝ = 0)
    (hav : ∀ r : ℝ, a ≠ r • v) : ∃ α β : ℝ, a = α • v + β • n ∧ β ≠ 0 := by
  obtain ⟨α, β, h⟩ := StrictOrder.in_plane (𝕜 := ℝ) (b := ![u, v, n]) (v := a) (i := 1) (j := 2) (by simp [hd])
    (by intro i; fin_cases i <;> simp [hu, hv, hn])
    (by
      intro i j hij
      have uv' := (real_inner_comm u v).trans uv
      have un' := (real_inner_comm u n).trans un
      have vn' := (real_inner_comm v n).trans vn
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption)
    (by decide)
    (by
      intro k h1 h2
      fin_cases k
      · exact ua
      · exact absurd rfl h1
      · exact absurd rfl h2)
  refine ⟨α, β, h, ?_⟩
  rintro rfl
  exact hav α (by simpa using h)

/-- The first kind of equation. -/
theorem four_sum (hd : Module.finrank ℝ F = 3) {u v a a' b b' : F} (hu : u ≠ 0) (hv : v ≠ 0)
    (uv : ⟪u, v⟫_ℝ = 0) (ua : ⟪u, a⟫_ℝ = 0) (ua' : ⟪u, a'⟫_ℝ = 0) (vb : ⟪v, b⟫_ℝ = 0) (vb' : ⟪v, b'⟫_ℝ = 0)
    (ha : ∀ r : ℝ, a ≠ r • v) (ha' : ∀ r : ℝ, a' ≠ r • v) (hb : ∀ r : ℝ, b ≠ r • u) (hb' : ∀ r : ℝ, b' ≠ r • u) :
    sg ⟪a, b⟫_ℝ + sg ⟪a, b'⟫_ℝ + sg ⟪a', b⟫_ℝ + sg ⟪a', b'⟫_ℝ = 0 := by
  obtain ⟨n, hn, un, vn⟩ := exists_normal hd u v
  have vu := (real_inner_comm u v).trans uv
  have nu := (real_inner_comm u n).trans un
  have nn : 0 < ⟪n, n⟫_ℝ := real_inner_self_pos.2 hn
  obtain ⟨_, p, e1, hp⟩ := normal_coord hd hu hv hn uv un vn ua ha
  obtain ⟨_, p', e2, hp'⟩ := normal_coord hd hu hv hn uv un vn ua' ha'
  obtain ⟨_, q, e3, hq⟩ := normal_coord hd hv hu hn vu vn un vb hb
  obtain ⟨_, q', e4, hq'⟩ := normal_coord hd hv hu hn vu vn un vb' hb'
  have key : ∀ α β γ δ : ℝ, β ≠ 0 → δ ≠ 0 →
      sg ⟪α • v + β • n, γ • u + δ • n⟫_ℝ = sg β + sg δ + sg ⟪n, n⟫_ℝ := by
    intro α β γ δ h1 h2
    have : ⟪α • v + β • n, γ • u + δ • n⟫_ℝ = β * δ * ⟪n, n⟫_ℝ := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, vu, vn, nu]
      ring
    rw [this, sg_mul (mul_ne_zero h1 h2) nn.ne', sg_mul h1 h2]
  rw [e1, e2, e3, e4, key _ _ _ _ hp hq, key _ _ _ _ hp hq', key _ _ _ _ hp' hq, key _ _ _ _ hp' hq']
  generalize sg p = A; generalize sg p' = B; generalize sg q = C; generalize sg q' = D
  generalize sg ⟪n, n⟫_ℝ = N
  revert A B C D N; decide

/-- The second kind of equation. -/
theorem base_sum (hd : Module.finrank ℝ F = 3) {u v a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (uv : ⟪u, v⟫_ℝ = 0) (ab : ⟪a, b⟫_ℝ = 0) (ac : ⟪a, c⟫_ℝ = 0) (bc : ⟪b, c⟫_ℝ = 0) (cu : ⟪c, u⟫_ℝ = 0)
    (hua : ∀ r : ℝ, u ≠ r • a) (hub : ∀ r : ℝ, u ≠ r • b) (hvc : ∀ r : ℝ, v ≠ r • c) :
    sg ⟪u, a⟫_ℝ + sg ⟪v, a⟫_ℝ + sg ⟪u, b⟫_ℝ + sg ⟪v, b⟫_ℝ = 1 := by
  have ca := (real_inner_comm a c).trans ac
  have cb := (real_inner_comm b c).trans bc
  have ba := (real_inner_comm a b).trans ab
  have aa : 0 < ⟪a, a⟫_ℝ := real_inner_self_pos.2 ha
  have bb : 0 < ⟪b, b⟫_ℝ := real_inner_self_pos.2 hb
  obtain ⟨α, β, hu, hβ⟩ := normal_coord hd hc ha hb ca cb ab cu hua
  have hα : α ≠ 0 := by rintro rfl; exact hub β (by simpa using hu)
  have ea : ⟪u, a⟫_ℝ = α * ⟪a, a⟫_ℝ := by
    rw [hu, inner_add_left, real_inner_smul_left, real_inner_smul_left, ba]; ring
  have eb : ⟪u, b⟫_ℝ = β * ⟪b, b⟫_ℝ := by
    rw [hu, inner_add_left, real_inner_smul_left, real_inner_smul_left, ab]; ring
  have e : α * ⟪v, a⟫_ℝ + β * ⟪v, b⟫_ℝ = 0 := by
    have := uv
    rw [hu, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm v a, real_inner_comm v b] at this
    exact this
  have hva : ⟪v, a⟫_ℝ ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_add] at e
    have hvb := (mul_eq_zero.1 e).resolve_left hβ
    obtain ⟨γ, δ, hv, hδ⟩ := normal_coord hd ha hc hb ac ab cb ((real_inner_comm v a).trans h0) hvc
    rw [hv, inner_add_left, real_inner_smul_left, real_inner_smul_left, cb, mul_zero, zero_add] at hvb
    exact (mul_ne_zero hδ bb.ne') hvb
  have hvb : ⟪v, b⟫_ℝ ≠ 0 := by
    intro h0
    rw [h0, mul_zero, add_zero] at e
    exact hva ((mul_eq_zero.1 e).resolve_left hα)
  rw [ea, eb]
  have s1 := sg_mul hα hva
  have s2 := sg_mul hβ hvb
  rw [sg_mul hα aa.ne', sg_mul hβ bb.ne']
  have za : sg ⟪a, a⟫_ℝ = 0 := if_neg aa.not_gt
  have zb : sg ⟪b, b⟫_ℝ = 0 := if_neg bb.not_gt
  have s3 : sg (α * ⟪v, a⟫_ℝ) + sg (β * ⟪v, b⟫_ℝ) = 1 := by
    have h1 := mul_ne_zero hα hva
    unfold sg
    rcases lt_or_gt_of_ne h1 with h | h
    · rw [if_pos h, if_neg (by linarith), add_zero]
    · rw [if_neg (by linarith), if_pos (by linarith), zero_add]
  rw [za, zb, add_zero, add_zero]
  rw [s1, s2] at s3
  rw [← s3]; ring

/-- **The signs of a placement solve the equations**, in every 3-dimensional real inner product space. -/
theorem signRules (hd : Module.finrank ℝ F = 3) (hx : StrictOrder.Embeds ℝ G x) :
    SignRules G fun a b => sg ⟪x a, x b⟫_ℝ where
  self a := if_neg (real_inner_self_nonneg).not_gt
  symm a b := by rw [real_inner_comm]
  four u v a a' b b' uv ua hav ua' hav' vb hbu vb' hbu' :=
    four_sum hd (hx.ne_zero u) (hx.ne_zero v) (hx.orth _ _ uv) (hx.orth _ _ ua) (hx.orth _ _ ua') (hx.orth _ _ vb)
      (hx.orth _ _ vb') (hx.not_parallel _ _ hav.symm) (hx.not_parallel _ _ hav'.symm)
      (hx.not_parallel _ _ hbu.symm) (hx.not_parallel _ _ hbu'.symm)
  base u v a b c uv ab ac bc hua hub _ _ hvc uc :=
    base_sum hd (hx.ne_zero a) (hx.ne_zero b) (hx.ne_zero c) (hx.orth _ _ uv) (hx.orth _ _ ab) (hx.orth _ _ ac)
      (hx.orth _ _ bc) (hx.orth _ _ uc.symm) (hx.not_parallel _ _ hua.symm) (hx.not_parallel _ _ hub.symm)
      (hx.not_parallel _ _ hvc.symm)

end

theorem signTest : SignTest := by
  rintro V G h ⟨x, hx⟩
  exact h ⟨_, signRules (F := E) (by simp) (StrictOrder.embeds_iff.2 hx)⟩

end NoFourTies
