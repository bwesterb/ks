import SevenStarts.Listed
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Real or complex 3-space: at most `(n-3)/3` further starts, any number of rays

Eight for 29 rays, nine for 30 (math-model 034, "over both ℝ and ℂ").  Only the graph lemma is used.
-/

open scoped InnerProductSpace

namespace SevenStarts

open Classical NoFourfold

section
variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Two different lines of a real or complex 3-space have one common perpendicular. -/
theorem perp_unique (h3 : Module.finrank 𝕜 H = 3) {a b c d : H} (hb : b ≠ 0) (ha : a ≠ 0)
    (hbd : ∀ r : 𝕜, d ≠ r • b) (ba : ⟪b, a⟫_𝕜 = 0) (da : ⟪d, a⟫_𝕜 = 0) (bc : ⟪b, c⟫_𝕜 = 0)
    (dc : ⟪d, c⟫_𝕜 = 0) : ∃ r : 𝕜, c = r • a := by
  have : FiniteDimensional 𝕜 H := Module.finite_of_finrank_pos (by omega)
  have li : LinearIndependent 𝕜 ![b, d] :=
    (LinearIndependent.pair_iff' hb).2 fun r h => hbd r h.symm
  set W := Submodule.span 𝕜 (Set.range ![b, d]) with hW
  have w2 : Module.finrank 𝕜 W = 2 := by rw [hW, finrank_span_eq_card li]; simp
  have w1 : Module.finrank 𝕜 Wᗮ = 1 := by
    have := W.finrank_add_finrank_orthogonal; omega
  have mem : ∀ z : H, ⟪b, z⟫_𝕜 = 0 → ⟪d, z⟫_𝕜 = 0 → z ∈ Wᗮ := by
    intro z h1 h2
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv => by
      rw [inner_add_left, hu, hv, add_zero]) (fun r u _ hu => by rw [inner_smul_left, hu, mul_zero]) hu
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact h1
    · exact h2
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' (⟨a, mem a ba da⟩ : Wᗮ)
    (fun h => ha (congrArg Subtype.val h))).1 w1 ⟨c, mem c bc dc⟩
  exact ⟨r, (congrArg Subtype.val hr).symm⟩

/-- The graph of right angles over `𝕜`. -/
def perpGraph (𝕜 : Type*) [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {V : Type*} (x : V → H) : SimpleGraph V where
  Adj v w := v ≠ w ∧ ⟪x v, x w⟫_𝕜 = 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, inner_eq_zero_symm.1 h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem noSquare_perp (h3 : Module.finrank 𝕜 H = 3) {V : Type} {x : V → H} (h0 : ∀ v, x v ≠ 0)
    (hp : ∀ v w, v ≠ w → ∀ r : 𝕜, x w ≠ r • x v) : NoSquare (perpGraph 𝕜 x) := by
  intro a b c d ab bc cd da
  by_contra h
  push Not at h
  obtain ⟨r, hr⟩ := perp_unique (𝕜 := 𝕜) h3 (h0 b) (h0 a) (hp b d h.2) ab.symm.2 da.2 bc.2 cd.symm.2
  exact hp a c h.1 r hr

/-- **At most `(n-3)/3` further starts, all interior, over ℝ and ℂ, for every number `n` of rays.** -/
theorem third_starts (h3 : Module.finrank 𝕜 H = 3) {V : Type} [Fintype V] (x : V → H)
    (h0 : ∀ v, x v ≠ 0) (hp : ∀ v w, v ≠ w → ∀ r : 𝕜, x w ≠ r • x v) {L : SimpleGraph V}
    {T : Finset (Finset V)} (hL : L ≤ perpGraph 𝕜 x) (hT : RayCritical L T) {B : Finset V}
    (hB : (perpGraph 𝕜 x).IsNClique 3 B) : ∃ D : Finset V, 3 * D.card + 3 ≤ Fintype.card V ∧
      (∀ v ∈ D, ∀ b ∈ B, ⟪x v, x b⟫_𝕜 ≠ 0) ∧ ∀ v, Built (perpGraph 𝕜 x) (B ∪ D : Set V) v := by
  obtain ⟨b, -⟩ := Finset.card_pos.1 (by rw [hB.card_eq]; norm_num : 0 < B.card)
  have : Nonempty V := ⟨b⟩
  obtain ⟨D, h1, h2, h4⟩ := interior_starts _ (hT.rich.mono hL) (noSquare_perp h3 h0 hp) B hB
  exact ⟨D, h4, fun v hv b hb h =>
    (h1 v hv).2 b hb ⟨by rintro rfl; exact (h1 v hv).1 hb, h⟩, h2⟩

end

end SevenStarts
