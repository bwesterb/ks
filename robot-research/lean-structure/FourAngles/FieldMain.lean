import FourAngles.FieldCore
import FourAngles.Partition

/-!
# Two bases next to a fixed group need at most one square root: main theorems (math-model 057zzr)

First for four fixed `K`-rays `p, q, s, t` with `Clean p q s t`; `clean_of_partition` says that the forced ones of an exceptional partition of
a smallest system are clean.  Then `one_square_root` for the whole system.
-/

open scoped InnerProductSpace Topology
open TriangleRules ThreeSquares LinearRelations Polynomial Filter

namespace FourAngles

variable {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E} {p q s t : E}

/-- **A quartic over `K` decides which directions `x` occur** (section 2).  The first conic without the point `p` is parametrised by
`X(T) = T² X₂ + T X₁ + X₀`, with vectors over `K`, `X₂` on the ray `p` and `X₀` on the ray `q`; every direction once.  `X(T)` is the first ray
of a placement exactly if `d(T) ≤ 0`.  `d` has degree 4 and is positive at `q` (`T = 0`) and at `p` (`T = ∞`: the leading coefficient). -/
theorem quartic_decides (hG : GramIn K b) (hp : IsKRay K b p) (hq : IsKRay K b q) (hs : IsKRay K b s) (ht : IsKRay K b t)
    (h : Clean p q s t) : ∃ (d : K[X]) (X₂ X₁ X₀ : E), d.natDegree = 4 ∧ 0 < (d.leadingCoeff : ℝ) ∧ 0 < aeval (0 : ℝ) d ∧
      (∀ i, b.repr X₂ i ∈ K ∧ b.repr X₁ i ∈ K ∧ b.repr X₀ i ∈ K) ∧ (∃ r : ℝ, X₂ = r • p) ∧ (∃ r : ℝ, X₀ = r • q) ∧
      (∀ T : ℝ, T ^ 2 • X₂ + T • X₁ + X₀ ≠ 0) ∧
      (∀ T T' r : ℝ, T' ^ 2 • X₂ + T' • X₁ + X₀ = r • (T ^ 2 • X₂ + T • X₁ + X₀) → T' = T) ∧
      (∀ F G, Placement p q s t F G → ∃ T r : ℝ, F 0 = r • (T ^ 2 • X₂ + T • X₁ + X₀)) ∧
      ∀ T : ℝ, (∃ F G, Placement p q s t F G ∧ ∃ r : ℝ, F 0 = r • (T ^ 2 • X₂ + T • X₁ + X₀)) ↔ aeval T d ≤ 0 := by
  obtain ⟨p', q', s', t', kp, kq, ks, kt, h', E, ⟨a, ea⟩, ⟨c, ec⟩⟩ := reduce hp hq hs ht h
  rw [E]
  obtain ⟨p0, q0, s0, t0⟩ := h'.ne
  obtain ⟨k, k0, hk⟩ := exists_scale hG kp kq p0 q0 h'.pq'
  obtain ⟨d, d4, dl, hd⟩ := exists_quartic hG kp kq ks kt h' k0 hk
  have hX : ∀ T : ℝ, T ^ 2 • ((⟪p', q'⟫_ℝ * k ^ 2) • p') + T • (k • cr p' q') + q' = par p' q' k T := fun T => by
    rw [par, smul_smul, mul_comm (T ^ 2)]
  have k2 := scale_sq hG kp kq p0 h'.pq' hk
  have key : ∀ T : ℝ, (∃ F G, Placement p' q' s' t' F G ∧ ∃ r : ℝ, F 0 = r • par p' q' k T) ↔ aeval T d ≤ 0 := fun T => by
    rw [hd]
    constructor
    · rintro ⟨F, G, P, r, e⟩
      have := dual_nonpos (P.bases.g_ne 0) P.bases.xy (P.data h').2.1
      rw [e, dual_smul] at this
      have r0 : r ≠ 0 := by rintro rfl; exact P.bases.f_ne 0 (by rw [e, zero_smul])
      by_contra hcon
      linarith [mul_pos (sq_pos_of_ne_zero r0) (not_le.1 hcon)]
    · intro hT
      obtain ⟨y, y0, xy, hy⟩ := exists_second (par_ne p0 h'.pq' T) hT
      obtain ⟨F, G, P, hF, -⟩ := exists_placement h' (par_ne p0 h'.pq' T) y0 xy (par_con T) hy
      exact ⟨F, G, P, _, hF⟩
  refine ⟨d, (⟪p', q'⟫_ℝ * k ^ 2) • p', k • cr p' q', q', d4, dl, ?_, fun i => ⟨kp.smul (K.mul_mem (kp.inner hG kq) k2) i, hk i, kq i⟩,
    ⟨⟪p', q'⟫_ℝ * k ^ 2 * a, by rw [ea, smul_smul]⟩, ⟨c, ec⟩, fun T => by rw [hX]; exact par_ne p0 h'.pq' T,
    fun T T' r e => by rw [hX, hX] at e; exact par_inj p0 h'.pq' k0 e, fun F G P => ?_, fun T => by simp only [hX]; exact key T⟩
  · by_contra hn
    obtain ⟨F, G, P, r, e⟩ := (key 0).2 (not_lt.1 hn)
    refine (h'.no_meet F G P).2.1 r ?_
    rw [e, ← hX]; simp
  · obtain ⟨T, r, -, e⟩ := par_surj h'.pq p0 h'.pq' k0 (P.bases.f_ne 0) (P.data h').1 (h'.no_meet F G P).1
    exact ⟨T, r, by rw [hX]; exact e⟩

/-- **The alternative** (section 3): a placement is isolated and all six rays lie over `K(√D)`, or there are placements arbitrarily near,
with another first base, not isolated themselves, with the first base over `K` and the second over some `K(√D)`. -/
theorem placement_alternative (hG : GramIn K b) (hp : IsKRay K b p) (hq : IsKRay K b q) (hs : IsKRay K b s) (ht : IsKRay K b t)
    (h : Clean p q s t) {F G : Fin 3 → E} (P : Placement p q s t F G) :
    (Isolated p q s t F G ∧ ∃ D ∈ K, 0 ≤ D ∧ ∀ i, IsKRay (rootsField K {D}) b (F i) ∧ IsKRay (rootsField K {D}) b (G i)) ∨
    ∀ ε > 0, ∃ F' G', Placement p q s t F' G' ∧ Near ε F G F' G' ∧ F' ≠ F ∧ ¬Isolated p q s t F' G' ∧ (∀ i, IsKRay K b (F' i)) ∧
      ∃ D ∈ K, 0 ≤ D ∧ ∀ i, IsKRay (rootsField K {D}) b (G' i) := by
  obtain ⟨p', q', s', t', kp, kq, ks, kt, h', E, -, -⟩ := reduce hp hq hs ht h
  simp only [Isolated, E] at P ⊢
  obtain ⟨p0, q0, s0, t0⟩ := h'.ne
  obtain ⟨k, k0, hk⟩ := exists_scale hG kp kq p0 q0 h'.pq'
  obtain ⟨d, d4, -, hd⟩ := exists_quartic hG kp kq ks kt h' k0 hk
  obtain ⟨T, r, r0, e⟩ := par_surj h'.pq p0 h'.pq' k0 (P.bases.f_ne 0) (P.data h').1 (h'.no_meet F G P).1
  by_cases hf : ∃ᶠ T in 𝓝 T, aeval T d < 0
  · right
    intro ε hε
    obtain ⟨F', G', P', N, ne, h1, h2, T', r', r1, e', neg⟩ := case_moving hG h' kp kq ks kt hk hd k0 P r0 e hf hε
    refine ⟨F', G', P', N, ne, ?_, h1, h2⟩
    rintro ⟨-, δ, δ0, H⟩
    have cd : Continuous fun T : ℝ => aeval T d := d.continuous_aeval
    have ev : ∀ᶠ T in 𝓝 T', aeval T d < 0 := cd.continuousAt.eventually_lt continuousAt_const neg
    obtain ⟨F'', G'', P'', N'', ne'', -⟩ := case_moving hG h' kp kq ks kt hk hd k0 P' r1 e' ev.frequently δ0
    exact ne'' (H F'' G'' P'' N'').1
  · left
    obtain ⟨z, z', I⟩ := case_isolated h' hd k0 d4 P r0 e hf
    obtain ⟨D, D1, D2, D3⟩ := multiple_root d4 z z'
    exact ⟨I, D, D1, D2, isolated_field hG h' kp kq ks kt hk P r0 e (by rw [← hd]; exact z) D3⟩

/-- **An isolated placement is defined over an extension of degree at most two.** -/
theorem isolated_degree (hG : GramIn K b) (hp : IsKRay K b p) (hq : IsKRay K b q) (hs : IsKRay K b s) (ht : IsKRay K b t)
    (h : Clean p q s t) {F G : Fin 3 → E} (hI : Isolated p q s t F G) :
    ∃ D ∈ K, 0 ≤ D ∧ ∀ i, IsKRay (rootsField K {D}) b (F i) ∧ IsKRay (rootsField K {D}) b (G i) := by
  rcases placement_alternative hG hp hq hs ht h hI.1 with ⟨-, h⟩ | H
  · exact h
  · obtain ⟨-, ε, ε0, U⟩ := hI
    obtain ⟨F', G', P', N, ne, -⟩ := H ε ε0
    exact absurd (U F' G' P' N).1 ne

/-- **At most two isolated placements**, as sets of six rays: among any three some two agree. -/
theorem isolated_two (h : Clean p q s t) {F G : Fin 3 → Fin 3 → E} (hI : ∀ n, Isolated p q s t (F n) (G n)) :
    ∃ m n, m ≠ n ∧ SameRays (F m) (G m) (F n) (G n) := by
  -- over the field of the real numbers itself
  let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hG : GramIn ⊤ B := fun _ _ => trivial
  obtain ⟨p0, q0, s0, t0⟩ := h.ne
  have kv : ∀ v : E, KVec ⊤ B v := fun v i => trivial
  obtain ⟨k, k0, hk⟩ := exists_scale hG (kv p) (kv q) p0 q0 h.pq'
  obtain ⟨d, d4, -, hd⟩ := exists_quartic hG (kv p) (kv q) (kv s) (kv t) h k0 hk
  have ex : ∀ n, ∃ T r : ℝ, r ≠ 0 ∧ F n 0 = r • par p q k T ∧ aeval T d = 0 ∧ aeval T (derivative d) = 0 := fun n => by
    obtain ⟨P, ε, ε0, U⟩ := hI n
    obtain ⟨T, r, r0, e⟩ := par_surj h.pq p0 h.pq' k0 (P.bases.f_ne 0) (P.data h).1 (h.no_meet _ _ P).1
    have hf : ¬∃ᶠ T in 𝓝 T, aeval T d < 0 := fun hf => by
      obtain ⟨F', G', P', N, ne, -⟩ := case_moving hG h (kv p) (kv q) (kv s) (kv t) hk hd k0 P r0 e hf ε0
      exact ne (U F' G' P' N).1
    obtain ⟨z, z', -⟩ := case_isolated h hd k0 d4 P r0 e hf
    exact ⟨T, r, r0, e, z, z'⟩
  choose T r r0 e z z' using ex
  obtain ⟨m, n, hmn, hT⟩ := two_multiple d4 z z'
  obtain ⟨S1, S2⟩ := same_rays h (hI m).1 (hI n).1 (by rw [e, dual_smul, ← hd, z, mul_zero]) ⟨r n * (r m)⁻¹, by
    rw [e, e m, ← hT, smul_smul, mul_assoc, inv_mul_cancel₀ (r0 m), mul_one]⟩
  exact ⟨m, n, hmn, fun i => unit_sign ((hI m).1.F_unit i) ((hI n).1.F_unit i) (S1 i),
    fun i => unit_sign ((hI m).1.G_unit i) ((hI n).1.G_unit i) (S2 i)⟩

/-- **Density**: near every placement that is not isolated there are placements, not isolated, with the first base over `K` and the second
over an extension of degree at most two. -/
theorem dense_placements (hG : GramIn K b) (hp : IsKRay K b p) (hq : IsKRay K b q) (hs : IsKRay K b s) (ht : IsKRay K b t)
    (h : Clean p q s t) {F G : Fin 3 → E} (P : Placement p q s t F G) (hI : ¬Isolated p q s t F G) {ε : ℝ} (hε : 0 < ε) :
    ∃ F' G', Placement p q s t F' G' ∧ Near ε F G F' G' ∧ ¬Isolated p q s t F' G' ∧ (∀ i, IsKRay K b (F' i)) ∧
      ∃ D ∈ K, 0 ≤ D ∧ ∀ i, IsKRay (rootsField K {D}) b (G' i) := by
  rcases placement_alternative hG hp hq hs ht h P with ⟨h, -⟩ | H
  · exact absurd h hI
  · obtain ⟨F', G', P', N, -, h1, h2, h3⟩ := H ε hε
    exact ⟨F', G', P', N, h1, h2, h3⟩

/-! ### The whole system -/

variable {V : Type} [Fintype V] {x : V → E} {S : Set V} {f g : Fin 3 → V} {p q s t : V}

omit [Fintype V] in
/-- The unit vectors of the two bases of the system itself form a placement. -/
theorem self_placement (h : ExceptionalPartition x S f g p q s t) :
    Placement (x p) (x q) (x s) (x t) (fun i => nz (x (f i))) (fun i => nz (x (g i))) := by
  have B := h.bases
  exact ⟨⟨fun i => unit_ne (norm_nz (B.f_ne i)), fun i => unit_ne (norm_nz (B.g_ne i)), fun i j hij => inner_nz_zero (B.f_orth i j hij),
    fun i j hij => inner_nz_zero (B.g_orth i j hij), inner_nz_zero B.xy, perp_nz B.pu, perp_nz B.qv, perp_nz B.sw, perp_nz B.tz⟩,
    fun i => norm_nz (B.f_ne i), fun i => norm_nz (B.g_ne i)⟩

/-- **One square root.**  A smallest system with an exceptional partition, the rays of the large group `S` over `K`.  Then for every `ε > 0`
there is a smallest system `y` with the same large group, all prescribed right angles, no right angle that `x` does not have, whose two bases
are `ε`-near to those of `x`, and all rays over `K(√D)` for some `D ≥ 0` in `K`.
If all right angles of `x` are prescribed (as in 072c), then `y` has exactly the right angles of `x`. -/
theorem one_square_root (hx : IsSmallestKS x) (h : ExceptionalPartition x S f g p q s t) (hG : GramIn K b)
    (hS : ∀ v ∈ S, IsKRay K b (x v)) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : V → E, IsSmallestKS y ∧ (∀ v ∈ S, y v = x v) ∧ ExceptionalPartition y S f g p q s t ∧
      (∀ v w, v ≠ w → ⟪y v, y w⟫_ℝ = 0 → ⟪x v, x w⟫_ℝ = 0) ∧
      ((∀ v w, v ≠ w → ⟪x v, x w⟫_ℝ = 0 → Prescribed x S f g p q s t v w ∨ Prescribed x S f g p q s t w v) → orthGraph y = orthGraph x) ∧
      (∀ i, ‖y (f i) - nz (x (f i))‖ < ε ∧ ‖y (g i) - nz (x (g i))‖ < ε) ∧
      ∃ D ∈ K, 0 ≤ D ∧ ∀ v, IsKRay (rootsField K {D}) b (y v) := by
  classical
  have C := clean_of_partition hx h
  have P := self_placement h
  obtain ⟨⟨fp, hp⟩, ⟨fq, hq⟩, ⟨fs, hs⟩, ⟨ft, ht⟩⟩ := h.forced
  -- the system belonging to a placement
  let Y : (Fin 3 → E) × (Fin 3 → E) → V → E := fun z v => adj x S (Sum.elim z.1 z.2) (h.equiv.symm v)
  have YS : ∀ z, ∀ v ∈ S, Y z v = x v := fun z v hv => by
    have : h.equiv.symm v = Sum.inl ⟨v, hv⟩ := by rw [Equiv.symm_apply_eq]; rfl
    simp only [Y, this, adj, Sum.elim_inl]
  have Yf : ∀ z i, Y z (f i) = z.1 i := fun z i => by
    have : h.equiv.symm (f i) = Sum.inr (Sum.inl i) := by rw [Equiv.symm_apply_eq]; rfl
    simp only [Y, this, adj, Sum.elim_inr, Sum.elim_inl]
  have Yg : ∀ z i, Y z (g i) = z.2 i := fun z i => by
    have : h.equiv.symm (g i) = Sum.inr (Sum.inr i) := by rw [Equiv.symm_apply_eq]; rfl
    simp only [Y, this, adj, Sum.elim_inr]
  have Yc : ∀ v, Continuous fun z => Y z v := fun v => by
    rcases h.cover v with hv | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [fun z => YS z v hv]; exact continuous_const
    · simp only [Yf]; exact (continuous_apply i).comp continuous_fst
    · simp only [Yg]; exact (continuous_apply i).comp continuous_snd
  -- the vectors of `x`, those outside `S` made unit vectors
  set z₀ : (Fin 3 → E) × (Fin 3 → E) := (fun i => nz (x (f i)), fun i => nz (x (g i))) with hz₀
  have Y0 : ∀ v, ∃ r : ℝ, r ≠ 0 ∧ Y z₀ v = r • x v := fun v => by
    have n : ∀ v, ‖x v‖⁻¹ ≠ 0 := fun v => inv_ne_zero (norm_ne_zero_iff.2 (hx.ks.ne_zero v))
    rcases h.cover v with hv | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨1, one_ne_zero, by rw [YS _ v hv, one_smul]⟩
    · exact ⟨_, n _, by rw [Yf]; rfl⟩
    · exact ⟨_, n _, by rw [Yg]; rfl⟩
  -- near `z₀` no new right angle appears
  have ev : ∀ᶠ z in 𝓝 z₀, ∀ v w, ⟪x v, x w⟫_ℝ ≠ 0 → ⟪Y z v, Y z w⟫_ℝ ≠ 0 := by
    rw [eventually_all]; intro v; rw [eventually_all]; intro w
    by_cases o : ⟪x v, x w⟫_ℝ = 0
    · exact Eventually.of_forall fun z hn => absurd o hn
    · have : ContinuousAt (fun z => ⟪Y z v, Y z w⟫_ℝ) z₀ := ((Yc v).inner (Yc w)).continuousAt
      filter_upwards [this.eventually_ne (by
        obtain ⟨r, r0, e⟩ := Y0 v; obtain ⟨r', r0', e'⟩ := Y0 w
        rw [e, e', real_inner_smul_left, real_inner_smul_right]
        exact mul_ne_zero r0 (mul_ne_zero r0' o))] with z hz _
      exact hz
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 ev
  -- the placement
  obtain ⟨F, G, PF, N, D, D1, D2, D3⟩ : ∃ F G, Placement (x p) (x q) (x s) (x t) F G ∧ Near (min δ ε) z₀.1 z₀.2 F G ∧
      ∃ D ∈ K, 0 ≤ D ∧ ∀ i, IsKRay (rootsField K {D}) b (F i) ∧ IsKRay (rootsField K {D}) b (G i) := by
    have m0 : 0 < min δ ε := lt_min δ0 hε
    rcases placement_alternative hG (hS p fp) (hS q fq) (hS s fs) (hS t ft) C P with ⟨-, H⟩ | H
    · exact ⟨_, _, P, ⟨fun i => by simpa [hz₀] using m0, fun i => by simpa [hz₀] using m0⟩, H⟩
    · obtain ⟨F, G, h1, h2, -, -, h3, D, D1, D2, D3⟩ := H _ m0
      exact ⟨F, G, h1, h2, D, D1, D2, fun i => ⟨ray_mono (fun r hr => mem_roots hr) (h3 i), D3 i⟩⟩
  have near : dist (F, G) z₀ < δ := by
    rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff δ0, dist_pi_lt_iff δ0]
    exact ⟨fun i => by rw [dist_eq_norm]; exact (N.1 i).trans_le (min_le_left _ _),
      fun i => by rw [dist_eq_norm]; exact (N.2 i).trans_le (min_le_left _ _)⟩
  have NO := hδ near
  set y := Y (F, G) with hy
  have B := PF.bases
  -- `y` is a system
  have ks : IsKS y := by
    refine ⟨fun v => ?_, fun v w hvw => ?_, fun c hc => ?_⟩
    · rcases h.cover v with hv | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [hy, YS _ v hv]; exact hx.ks.ne_zero v
      · rw [hy, Yf]; exact B.f_ne i
      · rw [hy, Yg]; exact B.g_ne i
    · exact no_coincidence hx h.card ⟨fp, hp⟩ ⟨fq, hq⟩ ⟨fs, hs⟩ ⟨ft, ht⟩ B _ _ (h.equiv.symm.injective.ne hvw)
    · obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := noCol_two hx.ks.ne_zero ⟨fp, hp⟩ ⟨fq, hq⟩ ⟨fs, hs⟩ ⟨ft, ht⟩ B
        (h.equiv ⁻¹' c) (fun v hv w hw hvw => by
          have := hc _ hv _ hw (h.equiv.injective.ne hvw)
          simpa only [hy, Y, Equiv.symm_apply_apply] using this)
      exact ⟨h.equiv u, h.equiv v, h.equiv w, h.equiv.injective.ne h1, h.equiv.injective.ne h2, h.equiv.injective.ne h3,
        by simpa only [hy, Y, Equiv.symm_apply_apply] using h4, by simpa only [hy, Y, Equiv.symm_apply_apply] using h5,
        by simpa only [hy, Y, Equiv.symm_apply_apply] using h6, h7, h8, h9⟩
  have yS : ∀ v ∈ S, y v = x v := YS _
  have yf : ∀ i, y (f i) = F i := Yf _
  have yg : ∀ i, y (g i) = G i := Yg _
  have Bs : TwoBases (y p) (y q) (y s) (y t) (y ∘ f) (y ∘ g) := by
    rw [yS p fp, yS q fq, yS s fs, yS t ft, show y ∘ f = F from funext yf, show y ∘ g = G from funext yg]; exact B
  have fo : ∀ {v}, ForcedOneIn x S v → ForcedOneIn y S v := fun ⟨hv, H⟩ => ⟨hv, fun c hc => H c ⟨hc.subset, fun v hv w hw hvw => by
      have := hc.not_orth v hv w hw hvw
      rwa [BowTies.Orth, yS v (hc.subset hv), yS w (hc.subset hw)] at this,
    fun T hT hTS => hc.meets T (fun i j hij => by
      have := hT i j hij
      rw [BowTies.Orth, yS _ (hTS i), yS _ (hTS j)]; exact this) hTS⟩⟩
  have Ey : ExceptionalPartition y S f g p q s t := ⟨h.cover, h.f_out, h.g_out, h.f_inj, h.g_inj, h.apart,
    ⟨fo ⟨fp, hp⟩, fo ⟨fq, hq⟩, fo ⟨fs, hs⟩, fo ⟨ft, ht⟩⟩, h.different, Bs⟩
  have back : ∀ v w, v ≠ w → ⟪y v, y w⟫_ℝ = 0 → ⟪x v, x w⟫_ℝ = 0 := fun v w _ o => by
    by_contra hn; exact NO v w hn o
  have pre : ∀ {v w}, Prescribed x S f g p q s t v w → ⟪y v, y w⟫_ℝ = 0 := by
    intro v w hv
    rcases hv with ⟨h1, h2, o⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [yS v h1, yS w h2]; exact o
    · exact Bs.f_orth i j hij
    · exact Bs.g_orth i j hij
    exacts [Bs.xy, Bs.pu, Bs.qv, Bs.sw, Bs.tz]
  refine ⟨y, ⟨ks, hx.least⟩, yS, Ey, back, fun all => ?_, fun i => ⟨?_, ?_⟩, D, D1, D2, fun v => ?_⟩
  · ext v w
    rw [orthGraph_adj, orthGraph_adj]
    refine ⟨fun ⟨hvw, o⟩ => ⟨hvw, back v w hvw o⟩, fun ⟨hvw, o⟩ => ⟨hvw, ?_⟩⟩
    rcases all v w hvw o with H | H
    · exact pre H
    · exact sw (pre H)
  · rw [yf]; exact (N.1 i).trans_le (min_le_right _ _)
  · rw [yg]; exact (N.2 i).trans_le (min_le_right _ _)
  · rcases h.cover v with hv | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [yS v hv]; exact ray_mono (fun r hr => mem_roots hr) (hS v hv)
    · rw [yf]; exact (D3 i).1
    · rw [yg]; exact (D3 i).2

end FourAngles
