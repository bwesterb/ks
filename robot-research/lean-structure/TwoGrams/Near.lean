import TwoGrams.Isolated

/-!
# 078b, sections 1 to 3: nearby placements

READ THIS.  `near`: for a fixed ray-critical system in which deleting one ray and one edge leaves a connected graph, every sufficiently near placement that is not congruent gives the ranks
nine and ten.  `near_31`: at most 31 rays, with the two hypotheses of 051.  072 is not assumed, it is the library `ThreeContacts`.
-/

open scoped InnerProductSpace Topology
open Filter TriangleRules ThreeSquares RamseyTest

namespace TwoGrams

variable {V : Type} {x y : V → E}

/-- The bases of a graph. -/
abbrev Bases (G : SimpleGraph V) := {b : Fin 3 → V // ∀ k l, k ≠ l → G.Adj (b k) (b l)}

theorem Placement.frame {G : SimpleGraph V} (hy : Placement G y) (b : Bases G) : Frame (y (b.1 0)) (y (b.1 1)) (y (b.1 2)) :=
  ⟨⟨unit_inner (hy.unit _), unit_inner (hy.unit _), unit_inner (hy.unit _)⟩, hy.right _ _ (b.2 0 1 (by decide)), hy.right _ _ (b.2 0 2 (by decide)), hy.right _ _ (b.2 1 2 (by decide))⟩

theorem orient_one {f : Fin 3 → E} (hf : Frame (f 0) (f 1) (f 2)) : orient f = 1 ∨ orient f = -1 := by
  have e := (hf.rot).inner (cr (f 1) (f 2)) (cr (f 1) (f 2))
  rw [inner_cr_left, inner_cr_right, inner_cr_cr, hf.unit.2.1, hf.unit.2.2, hf.orth.2.2] at e
  exact mul_self_eq_one_iff.1 (by unfold orient; linarith)

/-- `x × y` and `x × z` in a frame. -/
theorem Frame.cross' {x y z : E} (h : Frame x y z) : cr x y = ⟪x, cr y z⟫_ℝ • z ∧ cr x z = -(⟪x, cr y z⟫_ℝ • y) := by
  have e1 := h.expand (cr x y)
  have e2 := h.expand (cr x z)
  rw [inner_cr_left, inner_cr_right, zero_smul, zero_smul, zero_add, zero_add] at e1
  rw [inner_cr_left, inner_cr_right, zero_smul, zero_smul, zero_add, add_zero] at e2
  constructor
  · rw [e1]; congr 1; simp only [inner_eq]; simp [cr]; ring
  · rw [e2, ← neg_smul]; congr 1; simp only [inner_eq]; simp [cr]; ring

/-- **Two bases through one ray** (section 2): the symmetric off-diagonal entry vanishes. -/
theorem second_base {α : E →ₗ[ℝ] E} {c : ℝ} {v p q u v' p' q' u' : E} (h : Frame v p q) (h' : Frame v' p' q') (o : ⟪v', cr p' q'⟫_ℝ = ⟪v, cr p q⟫_ℝ) (vu : ⟪v, u⟫_ℝ = 0) (vu' : ⟪v', u'⟫_ℝ = 0)
    (uu : ⟪u, u⟫_ℝ = 1) (uu' : ⟪u', u'⟫_ℝ = 1) (tp : ⟪α p, p'⟫_ℝ = c) (tq : ⟪α q, q'⟫_ℝ = c) (tu : ⟪α u, u'⟫_ℝ = c) (tn : ⟪α (cr v u), cr v' u'⟫_ℝ = c)
    (ne : ⟪p, u⟫_ℝ * ⟪q', u'⟫_ℝ + ⟪q, u⟫_ℝ * ⟪p', u'⟫_ℝ ≠ 0) : ⟪α p, q'⟫_ℝ + ⟪α q, p'⟫_ℝ = 0 := by
  have o2 : ⟪v, cr p q⟫_ℝ * ⟪v, cr p q⟫_ℝ = 1 := by
    rcases orient_one (f := ![v, p, q]) h with e | e
    · change ⟪v, cr p q⟫_ℝ = 1 at e; rw [e]; norm_num
    · change ⟪v, cr p q⟫_ℝ = -1 at e; rw [e]; norm_num
  have e := h.expand u; have e' := h'.expand u'
  rw [vu, zero_smul, zero_add] at e; rw [vu', zero_smul, zero_add] at e'
  obtain ⟨c1, c2⟩ := Frame.cross' h
  obtain ⟨c1', c2'⟩ := Frame.cross' h'
  rw [o] at c1' c2'
  generalize ⟪v, cr p q⟫_ℝ = w at *
  generalize ⟪p, u⟫_ℝ = r at *; generalize ⟪q, u⟫_ℝ = s at *; generalize ⟪p', u'⟫_ℝ = r' at *; generalize ⟪q', u'⟫_ℝ = s' at *
  have n : cr v u = r • w • q - s • w • p := by rw [e, cr_add_right, cr_smul_right, cr_smul_right, c1, c2]; module
  have n' : cr v' u' = r' • w • q' - s' • w • p' := by rw [e', cr_add_right, cr_smul_right, cr_smul_right, c1', c2']; module
  rw [n, n'] at tn
  rw [e, e'] at tu
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, tp, tq] at tu tn
  refine (mul_eq_zero.1 ?_).resolve_left ne
  linear_combination tu - tn + (r * r' * c + s * s' * c - r * s' * ⟪α q, p'⟫_ℝ - s * r' * ⟪α p, q'⟫_ℝ) * o2

/-- Every ray has a third neighbour next to each of its bases, with its completion in the list. -/
def Ready (x : V → E) (f : V → V) (v p q u : V) : Prop := (orthGraph x).Adj v u ∧ u ≠ p ∧ u ≠ q ∧ ((Private x v ∧ u = f v) ∨ ∃ r, OneFailure.Base (orthGraph x) v u r)

theorem exists_ready (hx : IsKS x) {f : V → V} (hf : Choice x f) {v p q : V} (h : OneFailure.Base (orthGraph x) v p q) : ∃ u, Ready x f v p q u := by
  by_cases hp : Private x v
  · obtain ⟨a, nb⟩ := hf v hp
    exact ⟨f v, a, fun e => nb q (e ▸ h), fun e => nb p (e ▸ OneFailure.Base.swap h), Or.inl ⟨hp, rfl⟩⟩
  · unfold Private at hp; push Not at hp
    obtain ⟨a, c, d, e, h1, h2, n1, n2⟩ := hp
    have sq := OneFailure.square_of_ks hx
    have mate : ∀ {p q q' : V}, OneFailure.Base (orthGraph x) v p q → OneFailure.Base (orthGraph x) v p q' → q = q' := fun {p q q'} k k' =>
      AnyDeletion.apex sq k.1 k.2.1.symm k.2.2.symm k'.2.1.symm k'.2.2.symm
    by_cases ay : a = p
    · subst ay; exact ⟨d, h2.1, n1, by rw [mate h h1]; exact n2, Or.inr ⟨e, h2⟩⟩
    by_cases az : a = q
    · subst az; exact ⟨d, h2.1, by rw [mate (OneFailure.Base.swap h) h1]; exact n2, n1, Or.inr ⟨e, h2⟩⟩
    exact ⟨a, h1.1, ay, az, Or.inr ⟨c, h1⟩⟩

/-- At most one rotation is close to the identity on a base that hardly moves. -/
theorem small_of_near {Q : E ≃ₗᵢ[ℝ] E} {f g : Fin 3 → E} (hf : Frame (f 0) (f 1) (f 2)) (hQ : ∀ k, Q (f k) = g k) {ε : ℝ} (near : ∀ k, ‖g k - f k‖ ≤ ε) (p : E) : ‖Q p - p‖ ≤ 3 * ε * ‖p‖ := by
  have e : Q p - p = ⟪f 0, p⟫_ℝ • (g 0 - f 0) + ⟪f 1, p⟫_ℝ • (g 1 - f 1) + ⟪f 2, p⟫_ℝ • (g 2 - f 2) := by
    conv_lhs => rw [hf.expand p]
    simp only [map_add, map_smul, hQ]; module
  have c : ∀ k, ‖f k‖ = 1 → ‖⟪f k, p⟫_ℝ • (g k - f k)‖ ≤ ‖p‖ * ε := fun k u => by
    rw [norm_smul]
    have := abs_real_inner_le_norm (f k) p
    rw [u, one_mul] at this
    exact mul_le_mul this (near k) (norm_nonneg _) (norm_nonneg _)
  have c0 := c 0 (RamseyTest.norm_one_of hf.unit.1); have c1 := c 1 (RamseyTest.norm_one_of hf.unit.2.1); have c2 := c 2 (RamseyTest.norm_one_of hf.unit.2.2)
  rw [e]
  refine (norm_add₃_le).trans ?_
  linarith

/-- **078b, the local theorem**, for a ray-critical system in which deleting one ray and one edge leaves a connected graph: there is a `δ > 0` such that every placement `y` with
`‖y v - x v‖ < δ` for all rays, with the prescribed right angles and not congruent, gives the ranks nine and ten for the list of 078. -/
theorem near [Fintype V] (hc : OneCut.RayCritical x) (unit : ∀ v, ‖x v‖ = 1) (tough : Tough x) {f : V → V} (hf : Choice x f) :
    ∃ δ > 0, ∀ y : V → E, (∀ v, ‖y v - x v‖ < δ) → Placement (orthGraph x) y → (¬∃ Q : E ≃ₗᵢ[ℝ] E, ∀ v, y v = Q (x v)) →
      ∀ (L : Type) [Fintype L] (X Y : L → E), Completed x y f X Y → FullRank X Y := by
  classical
  have hx := hc.ks
  have px : Placement (orthGraph x) x := ⟨unit, fun v w a => a.2⟩
  have cr' := AnyDeletion.critical_of hc
  have deg : ∀ v p, ∃ q r, (orthGraph x).Adj v q ∧ (orthGraph x).Adj v r ∧ q ≠ r ∧ q ≠ p ∧ r ≠ p := fun v p => by
    obtain ⟨a, b, va, vb, ab⟩ := cr'.in_triangle v
    obtain ⟨c, vc, ca, cb⟩ := cr'.third va vb ab
    by_cases pa : a = p
    · exact ⟨b, c, vb, vc, cb.symm, by rw [← pa]; exact ab.ne', by rw [← pa]; exact ca⟩
    by_cases pb : b = p
    · exact ⟨a, c, va, vc, ca.symm, pa, by rw [← pb]; exact cb⟩
    · exact ⟨a, b, va, vb, ab.ne, pa, pb⟩
  -- one bound for all partitions
  obtain ⟨ε, iso, ε0⟩ := ((eventually_all.2 fun P : Set V => isolated hx unit deg tough P).and self_mem_nhdsWithin).exists
  have ε0 : 0 < ε := ε0
  -- conditions that hold near `x`
  have ap : ∀ v, Tendsto (fun y : V → E => y v) (𝓝 x) (𝓝 (x v)) := fun v => (continuous_apply v).tendsto x
  have inn : ∀ {f g : (V → E) → E}, Tendsto f (𝓝 x) (𝓝 (f x)) → Tendsto g (𝓝 x) (𝓝 (g x)) → Tendsto (fun y => ⟪f y, g y⟫_ℝ) (𝓝 x) (𝓝 ⟪f x, g x⟫_ℝ) := fun hf hg => Tendsto.inner (𝕜 := ℝ) hf hg
  have crc : Continuous fun p : E × E => cr p.1 p.2 := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have a : ∀ i, Continuous fun p : E × E => p.1 i := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst
    have b : ∀ i, Continuous fun p : E × E => p.2 i := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd
    fin_cases i
    exacts [((a 1).mul (b 2)).sub ((a 2).mul (b 1)), ((a 2).mul (b 0)).sub ((a 0).mul (b 2)), ((a 0).mul (b 1)).sub ((a 1).mul (b 0))]
  have ori : ∀ᶠ y in 𝓝 x, ∀ b : Bases (orthGraph x), |orient (fun k => y (b.1 k)) - orient fun k => x (b.1 k)| < 1 := by
    refine eventually_all.2 fun b => ?_
    have t : Tendsto (fun y : V → E => orient fun k => y (b.1 k)) (𝓝 x) (𝓝 (orient fun k => x (b.1 k))) :=
      inn (f := fun y => y (b.1 0)) (g := fun y => cr (y (b.1 1)) (y (b.1 2))) (ap _) ((crc.tendsto _).comp ((ap _).prodMk_nhds (ap _)))
    filter_upwards [Metric.tendsto_nhds.1 t 1 one_pos] with y hy
    rwa [Real.dist_eq] at hy
  have obl : ∀ᶠ y in 𝓝 x, ∀ p q u : V, ⟪x p, x u⟫_ℝ ≠ 0 → ⟪x q, x u⟫_ℝ ≠ 0 → ⟪x p, x u⟫_ℝ * ⟪y q, y u⟫_ℝ + ⟪x q, x u⟫_ℝ * ⟪y p, y u⟫_ℝ ≠ 0 := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => eventually_all.2 fun u => ?_
    by_cases n : ⟪x p, x u⟫_ℝ ≠ 0 ∧ ⟪x q, x u⟫_ℝ ≠ 0
    · have t : Tendsto (fun y : V → E => ⟪x p, x u⟫_ℝ * ⟪y q, y u⟫_ℝ + ⟪x q, x u⟫_ℝ * ⟪y p, y u⟫_ℝ) (𝓝 x) (𝓝 (⟪x p, x u⟫_ℝ * ⟪x q, x u⟫_ℝ + ⟪x q, x u⟫_ℝ * ⟪x p, x u⟫_ℝ)) :=
        ((inn (f := fun y => y q) (g := fun y => y u) (ap _) (ap _)).const_mul _).add ((inn (f := fun y => y p) (g := fun y => y u) (ap _) (ap _)).const_mul _)
      have nn : ⟪x p, x u⟫_ℝ * ⟪x q, x u⟫_ℝ + ⟪x q, x u⟫_ℝ * ⟪x p, x u⟫_ℝ ≠ 0 := fun z => mul_ne_zero n.1 n.2 (by linarith)
      filter_upwards [t.eventually_ne nn] with y hy _ _ using hy
    · exact Eventually.of_forall fun y h1 h2 => absurd ⟨h1, h2⟩ n
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 (ori.and obl)
  refine ⟨min δ (ε / 6), lt_min δ0 (by positivity), fun y hy py nc L _ X Y hl => ?_⟩
  obtain ⟨ori, obl⟩ := hδ (y := y) ((dist_pi_lt_iff δ0).2 fun v => by rw [dist_eq_norm]; exact (hy v).trans_le (min_le_left _ _))
  have hy' : ∀ v, ‖y v - x v‖ ≤ ε / 6 := fun v => ((hy v).trans_le (min_le_right _ _)).le
  have or : ∀ b : Bases (orthGraph x), orient (fun k => y (b.1 k)) = orient fun k => x (b.1 k) := fun b => by
    have := ori b
    rcases orient_one (f := fun k => y (b.1 k)) (py.frame b) with e1 | e1 <;> rcases orient_one (f := fun k => x (b.1 k)) (px.frame b) with e2 | e2 <;> rw [e1, e2] at this ⊢ <;> norm_num at this
  refine fullRank_iff.2 fun α c k => ?_
  by_contra n
  have ray : ∀ v, ⟪α (x v), y v⟫_ℝ = c := fun v => by obtain ⟨l, e1, e2⟩ := hl.ray v; rw [← e1, ← e2, k]
  -- the six tests of a base
  have off : ∀ b : Bases (orthGraph x), ⟪α (x (b.1 1)), y (b.1 2)⟫_ℝ + ⟪α (x (b.1 2)), y (b.1 1)⟫_ℝ = 0 := fun b => by
    have hB : OneFailure.Base (orthGraph x) (b.1 0) (b.1 1) (b.1 2) := ⟨b.2 0 1 (by decide), b.2 0 2 (by decide), b.2 1 2 (by decide)⟩
    obtain ⟨u, vu, up, uq, com⟩ := exists_ready hx hf hB
    have n1 := oblique_of_base hx (OneFailure.Base.swap hB) vu uq
    have n2 := oblique_of_base hx hB vu up
    refine second_base (px.frame b) (py.frame b) (or b) (px.right _ _ vu) (py.right _ _ vu) (unit_inner (unit u)) (unit_inner (py.unit u)) (ray _) (ray _) (ray u) ?_ (obl _ _ _ n1 n2)
    rcases com with ⟨hp, rfl⟩ | ⟨r, hr⟩
    · obtain ⟨l, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := hl.normal _ hp
      · rw [← e1, ← e2, k]
      · have := k l; rwa [e1, e2, map_neg, inner_neg_neg] at this
    · let b' : Bases (orthGraph x) := ⟨![b.1 0, u, r], fun k l kl => by
        fin_cases k <;> fin_cases l <;> first | exact absurd rfl kl | exact hr.1 | exact hr.2.1 | exact hr.2.2 | exact hr.1.symm | exact hr.2.1.symm | exact hr.2.2.symm⟩
      have o1 := or b'
      have c1 := (Frame.cross' (px.frame b')).1
      have c2 := (Frame.cross' (py.frame b')).1
      change cr (x (b.1 0)) (x u) = orient (fun k => x (b'.1 k)) • x r at c1
      change cr (y (b.1 0)) (y u) = orient (fun k => y (b'.1 k)) • y r at c2
      rw [c1, c2, o1, map_smul, real_inner_smul_left, real_inner_smul_right, ray]
      rcases orient_one (f := fun k => x (b'.1 k)) (px.frame b') with e | e <;> rw [e] <;> ring
  have rot3 : ∀ b : Bases (orthGraph x), ∃ b' : Bases (orthGraph x), b'.1 0 = b.1 1 ∧ b'.1 1 = b.1 2 ∧ b'.1 2 = b.1 0 := fun b =>
    ⟨⟨fun k => b.1 (k + 1), fun k l kl => b.2 _ _ fun e => kl (add_right_cancel e)⟩, rfl, rfl, rfl⟩
  choose Q rot hQ using fun b : Bases (orthGraph x) => exists_rot (px.frame b) (py.frame b) (or b)
  have tw : ∀ b, ∃ a, Twist α c (Q b) a := fun b => by
    obtain ⟨b1, h10, h11, h12⟩ := rot3 b
    obtain ⟨b2, h20, h21, h22⟩ := rot3 b1
    have t0 := off b; have t1 := off b1; have t2 := off b2
    rw [h11, h12] at t1; rw [h21, h22, h12, h10] at t2
    refine exists_twist (px.frame b) (Q b) ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [hQ]
    exacts [ray _, ray _, ray _, t2, by rw [add_comm]; exact t1, t0]
  -- one base at every ray
  have cov : ∀ v, ∃ b : Bases (orthGraph x), b.1 0 = v := fun v => by
    obtain ⟨p, q, vp, vq, pq⟩ := cr'.in_triangle v
    exact ⟨⟨![v, p, q], fun k l kl => by fin_cases k <;> fin_cases l <;> first | exact absurd rfl kl | exact vp | exact vq | exact pq | exact vp.symm | exact vq.symm | exact pq.symm⟩, rfl⟩
  choose β hβ using cov
  have img : ∀ v, y v = Q (β v) (x v) := fun v => by have := hQ (β v) 0; rw [hβ] at this; exact this.symm
  obtain ⟨v₀, -⟩ := hx.uncolourable ∅ (by simp)
  obtain ⟨a, ha⟩ := tw (β v₀)
  have nz : c ≠ 0 ∨ a ≠ 0 := by
    by_contra k; push Not at k
    refine n ⟨LinearMap.ext fun p => ?_, k.1⟩
    rw [ha p, k.1, k.2, zero_smul, cr_zero, sub_zero, map_zero, LinearMap.zero_apply]
  have nz' : c ≠ 0 ∨ -a ≠ 0 := nz.imp_right neg_ne_zero.2
  let P : Set V := {v | Twist α c (Q (β v)) a}
  have co : ∀ v ∉ P, Twist α c (Q (β v)) (-a) := fun v hv => by
    obtain ⟨a', h'⟩ := tw (β v)
    rcases ha.unique h' with rfl | rfl
    exacts [absurd h' hv, h']
  have h0 : v₀ ∈ P := ha
  by_cases all : ∀ v, v ∈ P
  · exact nc ⟨Q (β v₀), fun v => by rw [img v]; exact Twist.same (rot _) (rot _) nz ha (all v) _⟩
  push Not at all
  obtain ⟨w₀, hw₀⟩ := all
  have im1 : ∀ v ∈ P, y v = Q (β v₀) (x v) := fun v hv => by rw [img v]; exact Twist.same (rot _) (rot _) nz ha hv _
  have im2 : ∀ w ∉ P, y w = Q (β w₀) (x w) := fun w hw => by rw [img w]; exact Twist.same (rot _) (rot _) nz' (co _ hw₀) (co _ hw) _
  let R : E ≃ₗᵢ[ℝ] E := (Q (β v₀)).trans (Q (β w₀)).symm
  have hR : ∀ p, Q (β w₀) (R p) = Q (β v₀) p := fun p => (Q (β w₀)).apply_symm_apply _
  have rR : Rot R := fun p q => by
    change (Q (β w₀)).symm (Q (β v₀) (cr p q)) = _
    rw [rot (β v₀), (rot (β w₀)).symm]; rfl
  have sm : ∀ b p, ‖Q b p - p‖ ≤ 3 * (ε / 6) * ‖p‖ := fun b p => small_of_near (f := fun k => x (b.1 k)) (g := fun k => y (b.1 k)) (px.frame b) (hQ b) (fun k => hy' _) p
  have sR : Small ε R := fun p => by
    rw [← (Q (β w₀)).norm_map (R p - p), map_sub, hR]
    have e : Q (β v₀) p - Q (β w₀) p = (Q (β v₀) p - p) - (Q (β w₀) p - p) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have := sm (β v₀) p; have := sm (β w₀) p
    linarith
  rcases iso P R rR sR fun v hv w hw e => by
    rw [← (Q (β w₀)).inner_map_map, hR, ← im1 v hv, ← im2 w hw]; exact py.right _ _ e with s | s
  · refine nc ⟨Q (β w₀), fun v => ?_⟩
    by_cases hv : v ∈ P
    · rw [im1 v hv, ← hR, s v hv]
    · exact im2 v hv
  · refine nc ⟨Q (β v₀), fun v => ?_⟩
    by_cases hv : v ∈ P
    · exact im1 v hv
    · rw [im2 v hv, ← hR, s v hv]

/-- **078b through 31 rays**, with the two type bounds of 051 (forced zero: 20 rays, forced one: 23 rays) as in `OneCut.connected_31`. -/
theorem near_31 [Fintype V] (h20 : ThreeLoose.ZeroNeeds 20) (h23 : ForcedOne.OneNeeds 23) (hc : OneCut.RayCritical x) (n : Fintype.card V ≤ 31) (unit : ∀ v, ‖x v‖ = 1) {f : V → V}
    (hf : Choice x f) :
    ∃ δ > 0, ∀ y : V → E, (∀ v, ‖y v - x v‖ < δ) → Placement (orthGraph x) y → (¬∃ Q : E ≃ₗᵢ[ℝ] E, ∀ v, y v = Q (x v)) →
      ∀ (L : Type) [Fintype L] (X Y : L → E), Completed x y f X Y → FullRank X Y :=
  near hc unit (fun v e => (OneCut.connected_31 hc h20 h23 n v e).preconnected) hf

end TwoGrams
