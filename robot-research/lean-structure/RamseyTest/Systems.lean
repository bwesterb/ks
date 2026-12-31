import RamseyTest.Fit
import AnyDeletion.Main

/-! # Sections 2 and 5: no common fit on the point sets of a system -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares OneFailure

namespace RamseyTest

variable {V : Type} {x : V → E} {D : Derivation ℚ ℝ ℝ} {H : Matrix (Fin 3) (Fin 3) ℝ} {b : E}

theorem unit_inner {p : E} (h : ‖p‖ = 1) : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h, one_pow]

theorem frame_of_base (unit : ∀ v, ‖x v‖ = 1) {v y z : V} (h : Base (orthGraph x) v y z) : Frame (x v) (x y) (x z) :=
  ⟨⟨unit_inner (unit v), unit_inner (unit y), unit_inner (unit z)⟩, h.1.2, h.2.1.2, h.2.2.2⟩

theorem frame_cr {p q : E} (hp : ⟪p, p⟫_ℝ = 1) (hq : ⟪q, q⟫_ℝ = 1) (h : ⟪p, q⟫_ℝ = 0) : Frame p q (cr p q) :=
  ⟨⟨hp, hq, by rw [inner_cr_cr, hp, hq, h]; ring⟩, h, inner_cr_left p q, inner_cr_right p q⟩

/-- **One vector `a` for all bases, up to signs** (end of (4)). -/
theorem common [Nonempty V] (cov : ∀ v, ∃ y z, Base (orthGraph x) v y z)
    (h : ∀ v y z, Base (orthGraph x) v y z → ∃ a, Whole H b a ∧ vel D b (x v) = cr a (x v)) :
    ∃ a, Whole H b a ∧ ∀ v, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ vel D b (x v) = s • cr a (x v) := by
  obtain ⟨o⟩ := ‹Nonempty V›
  obtain ⟨y, z, hB⟩ := cov o
  obtain ⟨a, ha, -⟩ := h o y z hB
  refine ⟨a, ha, fun v => ?_⟩
  obtain ⟨y, z, hB⟩ := cov v
  obtain ⟨a', ha', hv⟩ := h v y z hB
  rcases ha.unique ha' with rfl | rfl
  · exact ⟨1, Or.inl rfl, by rw [hv, one_smul]⟩
  · exact ⟨-1, Or.inr rfl, by rw [hv]; ext i; fin_cases i <;> simp [cr] <;> ring⟩

/-! ### Velocities in one plane: rank at most four -/

/-- **`D(VᵀV) = WᵀV + VᵀW` has rank at most four** if all corrected velocities are at a right angle to one vector `a ≠ 0`. -/
theorem rank_le_four [Fintype V] {a : E} (a0 : a ≠ 0) (h : ∀ v, ⟪a, vel D b (x v)⟫_ℝ = 0) : (Matrix.of fun v w => D ⟪x v, x w⟫_ℝ).rank ≤ 4 := by
  classical
  let W : Matrix V (Fin 3) ℝ := Matrix.of fun v i => vel D b (x v) i
  let U : Matrix V (Fin 3) ℝ := Matrix.of fun v i => x v i
  have e : (Matrix.of fun v w => D ⟪x v, x w⟫_ℝ) = W * U.transpose + U * W.transpose := by
    ext v w
    rw [Matrix.of_apply, D_inner_vel (b := b), Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, inner_eq, inner_eq, Fin.sum_univ_three, Fin.sum_univ_three]; rfl
  have w2 : W.rank ≤ 2 := by
    have k : W.mulVecLin (fun i => a i) = 0 := by
      ext v
      have := h v
      rw [inner_eq] at this
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, W, Matrix.of_apply, Pi.zero_apply]
      linarith
    have n : (fun i => a i) ≠ (0 : Fin 3 → ℝ) := fun e => a0 (by ext i; exact congrFun e i)
    have r := W.mulVecLin.finrank_range_add_finrank_ker
    have p : 0 < Module.finrank ℝ (LinearMap.ker W.mulVecLin) := by
      haveI : Nontrivial (LinearMap.ker W.mulVecLin) := ⟨⟨⟨_, k⟩, 0, fun e => n (congrArg Subtype.val e)⟩⟩
      exact Module.finrank_pos
    rw [Module.finrank_fin_fun] at r
    rw [Matrix.rank]; omega
  rw [e]
  have sub : ∀ A B : Matrix V V ℝ, (A + B).rank ≤ A.rank + B.rank := fun A B => by
    rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  refine (sub _ _).trans ?_
  have h1 := Matrix.rank_mul_le_left W U.transpose
  have h2 := Matrix.rank_mul_le_right U W.transpose
  rw [Matrix.rank_transpose] at h2
  omega

/-! ### The point set `Y` -/

theorem pointsY_ray (x : V → E) (f : V → V) (v : V) : x v ∈ pointsY x f := Or.inl ⟨v, Or.inl rfl⟩

theorem pointsY_neg {f : V → V} : ∀ p ∈ pointsY x f, -p ∈ pointsY x f := by
  rintro p (⟨v, rfl | rfl⟩ | ⟨v, hv, rfl | rfl⟩)
  exacts [Or.inl ⟨v, Or.inr rfl⟩, Or.inl ⟨v, Or.inl (neg_neg _)⟩, Or.inr ⟨v, hv, Or.inr rfl⟩, Or.inr ⟨v, hv, Or.inl (neg_neg _)⟩]

theorem pointsY_unit (unit : ∀ v, ‖x v‖ = 1) {f : V → V} (hf : Choice x f) : ∀ p ∈ pointsY x f, ‖p‖ = 1 := by
  have key : ∀ v, Private x v → ‖cr (x v) (x (f v))‖ = 1 := fun v hv => norm_one_of (frame_cr (unit_inner (unit v)) (unit_inner (unit _)) (hf v hv).1.2).unit.2.2
  rintro p (⟨v, rfl | rfl⟩ | ⟨v, hv, rfl | rfl⟩)
  exacts [unit v, by rw [norm_neg, unit v], key v hv, by rw [norm_neg, key v hv]]

/-- A ray that is not on the line of `y`, both at a right angle to `v`, base `v, y, z`: not at a right angle to `z`. -/
theorem oblique_of_base {v y z w : V} (hx : IsKS x) (h : Base (orthGraph x) v y z) (hw : (orthGraph x).Adj v w) (n : w ≠ y) : ⟪x z, x w⟫_ℝ ≠ 0 := fun k => by
  have zw : z ≠ w := by rintro rfl; exact hx.ne_zero _ (inner_self_eq_zero.1 k)
  exact n (AnyDeletion.apex (square_of_ks hx) h.2.1 hw.symm ⟨zw.symm, by rw [real_inner_comm]; exact k⟩ h.1.symm h.2.2)

theorem second_of_base (hx : IsKS x) (unit : ∀ v, ‖x v‖ = 1) {f : V → V} (hf : Choice x f) (fit : ∀ p ∈ pointsY x f, Fit D H b p) {v y z : V} (h : Base (orthGraph x) v y z) :
    SecondFrame D H b (x v) (x y) (x z) := by
  have r := fun w => fit _ (pointsY_ray x f w)
  have ob : ∀ {w}, (orthGraph x).Adj v w → w ≠ y → w ≠ z → ⟪x y, x w⟫_ℝ ≠ 0 ∧ ⟪x z, x w⟫_ℝ ≠ 0 := fun {w} vw n1 n2 => ⟨oblique_of_base hx (Base.swap h) vw n2, oblique_of_base hx h vw n1⟩
  by_cases hp : Private x v
  · obtain ⟨a, nb⟩ := hf v hp
    obtain ⟨o1, o2⟩ := ob a (fun e => nb z (e ▸ h)) fun e => nb y (e ▸ Base.swap h)
    exact ⟨x (f v), cr (x v) (x (f v)), frame_cr (unit_inner (unit v)) (unit_inner (unit _)) a.2, r _, fit _ (Or.inr ⟨v, hp, Or.inl rfl⟩), o1, o2⟩
  · unfold Private at hp; push Not at hp
    obtain ⟨a, c, d, e, h1, h2, n1, n2⟩ := hp
    -- one of the two bases gives a ray that is neither `y` nor `z`
    have two : ∃ w w', Base (orthGraph x) v w w' ∧ w ≠ y ∧ w ≠ z := by
      have sq := square_of_ks hx
      have mate : ∀ {p q q' : V}, Base (orthGraph x) v p q → Base (orthGraph x) v p q' → q = q' := fun {p q q'} k k' =>
        AnyDeletion.apex sq k.1 k.2.1.symm k.2.2.symm k'.2.1.symm k'.2.2.symm
      by_cases ay : a = y
      · subst ay; exact ⟨d, e, h2, n1, by rw [mate h h1]; exact n2⟩
      by_cases az : a = z
      · subst az; exact ⟨d, e, h2, by rw [mate (Base.swap h) h1]; exact n2, n1⟩
      exact ⟨a, c, h1, ay, az⟩
    obtain ⟨w, w', hB, k1, k2⟩ := two
    obtain ⟨o1, o2⟩ := ob hB.1 k1 k2
    exact ⟨x w, x w', frame_of_base unit hB, r _, r _, o1, o2⟩

/-- **Section 2: no common fit on `Y`** through 31 rays (hypothesis: 072b), if `D` changes some inner product. -/
theorem no_fit_Y [Fintype V] (h72 : RankSix) (hc : OneCut.RayCritical x) (n : Fintype.card V ≤ 31) (unit : ∀ v, ‖x v‖ = 1) {f : V → V} (hf : Choice x f)
    (hD : ∃ v w, D ⟪x v, x w⟫_ℝ ≠ 0) : ¬∃ H : Matrix (Fin 3) (Fin 3) ℝ, H.IsSymm ∧ ∃ b, ∀ p ∈ pointsY x f, Fit D H b p := by
  rintro ⟨H, hH, b, fit⟩
  have hx := hc.ks
  have r := fun w => fit _ (pointsY_ray x f w)
  obtain ⟨v₀, w₀, h0⟩ := hD
  haveI : Nonempty V := ⟨v₀⟩
  have cov : ∀ v, ∃ y z, Base (orthGraph x) v y z := fun v => by
    obtain ⟨y, z, h1, h2, h3⟩ := (AnyDeletion.critical_of hc).in_triangle v
    exact ⟨y, z, h1, h2, h3⟩
  obtain ⟨a, -, ha⟩ := common (D := D) (H := H) (b := b) cov fun v y z hB => by
    obtain ⟨a, h1, h2, -⟩ := whole_of_second hH (frame_of_base unit hB) (r v) (r y) (r z) (second_of_base hx unit hf fit hB) (second_of_base hx unit hf fit ⟨hB.2.2, hB.1.symm, hB.2.1.symm⟩)
      (second_of_base hx unit hf fit ⟨hB.2.1.symm, hB.2.2.symm, hB.1⟩)
    exact ⟨a, h1, h2⟩
  by_cases a0 : a = 0
  · refine h0 ?_
    have z : ∀ v, vel D b (x v) = 0 := fun v => by
      obtain ⟨s, -, e⟩ := ha v
      rw [e, a0]; ext i; fin_cases i <;> simp [cr]
    rw [D_inner_vel (b := b), z, z, inner_zero_left, inner_zero_right, add_zero]
  · have k := rank_le_four (x := x) (D := D) (b := b) a0 fun v => by
      obtain ⟨s, -, e⟩ := ha v
      rw [e, real_inner_smul_right, inner_cr_left, mul_zero]
    rw [h72 V x hc n unit D ⟨v₀, w₀, h0⟩] at k
    omega

/-- The choice exists: every ray of a ray-critical system is at a right angle to at least three others. -/
theorem exists_choice [Fintype V] (hc : OneCut.RayCritical x) : ∃ f : V → V, Choice x f := by
  have : ∀ v, ∃ w, Private x v → (orthGraph x).Adj v w ∧ ∀ a, ¬Base (orthGraph x) v w a := fun v => by
    obtain ⟨p, q, vp, vq, pq⟩ := (AnyDeletion.critical_of hc).in_triangle v
    obtain ⟨r, vr, rp, rq⟩ := (AnyDeletion.critical_of hc).third vp vq pq
    exact ⟨r, fun hp => ⟨vr, fun a hB => (hp p q r a ⟨vp, vq, pq⟩ hB).elim rp rq⟩⟩
  choose f hf using this
  exact ⟨f, hf⟩

/-! ### Section 5: bisectors -/

theorem pointsZ_ray (x : V → E) (f : V → V → ℝ) (v : V) : x v ∈ pointsZ x f := Or.inl ⟨v, Or.inl rfl⟩

theorem pointsZ_neg {f : V → V → ℝ} : ∀ p ∈ pointsZ x f, -p ∈ pointsZ x f := by
  rintro p (⟨v, rfl | rfl⟩ | ⟨v, w, hv, rfl | rfl⟩)
  exacts [Or.inl ⟨v, Or.inr rfl⟩, Or.inl ⟨v, Or.inl (neg_neg _)⟩, Or.inr ⟨v, w, hv, Or.inr rfl⟩, Or.inr ⟨v, w, hv, Or.inl (neg_neg _)⟩]

theorem pointsZ_unit (unit : ∀ v, ‖x v‖ = 1) {f : V → V → ℝ} (hf : ∀ v w, f v w = 1 ∨ f v w = -1) : ∀ p ∈ pointsZ x f, ‖p‖ = 1 := by
  have key : ∀ v w, (orthGraph x).Adj v w → ‖(√2)⁻¹ • (x v + f v w • x w)‖ = 1 := fun v w a => norm_one_of (by
    have h : (√2)⁻¹ * (√2)⁻¹ = 1 / 2 := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have s2 : f v w * f v w = 1 := by rcases hf v w with e | e <;> rw [e] <;> norm_num
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, unit_inner (unit v), unit_inner (unit w), a.2, a.symm.2]
    linear_combination (1 + f v w * f v w) * h + (1 / 2) * s2)
  rintro p (⟨v, rfl | rfl⟩ | ⟨v, w, hv, rfl | rfl⟩)
  exacts [unit v, by rw [norm_neg, unit v], key v w hv, by rw [norm_neg, key v w hv]]

/-- **Section 5: no common fit with bisectors.**  Rays on different lines, unit vectors; every ray in a base; the graph of the right angles is connected, also after deleting any one ray.  No
bound on the number of rays, no outside theorem. -/
theorem no_fit_Z (unit : ∀ v, ‖x v‖ = 1) (lines : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) (cov : ∀ v, ∃ y z, Base (orthGraph x) v y z) (con : (orthGraph x).Preconnected)
    (con' : ∀ v, (OneCut.without x v).Preconnected) {f : V → V → ℝ} (hf : ∀ v w, f v w = 1 ∨ f v w = -1) (hD : ∃ v w, D ⟪x v, x w⟫_ℝ ≠ 0) :
    ¬∃ H : Matrix (Fin 3) (Fin 3) ℝ, H.IsSymm ∧ ∃ b, ∀ p ∈ pointsZ x f, Fit D H b p := by
  rintro ⟨H, hH, b, fit⟩
  have r := fun w => fit _ (pointsZ_ray x f w)
  have bis : ∀ {v w}, (orthGraph x).Adj v w → ⟪vel D b (x v), vel D b (x w)⟫_ℝ = bil H b (x v) (x w) := fun {v w} a =>
    bisector hH (hf v w) (r v) (r w) (fit _ (Or.inr ⟨v, w, a, Or.inl rfl⟩))
  obtain ⟨v₀, w₀, h0⟩ := hD
  haveI : Nonempty V := ⟨v₀⟩
  obtain ⟨a, whole, ha⟩ := common (D := D) (H := H) (b := b) cov fun v y z hB => by
    obtain ⟨a, h1, h2, -⟩ := whole_of_bisectors hH (frame_of_base unit hB) (r v) (r y) (r z) (bis hB.1) (bis hB.2.1) (bis hB.2.2)
    exact ⟨a, h1, h2⟩
  -- a constant sign finishes the proof
  suffices S : ∃ s : ℝ, ∀ v, vel D b (x v) = s • cr a (x v) by
    obtain ⟨s, hs⟩ := S
    refine h0 ?_
    rw [D_inner_vel (b := b), hs, hs, real_inner_smul_left, real_inner_smul_right]
    simp only [inner_eq]; simp [cr]; ring
  have cz : ∀ {p : E} {c : ℝ}, a = c • p → cr a p = 0 := fun {p c} e => by rw [e]; ext i; fin_cases i <;> simp [cr] <;> ring
  -- the sign does not change along an edge between two rays that are not on the line of `a`
  have step : ∀ {v w}, (orthGraph x).Adj v w → (∀ c : ℝ, a ≠ c • x v) → (∀ c : ℝ, a ≠ c • x w) → ∀ s : ℝ, (s = 1 ∨ s = -1) → vel D b (x v) = s • cr a (x v) → vel D b (x w) = s • cr a (x w) :=
    fun {v w} vw nv nw s hs ev => by
      obtain ⟨t, ht, ew⟩ := ha w
      by_cases st : t = s
      · rw [ew, st]
      exfalso
      have opp : t = -s := by rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> first | exact absurd rfl st | norm_num
      have s2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      have o := vw.2
      -- differentiate the right angle
      have d1 : ⟪a, cr (x v) (x w)⟫_ℝ = 0 := by
        have k := D_inner_vel (D := D) (b := b) (x v) (x w)
        rw [o, map_zero, ev, ew, opp, real_inner_smul_left, real_inner_smul_right] at k
        have e : ⟪cr a (x v), x w⟫_ℝ = ⟪a, cr (x v) (x w)⟫_ℝ := by simp only [inner_eq]; simp [cr]; ring
        have e' : ⟪x v, cr a (x w)⟫_ℝ = -⟪a, cr (x v) (x w)⟫_ℝ := by simp only [inner_eq]; simp [cr]; ring
        rw [e, e'] at k
        linear_combination (-(s / 2)) * k - ⟪a, cr (x v) (x w)⟫_ℝ * s2
      -- the bisector
      have d2 : ⟪a, x v⟫_ℝ * ⟪a, x w⟫_ℝ = 0 := by
        have k := bis vw
        rw [ev, ew, opp, real_inner_smul_left, real_inner_smul_right, inner_rot, whole, o] at k
        linear_combination (1 / 2 : ℝ) * k - (⟪a, x v⟫_ℝ * ⟪a, x w⟫_ℝ / 2) * s2
      have ex := (frame_cr (unit_inner (unit v)) (unit_inner (unit w)) o).expand a
      rw [real_inner_comm a, real_inner_comm a, real_inner_comm a, d1, zero_smul, add_zero] at ex
      rcases mul_eq_zero.1 d2 with k | k
      · rw [k, zero_smul, zero_add] at ex; exact nw _ ex
      · rw [k, zero_smul, add_zero] at ex; exact nv _ ex
  by_cases hh : ∃ h, ∃ c : ℝ, a = c • x h
  · obtain ⟨h, c, e⟩ := hh
    by_cases a0 : a = 0
    · exact ⟨1, fun v => by
        obtain ⟨s, -, k⟩ := ha v
        rw [k, cz (c := 0) (by rw [a0, zero_smul]), smul_zero, smul_zero]⟩
    have c0 : c ≠ 0 := by rintro rfl; exact a0 (by rw [e, zero_smul])
    have off : ∀ v, v ≠ h → ∀ c' : ℝ, a ≠ c' • x v := fun v n c' k => by
      refine lines v h n (c⁻¹ * c') ?_
      rw [mul_smul, ← k, e, smul_smul, inv_mul_cancel₀ c0, one_smul]
    -- a second ray to start from
    obtain ⟨y, z, hB⟩ := cov h
    have yh : y ≠ h := hB.1.ne'
    obtain ⟨s, hs, ey⟩ := ha y
    refine ⟨s, fun v => ?_⟩
    by_cases vh : v = h
    · subst vh
      obtain ⟨t, -, k⟩ := ha v
      rw [k, cz e, smul_zero, smul_zero]
    · have walk : ∀ p : {w // w ≠ h}, (OneCut.without x h).Reachable ⟨y, yh⟩ p → vel D b (x p) = s • cr a (x p) := fun p hp => by
        rw [SimpleGraph.reachable_iff_reflTransGen] at hp
        induction hp with
        | refl => exact ey
        | @tail q q' _ k ih => exact step k (off _ q.2) (off _ q'.2) s hs ih
      exact walk ⟨v, vh⟩ (con' h _ _)
  · push Not at hh
    obtain ⟨s, hs, ey⟩ := ha v₀
    refine ⟨s, fun v => ?_⟩
    have hp := con v₀ v
    rw [SimpleGraph.reachable_iff_reflTransGen] at hp
    induction hp with
    | refl => exact ey
    | tail _ k ih => exact step k (hh _) (hh _) s hs ih

end RamseyTest
