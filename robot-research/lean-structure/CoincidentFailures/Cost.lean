import CoincidentFailures.Statement
import RepairPaths.Main

/-!
# 085d, section 2: what equal failures cost

READ THIS.  `agree`: a ray less than 45 degrees from a pole, in the plane of two axes that are not less than 45 degrees from the pole, has the signs of the pole in that plane.  So no pole entry is zero: the
assumption "generic" of the text is not needed.  `Frame`: the missed base as coordinates; `Frame.normal`: each pole gives a normal at each axis, in a base disjoint from `F` (from 075c, `RepairPaths`).
-/

open scoped InnerProductSpace
open TriangleRules OneMistake Finset SixResidual TwelveInterior

namespace CoincidentFailures

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {F : Finset V}

/-- **The sign step.** -/
theorem agree {A B u v n : ℝ} (hA : 2 * A ^ 2 ≤ n) (hB : 2 * B ^ 2 ≤ n) (h : n * (u ^ 2 + v ^ 2) < 2 * (A * u + B * v) ^ 2) : 0 < (A * B) * (u * v) := by
  nlinarith [mul_le_mul_of_nonneg_right hA (sq_nonneg u), mul_le_mul_of_nonneg_right hB (sq_nonneg v)]

/-! ### The two languages -/

theorem Setting.rays' (h : Setting x T) : Cutting.IsRays x := ⟨h.rays.ne_zero, h.rays.not_parallel⟩

theorem Setting.realizes (h : Setting x T) : Realizes x T := fun t ht =>
  ⟨(h.bases t ht).card_eq, fun v _ => h.rays.ne_zero v, fun v hv w hw vw => ((h.bases t ht).isClique hv hw vw).2⟩

theorem Setting.vector (h : Setting x T) : VectorUncolourable x T := fun c hc => h.uncolourable c fun v hv w hw a => hc v hv w hw a.1 a.2

theorem mem_cap {p : E} {v : V} : v ∈ cap x p ↔ ‖p‖ ^ 2 * ‖x v‖ ^ 2 < 2 * ⟪p, x v⟫_ℝ ^ 2 := Iff.rfl

theorem cap_eq (h : Setting x T) {p : E} (hp : p ≠ 0) : RepairPaths.cap x p = cap x p := by
  ext v
  rw [mem_cap, RepairPaths.cap, Set.mem_setOf_eq, RepairPaths.cosSq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, lt_div_iff₀ (mul_pos (pow_pos (norm_pos_iff.2 hp) 2) (pow_pos (norm_pos_iff.2 (h.rays.ne_zero v)) 2))]
  constructor <;> intro k <;> linarith

theorem mem_away {t : Finset V} : t ∈ away T F ↔ t ∈ T ∧ Disjoint t F := by classical simp [away]

/-! ### The missed base as a frame -/

/-- `f` lists the rays of `F`; `e` are the unit vectors on them. -/
structure Frame (x : V → E) (T : Finset (Finset V)) (F : Finset V) (f : Fin 3 → V) (e : Fin 3 → E) : Prop where
  set : Setting x T
  listed : F ∈ T
  inj : Function.Injective f
  mem : ∀ v, v ∈ F ↔ ∃ i, v = f i
  orthonormal : Orthonormal ℝ e
  axis : ∀ i, ∃ r : ℝ, 0 < r ∧ e i = r • x (f i)

theorem exists_frame (h : Setting x T) (hF : F ∈ T) : ∃ f e, Frame x T F f e := by
  obtain ⟨f, f1, f2, f3⟩ := exists_enum (h.bases F hF).card_eq
  have n0 : ∀ i, 0 < ‖x (f i)‖ := fun i => norm_pos_iff.2 (h.rays.ne_zero _)
  refine ⟨f, fun i => ‖x (f i)‖⁻¹ • x (f i), h, hF, f1, fun v => ⟨f3 v, fun ⟨i, k⟩ => k ▸ f2 i⟩, ⟨fun i => ?_, fun i j ij => ?_⟩, fun i => ⟨_, inv_pos.2 (n0 i), rfl⟩⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (n0 i).ne']
  · change ⟪_, _⟫_ℝ = 0
    rw [real_inner_smul_left, real_inner_smul_right, ((h.bases F hF).isClique (f2 i) (f2 j) (f1.ne ij)).2, mul_zero, mul_zero]

namespace Frame
variable {f : Fin 3 → V} {e : Fin 3 → E} (h : Frame x T F f e)
include h

theorem coord_zero {i : Fin 3} {v : V} : coords e (x v) i = 0 ↔ ⟪x (f i), x v⟫_ℝ = 0 := by
  obtain ⟨r, r0, k⟩ := h.axis i
  simp only [coords, k, real_inner_smul_left, mul_eq_zero, r0.ne', false_or]

theorem line {i : Fin 3} {v : V} : OnLine x (e i) v ↔ v = f i := by
  obtain ⟨r, r0, k⟩ := h.axis i
  constructor
  · rintro ⟨c, hc⟩; exact RepairPaths.par_eq h.set.rays' (r := c * r) (by rw [hc, k, smul_smul])
  · rintro rfl; exact ⟨r⁻¹, by rw [k, smul_smul, inv_mul_cancel₀ r0.ne', one_smul]⟩

theorem res {t : Finset V} : t ∈ residual x T e ↔ t ∈ away T F := by
  rw [mem_residual, mem_away]
  refine and_congr_right fun _ => ⟨fun h1 => disjoint_left.2 fun v hv k => ?_, fun h1 v hv i h2 => ?_⟩
  · obtain ⟨i, rfl⟩ := (h.mem v).1 k; exact h1 _ hv i (h.line.2 rfl)
  · exact disjoint_left.1 h1 hv ((h.mem v).2 ⟨i, h.line.1 h2⟩)

/-- A ray of a base disjoint from `F` is orthogonal to at most one axis. -/
theorem one_axis {t : Finset V} (ht : t ∈ away T F) {y : V} (hy : y ∈ t) {i j : Fin 3} (hi : ⟪x (f i), x y⟫_ℝ = 0) (hj : ⟪x (f j), x y⟫_ℝ = 0) : i = j := by
  by_contra ij
  obtain ⟨k, ik, jk⟩ : ∃ k, i ≠ k ∧ j ≠ k := (by decide : ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k) i j
  have o : ∀ {a b}, a ≠ b → ⟪x (f a), x (f b)⟫_ℝ = 0 := fun ab => ((h.set.bases F h.listed).isClique ((h.mem _).2 ⟨_, rfl⟩) ((h.mem _).2 ⟨_, rfl⟩) (h.inj.ne ab)).2
  have z := h.set.rays.ne_zero
  have : y = f k := RepairPaths.Tri.third h.set.rays' ⟨z _, z _, z _, o ij, o ik, o jk⟩ hi hj
  exact disjoint_left.1 (mem_away.1 ht).2 hy ((h.mem _).2 ⟨k, this⟩)

/-- A base disjoint from `F` has at most one ray in the three planes. -/
theorem one_normal {t : Finset V} (ht : t ∈ away T F) {y z : V} (hy : y ∈ t) (hz : z ∈ t) {i j : Fin 3} (hi : ⟪x (f i), x y⟫_ℝ = 0) (hj : ⟪x (f j), x z⟫_ℝ = 0) : i = j ∧ y = z := by
  by_cases yz : y = z
  · subst yz; exact ⟨h.one_axis ht hy hi hj, rfl⟩
  exfalso
  have tT := (mem_away.1 ht).1
  have o := ((h.set.bases t tT).isClique hy hz yz).2
  have z0 := h.set.rays.ne_zero
  by_cases ij : i = j
  · -- the axis is the third ray of the base
    subst ij
    obtain ⟨w, hw, yw, zw⟩ := RepairPaths.exists_third (h.set.bases t tT).card_eq hy hz yz
    have : f i = w := RepairPaths.Tri.third h.set.rays' (RepairPaths.tri_of h.set.realizes tT hy hz hw yz yw zw) (RepairPaths.ip_zero_comm hi) (RepairPaths.ip_zero_comm hj)
    exact disjoint_left.1 (mem_away.1 ht).2 hw ((h.mem _).2 ⟨i, this.symm⟩)
  · -- two planes: one common coordinate
    obtain ⟨k, ik, jk⟩ : ∃ k, i ≠ k ∧ j ≠ k := (by decide : ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k) i j
    rw [inner_eq_dot h.orthonormal] at o
    have a := h.coord_zero.2 hi; have b := h.coord_zero.2 hj
    have a' : coords e (x y) k ≠ 0 := fun q => ik (h.one_axis ht hy hi (h.coord_zero.1 q))
    have b' : coords e (x z) k ≠ 0 := fun q => jk (h.one_axis ht hz hj (h.coord_zero.1 q))
    have sum : ∀ g : Fin 3 → ℝ, g i = 0 → g j = 0 → g 0 + g 1 + g 2 = g k := fun g h1 h2 => by
      clear * - h1 h2 ij ik jk
      fin_cases i <;> fin_cases j <;> fin_cases k <;> first
        | exact absurd rfl ij
        | exact absurd rfl ik
        | exact absurd rfl jk
        | (simp at h1 h2 ⊢; linarith)
    have := sum (fun l => coords e (x y) l * coords e (x z) l) (by simp only [a, zero_mul]) (by simp only [b, mul_zero])
    rw [dot, this] at o
    exact (mul_ne_zero a' b') o

/-- The kind of a base with a ray in the plane `i`: a side with label `i`, and the interior rays have the other sign. -/
theorem side_kind {t : Finset V} (ht : t ∈ away T F) {g : Fin 3 → V} (gm : ∀ v, v ∈ t ↔ ∃ j, v = g j) {w : Fin 4 ⊕ (Fin 3 × Bool)} (hw : HasKind (fun j => coords e (x (g j))) w) {i : Fin 3} {y : V} (hy : y ∈ t)
    (hi : ⟪x (f i), x y⟫_ℝ = 0) : ∃ b, w = .inr (i, b) ∧ ∀ u v, u ≠ i → v ≠ i → u ≠ v → (b = true ↔ coords e (x y) u * coords e (x y) v < 0) := by
  obtain ⟨m, rfl⟩ := (gm y).1 hy
  have y0 := h.coord_zero.2 hi
  rcases w with q | ⟨i', b⟩
  · -- three interior rays
    exfalso
    obtain ⟨ho, hq⟩ := hw
    obtain ⟨q1, q2, q3, h1, h2, h3, n12, n13, n23⟩ : ∃ q1 q2 q3 : Fin 4, q1 ≠ q ∧ q2 ≠ q ∧ q3 ≠ q ∧ q1 ≠ q2 ∧ q1 ≠ q3 ∧ q2 ≠ q3 := by clear hq; revert q; decide
    obtain ⟨j1, k1⟩ := hq q1 h1; obtain ⟨j2, k2⟩ := hq q2 h2; obtain ⟨j3, k3⟩ := hq q3 h3
    have a : j1 ≠ j2 := by rintro rfl; exact n12 (k1.unique k2)
    have b : j1 ≠ j3 := by rintro rfl; exact n13 (k1.unique k3)
    have c : j2 ≠ j3 := by rintro rfl; exact n23 (k2.unique k3)
    rcases (by omega : m = j1 ∨ m = j2 ∨ m = j3) with rfl | rfl | rfl
    exacts [k1.ne i y0, k2.ne i y0, k3.ne i y0]
  · obtain ⟨ho, ⟨j, hj0, hj⟩, hq⟩ := hw
    obtain ⟨ii, mj⟩ := h.one_normal ht hy ((gm _).2 ⟨j, rfl⟩) hi (h.coord_zero.1 hj0)
    subst ii
    refine ⟨b, rfl, fun u v hu hv huv => ?_⟩
    obtain ⟨q1, h1⟩ : ∃ q1 : Fin 4, SixResidual.pos q1 i = b := by clear * -; revert i b; decide
    obtain ⟨j1, k1⟩ := hq q1 h1
    have o1 := oct_sign k1 hu hv huv
    have ne : g j1 ≠ g m := fun q => k1.ne i (by dsimp only; rw [q]; exact y0)
    have o2 : dot (coords e (x (g j1))) (coords e (x (g m))) = 0 := by
      rw [← inner_eq_dot h.orthonormal]; exact ((h.set.bases t (mem_away.1 ht).1).isClique ((gm _).2 ⟨_, rfl⟩) hy ne).2
    have hu0 : coords e (x (g m)) u ≠ 0 := by rw [mj]; exact hj u hu
    have hv0 : coords e (x (g m)) v ≠ 0 := by rw [mj]; exact hj v hv
    have sum : ∀ c : Fin 3 → ℝ, c i = 0 → c 0 + c 1 + c 2 = c u + c v := fun c hc => by
      clear * - hc hu hv huv
      fin_cases i <;> fin_cases u <;> fin_cases v <;> first
        | exact absurd rfl hu
        | exact absurd rfl hv
        | exact absurd rfl huv
        | (simp at hc ⊢; linarith)
    have o2 : coords e (x (g j1)) u * coords e (x (g m)) u + coords e (x (g j1)) v * coords e (x (g m)) v = 0 := by
      rw [← sum (fun l => coords e (x (g j1)) l * coords e (x (g m)) l) (by simp only [y0, mul_zero])]; exact o2
    dsimp only at o1
    generalize coords e (x (g j1)) u = A at *; generalize coords e (x (g j1)) v = B at *
    generalize coords e (x (g m)) u = C at *; generalize coords e (x (g m)) v = D at *
    -- `A C = - B D`, so `A B` and `C D` have opposite signs
    have neg : (A * B) * (C * D) < 0 := by
      have A0 : A ≠ 0 := fun q => by rw [q, zero_mul] at o1; cases b <;> simp_all
      have : (A * B) * (C * D) = -(A * C) ^ 2 := by linear_combination A * C * o2
      rw [this]; have := pow_pos (abs_pos.2 (mul_ne_zero A0 hu0)) 2; rw [sq_abs] at this; linarith
    cases b
    · have p := o1.2 h1
      simp only [Bool.false_eq_true, false_iff, not_lt]; nlinarith
    · have p := o1.1 h1
      simp only [true_iff]; nlinarith

/-- **What a pole gives** (085d): a selected ray in each plane, in a base disjoint from `F`, with the signs of the pole. -/
theorem normal {p : E} (hp : p ≠ 0) (hm : Misses x T p F) (i : Fin 3) : ∃ t ∈ away T F, ∃ y ∈ t, y ∈ cap x p ∧ ⟪x (f i), x y⟫_ℝ = 0 ∧
    ∀ u v, u ≠ i → v ≠ i → u ≠ v → 0 < (coords e p u * coords e p v) * (coords e (x y) u * coords e (x y) v) := by
  have mf : ∀ t, t ∈ T ∧ (∀ v ∈ t, v ∉ cap x p) ↔ t = F := fun t => by
    have := Finset.ext_iff.1 hm t
    rw [mem_singleton] at this; rw [← this]; classical simp [failing]
  have hF := ((mf F).2 rfl).2
  have om : RepairPaths.OneMissed x T (cap x p) f := by
    rw [← cap_eq h.set hp]
    refine RepairPaths.oneMissed_of_cap h.set.rays' h.set.realizes h.set.vector hp h.inj ⟨F, h.listed, h.mem⟩ (fun i => ?_) fun t ht k i => ?_
    · rw [cap_eq h.set hp]; exact hF _ ((h.mem _).2 ⟨i, rfl⟩)
    · rw [cap_eq h.set hp] at k; rw [(mf t).1 ⟨ht, k⟩]; exact (h.mem _).2 ⟨i, rfl⟩
  obtain ⟨P⟩ := om.exists_path i
  have s := P.step 0 P.pos
  have aw := (RepairPaths.mem_sides.1 (om.step_away s)).1
  have ha : P.b 0 ∈ away T F := by
    obtain ⟨h1, h2⟩ := RepairPaths.mem_away.1 aw
    refine mem_away.2 ⟨h1, disjoint_left.2 fun v hv k => ?_⟩
    obtain ⟨j, rfl⟩ := (h.mem v).1 k; exact h2 j hv
  refine ⟨_, ha, _, s.mem_y, s.blocker.1, s.blocker.2, fun u v hu hv huv => ?_⟩
  have y0 := h.coord_zero.2 s.blocker.2
  have near := mem_cap.1 s.blocker.1
  have far : ∀ j, 2 * coords e p j ^ 2 ≤ ‖p‖ ^ 2 := fun j => by
    have k := hF _ ((h.mem _).2 ⟨j, rfl⟩)
    rw [mem_cap, not_lt] at k
    obtain ⟨r, r0, q⟩ := h.axis j
    have n1 := h.orthonormal.1 j
    rw [q, norm_smul, Real.norm_of_nonneg r0.le] at n1
    have c : coords e p j = r * ⟪p, x (f j)⟫_ℝ := by simp only [coords, q, real_inner_smul_left]; rw [real_inner_comm]
    have := mul_le_mul_of_nonneg_left k (sq_nonneg r)
    calc 2 * coords e p j ^ 2 = r ^ 2 * (2 * ⟪p, x (f j)⟫_ℝ ^ 2) := by rw [c]; ring
      _ ≤ r ^ 2 * (‖p‖ ^ 2 * ‖x (f j)‖ ^ 2) := this
      _ = ‖p‖ ^ 2 * (r * ‖x (f j)‖) ^ 2 := by ring
      _ = ‖p‖ ^ 2 := by rw [n1]; ring
  have sum : ∀ c : Fin 3 → ℝ, c i = 0 → c 0 + c 1 + c 2 = c u + c v := fun c hc => by
    clear * - hc hu hv huv
    fin_cases i <;> fin_cases u <;> fin_cases v <;> first
      | exact absurd rfl hu
      | exact absurd rfl hv
      | exact absurd rfl huv
      | (simp at hc ⊢; linarith)
  refine agree (far u) (far v) ?_
  rw [← real_inner_self_eq_norm_sq (x _), inner_eq_dot h.orthonormal, inner_eq_dot h.orthonormal, dot, dot, sum (fun l => coords e (x (P.y 0)) l * coords e (x (P.y 0)) l) (by simp only [y0, mul_zero]),
    sum (fun l => coords e p l * coords e (x (P.y 0)) l) (by simp only [y0, mul_zero])] at near
  simpa only [pow_two] using near

end Frame

end CoincidentFailures
