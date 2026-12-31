import SeparatedIslands.Caps

/-! # 038d, sections 1 and 3: the distance of two islands -/

open scoped InnerProductSpace
open Classical TriangleRules OneMistake TouchingIslands
open FrameRings (lineAngle SameLine IsAxes)
open Real (arccos arcsin sin cos tan arctan pi)

namespace SeparatedIslands
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {S S' : Set V} {F F' : Finset V} {P Q : Set E}

lemma line_lang {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : lineAngle a b = lang a b := (lang_eq ha hb).symm

lemma sameLine_un {v : E} (hv : v ≠ 0) : SameLine v (StarBases.un v) := ⟨‖v‖⁻¹, inv_ne_zero (norm_ne_zero_iff.2 hv), rfl⟩

lemma lineAngle_congr2 {a b a' b' : E} (h : SameLine a a') (h' : SameLine b b') (ha : a ≠ 0) (hb : b ≠ 0) :
    lineAngle a b = lineAngle a' b' := by
  have t1 := FrameRings.lineAngle_triangle a a' b
  have t2 := FrameRings.lineAngle_triangle a' b' b
  have t3 := FrameRings.lineAngle_triangle a' a b'
  have t4 := FrameRings.lineAngle_triangle a b b'
  have e1 := h.lineAngle ha
  have e2 := h'.lineAngle hb
  rw [FrameRings.lineAngle_comm b' b] at t2
  rw [FrameRings.lineAngle_comm a' a] at t3
  exact le_antisymm (by linarith) (by linarith)

section
variable (hU : RaySystem x T)
include hU

lemma lineAngle_ray (v w : V) : lineAngle (x v) (x w) = lang (ray x v) (ray x w) := by
  rw [lineAngle_congr2 (sameLine_un (hU.rays.ne_zero v)) (sameLine_un (hU.rays.ne_zero w)) (hU.rays.ne_zero v) (hU.rays.ne_zero w)]
  exact line_lang (hU.unit v) (hU.unit w)

lemma cos_lineAngle (v w : V) : cos (lineAngle (x v) (x w)) = |⟪ray x v, ray x w⟫_ℝ| := by
  rw [lineAngle_ray hU]; exact Real.cos_arccos (by linarith [abs_nonneg ⟪ray x v, ray x w⟫_ℝ]) (abs_le_one (hU.unit v) (hU.unit w))

omit hU in
lemma half_abs {t : ℝ} : 1 / √2 ≤ |t| ↔ 1 / 2 ≤ t ^ 2 := by
  rw [← half_eq, ← sq_abs t]; exact (sq_le_sq₀ (by positivity) (abs_nonneg t)).symm

omit hU in
lemma half_abs_lt {t : ℝ} : 1 / √2 < |t| ↔ 1 / 2 < t ^ 2 := by
  rw [← half_eq, ← sq_abs t]; exact (sq_lt_sq₀ (by positivity) (abs_nonneg t)).symm

/-- **Closed caps, any sets of rays**: `y` in `S'` with the blockers `z`, `w` in `S`.  Strict if `q` is less than 45 degrees from `y`. -/
theorem closed_distance {p q : E} (hp : p ∈ closedCaps x S) (hq : q ∈ closedCaps x S') {y z w : V} (hy : y ∈ S')
    (hz : Blocks (orthGraph x) S y z) (hw : Blocks (orthGraph x) S y w) :
    apart (lineAngle (x z) (x w)) ≤ lineAngle p q ∧ (1 / 2 < ⟪q, ray x y⟫_ℝ ^ 2 → apart (lineAngle (x z) (x w)) < lineAngle p q) := by
  have z1 := half_abs.2 (hp.2 z hz.1)
  have w1 := half_abs.2 (hp.2 w hw.1)
  have c := cap_distance hp.1 hq.1 (hU.unit z) (hU.unit w) (hU.unit y) (hU.adj hz.2) (hU.adj hw.2) (by positivity) z1 w1
    (half_abs.2 (hq.2 y hy))
  rw [← cos_lineAngle hU z w, apart_eq (FrameRings.lineAngle_nonneg _ _) (FrameRings.lineAngle_le _ _), ← line_lang hp.1 hq.1] at c
  exact ⟨c.1, fun h => c.2 (by linarith [show (0:ℝ) ≤ 1 / √2 by positivity]) (half_abs_lt.2 h)⟩

/-- The largest product of `p` with `y`, two blockers given. -/
lemma small_product {p : E} (hp : p ∈ closedCaps x S) {y z w : V} (hz : Blocks (orthGraph x) S y z) (hw : Blocks (orthGraph x) S y w) :
    |⟪p, ray x y⟫_ℝ| ≤ 1 / √2 * (1 - drop (lineAngle (x z) (x w))) := by
  have z1 := half_abs.2 (hp.2 z hz.1)
  have w1 := half_abs.2 (hp.2 w hw.1)
  have m := middle hp.1 (hU.unit z) (hU.unit w) (hU.unit y) (hU.adj hz.2) (hU.adj hw.2) (by positivity) z1 w1
  rw [← drop_eq (FrameRings.lineAngle_nonneg _ _) (FrameRings.lineAngle_le _ _), cos_lineAngle hU, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt m

/-- `δ` is at least the distance forced by any two blockers, in both directions. -/
def Forced (x : V → E) (S S' : Set V) (δ : ℝ) : Prop :=
  (∀ y ∈ S', ∀ z w, Blocks (orthGraph x) S y z → Blocks (orthGraph x) S y w → apart (lineAngle (x z) (x w)) ≤ δ) ∧
    ∀ y ∈ S, ∀ z w, Blocks (orthGraph x) S' y z → Blocks (orthGraph x) S' y w → apart (lineAngle (x z) (x w)) ≤ δ

lemma forced_of {p q : E} (hp : p ∈ closedCaps x S) (hq : q ∈ closedCaps x S') : Forced x S S' (lineAngle p q) :=
  ⟨fun _ hy _ _ hz hw => (closed_distance hU hp hq hy hz hw).1, fun _ hy _ _ hz hw => by
    rw [FrameRings.lineAngle_comm p q]; exact (closed_distance hU hq hp hy hz hw).1⟩

/-- **Inequality (2)** for closed caps. -/
theorem closed_two {p q : E} (hp : p ∈ closedCaps x S) (hq : q ∈ closedCaps x S') {u y : V} (hu : u ∈ S) (hy : y ∈ S')
    (a : (orthGraph x).Adj u y) {z z' w w' : V} (hz : Blocks (orthGraph x) S y z) (hz' : Blocks (orthGraph x) S y z')
    (hw : Blocks (orthGraph x) S' u w) (hw' : Blocks (orthGraph x) S' u w') :
    1 / √2 * √(drop (lineAngle (x z) (x z')) ^ 2 + drop (lineAngle (x w) (x w')) ^ 2) ≤ 2 * sin (lineAngle p q / 2) := by
  have e1 := small_product hU hp hz hz'
  have e2 := small_product hU hq hw hw'
  have f1 := half_abs.2 (hp.2 u hu)
  have f2 := half_abs.2 (hq.2 y hy)
  have c0 : (0:ℝ) ≤ 1 / √2 := by positivity
  have := two_components (A := 1 / √2 * drop (lineAngle (x w) (x w'))) (B := 1 / √2 * drop (lineAngle (x z) (x z'))) hp.1 hq.1 (hU.unit u) (hU.unit y)
    (hU.adj a) (mul_nonneg c0 (drop_nonneg _)) (mul_nonneg c0 (drop_nonneg _)) (by linarith) (by linarith)
  rw [line_lang hp.1 hq.1]
  refine le_trans (le_of_eq ?_) this
  rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (by positivity), Real.sqrt_sq c0, add_comm]

/-! ### The arc of the blockers -/

/-- The projection of `p` to the plane orthogonal to `y`. -/
noncomputable def shadow (x : V → E) (y : V) (p : E) : E := p - ⟪p, ray x y⟫_ℝ • ray x y

/-- Every blocker of `y` is at most `arccos (c/|p'|) ≤ 45` degrees from the projection `p'` of `p`. -/
theorem blocker_near_shadow {p : E} (hp : p ∈ closedCaps x S) {y z : V} (hz : Blocks (orthGraph x) S y z) :
    0 < ‖shadow x y p‖ ∧ ‖shadow x y p‖ ≤ 1 ∧ lineAngle (shadow x y p) (x z) ≤ arccos (1 / √2 / ‖shadow x y p‖) ∧
      arccos (1 / √2 / ‖shadow x y p‖) ≤ pi / 4 := by
  have o := hU.adj hz.2
  have z1 := half_abs.2 (hp.2 z hz.1)
  have e : ⟪shadow x y p, ray x z⟫_ℝ = ⟪p, ray x z⟫_ℝ := by
    rw [shadow, inner_sub_left, real_inner_smul_left, o]; ring
  have c0 : (0:ℝ) < 1 / √2 := by positivity
  have n0 : 0 < ‖shadow x y p‖ := by
    rw [norm_pos_iff]; intro h; rw [h, inner_zero_left] at e; rw [← e, abs_zero] at z1; linarith
  have n1 : ‖shadow x y p‖ ≤ 1 := by
    have : ‖shadow x y p‖ ^ 2 = 1 - ⟪p, ray x y⟫_ℝ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, shadow]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial, self_inner hp.1, self_inner (hU.unit y),
        real_inner_comm p (ray x y)]; ring
    nlinarith [sq_nonneg ⟪p, ray x y⟫_ℝ]
  have s0 : shadow x y p ≠ 0 := norm_pos_iff.1 n0
  refine ⟨n0, n1, ?_, ?_⟩
  · rw [lineAngle_congr2 (sameLine_un s0) (sameLine_un (hU.rays.ne_zero z)) s0 (hU.rays.ne_zero z)]
    change lineAngle _ (ray x z) ≤ _
    rw [line_lang (StarBases.norm_un s0) (hU.unit z)]
    refine Real.antitone_arccos ?_
    change _ ≤ |⟪StarBases.un (shadow x y p), ray x z⟫_ℝ|
    rw [StarBases.un, real_inner_smul_left, e, abs_mul, abs_inv, abs_norm, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left z1 (by positivity)
  · rw [← arccos_c]; refine Real.antitone_arccos ?_
    rw [le_div_iff₀ n0]; nlinarith

/-- **All blockers of `y` lie on one arc**, and two of them are its ends: every other one is a nonnegative combination of these two (up to sign),
and no two blockers are further apart.  For any finite independent set `S`. -/
theorem blockers_arc (hi : Indep (orthGraph x) S) (fin : S.Finite) {y z₀ : V} (h0 : Blocks (orthGraph x) S y z₀) {p : E} (hp : p ∈ closedCaps x S) :
    ∃ z w, Blocks (orthGraph x) S y z ∧ Blocks (orthGraph x) S y w ∧
      (∀ u v, Blocks (orthGraph x) S y u → Blocks (orthGraph x) S y v → lineAngle (x u) (x v) ≤ lineAngle (x z) (x w)) ∧
      ∃ s : V → ℝ, (∀ v, s v = 1 ∨ s v = -1) ∧ ∀ u, Blocks (orthGraph x) S y u → 0 < ⟪p, s u • ray x u⟫_ℝ ∧
        ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ s u • ray x u = α • (s z • ray x z) + β • (s w • ray x w) := by
  have fB : {c : V × V | Blocks (orthGraph x) S y c.1 ∧ Blocks (orthGraph x) S y c.2}.Finite :=
    (fin.prod fin).subset fun c hc => ⟨hc.1.1, hc.2.1⟩
  obtain ⟨⟨z, w⟩, ⟨hz, hw⟩, mx⟩ := fB.exists_maximalFor (fun c : V × V => lineAngle (x c.1) (x c.2)) _ ⟨(z₀, z₀), h0, h0⟩
  have mx' : ∀ u v, Blocks (orthGraph x) S y u → Blocks (orthGraph x) S y v → lineAngle (x u) (x v) ≤ lineAngle (x z) (x w) := fun u v hu hv => by
    by_contra hn
    exact hn (mx (j := (u, v)) ⟨hu, hv⟩ (not_le.1 hn).le)
  let s : V → ℝ := fun v => if 0 < ⟪p, ray x v⟫_ℝ then 1 else -1
  have hs : ∀ v, s v = 1 ∨ s v = -1 := fun v => by by_cases c : 0 < ⟪p, ray x v⟫_ℝ <;> simp [s, c]
  have s2 : ∀ v, s v * s v = 1 := fun v => by rcases hs v with e | e <;> rw [e] <;> norm_num
  let r : V → E := fun v => s v • ray x v
  have rn : ∀ v, ‖r v‖ = 1 := fun v => by
    change ‖s v • ray x v‖ = 1; rw [norm_smul, hU.unit]; rcases hs v with e | e <;> rw [e] <;> simp
  have pr : ∀ v ∈ S, 0 < ⟪p, r v⟫_ℝ := fun v hv => by
    have k := hp.2 v hv
    change 0 < ⟪p, s v • ray x v⟫_ℝ
    rw [real_inner_smul_right]
    by_cases c : 0 < ⟪p, ray x v⟫_ℝ
    · simp [s, c]
    · have : ⟪p, ray x v⟫_ℝ ≠ 0 := by intro e; rw [e] at k; norm_num at k
      simp only [s, c, ite_false]; have := lt_of_le_of_ne (not_lt.1 c) this; linarith
  have ab : ∀ v ∈ S, ∀ v' ∈ S, ⟪r v, r v'⟫_ℝ = |⟪ray x v, ray x v'⟫_ℝ| := fun v hv v' hv' => by
    have sq : ∀ v ∈ S, 1 / 2 ≤ ⟪p, r v⟫_ℝ ^ 2 := fun v hv => by
      change 1 / 2 ≤ ⟪p, s v • ray x v⟫_ℝ ^ 2
      rw [real_inner_smul_right, mul_pow, pow_two (s v), s2, one_mul]; exact hp.2 v hv
    have ne : ⟪r v, r v'⟫_ℝ ≠ 0 := by
      change ⟪s v • ray x v, s v' • ray x v'⟫_ℝ ≠ 0
      rw [real_inner_smul_left, real_inner_smul_right]
      have := hU.ne_zero hi hv hv'
      rcases hs v with e | e <;> rcases hs v' with e' | e' <;> rw [e, e'] <;> simpa using this
    have k := tri_pos hp.1 (rn v) (rn v') (sq v hv) (sq v' hv') ne
    have k' := (mul_pos_iff_of_pos_left (mul_pos (pr v hv) (pr v' hv'))).1 k
    rw [← abs_of_pos k']
    change |⟪s v • ray x v, s v' • ray x v'⟫_ℝ| = _
    rw [real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul]
    rcases hs v with e | e <;> rcases hs v' with e' | e' <;> rw [e, e'] <;> simp
  refine ⟨z, w, hz, hw, mx', s, hs, fun u hu => ⟨pr u hu.1, ?_⟩⟩
  change ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ r u = α • r z + β • r w
  -- the products of `u` with the two ends are at least that of the ends
  have big : ∀ u v, Blocks (orthGraph x) S y u → Blocks (orthGraph x) S y v → ⟪r z, r w⟫_ℝ ≤ ⟪r u, r v⟫_ℝ := fun u v hu hv => by
    rw [ab z hz.1 w hw.1, ab u hu.1 v hv.1, ← cos_lineAngle hU, ← cos_lineAngle hU]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (FrameRings.lineAngle_nonneg _ _)
      ((FrameRings.lineAngle_le _ _).trans (by linarith [Real.pi_pos])) (mx' u v hu hv)
  have b1 := big u z hu hz
  have b2 := big u w hu hw
  set m := ⟪r z, r w⟫_ℝ with hm
  have m0 : 0 ≤ m := by rw [hm, ab z hz.1 w hw.1]; exact abs_nonneg _
  have m1 : m ≤ 1 := by have := real_inner_le_norm (r z) (r w); rwa [rn, rn, one_mul] at this
  have uz1 : ⟪r u, r z⟫_ℝ ≤ 1 := by have := real_inner_le_norm (r u) (r z); rwa [rn, rn, one_mul] at this
  have uw1 : ⟪r u, r w⟫_ℝ ≤ 1 := by have := real_inner_le_norm (r u) (r w); rwa [rn, rn, one_mul] at this
  rcases eq_or_lt_of_le m1 with e | lt
  · refine ⟨1, 0, by norm_num, le_rfl, ?_⟩
    have := (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (rn u) (rn z)).1 (le_antisymm uz1 (by linarith))
    rw [this]; simp
  have d0 : 0 < 1 - m ^ 2 := by nlinarith
  refine ⟨(⟪r u, r z⟫_ℝ - m * ⟪r u, r w⟫_ℝ) / (1 - m ^ 2), (⟪r u, r w⟫_ℝ - m * ⟪r u, r z⟫_ℝ) / (1 - m ^ 2), div_nonneg (by nlinarith) d0.le,
    div_nonneg (by nlinarith) d0.le, ?_⟩
  set α := (⟪r u, r z⟫_ℝ - m * ⟪r u, r w⟫_ℝ) / (1 - m ^ 2) with hα
  set β := (⟪r u, r w⟫_ℝ - m * ⟪r u, r z⟫_ℝ) / (1 - m ^ 2) with hβ
  have ry : ∀ v, Blocks (orthGraph x) S y v → ⟪ray x y, r v⟫_ℝ = 0 := fun v hv => by
    change ⟪ray x y, s v • ray x v⟫_ℝ = 0; rw [real_inner_smul_right, hU.adj hv.2, mul_zero]
  let t := r u - (α • r z + β • r w)
  have wz : ⟪r w, r z⟫_ℝ = m := by rw [hm, real_inner_comm]
  have t1 : ⟪t, r z⟫_ℝ = 0 := by
    simp only [t, inner_sub_left, inner_add_left, real_inner_smul_left, self_inner (rn z), wz, hα, hβ]; field_simp; ring
  have t2 : ⟪t, r w⟫_ℝ = 0 := by
    simp only [t, inner_sub_left, inner_add_left, real_inner_smul_left, self_inner (rn w), ← hm, hα, hβ]; field_simp; ring
  have t3 : ⟪t, ray x y⟫_ℝ = 0 := by
    rw [real_inner_comm]
    simp only [t, inner_sub_right, inner_add_right, real_inner_smul_right, ry u hu, ry z hz, ry w hw]; ring
  have np : ∀ c : ℝ, r w ≠ c • r z := by
    intro c e
    have e1 := congrArg (fun v => ⟪v, r z⟫_ℝ) e
    have e2 := congrArg (fun v => ⟪v, r w⟫_ℝ) e
    simp only [real_inner_smul_left, self_inner (rn z), self_inner (rn w), wz, ← hm] at e1 e2
    nlinarith
  obtain ⟨c, hc⟩ := BowTies.perp_unique (norm_ne_zero_iff.1 (by rw [rn z]; norm_num)) (norm_ne_zero_iff.1 (by rw [hU.unit y]; norm_num)) np
    (ry z hz) (ry w hw) t1 t2
  have : t = 0 := by
    rw [hc, real_inner_smul_left, self_inner (hU.unit y), mul_one] at t3
    rw [hc, t3, zero_smul]
  exact sub_eq_zero.1 this

/-! ### Islands -/

omit hU in
lemma dist_bdd (P Q : Set E) : BddBelow {t | ∃ p ∈ border P, ∃ q ∈ border Q, t = lineAngle p q} :=
  ⟨0, by rintro _ ⟨p, -, q, -, rfl⟩; exact FrameRings.lineAngle_nonneg _ _⟩

omit hU in
lemma islandDist_le {p q : E} (hp : p ∈ border P) (hq : q ∈ border Q) : islandDist P Q ≤ lineAngle p q :=
  csInf_le (dist_bdd P Q) ⟨p, hp, q, hq, rfl⟩

lemma island_unit (h : IsIsland x T P S F) : ∃ p, p ∈ border P := by
  obtain ⟨h1, h2, p, hp⟩ := h.spec hU
  obtain ⟨F0, -⟩ := Finset.card_pos.1 (by rw [(hU.sys.tri F h1.miss.1).card_eq]; norm_num : 0 < F.card)
  obtain ⟨v, hv, -⟩ := h1.two hU.sys F0
  have p0 : p ≠ 0 := near_ne ((h2 ▸ hp : p ∈ openCaps x S) v hv)
  have u1 : StarBases.un p ∈ Metric.sphere (0 : E) 1 := by simpa using StarBases.norm_un p0
  refine ⟨StarBases.un p, subset_closure (Set.mem_inter ?_ u1)⟩
  rw [h2] at hp ⊢
  intro v hv; exact smul_near (inv_ne_zero (norm_ne_zero_iff.2 p0)) (hp v hv)

lemma le_islandDist (h : IsIsland x T P S F) (h' : IsIsland x T Q S' F') {t : ℝ} (ht : ∀ p ∈ border P, ∀ q ∈ border Q, t ≤ lineAngle p q) :
    t ≤ islandDist P Q := by
  obtain ⟨p, hp⟩ := island_unit hU h
  obtain ⟨q, hq⟩ := island_unit hU h'
  refine le_csInf ⟨_, p, hp, q, hq, rfl⟩ ?_
  rintro _ ⟨p, hp, q, hq, rfl⟩; exact ht p hp q hq

omit hU in
lemma lt_of_dist {t : ℝ} (hne : (border P).Nonempty ∧ (border Q).Nonempty) (h : islandDist P Q < t) :
    ∃ p ∈ border P, ∃ q ∈ border Q, lineAngle p q < t := by
  obtain ⟨⟨p, hp⟩, q, hq⟩ := hne
  have ne : {t | ∃ p ∈ border P, ∃ q ∈ border Q, t = lineAngle p q}.Nonempty := ⟨_, p, hp, q, hq, rfl⟩
  obtain ⟨_, ⟨p, hp, q, hq, rfl⟩, k⟩ := exists_lt_of_csInf_lt ne h
  exact ⟨p, hp, q, hq, k⟩

omit hU in
lemma islandDist_comm (P Q : Set E) : islandDist P Q = islandDist Q P := by
  unfold islandDist; congr 1; ext t
  exact ⟨fun ⟨p, hp, q, hq, e⟩ => ⟨q, hq, p, hp, by rw [e, FrameRings.lineAngle_comm]⟩,
    fun ⟨p, hp, q, hq, e⟩ => ⟨q, hq, p, hp, by rw [e, FrameRings.lineAngle_comm]⟩⟩

/-- A unit vector of an island is in the closed caps and strictly near the selected rays. -/
lemma island_strict (h : IsIsland x T P S F) {p : E} (hp : p ∈ P) (h1 : ‖p‖ = 1) :
    p ∈ closedCaps x S ∧ ∀ v ∈ S, 1 / 2 < ⟪p, ray x v⟫_ℝ ^ 2 := by
  obtain ⟨-, e, -⟩ := h.spec hU
  rw [e] at hp
  have k : ∀ v ∈ S, 1 / 2 < ⟪p, ray x v⟫_ℝ ^ 2 := fun v hv => (hU.near h1 v).1 (hp v hv)
  exact ⟨⟨h1, fun v hv => (k v hv).le⟩, k⟩

lemma forced_dist (h : IsIsland x T P S F) (h' : IsIsland x T Q S' F') : Forced x S S' (islandDist P Q) := by
  refine ⟨fun y hy z w hz hw => le_islandDist hU h h' fun p hp q hq => ?_, fun y hy z w hz hw => le_islandDist hU h h' fun p hp q hq => ?_⟩ <;>
    rw [h.border hU] at hp <;> rw [h'.border hU] at hq
  · exact (forced_of hU hp hq).1 y hy z w hz hw
  · exact (forced_of hU hp hq).2 y hy z w hz hw

/-- The test holds for two islands at distance strictly below `d ≤ 45°`. -/
theorem near_ratio (h : IsIsland x T P S F) (h' : IsIsland x T Q S' F') {d : ℝ} (d1 : d ≤ pi / 4) (hd : islandDist P Q < d) {y z w : V}
    (hy : y ∈ S') (hz : Blocks (orthGraph x) S y z) (hw : Blocks (orthGraph x) S y w) : ratio d < |⟪ray x z, ray x w⟫_ℝ| := by
  obtain ⟨p, hp, q, hq, k⟩ := lt_of_dist ⟨island_unit hU h, island_unit hU h'⟩ hd
  rw [h.border hU] at hp
  rw [h'.border hU] at hq
  rw [← cos_lineAngle hU]
  exact ratio_lt (FrameRings.lineAngle_nonneg _ _) (FrameRings.lineAngle_le _ _) d1 ((closed_distance hU hp hq hy hz hw).1.trans_lt k)

theorem close_le_test {d : ℝ} (d1 : d ≤ pi / 4) : closeGraph x T d ≤ testGraph x T d := by
  rintro S S' ⟨hne, P, Q, F, F', h, h', hd⟩
  have hd1 : islandDist P Q < d := by rcases hd with k | k; exacts [k, by rwa [islandDist_comm]]
  refine ⟨hne, ⟨F, (h.spec hU).1⟩, ⟨F', (h'.spec hU).1⟩, fun y hy z w hz hw => near_ratio hU h h' d1 hd1 hy.1 hz hw,
    fun y hy z w hz hw => near_ratio hU h' h d1 (by rwa [islandDist_comm]) hy.1 hz hw⟩

end
end SeparatedIslands
