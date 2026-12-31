import SixNeighbours.Choices
import SixNeighbours.Numbers
import FifthNeighbour.Quadratic

/-! Sections 3 and 4 for the five bases: how many rays each position of the neighbour of `s` needs. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches FifthNeighbour

set_option linter.unusedSectionVars false

namespace SixNeighbours

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E}
variable {h h' k k' s I : V} {X Y O : ZMod 4 → V} {A : ZMod 4 → ℝ} {D : ℝ}

/-- `t - 1/t` is injective for positive `t`. -/
theorem root_unique {t u : ℝ} (t0 : 0 < t) (u0 : 0 < u) (e : t - 1 / t = u - 1 / u) : t = u := by
  have : (t - u) * (1 + 1 / (t * u)) = 0 := by
    have : (t - u) * (1 + 1 / (t * u)) = t - 1 / t - (u - 1 / u) := by field_simp; ring
    rw [this, e, sub_self]
  have q : 0 < 1 + 1 / (t * u) := by positivity
  linarith [(mul_eq_zero.1 this).resolve_right q.ne']

namespace Fig

theorem used (F : Fig x T p a b h h' k k' s X Y O I A D) (i : ZMod 4) : O i ∈ usedRays x T p :=
  Finset.mem_biUnion.2 ⟨_, F.memO i, by simp⟩

/-- The four outer rays are different: they lie in different quadrants. -/
theorem outer_inj (F : Fig x T p a b h h' k k' s X Y O I A D) {i j : ZMod 4} (e : O i = O j) : i = j := by
  obtain ⟨-, -, o0, o1, o2, o3⟩ := F.slopes
  have D0 := F.D0
  have a0 := F.A0 0; have a1 := F.A0 1; have a2 := F.A0 2; have a3 := F.A0 3
  have h0 : 0 < (A 0 + 1 / A 0) / D := by positivity
  have h1 : 0 < (A 1 + 1 / A 1) / D := by positivity
  have h2 : 0 < (A 2 + 1 / A 2) / D := by positivity
  have h3 : 0 < (A 3 + 1 / A 3) / D := by positivity
  have e1 := congrArg (fun y => (slope p a b (x y)).1) e
  have e2 := congrArg (fun y => (slope p a b (x y)).2) e
  rcases four i with rfl | rfl | rfl | rfl <;> rcases four j with rfl | rfl | rfl | rfl <;> first
    | rfl
    | (exfalso; simp only [o0, o1, o2, o3] at e1 e2; linarith)

/-- **`s` meets no outer ray**: the three right angles of 051p hold, and the two choices of 051p exclude each other.  No bound on the number of rays. -/
theorem none (F : Fig x T p a b h h' k k' s X Y O I A D) (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    (hs : ∀ i, ¬Orth x s (O i)) : False := by
  have right : ∀ i, i ≠ 0 → Orth x (O i) (O (i + 1)) := by
    intro i hi
    rcases F.contact hx hT hp hB hi with o | ⟨y, w, e | e⟩
    exacts [o, absurd e.sz (hs _), absurd e.sz (hs _)]
  have r1 := F.ratio_eq hp (right 1 (by decide))
  have r2 := F.ratio_eq hp (right 2 (by decide))
  have r3 := F.ratio_eq hp (right 3 (by decide))
  rw [show (1 + 1 : ZMod 4) = 2 from rfl] at r1
  rw [show (2 + 1 : ZMod 4) = 3 from rfl] at r2
  rw [show (3 + 1 : ZMod 4) = 0 from rfl] at r3
  have D0 := F.D0
  have a0 := F.A0 0; have a1 := F.A0 1; have a2 := F.A0 2; have a3 := F.A0 3
  have t1 := F.order hx hT hp hB (i := 1) (by decide)
  have t2 := F.order hx hT hp hB (i := 2) (by decide)
  have t3 := F.order hx hT hp hB (i := 3) (by decide)
  rw [show (1 + 1 : ZMod 4) = 2 from rfl] at t1
  rw [show (2 + 1 : ZMod 4) = 3 from rfl] at t2
  rw [show (3 + 1 : ZMod 4) = 0 from rfl] at t3
  have top := F.top
  have D1 : D < 1 := by by_contra! c; nlinarith
  have f1 := F.first hx hT hp hB (hs 1) D1
  have f2 := F.second hx hT hp hB (hs 0) D1
  have K1 := root_unique (t := A 1 / A 2) (u := A 3 / A 0) (by positivity) (by positivity) (by rw [one_div_div, one_div_div, r1, r3])
  have K2 := root_unique (t := A 2 / A 3) (u := A 3 / A 0) (by positivity) (by positivity) (by rw [one_div_div, one_div_div, r2, r3])
  obtain ⟨K, hK⟩ : ∃ K, K = A 3 / A 0 := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  rw [← hK] at K1 K2
  have e3 : A 3 = K * A 0 := by rw [hK]; field_simp
  have e2 : A 2 = K ^ 2 * A 0 := by rw [div_eq_iff a3.ne'] at K2; rw [K2, e3]; ring
  have e1 : A 1 = K ^ 3 * A 0 := by rw [div_eq_iff a2.ne'] at K1; rw [K1, e2]; ring
  have eD : D = 1 / K ^ 3 := by
    rw [e1] at top
    have : K ^ 3 * D = 1 := by apply mul_right_cancel₀ a0.ne'; linarith
    field_simp; linarith
  have kk : (K ^ 2) ^ 2 = K ^ 2 + 1 := by
    rw [e3, eD] at r3
    field_simp at r3
    linarith
  generalize A 0 = α at *
  have hW : 1 + D ^ 2 = 2 / K ^ 2 := by
    rw [eD]; field_simp
    linear_combination (K ^ 2 + 1) * kk - kk * 2 + (0 : ℝ) * kk
  have hL : D ^ 2 / (1 + D ^ 2) = 1 - K ^ 2 / 2 := by
    have : D ^ 2 = 2 / K ^ 2 - 1 := by linarith
    rw [hW, this]; field_simp
  rw [hL] at f1 f2
  obtain ⟨i, f1⟩ := f1
  obtain ⟨j, f2⟩ := f2
  refine quadratic (U := K ^ 2) (W := K ^ 2 / 2) (L := 1 - K ^ 2 / 2) (a := α ^ 2) kk (by positivity) rfl rfl (by positivity) (m := i) (n := j) ?_ ?_
  · have c1 : 1 / (α * A 2) = 1 / (K ^ 2 * α ^ 2) := by rw [e2]; congr 1; ring
    have c2 : (A 1 + 1 / A 1) / D / A 2 = (K ^ 2) ^ 2 + 1 / (K ^ 2 * α ^ 2) := by rw [e1, e2, eD]; field_simp
    have c3 : (1 - K ^ 2 / 2) / (α * A 2) = (1 - K ^ 2 / 2) / (K ^ 2 * α ^ 2) := by rw [e2]; congr 1; ring
    rw [c1, c2, c3] at f1; exact f1
  · have c1 : A 1 * A 3 * (1 + D ^ 2) = (K ^ 2) ^ 2 * α ^ 2 / (K ^ 2 / 2) := by rw [hW, e1, e3]; field_simp
    have c3 : A 1 * A 3 * D ^ 2 = (K ^ 2) ^ 2 * (1 - K ^ 2 / 2) * α ^ 2 / (K ^ 2 / 2) := by
      have : D ^ 2 = 2 / K ^ 2 - 1 := by linarith
      rw [this, e1, e3]; field_simp
    have c2 : A 3 * (α * D + (α + 1 / α) / D) = (K ^ 2) ^ 2 * (1 + α ^ 2 / (K ^ 2 / 2)) := by
      have : A 3 * (α * D + (α + 1 / α) / D) = A 1 * A 3 * (1 + D ^ 2) + K ^ 4 := by rw [e1, e3, eD]; field_simp; ring
      rw [this, c1]; ring
    rw [c1, c2, c3] at f2; exact f2

set_option maxHeartbeats 1000000 in
/-- **`s` meets `O 0`** (in the text `z = O₀`): with `N` as in `mixed`, there are at least `|N| + |used| + 15` rays. -/
theorem zero (F : Fig x T p a b h h' k k' s X Y O I A D) (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    (hs : ∀ i, i ≠ 0 → ¬Orth x s (O i)) {N : Finset V} (hN : ∀ u ∈ N, (¬Active x p u ∨ Orth x s u) ∧ u ∉ usedRays x T p) :
    N.card + (usedRays x T p).card + 15 ≤ Fintype.card V := by
  have r1 : A 1 / A 2 - A 2 / A 1 = D := by
    rcases F.contact hx hT hp hB (i := 1) (by decide) with o | ⟨y, w, e | e⟩
    exacts [F.ratio_eq hp o, absurd e.sz (hs _ (by decide)), absurd e.sz (hs _ (by decide))]
  have r2 : A 2 / A 3 - A 3 / A 2 = D := by
    rcases F.contact hx hT hp hB (i := 2) (by decide) with o | ⟨y, w, e | e⟩
    exacts [F.ratio_eq hp o, absurd e.sz (hs _ (by decide)), absurd e.sz (hs _ (by decide))]
  have D0 := F.D0
  have a0 := F.A0 0; have a1 := F.A0 1; have a2 := F.A0 2; have a3 := F.A0 3
  have t1 : A 2 < A 1 := F.order hx hT hp hB (i := 1) (by decide)
  have t2 : A 3 < A 2 := F.order hx hT hp hB (i := 2) (by decide)
  have t3 : A 0 < A 3 := F.order hx hT hp hB (i := 3) (by decide)
  have top := F.top
  have D1 : D < 1 := by by_contra! c; nlinarith
  obtain ⟨j, f1⟩ := F.first hx hT hp hB (hs 1 (by decide)) D1
  obtain ⟨m, k, cnt, c⟩ := F.mixed hx hT hp hB (hs 1 (by decide)) (hs 3 (by decide)) hN
  suffices 8 ≤ m by omega
  by_contra! m7
  have K1 := root_unique (t := A 1 / A 2) (u := A 2 / A 3) (by positivity) (by positivity) (by rw [one_div_div, one_div_div, r1, r2])
  obtain ⟨K, hK⟩ : ∃ K, K = A 2 / A 3 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = A 3 / A 0 := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  have K1' : 1 < K := by rw [hK, one_lt_div a3]; exact t2
  have G1 : 1 < G := by rw [hG, one_lt_div a0]; exact t3
  have G0 : 0 < G := by linarith
  rw [← hK] at K1
  have e3 : A 3 = G * A 0 := by rw [hG]; field_simp
  have e2 : A 2 = K * G * A 0 := by rw [mul_assoc, ← e3, hK]; field_simp
  have e1 : A 1 = K ^ 2 * G * A 0 := by rw [div_eq_iff a2.ne'] at K1; rw [K1, e2]; ring
  have eD : D = 1 / (K ^ 2 * G) := by
    rw [e1] at top
    have : K ^ 2 * G * D = 1 := by apply mul_right_cancel₀ a0.ne'; linarith
    field_simp; linarith
  have kD : K - 1 / K = D := by rw [hK, one_div_div]; exact r2
  -- `G (K³ - K) = 1`
  have kG : (K ^ 3 - K) * G = 1 := by
    rw [eD] at kD; field_simp at kD; linear_combination kD
  have K3 : K ^ 3 < K + 1 := by nlinarith [mul_pos K0 (mul_pos (sub_pos.2 K1') (by linarith : 0 < K + 1))]
  have K2 : K ^ 2 < K + 1 := by nlinarith
  have WK := wk_one K1' kD K3
  have W0 : 0 < 1 / (1 + D ^ 2) := by positivity
  generalize A 0 = α at *
  have pp : 0 < K ^ 2 * G := by positivity
  -- the first choice
  have P1 : α * A 2 ≤ 1 := by
    have q1 : 1 < A 1 * A 1 / (α * A 2) := by rw [one_lt_div (by positivity)]; nlinarith
    refine first_le (L := D ^ 2 / (1 + D ^ 2)) (c := A 1 * A 1 / (α * A 2)) (by positivity) (by positivity) q1 ?_ (j := j) ?_
    · have : A 1 * A 1 / (α * A 2) ≤ 1 / D ^ 2 := by
        rw [← top, div_le_div_iff₀ (by positivity) (by positivity)]
        have : α * α ≤ α * A 2 := by nlinarith
        have : A 1 * D * (A 1 * D) ≤ α * A 2 := by rw [top]; exact this
        rw [top]; nlinarith
      calc (A 1 * A 1 / (α * A 2) + 1) * (D ^ 2 / (1 + D ^ 2)) ≤ (1 / D ^ 2 + 1) * (D ^ 2 / (1 + D ^ 2)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 1 := by field_simp
    · have : (A 1 + 1 / A 1) / D / A 2 = A 1 * A 1 / (α * A 2) + 1 / (α * A 2) := by rw [← top]; field_simp
      rw [this] at f1; exact f1
  have y1 : K ≤ 1 / (G * α ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; rw [e2] at P1
    have : K * (G * α ^ 2) = α * (K * G * α) := by ring
    linarith
  -- the products from `X 0`, `Y 3`
  have x1 : K ^ 2 * G * (G + K) ≤ 1 / α * ((A 3 + 1 / A 3) / D) := by
    have : 1 / α * ((A 3 + 1 / A 3) / D) = K ^ 2 * G * (G + 1 / (G * α ^ 2)) := by rw [e3, eD]; field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) pp.le
  have x2 : 0 < 1 / α * (A 3 * D) := by positivity
  have y2 : K ^ 3 * G < A 2 * ((A 3 + 1 / A 3) / D) := by
    have : A 2 * ((A 3 + 1 / A 3) / D) = K ^ 3 * G + K ^ 3 * G ^ 3 * α ^ 2 := by rw [e2, e3, eD]; field_simp; ring
    rw [this]; have : 0 < K ^ 3 * G ^ 3 * α ^ 2 := by positivity
    linarith
  have y3 : 0 < A 2 * (A 3 * D) := by positivity
  have k3 : K ^ 3 < K ^ 3 * G := by have := pow_pos K0 3; nlinarith
  have k4 : K ^ 4 < K ^ 2 * G * (G + K) := by
    have : K ^ 2 * (1 + K) < K ^ 2 * (G * (G + K)) := mul_lt_mul_of_pos_left (by nlinarith) (by positivity)
    nlinarith [mul_pos (pow_pos K0 2) (sub_pos.2 K2)]
  rcases c with ⟨hk, c⟩ | ⟨hk, c⟩ | ⟨hk, c⟩ | ⟨hk, c⟩ | ⟨hk, c⟩
  · refine big W0 K1'.le WK (n := 3) (by omega) (lt_of_lt_of_le ?_ x1) c
    nlinarith [pow_pos K0 3, pow_lt_pow_right₀ K1' (by norm_num : 3 < 4)]
  · refine big W0 K1'.le WK (n := 4) (by omega) (k4.trans_le ?_) c
    rw [mul_add]; linarith
  · refine big W0 K1'.le WK (n := 3) (by omega) ?_ c
    rw [mul_add]; linarith
  · exact big W0 K1'.le WK (n := 3) (by omega) (k3.trans y2) c
  · refine big' W0 K1'.le WK (n := 4) (by omega) ?_ c
    have two : ∀ t : ℝ, 0 < t → 2 ≤ t + 1 / t := by
      intro t t0
      have : t + 1 / t - 2 = (t - 1) ^ 2 / t := by field_simp; ring
      have := div_nonneg (sq_nonneg (t - 1)) t0.le
      linarith
    have q1 := div_le_div_of_nonneg_right (two _ a1) D0.le
    have q3 := div_le_div_of_nonneg_right (two _ a3) D0.le
    have e : 2 / D = 2 * (K ^ 2 * G) := by rw [eD]; field_simp
    rw [e] at q1 q3
    refine lt_of_lt_of_le ?_ (mul_le_mul q1 q3 (by positivity) (by positivity))
    have : 0 < K ^ 4 := by positivity
    have : K ^ 4 * 1 < K ^ 4 * (4 * G ^ 2) := mul_lt_mul_of_pos_left (by nlinarith) this
    nlinarith

set_option maxHeartbeats 1000000 in
/-- **`s` meets `O 2`** (in the text `z = O₂`): a shortest path for the choice `X 0, Y 3, O 1, O 3` has at least seven pairs, and with seven
pairs there are none of the relations that would save rays. -/
theorem two_core (F : Fig x T p a b h h' k k' s X Y O I A D) (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    (hs : ∀ i, i ≠ 2 → ¬Orth x s (O i)) {N : Finset V} (hN : ∀ u ∈ N, (¬Active x p u ∨ Orth x s u) ∧ u ∉ usedRays x T p) :
    ∃ m, N.card + (usedRays x T p).card + 2 * m ≤ Fintype.card V + 1 ∧ 7 ≤ m ∧
      (m = 7 → A 1 / A 2 - A 2 / A 1 ≠ D ∧ A 2 / A 3 - A 3 / A 2 ≠ D ∧ A 2 ^ 2 ≠ A 1 * A 3) := by
  have r3 : A 3 / A 0 - A 0 / A 3 = D := by
    rcases F.contact hx hT hp hB (i := 3) (by decide) with o | ⟨y, w, e | e⟩
    exacts [F.ratio_eq hp o, absurd e.sz (hs _ (by decide)), absurd e.sz (hs _ (by decide))]
  have D0 := F.D0
  have a0 := F.A0 0; have a1 := F.A0 1; have a2 := F.A0 2; have a3 := F.A0 3
  have t1 : A 2 < A 1 := F.order hx hT hp hB (i := 1) (by decide)
  have t2 : A 3 < A 2 := F.order hx hT hp hB (i := 2) (by decide)
  have t3 : A 0 < A 3 := F.order hx hT hp hB (i := 3) (by decide)
  have top := F.top
  have D1 : D < 1 := by by_contra! c; nlinarith
  obtain ⟨i, f1⟩ := F.first hx hT hp hB (hs 1 (by decide)) D1
  obtain ⟨j, f2⟩ := F.second hx hT hp hB (hs 0 (by decide)) D1
  obtain ⟨m, k, cnt, c⟩ := F.mixed hx hT hp hB (hs 1 (by decide)) (hs 3 (by decide)) hN
  refine ⟨m, cnt, ?_⟩
  by_cases m8 : 8 ≤ m
  · exact ⟨by omega, fun e => by omega⟩
  obtain ⟨K, hK⟩ : ∃ K, K = A 3 / A 0 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = A 1 / A 3 := ⟨_, rfl⟩
  obtain ⟨B, hBe⟩ : ∃ B, B = A 2 / A 0 := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  have r1 : 1 < r := by rw [hr, one_lt_div a3]; linarith
  have r0 : 0 < r := by linarith
  have B1 : 1 < B := by rw [hBe, one_lt_div a0]; linarith
  have B0 : 0 < B := by linarith
  have e3 : A 3 = K * A 0 := by rw [hK]; field_simp
  have e2 : A 2 = B * A 0 := by rw [hBe]; field_simp
  have e1 : A 1 = r * K * A 0 := by rw [mul_assoc, ← e3, hr]; field_simp
  have eD : D = 1 / (r * K) := by
    rw [e1] at top
    have : r * K * D = 1 := by apply mul_right_cancel₀ a0.ne'; linarith
    field_simp; linarith
  have kD : K - 1 / K = D := by rw [hK, one_div_div]; exact r3
  have kr : r * K ^ 2 = r + 1 := by rw [eD] at kD; field_simp at kD; linarith
  have kr2 : r ^ 2 * K ^ 2 = r ^ 2 + r := by linear_combination r * kr
  have BH : B ^ 2 < r ^ 2 + r := by
    have : B < r * K := by
      rw [e2, e1] at t1
      exact lt_of_mul_lt_mul_right t1 a0.le
    rw [← kr2]; nlinarith
  have two : ∀ t : ℝ, 0 < t → 2 ≤ t + 1 / t := by
    intro t t0
    have : t + 1 / t - 2 = (t - 1) ^ 2 / t := by field_simp; ring
    have := div_nonneg (sq_nonneg (t - 1)) t0.le
    linarith
  have q1 := div_le_div_of_nonneg_right (two _ a1) D0.le
  have q3 := div_le_div_of_nonneg_right (two _ a3) D0.le
  generalize A 0 = α at *
  obtain ⟨n, hn⟩ : ∃ n, n = r ^ 2 + r + 1 := ⟨_, rfl⟩
  have n0 : 0 < n := by rw [hn]; positivity
  have hD2 : 1 + D ^ 2 = n / (r ^ 2 + r) := by
    rw [eD, div_pow, mul_pow, kr2, hn]; field_simp
  have hD2' : D ^ 2 = 1 / (r ^ 2 + r) := by rw [eD, div_pow, mul_pow, kr2, one_pow]
  have hL : D ^ 2 / (1 + D ^ 2) = 1 / n := by rw [hD2, hD2']; field_simp
  obtain ⟨W, hW⟩ : ∃ W, W = (r ^ 2 + r) / n := ⟨_, rfl⟩
  have hW1 : 1 / (1 + D ^ 2) = W := by rw [hD2, hW, one_div_div]
  have hW' : W = (r ^ 2 + r) / (r ^ 2 + r + 1) := by rw [hW, hn]
  have W0 : 0 < W := by rw [hW]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = α ^ 2 * n / r := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have nq : n / q = r / α ^ 2 := by rw [hq]; field_simp
  have Wq : W * q = (r + 1) * α ^ 2 := by rw [hW, hq]; field_simp
  have cu := curves (B := B) (q := q) r1 hn B1 BH q0 (i := i) (j := j)
    (by
      have c1 : 1 / (α * A 2) = n / (B * r * q) := by rw [e2, hq]; field_simp
      have c2 : (A 1 + 1 / A 1) / D / A 2 = (r ^ 2 + r) / B + n / (B * r * q) := by
        rw [← c1, ← kr2, e1, e2, eD]; field_simp
      have c3 : 1 / n / (α * A 2) = 1 / n * (n / (B * r * q)) := by rw [← c1]; ring
      rw [hL, c1, c2, c3] at f1; exact f1)
    (by
      have c1 : A 1 * A 3 * (1 + D ^ 2) = q := by
        have : A 1 * A 3 = (r + 1) * α ^ 2 := by rw [e1, e3, ← kr]; ring
        rw [this, hD2, hq]; field_simp
      have c3 : A 1 * A 3 * D ^ 2 = q * (1 / n) := by
        have : A 1 * A 3 = (r + 1) * α ^ 2 := by rw [e1, e3, ← kr]; ring
        rw [this, hD2', hq]; field_simp
      have c2 : A 3 * (α * D + (α + 1 / α) / D) = r + 1 + q := by
        have : A 3 * (α * D + (α + 1 / α) / D) = A 1 * A 3 * (1 + D ^ 2) + r * K ^ 2 := by rw [e1, e3, eD]; field_simp; ring
        rw [this, c1, kr]; ring
      rw [hL, c1, c2, c3] at f2; exact f2)
  rw [← hW] at cu
  have cu' : q = 1 ∧ B = W + 1 / r ∨ q = r ^ 2 ∧ (B = (r ^ 2 + r + 1) / r ^ 3 ∨ B = W + 1 / r ^ 3) := by rw [← hn]; exact cu
  rw [hW1] at c
  -- the products of the third choice
  have x1 : 1 / α * ((A 3 + 1 / A 3) / D) = r + 1 + (r ^ 2 + r + 1) / q := by
    rw [← hn, nq]
    have : 1 / α * ((A 3 + 1 / A 3) / D) = r * K ^ 2 + r / α ^ 2 := by rw [e3, eD]; field_simp
    rw [this, kr]
  have x2 : 1 / α * (A 3 * D) = 1 / r := by rw [e3, eD]; field_simp
  have y1 : A 2 * ((A 3 + 1 / A 3) / D) = B * (r + W * q) := by
    have : A 2 * ((A 3 + 1 / A 3) / D) = B * (r + r * K ^ 2 * α ^ 2) := by rw [e2, e3, eD]; field_simp; ring
    rw [this, kr, Wq]
  have y2 : A 2 * (A 3 * D) = B * α ^ 2 / r := by rw [e2, e3, eD]; field_simp
  obtain ⟨m7, hq2, hB2, hE⟩ := second_family r1 hW' BH cu' (m := m) (k := k) (by omega) (by
    rcases c with ⟨hk, c⟩ | ⟨hk, c⟩ | ⟨hk, c⟩ | ⟨hk, c⟩ | ⟨hk, c⟩
    · rw [x1] at c; exact Or.inl ⟨hk, c⟩
    · refine Or.inr (Or.inl ⟨hk, ?_⟩)
      rw [mul_add, x1, x2] at c
      have g1 : r + 1 + 1 / r = n / r := by rw [hn]; field_simp
      have g2 : W * (r + 1 + (r ^ 2 + r + 1) / q + 1 / r) = r + 1 + (r ^ 2 + r) / q := by
        have : r + 1 + (r ^ 2 + r + 1) / q + 1 / r = n / r + n / q := by rw [← hn]; linarith
        rw [this, hW]; field_simp
      rw [pow_succ, mul_assoc, g2] at c
      exact c
    · refine Or.inr (Or.inr (Or.inl ⟨hk, ?_⟩))
      rw [mul_add, y1, y2] at c
      rw [← c]; congr 1
      rw [Wq, hq, hn]; field_simp; ring
    · rw [y1] at c; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, c⟩)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hk, le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) c⟩)))
      have e : 2 / D = 2 * (r * K) := by rw [eD]; field_simp
      rw [e] at q1 q3
      refine le_trans (le_of_eq ?_) (mul_le_mul q1 q3 (by positivity) (by positivity))
      rw [← kr2]; ring)
  refine ⟨m7.ge, fun _ => ?_⟩
  rw [hq2] at hE
  obtain ⟨g1, g2, g3⟩ := point_out r1 hW' hB2 hE
  have uniq : ∀ t : ℝ, 0 < t → t - 1 / t = D → t = K := fun t t0 e => root_unique t0 K0 (e.trans kD.symm)
  refine ⟨fun e => g1 ?_, fun e => g2 ?_, fun e => g3 ?_⟩
  · have := uniq (A 1 / A 2) (by positivity) (by rw [one_div_div]; exact e)
    rw [e1, e2] at this; field_simp at this; linarith
  · have := uniq (A 2 / A 3) (by positivity) (by rw [one_div_div]; exact e)
    rw [e2, e3] at this; field_simp at this
    rw [this]; field_simp; linarith
  · rw [e1, e2, e3] at e
    have : B ^ 2 * α ^ 2 = (r * K ^ 2) * α ^ 2 := by linear_combination e
    rw [← kr]; exact mul_right_cancel₀ (by positivity) this

/-- **`s` meets `O 2`**: `N₀` is a set of inactive rays, `c`, `w` a pair at `s` outside the untouched bases.  At least `|N₀| + |used| + 17` rays. -/
theorem two (F : Fig x T p a b h h' k k' s X Y O I A D) (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    (hz : ∀ z ∈ usedRays x T p, ∀ z' ∈ usedRays x T p, Orth x s z → Orth x s z' → z = z') (hs2 : Orth x s (O 2))
    {N₀ : Finset V} (hN : ∀ u ∈ N₀, ¬Active x p u) {c w : V} (P : Pair x p ∅ s c w) (hc : c ∉ usedRays x T p) (hw : w ∉ usedRays x T p) :
    N₀.card + (usedRays x T p).card + 17 ≤ Fintype.card V := by
  have hs : ∀ i, i ≠ 2 → ¬Orth x s (O i) := fun i hi o => hi (F.outer_inj (hz _ (F.used i) _ (F.used 2) o hs2))
  have act : ∀ u ∈ usedRays x T p, Active x p u := fun u hu => mult_active hx hT (mem_used.1 hu)
  have valid : ∀ M : Finset V, (∀ u ∈ M, Active x p u ∧ Orth x s u ∧ u ∉ usedRays x T p) → (∀ u ∈ N₀ ∪ M, (¬Active x p u ∨ Orth x s u) ∧
      u ∉ usedRays x T p) ∧ (N₀ ∪ M).card = N₀.card + M.card := by
    intro M hM
    refine ⟨fun u hu => ?_, Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun u h1 h2 => hN u h1 (hM u h2).1)⟩
    rcases Finset.mem_union.1 hu with h | h
    · exact ⟨Or.inl (hN u h), fun q => hN u h (act u q)⟩
    · exact ⟨Or.inr (hM u h).2.1, (hM u h).2.2⟩
  obtain ⟨v1, v2⟩ := valid {c, w} (by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    exacts [⟨P.au, P.gu, hc⟩, ⟨P.aw, P.gw, hw⟩])
  rw [Finset.card_pair (orth_ne hx P.uw)] at v2
  obtain ⟨m, cnt, m7, sp⟩ := F.two_core hx hT hp hB hs v1
  by_cases m8 : m = 7
  swap
  · omega
  -- seven pairs: `s` has two more pairs
  obtain ⟨n1, n2, n3⟩ := sp m8
  obtain ⟨y₁, w₁, E1⟩ : ∃ y w, Extra x p a b s (O 2) (O 1) y w := by
    rcases F.contact hx hT hp hB (i := 1) (by decide) with o | ⟨y, w, e | e⟩
    exacts [absurd (F.ratio_eq hp o) n1, absurd e.sz (hs _ (by decide)), ⟨y, w, e⟩]
  obtain ⟨y₂, w₂, E2⟩ : ∃ y w, Extra x p a b s (O 2) (O 3) y w := by
    rcases F.contact hx hT hp hB (i := 2) (by decide) with o | ⟨y, w, e | e⟩
    exacts [absurd (F.ratio_eq hp o) n2, ⟨y, w, e⟩, absurd e.sz (hs _ (by decide))]
  have no12 : ¬Orth x (O 1) (O 2) := fun o => n1 (F.ratio_eq hp (i := 1) o)
  have no23 : ¬Orth x (O 2) (O 3) := fun o => n2 (F.ratio_eq hp (i := 2) o)
  obtain ⟨r₁, p1, l1, d1⟩ := E1.multiple hx hp F.ax (F.acO _) (F.acO _)
  obtain ⟨r₂, p2, l2, d2⟩ := E2.multiple hx hp F.ax (F.acO _) (F.acO _)
  have zz : 0 ≤ dot (slope p a b (x (O 2))) (slope p a b (x (O 2))) := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have ne : y₁ ≠ y₂ := by
    rintro rfl
    have e : (r₁ - r₂) * dot (slope p a b (x (O 2))) (slope p a b (x (O 2))) = 0 := by
      have := congrArg (fun z => dot z (slope p a b (x (O 2)))) (l1.symm.trans l2)
      simp only [dot_smul] at this
      linear_combination this
    have s0 := E1.same
    rw [l1, dot_smul] at s0
    have e' : r₁ = r₂ := by
      rcases mul_eq_zero.1 e with e | e
      · linarith
      · rw [e] at s0; norm_num at s0
    have f1 := F.outer_dot 1
    have f2 := F.outer_dot 2
    rw [show (1 + 1 : ZMod 4) = 2 from rfl] at f1
    rw [show (2 + 1 : ZMod 4) = 3 from rfl] at f2
    rw [f1] at d1
    rw [dot_comm, f2, ← e'] at d2
    have D0 := F.D0
    have a1 := F.A0 1; have a2 := F.A0 2; have a3 := F.A0 3
    have g : A 1 / A 2 - A 2 / A 1 = A 2 / A 3 - A 3 / A 2 := by
      have := mul_left_cancel₀ p1.ne' (d1.trans d2.symm)
      rw [div_left_inj' D0.ne'] at this
      linarith
    have := root_unique (t := A 1 / A 2) (u := A 2 / A 3) (by positivity) (by positivity) (by rw [one_div_div, one_div_div, g])
    field_simp at this
    exact n3 (by linarith)
  have side : ∀ {y y' w'}, Active x p y' → (∃ r : ℝ, 0 < r ∧ slope p a b (x y) = r • slope p a b (x (O 2))) →
      (∃ r : ℝ, 0 < r ∧ slope p a b (x y') = r • slope p a b (x (O 2))) → Active x p y → Orth x y' w' → y ≠ w' := by
    rintro y y' w' ay' ⟨r, r0, l⟩ ⟨r', r0', l'⟩ ay o rfl
    have := (orth_iff hp F.ax ay' ay).1 o
    rw [l, l', dot_smul, dot_smul'] at this
    have := mul_nonneg r0'.le (mul_nonneg r0.le zz)
    linarith
  have q1 : ∃ r : ℝ, 0 < r ∧ slope p a b (x y₁) = r • slope p a b (x (O 2)) := ⟨r₁, p1, l1⟩
  have q2 : ∃ r : ℝ, 0 < r ∧ slope p a b (x y₂) = r • slope p a b (x (O 2)) := ⟨r₂, p2, l2⟩
  have q0 : ∃ r : ℝ, 0 < r ∧ slope p a b (x (O 2)) = r • slope p a b (x (O 2)) := ⟨1, one_pos, by rw [one_smul]⟩
  have u1 : y₁ ∉ usedRays x T p := fun q => no12 (hz _ q _ (F.used 2) E1.pair.gu hs2 ▸ E1.meet)
  have u2 : y₂ ∉ usedRays x T p := fun q => no23 (osymm (hz _ q _ (F.used 2) E2.pair.gu hs2 ▸ E2.meet))
  have u3 : w₁ ∉ usedRays x T p := fun q => side E1.pair.au q0 q1 (F.acO 2) E1.pair.uw (hz _ q _ (F.used 2) E1.pair.gw hs2).symm
  have u4 : w₂ ∉ usedRays x T p := fun q => side E2.pair.au q0 q2 (F.acO 2) E2.pair.uw (hz _ q _ (F.used 2) E2.pair.gw hs2).symm
  obtain ⟨v1, v2⟩ := valid {y₁, w₁, y₂, w₂} (by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    exacts [⟨E1.pair.au, E1.pair.gu, u1⟩, ⟨E1.pair.aw, E1.pair.gw, u3⟩, ⟨E2.pair.au, E2.pair.gu, u2⟩, ⟨E2.pair.aw, E2.pair.gw, u4⟩])
  have c4 : ({y₁, w₁, y₂, w₂} : Finset V).card = 4 := by
    have m1 : y₁ ≠ w₁ := orth_ne hx E1.pair.uw
    have m2 : y₂ ≠ w₂ := orth_ne hx E2.pair.uw
    have m3 : y₁ ≠ w₂ := side E2.pair.au q1 q2 E1.pair.au E2.pair.uw
    have m4 : w₁ ≠ y₂ := (side E1.pair.au q2 q1 E2.pair.au E1.pair.uw).symm
    have m5 : w₁ ≠ w₂ := by
      rintro rfl
      exact ne (partner hx hp E1.pair.symm E2.pair.symm).2
    rw [Finset.card_insert_of_notMem (by simp [m1, ne, m3]), Finset.card_insert_of_notMem (by simp [m4, m5]), Finset.card_pair m2]
  rw [c4] at v2
  obtain ⟨m', cnt', m7', -⟩ := F.two_core hx hT hp hB hs v1
  omega

/-- **All positions of the neighbour of `s`.** -/
theorem many (F : Fig x T p a b h h' k k' s X Y O I A D) (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    (hz : ∀ z ∈ usedRays x T p, ∀ z' ∈ usedRays x T p, Orth x s z → Orth x s z' → z = z')
    {N₀ : Finset V} (hN : ∀ u ∈ N₀, ¬Active x p u) {c w : V} (P : Pair x p ∅ s c w) (hc : c ∉ usedRays x T p) (hw : w ∉ usedRays x T p) :
    N₀.card + (usedRays x T p).card + 17 ≤ Fintype.card V := by
  have act : ∀ u ∈ usedRays x T p, Active x p u := fun u hu => mult_active hx hT (mem_used.1 hu)
  have only : ∀ {j}, Orth x s (O j) → ∀ i, i ≠ j → ¬Orth x s (O i) :=
    fun hj i hi o => hi (F.outer_inj (hz _ (F.used i) _ (F.used _) o hj))
  -- the first family
  have fam : ∀ {a b h h' k k' X Y O I A D}, Fig x T p a b h h' k k' s X Y O I A D → (∀ i, i ≠ 0 → ¬Orth x s (O i)) →
      N₀.card + (usedRays x T p).card + 17 ≤ Fintype.card V := by
    intro a b h h' k k' X Y O I A D F hs
    have cd : (N₀ ∪ {c, w}).card = N₀.card + 2 := by
      rw [Finset.card_union_of_disjoint, Finset.card_pair (orth_ne hx P.uw)]
      refine Finset.disjoint_left.2 fun u h1 h2 => hN u h1 ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl
      exacts [P.au, P.aw]
    have := F.zero hx hT hp hB hs (N := N₀ ∪ {c, w}) (by
      intro u hu
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | rfl | rfl
      exacts [⟨Or.inl (hN u h), fun q => hN u h (act u q)⟩, ⟨Or.inr P.gu, hc⟩, ⟨Or.inr P.gw, hw⟩])
    omega
  obtain ⟨a', b', A', M⟩ := F.mirror
  by_cases h0 : Orth x s (O 0)
  · exact fam F (only h0)
  by_cases h1 : Orth x s (O 1)
  · exact fam M fun i hi => only h1 (1 - i) fun e => hi (by simpa using e)
  by_cases h2 : Orth x s (O 2)
  · exact F.two hx hT hp hB hz h2 hN P hc hw
  by_cases h3 : Orth x s (O 3)
  · exact M.two hx hT hp hB hz (show Orth x s (O (1 - 2)) from h3) hN P hc hw
  exact (F.none hx hT hp hB fun i => by rcases four i with rfl | rfl | rfl | rfl <;> assumption).elim

end Fig

end SixNeighbours
