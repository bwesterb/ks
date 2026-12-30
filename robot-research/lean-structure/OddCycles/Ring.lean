import TwoAverages.Height
import Mathlib.Data.ZMod.Basic

/-!
# Section 1 of 045b: the directions that keep an odd ring of rays above the threshold

`oriented`: with all inner products positive, two such directions have a cosine above `2√2/3`; `diameter`: the same for the
lines.  The proof here is a computation with two coordinates in the plane of the two directions; the text uses arcs.
-/

open scoped InnerProductSpace
open Classical

namespace OddCycles

open TriangleRules (E)
open TwoAverages (Cand)
open Polygon StarBases

/-- A sign cannot alternate round an odd ring. -/
lemma no_alternation {k : ℕ} (ho : Odd k) (P : ZMod k → Prop) (h : ∀ i, P (i + 1) ↔ ¬P i) : False := by
  have key : ∀ n : ℕ, P (n : ZMod k) ↔ (Even n ↔ P 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => push_cast; rw [h, ih, Nat.even_add_one]; tauto
  have := key k
  rw [ZMod.natCast_self] at this
  have := Nat.not_even_iff_odd.2 ho
  tauto

/-- What is invariant under two steps is constant round an odd ring. -/
lemma const_of_two {k : ℕ} (ho : Odd k) (P : ZMod k → Prop) (h : ∀ i, P (i + 1 + 1) ↔ P i) (i j : ZMod k) : P i ↔ P j := by
  have one : ∀ i, P (i + 1) ↔ P i := by
    by_contra hc
    push Not at hc
    obtain ⟨i, hi⟩ := hc
    refine no_alternation ho (fun j => P (i + j)) fun j => ?_
    have key : ∀ n : ℕ, P (i + n + 1) ↔ ¬P (i + n) := by
      intro n
      induction n with
      | zero => simp only [Nat.cast_zero, add_zero]; tauto
      | succ n ih => push_cast; rw [← add_assoc, h]; tauto
    have : NeZero k := ⟨ho.pos.ne'⟩
    have := key j.val
    rw [ZMod.natCast_zmod_val] at this
    rwa [← add_assoc]
  have key : ∀ n : ℕ, P (i + n) ↔ P i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => push_cast; rw [← add_assoc, one, ih]
  have : NeZero k := ⟨ho.pos.ne'⟩
  have := key (j - i).val
  rw [ZMod.natCast_zmod_val, add_sub_cancel] at this
  exact this.symm

/-- `2√2/3`, the cosine of `2β = 19.47°`. -/
noncomputable def DD : ℝ := 2 * √2 / 3

lemma DD_sq : DD ^ 2 = 8 / 9 := by
  unfold DD; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma DD_pos : 0 < DD := by unfold DD; positivity
lemma DD_lt : DD < 1 := by nlinarith [DD_sq, DD_pos]

/-- The planar computation: `(1, 0)` and `(d, s)` are the two directions, `u`, `v` the projections of two rays. -/
lemma plane {d s u₁ u₂ v₁ v₂ a : ℝ} (ha : 0 < a) (ha2 : a ^ 2 = 1 / 3) (hs : 0 ≤ s) (hd : d ^ 2 + s ^ 2 = 1) (hD : d ≤ DD)
    (u1 : a < u₁) (v1 : a < v₁) (u2 : a < d * u₁ + s * u₂) (v2 : a < d * v₁ + s * v₂)
    (nu : u₁ ^ 2 + u₂ ^ 2 ≤ 1) (nv : v₁ ^ 2 + v₂ ^ 2 ≤ 1) : 0 < u₁ * v₁ + u₂ * v₂ := by
  -- one of them on the far side
  have key : ∀ {u₁ u₂ v₁ v₂ : ℝ}, a < u₁ → a < v₁ → a < d * v₁ + s * v₂ → u₁ ^ 2 + u₂ ^ 2 ≤ 1 → v₁ ^ 2 + v₂ ^ 2 ≤ 1 →
      v₂ < 0 → 0 < u₁ * v₁ + u₂ * v₂ := by
    intro u₁ u₂ v₁ v₂ u1 v1 v2 nu nv neg
    by_contra hc
    push Not at hc
    have u0 : 0 < u₁ := ha.trans u1
    have v0 : 0 < v₁ := ha.trans v1
    have h1 : u₁ * v₁ ≤ u₂ * (-v₂) := by linarith
    have ua : a ^ 2 < u₁ ^ 2 := pow_lt_pow_left₀ u1 ha.le two_ne_zero
    have q1 : u₂ ^ 2 < 2 * u₁ ^ 2 := by linarith
    have q2 : v₁ ^ 2 < 2 * v₂ ^ 2 := by
      have h := pow_le_pow_left₀ (mul_pos u0 v0).le h1 2
      rw [mul_pow, mul_pow, neg_sq] at h
      have hv : 0 < v₂ ^ 2 := by have := mul_pos_of_neg_of_neg neg neg; rwa [← sq] at this
      have hu : 0 < u₁ ^ 2 := by positivity
      have h' := mul_lt_mul_of_pos_right q1 hv
      refine lt_of_mul_lt_mul_left (a := u₁ ^ 2) ?_ hu.le
      linarith
    have sv : s * v₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs neg.le
    have d0 : 0 < d := by
      by_contra h; push Not at h
      have := mul_nonpos_of_nonpos_of_nonneg h v0.le
      linarith
    have s1 : 1 / 3 ≤ s := by
      have : d ^ 2 ≤ 8 / 9 := by rw [← DD_sq]; exact pow_le_pow_left₀ d0.le hD 2
      by_contra h; push Not at h
      have := pow_lt_pow_left₀ h hs two_ne_zero
      norm_num at this; linarith
    have w2 : √2 ^ 2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
    have r0 : 0 < √2 := by positivity
    have q3 : v₁ < √2 * (-v₂) := by
      refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg r0.le (by linarith)) ?_
      rw [mul_pow, w2, neg_sq]; exact q2
    have h2 : a < DD * v₁ + v₂ / 3 := by
      have := mul_le_mul_of_nonneg_right hD v0.le
      have := mul_le_mul_of_nonneg_right s1 (neg_nonneg.2 neg.le)
      linarith
    have h3 : √2 * a < v₁ := by
      have h := mul_lt_mul_of_pos_left h2 r0
      have e : √2 * (DD * v₁ + v₂ / 3) = √2 ^ 2 * (2 / 3) * v₁ - √2 * (-v₂) / 3 := by unfold DD; ring
      rw [e, w2] at h
      linarith
    have h4 := pow_lt_pow_left₀ h3 (by positivity) two_ne_zero
    rw [mul_pow, w2, ha2] at h4
    linarith
  rcases lt_or_ge v₂ 0 with h | h
  · exact key u1 v1 v2 nu nv h
  · rcases lt_or_ge u₂ 0 with h' | h'
    · have := key v1 u1 u2 nv nu h'; linarith
    · have := mul_pos (ha.trans u1) (ha.trans v1); have := mul_nonneg h' h; linarith

lemma exists_perp (p : E) : ∃ n : E, ‖n‖ = 1 ∧ ⟪p, n⟫_ℝ = 0 := by
  have : Nontrivial (ℝ ∙ p)ᗮ := by
    refine Module.nontrivial_of_finrank_pos (R := ℝ) ?_
    have h1 := (ℝ ∙ p).finrank_add_finrank_orthogonal
    have h2 : Module.finrank ℝ (ℝ ∙ p) ≤ 1 := (finrank_span_le_card ({p} : Set E)).trans (by simp)
    have h3 : Module.finrank ℝ E = 3 := by simp [E]
    omega
  obtain ⟨n, hn⟩ := exists_norm_eq (ℝ ∙ p)ᗮ zero_le_one
  exact ⟨n, hn, Submodule.mem_orthogonal_singleton_iff_inner_right.1 n.2⟩

/-- A frame with first vector `p` and `q` in the half-plane of the first two. -/
lemma frame_two {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ∃ b c, Frame p b c ∧ ∃ d s : ℝ, 0 ≤ s ∧ d ^ 2 + s ^ 2 = 1 ∧ q = d • p + s • b := by
  set d := ⟪p, q⟫_ℝ with hd
  set w := q - d • p with hw
  have pp : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have pw : ⟪p, w⟫_ℝ = 0 := by rw [hw, inner_sub_right, real_inner_smul_right, pp, ← hd]; ring
  have nw : d ^ 2 + ‖w‖ ^ 2 = 1 := by
    have : q = d • p + w := by rw [hw]; abel
    have h := norm_add_sq_real (d • p) w
    rw [← this, hq, norm_smul, hp, real_inner_smul_left, pw, Real.norm_eq_abs, mul_one, sq_abs] at h
    linarith
  obtain ⟨b, nb, pb, eb⟩ : ∃ b : E, ‖b‖ = 1 ∧ ⟪p, b⟫_ℝ = 0 ∧ w = ‖w‖ • b := by
    by_cases h : w = 0
    · obtain ⟨n, h1, h2⟩ := exists_perp p
      exact ⟨n, h1, h2, by simp [h]⟩
    · have := norm_ne_zero_iff.2 h
      refine ⟨‖w‖⁻¹ • w, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this], ?_, ?_⟩
      · rw [real_inner_smul_right, pw, mul_zero]
      · rw [smul_smul, mul_inv_cancel₀ this, one_smul]
  obtain ⟨c, hc⟩ := exists_third hp nb pb
  refine ⟨b, c, ⟨hp, nb, hc.na, pb, by rw [real_inner_comm]; exact hc.ab, by rw [real_inner_comm]; exact hc.ac⟩, d, ‖w‖, norm_nonneg _, nw, ?_⟩
  rw [← eb, hw]; abel

/-- Two steps along the ring: the relative sign of the ends is that of their inner product. -/
lemma two_steps {m y z p : E} (nm : ‖m‖ = 1) (ny : ‖y‖ = 1) (nz : ‖z‖ = 1) (my : ⟪m, y⟫_ℝ = 0) (mz : ⟪m, z⟫_ℝ = 0)
    (h1 : Cand p m) (h2 : Cand p y) (h3 : Cand p z) : 0 < ⟪p, y⟫_ℝ * ⟪p, z⟫_ℝ * ⟪y, z⟫_ℝ := by
  obtain ⟨c, hc⟩ := exists_third nm ny my
  have sp := norm_sq_frame hc.na hc.nb hc.nc hc.ab hc.ac hc.bc p p
  have sz := norm_sq_frame hc.na hc.nb hc.nc hc.ab hc.ac hc.bc p z
  have zz := norm_sq_frame hc.na hc.nb hc.nc hc.ab hc.ac hc.bc z z
  rw [real_inner_self_eq_norm_sq] at sp zz
  rw [nz, real_inner_comm m z, mz] at zz
  rw [real_inner_comm m z, mz] at sz
  rw [real_inner_comm z y]
  unfold Cand at h1 h2 h3
  generalize ⟪p, y⟫_ℝ = u at *
  generalize ⟪p, z⟫_ℝ = w at *
  generalize ⟪z, y⟫_ℝ = β at *
  generalize ⟪z, c⟫_ℝ = γ at *
  generalize ⟪p, c⟫_ℝ = t at *
  generalize ⟪p, m⟫_ℝ = M at *
  by_contra hc
  push Not at hc
  have e : γ * t = w - β * u := by linarith
  have e2 : γ ^ 2 * t ^ 2 = w ^ 2 - 2 * (u * w * β) + β ^ 2 * u ^ 2 := by rw [← mul_pow, e]; ring
  have g : γ ^ 2 ≤ 1 := by nlinarith [sq_nonneg β]
  nlinarith [mul_le_mul_of_nonneg_right g (sq_nonneg t), mul_nonneg (sq_nonneg β) (sq_nonneg u)]

variable {k : ℕ}

/-- **The oriented form.** -/
theorem oriented (ho : Odd k) {y : ZMod k → E} (ny : ∀ i, ‖y i‖ = 1) (orth : ∀ i, ⟪y i, y (i + 1)⟫_ℝ = 0) {p q : E}
    (hp : ∀ i, ‖p‖ < √3 * ⟪p, y i⟫_ℝ) (hq : ∀ i, ‖q‖ < √3 * ⟪q, y i⟫_ℝ) : DD * ‖p‖ * ‖q‖ < ⟪p, q⟫_ℝ := by
  have r3 : 0 < √3 := by positivity
  have pos : ∀ {p : E}, (∀ i, ‖p‖ < √3 * ⟪p, y i⟫_ℝ) → 0 < ‖p‖ := fun {p} h => by
    refine norm_pos_iff.2 fun h0 => ?_
    have := h 0
    simp [h0] at this
  have p0 := pos hp; have q0 := pos hq
  -- unit vectors
  suffices H : ∀ p q : E, ‖p‖ = 1 → ‖q‖ = 1 → (∀ i, (√3)⁻¹ < ⟪p, y i⟫_ℝ) → (∀ i, (√3)⁻¹ < ⟪q, y i⟫_ℝ) → DD < ⟪p, q⟫_ℝ by
    have un : ∀ {p : E}, 0 < ‖p‖ → (∀ i, ‖p‖ < √3 * ⟪p, y i⟫_ℝ) → ‖(‖p‖⁻¹ • p)‖ = 1 ∧ ∀ i, (√3)⁻¹ < ⟪‖p‖⁻¹ • p, y i⟫_ℝ := by
      intro p p0 h
      refine ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p0.ne'], fun i => ?_⟩
      rw [real_inner_smul_left, inv_mul_eq_div, lt_div_iff₀ p0, inv_mul_lt_iff₀ r3]
      exact h i
    have := H _ _ (un p0 hp).1 (un q0 hq).1 (un p0 hp).2 (un q0 hq).2
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_inv, inv_mul_eq_div, lt_div_iff₀ (by positivity)] at this
    linarith
  intro p q np nq hp hq
  by_contra hD
  push Not at hD
  obtain ⟨b, c, hf, d, s, hs, hds, e⟩ := frame_two np nq
  have ed : ⟪p, q⟫_ℝ = d := by
    rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right, hf.ab, real_inner_self_eq_norm_sq, np]; ring
  rw [ed] at hD
  have ha : ((√3)⁻¹ : ℝ) ^ 2 = 1 / 3 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have sq := fun i => norm_sq_frame hf.na hf.nb hf.nc hf.ab hf.ac hf.bc (y i) (y i)
  have qy : ∀ i, ⟪q, y i⟫_ℝ = d * ⟪y i, p⟫_ℝ + s * ⟪y i, b⟫_ℝ := fun i => by
    rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm (y i) p, real_inner_comm (y i) b]
  have neg : ∀ i, ⟪y i, c⟫_ℝ * ⟪y (i + 1), c⟫_ℝ < 0 := by
    intro i
    have h0 := norm_sq_frame hf.na hf.nb hf.nc hf.ab hf.ac hf.bc (y i) (y (i + 1))
    rw [orth] at h0
    have n : ∀ j, ⟪y j, p⟫_ℝ ^ 2 + ⟪y j, b⟫_ℝ ^ 2 ≤ 1 := fun j => by
      have := sq j
      rw [real_inner_self_eq_norm_sq, ny] at this
      nlinarith [mul_self_nonneg ⟪y j, c⟫_ℝ]
    have := plane (by positivity) ha hs hds hD (by rw [real_inner_comm]; exact hp i) (by rw [real_inner_comm]; exact hp (i + 1))
      (by rw [← qy]; exact hq i) (by rw [← qy]; exact hq (i + 1)) (n i) (n (i + 1))
    linarith
  refine no_alternation ho (fun i => 0 < ⟪y i, c⟫_ℝ) fun i => ?_
  have h := neg i
  constructor
  · intro h1 h2; have := mul_pos h2 h1; linarith
  · intro h1
    push Not at h1
    by_contra h2
    push Not at h2
    have := mul_nonneg_of_nonpos_of_nonpos h1 h2
    linarith

lemma cand_iff {p a : E} : Cand p a ↔ ‖p‖ < √3 * |⟪p, a⟫_ℝ| := by
  unfold Cand
  rw [← pow_lt_pow_iff_left₀ (norm_nonneg p) (by positivity) two_ne_zero, mul_pow, sq_abs, Real.sq_sqrt (by norm_num)]

/-- All rays of the ring are candidates at `p`. -/
def Hold (x : ZMod k → E) (p : E) : Prop := ∀ i, Cand p (x i)

/-- The signs are unique up to a common change. -/
lemma signs (ho : Odd k) {x : ZMod k → E} (nx : ∀ i, ‖x i‖ = 1) (orth : ∀ i, ⟪x i, x (i + 1)⟫_ℝ = 0) {p q : E}
    (hp : Hold x p) (hq : Hold x q) :
    (∀ i, 0 < ⟪p, x i⟫_ℝ * ⟪q, x i⟫_ℝ) ∨ ∀ i, ⟪p, x i⟫_ℝ * ⟪q, x i⟫_ℝ < 0 := by
  have nz : ∀ {p}, Hold x p → ∀ i, ⟪p, x i⟫_ℝ ≠ 0 := fun h i h0 => by
    have := cand_iff.1 (h i); rw [h0, abs_zero, mul_zero] at this; exact absurd this (not_lt.2 (norm_nonneg _))
  have c := const_of_two ho (fun i => 0 < ⟪p, x i⟫_ℝ * ⟪q, x i⟫_ℝ) fun i => by
    have o' : ⟪x (i + 1), x i⟫_ℝ = 0 := by rw [real_inner_comm]; exact orth i
    have h1 := two_steps (nx (i + 1)) (nx i) (nx (i + 1 + 1)) o' (orth _) (hp _) (hp _) (hp _)
    have h2 := two_steps (nx (i + 1)) (nx i) (nx (i + 1 + 1)) o' (orth _) (hq _) (hq _) (hq _)
    have h := mul_pos h1 h2
    have e : ⟪p, x i⟫_ℝ * ⟪p, x (i + 1 + 1)⟫_ℝ * ⟪x i, x (i + 1 + 1)⟫_ℝ * (⟪q, x i⟫_ℝ * ⟪q, x (i + 1 + 1)⟫_ℝ * ⟪x i, x (i + 1 + 1)⟫_ℝ) =
      (⟪p, x i⟫_ℝ * ⟪q, x i⟫_ℝ) * (⟪p, x (i + 1 + 1)⟫_ℝ * ⟪q, x (i + 1 + 1)⟫_ℝ) * ⟪x i, x (i + 1 + 1)⟫_ℝ ^ 2 := by ring
    rw [e] at h
    have h := pos_of_mul_pos_left h (sq_nonneg _)
    exact ⟨fun h' => pos_of_mul_pos_left h h'.le, fun h' => pos_of_mul_pos_right h h'.le⟩
  by_cases h0 : 0 < ⟪p, x 0⟫_ℝ * ⟪q, x 0⟫_ℝ
  · exact Or.inl fun i => (c i 0).2 h0
  · refine Or.inr fun i => lt_of_le_of_ne (not_lt.1 (mt (c i 0).1 h0)) (mul_ne_zero (nz hp i) (nz hq i))

/-- The rays, turned so that they have positive inner products with `p₁`. -/
noncomputable def turned (x : ZMod k → E) (p₁ : E) (i : ZMod k) : E := (if 0 < ⟪p₁, x i⟫_ℝ then (1:ℝ) else -1) • x i

lemma turned_norm {x : ZMod k → E} (nx : ∀ i, ‖x i‖ = 1) (p₁ : E) (i : ZMod k) : ‖turned x p₁ i‖ = 1 := by
  unfold turned; rw [norm_smul, nx]; split <;> simp

lemma turned_orth {x : ZMod k → E} (orth : ∀ i, ⟪x i, x (i + 1)⟫_ℝ = 0) (p₁ : E) (i : ZMod k) :
    ⟪turned x p₁ i, turned x p₁ (i + 1)⟫_ℝ = 0 := by
  unfold turned; rw [real_inner_smul_left, real_inner_smul_right, orth]; ring

/-- `p` or `-p` has positive inner products with the turned rays. -/
lemma side (ho : Odd k) {x : ZMod k → E} (nx : ∀ i, ‖x i‖ = 1) (orth : ∀ i, ⟪x i, x (i + 1)⟫_ℝ = 0) {p₁ p : E}
    (h1 : Hold x p₁) (hp : Hold x p) :
    (∀ i, ‖p‖ < √3 * ⟪p, turned x p₁ i⟫_ℝ) ∨ ∀ i, ‖p‖ < √3 * ⟪-p, turned x p₁ i⟫_ℝ := by
  have key : ∀ i, ⟪p, turned x p₁ i⟫_ℝ = (if 0 < ⟪p₁, x i⟫_ℝ then (1:ℝ) else -1) * ⟪p, x i⟫_ℝ := fun i => by
    unfold turned; rw [real_inner_smul_right]
  refine (signs ho nx orth h1 hp).imp (fun h i => ?_) fun h i => ?_
  · have h2 := cand_iff.1 (hp i)
    rw [key]
    have h := h i
    split
    · next h' => rw [abs_of_pos (pos_of_mul_pos_right h h'.le)] at h2; rwa [one_mul]
    · next h' =>
      rw [abs_of_neg (by by_contra hc; nlinarith)] at h2; rwa [neg_one_mul]
  · have h2 := cand_iff.1 (hp i)
    rw [inner_neg_left, key]
    have h := h i
    split
    · next h' => rw [abs_of_neg (by by_contra hc; nlinarith)] at h2; rwa [one_mul]
    · next h' =>
      rw [abs_of_pos (by by_contra hc; nlinarith)] at h2; rwa [neg_one_mul, neg_neg]

/-- **The diameter**: the angle between the lines of two successful directions has a cosine above `2√2/3`. -/
theorem diameter (ho : Odd k) {x : ZMod k → E} (nx : ∀ i, ‖x i‖ = 1) (orth : ∀ i, ⟪x i, x (i + 1)⟫_ℝ = 0) {p q : E}
    (hp : Hold x p) (hq : Hold x q) : 8 / 9 * (‖p‖ ^ 2 * ‖q‖ ^ 2) < ⟪p, q⟫_ℝ ^ 2 := by
  have ny := turned_norm nx p
  have oy := turned_orth orth p
  have h1 : ∀ i, ‖p‖ < √3 * ⟪p, turned x p i⟫_ℝ := by
    refine (side ho nx orth hp hp).resolve_right fun h => ?_
    have := cand_iff.1 (hp 0)
    have h := h 0
    unfold turned at h
    rw [real_inner_smul_right, inner_neg_left] at h
    have := norm_nonneg p
    split at h
    · next h' => nlinarith [Real.sqrt_nonneg 3, mul_nonneg (Real.sqrt_nonneg 3) h'.le]
    · next h' => nlinarith [Real.sqrt_nonneg 3, mul_nonneg (Real.sqrt_nonneg 3) (neg_nonneg.2 (not_lt.1 h'))]
  have fin : DD * ‖p‖ * ‖q‖ < |⟪p, q⟫_ℝ| := by
    rcases side ho nx orth hp hq with h | h
    · exact (oriented ho ny oy h1 h).trans_le (le_abs_self _)
    · have := oriented ho ny oy h1 (q := -q) (by simpa only [norm_neg] using h)
      rw [norm_neg, inner_neg_right] at this
      exact this.trans_le (neg_le_abs _)
  have := pow_lt_pow_left₀ fin (by have := DD_pos; positivity) two_ne_zero
  rw [sq_abs, mul_pow, mul_pow, DD_sq] at this
  linarith

end OddCycles
