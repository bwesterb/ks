import PairTypes.Five

/-! # Type 5, three stars (064x, sections 5-7), and the theorem -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes

namespace PairTypes

/-- `B → A`: the output lies between `q` and `r`. -/
theorem outBA {a r α β Q q : ℝ} (h : 0 < 1 + r * q) (h1 : β ≤ q) (h2 : q ≤ Q) (r1 : α ≤ r) (r2 : r ≤ Q) :
    0 < 1 + a ^ 2 + r * q ∧ (α ≤ q → α * (1 + a ^ 2 + r * q) ≤ r + (a ^ 2 + r ^ 2) * q) ∧ r + (a ^ 2 + r ^ 2) * q ≤ Q * (1 + a ^ 2 + r * q) := by
  have a2 := sq_nonneg a
  have d : 0 < 1 + a ^ 2 + r * q := by linarith
  have m1 := mul_le_mul_of_nonneg_right h2 d.le; have m2 := mul_le_mul_of_nonneg_right r1 d.le; have m3 := mul_le_mul_of_nonneg_right r2 d.le
  rcases le_total q r with s | s
  · have b1 := mul_nonneg (sub_nonneg.2 s) h.le; have b2 := mul_nonneg a2 (sub_nonneg.2 s)
    refine ⟨d, fun c => ?_, by linarith⟩
    have := mul_le_mul_of_nonneg_right c d.le; linarith
  · have b1 := mul_nonneg (sub_nonneg.2 s) h.le; have b2 := mul_nonneg a2 (sub_nonneg.2 s)
    exact ⟨d, fun _ => by linarith, by linarith⟩

/-- **Section 5**: `0 < x ≤ r`, `0 < y`. -/
theorem Fifth.pos {p k a r s t x y : ℝ} (h : Fifth p k a r s t x y) (x0 : 0 < x) (xr : x ≤ r) (y0 : 0 < y) (eq : x = r → k * y < a) : False := by
  have n : Num p k a r s t := by obtain ⟨_, _, _, _, _, _, _, n, _⟩ := h; exact n
  have k0 := n.k0; have r0 := n.r0; have t0 := n.t0; have p0 := n.p0; have s0 := n.s0; have pk := n.pk; have rs := n.rs; have a0 := n.a0
  have rt := n.rt; have ak := n.ak
  have es : k * a - p * r = s := by linear_combination ak + r * rs
  have d0 : 0 < k * y := by positivity
  have py := mul_pos p0 y0
  rcases le_or_gt a (k * y) with da | da
  · have xr : x < r := lt_of_le_of_ne xr fun e => by have := eq e; linarith
    have q1 : 1 / r * r = 1 := by field_simp
    have q2 : (1 + a * (k * y)) / r * r = 1 + a * (k * y) := by field_simp
    have ad := mul_pos a0 d0
    have add : a * (k * y) ≤ (k * y) ^ 2 := by have := mul_le_mul_of_nonneg_right da d0.le; linarith
    have c1 : x / r < 1 := by rw [div_lt_one r0]; exact xr
    have c2 : (1 + a * (k * y)) / r * x < 1 + (k * y) ^ 2 := by
      have e : (1 + a * (k * y)) / r * x = (1 + a * (k * y)) * (x / r) := by field_simp
      rw [e]; have := mul_lt_mul_of_pos_left c1 (by positivity : 0 < 1 + a * (k * y)); linarith
    have e1 : 1 / r * x = x / r := by field_simp
    have pyr : p * y * r ≤ 1 + a * (k * y) := by have := mul_pos s0 y0; have : (k * a - p * r) * y = s * y := by rw [es]
                                                 linarith
    have n2 : p * y ≤ (1 + a * (k * y)) / r := by rw [le_div_iff₀ r0]; exact pyr
    have d2 : 0 ≤ (k * y) ^ 2 := sq_nonneg _
    have i0 : 0 < 1 / r := by positivity
    have rt1 : 1 ≤ 1 / r * t := by rw [div_mul_eq_mul_div, le_div_iff₀ r0]; linarith
    have rt2 : 1 ≤ (1 + a * (k * y)) / r * t := by rw [div_mul_eq_mul_div, le_div_iff₀ r0]; have := mul_pos ad t0; linarith
    exact h.bd x (1 / r) x ((1 + a * (k * y)) / r) x0.le x0.le (by positivity) q1.ge q2.ge (by have := mul_pos x0 r0; linarith) n2 (by linarith) (by linarith) le_rfl (by linarith) (by linarith) rt1 rt2 (by linarith) c2 (by linarith) c2
  obtain ⟨V, Y, F, t₀, z, ax, k₁, -, co, h3, h4⟩ := h
  obtain ⟨κ, f, κ0, f0, fk, af, hA⟩ := co.fA
  obtain ⟨d, hd⟩ : ∃ d, d = k * y := ⟨_, rfl⟩
  rw [← hd] at da d0 h3
  have J0 : 0 < 1 + d ^ 2 := by positivity
  have H0 : 0 < 1 + r ^ 2 := by positivity
  have a2 : 0 < a ^ 2 := by positivity
  have r2 : 0 < r ^ 2 := by positivity
  obtain ⟨l, hl⟩ : ∃ l, l = p * y / (1 + d ^ 2) := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl]; positivity
  have lJ : l * (1 + d ^ 2) = p * y := by rw [hl]; field_simp
  -- numbers
  have g1 : r * ((a ^ 2 + 1) * k - r * (a * p)) = a * p + r * k := by rw [← rs]; linear_combination (a * r) * ak
  obtain ⟨w, hw⟩ : ∃ w, w = (a ^ 2 + 1) * k - r * (a * p) := ⟨_, rfl⟩
  rw [← hw] at g1
  have w0 : 0 < w := (mul_pos_iff_of_pos_left r0).1 (by rw [g1]; positivity)
  have ap4 : 4 * (a * p * r ^ 2) ≤ r * k := by
    refine le_of_mul_le_mul_right (?_ : _ * (1 + r ^ 2) ≤ _ * (1 + r ^ 2)) H0
    have e : 4 * (a * p * r ^ 2) * (1 + r ^ 2) = r * k * (4 * (a ^ 2 * r ^ 2)) := by rw [← rs]; linear_combination (-4 * a * r ^ 3) * ak
    rw [e]; exact mul_le_mul_of_nonneg_left n.a4 (mul_pos r0 k0).le
  have rx := mul_pos r0 x0
  have den : 0 < w + r * (k * x) := by positivity
  obtain ⟨qE, hE⟩ : ∃ qE, qE = ((a ^ 2 + r ^ 2) * (k * x) + r * w) / (w + r * (k * x)) := ⟨_, rfl⟩
  have E1 : qE * (w + r * (k * x)) = (a ^ 2 + r ^ 2) * (k * x) + r * w := by rw [hE]; exact div_mul_cancel₀ _ den.ne'
  have E2 : qE ≤ 2 * r := by
    rw [hE, div_le_iff₀ den]
    have b1 := mul_le_mul_of_nonneg_left xr (mul_pos a2 k0).le
    have b2 : a ^ 2 * k * r = a * p * (1 + r ^ 2) := by rw [← rs]; linear_combination (a * r) * ak
    have b3 := mul_pos r0 k0; have b4 : 0 < r ^ 2 * (k * x) := by positivity
    have b5 := mul_pos a0 p0
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = max t qE := ⟨_, rfl⟩
  have Qt : t ≤ Q := by rw [hQ]; exact le_max_left _ _
  have QE : qE ≤ Q := by rw [hQ]; exact le_max_right _ _
  have rQ : r < Q := by linarith
  have Q0 : 0 < Q := by linarith
  have k2 := pow_pos k0 2
  have lpy : l ≤ p * y := by rw [hl]; exact div_le_self py.le (by have := sq_nonneg d; linarith)
  have pyt : p * y * t < 1 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * k ^ 2 < 1 * k ^ 2) k2.le
    have b1 := mul_lt_mul_of_pos_left da (mul_pos (mul_pos p0 t0) k0)
    have b2 : r * (p * t * k * a) < r * k ^ 2 := by
      have := n.ht; have e : r * (p * t * k * a) = p ^ 2 * (1 + r ^ 2) * t := by rw [← rs]; linear_combination (r * r * s * t) * ak
      rw [e]; linarith
    have b3 := lt_of_mul_lt_mul_left b2 r0.le
    rw [hd] at b1; linarith
  have prk : p * r < k := by
    refine lt_of_pow_lt_pow_left₀ 2 k0.le ?_
    have := n.h1; have := pow_pos p0 2; linarith
  have lr : 2 * (l * r) < 1 := by
    have b1 : 2 * d ≤ 1 + d ^ 2 := by have := sq_nonneg (d - 1); linarith
    have b2 := mul_le_mul_of_nonneg_left b1 l0.le
    have b3 : 2 * (l * k) ≤ p := by refine le_of_mul_le_mul_right (?_ : _ * y ≤ _ * y) y0; rw [lJ, hd] at b2; linarith
    refine lt_of_mul_lt_mul_right (?_ : _ * k < 1 * k) k0.le
    have := mul_le_mul_of_nonneg_right b3 r0.le; linarith
  have lQ : l * Q < 1 := by
    rw [hQ]; rcases max_choice t qE with q | q <;> rw [q]
    · have := mul_le_mul_of_nonneg_right lpy t0.le; linarith
    · have := mul_le_mul_of_nonneg_left E2 l0.le; linarith
  -- the lower end in the plane of `A`
  have D0 : 0 < 1 + a ^ 2 - r * l := by linarith
  obtain ⟨α, hα⟩ : ∃ α, α = (r - (a ^ 2 + r ^ 2) * l) / (1 + a ^ 2 - r * l) := ⟨_, rfl⟩
  have αD : α * (1 + a ^ 2 - r * l) = r - (a ^ 2 + r ^ 2) * l := by rw [hα]; exact div_mul_cancel₀ _ D0.ne'
  have αl : -l ≤ α := by
    rw [hα, le_div_iff₀ D0]; have := mul_nonneg (by positivity : 0 ≤ r + l) (by linarith : 0 ≤ 1 - r * l); linarith
  have αr : α * (1 + a ^ 2) ≤ r := by
    refine le_of_mul_le_mul_right (?_ : _ * (1 + a ^ 2 - r * l) ≤ _ * (1 + a ^ 2 - r * l)) D0
    have : 0 ≤ l * (a ^ 2 + a ^ 2 * a ^ 2 + a ^ 2 * r ^ 2) := by positivity
    have e : α * (1 + a ^ 2) * (1 + a ^ 2 - r * l) = (1 + a ^ 2) * (r - (a ^ 2 + r ^ 2) * l) := by rw [← αD]; ring
    rw [e]; linarith
  have ad0 := mul_pos a0 d0
  have ada : a * d < a ^ 2 := by have := mul_lt_mul_of_pos_left da a0; linarith
  have αd : α * (1 + a * d) ≤ r ∧ α ≤ r := by
    rcases le_total 0 α with c | c
    · have b1 := mul_le_mul_of_nonneg_left ada.le c; have b2 := mul_nonneg c a2.le; constructor <;> linarith
    · have b1 := mul_nonneg (neg_nonneg.2 c) ad0.le; constructor <;> linarith
  have rlq : ∀ q, -l ≤ q → 0 < 1 + r * q := fun q h => by have := mul_le_mul_of_nonneg_left h r0.le; linarith
  have BA : ∀ q, -l ≤ q → q ≤ Q → 0 < 1 + a ^ 2 + r * q ∧ α * (1 + a ^ 2 + r * q) ≤ r + (a ^ 2 + r ^ 2) * q ∧ r + (a ^ 2 + r ^ 2) * q ≤ Q * (1 + a ^ 2 + r * q) := fun q q1 q2 => by
    obtain ⟨b1, -, b3⟩ := outBA (a := a) (rlq q q1) q1 q2 αd.2 rQ.le
    refine ⟨b1, ?_, b3⟩
    refine le_of_mul_le_mul_right (?_ : _ * (1 + a ^ 2 - r * l) ≤ _ * (1 + a ^ 2 - r * l)) D0
    have e : α * (1 + a ^ 2 + r * q) * (1 + a ^ 2 - r * l) = (1 + a ^ 2 + r * q) * (r - (a ^ 2 + r ^ 2) * l) := by rw [← αD]; ring
    have := mul_nonneg (by linarith : 0 ≤ q + l) (by positivity : 0 ≤ a ^ 2 + a ^ 2 * a ^ 2 + a ^ 2 * r ^ 2)
    rw [e]; linarith
  have DA : ∀ q, -l ≤ q → q ≤ Q → 0 < 1 + a ^ 2 + r * (1 + a * d) * q ∧ α * (1 + a ^ 2 + r * (1 + a * d) * q) ≤ r + (a ^ 2 + r ^ 2 - a * d) * q ∧ r + (a ^ 2 + r ^ 2 - a * d) * q ≤ Q * (1 + a ^ 2 + r * (1 + a * d) * q) := fun q q1 q2 => by
    obtain ⟨b1, b2, b3⟩ := BA q q1 q2
    rcases le_total 0 q with c | c
    · have rq := mul_nonneg r0.le c; have c1 := mul_nonneg ad0.le c
      have c2 := mul_nonneg ad0.le rq
      have c3 := mul_le_mul_of_nonneg_right αd.1 rq
      have c4 := mul_nonneg Q0.le c2
      have c5 := mul_nonneg (by linarith : 0 ≤ a ^ 2 - a * d) c
      refine ⟨by linarith, ?_, by linarith⟩
      linarith
    · have c' := neg_nonneg.2 c
      have rq := mul_nonneg r0.le c'
      have rq1 : r * -q < 1 / 2 := by have := mul_le_mul_of_nonneg_left (by linarith : -q ≤ l) r0.le; linarith
      have c1 := mul_nonneg ad0.le c'
      have c2 := mul_nonneg ad0.le rq
      have c3 := mul_le_mul_of_nonneg_left rq1.le ad0.le
      have c6 : 0 ≤ 1 + α * r := by have := mul_le_mul_of_nonneg_right αl r0.le; linarith
      have c7 := mul_nonneg c1 c6
      have den' : 0 < 1 + a ^ 2 + r * (1 + a * d) * q := by linarith
      refine ⟨den', by linarith, ?_⟩
      have c8 := mul_le_mul_of_nonneg_right rQ.le den'.le
      have c9 := mul_nonneg (by linarith : 0 ≤ a ^ 2 - a * d) c'
      have c10 := mul_le_mul_of_nonneg_left c3 r0.le
      have c11 := mul_lt_mul_of_pos_left ada r0
      have c12 := mul_pos r0 a2
      linarith
  have JA : 0 < (1 + d ^ 2) * a := by positivity
  have wA : 0 < (α - r) * (Q - r) + a ^ 2 * (1 + α * Q) := by
    refine (mul_pos_iff_of_pos_left D0).1 ?_
    have e : (1 + a ^ 2 - r * l) * ((α - r) * (Q - r) + a ^ 2 * (1 + α * Q)) = a ^ 2 * ((1 + a ^ 2 + r ^ 2) * (1 - l * Q)) := by linear_combination (Q - r + a ^ 2 * Q) * αD
    rw [e]; have : 0 < 1 - l * Q := by linarith
    positivity
  have hp1 : 0 < 1 + a * d := by positivity
  have q0e : r / (1 + a * d) * (1 + a * d) = r := div_mul_cancel₀ _ hp1.ne'
  have Jk : 0 < (1 + d ^ 2) * k := by positivity
  have xQ : x ≤ Q := by linarith
  have slope : ∀ δ q : ℝ, δ = (1 + d ^ 2) * k * q → -l ≤ q → q ≤ Q → 0 < (1 + a ^ 2) * ((1 + d ^ 2) * k) + r * (1 + a * d) * δ ∧ α * ((1 + a ^ 2) * ((1 + d ^ 2) * k) + r * (1 + a * d) * δ) ≤ r * ((1 + d ^ 2) * k) + (a ^ 2 + r ^ 2 - a * d) * δ ∧
      r * ((1 + d ^ 2) * k) + (a ^ 2 + r ^ 2 - a * d) * δ ≤ Q * ((1 + a ^ 2) * ((1 + d ^ 2) * k) + r * (1 + a * d) * δ) := fun δ q e q1 q2 => by
    obtain ⟨b1, b2, b3⟩ := DA q q1 q2
    have b1 := mul_pos Jk b1; have b2 := mul_le_mul_of_nonneg_left b2 Jk.le; have b3 := mul_le_mul_of_nonneg_left b3 Jk.le
    subst e; refine ⟨?_, ?_, ?_⟩ <;> linarith
  have eC : 0 - d * p = (1 + d ^ 2) * k * -l := by linear_combination k * lJ - p * hd
  obtain ⟨qx, hqx⟩ : ∃ qx, qx = (x - p * y) / (1 + d ^ 2) := ⟨_, rfl⟩
  have eE : k * x - d * p = (1 + d ^ 2) * k * qx := by rw [hqx, hd]; field_simp
  have x1 : -l ≤ qx := by rw [hqx, hl, ← neg_div]; exact div_le_div_of_nonneg_right (by linarith) J0.le
  have x2 : qx ≤ Q := by rw [hqx, div_le_iff₀ J0]; have := mul_nonneg Q0.le (sq_nonneg d); linarith
  obtain ⟨s1, s2, s3⟩ := slope _ _ eC le_rfl (by linarith)
  obtain ⟨u1, u2, u3⟩ := slope _ _ eE x1 x2
  have kQ := mul_pos Q0 k0; have kl := mul_pos l0 k0; have rl := mul_pos r0 l0
  have αw := mul_le_mul_of_nonneg_right αd.2 w0.le; have Qw := mul_le_mul_of_nonneg_right rQ.le w0.le
  refine drop_ABD k₁ (m := 0) (n := 1) (o := 3) (u := 2) (w := 4) (by decide) (by decide) (by decide) (by decide) (j := 0) (by decide) (a := a) (r := r) (d := d) (α := α) (Q := Q) (β := -l) (Q' := Q) co.yA co.yB h3 a0
    wA (by linarith) αl le_rfl BA (fun q q1 q2 => ?_) (fun q q1 q2 => ?_) αd.2 rQ.le (r / (1 + a * d)) q0e (by rw [le_div_iff₀ hp1]; exact αd.1) ((div_le_self r0.le (by linarith)).trans rQ.le) (by linarith) Q0.le
    (Or.inl ⟨κ / a, t, by positivity, by linarith [αd.2], Qt, by rw [hA, smv, smv]; exact v3 (by field_simp; linear_combination af) (by field_simp) (by field_simp)⟩) co.yC h4 ?_ ?_ ?_
  · have b1 := mul_le_mul_of_nonneg_left q2 (sub_pos.2 da).le
    have b2 := mul_le_mul_of_nonneg_left (αl.trans q1) (sub_pos.2 da).le
    have b3 := mul_le_mul_of_nonneg_left rQ.le d0.le
    have b4 := mul_pos (mul_pos Q0 a0) (pow_pos d0 2); have b5 := mul_pos (mul_pos l0 a0) (pow_pos d0 2)
    have b6 := mul_pos l0 d0; have b7 := mul_pos r0 d0
    constructor <;> linarith
  · have q1' : -l ≤ q := by
      refine le_of_mul_le_mul_left (?_ : (1 + d ^ 2) * _ ≤ (1 + d ^ 2) * _) J0; have := mul_nonneg l0.le (sq_nonneg d); linarith
    have q2' : q ≤ Q := by
      refine le_of_mul_le_mul_left (?_ : (1 + d ^ 2) * _ ≤ (1 + d ^ 2) * _) J0; have := mul_nonneg Q0.le (sq_nonneg d); linarith
    exact DA q q1' q2'
  · have e1 : (a ^ 2 + 1) * k - r * (a * p - 0) = w := by rw [hw]; ring
    have e2 : (a ^ 2 + r ^ 2) * 0 + a * p + r * k = r * w := by rw [g1]; ring
    exact ⟨k0, by linarith, by linarith, by rw [e1]; exact w0, by rw [e1, e2]; exact αw, by rw [e1, e2]; exact Qw, by rw [eC]; linarith, by rw [eC]; have := mul_pos Jk l0; have := mul_pos Jk Q0; linarith, s1, s2, s3⟩
  · have e1 : (a ^ 2 + 1) * k - r * (a * p - k * x) = w + r * (k * x) := by rw [hw]; ring
    have e2 : (a ^ 2 + r ^ 2) * (k * x) + a * p + r * k = (a ^ 2 + r ^ 2) * (k * x) + r * w := by rw [g1]; ring
    have kx := mul_pos k0 x0
    refine ⟨k0, by linarith, by have := mul_le_mul_of_nonneg_left xQ k0.le; linarith, by rw [e1]; exact den, ?_, ?_, by rw [eE]; have := mul_le_mul_of_nonneg_left x1 Jk.le; linarith, by rw [eE]; have := mul_le_mul_of_nonneg_left x2 Jk.le; linarith, u1, u2, u3⟩
    · rw [e1, e2]; have := mul_le_mul_of_nonneg_right αd.2 den.le; have := mul_pos a2 kx; linarith
    · rw [e1, e2, ← E1]; exact mul_le_mul_of_nonneg_right QE den.le
  · have b1 : p * y * x ≤ p * y * t := mul_le_mul_of_nonneg_left (by linarith) py.le
    have e : (1 + d ^ 2) * (p * p + k * k + 0 * (k * x)) - (p + d * 0) * (p + d * (k * x)) = k ^ 2 * (1 + y ^ 2 - p * y * x) := by rw [hd]; linear_combination (k ^ 2 * y ^ 2) * pk
    rw [e]; have : 0 < 1 + y ^ 2 - p * y * x := by have := sq_nonneg y; linarith
    positivity

/-- The bound (4) of section 7, in the form `ρ V (a + kY) < a + kYV`, for the three candidates of `M`. -/
theorem bound4 {p k a r s t X Y : ℝ} (n : Num p k a r s t) (Y0 : 0 < Y) (UV : 1 < r * X * (s * Y)) (U : r * X ≤ p ^ 2) (V1 : 1 < s * Y) :
    (r * X * (s * Y) * (a + k * Y) < a + k * Y * (s * Y)) ∧ (r * (1 / t) * (s * Y) * (a + k * Y) < a + k * Y * (s * Y)) ∧ (r ^ 2 * (s * Y) < s * Y * (1 + r ^ 2) - 1) := by
  have k0 := n.k0; have r0 := n.r0; have t0 := n.t0; have p0 := n.p0; have s0 := n.s0; have pk := n.pk; have rs := n.rs; have a0 := n.a0
  have ak := n.ak
  have V0 : 0 < s * Y := by positivity
  have k1 := n.swap.h1
  have p2 := pow_pos p0 2; have k2 := pow_pos k0 2
  have H0 : 0 < 1 + r ^ 2 := by positivity
  have kY := mul_pos k0 Y0
  -- `H ≤ k² V`, so `a ≤ s² k Y`
  have pV : 1 ≤ p ^ 2 * (s * Y) := by have := mul_le_mul_of_nonneg_right U V0.le; linarith
  have HV : 1 + r ^ 2 ≤ k ^ 2 * (s * Y) := by
    have a1 := mul_le_mul_of_nonneg_right n.h1.le V0.le; have a2 := mul_le_mul_of_nonneg_right pV H0.le; linarith
  have aY : a ≤ s ^ 2 * (k * Y) := by
    refine le_of_mul_le_mul_right (?_ : _ * k ≤ _ * k) k0
    rw [ak]; have := mul_le_mul_of_nonneg_left HV s0.le; linarith
  have gen : ∀ ρ, 0 < ρ → ρ * (1 + s ^ 2) ≤ 1 → ρ * (s * Y) * (a + k * Y) < a + k * Y * (s * Y) := fun ρ h0 h => by
    have a1 := mul_le_mul_of_nonneg_left aY h0.le
    have a2 := mul_le_mul_of_nonneg_right h kY.le
    have a3 := mul_le_mul_of_nonneg_right (by linarith : ρ * (a + k * Y) ≤ k * Y) V0.le
    linarith
  have X0 : 0 < r * X := by
    by_contra m; have := mul_nonneg (by linarith : 0 ≤ -(r * X)) V0.le; linarith
  refine ⟨gen _ X0 ?_, gen _ (by positivity) ?_, by linarith⟩
  · have := mul_le_mul_of_nonneg_right U (by positivity : 0 ≤ 1 + s ^ 2); linarith
  · rw [mul_one_div, div_mul_eq_mul_div, div_le_one t0]
    refine le_of_mul_le_mul_left (?_ : r * _ ≤ r * _) r0
    have a1 := n.eq1
    have a2 : r * (r * (1 + s ^ 2)) = r ^ 2 + p ^ 2 := by rw [← rs]; ring
    have a3 : k ^ 2 * (r * t) ≤ 1 * (r * t) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have : 0 < p ^ 2 * (1 + r ^ 2) * t ^ 2 := by positivity
    rw [a2]; linarith

/-- **Section 7**: negative `x = -X`, `y = -Y`. -/
theorem Fifth.neg {p k a r s t X Y : ℝ} (h : Fifth p k a r s t (-X) (-Y)) (X0 : 0 < X) (Y0 : 0 < Y) (UV : 1 < r * X * (s * Y)) (U : r * X ≤ p ^ 2) : False := by
  obtain ⟨V', y', F, t₀, z, ax, k₁, n, co, h3, h4⟩ := h
  have k0 := n.k0; have r0 := n.r0; have t0 := n.t0; have p0 := n.p0; have s0 := n.s0; have pk := n.pk; have rs := n.rs; have a0 := n.a0
  have rt := n.rt; have ak := n.ak; have p3 := n.p3
  obtain ⟨κ, κ0, hB⟩ := co.fB
  have p1 : p ^ 2 ≤ 1 / 9 := by have := pow_le_pow_left₀ (by positivity) p3 2; linarith
  have V1 : 1 < s * Y := by
    by_contra m; have := mul_le_mul_of_nonneg_left (not_lt.1 m) (mul_pos r0 X0).le; linarith
  obtain ⟨b41, b42, b43⟩ := bound4 n Y0 UV U V1
  obtain ⟨e, he⟩ : ∃ e, e = k * Y := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = a * e := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = s * Y := ⟨_, rfl⟩
  have bV : b = V * (1 + r ^ 2) := by rw [hb, he, hV]; linear_combination Y * ak
  rw [← he, ← hV] at b41 b42; rw [← hV] at b43 V1 UV
  rw [← bV] at b43
  have e0 : 0 < e := by rw [he]; positivity
  have b1 : 1 < b := by rw [bV]; have := mul_pos (by linarith : 0 < V) (pow_pos r0 2); linarith
  have a2 := pow_pos a0 2; have r2 := pow_pos r0 2; have e2 := pow_pos e0 2
  have rV : r * V = p * Y := by rw [hV, ← rs]; ring
  have V0 : 0 < V := by linarith
  have h3 : y' (z 3) = !₂[1, 0, -e] := by rw [h3]; exact v3 rfl rfl (by rw [he]; ring)
  have h4 : y' (z 4) = !₂[p, k, -(k * X)] := by rw [h4]; exact v3 rfl rfl (by ring)
  -- `M`
  obtain ⟨M, hM⟩ : ∃ M, M = max X (max (1 / t) (r / (b - 1))) := ⟨_, rfl⟩
  have M1 : X ≤ M := by rw [hM]; exact le_max_left _ _
  have M2 : 1 / t ≤ M := by rw [hM]; exact (le_max_left _ _).trans (le_max_right _ _)
  have M3 : r ≤ M * (b - 1) := by rw [← div_le_iff₀ (by linarith)]; rw [hM]; exact (le_max_right _ _).trans (le_max_right _ _)
  have M0 : 0 < M := by linarith
  have M4 : r * M * V * (a + e) < a + e * V := by
    rw [hM]; rcases max_choice X (max (1 / t) (r / (b - 1))) with q | q <;> rw [q]
    · exact b41
    rcases max_choice (1 / t) (r / (b - 1)) with q | q <;> rw [q]
    · exact b42
    · have c : r * (r / (b - 1)) * V < 1 := by rw [← mul_div_assoc, div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
      have := mul_lt_mul_of_pos_right c (by positivity : 0 < a + e); have := mul_lt_mul_of_pos_left V1 e0; linarith
  have rM : r * M < 1 := by
    by_contra m
    have := mul_le_mul_of_nonneg_right (not_lt.1 m) (by positivity : 0 ≤ V * (a + e)); have := mul_lt_mul_of_pos_left V1 a0; linarith
  have rM0 := mul_pos r0 M0
  have J0 : 0 < 1 + e ^ 2 := by positivity
  have b2 : b ^ 2 = a ^ 2 * e ^ 2 := by rw [hb]; ring
  -- `P`, `Q`
  obtain ⟨P, hP⟩ : ∃ P, P = r * V / (1 + e ^ 2) := ⟨_, rfl⟩
  have PJ : P * (1 + e ^ 2) = r * V := by rw [hP]; exact div_mul_cancel₀ _ J0.ne'
  have P0 : 0 < P := by rw [hP]; positivity
  have bb : b < b ^ 2 := by have := mul_lt_mul_of_pos_left b1 (by linarith : 0 < b); linarith
  have rP : r * (b - 1) * P < a ^ 2 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (1 + e ^ 2) < _ * (1 + e ^ 2)) J0.le
    have q1 : r * (b - 1) * P * (1 + e ^ 2) = r ^ 2 * V * (b - 1) := by linear_combination (r * (b - 1)) * PJ
    have q2 := mul_lt_mul_of_pos_right b43 (by linarith : 0 < b - 1)
    rw [q1]; linarith
  have D0 : 0 < 1 + a ^ 2 - r * (b - 1) * P := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (r + (a ^ 2 + r ^ 2 + b) * P) / (1 + a ^ 2 - r * (b - 1) * P) := ⟨_, rfl⟩
  have QD : Q * (1 + a ^ 2 - r * (b - 1) * P) = r + (a ^ 2 + r ^ 2 + b) * P := by rw [hQ]; exact div_mul_cancel₀ _ D0.ne'
  have PQ : P < Q := by
    rw [hQ, lt_div_iff₀ D0]
    have : 0 < (r ^ 2 + b - 1) * P := mul_pos (by linarith) P0
    have : 0 < r * (b - 1) * P * P := mul_pos (mul_pos (mul_pos r0 (by linarith)) P0) P0
    linarith
  have rQ : r < Q := by
    rw [hQ, lt_div_iff₀ D0]
    refine lt_of_mul_lt_mul_right (?_ : _ * (1 + e ^ 2) < _ * (1 + e ^ 2)) J0.le
    have q1 : (r + (a ^ 2 + r ^ 2 + b) * P) * (1 + e ^ 2) - r * (1 + a ^ 2 - r * (b - 1) * P) * (1 + e ^ 2) = r * a ^ 2 * (V - 1) := by
      linear_combination (a ^ 2 + b * (1 + r ^ 2)) * PJ - (r * b) * bV + r * b2
    have := mul_pos (mul_pos r0 a2) (by linarith : 0 < V - 1); linarith
  have Q0 : 0 < Q := by linarith
  have QJ : Q ≤ P * (1 + e ^ 2) := by
    have q1 : (a + e) * Q - r * e ≤ a * (P * (1 + e ^ 2)) := by
      refine le_of_mul_le_mul_right (?_ : _ * (1 + a ^ 2 - r * (b - 1) * P) ≤ _ * (1 + a ^ 2 - r * (b - 1) * P)) D0
      have q2 : a * (P * (1 + e ^ 2)) * (1 + a ^ 2 - r * (b - 1) * P) - ((a + e) * Q - r * e) * (1 + a ^ 2 - r * (b - 1) * P) = a * ((b - 1) * P + r) * (b - 1 - r * (P * (1 + e ^ 2))) := by
        linear_combination (-(a + e)) * QD + (-P * a ^ 2 * e - P * a * b + P * a - P * e * r ^ 2 - P * e - a * r) * hb
      have q3 : 0 ≤ b - 1 - r * (P * (1 + e ^ 2)) := by rw [PJ]; linarith
      have := mul_nonneg (mul_pos a0 (by have := mul_pos (by linarith : 0 < b - 1) P0; linarith : 0 < (b - 1) * P + r)).le q3; linarith
    have q4 : r ≤ P * (1 + e ^ 2) := by rw [PJ]; have := mul_lt_mul_of_pos_left V1 r0; linarith
    refine le_of_mul_le_mul_left (?_ : (a + e) * _ ≤ (a + e) * _) (by positivity)
    have := mul_le_mul_of_nonneg_left q4 e0.le; linarith
  have rlq : ∀ q, -M ≤ q → 0 < 1 + r * q := fun q h => by have := mul_le_mul_of_nonneg_left h r0.le; linarith
  have JM : (a ^ 2 + b) * M ≤ (1 + e ^ 2) * (M * (1 + a ^ 2)) := by
    have := mul_le_mul_of_nonneg_right (by have := b2; linarith : a ^ 2 + b ≤ (1 + e ^ 2) * (1 + a ^ 2)) M0.le; linarith
  have rb : 0 < r * (b - 1) := mul_pos r0 (by linarith)
  have DA : ∀ q, -M ≤ (1 + e ^ 2) * q → q ≤ P → 0 < 1 + a ^ 2 - r * (b - 1) * q ∧ -M * (1 + a ^ 2 - r * (b - 1) * q) ≤ r + (a ^ 2 + r ^ 2 + b) * q ∧ r + (a ^ 2 + r ^ 2 + b) * q ≤ Q * (1 + a ^ 2 - r * (b - 1) * q) := fun q q1 q2 => by
    have c1 := mul_le_mul_of_nonneg_left q2 rb.le
    refine ⟨by linarith, ?_, ?_⟩
    · refine le_of_mul_le_mul_left (?_ : (1 + e ^ 2) * _ ≤ (1 + e ^ 2) * _) J0
      have c2 : 0 ≤ a ^ 2 + r ^ 2 + b - M * (r * (b - 1)) := by have := mul_le_mul_of_nonneg_right rM.le (by linarith : 0 ≤ b - 1); linarith
      have c3 := mul_le_mul_of_nonneg_left q1 c2
      have c4 := mul_le_mul_of_nonneg_left rM.le r0.le
      have c5 := mul_pos r0 e2
      have c6 : 0 < M * (r * (b - 1)) * M := mul_pos (mul_pos M0 rb) M0
      linarith
    · refine le_of_mul_le_mul_right (?_ : _ * (1 + a ^ 2 - r * (b - 1) * P) ≤ _ * (1 + a ^ 2 - r * (b - 1) * P)) D0
      have e1 : Q * (1 + a ^ 2 - r * (b - 1) * q) * (1 + a ^ 2 - r * (b - 1) * P) = (r + (a ^ 2 + r ^ 2 + b) * P) * (1 + a ^ 2 - r * (b - 1) * q) := by rw [← QD]; ring
      have := mul_nonneg (sub_nonneg.2 q2) (by have := mul_pos rb r0; positivity : 0 ≤ (a ^ 2 + r ^ 2 + b) * (1 + a ^ 2) + r * (r * (b - 1)))
      rw [e1]; linarith
  have wA : 0 < (-M - r) * (Q - r) + a ^ 2 * (1 + -M * Q) := by
    refine (mul_pos_iff_of_pos_left D0).1 ?_
    have e1 : (1 + a ^ 2 - r * (b - 1) * P) * ((-M - r) * (Q - r) + a ^ 2 * (1 + -M * Q)) = a * (1 + a ^ 2 + r ^ 2) * (a - P * (a * M + e * (M + r))) := by
      linear_combination (-M - r - a ^ 2 * M) * QD - (P * (M + r) * (1 + r ^ 2 + a ^ 2)) * hb
    rw [e1]
    have q1 : P * (a * M + e * (M + r)) < a := by
      refine lt_of_mul_lt_mul_right (?_ : _ * (1 + e ^ 2) < _ * (1 + e ^ 2)) J0.le
      have q2 : P * (a * M + e * (M + r)) * (1 + e ^ 2) = r * V * (a * M + e * (M + r)) := by rw [← PJ]; ring
      have q3 : a * e ^ 2 = e * (V * (1 + r ^ 2)) := by rw [← bV, hb]; ring
      rw [q2]; linarith
    exact mul_pos (by positivity) (sub_pos.2 q1)
  have wB : 0 < 1 + -M * Q := by
    refine (mul_pos_iff_of_pos_left a2).1 ?_
    have := mul_pos (by linarith : 0 < M + r) (sub_pos.2 rQ); linarith
  have g1 : r * ((a ^ 2 + 1) * k - r * (a * p)) = a * p + r * k := by rw [← rs]; linear_combination (a * r) * ak
  obtain ⟨w, hw⟩ : ∃ w, w = (a ^ 2 + 1) * k - r * (a * p) := ⟨_, rfl⟩
  rw [← hw] at g1
  have ap := mul_pos a0 p0
  have wk : k ≤ w := le_of_mul_le_mul_left (by linarith : r * k ≤ r * w) r0
  have w0 : 0 < w := by linarith
  have kX := mul_pos k0 X0
  have den : 0 < w - r * (k * X) := by have := mul_le_mul_of_nonneg_right (U.trans p1) k0.le; linarith
  have apr : 4 * (a * p * r) ≤ k := by
    refine le_of_mul_le_mul_left (?_ : (r * (1 + r ^ 2)) * _ ≤ (r * (1 + r ^ 2)) * _) (by positivity)
    have e1 : r * (1 + r ^ 2) * (4 * (a * p * r)) = r * k * (4 * (a ^ 2 * r ^ 2)) := by rw [← rs]; linear_combination (-4 * a * r ^ 3) * ak
    rw [e1]; have := mul_le_mul_of_nonneg_left n.a4 (mul_pos r0 k0).le; linarith
  have Jk : 0 < (1 + e ^ 2) * k := by positivity
  have slope : ∀ δ q : ℝ, δ = (1 + e ^ 2) * k * q → -M ≤ (1 + e ^ 2) * q → q ≤ P → 0 < (1 + a ^ 2) * ((1 + e ^ 2) * k) - r * (b - 1) * δ ∧ -M * ((1 + a ^ 2) * ((1 + e ^ 2) * k) - r * (b - 1) * δ) ≤ r * ((1 + e ^ 2) * k) + (a ^ 2 + r ^ 2 + b) * δ ∧
      r * ((1 + e ^ 2) * k) + (a ^ 2 + r ^ 2 + b) * δ ≤ Q * ((1 + a ^ 2) * ((1 + e ^ 2) * k) - r * (b - 1) * δ) := fun δ q h' q1 q2 => by
    obtain ⟨b1, b2, b3⟩ := DA q q1 q2
    have b1 := mul_pos Jk b1; have b2 := mul_le_mul_of_nonneg_left b2 Jk.le; have b3 := mul_le_mul_of_nonneg_left b3 Jk.le
    subst h'; refine ⟨?_, ?_, ?_⟩ <;> linarith
  have eC : 0 - -e * p = (1 + e ^ 2) * k * P := by rw [he] at *; linear_combination (-k) * PJ + (-k) * rV
  obtain ⟨qx, hqx⟩ : ∃ qx, qx = P - X / (1 + e ^ 2) := ⟨_, rfl⟩
  have Jqx : (1 + e ^ 2) * qx = (1 + e ^ 2) * P - X := by rw [hqx]; field_simp
  have eE : -(k * X) - -e * p = (1 + e ^ 2) * k * qx := by linear_combination eC - k * Jqx
  have x2 : qx ≤ P := by rw [hqx]; have : 0 < X / (1 + e ^ 2) := by positivity
                         linarith
  have JP := mul_pos J0 P0
  obtain ⟨s1, s2, s3⟩ := slope _ _ eC (by linarith) le_rfl
  obtain ⟨u1, u2, u3⟩ := slope _ _ eE (by rw [Jqx]; linarith) x2
  have kQ := mul_pos Q0 k0; have kM := mul_pos M0 k0
  have Qw := mul_le_mul_of_nonneg_right rQ.le w0.le; have Mw := mul_pos M0 w0; have rw' := mul_pos r0 w0
  have b1' : 1 + a * -e = -(b - 1) := by rw [hb]; ring
  have ab' : a ^ 2 + r ^ 2 - a * -e = a ^ 2 + r ^ 2 + b := by rw [hb]; ring
  have ee : (-e) ^ 2 = e ^ 2 := by ring
  have rn : ∀ u : ℝ, r * (1 + a * -e) * u = -(r * (b - 1) * u) := fun u => by rw [b1']; ring
  refine drop_ABD k₁ (m := 0) (n := 1) (o := 3) (u := 2) (w := 4) (by decide) (by decide) (by decide) (by decide) (j := 1) (by decide) (a := a) (r := r) (d := -e) (α := -M) (Q := Q) (β := -M) (Q' := Q) co.yA co.yB h3 a0
    wA wB le_rfl le_rfl (fun q q1 q2 => ?_) (fun q q1 q2 => ?_) (fun q q1 q2 => ?_) (by linarith) rQ.le (-(r / (b - 1))) ?_ ?_ ?_ (by linarith) Q0.le
    (Or.inr ⟨-κ * t, -(1 / t), mul_ne_zero (neg_ne_zero.2 κ0) t0.ne', by linarith, ?_, by rw [hB, smv, smv]; exact v3 (by ring) (by ring) (by field_simp)⟩) co.yC h4 ?_ ?_ ?_
  · obtain ⟨b1, b2, b3⟩ := outBA (a := a) (rlq q q1) q1 q2 (by linarith : -M ≤ r) rQ.le
    exact ⟨b1, b2 q1, b3⟩
  · rw [ee]
    have c1 := mul_le_mul_of_nonneg_left q1 (by positivity : 0 ≤ a + e); have c2 := mul_le_mul_of_nonneg_left q2 (by positivity : 0 ≤ a + e)
    have c3 : e * (M + r) ≤ M * (a * e ^ 2) := by have := mul_le_mul_of_nonneg_left M3 e0.le; rw [hb] at this; linarith
    have c4 : e * Q ≤ Q * (a * e ^ 2) := by have := mul_le_mul_of_nonneg_left b1.le (mul_pos e0 Q0).le; rw [hb] at this; linarith
    have c5 := mul_pos r0 e0
    constructor <;> linarith
  · rw [ee] at q1 q2
    have q3 : q ≤ P := le_of_mul_le_mul_left (by linarith : (1 + e ^ 2) * q ≤ (1 + e ^ 2) * P) J0
    have := DA q q1 q3
    rw [rn, ab', ← sub_eq_add_neg]; exact this
  · rw [b1']; field_simp [(by linarith : b - 1 ≠ 0)]
  · rw [neg_le_neg_iff, div_le_iff₀ (by linarith)]; exact M3
  · have : 0 < r / (b - 1) := div_pos r0 (by linarith)
    linarith
  · have : 0 < 1 / t := by positivity
    linarith
  · have e1 : (a ^ 2 + 1) * k - r * (a * p - 0) = w := by rw [hw]; ring
    have e2 : (a ^ 2 + r ^ 2) * 0 + a * p + r * k = r * w := by rw [g1]; ring
    refine ⟨k0, by linarith, by linarith, by rw [e1]; exact w0, by rw [e1, e2]; linarith, by rw [e1, e2]; exact Qw, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [ee]
    · rw [eC]; have := mul_pos Jk P0; have := mul_pos Jk M0; linarith
    · rw [eC]; have := mul_lt_mul_of_pos_left PQ Jk; linarith
    · rw [rn, ← sub_eq_add_neg]; exact s1
    · rw [rn, ab', ← sub_eq_add_neg]; exact s2
    · rw [rn, ab', ← sub_eq_add_neg]; exact s3
  · have e1 : (a ^ 2 + 1) * k - r * (a * p - -(k * X)) = w - r * (k * X) := by rw [hw]; ring
    have e2 : (a ^ 2 + r ^ 2) * -(k * X) + a * p + r * k = r * w - (a ^ 2 + r ^ 2) * (k * X) := by rw [g1]; ring
    have c1 := mul_le_mul_of_nonneg_left M1 k0.le
    refine ⟨k0, by linarith, by linarith, by rw [e1]; exact den, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e1, e2]
      have c2 := mul_le_mul_of_nonneg_right M1 den.le
      have c3 := mul_le_mul_of_nonneg_left (U.trans p1) (mul_pos kX one_pos).le
      have c4 := mul_le_mul_of_nonneg_left apr X0.le
      have c5 := mul_pos r0 den
      have c6 : w = k + a ^ 2 * k - r * (a * p) := by rw [hw]; ring
      have c7 : X * w = X * (k + a ^ 2 * k - r * (a * p)) := by rw [c6]
      linarith
    · rw [e1, e2]; have := mul_le_mul_of_nonneg_right rQ.le den.le; have := mul_pos a2 kX; linarith
    all_goals rw [ee]
    · rw [eE]; have c8 := mul_le_mul_of_nonneg_left (by rw [Jqx]; linarith : -M ≤ (1 + e ^ 2) * qx) k0.le; have := mul_pos kM (pow_pos e0 2); linarith
    · rw [eE]; have := mul_le_mul_of_nonneg_left (x2.trans PQ.le) Jk.le; linarith
    · rw [rn, ← sub_eq_add_neg]; exact u1
    · rw [rn, ab', ← sub_eq_add_neg]; exact u2
    · rw [rn, ab', ← sub_eq_add_neg]; exact u3
  · have e1 : (1 + (-e) ^ 2) * (p * p + k * k + 0 * -(k * X)) - (p + -e * 0) * (p + -e * -(k * X)) = k ^ 2 * (1 + Y ^ 2 - p * X * Y) := by rw [he]; linear_combination (k ^ 2 * Y ^ 2) * pk
    rw [e1]
    have q1 : p * X ≤ 1 := by
      refine le_of_mul_le_mul_left (?_ : r * _ ≤ r * _) r0
      have q2 := mul_le_mul_of_nonneg_left U p0.le
      have q3 := n.swap.h1
      have q4 : 2 * s ≤ 1 + s ^ 2 := by have := sq_nonneg (s - 1); linarith
      have q5 := mul_le_mul_of_nonneg_left q4 (pow_pos p0 2).le
      have q6 : p * p ^ 2 = r * (p ^ 2 * s) := by rw [← rs]; ring
      have q8 := pow_pos p0 2
      have q7 := mul_le_mul_of_nonneg_left (by linarith : p ^ 2 * s ≤ 1) r0.le
      linarith
    have q2 := mul_le_mul_of_nonneg_right q1 Y0.le
    have : 0 < 1 + Y ^ 2 - p * X * Y := by have := sq_nonneg (Y - 1); linarith
    positivity

/-- **Type 5 is impossible**, in coordinates. -/
theorem Fifth.false {p k a r s t x y : ℝ} (h : Fifth p k a r s t x y) (x0 : x ≠ 0) (y0 : y ≠ 0) : False := by
  have nn : ∀ {p k a r s t x y : ℝ}, Fifth p k a r s t x y → Num p k a r s t := fun h => by obtain ⟨_, _, _, _, _, _, _, n, _⟩ := h; exact n
  -- `x < 0 < y`
  have mixed : ∀ {p k a r s t x y : ℝ}, Fifth p k a r s t x y → x < 0 → 0 < y → False := fun {p k a r s t x y} h x0 y0 => by
    have n := nn h
    have k0 := n.k0; have r0 := n.r0; have t0 := n.t0; have p0 := n.p0; have a0 := n.a0
    have A := mul_pos a0 (mul_pos k0 y0); have py := mul_pos p0 y0
    obtain ⟨m, hm⟩ : ∃ m, m = (1 + a * (k * y)) / r + (1 + a * (k * y)) / t + p * y - x := ⟨_, rfl⟩
    have i1 : 0 < (1 + a * (k * y)) / r := by positivity
    have i2 : 0 < (1 + a * (k * y)) / t := by positivity
    have e1 : (1 + a * (k * y)) / r * r = 1 + a * (k * y) := by field_simp
    have e2 : (1 + a * (k * y)) / t * t = 1 + a * (k * y) := by field_simp
    have m1 := mul_le_mul_of_nonneg_right (by linarith : (1 + a * (k * y)) / r ≤ m) r0.le
    have m2 := mul_le_mul_of_nonneg_right (by linarith : (1 + a * (k * y)) / t ≤ m) t0.le
    have J0 : 0 < 1 + (k * y) ^ 2 := by positivity
    exact h.bd 0 m 0 m le_rfl le_rfl (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) x0.le (by linarith) (by linarith) (by linarith) (by linarith)
      (by rw [mul_zero]; exact one_pos) (by rw [mul_zero]; exact J0) (by rw [mul_zero]; exact J0) (by rw [mul_zero]; exact J0)
  rcases lt_or_gt_of_ne x0 with x1 | x1 <;> rcases lt_or_gt_of_ne y0 with y1 | y1
  · -- both negative
    obtain ⟨X, rfl⟩ : ∃ X, x = -X := ⟨-x, by ring⟩
    obtain ⟨Y, rfl⟩ : ∃ Y, y = -Y := ⟨-y, by ring⟩
    have X0 : 0 < X := by linarith
    have Y0 : 0 < Y := by linarith
    -- `V ≤ 1`, `UV ≤ 1`
    have le1 : ∀ {p k a r s t X Y : ℝ}, Fifth p k a r s t (-X) (-Y) → 0 < X → 0 < Y → s * Y ≤ 1 → r * X * (s * Y) ≤ 1 → False := fun {p k a r s t X Y} h X0 Y0 V1 UV => by
      have n := nn h
      have k0 := n.k0; have r0 := n.r0; have t0 := n.t0; have p0 := n.p0; have a0 := n.a0; have s0 := n.s0; have rs := n.rs; have rt := n.rt
      obtain ⟨m, hm⟩ : ∃ m, m = max 1 (r * X) / r := ⟨_, rfl⟩
      have mr : m * r = max 1 (r * X) := by rw [hm]; exact div_mul_cancel₀ _ r0.ne'
      have m1 : 1 ≤ m * r := by rw [mr]; exact le_max_left _ _
      have m2 : X ≤ m := by refine le_of_mul_le_mul_right (?_ : _ * r ≤ _ * r) r0; rw [mr]; have := le_max_right 1 (r * X); linarith
      have m0 : 0 < m := by linarith
      have mV : m * r * (s * Y) ≤ 1 := by rw [mr]; rcases max_choice 1 (r * X) with q | q <;> rw [q]; exacts [by linarith, UV]
      have akY : a * (k * -Y) = -(s * Y * (1 + r ^ 2)) := by linear_combination (-Y) * n.ak
      have pY : p * Y = r * (s * Y) := by rw [← rs]; ring
      have pY0 := mul_pos p0 Y0
      have sY := mul_pos s0 Y0
      have J1 : 1 < 1 + (k * -Y) ^ 2 := by have : 0 < (k * -Y) ^ 2 := by have := mul_pos k0 Y0; rw [show (k * -Y) ^ 2 = (k * Y) ^ 2 by ring]; positivity
                                           linarith
      have mt := mul_le_mul_of_nonneg_left rt.le m0.le
      have sr := mul_pos sY (pow_pos r0 2)
      refine h.bd 0 m (p * Y) m le_rfl pY0.le m0.le m1 (by rw [akY]; linarith) ?_ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by rw [mul_zero]; exact one_pos) ?_ ?_ (by rw [mul_zero]; linarith)
      · rw [akY, pY]; linarith
      · rw [pY]; linarith
      · rw [pY]; linarith
    have big : ∀ {p k a r s t X Y : ℝ}, Fifth p k a r s t (-X) (-Y) → 0 < X → 0 < Y → 1 < s * Y → 1 < r * X * (s * Y) → p ^ 2 < r * X → False := fun {p k a r s t X Y} h X0 Y0 V1 UV U => by
      have n := nn h
      have t0 := n.t0; have p0 := n.p0; have s0 := n.s0; have r0 := n.r0; have rs := n.rs; have pst := n.pst
      have i1 : X * (1 / X) = 1 := by field_simp
      have i2 : Y * (1 / Y) = 1 := by field_simp
      have ptY : p * t < Y := lt_of_mul_lt_mul_left (by linarith : s * (p * t) < s * Y) s0.le
      have spX : s * p < X := by
        refine lt_of_mul_lt_mul_left (?_ : r * _ < r * _) r0.le
        have : r * (s * p) = p ^ 2 := by rw [← rs]; ring
        linarith
      have pXY : p < X * Y := by
        refine lt_of_mul_lt_mul_left (?_ : p * _ < p * _) p0.le
        have e1 : p * (X * Y) = r * X * (s * Y) := by rw [← rs]; ring
        have e2 := mul_le_mul_of_nonneg_left n.p3 p0.le
        have e3 := n.p3
        linarith
      refine h.bc (by linarith) (by linarith) (max t (1 / X)) (max s (1 / Y)) (le_max_left _ _) (le_max_left _ _) ?_ ?_ ?_ ?_
      · have := mul_le_mul_of_nonneg_left (le_max_right s (1 / Y)) Y0.le; linarith
      · have := mul_le_mul_of_nonneg_left (le_max_right t (1 / X)) X0.le; linarith
      · rcases max_choice s (1 / Y) with c | c <;> rw [c]
        · linarith
        · rw [mul_one_div, div_lt_one Y0]; exact ptY
      · rcases max_choice t (1 / X) with c' | c' <;> rcases max_choice s (1 / Y) with c | c <;> rw [c, c']
        · linarith
        · have e : t * (1 / Y) * p = p * t / Y := by ring
          rw [e, div_lt_one Y0]; exact ptY
        · have e : 1 / X * s * p = s * p / X := by ring
          rw [e, div_lt_one X0]; exact spX
        · have e : 1 / X * (1 / Y) * p = p / (X * Y) := by field_simp
          rw [e, div_lt_one (by positivity)]; exact pXY
    have n := nn h
    rcases le_or_gt (r * X * (s * Y)) 1 with q | q
    · rcases le_or_gt (s * Y) 1 with q' | q'
      · exact le1 h X0 Y0 q' q
      · have rX := mul_pos n.r0 X0
        have u1 : r * X ≤ 1 := by have := mul_lt_mul_of_pos_left q' rX; linarith
        exact le1 h.swap Y0 X0 u1 (by linarith)
    · rcases lt_or_ge 1 (s * Y) with q' | q'
      · rcases le_or_gt (r * X) (p ^ 2) with u | u
        · exact h.neg X0 Y0 q u
        · exact big h X0 Y0 q' q u
      · have u1 : 1 < r * X := by have := mul_le_mul_of_nonneg_left q' (mul_pos n.r0 X0).le; linarith
        rcases le_or_gt (s * Y) (p ^ 2) with v | v
        · exact h.swap.neg Y0 X0 (by linarith) v
        · exact big h.swap Y0 X0 u1 (by linarith) v
  · exact mixed h x1 y1
  · exact mixed h.swap y1 x1
  · -- both positive
    have n := nn h
    have ksa : k * s < a := by
      have q1 := mul_lt_mul_of_pos_right n.k1 n.a0; have q2 := n.ak; have q3 := mul_pos n.s0 (pow_pos n.r0 2)
      have q4 := mul_lt_mul_of_pos_right n.k1 n.s0; linarith
    have ksr : k * r < a * p + r * k := by have := mul_pos n.a0 n.p0; linarith
    rcases lt_trichotomy x r with q | q | q
    · exact h.pos x1 q.le y1 fun e => (q.ne e).elim
    · rcases lt_trichotomy y s with q' | q' | q'
      · exact h.pos x1 q.le y1 fun _ => (mul_lt_mul_of_pos_left q' n.k0).trans ksa
      · exact h.pos x1 q.le y1 fun _ => by rw [q']; exact ksa
      · exact h.sect q.ge q'
    · rcases lt_or_ge y s with q' | q'
      · exact h.swap.pos y1 q'.le x1 fun e => (q'.ne e).elim
      · exact h.swap.sect q' q

/-- **064x: type 5 is impossible.** -/
theorem type_five {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ single z ax)
    (rA : R x (z 0) (z 1) (z 2)) (rB : R x (z 1) (z 2) (z 3)) (rC : R x (z 2) (z 1) (z 4)) : False := by
  obtain ⟨y, p, k', a, r, s, t, k₁, rr, n, co⟩ := coordinates k rA
  have rB := (rr _ _ _).2 rB
  have rC := (rr _ _ _).2 rC
  have k0 := n.k0; have p0 := n.p0; have pk := n.pk
  obtain ⟨d0, d1, d2, hd⟩ : ∃ d0 d1 d2, y (z 3) = !₂[d0, d1, d2] := ⟨_, _, _, eta _⟩
  obtain ⟨e0, e1, e2, he⟩ : ∃ e0 e1 e2, y (z 4) = !₂[e0, e1, e2] := ⟨_, _, _, eta _⟩
  have D := k₁.non 1 3 (by decide)
  have G := k₁.non 2 4 (by decide)
  unfold R at rB rC
  rw [co.yB, co.yC, hd, ip3, ip3, ip3, ip3] at rB
  rw [co.yB, co.yC, he, ip3, ip3, ip3, ip3] at rC
  rw [co.yB, hd, ip3] at D; rw [co.yC, he, ip3] at G
  have D : d0 ≠ 0 := fun q => D (by rw [q]; ring)
  have d1' : d1 = 0 := by
    have : k' * d1 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left k0.ne'
  obtain ⟨g, hg⟩ : ∃ g, g = p * e0 + k' * e1 := ⟨_, rfl⟩
  have g0 : g ≠ 0 := fun q => G (by linear_combination q - hg)
  have q0 : e0 = g * p := by linear_combination rC - p * hg - e0 * pk
  have q1 : e1 = g * k' := by
    refine mul_left_cancel₀ k0.ne' ?_; linear_combination (-1 : ℝ) * hg - p * q0 - g * pk
  obtain ⟨y₂, l, same, h5, h6⟩ := rescale k₁ ![1, 1, 1, 1 / d0, 1 / g] (by intro i; fin_cases i; exacts [one_ne_zero, one_ne_zero, one_ne_zero, one_div_ne_zero D, one_div_ne_zero g0])
  have k₂ := k₁.same same
  have co₂ : Co y₂ z ax p k' a r t := ⟨by rw [h5]; change (1:ℝ) • y (z 0) = _; rw [one_smul, co.yA], by rw [h5]; change (1:ℝ) • y (z 1) = _; rw [one_smul, co.yB], by rw [h5]; change (1:ℝ) • y (z 2) = _; rw [one_smul, co.yC], by rw [h6]; exact co.fA, by rw [h6]; exact co.fB, by rw [h6]; exact co.fC⟩
  have h3 : y₂ (z 3) = !₂[1, 0, k' * (d2 / (d0 * k'))] := by rw [h5]; change (1 / d0) • y (z 3) = _; rw [hd, smv, d1']; exact v3 (by field_simp) (by ring) (by field_simp)
  have h4 : y₂ (z 4) = !₂[p, k', k' * (e2 / (g * k'))] := by rw [h5]; change (1 / g) • y (z 4) = _; rw [he, smv, q0, q1]; exact v3 (by field_simp) (by field_simp) (by field_simp)
  refine Fifth.false ⟨V, y₂, F, t₀, z, ax, k₂, n, co₂, h3, h4⟩ (fun q => ?_) (fun q => ?_)
  · rw [q, mul_zero] at h4
    exact k₂.sys.rays.not_parallel (z 2) (z 4) (k₂.inj _ _ (by decide)) 1 (by rw [co₂.yC, h4, one_smul])
  · rw [q, mul_zero] at h3
    exact k₂.sys.rays.not_parallel (z 1) (z 3) (k₂.inj _ _ (by decide)) 1 (by rw [co₂.yB, h3, one_smul])

end PairTypes
