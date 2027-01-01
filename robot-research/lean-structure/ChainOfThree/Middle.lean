import ChainOfThree.Signs

/-! # Type 6: `y ≥ s`, `h > py`, `d ≤ a`: three stars at `A, B, D` (064z, section 2); what is left -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes

namespace ChainOfThree

set_option maxHeartbeats 1000000 in
/-- **Section 2, `d ≤ a`.** -/
theorem Bch.middle {p k a r s t y h : ℝ} (H : Bch p k a r s t y h) (y0 : 0 < y) (sy : s ≤ y) (e0 : p * y < h) (da : k * y ≤ a) : False := by
  have n := H.num
  have k0 := n.k0; have r0 := n.r0; have t0 := n.t0; have p0 := n.p0; have s0 := n.s0; have pk := n.pk; have rs := n.rs; have a0 := n.a0
  have rt := n.rt; have ak := n.ak
  have d0 : 0 < k * y := by positivity
  have py := mul_pos p0 y0
  have h0 : 0 < h := by linarith
  obtain ⟨m, hm⟩ : ∃ m, m = (y - p * h) / k := ⟨_, rfl⟩
  have km : k * m = y - p * h := by rw [hm]; field_simp
  obtain ⟨V, Y, F, t₀, z, ax, k₁, -, co, h3, h4⟩ := H
  rw [← hm] at h4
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
  obtain ⟨x, hx, x0⟩ : ∃ x : ℝ, x * h = 1 ∧ 0 < x := ⟨1 / h, div_mul_cancel₀ _ h0.ne', by positivity⟩
  have pyx : p * y * x < 1 := by rw [← hx]; have := mul_lt_mul_of_pos_right e0 x0; linarith
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = x * (1 + y ^ 2) - p * y := ⟨_, rfl⟩
  have ed : d ^ 2 = y ^ 2 - (p * y) ^ 2 := by rw [hd]; linear_combination y ^ 2 * pk
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = max t (max x σ) := ⟨_, rfl⟩
  have Qt : t ≤ Q := by rw [hQ]; exact le_max_left _ _
  have xQ : x ≤ Q := by rw [hQ]; exact (le_max_left _ _).trans (le_max_right _ _)
  have σQ : σ ≤ Q := by rw [hQ]; exact (le_max_right _ _).trans (le_max_right _ _)
  have rQ : r < Q := by linarith
  have Q0 : 0 < Q := by linarith
  have k2 := pow_pos k0 2
  have lpy : l ≤ p * y := by rw [hl]; exact div_le_self py.le (by have := sq_nonneg d; linarith)
  have pyt : p * y * t < 1 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * k ^ 2 < 1 * k ^ 2) k2.le
    have b1 := mul_le_mul_of_nonneg_left da (mul_pos (mul_pos p0 t0) k0).le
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
    rw [hQ]; rcases max_choice t (max x σ) with q | q <;> rw [q]
    · have := mul_le_mul_of_nonneg_right lpy t0.le; linarith
    · rcases max_choice x σ with q | q <;> rw [q]
      · have := mul_le_mul_of_nonneg_right lpy x0.le; linarith
      · refine lt_of_mul_lt_mul_right (?_ : _ * (1 + d ^ 2) < _ * (1 + d ^ 2)) J0.le
        have e : l * σ * (1 + d ^ 2) = (l * (1 + d ^ 2)) * σ := by ring
        have := mul_lt_mul_of_pos_right pyx (by positivity : 0 < 1 + y ^ 2)
        rw [e, lJ, hσ, ed]; linarith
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
  have ada : a * d ≤ a ^ 2 := by have := mul_le_mul_of_nonneg_left da a0.le; linarith
  have αd : α * (1 + a * d) ≤ r ∧ α ≤ r := by
    rcases le_total 0 α with c | c
    · have b1 := mul_le_mul_of_nonneg_left ada c; have b2 := mul_nonneg c a2.le; constructor <;> linarith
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
      have c11 := mul_le_mul_of_nonneg_left ada r0.le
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
  have slope : ∀ δ q κ : ℝ, 0 < κ → δ = (1 + d ^ 2) * κ * q → -l ≤ q → q ≤ Q → 0 < (1 + a ^ 2) * ((1 + d ^ 2) * κ) + r * (1 + a * d) * δ ∧ α * ((1 + a ^ 2) * ((1 + d ^ 2) * κ) + r * (1 + a * d) * δ) ≤ r * ((1 + d ^ 2) * κ) + (a ^ 2 + r ^ 2 - a * d) * δ ∧
      r * ((1 + d ^ 2) * κ) + (a ^ 2 + r ^ 2 - a * d) * δ ≤ Q * ((1 + a ^ 2) * ((1 + d ^ 2) * κ) + r * (1 + a * d) * δ) := fun δ q κ hκ e q1 q2 => by
    obtain ⟨b1, b2, b3⟩ := DA q q1 q2
    have Jκ := mul_pos J0 hκ
    have b1 := mul_pos Jκ b1; have b2 := mul_le_mul_of_nonneg_left b2 Jκ.le; have b3 := mul_le_mul_of_nonneg_left b3 Jκ.le
    subst e; refine ⟨?_, ?_, ?_⟩ <;> linarith
  have eC : 0 - d * p = (1 + d ^ 2) * k * -l := by linear_combination k * lJ - p * hd
  have py1 := mul_pos p0 y0
  have eS : 1 - d * -m = (1 + d ^ 2) * h * (σ / (1 + d ^ 2)) := by
    have e1 : (1 + d ^ 2) * h * (σ / (1 + d ^ 2)) = h * σ := by field_simp
    rw [e1, hσ, hd]; linear_combination y * km - (1 + y ^ 2) * hx
  have x1 : -l ≤ σ / (1 + d ^ 2) := by rw [hl, ← neg_div]; exact div_le_div_of_nonneg_right (by rw [hσ]; have := mul_pos x0 (by positivity : 0 < 1 + y ^ 2); linarith) J0.le
  have x2 : σ / (1 + d ^ 2) ≤ Q := by rw [div_le_iff₀ J0]; have := mul_nonneg Q0.le (sq_nonneg d); linarith
  have Jh := mul_pos J0 h0
  obtain ⟨s1, s2, s3⟩ := slope _ _ _ k0 eC le_rfl (by linarith)
  obtain ⟨u1, u2, u3⟩ := slope _ _ _ h0 eS x1 x2
  have kQ := mul_pos Q0 k0; have kl := mul_pos l0 k0; have rl := mul_pos r0 l0
  have αw := mul_le_mul_of_nonneg_right αd.2 w0.le; have Qw := mul_le_mul_of_nonneg_right rQ.le w0.le
  refine drop_ABD k₁ (m := 0) (n := 1) (o := 3) (u := 2) (w := 4) (by decide) (by decide) (by decide) (by decide) (j := 0) (by decide) (a := a) (r := r) (d := d) (α := α) (Q := Q) (β := -l) (Q' := Q) co.yA co.yB h3 a0
    wA (by linarith) αl le_rfl BA (fun q q1 q2 => ?_) (fun q q1 q2 => ?_) αd.2 rQ.le (r / (1 + a * d)) q0e (by rw [le_div_iff₀ hp1]; exact αd.1) ((div_le_self r0.le (by linarith)).trans rQ.le) (by linarith) Q0.le
    (Or.inl ⟨κ / a, t, by positivity, by linarith [αd.2], Qt, by rw [hA, smv, smv]; exact v3 (by field_simp; linear_combination af) (by field_simp) (by field_simp)⟩) co.yC h4 ?_ ?_ ?_
  · have b1 := mul_le_mul_of_nonneg_left q2 (sub_nonneg.2 da)
    have b2 := mul_le_mul_of_nonneg_left (αl.trans q1) (sub_nonneg.2 da)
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
  · -- `E`
    have am : k ^ 2 * (a * m) = s * (1 + r ^ 2) * (y - p * h) := by rw [← ak, ← km]; ring
    have k2a : k ^ 2 * a ^ 2 = s ^ 2 * (1 + r ^ 2) ^ 2 := by have : k ^ 2 * a ^ 2 = (a * k) ^ 2 := by ring
                                                             rw [this, ak]; ring
    have den : 0 < (a ^ 2 + 1) * h - r * (a * -m - 1) := by
      refine (mul_pos_iff_of_pos_left k2).1 ?_
      have e : k ^ 2 * ((a ^ 2 + 1) * h - r * (a * -m - 1)) = (k ^ 2 * a ^ 2) * h + k ^ 2 * h + r * (k ^ 2 * (a * m)) + k ^ 2 * r := by ring
      have e' : s ^ 2 * (1 + r ^ 2) ^ 2 * h + k ^ 2 * h + r * (s * (1 + r ^ 2) * (y - p * h)) + k ^ 2 * r = s ^ 2 * (1 + r ^ 2) * h + k ^ 2 * h + p * (1 + r ^ 2) * y + k ^ 2 * r := by rw [← rs]; ring
      rw [e, k2a, am, e']; positivity
    have up : (a ^ 2 + r ^ 2) * 1 + a * -m + r * h ≤ r * ((a ^ 2 + 1) * h - r * (a * -m - 1)) := by
      have i1 : a ≤ m * (1 + r ^ 2) + r * a * h := by
        refine le_of_mul_le_mul_left (?_ : k * _ ≤ k * _) k0
        have e : k * (m * (1 + r ^ 2) + r * a * h) = (1 + r ^ 2) * y := by
          have : k * (m * (1 + r ^ 2) + r * a * h) = (k * m) * (1 + r ^ 2) + r * (a * k) * h := by ring
          rw [this, km, ak, ← rs]; ring
        rw [e, mul_comm k a, ak]; have := mul_le_mul_of_nonneg_left sy H0.le; linarith
      have := mul_le_mul_of_nonneg_left i1 a0.le; linarith
    refine ⟨h0, by have := mul_pos l0 h0; linarith, by rw [← hx]; exact mul_le_mul_of_nonneg_right xQ h0.le, den, ?_, up.trans (mul_le_mul_of_nonneg_right rQ.le den.le), ?_, ?_, u1, u2, u3⟩
    · refine le_of_mul_le_mul_right (?_ : _ * (1 + a ^ 2 - r * l) ≤ _ * (1 + a ^ 2 - r * l)) D0
      have e : α * ((a ^ 2 + 1) * h - r * (a * -m - 1)) * (1 + a ^ 2 - r * l) = ((a ^ 2 + 1) * h - r * (a * -m - 1)) * (r - (a ^ 2 + r ^ 2) * l) := by rw [← αD]; ring
      have i1 : 0 ≤ a - m + l * (r * m + a * h) := by
        have i2 : 0 < l * (a * h) := by positivity
        have i3 : 0 < 1 - l * r := by have := mul_pos l0 r0; linarith
        rcases le_total m 0 with c | c
        · have := mul_nonneg (neg_nonneg.2 c) i3.le; linarith
        · have i4 : m ≤ a := by
            refine le_trans (le_of_mul_le_mul_left (?_ : k * m ≤ k * d) k0) da
            rw [km, hd]; have := mul_lt_mul_of_pos_left e0 p0
            have e5 : k * (k * y) = y - p * (p * y) := by linear_combination y * pk
            rw [e5]; linarith
          have := mul_nonneg (mul_nonneg l0.le r0.le) c; linarith
      have := mul_nonneg (by positivity : 0 ≤ (1 + a ^ 2 + r ^ 2) * a) i1
      rw [e]; linarith
    · rw [eS]; have := mul_le_mul_of_nonneg_left x1 Jh.le; linarith
    · rw [eS]; have := mul_le_mul_of_nonneg_left x2 Jh.le; linarith
  · refine (mul_pos_iff_of_pos_left k0).1 ?_
    have e : k * ((1 + d ^ 2) * (p * -m + k * h + 0 * 1) - (p + d * 0) * (-m + d * 1)) = (h - p * y) * (k ^ 2 * (1 + y ^ 2)) := by
      have e1 : k * ((1 + d ^ 2) * (p * -m + k * h + 0 * 1) - (p + d * 0) * (-m + d * 1)) = (1 + d ^ 2) * (-(p * (k * m)) + k ^ 2 * h) + p * (k * m) - p * (k * d) := by ring
      have e2 : k ^ 2 = 1 - p ^ 2 := by linarith
      rw [e1, km, hd, show k * (k * y) = k ^ 2 * y by ring, mul_pow, e2]; ring
    rw [e]; exact mul_pos (by linarith) (by positivity)

/-- **What two and three stars leave of type 6** (`E`, `D` as in `Bch`): equality in the first bound of (1), small `s` with `0 ≤ h < py`, or negative `y` under (4)-(6). -/
def Left (p k r s y h : ℝ) : Prop :=
  (0 < y ∧ p * y < h ∧ s * (1 + r ^ 2) < k ^ 2 * y ∧ (1 + s * y) * (1 + (k * y) ^ 2) = (h - p * y) * (r * (1 + y ^ 2) + p * y * (1 + s * y))) ∨
  (0 < y ∧ 0 ≤ h ∧ h < p * y ∧ s < 2 / 3 ∧ k ^ 2 * (y * (1 + s * y)) ≤ p * r) ∨
  (y < 0 ∧ p * y < h ∧ s * h < r * -y ∧ s < (1 + s ^ 2) * -y ∧ (1 / 2 < r → s * (1 + s ^ 2) < k ^ 2 * -y ∧ h * (r * (1 + (k * y) ^ 2) + p * y) ≤ 1 + y ^ 2))

theorem Bch.remaining {p k a r s t y h : ℝ} (H : Bch p k a r s t y h) (y0 : y ≠ 0) (e0 : h ≠ p * y) : Left p k r s y h := by
  have n := H.num
  have k0 := n.k0; have p0 := n.p0; have ak := n.ak
  rcases lt_or_gt_of_ne y0 with q | q
  · have H' : Bch p k a r s t (-(-y)) h := by rw [_root_.neg_neg]; exact H
    rcases lt_or_gt_of_ne e0 with v | v
    · exact (H'.neg_neg (by linarith) (by linarith)).elim
    · obtain ⟨a1, a2, a3⟩ := H'.left (by linarith) (by linarith)
      refine Or.inr (Or.inr ⟨q, v, a1, a2, fun r2 => ?_⟩)
      obtain ⟨b1, b2⟩ := a3 r2
      exact ⟨b1, by have e : h * (r * (1 + (k * -y) ^ 2) - p * -y) = h * (r * (1 + (k * y) ^ 2) + p * y) := by ring
                    rw [e] at b2; linarith⟩
  · rcases lt_or_gt_of_ne e0 with v | v
    · rcases lt_or_ge h 0 with h0 | h0
      · exact (H.neg_h q h0).elim
      · have two : k ^ 2 * (y * (1 + s * y)) ≤ p * r := by
          refine (H.cd q h0).resolve_right fun c => ?_
          have s0 := n.s0; have r0 := n.r0
          have i1 : 0 < (1 + s * y) * (1 + (k * y) ^ 2) := by positivity
          have i2 := mul_pos (by linarith : 0 < p * y - h) (by positivity : 0 < r * (1 + y ^ 2) + p * y * (1 + s * y))
          linarith
        rcases le_or_gt (2 / 3) s with w | w
        · exact (H.wide q h0 v w two).elim
        · exact Or.inr (Or.inl ⟨q, h0, v, w, two⟩)
    · rcases lt_or_ge y s with w | w
      · exact (H.small q w v).elim
      · rcases le_or_gt (k * y) a with da | da
        · exact (H.middle q w v da).elim
        · have da' : s * (1 + r ^ 2) < k ^ 2 * y := by rw [← ak]; have := mul_lt_mul_of_pos_left da k0; linarith
          exact Or.inl ⟨q, v, da', H.large q v da'⟩

/-- **Type 6, as far as proved**: in coordinates of the `B` chart only the cases `Left` remain. -/
theorem type_six_partial {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ single z ax)
    (rA : R x (z 0) (z 1) (z 2)) (rB : R x (z 1) (z 2) (z 3)) (rC : R x (z 2) (z 3) (z 4)) :
    ∃ p k' a r s t y h : ℝ, Bch p k' a r s t y h ∧ y ≠ 0 ∧ h ≠ p * y ∧ Left p k' r s y h := by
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
  rw [co.yC, hd, he, ip3, ip3, ip3, ip3] at rC
  rw [co.yB, hd, ip3] at D; rw [co.yC, he, ip3] at G
  have D : d0 ≠ 0 := fun q => D (by rw [q]; ring)
  have d1' : d1 = 0 := by
    have : k' * d1 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left k0.ne'
  rw [d1'] at rC hd
  obtain ⟨g, hg⟩ : ∃ g, g = p * e0 + k' * e1 := ⟨_, rfl⟩
  have g0 : g ≠ 0 := fun q => G (by linear_combination q - hg)
  have D2 : d2 ≠ 0 := fun q => by
    refine k₁.sys.rays.not_parallel (z 1) (z 3) (k₁.inj _ _ (by decide)) d0 ?_
    rw [co.yB, hd, q, smv]; exact v3 (by ring) (by ring) (by ring)
  -- `k' d0 (k' e0 - p e1) + d2 e2 = 0`
  have q1 : k' * d0 * (k' * e0 - p * e1) + d2 * e2 = 0 := by linear_combination rC - d2 * e2 * pk
  have E2 : e2 ≠ 0 := fun q => by
    rw [q, mul_zero, add_zero] at q1
    have q2 := (mul_eq_zero.1 q1).resolve_left (mul_ne_zero k0.ne' D)
    refine k₁.sys.rays.not_parallel (z 2) (z 4) (k₁.inj _ _ (by decide)) g ?_
    rw [co.yC, he, q, smv, hg]; exact v3 (by linear_combination (-e0) * pk + k' * q2) (by linear_combination (-e1) * pk - p * q2) (by ring)
  obtain ⟨y₂, l, same, h5, h6⟩ := PairTypes.rescale k₁ ![1, 1, 1, 1 / d0, 1 / e2] (by intro i; fin_cases i; exacts [one_ne_zero, one_ne_zero, one_ne_zero, one_div_ne_zero D, one_div_ne_zero E2])
  have co₂ : Co y₂ z ax p k' a r t := ⟨by rw [h5]; change (1:ℝ) • y (z 0) = _; rw [one_smul, co.yA], by rw [h5]; change (1:ℝ) • y (z 1) = _; rw [one_smul, co.yB], by rw [h5]; change (1:ℝ) • y (z 2) = _; rw [one_smul, co.yC], by rw [h6]; exact co.fA, by rw [h6]; exact co.fB, by rw [h6]; exact co.fC⟩
  have h3 : y₂ (z 3) = !₂[1, 0, k' * (d2 / (d0 * k'))] := by rw [h5]; change (1 / d0) • y (z 3) = _; rw [hd, smv]; exact v3 (by field_simp) (by ring) (by field_simp)
  have h4 : y₂ (z 4) = !₂[-((d2 / (d0 * k') - p * (e1 / e2)) / k'), e1 / e2, 1] := by
    rw [h5]; change (1 / e2) • y (z 4) = _; rw [he, smv]
    refine v3 ?_ (by field_simp) (by field_simp)
    field_simp; linear_combination q1
  have H : Bch p k' a r s t (d2 / (d0 * k')) (e1 / e2) := ⟨V, y₂, F, t₀, z, ax, k₁.same same, n, co₂, h3, h4⟩
  have y0 : d2 / (d0 * k') ≠ 0 := by positivity
  have hne : e1 / e2 ≠ p * (d2 / (d0 * k')) := fun q => by
    refine (k₁.same same).non 2 4 (by decide) ?_
    rw [co₂.yC, h4, ip3, q]; field_simp; linear_combination p * d2 * pk
  exact ⟨p, k', a, r, s, t, _, _, H, y0, hne, H.remaining y0 hne⟩

end ChainOfThree
