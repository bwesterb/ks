import FifthNeighbour.RightAngles
import FifthNeighbour.Quadratic
import FifthNeighbour.Cubic

/-! Sections 4 and 5: the four root selections and their tables. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches

set_option linter.unusedSectionVars false

namespace FifthNeighbour

/-- **Only roots of opposite signs can cause a conflict.** -/
theorem opposite {e f : ℝ × ℝ} (he : e ≠ 0) (hf : f ≠ 0) (ef : 0 ≤ dot e f) {P N : Set (ℝ × ℝ)}
    (hP : ∀ z ∈ P, 0 ≤ dot z e ∧ 0 ≤ dot z f) (hN : ∀ z ∈ N, dot z e ≤ 0 ∧ dot z f ≤ 0)
    (hPP : ∀ z ∈ P, ∀ w ∈ P, 0 ≤ dot z w) (hNN : ∀ z ∈ N, ∀ w ∈ N, 0 ≤ dot z w) {z w y y' : ℝ × ℝ} (hz : z ∈ P ∨ z ∈ N)
    (hw : w ∈ P ∨ w ∈ N) (o : Orb e f z y) (o' : Orb e f w y') (h : dot y y' = -1) :
    ∃ z ∈ P, ∃ w ∈ N, ∃ y y', Orb e f z y ∧ Orb e f w y' ∧ dot y y' = -1 := by
  rcases hz with hz | hz <;> rcases hw with hw | hw
  · obtain ⟨a1, a2⟩ := hP z hz
    obtain ⟨b1, b2⟩ := hP w hw
    exact absurd h (same_sign he hf ef (hPP z hz w hw) (mul_nonneg a1 b1) (mul_nonneg a2 b2) (mul_nonneg a1 b2) (mul_nonneg a2 b1) o o')
  · exact ⟨z, hz, w, hw, y, y', o, o', h⟩
  · exact ⟨w, hw, z, hz, y', y, o', o, by rw [dot_comm]; exact h⟩
  · obtain ⟨a1, a2⟩ := hN z hz
    obtain ⟨b1, b2⟩ := hN w hw
    exact absurd h (same_sign he hf ef (hNN z hz w hw) (mul_nonneg_of_nonpos_of_nonpos a1 b1)
      (mul_nonneg_of_nonpos_of_nonpos a2 b2) (mul_nonneg_of_nonpos_of_nonpos a1 b2) (mul_nonneg_of_nonpos_of_nonpos a2 b1) o o')

theorem small_pow {c L : ℝ} (c1 : c < 1) (L0 : 0 ≤ L) (L1 : L ≤ 1) (m : ℕ) : c * L ^ m ≠ 1 := by
  have h1 := pow_le_one₀ (n := m) L0 L1
  have h0 := pow_nonneg L0 m
  intro h
  rcases le_total c 0 with c0 | c0
  · nlinarith [mul_nonneg (neg_nonneg.2 c0) h0]
  · nlinarith

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E}
variable {h h' k k' : V} {X Y I O : ZMod 4 → V} {A g : ZMod 4 → ℝ} {D : ℝ}

namespace Conf

/-- The table of section 4 for `R₁ = X₀, X₂, Y₀, O₁`. -/
theorem fail_one (C : Conf x T p a b h h' k k' X Y A g D) (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    (S : Together x T p X Y I O) {K : ℝ} (K0 : 0 < K) (e3 : A 3 = K * A 0) (e2 : A 2 = K ^ 2 * A 0) (e1 : A 1 = K ^ 3 * A 0)
    (dk : D * K ^ 3 = 1) (kk : (K ^ 2) ^ 2 = K ^ 2 + 1) : ∃ m : ℕ, 1 / (K ^ 2 * A 0 ^ 2) * (1 - K ^ 2 / 2) ^ m = 1 ∨
      ((K ^ 2) ^ 2 + 1 / (K ^ 2 * A 0 ^ 2)) * (1 - K ^ 2 / 2) ^ m = 1 ∨
      (1 - K ^ 2 / 2) / (K ^ 2 * A 0 ^ 2) * (1 - K ^ 2 / 2) ^ m = 1 := by
  obtain ⟨-, o0, o1, -, o3, all⟩ := S
  have ln := C.lines
  have ft := C.feet hp
  have D0 := C.D0
  have a0 := C.A0 0
  obtain ⟨-, H, H0, eH, s1⟩ := C.out_slope hp o1
  have g0 := (C.out_slope hp o3).1
  rw [show (3 + 1 : ZMod 4) = 0 from rfl] at g0
  have sX0 := C.sX 0; have sX2 := C.sX 2; have sY0 := C.sY 0
  rw [rot0] at sX0 sY0; rw [rot2] at sX2; rw [rot1] at s1
  rw [g0, e3] at sY0
  rw [e2] at sX2
  rw [e1] at s1 eH
  simp only [neg_neg, neg_zero] at s1 sX2
  have K1 : 1 < K := by nlinarith [sq_nonneg (K ^ 2 - 1), sq_nonneg (K - 1)]
  have D1 : D < 1 := by nlinarith [pow_lt_pow_left₀ K1 zero_le_one (n := 3) (by norm_num)]
  have DK : D / K < 1 := by rw [div_lt_one K0]; linarith
  have W : (1 + D ^ 2)⁻¹ = K ^ 2 / 2 := by
    have d : D = 1 / K ^ 3 := by field_simp; exact dk
    rw [d]; field_simp; nlinarith
  have dff : dot (D, 1) (D, 1) = 1 + D ^ 2 := by simp only [dot]; ring
  have rat : ratio (1, 0) (D, 1) = 1 - K ^ 2 / 2 := by
    unfold ratio; rw [dff, W]; simp only [dot]
    have : (1 + D ^ 2) * (K ^ 2 / 2) = 1 := by rw [← W]; exact mul_inv_cancel₀ (by positivity)
    norm_num; linarith
  have L0 : 0 ≤ 1 - K ^ 2 / 2 := by rw [← rat]; exact ratio_nonneg _ _
  have L1 : 1 - K ^ 2 / 2 ≤ 1 := by nlinarith
  obtain ⟨u, hu, w, hw, y, y', o, o', hd⟩ := roots_four (C.pick hp) hx hT hp hB C.ax (1, 0) (D, 1) (by simp) (by simp) (ln.1 _)
    (by simpa using ln.2.2.1 1) {X 0, X 2, Y 0, O 1}
    (by
      rintro u (rfl | rfl | rfl | rfl)
      exacts [⟨C.acX _, Or.inr (Or.inl ft.1.1)⟩, ⟨C.acX _, Or.inr (Or.inl ft.1.2.1)⟩, ⟨C.acY _, Or.inr (Or.inr ft.2.1)⟩,
        ⟨o1.2.2.2.2.2, Or.inl o1.2.2.2.2.1⟩])
    (fun t ht => by rcases all t ht with e | e | e | e | e <;> rw [e] <;> simp)
  have n1 : 0 < 1 / A 0 := by positivity
  have n2 : 0 < 1 / (K ^ 2 * A 0) := by positivity
  have n3 : 0 < K * A 0 := by positivity
  have n4 : 0 < K * A 0 * D := by positivity
  have n5 : 0 < 1 / (K ^ 3 * A 0) := by positivity
  have n6 : 0 < K ^ 3 * A 0 := by positivity
  have mem : ∀ u ∈ ({X 0, X 2, Y 0, O 1} : Set V), slope p a b (x u) ∈ ({(1 / A 0, 0), (K * A 0 * D, K * A 0), (H, -(K ^ 3 * A 0))} : Set (ℝ × ℝ)) ∨
      slope p a b (x u) ∈ ({(-(1 / (K ^ 2 * A 0)), 0)} : Set (ℝ × ℝ)) := by
    rintro u (rfl | rfl | rfl | rfl)
    · rw [sX0]; simp
    · rw [sX2]; simp
    · rw [sY0]; simp
    · rw [s1]; simp
  obtain ⟨z, hz, w, rfl, y, y', o, o', hd⟩ := opposite (by simp) (by simp) (by simp only [dot]; linarith)
    (P := {(1 / A 0, 0), (K * A 0 * D, K * A 0), (H, -(K ^ 3 * A 0))}) (N := {(-(1 / (K ^ 2 * A 0)), 0)})
    (by
      rintro z (rfl | rfl | rfl) <;> simp only [dot] <;> constructor
      · linarith
      · have := mul_pos n1 D0; linarith
      · linarith
      · have := mul_pos n4 D0; linarith
      · linarith
      · linarith)
    (by
      rintro z rfl; simp only [dot]; constructor
      · linarith
      · have := mul_pos n2 D0; linarith)
    (by
      have q1 := mul_pos n1 n1; have q2 := mul_pos n1 n4; have q3 := mul_pos n1 H0
      have q4 := mul_pos n4 n4; have q5 := mul_pos n3 n3
      have q6 : K * A 0 * D * H + K * A 0 * -(K ^ 3 * A 0) = K * A 0 * (1 / (K ^ 3 * A 0)) := by linear_combination K * A 0 * eH
      have q7 := mul_pos n3 n5
      have q8 := mul_pos H0 H0; have q9 := mul_pos n6 n6
      rintro z (rfl | rfl | rfl) w (rfl | rfl | rfl) <;> simp only [dot] <;> linarith)
    (by rintro z rfl w rfl; simp only [dot]; have := mul_pos n2 n2; linarith) (mem u hu) (mem w hw) o o' hd
  have sm : ((-(1 / (K ^ 2 * A 0)), 0) : ℝ × ℝ) = (-(1 / (K ^ 2 * A 0))) • (1, 0) := by simp
  rw [sm] at o'
  obtain ⟨m, hm⟩ := on_line (by simp) (by simp) o' o
  rw [dot_comm, hd, rat, dff, W] at hm
  have K2 : K ^ 2 / 2 * (1 + D ^ 2) = 1 := by rw [← W]; exact inv_mul_cancel₀ (by positivity)
  rcases hz with rfl | rfl | rfl <;> simp only [dot] at hm
  · -- `X₂` and `X₀`
    rcases hm with hm | hm
    · exact ⟨m, Or.inl (by
        have : 1 / (K ^ 2 * A 0 ^ 2) = 1 / (K ^ 2 * A 0) * (1 / A 0) := by field_simp
        rw [this]; linarith)⟩
    · exact ⟨m, Or.inr (Or.inr (by
        have : (1 - K ^ 2 / 2) / (K ^ 2 * A 0 ^ 2) = 1 / (K ^ 2 * A 0) * (D * (1 / A 0 * D) * (K ^ 2 / 2)) := by
          have : 1 - K ^ 2 / 2 = D * D * (K ^ 2 / 2) := by linear_combination -K2
          rw [this]; field_simp
        rw [this]; linarith))⟩
  · -- `X₂` and `Y₀`: too short
    exfalso
    have c : 1 / (K ^ 2 * A 0) * (K * A 0 * D) = D / K := by field_simp
    have c' : 1 / (K ^ 2 * A 0) * (D * (K * A 0 * D * D + K * A 0) * (K ^ 2 / 2)) = D / K := by
      rw [← c]; linear_combination 1 / (K ^ 2 * A 0) * (K * A 0 * D) * K2
    rcases hm with hm | hm
    · exact small_pow DK L0 L1 m (by rw [← c]; linarith)
    · exact small_pow DK L0 L1 m (by rw [← c']; linarith)
  · -- `X₂` and `O₁`
    have Hv : H = K ^ 3 * (K ^ 3 * A 0 + 1 / (K ^ 3 * A 0)) := by rw [← eH]; linear_combination -H * dk
    rcases hm with hm | hm
    · exact ⟨m, Or.inr (Or.inl (by
        have : (K ^ 2) ^ 2 + 1 / (K ^ 2 * A 0 ^ 2) = 1 / (K ^ 2 * A 0) * H := by rw [Hv]; field_simp
        rw [this]; linarith))⟩
    · exact ⟨m, Or.inr (Or.inr (by
        have : (1 - K ^ 2 / 2) / (K ^ 2 * A 0 ^ 2) = 1 / (K ^ 2 * A 0) * (D * (H * D + -(K ^ 3 * A 0)) * (K ^ 2 / 2)) := by
          have e : H * D + -(K ^ 3 * A 0) = 1 / (K ^ 3 * A 0) := by linarith
          have e' : 1 / (K ^ 3 * A 0) = D * (1 / A 0) := by field_simp; linarith
          have : 1 - K ^ 2 / 2 = D * D * (K ^ 2 / 2) := by linear_combination -K2
          rw [this, e, e']; field_simp
        rw [this]; linarith))⟩

/-- The table of section 4 for `R₂ = X₂, Y₀, Y₂, O₀`. -/
theorem fail_two (C : Conf x T p a b h h' k k' X Y A g D) (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    (S : Together x T p X Y I O) {K : ℝ} (K0 : 0 < K) (e3 : A 3 = K * A 0) (e2 : A 2 = K ^ 2 * A 0) (e1 : A 1 = K ^ 3 * A 0)
    (dk : D * K ^ 3 = 1) (kk : (K ^ 2) ^ 2 = K ^ 2 + 1) : ∃ m : ℕ,
      (K ^ 2) ^ 2 * A 0 ^ 2 / (K ^ 2 / 2) * (1 - K ^ 2 / 2) ^ m = 1 ∨
      (K ^ 2) ^ 2 * (1 + A 0 ^ 2 / (K ^ 2 / 2)) * (1 - K ^ 2 / 2) ^ m = 1 ∨
      (K ^ 2) ^ 2 * (1 - K ^ 2 / 2) * A 0 ^ 2 / (K ^ 2 / 2) * (1 - K ^ 2 / 2) ^ m = 1 := by
  obtain ⟨-, o0, o1, -, o3, all⟩ := S
  have ln := C.lines
  have ft := C.feet hp
  have D0 := C.D0
  have a0 := C.A0 0
  obtain ⟨-, H, H0, eH, s1⟩ := C.out_slope hp o0
  have g0 := (C.out_slope hp o3).1
  have g2 := (C.out_slope hp o1).1
  rw [show (3 + 1 : ZMod 4) = 0 from rfl] at g0
  rw [show (1 + 1 : ZMod 4) = 2 from rfl] at g2
  have sX2 := C.sX 2; have sY0 := C.sY 0; have sY2 := C.sY 2
  rw [rot0] at s1 sY0; rw [rot2] at sX2 sY2
  rw [g0, e3] at sY0
  rw [g2, e1] at sY2
  rw [e2] at sX2
  simp only [neg_zero] at sX2
  have K1 : 1 < K := by nlinarith [sq_nonneg (K ^ 2 - 1), sq_nonneg (K - 1)]
  have D1 : D < 1 := by nlinarith [pow_lt_pow_left₀ K1 zero_le_one (n := 3) (by norm_num)]
  have DK : D / K < 1 := by rw [div_lt_one K0]; linarith
  have W : (1 + D ^ 2)⁻¹ = K ^ 2 / 2 := by
    have d : D = 1 / K ^ 3 := by field_simp; exact dk
    rw [d]; field_simp; nlinarith
  have dff : dot (D, 1) (D, 1) = 1 + D ^ 2 := by simp only [dot]; ring
  have dee : dot ((1, 0) : ℝ × ℝ) (1, 0) = 1 := by simp [dot]
  have rat : ratio (1, 0) (D, 1) = 1 - K ^ 2 / 2 := by
    unfold ratio; rw [dff, W]; simp only [dot]
    have : (1 + D ^ 2) * (K ^ 2 / 2) = 1 := by rw [← W]; exact mul_inv_cancel₀ (by positivity)
    norm_num; linarith
  have L0 : 0 ≤ 1 - K ^ 2 / 2 := by rw [← rat]; exact ratio_nonneg _ _
  have L1 : 1 - K ^ 2 / 2 ≤ 1 := by nlinarith
  obtain ⟨u, hu, w, hw, y, y', o, o', hd⟩ := roots_four (C.pick hp) hx hT hp hB C.ax (1, 0) (D, 1) (by simp) (by simp) (ln.1 _)
    (by simpa using ln.2.2.1 1) {X 2, Y 0, Y 2, O 0}
    (by
      rintro u (rfl | rfl | rfl | rfl)
      exacts [⟨C.acX _, Or.inr (Or.inl ft.1.2.1)⟩, ⟨C.acY _, Or.inr (Or.inr ft.2.1)⟩, ⟨C.acY _, Or.inr (Or.inr ft.2.2.1)⟩,
        ⟨o0.2.2.2.2.2, Or.inl o0.2.2.2.2.1⟩])
    (fun t ht => by rcases all t ht with e | e | e | e | e <;> rw [e] <;> simp)
  have n2 : 0 < 1 / (K ^ 2 * A 0) := by positivity
  have n3 : 0 < K * A 0 := by positivity
  have n4 : 0 < K * A 0 * D := by positivity
  have n6 : 0 < K ^ 3 * A 0 := by positivity
  have n7 : 0 < K ^ 3 * A 0 * D := by positivity
  have mem : ∀ u ∈ ({X 2, Y 0, Y 2, O 0} : Set V), slope p a b (x u) ∈ ({(K * A 0 * D, K * A 0)} : Set (ℝ × ℝ)) ∨
      slope p a b (x u) ∈ ({(-(1 / (K ^ 2 * A 0)), 0), (-(K ^ 3 * A 0 * D), -(K ^ 3 * A 0)), (-A 0, -H)} : Set (ℝ × ℝ)) := by
    rintro u (rfl | rfl | rfl | rfl)
    · rw [sX2]; simp
    · rw [sY0]; simp
    · rw [sY2]; simp
    · rw [s1]; simp
  obtain ⟨z, rfl, w, hz, y, y', o, o', hd⟩ := opposite (by simp) (by simp) (by simp only [dot]; linarith)
    (P := {(K * A 0 * D, K * A 0)}) (N := {(-(1 / (K ^ 2 * A 0)), 0), (-(K ^ 3 * A 0 * D), -(K ^ 3 * A 0)), (-A 0, -H)})
    (by
      rintro z rfl; simp only [dot]; constructor
      · linarith
      · have := mul_pos n4 D0; linarith)
    (by
      rintro z (rfl | rfl | rfl) <;> simp only [dot] <;> constructor
      · linarith
      · have := mul_pos n2 D0; linarith
      · linarith
      · have := mul_pos n7 D0; linarith
      · linarith
      · have := mul_pos a0 D0; linarith)
    (by rintro z rfl w rfl; simp only [dot]; have := mul_pos n4 n4; have := mul_pos n3 n3; linarith)
    (by
      have q1 := mul_pos n2 n2; have q2 := mul_pos n2 n7; have q3 := mul_pos n2 a0
      have q4 := mul_pos n7 n7; have q5 := mul_pos n6 n6; have q6 := mul_pos n7 a0; have q7 := mul_pos n6 H0
      have q8 := mul_pos H0 H0; have q9 := mul_pos a0 a0
      rintro z (rfl | rfl | rfl) w (rfl | rfl | rfl) <;> simp only [dot] <;> linarith) (mem u hu) (mem w hw) o o' hd
  have sm : ((K * A 0 * D, K * A 0) : ℝ × ℝ) = (K * A 0) • (D, 1) := by simp
  rw [sm] at o
  obtain ⟨m, hm⟩ := on_line' (by simp) (by simp) o o'
  rw [hd, rat, dee] at hm
  have K2 : 1 + D ^ 2 = 1 / (K ^ 2 / 2) := by rw [← W]; simp
  have LW : (1 - K ^ 2 / 2) / (K ^ 2 / 2) = D ^ 2 := by
    rw [sub_div, div_self (by positivity), ← K2]; ring
  rcases hz with rfl | rfl | rfl <;> simp only [dot] at hm
  · -- `Y₀` and `X₂`: too short
    exfalso
    have c : 1 / (K ^ 2 * A 0) * (K * A 0 * D) = D / K := by field_simp
    rcases hm with hm | hm
    · exact small_pow DK L0 L1 m (by rw [← c]; linarith)
    · exact small_pow DK L0 L1 m (by rw [← c]; linarith)
  · -- `Y₀` and `Y₂`
    rcases hm with hm | hm
    · exact ⟨m, Or.inl (by
        have : (K ^ 2) ^ 2 * A 0 ^ 2 / (K ^ 2 / 2) = K * A 0 * (K ^ 3 * A 0 * D * D + K ^ 3 * A 0) := by
          rw [div_eq_mul_one_div, ← K2]; ring
        rw [this]; linarith)⟩
    · exact ⟨m, Or.inr (Or.inr (by
        have : (K ^ 2) ^ 2 * (1 - K ^ 2 / 2) * A 0 ^ 2 / (K ^ 2 / 2) = K * A 0 * (D * (K ^ 3 * A 0 * D)) := by
          have : (K ^ 2) ^ 2 * (1 - K ^ 2 / 2) * A 0 ^ 2 / (K ^ 2 / 2) =
            (K ^ 2) ^ 2 * A 0 ^ 2 * ((1 - K ^ 2 / 2) / (K ^ 2 / 2)) := by ring
          rw [this, LW]; ring
        rw [this]; linarith))⟩
  · -- `Y₀` and `O₀`
    have Hv : H = K ^ 3 * (A 0 + 1 / A 0) := by rw [← eH]; linear_combination -H * dk
    have i0 : A 0 * (1 / A 0) = 1 := by field_simp
    rcases hm with hm | hm
    · exact ⟨m, Or.inr (Or.inl (by
        have : (K ^ 2) ^ 2 * (1 + A 0 ^ 2 / (K ^ 2 / 2)) = K * A 0 * (A 0 * D + H) := by
          rw [div_eq_mul_one_div (A 0 ^ 2), ← K2, Hv]
          linear_combination K * D * A 0 ^ 2 * dk - K ^ 4 * i0
        rw [this]; linarith))⟩
    · exact ⟨m, Or.inr (Or.inr (by
        have : (K ^ 2) ^ 2 * (1 - K ^ 2 / 2) * A 0 ^ 2 / (K ^ 2 / 2) = K * A 0 * (D * A 0) := by
          have : (K ^ 2) ^ 2 * (1 - K ^ 2 / 2) * A 0 ^ 2 / (K ^ 2 / 2) =
            (K ^ 2) ^ 2 * A 0 ^ 2 * ((1 - K ^ 2 / 2) / (K ^ 2 / 2)) := by ring
          rw [this, LW]; linear_combination K * D * A 0 ^ 2 * dk
        rw [this]; linarith))⟩

/-- **Section 4**: the first shape is impossible. -/
theorem not_together (C : Conf x T p a b h h' k k' X Y A g D) (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    (S : Together x T p X Y I O) : False := by
  obtain ⟨K, K0, e3, e2, e1, dk, kk⟩ := C.together_heights hx hT hp hB S
  obtain ⟨m, h1⟩ := C.fail_one hx hT hp hB S K0 e3 e2 e1 dk kk
  obtain ⟨n, h2⟩ := C.fail_two hx hT hp hB S K0 e3 e2 e1 dk kk
  have a0 := C.A0 0
  exact quadratic kk (by positivity) rfl rfl (by positivity) h1 h2

/-! ### Apart -/

/-- The table of section 5 for `R₃ = X₀, Y₃, O₃`. -/
theorem fail_three (C : Conf x T p a b h h' k k' X Y A g D) (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    (S : Apart x T p X Y I O) {K : ℝ} (K0 : 0 < K) (e3 : A 3 = K * A 0) (e2 : A 2 = K ^ 2 * A 0)
    (dk : K ^ 2 - 1 = D * K) {W : ℝ} (hW : W = K ^ 2 / ((K ^ 2) ^ 2 - K ^ 2 + 1)) : ∃ m : ℕ,
      (K ^ 2 + 1 / A 0 ^ 2) / (K ^ 2 - 1) * W ^ m = 1 ∨ (K ^ 2 + W / A 0 ^ 2) / (K ^ 2 - 1) * W ^ m = 1 ∨
      K ^ 2 * (1 + K ^ 2 * A 0 ^ 2 / W) / (K ^ 2 - 1) * W ^ m = 1 ∨ K ^ 2 * (1 + K ^ 2 * A 0 ^ 2) / (K ^ 2 - 1) * W ^ m = 1 := by
  obtain ⟨-, -, -, o2, o3, all⟩ := S
  have ln := C.lines
  have ft := C.feet hp
  have D0 := C.D0
  have a0 := C.A0 0
  obtain ⟨-, H, H0, eH, s3⟩ := C.out_slope hp o3
  have g3 := (C.out_slope hp o2).1
  rw [show (2 + 1 : ZMod 4) = 3 from rfl] at g3
  have sX0 := C.sX 0; have sY3 := C.sY 3
  rw [rot0] at sX0; rw [rot3] at sY3 s3
  rw [g3, e2] at sY3
  rw [e3] at s3 eH
  simp only [neg_neg] at s3
  have d0 : 0 < K ^ 2 - 1 := by rw [dk]; positivity
  have Dv : D = (K ^ 2 - 1) / K := by field_simp; linarith
  have V0 : 0 < (K ^ 2) ^ 2 - K ^ 2 + 1 := by nlinarith
  have WD : (1 + D ^ 2)⁻¹ = W := by rw [hW, Dv]; field_simp; ring
  have WW : 1 / W = 1 + D ^ 2 := by rw [← WD]; simp
  have dff : dot (1, -D) (1, -D) = 1 + D ^ 2 := by simp only [dot]; ring
  have dee : dot ((1, 0) : ℝ × ℝ) (1, 0) = 1 := by simp [dot]
  have rat : ratio (1, 0) (1, -D) = W := by
    unfold ratio; rw [dff, WD]; simp [dot]
  obtain ⟨u, hu, w, hw, y, y', o, o', hd⟩ := roots_four (C.pick_mixed hp) hx hT hp hB C.ax (1, 0) (1, -D) (by simp) (by simp)
    (ln.1 _) (by simpa using ln.2.2.2 (-1)) {X 0, Y 3, O 3}
    (by
      rintro u (rfl | rfl | rfl)
      exacts [⟨C.acX _, Or.inr (Or.inl ft.1.1)⟩, ⟨C.acY _, Or.inr (Or.inr ft.2.2.2.2)⟩, ⟨o3.2.2.2.2.2, Or.inl o3.2.2.2.2.1⟩])
    (fun t ht => by rcases all t ht with e | e | e | e | e <;> rw [e] <;> simp)
  have n1 : 0 < 1 / A 0 := by positivity
  have n2 : 0 < K ^ 2 * A 0 := by positivity
  have n3 : 0 < K * A 0 := by positivity
  have n4 : 0 < K ^ 2 * A 0 * D := by positivity
  have mem : ∀ u ∈ ({X 0, Y 3, O 3} : Set V), slope p a b (x u) ∈ ({(1 / A 0, 0), (K ^ 2 * A 0, -(K ^ 2 * A 0 * D))} : Set (ℝ × ℝ)) ∨
      slope p a b (x u) ∈ ({(-H, K * A 0)} : Set (ℝ × ℝ)) := by
    rintro u (rfl | rfl | rfl)
    · rw [sX0]; simp
    · rw [sY3]; simp
    · rw [s3]; simp
  obtain ⟨z, hz, w, rfl, y, y', o, o', hd⟩ := opposite (by simp) (by simp) (by simp [dot])
    (P := {(1 / A 0, 0), (K ^ 2 * A 0, -(K ^ 2 * A 0 * D))}) (N := {(-H, K * A 0)})
    (by
      rintro z (rfl | rfl) <;> simp only [dot] <;> constructor
      · linarith
      · linarith
      · linarith
      · have := mul_pos n4 D0; linarith)
    (by
      rintro z rfl; simp only [dot]; constructor
      · linarith
      · have := mul_pos n3 D0; linarith)
    (by
      have q1 := mul_pos n1 n1; have q2 := mul_pos n1 n2; have q3 := mul_pos n2 n2; have q4 := mul_pos n4 n4
      rintro z (rfl | rfl) w (rfl | rfl) <;> simp only [dot] <;> linarith)
    (by rintro z rfl w rfl; simp only [dot]; have := mul_pos H0 H0; have := mul_pos n3 n3; linarith) (mem u hu) (mem w hw) o o' hd
  have Hv : H = (K * A 0 + 1 / (K * A 0)) / D := by rw [← eH]; field_simp
  rcases hz with rfl | rfl
  · -- `X₀` and `O₃`
    have sm : ((1 / A 0, 0) : ℝ × ℝ) = (1 / A 0) • (1, 0) := by simp
    rw [sm] at o
    obtain ⟨m, hm⟩ := on_line (by simp) (by simp) o o'
    rw [hd, rat, dff, WD] at hm
    simp only [dot] at hm
    rcases hm with hm | hm
    · exact ⟨m, Or.inl (by
        have : (K ^ 2 + 1 / A 0 ^ 2) / (K ^ 2 - 1) = 1 / A 0 * H := by rw [Hv, Dv]; field_simp
        rw [this]; linarith)⟩
    · exact ⟨m, Or.inr (Or.inl (by
        have : (K ^ 2 + W / A 0 ^ 2) / (K ^ 2 - 1) = 1 / A 0 * ((H + K * A 0 * D) * W) := by
          rw [Hv, hW, Dv]; field_simp; ring
        rw [this]; linarith))⟩
  · -- `Y₃` and `O₃`
    have sm : ((K ^ 2 * A 0, -(K ^ 2 * A 0 * D)) : ℝ × ℝ) = (K ^ 2 * A 0) • (1, -D) := by simp
    rw [sm] at o
    obtain ⟨m, hm⟩ := on_line' (by simp) (by simp) o o'
    rw [hd, rat, dee] at hm
    simp only [dot] at hm
    rcases hm with hm | hm
    · exact ⟨m, Or.inr (Or.inr (Or.inl (by
        have : K ^ 2 * (1 + K ^ 2 * A 0 ^ 2 / W) / (K ^ 2 - 1) = K ^ 2 * A 0 * (H + K * A 0 * D) := by
          rw [Hv, hW, Dv]; field_simp; ring
        rw [this]; linarith)))⟩
    · exact ⟨m, Or.inr (Or.inr (Or.inr (by
        have : K ^ 2 * (1 + K ^ 2 * A 0 ^ 2) / (K ^ 2 - 1) = K ^ 2 * A 0 * H := by rw [Hv, Dv]; field_simp; ring
        rw [this]; linarith)))⟩

/-- The table of section 5 for `R₄ = X₀, X₂, Y₀, I₁`. -/
theorem fail_four (C : Conf x T p a b h h' k k' X Y A g D) (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    (S : Apart x T p X Y I O) {K : ℝ} (K0 : 0 < K) (e3 : A 3 = K * A 0) (e2 : A 2 = K ^ 2 * A 0) (e1 : A 1 = K ^ 2 * D * A 0)
    (dk : K ^ 2 - 1 = D * K) {W L : ℝ} (hW : W = K ^ 2 / ((K ^ 2) ^ 2 - K ^ 2 + 1)) (hL : L = 1 - W) : ∃ n : ℕ,
      1 / (K ^ 2 * A 0 ^ 2) * L ^ n = 1 ∨ ((K ^ 2 - 1) ^ 2 + 1 / (K ^ 2 * A 0 ^ 2)) * L ^ n = 1 ∨
      ((K ^ 2 - 1) ^ 2 + L / (K ^ 2 * A 0 ^ 2)) * L ^ n = 1 ∨
      ((K ^ 2 - 1) / K ^ 2 + K ^ 2 * (K ^ 2 - 1) * A 0 ^ 2 / W) * L ^ n = 1 ∨
      ((K ^ 2 - 1) / K ^ 2 + K ^ 2 * (K ^ 2 - 1) * L * A 0 ^ 2 / W) * L ^ n = 1 := by
  obtain ⟨-, -, i1, -, o3, all⟩ := S
  have ln := C.lines
  have ft := C.feet hp
  have D0 := C.D0
  have a0 := C.A0 0
  obtain ⟨-, s1⟩ := C.inn_slope hp i1
  have g0 := (C.out_slope hp o3).1
  rw [show (3 + 1 : ZMod 4) = 0 from rfl] at g0
  have sX0 := C.sX 0; have sX2 := C.sX 2; have sY0 := C.sY 0
  rw [rot0] at sX0 sY0; rw [rot2] at sX2; rw [rot1] at s1
  rw [g0, e3] at sY0
  rw [e2] at sX2
  rw [e1] at s1
  simp only [neg_zero] at sX2
  have d0 : 0 < K ^ 2 - 1 := by rw [dk]; positivity
  have Dv : D = (K ^ 2 - 1) / K := by field_simp; linarith
  have V0 : 0 < (K ^ 2) ^ 2 - K ^ 2 + 1 := by nlinarith
  have WD : (1 + D ^ 2)⁻¹ = W := by rw [hW, Dv]; field_simp; ring
  have dff : dot (D, 1) (D, 1) = 1 + D ^ 2 := by simp only [dot]; ring
  have dee : dot ((1, 0) : ℝ × ℝ) (1, 0) = 1 := by simp [dot]
  have Lv : L = D * D * W := by rw [hL, hW, Dv]; field_simp; ring
  have rat : ratio (1, 0) (D, 1) = L := by
    unfold ratio; rw [dff, WD, dee, Lv]; simp [dot]
  have L0 : 0 ≤ L := by rw [← rat]; exact ratio_nonneg _ _
  have W0 : 0 < W := by rw [hW]; positivity
  have L1 : L ≤ 1 := by rw [hL]; linarith
  have DK : (K ^ 2 - 1) / K ^ 2 < 1 := by rw [div_lt_one (by positivity)]; linarith
  set M := D * (K ^ 2 * D * A 0 + 1 / (K ^ 2 * D * A 0)) with hM
  have M0 : 0 < M := by positivity
  obtain ⟨u, hu, w, hw, y, y', o, o', hd⟩ := roots_four (C.pick hp) hx hT hp hB C.ax (1, 0) (D, 1) (by simp) (by simp) (ln.1 _)
    (by simpa using ln.2.2.1 1) {X 0, X 2, Y 0, I 1}
    (by
      rintro u (rfl | rfl | rfl | rfl)
      exacts [⟨C.acX _, Or.inr (Or.inl ft.1.1)⟩, ⟨C.acX _, Or.inr (Or.inl ft.1.2.1)⟩, ⟨C.acY _, Or.inr (Or.inr ft.2.1)⟩,
        ⟨i1.2.2.2.2.2, Or.inl i1.2.2.2.2.1⟩])
    (fun t ht => by rcases all t ht with e | e | e | e | e <;> rw [e] <;> simp)
  have n1 : 0 < 1 / A 0 := by positivity
  have n2 : 0 < 1 / (K ^ 2 * A 0) := by positivity
  have n3 : 0 < K * A 0 := by positivity
  have n4 : 0 < K * A 0 * D := by positivity
  have n5 : 0 < K ^ 2 * D * A 0 := by positivity
  have mem : ∀ u ∈ ({X 0, X 2, Y 0, I 1} : Set V), slope p a b (x u) ∈ ({(1 / A 0, 0), (K * A 0 * D, K * A 0)} : Set (ℝ × ℝ)) ∨
      slope p a b (x u) ∈ ({(-(1 / (K ^ 2 * A 0)), 0), (-M, -(K ^ 2 * D * A 0))} : Set (ℝ × ℝ)) := by
    rintro u (rfl | rfl | rfl | rfl)
    · rw [sX0]; simp
    · rw [sX2]; simp
    · rw [sY0]; simp
    · rw [s1]; simp
  obtain ⟨z, hz, w, hw', y, y', o, o', hd⟩ := opposite (by simp) (by simp) (by simp only [dot]; linarith)
    (P := {(1 / A 0, 0), (K * A 0 * D, K * A 0)}) (N := {(-(1 / (K ^ 2 * A 0)), 0), (-M, -(K ^ 2 * D * A 0))})
    (by
      rintro z (rfl | rfl) <;> simp only [dot] <;> constructor
      · linarith
      · have := mul_pos n1 D0; linarith
      · linarith
      · have := mul_pos n4 D0; linarith)
    (by
      rintro z (rfl | rfl) <;> simp only [dot] <;> constructor
      · linarith
      · have := mul_pos n2 D0; linarith
      · linarith
      · have := mul_pos M0 D0; linarith)
    (by
      have q1 := mul_pos n1 n1; have q2 := mul_pos n1 n4; have q3 := mul_pos n4 n4; have q4 := mul_pos n3 n3
      rintro z (rfl | rfl) w (rfl | rfl) <;> simp only [dot] <;> linarith)
    (by
      have q1 := mul_pos n2 n2; have q2 := mul_pos n2 M0; have q3 := mul_pos M0 M0; have q4 := mul_pos n5 n5
      rintro z (rfl | rfl) w (rfl | rfl) <;> simp only [dot] <;> linarith) (mem u hu) (mem w hw) o o' hd
  rcases hz with rfl | rfl
  · have sm : ((1 / A 0, 0) : ℝ × ℝ) = (1 / A 0) • (1, 0) := by simp
    rw [sm] at o
    obtain ⟨m, hm⟩ := on_line (by simp) (by simp) o o'
    rw [hd, rat, dff, WD] at hm
    have q : 1 / (K ^ 2 * A 0 ^ 2) = 1 / A 0 * (1 / (K ^ 2 * A 0)) := by field_simp
    rcases hw' with rfl | rfl <;> simp only [dot] at hm <;> rcases hm with hm | hm
    · exact ⟨m, Or.inl (by rw [q]; linarith)⟩
    · exact ⟨m + 1, Or.inl (by
        have e : L ^ (m + 1) = L ^ m * (D * D * W) := by rw [← Lv, pow_succ]
        rw [q, e]; linarith)⟩
    · exact ⟨m, Or.inr (Or.inl (by
        have : (K ^ 2 - 1) ^ 2 + 1 / (K ^ 2 * A 0 ^ 2) = 1 / A 0 * M := by rw [hM, Dv]; field_simp
        rw [this]; linarith))⟩
    · exact ⟨m, Or.inr (Or.inr (Or.inl (by
        have : (K ^ 2 - 1) ^ 2 + L / (K ^ 2 * A 0 ^ 2) = 1 / A 0 * (D * (M * D + K ^ 2 * D * A 0) * W) := by
          rw [hL, hW, hM, Dv]; field_simp; ring
        rw [this]; linarith)))⟩
  · have sm : ((K * A 0 * D, K * A 0) : ℝ × ℝ) = (K * A 0) • (D, 1) := by simp
    rw [sm] at o
    obtain ⟨m, hm⟩ := on_line' (by simp) (by simp) o o'
    rw [hd, rat, dee] at hm
    have c : (K ^ 2 - 1) / K ^ 2 = K * A 0 * (D * (1 / (K ^ 2 * A 0))) := by rw [Dv]; field_simp
    rcases hw' with rfl | rfl <;> simp only [dot] at hm <;> rcases hm with hm | hm
    · exact absurd (by rw [c]; linarith) (small_pow DK L0 L1 m)
    · exact absurd (by rw [c]; linarith) (small_pow DK L0 L1 m)
    · exact ⟨m, Or.inr (Or.inr (Or.inr (Or.inl (by
        have : (K ^ 2 - 1) / K ^ 2 + K ^ 2 * (K ^ 2 - 1) * A 0 ^ 2 / W = K * A 0 * (M * D + K ^ 2 * D * A 0) := by
          rw [hW, hM, Dv]; field_simp; ring
        rw [this]; linarith))))⟩
    · exact ⟨m, Or.inr (Or.inr (Or.inr (Or.inr (by
        have : (K ^ 2 - 1) / K ^ 2 + K ^ 2 * (K ^ 2 - 1) * L * A 0 ^ 2 / W = K * A 0 * (D * M) := by
          rw [hL, hW, hM, Dv]; field_simp; ring
        rw [this]; linarith))))⟩

/-- **Sections 5 and 6**: the second shape is impossible. -/
theorem not_apart (C : Conf x T p a b h h' k k' X Y A g D) (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    (S : Apart x T p X Y I O) : False := by
  obtain ⟨K, K0, e3, e2, e1, dk, kk⟩ := C.apart_heights hx hT hp hB S
  obtain ⟨m, h1⟩ := C.fail_three hx hT hp hB S K0 e3 e2 dk rfl
  obtain ⟨n, h2⟩ := C.fail_four hx hT hp hB S K0 e3 e2 e1 dk rfl rfl
  have a0 := C.A0 0
  exact cubic kk rfl rfl (by positivity) h1 h2

end Conf

end FifthNeighbour
