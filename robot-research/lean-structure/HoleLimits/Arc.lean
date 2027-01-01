import HoleLimits.Coord

/-!
# The directions that erase a ray lie on an arc of length `ell` (062d §1)
-/

open Finset
namespace HoleLimits

/-- Dot product. -/
def ds (a b : Fin 3 → ℝ) : ℝ := ∑ i, a i * b i

/-- No two absolute coordinates equal, none zero. -/
def Gen (c : Fin 3 → ℝ) : Prop := (∀ i, c i ≠ 0) ∧ ∀ i j, i ≠ j → |c i| ≠ |c j|

theorem mx_ge (c : Fin 3 → ℝ) (i : Fin 3) : |c i| ≤ mx c := by
  unfold mx; fin_cases i <;> simp
theorem mx_eq {c : Fin 3 → ℝ} {j : Fin 3} (h : ∀ i, |c i| ≤ |c j|) : mx c = |c j| :=
  le_antisymm (by unfold mx; exact max_le (h 0) (max_le (h 1) (h 2))) (mx_ge c j)
theorem lo_eq {c : Fin 3 → ℝ} {j : Fin 3} (h : ∀ i, |c j| ≤ |c i|) : lo c = |c j| := by
  refine le_antisymm ?_ (by unfold lo; exact le_min (h 0) (le_min (h 1) (h 2)))
  unfold lo; fin_cases j <;> simp
theorem nn_eq (c : Fin 3 → ℝ) : nn c = ∑ i, |c i| := by simp [nn, Fin.sum_univ_three]

theorem ellpq_nonneg (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (h1 : q ≤ 1) (hp1 : p ≤ 1) :
    0 ≤ ellpq p q := by
  unfold ellpq; simp only; split_ifs with h
  · rw [← Real.arctan_zero]
    refine Real.arctan_mono (div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) ?_)
    have h0 : 0 ≤ (1 - q) / p := div_nonneg (by linarith) hp.le
    set u₀ := (1 - q) / p
    set u₁ := min 1 ((q * (p + q) - 1) / (q - p))
    have h2 : u₁ ≤ 1 := min_le_left _ _
    have h3 : 0 ≤ u₁ := h0.trans h
    have : p * u₁ ≤ 1 := by nlinarith
    have : 0 ≤ q * (1 + u₁ * u₀) := by positivity
    linarith
  · exact le_rfl

theorem alg {N q R W S y w g d : ℝ} (hN : N ≠ 0) (hq : q ≠ 0) (hR : R ≠ 0) (hW : W ≠ 0)
    (hS : S ≠ 0) : y * (N / (q * W)) * S * (1 / S * (w / W) + d * R / N / S * (g / (R * W))) =
      y * ((N * w + d * g) / (q * W ^ 2)) := by field_simp

set_option maxHeartbeats 2000000 in
/-- The ray `(p, q, 1)`. -/
theorem arc_sorted {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1) :
    ∃ F G : Fin 3 → ℝ, ds F F = 1 ∧ ds G G = 1 ∧ ds F G = 0 ∧ ds ![p, q, 1] F = 0 ∧
      ds ![p, q, 1] G = 0 ∧ ∀ y, ds ![p, q, 1] y = 0 → Beats y ![p, q, 1] →
        ∃ ψ, 0 ≤ ψ ∧ ψ ≤ ellpq p q ∧ ∃ r : ℝ, ∀ i, y i = r * (Real.cos ψ * F i + Real.sin ψ * G i) := by
  have hq0 : 0 < q := hp.trans hpq
  set u₀ := (1 - q) / p with hu0
  have e0 : p * u₀ = 1 - q := by rw [hu0]; field_simp
  have u0p : 0 < u₀ := div_pos (by linarith) hp
  set R := √(1 + p ^ 2 + q ^ 2) with hR
  have R2 : R ^ 2 = 1 + p ^ 2 + q ^ 2 := Real.sq_sqrt (by positivity)
  have Rp : 0 < R := Real.sqrt_pos.2 (by positivity)
  set W := √(u₀ ^ 2 + 2) with hW
  have W2 : W ^ 2 = u₀ ^ 2 + 2 := Real.sq_sqrt (by positivity)
  have Wp : 0 < W := Real.sqrt_pos.2 (by positivity)
  let w : Fin 3 → ℝ := ![-u₀, -1, 1]
  let g : Fin 3 → ℝ := ![-(q + 1), u₀ + p, p - q * u₀]
  have gg : (q + 1) ^ 2 + (u₀ + p) ^ 2 + (p - q * u₀) ^ 2 = R ^ 2 * W ^ 2 := by
    rw [R2, W2]; linear_combination (-(p * u₀ - (1 - q))) * e0
  refine ⟨fun i => w i / W, fun i => g i / (R * W), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ds, Fin.sum_univ_three, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp; rw [W2]; ring
  · simp only [ds, Fin.sum_univ_three, g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp; linarith [gg]
  · simp only [ds, Fin.sum_univ_three, w, g, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp; ring
  · simp only [ds, Fin.sum_univ_three, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp; linarith
  · simp only [ds, Fin.sum_univ_three, g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp; linear_combination (0 : ℝ) * e0
  · intro y hy hb
    have mx1 : mx ![p, q, 1] = 1 := by
      have := mx_eq (c := ![p, q, 1]) (j := 2) (fun i => by
        fin_cases i
        · simpa [abs_of_pos hp] using (hpq.trans hq).le
        · simpa [abs_of_pos hq0] using hq.le
        · simp)
      simpa using this
    have nn1 : nn ![p, q, 1] = p + q + 1 := by
      simp [nn, abs_of_pos hp, abs_of_pos hq0]
    obtain ⟨⟨i, hi, hyi⟩, hs⟩ := hb
    rw [mx1, nn1, mul_one] at hs
    rw [mx1] at hi
    have hi2 : i = 2 := by
      fin_cases i
      · simp [abs_of_pos hp] at hi; linarith
      · simp [abs_of_pos hq0] at hi; linarith
      · rfl
    subst hi2
    rw [← hyi] at hs
    have y0 : |y 0| ≤ |y 2| := by rw [hyi]; exact mx_ge y 0
    have y1 : |y 1| ≤ |y 2| := by rw [hyi]; exact mx_ge y 1
    simp only [ds, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at hy
    by_cases hz : y 2 = 0
    · rw [hz, abs_zero] at y0 y1
      have a0 := abs_nonpos_iff.1 y0
      have a1 := abs_nonpos_iff.1 y1
      refine ⟨0, le_rfl, ellpq_nonneg p q hp hq0 hq.le (hpq.trans hq).le, 0, fun i => ?_⟩
      fin_cases i <;> simp [a0, a1, hz]
    · have ya : 0 < |y 2| := abs_pos.2 hz
      obtain ⟨u, hu⟩ : ∃ u, y 0 = -(u * y 2) := ⟨-(y 0 / y 2), by field_simp⟩
      obtain ⟨v, hv⟩ : ∃ v, y 1 = -(v * y 2) := ⟨-(y 1 / y 2), by field_simp⟩
      have huv : p * u + q * v = 1 := by
        rw [hu, hv] at hy
        have : (1 - (p * u + q * v)) * y 2 = 0 := by linarith
        linarith [(mul_eq_zero.1 this).resolve_right hz]
      rw [hu, abs_neg, abs_mul] at y0
      rw [hv, abs_neg, abs_mul] at y1
      have u1 : |u| ≤ 1 := le_of_mul_le_mul_right (by linarith) ya
      have v1 : |v| ≤ 1 := le_of_mul_le_mul_right (by linarith) ya
      have hs' : |u| + |v| ≤ p + q := by
        unfold nn at hs
        rw [hu, hv, abs_neg, abs_neg, abs_mul, abs_mul] at hs
        refine le_of_mul_le_mul_right ?_ ya
        linarith
      have u2 := abs_le.1 u1
      have v2 := abs_le.1 v1
      have v0 : 0 < v := by nlinarith
      have uge : u₀ ≤ u := by
        rw [hu0, div_le_iff₀ hp]; nlinarith
      have up : 0 < u := u0p.trans_le uge
      rw [abs_of_pos up, abs_of_pos v0] at hs'
      have ust : u ≤ (q * (p + q) - 1) / (q - p) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith
      have hle : u ≤ min 1 ((q * (p + q) - 1) / (q - p)) := le_min u2.2 ust
      set u₁ := min 1 ((q * (p + q) - 1) / (q - p)) with hu1
      have u1le : u₁ ≤ 1 := min_le_left _ _
      have hqv : q * v = 1 - p * u := by linarith
      -- the tangent increases
      have den : ∀ t, 0 < t → t ≤ 1 → 0 < q * (1 + t * u₀) + 1 - p * t := by
        intro t h0 h1
        have : p * t < 1 := by nlinarith
        have : 0 < q * (1 + t * u₀) := by positivity
        linarith
      have d1 := den u up u2.2
      have d2 := den u₁ (up.trans_le hle) u1le
      set m := (u - u₀) * R / (q * (1 + u * u₀) + 1 - p * u) with hm
      have m0 : 0 ≤ m := div_nonneg (mul_nonneg (by linarith) Rp.le) d1.le
      have hmono : m ≤ (u₁ - u₀) * R / (q * (1 + u₁ * u₀) + 1 - p * u₁) := by
        rw [hm, div_le_div_iff₀ d1 d2]
        have : 0 ≤ (u₁ - u) * (2 * q + q * u₀ ^ 2) * R := by
          have : 0 ≤ u₁ - u := sub_nonneg.2 hle
          positivity
        have key : (u₁ - u₀) * (q * (1 + u * u₀) + 1 - p * u) -
            (u - u₀) * (q * (1 + u₁ * u₀) + 1 - p * u₁) = (u₁ - u) * (2 * q + q * u₀ ^ 2) := by
          linear_combination (u - u₁) * e0
        have key2 := congrArg (fun z => z * R) key
        generalize q * (1 + u * u₀) + 1 - p * u = A at key2 ⊢
        generalize q * (1 + u₁ * u₀) + 1 - p * u₁ = B at key2 ⊢
        rw [← sub_nonneg]
        have e3 : (u₁ - u₀) * R * A - (u - u₀) * R * B =
            ((u₁ - u₀) * A - (u - u₀) * B) * R := by ring
        rw [e3, key2]; exact this
      have hell : ellpq p q = Real.arctan ((u₁ - u₀) * R / (q * (1 + u₁ * u₀) + 1 - p * u₁)) := by
        unfold ellpq; simp only; rw [if_pos (uge.trans hle)]
      refine ⟨Real.arctan m, ?_, ?_, y 2 * ((q * (1 + u * u₀) + 1 - p * u) / (q * W)) *
        √(1 + m ^ 2), ?_⟩
      · rw [← Real.arctan_zero]; exact Real.arctan_mono m0
      · rw [hell]; exact Real.arctan_mono hmono
      · have sq : 0 < √(1 + m ^ 2) := Real.sqrt_pos.2 (by positivity)
        intro i
        rw [Real.cos_arctan, Real.sin_arctan]
        have e1 : y 2 * ((q * (1 + u * u₀) + 1 - p * u) / (q * W)) * √(1 + m ^ 2) *
            (1 / √(1 + m ^ 2) * (w i / W) + m / √(1 + m ^ 2) * (g i / (R * W))) =
            y 2 * (((q * (1 + u * u₀) + 1 - p * u) * w i + (u - u₀) * g i) / (q * W ^ 2)) := by
          rw [hm]; exact alg d1.ne' hq0.ne' Rp.ne' Wp.ne' sq.ne'
        rw [e1, W2]
        have hWp : 0 < u₀ ^ 2 + 2 := by positivity
        have e2 : ∀ a b : ℝ, b = a * (q * (u₀ ^ 2 + 2)) → a = b / (q * (u₀ ^ 2 + 2)) := by
          intro a b h; rw [h]; field_simp
        have f0 : -u = ((q * (1 + u * u₀) + 1 - p * u) * w 0 + (u - u₀) * g 0) /
            (q * (u₀ ^ 2 + 2)) := by
          apply e2; simp only [w, g, Matrix.cons_val_zero]; linear_combination u * e0
        have f1 : -v = ((q * (1 + u * u₀) + 1 - p * u) * w 1 + (u - u₀) * g 1) /
            (q * (u₀ ^ 2 + 2)) := by
          apply e2; simp only [w, g, Matrix.cons_val_one, Matrix.cons_val_zero]
          linear_combination (u₀ ^ 2 + 2) * hqv - (u * u₀ + 1) * e0
        have f2 : 1 = ((q * (1 + u * u₀) + 1 - p * u) * w 2 + (u - u₀) * g 2) /
            (q * (u₀ ^ 2 + 2)) := by
          apply e2; simp only [w, g, Matrix.cons_val]; linear_combination (-1 : ℝ) * e0
        fin_cases i
        · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; rw [← f0, hu]; ring
        · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; rw [← f1, hv]; ring
        · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; rw [← f2]; ring

theorem ex_mx (c : Fin 3 → ℝ) : ∃ j, mx c = |c j| := by
  obtain ⟨j, -, h⟩ := (univ : Finset (Fin 3)).exists_max_image (fun i => |c i|) univ_nonempty
  exact ⟨j, mx_eq fun i => h i (mem_univ i)⟩

theorem mx_perm {a b : Fin 3 → ℝ} (σ : Equiv.Perm (Fin 3)) {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ i, |a (σ i)| = k * |b i|) : mx a = k * mx b := by
  obtain ⟨j, hj⟩ := ex_mx b
  rw [hj, ← h]
  refine mx_eq fun i => ?_
  have := h (σ.symm i)
  rw [Equiv.apply_symm_apply] at this
  rw [this, h, ← hj]; exact mul_le_mul_of_nonneg_left (mx_ge b _) hk

theorem nn_perm {a b : Fin 3 → ℝ} (σ : Equiv.Perm (Fin 3)) {k : ℝ}
    (h : ∀ i, |a (σ i)| = k * |b i|) : nn a = k * nn b := by
  rw [nn_eq, nn_eq, mul_sum, ← Equiv.sum_comp σ]; exact sum_congr rfl fun i _ => h i

theorem sort3 {c : Fin 3 → ℝ} (h : Gen c) : ∃ σ : Equiv.Perm (Fin 3),
    |c (σ 0)| < |c (σ 1)| ∧ |c (σ 1)| < |c (σ 2)| := by
  have key : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j ∧ σ 2 = k := by
    decide
  have mk : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → |c i| < |c j| → |c j| < |c k| →
      ∃ σ : Equiv.Perm (Fin 3), |c (σ 0)| < |c (σ 1)| ∧ |c (σ 1)| < |c (σ 2)| := by
    intro i j k h1 h2 h3 h4 h5
    obtain ⟨σ, rfl, rfl, rfl⟩ := key i j k h1 h2 h3
    exact ⟨σ, h4, h5⟩
  have a := h.2 0 1 (by decide)
  have b := h.2 0 2 (by decide)
  have d := h.2 1 2 (by decide)
  rcases lt_or_gt_of_ne a with a | a <;> rcases lt_or_gt_of_ne b with b | b <;>
    rcases lt_or_gt_of_ne d with d | d
  · exact mk 0 1 2 (by decide) (by decide) (by decide) a d
  · exact mk 0 2 1 (by decide) (by decide) (by decide) b d
  · linarith
  · exact mk 2 0 1 (by decide) (by decide) (by decide) b a
  · exact mk 1 0 2 (by decide) (by decide) (by decide) a b
  · linarith
  · exact mk 1 2 0 (by decide) (by decide) (by decide) d b
  · exact mk 2 1 0 (by decide) (by decide) (by decide) d a

/-- **The erasing directions of any ray in general position** lie on an arc of length `ell`. -/
theorem arc {c : Fin 3 → ℝ} (h : Gen c) : ∃ F G : Fin 3 → ℝ, ds F F = 1 ∧ ds G G = 1 ∧
    ds F G = 0 ∧ ds c F = 0 ∧ ds c G = 0 ∧ ∀ y, ds c y = 0 → Beats y c →
      ∃ ψ, 0 ≤ ψ ∧ ψ ≤ ell c ∧ ∃ r : ℝ, ∀ i, y i = r * (Real.cos ψ * F i + Real.sin ψ * G i) := by
  obtain ⟨σ, h1, h2⟩ := sort3 h
  have h0 : 0 < |c (σ 0)| := abs_pos.2 (h.1 _)
  set p := |c (σ 0)| / |c (σ 2)| with hp
  set q := |c (σ 1)| / |c (σ 2)| with hq
  have hi : 0 < |c (σ 2)| := h0.trans (h1.trans h2)
  have p0 : 0 < p := div_pos h0 hi
  have pq : p < q := (div_lt_div_iff_of_pos_right hi).2 h1
  have q1 : q < 1 := (div_lt_one hi).2 h2
  have q0 := p0.trans pq
  have hc : ∀ i, |c (σ i)| = |c (σ 2)| * |![p, q, 1] i| := by
    intro i; fin_cases i
    · show |c (σ 0)| = |c (σ 2)| * |p|
      rw [abs_of_pos p0, hp]; field_simp
    · show |c (σ 1)| = |c (σ 2)| * |q|
      rw [abs_of_pos q0, hq]; field_simp
    · simp
  have hpos : ∀ i, 0 < ![p, q, 1] i := by
    intro i; fin_cases i
    · exact p0
    · exact q0
    · exact one_pos
  have hl : ell c = ellpq p q := by
    have hall : ∀ i, |c (σ 0)| ≤ |c i| ∧ |c i| ≤ |c (σ 2)| := by
      intro i
      obtain ⟨j, rfl⟩ := σ.surjective i
      fin_cases j
      · exact ⟨le_rfl, (h1.trans h2).le⟩
      · exact ⟨h1.le, h2.le⟩
      · exact ⟨(h1.trans h2).le, le_rfl⟩
    have e1 := mx_eq fun i => (hall i).2
    have e2 := lo_eq fun i => (hall i).1
    have e3 : nn c = |c (σ 0)| + |c (σ 1)| + |c (σ 2)| := by
      rw [nn_eq, ← Equiv.sum_comp σ, Fin.sum_univ_three]
    unfold ell; rw [e1, e2, e3]; congr 2; ring
  obtain ⟨F, G, f1, f2, f3, f4, f5, f6⟩ := arc_sorted p0 pq q1
  -- signs
  let s : Fin 3 → ℝ := fun i => SignType.sign (c (σ i))
  have ss : ∀ i, s i * s i = 1 := by
    intro i; rcases lt_or_gt_of_ne (h.1 (σ i)) with h | h
    · simp [s, sign_neg h]
    · simp [s, sign_pos h]
  have sc : ∀ i, c (σ i) = s i * (|c (σ 2)| * ![p, q, 1] i) := by
    intro i
    rw [← abs_of_pos (hpos i), ← hc]; exact (sign_mul_abs _).symm
  let P : (Fin 3 → ℝ) → Fin 3 → ℝ := fun F j => s (σ.symm j) * F (σ.symm j)
  have hP : ∀ F i, P F (σ i) = s i * F i := by intro F i; simp [P]
  have dP : ∀ a b, ds (P a) (P b) = ds a b := by
    intro a b
    unfold ds; rw [← Equiv.sum_comp σ]
    refine sum_congr rfl fun i _ => ?_
    rw [hP, hP]; linear_combination (a i * b i) * ss i
  have dc : ∀ b, ds c (P b) = |c (σ 2)| * ds ![p, q, 1] b := by
    intro b
    unfold ds; rw [← Equiv.sum_comp σ, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hP, sc]; linear_combination (|c (σ 2)| * ![p, q, 1] i * b i) * ss i
  refine ⟨P F, P G, by rw [dP, f1], by rw [dP, f2], by rw [dP, f3], by rw [dc, f4, mul_zero],
    by rw [dc, f5, mul_zero], fun y hy hb => ?_⟩
  let y' : Fin 3 → ℝ := fun i => s i * y (σ i)
  have hy' : y = P y' := by
    ext j; obtain ⟨i, rfl⟩ := σ.surjective j
    rw [hP]; simp only [y']; linear_combination (-y (σ i)) * ss i
  have as : ∀ i, |s i| = 1 := fun i => by
    have := ss i
    rw [← abs_mul_abs_self] at this
    nlinarith [abs_nonneg (s i)]
  have hya : ∀ i, |y (σ i)| = 1 * |y' i| := by
    intro i; simp only [y', abs_mul, as, one_mul]
  have hd : ds ![p, q, 1] y' = 0 := by
    rw [hy', dc] at hy; exact (mul_eq_zero.1 hy).resolve_left hi.ne'
  have hb' : Beats y' ![p, q, 1] := by
    obtain ⟨⟨i, hi1, hi2⟩, hn⟩ := hb
    obtain ⟨j, rfl⟩ := σ.surjective i
    rw [mx_perm σ hi.le hc] at hi1 hn
    rw [nn_perm σ hc] at hn
    rw [mx_perm σ zero_le_one hya] at hi2 hn
    rw [nn_perm σ hya] at hn
    rw [hc] at hi1
    rw [hya] at hi2
    refine ⟨⟨j, mul_left_cancel₀ hi.ne' hi1, by linarith⟩, ?_⟩
    refine le_of_mul_le_mul_left ?_ hi
    linarith
  obtain ⟨ψ, g1, g2, r, g3⟩ := f6 y' hd hb'
  refine ⟨ψ, g1, by rw [hl]; exact g2, r, fun j => ?_⟩
  obtain ⟨i, rfl⟩ := σ.surjective j
  rw [hy', hP, hP, hP, g3]; ring

end HoleLimits
