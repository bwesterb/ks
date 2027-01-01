import SeventeenPairs.Core

/-! # From forced leaves to directed paths (091r section 1, 091t section 1) -/

open Real
open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles MissedAngles StarsAndBases
open HorizontalCentres

namespace SeventeenPairs

variable {X E₁ E₂ : E} {J : Type} {L : J → Bool → E}

/-- The pair context `j` has a leaf with slope of length `r` at the angle `φ` (in the frame `E₁, E₂` of the horizontal plane). -/
def Leaf (X E₁ E₂ : E) (L : J → Bool → E) (j : J) (φ r : ℝ) : Prop := 0 < r ∧ ∃ b, ∃ c : ℝ, c ≠ 0 ∧ L j b = c • (X + r • dir E₁ E₂ φ)

section
variable (F : IsFrame X E₁ E₂)
include F

theorem X_dir (φ : ℝ) : ⟪X, dir E₁ E₂ φ⟫_ℝ = 0 := by
  obtain ⟨-, -, -, o1, o2, -⟩ := F
  unfold dir; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, o1, o2]; ring

theorem dd (φ ψ : ℝ) : ⟪dir E₁ E₂ φ, dir E₁ E₂ ψ⟫_ℝ = cos (φ - ψ) := dir_inner F.2.1 F.2.2.1 F.2.2.2.2.2 φ ψ

theorem ray_inner (r s φ ψ : ℝ) : ⟪X + r • dir E₁ E₂ φ, X + s • dir E₁ E₂ ψ⟫_ℝ = 1 + r * s * cos (φ - ψ) := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_self_one F.1, X_dir F, sy (X_dir F _), dd F]; ring

/-- The line of a context: a unit vector `W` with both leaves in the plane of `X` and `W`. -/
theorem on_line {W : E} {j : J} (nW : ‖W‖ = 1) (XW : ⟪X, W⟫_ℝ = 0) (P : ∀ b, L j b = ⟪X, L j b⟫_ℝ • X + ⟪W, L j b⟫_ℝ • W) {φ r c : ℝ} {b : Bool} (r0 : 0 < r) (c0 : c ≠ 0)
    (e : L j b = c • (X + r • dir E₁ E₂ φ)) : ∃ κ : ℝ, κ * κ = 1 ∧ W = κ • dir E₁ E₂ φ := by
  have XX := inner_self_one F.1
  have h := P b
  have hX : ⟪X, L j b⟫_ℝ = c := by rw [e, real_inner_smul_right, inner_add_right, real_inner_smul_right, XX, X_dir F]; ring
  have hW : ⟪W, L j b⟫_ℝ = c * r * ⟪W, dir E₁ E₂ φ⟫_ℝ := by rw [e, real_inner_smul_right, inner_add_right, real_inner_smul_right, sy XW]; ring
  rw [hX, hW, e, smul_add, smul_smul] at h
  have h := add_left_cancel h
  rw [mul_smul, mul_smul (c * r)] at h
  have cr0 : c * r ≠ 0 := mul_ne_zero c0 r0.ne'
  rw [← mul_smul, ← mul_smul] at h
  have h1 : dir E₁ E₂ φ = ⟪W, dir E₁ E₂ φ⟫_ℝ • W := by
    have := congrArg (fun v => (c * r)⁻¹ • v) h
    simp only [smul_smul] at this
    rw [inv_mul_cancel₀ cr0, one_smul, ← mul_assoc, inv_mul_cancel₀ cr0, one_mul] at this; exact this
  generalize ⟪W, dir E₁ E₂ φ⟫_ℝ = κ at h1
  have n : κ * κ = 1 := by
    have := dd F φ φ
    rw [sub_self, cos_zero, h1, real_inner_smul_left, real_inner_smul_right, inner_self_one nW] at this; linarith
  exact ⟨κ, n, by rw [h1, smul_smul, n, one_smul]⟩

/-- **The relation between two leaves of one context.** -/
theorem leaf_rel (C : Contexts X L) {W : J → E} (nW : ∀ j, ‖W j‖ = 1) (XW : ∀ j, ⟪X, W j⟫_ℝ = 0) (P : ∀ j b, L j b = ⟪X, L j b⟫_ℝ • X + ⟪W j, L j b⟫_ℝ • W j)
    (j : J) (φ r φ' r' : ℝ) (h : Leaf X E₁ E₂ L j φ r) (h' : Leaf X E₁ E₂ L j φ' r') : ∃ n : ℤ, φ - φ' = n * π ∧ (Even n → r = r') ∧ (¬Even n → r * r' = 1) := by
  obtain ⟨r0, b, c, c0, e⟩ := h
  obtain ⟨r0', b', c', c0', e'⟩ := h'
  obtain ⟨κ, k1, w⟩ := on_line F (nW j) (XW j) (P j) r0 c0 e
  obtain ⟨κ', k1', w'⟩ := on_line F (nW j) (XW j) (P j) r0' c0' e'
  have co : cos (φ - φ') ^ 2 = 1 := by
    have h := dd F φ φ'
    have W1 := inner_self_one (nW j)
    nth_rw 1 [w] at W1
    rw [w', real_inner_smul_left, real_inner_smul_right, h] at W1
    have : (κ * κ) * (κ' * κ') * cos (φ - φ') ^ 2 = 1 := by linear_combination (κ * (κ' * cos (φ - φ')) + 1) * W1
    rw [k1, k1'] at this; linarith
  have si : sin (φ - φ') = 0 := by have := sin_sq_add_cos_sq (φ - φ'); rw [co] at this; exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 si
  refine ⟨n, hn.symm, ?_⟩
  have cn : cos (φ - φ') = (-1) ^ n := by rw [← hn, cos_int_mul_pi]
  have rr := mul_pos r0 r0'
  by_cases bb : b' = b
  · subst bb
    have cc : c = c' := by
      have := congrArg (fun v => ⟪X, v⟫_ℝ) (e.symm.trans e')
      simp only [real_inner_smul_right, inner_add_right, inner_self_one F.1, X_dir F] at this; linarith
    subst cc
    have h := smul_right_injective E c0 (e.symm.trans e')
    have h := congrArg (fun v => ⟪v, dir E₁ E₂ φ'⟫_ℝ) (add_left_cancel h)
    simp only [real_inner_smul_left, dd F, sub_self, cos_zero, cn] at h
    constructor
    · intro ev; rw [ev.neg_one_zpow] at h; linarith
    · intro od; rw [(Int.not_even_iff_odd.1 od).neg_one_zpow] at h; linarith
  · have bb : b' = !b := (by decide : ∀ b b' : Bool, b' ≠ b → b' = !b) b b' bb
    subst bb
    have o := C.orth j b
    rw [e, e', real_inner_smul_left, real_inner_smul_right, ray_inner F, cn] at o
    have o := (mul_eq_zero.1 ((mul_eq_zero.1 o).resolve_left c0)).resolve_left c0'
    constructor
    · intro ev; rw [ev.neg_one_zpow] at o; linarith
    · intro od; rw [(Int.not_even_iff_odd.1 od).neg_one_zpow] at o; linarith

theorem dir_odd (φ : ℝ) {p : ℤ} (hp : Odd p) : dir E₁ E₂ (φ - p * π) = -dir E₁ E₂ φ := by
  have s : sin (φ - p * π) = -sin φ := by rw [sin_sub_int_mul_pi, hp.neg_one_zpow]; ring
  have c : cos (φ - p * π) = -cos φ := by rw [cos_sub_int_mul_pi, hp.neg_one_zpow]; ring
  unfold dir; rw [s, c, neg_smul, neg_smul, neg_add]

/-- The partner of a leaf is a leaf. -/
theorem Leaf.partner (C : Contexts X L) {W : J → E} (nW : ∀ j, ‖W j‖ = 1) (XW : ∀ j, ⟪X, W j⟫_ℝ = 0) (P : ∀ j b, L j b = ⟪X, L j b⟫_ℝ • X + ⟪W j, L j b⟫_ℝ • W j)
    {j : J} {φ r : ℝ} (h : Leaf X E₁ E₂ L j φ r) {p : ℤ} (hp : Odd p) : Leaf X E₁ E₂ L j (φ - p * π) (1 / r) := by
  obtain ⟨r0, b, c, c0, e⟩ := h
  obtain ⟨κ, k1, w⟩ := on_line F (nW j) (XW j) (P j) r0 c0 e
  refine ⟨by positivity, !b, ⟪X, L j (!b)⟫_ℝ, C.active j _, ?_⟩
  have h := P j (!b)
  have o := C.orth j b
  rw [h, e, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left, real_inner_smul_left, inner_add_left, inner_add_left, inner_self_one F.1, real_inner_smul_left, real_inner_smul_left,
    sy (X_dir F φ)] at o
  rw [dir_odd F φ hp]
  nth_rw 1 [h]
  rw [smul_add]; congr 1
  have dW : ⟪dir E₁ E₂ φ, W j⟫_ℝ = κ := by rw [w, real_inner_smul_right, dd F, sub_self, cos_zero, mul_one]
  rw [dW, XW j] at o
  generalize ⟪X, L j (!b)⟫_ℝ = a at *; generalize ⟪W j, L j (!b)⟫_ℝ = d at *
  have o : a + d * r * κ = 0 := (mul_eq_zero.1 (by linear_combination o : c * (a + d * r * κ) = 0)).resolve_left c0
  rw [w, smul_neg, smul_neg, smul_smul, smul_smul, ← neg_smul]
  congr 1; field_simp; linear_combination o

end

/-- **A chain of projections** from the root at the angle `α` of length `R`. -/
structure Chain (leaf : ℝ → ℝ → Prop) (α R : ℝ) (n : ℕ) (θ ρ : ℕ → ℝ) : Prop where
  t0 : θ 0 = α
  r0 : ρ 0 = R
  turn : ∀ k < n, |θ (k + 1) - θ k| ≤ π / 2
  step : ∀ k < n, ρ (k + 1) = ρ k * cos (θ (k + 1) - θ k)
  pos : ∀ k ≤ n, 0 < ρ k
  leaf : ∀ k, 0 < k → k < n → leaf (θ k) (ρ k)

/-- One more step. -/
theorem Chain.extend {leaf : ℝ → ℝ → Prop} {α R : ℝ} {n : ℕ} {θ ρ : ℕ → ℝ} (h : Chain leaf α R n θ ρ) (hn : 0 < n → leaf (θ n) (ρ n)) {φ : ℝ} (turn : |φ - θ n| ≤ π / 2) (c : 0 < cos (φ - θ n)) :
    Chain leaf α R (n + 1) (fun k => if k ≤ n then θ k else φ) (fun k => if k ≤ n then ρ k else ρ n * cos (φ - θ n)) := by
  refine ⟨by simp [h.t0], by simp [h.r0], fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k k0 hk => ?_⟩
  · rcases (Nat.lt_succ_iff.1 hk).eq_or_lt with rfl | hk
    · simp [turn]
    · simp only [if_pos hk.le, if_pos (Nat.succ_le_of_lt hk)]; exact h.turn k hk
  · rcases (Nat.lt_succ_iff.1 hk).eq_or_lt with rfl | hk
    · simp
    · simp only [if_pos hk.le, if_pos (Nat.succ_le_of_lt hk)]; exact h.step k hk
  · by_cases c' : k ≤ n
    · simp only [if_pos c']; exact h.pos k c'
    · simp only [if_neg c']; exact mul_pos (h.pos n le_rfl) c
  · have kn := Nat.lt_succ_iff.1 hk
    simp only [if_pos kn]
    rcases kn.eq_or_lt with rfl | kn
    · exact hn k0
    · exact h.leaf k k0 kn

theorem Chain.anti {leaf : ℝ → ℝ → Prop} {α R : ℝ} {n : ℕ} {θ ρ : ℕ → ℝ} (h : Chain leaf α R n θ ρ) {a b : ℕ} (ab : a ≤ b) (bn : b ≤ n) : ρ b ≤ ρ a := by
  induction b, ab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => rw [h.step b (by omega)]; exact (mul_le_of_le_one_right (h.pos b (by omega)).le (cos_le_one _)).trans (ih (by omega))

/-- **The chain backwards**, with partners: it turns the other way. -/
theorem Chain.reverse {leaf : ℝ → ℝ → Prop} {α R : ℝ} {n : ℕ} {θ ρ : ℕ → ℝ} (h : Chain leaf α R n θ ρ) {p : ℤ} (hp : Odd p) (e : θ n = α + p * π) (r : ρ n = 1 / R)
    (pl : ∀ φ r, leaf φ r → leaf (φ - p * π) (1 / r)) : Chain leaf α R n (fun k => θ (n - k) - p * π) (fun k => 1 / ρ (n - k)) := by
  refine ⟨by simp [e], by simp [r], fun k hk => ?_, fun k hk => ?_, fun k hk => one_div_pos.2 (h.pos _ (by omega)), fun k k0 hk => pl _ _ (h.leaf _ (by omega) (by omega))⟩
  · have t := h.turn (n - (k + 1)) (by omega)
    rw [show n - (k + 1) + 1 = n - k by omega] at t
    rw [abs_sub_comm] at t
    simpa using t
  · have s := h.step (n - (k + 1)) (by omega)
    rw [show n - (k + 1) + 1 = n - k by omega] at s
    have a := h.pos (n - (k + 1)) (by omega); have b := h.pos (n - k) (by omega)
    rw [show θ (n - (k + 1)) - p * π - (θ (n - k) - p * π) = -(θ (n - k) - θ (n - (k + 1))) by ring, cos_neg]
    field_simp; linarith

/-- **The directed path**: a chain that ends at least `π` further is cut at the first slope beyond `π`. -/
theorem Chain.track {leaf : ℝ → ℝ → Prop} {α R : ℝ} {n : ℕ} {θ ρ : ℕ → ℝ} (h : Chain leaf α R n θ ρ) (e : α + π ≤ θ n) (r : ρ n = 1 / R) :
    ∃ N t ρ, Track R N t ρ fun τ r => leaf (α + τ) r := by
  classical
  have ex : ∃ k, α + π ≤ θ k := ⟨n, e⟩
  have hN := Nat.find_spec ex
  have mn : ∀ k < Nat.find ex, θ k < α + π := fun k hk => not_le.1 (Nat.find_min ex hk)
  have Nn : Nat.find ex ≤ n := Nat.find_min' ex e
  generalize Nat.find ex = N at *
  have pp := pi_pos
  have N0 : 0 < N := Nat.pos_of_ne_zero fun z => by rw [z, h.t0] at hN; linarith
  have last : ∀ k < N, k + 1 = N → |π - (θ k - α)| ≤ π / 2 ∧ cos (θ (k + 1) - θ k) ≤ cos (π - (θ k - α)) := by
    intro k hk hk'
    have a := mn k hk; have t := h.turn k (by omega)
    rw [hk'] at t ⊢
    have t := (abs_le.1 t).2
    exact ⟨by rw [abs_of_pos (by linarith)]; linarith, cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)⟩
  refine ⟨N, fun k => if k < N then θ k - α else π, ρ, by simp [N0, h.t0], h.r0, by simp, by rw [← r]; exact h.anti Nn le_rfl, fun k hk => by simp only [if_pos hk]; linarith [mn k hk], fun k hk => ?_, fun k hk => h.pos k (by omega), fun k hk => ?_, fun k k0 hk => ?_⟩
  · simp only [if_pos hk]
    by_cases c : k + 1 < N
    · simp only [if_pos c]; rw [sub_sub_sub_cancel_right]; exact h.turn k (by omega)
    · simp only [if_neg c]; exact (last k hk (by omega)).1
  · simp only [if_pos hk]
    rw [h.step k (by omega)]
    refine mul_le_mul_of_nonneg_left ?_ (h.pos k (by omega)).le
    by_cases c : k + 1 < N
    · simp only [if_pos c]; rw [sub_sub_sub_cancel_right]
    · simp only [if_neg c]; exact (last k hk (by omega)).2
  · simp only [if_pos hk, add_sub_cancel]; exact h.leaf k k0 (by omega)

/-- The odd multiple of `π` next to an angle with negative cosine. -/
theorem near_odd {x : ℝ} (h : cos x < 0) : ∃ p : ℤ, Odd p ∧ |p * π - x| ≤ π / 2 ∧ cos (p * π - x) = -cos x := by
  have pp := pi_pos
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = round ((x - π) / (2 * π)) := ⟨_, rfl⟩
  have r := abs_sub_round ((x - π) / (2 * π))
  rw [← hm] at r
  have y : |x - π - m * (2 * π)| ≤ π := by
    have : x - π - m * (2 * π) = ((x - π) / (2 * π) - m) * (2 * π) := by field_simp
    rw [this, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]; nlinarith
  have c : cos (x - π - m * (2 * π)) = -cos x := by rw [cos_sub_int_mul_two_pi, cos_sub_pi]
  refine ⟨2 * m + 1, ⟨m, rfl⟩, ?_, ?_⟩
  · push_cast
    rw [show (2 * (m:ℝ) + 1) * π - x = -(x - π - m * (2 * π)) by ring, abs_neg]
    by_contra k
    rw [← cos_abs] at c
    have := cos_nonpos_of_pi_div_two_le_of_le (not_le.1 k).le (by linarith)
    linarith
  · push_cast
    rw [show (2 * (m:ℝ) + 1) * π - x = -(x - π - m * (2 * π)) by ring, cos_neg, c]

/-- **A conflict of a root with a ray that it forces gives a directed path.** -/
theorem track_of (F : IsFrame X E₁ E₂) (C : Contexts X L) {W : J → E} (nW : ∀ j, ‖W j‖ = 1) (XW : ∀ j, ⟪X, W j⟫_ℝ = 0) (P : ∀ j b, L j b = ⟪X, L j b⟫_ℝ • X + ⟪W j, L j b⟫_ℝ • W j)
    {f : E} {c₀ α R : ℝ} (c0 : c₀ ≠ 0) (R0 : 0 < R) (ef : f = c₀ • (X + R • dir E₁ E₂ α)) {y : E} (h : Forced L {f} y) (o : ⟪y, f⟫_ℝ = 0) :
    ∃ N t ρ, Track R N t ρ fun τ r => ∃ j, Leaf X E₁ E₂ L j (α + τ) r := by
  have XX := inner_self_one F.1
  have key : ∃ n θ ρ, Chain (fun τ r => ∃ j, Leaf X E₁ E₂ L j τ r) α R n θ ρ ∧ (0 < n → ∃ j, Leaf X E₁ E₂ L j (θ n) (ρ n)) ∧ ∃ c : ℝ, c ≠ 0 ∧ y = c • (X + ρ n • dir E₁ E₂ (θ n)) := by
    clear o
    induction h with
    | base hq =>
      exact ⟨0, fun _ => α, fun _ => R, ⟨rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero _), fun k hk => absurd hk (Nat.not_lt_zero _), fun _ _ => R0, fun k _ hk => absurd hk (Nat.not_lt_zero _)⟩,
        fun h => absurd h (lt_irrefl _), c₀, c0, by rw [← ef]; exact hq⟩
    | @step y j b _ o ih =>
      obtain ⟨n, θ, ρ, ch, lf, c, c0, rfl⟩ := ih
      have Xy : ⟪X, c • (X + ρ n • dir E₁ E₂ (θ n))⟫_ℝ = c := by rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, XX, X_dir F]; ring
      obtain ⟨d, d0, e'⟩ := StarsAndBases.partner C F.1 (nW j) (XW j) (P j) o (by rw [Xy]; exact c0)
      have hW : W j = ⟪E₁, W j⟫_ℝ • E₁ + ⟪E₂, W j⟫_ℝ • E₂ := by
        have := F.repr (W j)
        rw [sy (XW j), zero_smul, zero_add, real_inner_comm E₁ (W j), real_inner_comm E₂ (W j)] at this; exact this
      obtain ⟨τ, η, τ0, τ1, hη, e1⟩ := exists_turn F.2.1 F.2.2.1 F.2.2.2.2.2 (nW j) hW (θ n)
      have η2 : η * η = 1 := by rcases hη with rfl | rfl <;> norm_num
      have pr : ⟪W j, c • (X + ρ n • dir E₁ E₂ (θ n))⟫_ℝ • W j = (c * (ρ n * cos τ)) • dir E₁ E₂ (θ n + τ) := by
        rw [real_inner_smul_right, inner_add_right, sy (XW j), real_inner_smul_right]
        rw [e1]
        rw [real_inner_smul_left, dd F, add_sub_cancel_left, smul_smul]
        congr 1; linear_combination c * ρ n * cos τ * η2
      rw [Xy, pr, mul_smul c, ← smul_add, smul_smul] at e'
      have cp : 0 < cos τ := by
        refine lt_of_le_of_ne (cos_nonneg_of_mem_Icc ⟨τ0, τ1⟩) fun z => ?_
        rw [← z, mul_zero, zero_smul, add_zero] at e'
        first
          | exact C.active j b (by
              have q := C.orth j b
              rw [e', real_inner_smul_right] at q
              rw [real_inner_comm]; exact (mul_eq_zero.1 q).resolve_left (mul_ne_zero d0 c0))
          | exact C.active j (!b) (by
              have q := C.orth j b
              rw [e', real_inner_smul_left] at q
              exact (mul_eq_zero.1 q).resolve_left (mul_ne_zero d0 c0))
      have ex := ch.extend lf (φ := θ n + τ) (by rw [add_sub_cancel_left]; exact abs_le.2 ⟨τ0, τ1⟩) (by rw [add_sub_cancel_left]; exact cp)
      refine ⟨n + 1, _, _, ex, fun _ => ⟨j, ?_⟩, d * c, mul_ne_zero d0 c0, ?_⟩
      · simp only [if_neg (Nat.not_succ_le_self n), add_sub_cancel_left]
        exact ⟨mul_pos (ch.pos n le_rfl) cp, _, d * c, mul_ne_zero d0 c0, e'⟩
      · simp only [if_neg (Nat.not_succ_le_self n), add_sub_cancel_left]; exact e'
  obtain ⟨n, θ, ρ, ch, lf, c, c0', rfl⟩ := key
  rw [ef, real_inner_smul_left, real_inner_smul_right, ray_inner F] at o
  have o := (mul_eq_zero.1 ((mul_eq_zero.1 o).resolve_left c0')).resolve_left c0
  have ρ0 := ch.pos n le_rfl
  have neg : cos (θ n - α) < 0 := by
    by_contra k; have := mul_nonneg (mul_pos ρ0 R0).le (not_lt.1 k); linarith
  obtain ⟨p, hp, p1, p2⟩ := near_odd neg
  have ex := ch.extend lf (φ := α + p * π) (by rw [show α + p * π - θ n = p * π - (θ n - α) by ring]; exact p1) (by rw [show α + p * π - θ n = p * π - (θ n - α) by ring, p2]; linarith)
  have l1 : ρ n * cos (α + p * π - θ n) = 1 / R := by
    rw [show α + p * π - θ n = p * π - (θ n - α) by ring, p2]; field_simp; linarith
  have pp := pi_pos
  rcases lt_or_ge 0 p with p0 | p0
  · refine ex.track ?_ ?_
    · simp only [if_neg (Nat.not_succ_le_self n)]
      have : (1:ℝ) ≤ p := by exact_mod_cast p0
      nlinarith
    · simp only [if_neg (Nat.not_succ_le_self n)]; exact l1
  · have rv := ex.reverse hp (by simp) (by simp [l1]) fun φ r ⟨j, hj⟩ => ⟨j, hj.partner F C nW XW P hp⟩
    refine rv.track ?_ ?_
    · simp only [Nat.sub_self, if_pos (Nat.zero_le n), ch.t0]
      have : (p:ℝ) ≤ -1 := by
        have : p ≤ -1 := by obtain ⟨m, hm⟩ := hp; omega
        exact_mod_cast this
      nlinarith
    · simp only [Nat.sub_self, if_pos (Nat.zero_le n), ch.r0]

end SeventeenPairs
