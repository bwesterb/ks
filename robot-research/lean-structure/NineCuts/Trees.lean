import NineCuts.Add

/-!
# Bounds for proof trees (027i, section 2)

`node_bound`: inequality (1).  `Tree.bound_of`: any sequence of numbers `T n` that satisfies (1) at every node bounds the overlap of trees with `n` uses.
`tree_table`: the table for leaves of at most five bases; the comparison of the entries is a kernel computation on whole numbers (scale `10^12`).
-/

open scoped InnerProductSpace LinearAlgebra.Projectivization
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)
open SevenApart (nn nn_norm nn_orth nn_sq)
open TwoTerminals (Extends absCos)

namespace NineCuts

/-- The right side of (1). -/
noncomputable def join (u w : ℝ) : ℝ := √(u * (1 - w)) + √(w * (1 - u))

/-- (1) grows with both lengths as long as `u + w ≤ 1`: it is the sine of a sum of angles. -/
theorem join_mono {p q p' q' : ℝ} (p0 : 0 ≤ p) (q0 : 0 ≤ q) (hp : p ≤ p') (hq : q ≤ q') (h : p' ^ 2 + q' ^ 2 ≤ 1) :
    p * √(1 - q ^ 2) + q * √(1 - p ^ 2) ≤ p' * √(1 - q' ^ 2) + q' * √(1 - p' ^ 2) := by
  have p0' := p0.trans hp
  have q0' := q0.trans hq
  have p1' : p' ≤ 1 := by nlinarith [sq_nonneg q']
  have q1' : q' ≤ 1 := by nlinarith [sq_nonneg p']
  have key : ∀ {p q : ℝ}, 0 ≤ p → 0 ≤ q → p ≤ 1 → q ≤ 1 → Real.sin (Real.arcsin p + Real.arcsin q) = p * √(1 - q ^ 2) + q * √(1 - p ^ 2) := by
    intro p q p0 q0 p1 q1
    rw [Real.sin_add, Real.sin_arcsin (by linarith) p1, Real.sin_arcsin (by linarith) q1, Real.cos_arcsin, Real.cos_arcsin]; ring
  rw [← key p0 q0 (hp.trans p1') (hq.trans q1'), ← key p0' q0' p1' q1']
  have a1 := Real.arcsin_le_arcsin hp
  have a2 := Real.arcsin_le_arcsin hq
  have a3 : Real.arcsin p' + Real.arcsin q' ≤ Real.pi / 2 := by
    have : Real.arcsin q' ≤ Real.arccos p' := by
      rw [Real.arccos_eq_arcsin p0']
      exact Real.arcsin_le_arcsin (Real.le_sqrt_of_sq_le (by linarith))
    rw [Real.arccos_eq_pi_div_two_sub_arcsin] at this
    linarith
  have a4 := Real.arcsin_nonneg.2 p0
  have a5 := Real.arcsin_nonneg.2 q0
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) a3 (by linarith)

/-- **Inequality (1)** in coordinates. -/
theorem node_bound {x₁ x₂ x₃ y₁ y₂ y₃ u w : ℝ} (hx : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 1) (hy : y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 = 1) (h1 : x₁ ^ 2 + x₂ ^ 2 ≤ u)
    (h2 : y₃ ^ 2 ≤ w) (huw : u + w ≤ 1) : |x₁ * y₁ + x₂ * y₂ + x₃ * y₃| ≤ join u w := by
  have u0 : 0 ≤ u := by nlinarith [sq_nonneg x₁, sq_nonneg x₂]
  have w0 : 0 ≤ w := (sq_nonneg y₃).trans h2
  obtain ⟨p, hp⟩ : ∃ p, p = √(x₁ ^ 2 + x₂ ^ 2) := ⟨_, rfl⟩
  have p2 : p ^ 2 = x₁ ^ 2 + x₂ ^ 2 := by rw [hp]; exact Real.sq_sqrt (by positivity)
  have p0 : 0 ≤ p := hp ▸ Real.sqrt_nonneg _
  have b1 : |x₁ * y₁ + x₂ * y₂| ≤ p * √(1 - |y₃| ^ 2) := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, p2, sq_abs, Real.sq_sqrt (by nlinarith [sq_nonneg y₁, sq_nonneg y₂])]
    nlinarith [sq_nonneg (x₁ * y₂ - x₂ * y₁)]
  have b2 : |x₃ * y₃| = |y₃| * √(1 - p ^ 2) := by
    rw [abs_mul, p2, show 1 - (x₁ ^ 2 + x₂ ^ 2) = x₃ ^ 2 by linarith, Real.sqrt_sq_eq_abs]; ring
  have m := join_mono p0 (abs_nonneg y₃) (p' := √u) (q' := √w) (hp ▸ Real.sqrt_le_sqrt h1)
    (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h2) (by rw [Real.sq_sqrt u0, Real.sq_sqrt w0]; exact huw)
  rw [Real.sq_sqrt u0, Real.sq_sqrt w0, ← Real.sqrt_mul u0, ← Real.sqrt_mul w0] at m
  exact (abs_add_le _ _).trans ((add_le_add b1 b2.le).trans m)

theorem absCos_comm (u w : E) : absCos u w = absCos w u := by unfold TwoTerminals.absCos; rw [EightMargin.cosSq_comm]

/-- **The bound at a node.**  `β₁, β₂, β₃` bound the overlaps of the three children. -/
theorem node_overlap {a b r s t a₁ a₂ a₃ : Line} (hrs : ⟪vec r, vec s⟫_ℝ = 0) (hrt : ⟪vec r, vec t⟫_ℝ = 0) (hst : ⟪vec s, vec t⟫_ℝ = 0)
    (h₁ : a₁ = a ∨ a₁ = b) (h₂ : a₂ = a ∨ a₂ = b) (h₃ : a₃ = a ∨ a₃ = b) {β₁ β₂ β₃ M : ℝ} (b₁ : absCos (vec r) (vec a₁) ≤ β₁)
    (b₂ : absCos (vec s) (vec a₂) ≤ β₂) (b₃ : absCos (vec t) (vec a₃) ≤ β₃) (hs : β₁ ^ 2 + β₂ ^ 2 + β₃ ^ 2 < 1)
    (m₁ : join (β₂ ^ 2 + β₃ ^ 2) (β₁ ^ 2) ≤ M) (m₂ : join (β₁ ^ 2 + β₃ ^ 2) (β₂ ^ 2) ≤ M) (m₃ : join (β₁ ^ 2 + β₂ ^ 2) (β₃ ^ 2) ≤ M) :
    absCos (vec a) (vec b) ≤ M := by
  have nr := nn_norm (vec_ne r)
  have ns := nn_norm (vec_ne s)
  have nt := nn_norm (vec_ne t)
  have ex := SevenApart.expand nr ns nt (nn_orth hrs) (nn_orth hrt) (nn_orth hst)
  have one : ∀ l : Line, ⟪nn (vec l), nn (vec r)⟫_ℝ ^ 2 + ⟪nn (vec l), nn (vec s)⟫_ℝ ^ 2 + ⟪nn (vec l), nn (vec t)⟫_ℝ ^ 2 = 1 := fun l =>
    SevenApart.sum_one (nn_norm (vec_ne l)) nr ns nt (nn_orth hrs) (nn_orth hrt) (nn_orth hst)
  have prod : ⟪nn (vec a), nn (vec b)⟫_ℝ = ⟪nn (vec a), nn (vec r)⟫_ℝ * ⟪nn (vec b), nn (vec r)⟫_ℝ +
      ⟪nn (vec a), nn (vec s)⟫_ℝ * ⟪nn (vec b), nn (vec s)⟫_ℝ + ⟪nn (vec a), nn (vec t)⟫_ℝ * ⟪nn (vec b), nn (vec t)⟫_ℝ := by
    conv_lhs => rw [ex (nn (vec b))]
    simp only [inner_add_right, real_inner_smul_right]; ring
  have sq : ∀ {l l' : Line} {β : ℝ}, absCos (vec l) (vec l') ≤ β → ⟪nn (vec l'), nn (vec l)⟫_ℝ ^ 2 ≤ β ^ 2 := fun {l l' β} h => by
    rw [nn_sq, ← absCos_sq, absCos_comm]; exact pow_le_pow_left₀ (absCos_nonneg _ _) h 2
  have c₁ := h₁.imp (fun e => sq (e ▸ b₁)) (fun e => sq (e ▸ b₁))
  have c₂ := h₂.imp (fun e => sq (e ▸ b₂)) (fun e => sq (e ▸ b₂))
  have c₃ := h₃.imp (fun e => sq (e ▸ b₃)) (fun e => sq (e ▸ b₃))
  have oa := one a
  have ob := one b
  rw [TwoTerminals.absCos_eq, prod]
  generalize ⟪nn (vec a), nn (vec r)⟫_ℝ = x₁ at *
  generalize ⟪nn (vec a), nn (vec s)⟫_ℝ = x₂ at *
  generalize ⟪nn (vec a), nn (vec t)⟫_ℝ = x₃ at *
  generalize ⟪nn (vec b), nn (vec r)⟫_ℝ = y₁ at *
  generalize ⟪nn (vec b), nn (vec s)⟫_ℝ = y₂ at *
  generalize ⟪nn (vec b), nn (vec t)⟫_ℝ = y₃ at *
  have B : ∀ {x₁ x₂ x₃ y₁ y₂ y₃ β₁ β₂ β₃ : ℝ}, x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 1 → y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 = 1 → x₁ ^ 2 ≤ β₁ ^ 2 → x₂ ^ 2 ≤ β₂ ^ 2 →
      y₃ ^ 2 ≤ β₃ ^ 2 → β₁ ^ 2 + β₂ ^ 2 + β₃ ^ 2 < 1 → join (β₁ ^ 2 + β₂ ^ 2) (β₃ ^ 2) ≤ M → |x₁ * y₁ + x₂ * y₂ + x₃ * y₃| ≤ M :=
    fun hx hy h1 h2 h3 h4 h5 => (node_bound hx hy (add_le_add h1 h2) h3 h4.le).trans h5
  rcases c₁ with c₁ | c₁ <;> rcases c₂ with c₂ | c₂ <;> rcases c₃ with c₃ | c₃
  · linarith
  · exact B oa ob c₁ c₂ c₃ hs m₃
  · have := B (x₁ := x₁) (x₂ := x₃) (x₃ := x₂) (y₁ := y₁) (y₂ := y₃) (y₃ := y₂) (by linarith) (by linarith) c₁ c₃ c₂ (by linarith) m₂
    rwa [show x₁ * y₁ + x₃ * y₃ + x₂ * y₂ = x₁ * y₁ + x₂ * y₂ + x₃ * y₃ by ring] at this
  · have := B (x₁ := y₂) (x₂ := y₃) (x₃ := y₁) (y₁ := x₂) (y₂ := x₃) (y₃ := x₁) (by linarith) (by linarith) c₂ c₃ c₁ (by linarith) m₁
    rwa [show y₂ * x₂ + y₃ * x₃ + y₁ * x₁ = x₁ * y₁ + x₂ * y₂ + x₃ * y₃ by ring] at this
  · have := B (x₁ := x₂) (x₂ := x₃) (x₃ := x₁) (y₁ := y₂) (y₂ := y₃) (y₃ := y₁) (by linarith) (by linarith) c₂ c₃ c₁ (by linarith) m₁
    rwa [show x₂ * y₂ + x₃ * y₃ + x₁ * y₁ = x₁ * y₁ + x₂ * y₂ + x₃ * y₃ by ring] at this
  · have := B (x₁ := y₁) (x₂ := y₃) (x₃ := y₂) (y₁ := x₁) (y₂ := x₃) (y₃ := x₂) (by linarith) (by linarith) c₁ c₃ c₂ (by linarith) m₂
    rwa [show y₁ * x₁ + y₃ * x₃ + y₂ * x₂ = x₁ * y₁ + x₂ * y₂ + x₃ * y₃ by ring] at this
  · have := B (x₁ := y₁) (x₂ := y₂) (x₃ := y₃) (y₁ := x₁) (y₂ := x₂) (y₃ := x₃) ob oa c₁ c₂ c₃ hs m₃
    rwa [show y₁ * x₁ + y₂ * x₂ + y₃ * x₃ = x₁ * y₁ + x₂ * y₂ + x₃ * y₃ by ring] at this
  · linarith

/-- `T` satisfies (1) at every node with `m` uses. -/
def Step (T : ℕ → ℝ) (m : ℕ) : Prop := ∀ i j l, i + j + l + 1 = m → T i ^ 2 + T j ^ 2 + T l ^ 2 < 1 ∧ join (T i ^ 2 + T j ^ 2) (T l ^ 2) ≤ T m

/-- **The induction over trees.**  `T` bounds every obstruction with at most `k` bases, and (1) holds at the nodes with more than `k` uses. -/
theorem Tree.bound_of {k M : ℕ} {T : ℕ → ℝ} (h0 : ∀ (F : Finset (Finset Line)) (a b : Line) (n : ℕ), F.card ≤ n → n ≤ k → Obstructs F a b →
    absCos (vec a) (vec b) ≤ T n) (h1 : ∀ m, k < m → m ≤ M → Step T m) {n : ℕ} {a b : Line} (h : Tree k n a b) :
    n ≤ M → absCos (vec a) (vec b) ≤ T n := by
  induction h with
  | leaf F h hF => exact fun _ => h0 F _ _ _ le_rfl h hF
  | @node a b r s t a₁ a₂ a₃ i j l hrs hrt hst h₁ h₂ h₃ t₁ t₂ t₃ i₁ i₂ i₃ =>
    intro hn
    by_cases hk : i + j + l + 1 ≤ k
    · obtain ⟨F, hF, o⟩ := (Tree.node hrs hrt hst h₁ h₂ h₃ t₁ t₂ t₃).sound
      exact h0 F _ _ _ hF hk o
    · have S := h1 _ (by omega) hn
      exact node_overlap hrs hrt hst h₁ h₂ h₃ (i₁ (by omega)) (i₂ (by omega)) (i₃ (by omega)) (S i j l rfl).1
        (S j l i (by omega)).2 (S i l j (by omega)).2 (S i j l rfl).2

/-! ### The table for leaves of at most five bases -/

/-- Upper bounds in units of `10^-12` for 0 to 12 uses. -/
def tab : List ℕ := [0, 0, 333333333334, 447213595500, 557876000000, 690000000000, 719779418357, 802611975215, 891808027748, 940852151338, 976443651867,
  998856926692, 999983047807]

/-- `√(u (S² - w)) + √(w (S² - u)) ≤ M S` for whole numbers. -/
def joinOK (S M u w : ℕ) : Bool :=
  Nat.blt (u + w) (S * S) && (Nat.ble (u * (S * S - w) + w * (S * S - u)) (M * S * (M * S)) &&
    Nat.ble (4 * (u * (S * S - w)) * (w * (S * S - u))) ((M * S * (M * S) - (u * (S * S - w) + w * (S * S - u))) ^ 2))

theorem joinOK_sound {S M u w : ℕ} (hS : 0 < S) (h : joinOK S M u w = true) :
    (u : ℝ) / S ^ 2 + (w : ℝ) / S ^ 2 < 1 ∧ join (u / S ^ 2) (w / S ^ 2) ≤ M / S := by
  simp only [joinOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have e1 : ((S * S - w : ℕ) : ℝ) = S ^ 2 - w := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : ((S * S - u : ℕ) : ℝ) = S ^ 2 - u := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h1' : (u : ℝ) + w < S ^ 2 := by rw [sq]; exact_mod_cast h1
  have h2' : (u : ℝ) * (S ^ 2 - w) + w * (S ^ 2 - u) ≤ (M * S) ^ 2 := by
    rw [← e1, ← e2, sq]; exact_mod_cast h2
  have h3' : 4 * ((u : ℝ) * (S ^ 2 - w)) * (w * (S ^ 2 - u)) ≤ ((M * S) ^ 2 - (u * (S ^ 2 - w) + w * (S ^ 2 - u))) ^ 2 := by
    have := (Nat.cast_le (α := ℝ)).2 h3
    rw [Nat.cast_pow, Nat.cast_sub h2] at this
    push_cast [e1, e2] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  have u0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have w0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have P0 : 0 ≤ (u : ℝ) * (S ^ 2 - w) := mul_nonneg u0 (by linarith)
  have Q0 : 0 ≤ (w : ℝ) * (S ^ 2 - u) := mul_nonneg w0 (by linarith)
  refine ⟨by rw [← add_div, div_lt_one (by positivity)]; exact h1', ?_⟩
  have key : √((u : ℝ) * (S ^ 2 - w)) + √((w : ℝ) * (S ^ 2 - u)) ≤ M * S := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hpq : 2 * (√((u : ℝ) * (S ^ 2 - w)) * √((w : ℝ) * (S ^ 2 - u))) ≤ (M * S) ^ 2 - (u * (S ^ 2 - w) + w * (S ^ 2 - u)) := by
      refine le_of_sq_le_sq ?_ (by linarith)
      rw [mul_pow, mul_pow, Real.sq_sqrt P0, Real.sq_sqrt Q0]; linarith
    rw [add_sq, Real.sq_sqrt P0, Real.sq_sqrt Q0]; linarith
  have f : ∀ p q : ℝ, √(p / S ^ 2 * (1 - q / S ^ 2)) = √(p * (S ^ 2 - q)) / S ^ 2 := fun p q => by
    rw [show p / S ^ 2 * (1 - q / S ^ 2) = p * (S ^ 2 - q) / (S ^ 2) ^ 2 by field_simp, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
  unfold join
  rw [f, f, ← add_div, div_le_div_iff₀ (by positivity) hS']
  nlinarith

/-- All nodes with `m` uses. -/
def stepOK (S : ℕ) (T : List ℕ) (m : ℕ) : Bool :=
  (List.range m).all fun i => (List.range (m - i)).all fun j =>
    joinOK S (T.getD m 0) (T.getD i 0 * T.getD i 0 + T.getD j 0 * T.getD j 0) (T.getD (m - 1 - i - j) 0 * T.getD (m - 1 - i - j) 0)

theorem step_of {S : ℕ} (hS : 0 < S) {T : List ℕ} {m : ℕ} (h : stepOK S T m = true) : Step (fun n => (T.getD n 0 : ℕ) / (S : ℝ)) m := by
  intro i j l hm
  unfold stepOK at h
  rw [List.all_eq_true] at h
  have := h i (List.mem_range.2 (by omega))
  rw [List.all_eq_true] at this
  have := this j (List.mem_range.2 (by omega))
  rw [show m - 1 - i - j = l by omega] at this
  obtain ⟨h1, h2⟩ := joinOK_sound hS this
  push_cast at h1 h2
  have e : ((T.getD i 0 : ℕ) / (S : ℝ)) ^ 2 + ((T.getD j 0 : ℕ) / (S : ℝ)) ^ 2 =
      ((T.getD i 0 : ℕ) * (T.getD i 0 : ℕ) + (T.getD j 0 : ℕ) * (T.getD j 0 : ℕ)) / (S : ℝ) ^ 2 := by ring
  have e' : ((T.getD l 0 : ℕ) / (S : ℝ)) ^ 2 = ((T.getD l 0 : ℕ) * (T.getD l 0 : ℕ)) / (S : ℝ) ^ 2 := by ring
  dsimp only
  rw [e, e']
  exact ⟨h1, h2⟩

theorem tab_ok : ((List.range 13).all fun m => Nat.ble m 5 || stepOK (10 ^ 12) tab m) = true := by decide +kernel

/-- The entry of the table for `n` uses. -/
noncomputable def bd (n : ℕ) : ℝ := (tab.getD n 0 : ℕ) / ((10 ^ 12 : ℕ) : ℝ)

/-- The bounds 0, 0, 1/3, 1/√5, 0.557876, 0.69 for all obstructions with at most five bases (027f, 027g; for `a = b` also 027c). -/
theorem leaf_bound {F : Finset (Finset Line)} {a b : Line} {n : ℕ} (hc : F.card ≤ n) (hn : n ≤ 5) (o : Obstructs F a b) : absCos (vec a) (vec b) ≤ bd n := by
  by_contra h
  rw [not_le] at h
  refine o.2 ?_
  by_cases hab : a = b
  · subst hab
    refine extends_of_margin EightMargin.margin_eight' (by norm_num) isRays_vec o.1 (hc.trans (by omega)) ?_
    unfold TwoTerminals.absCos; rw [cosSq_self (vec_ne a)]; norm_num
  unfold bd at h
  interval_cases n <;> norm_num [tab] at h
  · exact TwoTerminals.one_base isRays_vec o.1 (by omega) h
  · exact TwoTerminals.one_base isRays_vec o.1 (by omega) h
  · exact TwoTerminals.two_bases isRays_vec o.1 hc (by linarith)
  · refine TwoTerminals.three_bases isRays_vec o.1 hc (lt_of_le_of_lt ?_ h)
    rw [div_le_iff₀ (by positivity)]
    have : (22360679774997 / 10000000000000 : ℝ) ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  · exact TwoTerminals.four_bases isRays_vec o.1 hc hab (by linarith [TwoTerminals.p4_high])
  · exact TwoTerminals.five_bases isRays_vec o.1 hc hab (by linarith)

/-- **The table of 027i, section 2**: a tree with leaves of at most five bases and `n ≤ 12` uses. -/
theorem tree_table {n : ℕ} {a b : Line} (h : Tree 5 n a b) (hn : n ≤ 12) : absCos (vec a) (vec b) ≤ bd n := by
  refine h.bound_of (M := 12) (T := bd) (fun F a b n hc hk o => leaf_bound hc hk o) (fun m h1 h2 => ?_) hn
  have := List.all_eq_true.1 tab_ok m (List.mem_range.2 (by omega))
  rw [Bool.or_eq_true, Nat.ble_eq] at this
  exact step_of (by norm_num) (this.resolve_left (by omega))

theorem bd_lt_one {n : ℕ} (hn : n ≤ 12) : bd n < 1 := by
  unfold bd; interval_cases n <;> norm_num [tab]

/-- **Trees need thirteen uses** to force a line to 0. -/
theorem thirteen_le {n : ℕ} {a : Line} (h : Tree 5 n a a) : 13 ≤ n := by
  by_contra hn
  have h1 := tree_table h (by omega)
  have h2 := bd_lt_one (n := n) (by omega)
  unfold TwoTerminals.absCos at h1
  rw [cosSq_self (vec_ne a), Real.sqrt_one] at h1
  linarith

/-- **Exactly thirteen**: leaves of two and three bases are enough for thirteen uses, and leaves of at most five bases do not help. -/
theorem thirteen (a : Line) : Tree 3 13 a a ∧ ∀ n, Tree 5 n a a → 13 ≤ n := by
  refine ⟨?_, fun n h => thirteen_le h⟩
  obtain ⟨n, hn, h⟩ := thirteen_tree a
  have := thirteen_le (h.mono_leaf (by norm_num))
  obtain rfl : n = 13 := by omega
  exact h

/-! ### Six uses: the exact optimum -/

theorem join_comm (u w : ℝ) : join u w = join w u := add_comm _ _

/-- The node of the example: `join (1/9) (1/5) = p6`. -/
theorem join_six : join (1 / 9) (1 / 5) = p6 := by
  have s5 : √5 ≠ 0 := by positivity
  have h1 : √(1 / 9 * (1 - 1 / 5) : ℝ) = 2 / (3 * √5) := by
    rw [show (1 / 9 * (1 - 1 / 5) : ℝ) = 2 ^ 2 / (3 ^ 2 * 5) by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h2 : √(1 / 5 * (1 - 1 / 9) : ℝ) = 2 * √2 / (3 * √5) := by
    rw [show (1 / 5 * (1 - 1 / 9) : ℝ) = 2 ^ 2 * 2 / (3 ^ 2 * 5) by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num),
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
  unfold join p6
  rw [h1, h2]; ring

/-- The exact numbers for at most five uses, `p6` for six. -/
noncomputable def ex6 : ℕ → ℝ
  | 0 | 1 => 0
  | 2 => 1 / 3
  | 3 => 1 / √5
  | 4 => 557876 / 1000000
  | 5 => 69 / 100
  | _ => p6

/-- `join u w ≤ 0.7197 < p6`, by whole numbers with `S = 10^4`, for squares given as fractions of `10^8`. -/
theorem join_le_of {u w : ℕ} (h : joinOK 10000 7197 u w = true) : (u : ℝ) / 10 ^ 8 + w / 10 ^ 8 < 1 ∧ join (u / 10 ^ 8) (w / 10 ^ 8) ≤ p6 := by
  obtain ⟨h1, h2⟩ := joinOK_sound (by norm_num) h
  norm_num at h1 h2 ⊢
  exact ⟨h1, h2.trans (by linarith [p6_bounds.1])⟩

theorem join_mono' {u w u' w' : ℝ} (u0 : 0 ≤ u) (w0 : 0 ≤ w) (hu : u ≤ u') (hw : w ≤ w') (h : u' + w' ≤ 1) : join u w ≤ join u' w' := by
  have m := join_mono (Real.sqrt_nonneg u) (Real.sqrt_nonneg w) (Real.sqrt_le_sqrt hu) (Real.sqrt_le_sqrt hw)
    (by rw [Real.sq_sqrt (u0.trans hu), Real.sq_sqrt (w0.trans hw)]; exact h)
  rwa [Real.sq_sqrt u0, Real.sq_sqrt w0, Real.sq_sqrt (u0.trans hu), Real.sq_sqrt (w0.trans hw), ← Real.sqrt_mul u0, ← Real.sqrt_mul w0,
    ← Real.sqrt_mul (u0.trans hu), ← Real.sqrt_mul (w0.trans hw)] at m

theorem step_six : Step ex6 6 := by
  have r5 : (1 / √5 : ℝ) ^ 2 = 1 / 5 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have sq6 : ∀ n, n ≤ 5 → ex6 n ^ 2 = 0 ∧ n ≤ 1 ∨ ex6 n ^ 2 = 1 / 9 ∧ n = 2 ∨ ex6 n ^ 2 = 1 / 5 ∧ n = 3 ∨ ex6 n ^ 2 ≤ 3113 / 10000 ∧ n = 4 ∨
      ex6 n ^ 2 = 4761 / 10000 ∧ n = 5 := fun n hn => by
    interval_cases n <;> simp only [ex6, r5] <;> norm_num
  -- the bounds in units of 10^-8
  have far : ∀ (u w : ℕ) {u' w' : ℝ}, 0 ≤ u' → 0 ≤ w' → u' ≤ (u : ℝ) / 10 ^ 8 → w' ≤ (w : ℝ) / 10 ^ 8 → joinOK 10000 7197 u w = true → u' + w' < 1 ∧ join u' w' ≤ p6 :=
    fun u w u' w' u0 w0 hu hw h => by
      obtain ⟨h1, h2⟩ := join_le_of h
      exact ⟨by linarith, (join_mono' u0 w0 hu hw h1.le).trans h2⟩
  intro i j l hm
  change _ ∧ _ ≤ p6
  have q0 := fun n => sq_nonneg (ex6 n)
  have u0 := add_nonneg (q0 i) (q0 j)
  rcases sq6 i (by omega) with ⟨e1, n1⟩ | ⟨e1, n1⟩ | ⟨e1, n1⟩ | ⟨e1, n1⟩ | ⟨e1, n1⟩ <;>
    rcases sq6 j (by omega) with ⟨e2, n2⟩ | ⟨e2, n2⟩ | ⟨e2, n2⟩ | ⟨e2, n2⟩ | ⟨e2, n2⟩ <;>
    rcases sq6 l (by omega) with ⟨e3, n3⟩ | ⟨e3, n3⟩ | ⟨e3, n3⟩ | ⟨e3, n3⟩ | ⟨e3, n3⟩ <;>
    first
    | omega
    | exact far 47610000 0 u0 (q0 l) (by push_cast; linarith) (by push_cast; linarith) (by decide)
    | exact far 0 47610000 u0 (q0 l) (by push_cast; linarith) (by push_cast; linarith) (by decide)
    | exact far 11200000 11200000 u0 (q0 l) (by push_cast; linarith) (by push_cast; linarith) (by decide)
    | exact far 22300000 11200000 u0 (q0 l) (by push_cast; linarith) (by push_cast; linarith) (by decide)
    | (rw [e1, e2, e3]; norm_num [join_six, join_comm (1 / 5) (1 / 9)])

/-- **Six uses**: a tree with leaves of at most five bases and six uses reaches at most `p6`, and `p6` is reached. -/
theorem six_optimal : TreeSuffices 3 6 p6 ∧ ∀ (n : ℕ) (a b : Line), n ≤ 6 → Tree 5 n a b → absCos (vec a) (vec b) ≤ p6 := by
  refine ⟨six_tree (by have := p6_bounds.1; linarith) le_rfl, fun n a b hn h => ?_⟩
  have mono : ∀ n ≤ 5, bd n ≤ p6 := fun n hn => by
    have := p6_bounds.1
    unfold bd; interval_cases n <;> norm_num [tab] <;> linarith
  by_cases h5 : n ≤ 5
  · obtain ⟨F, hF, o⟩ := h.sound
    exact (leaf_bound hF h5 o).trans (mono n h5)
  obtain rfl : n = 6 := by omega
  have r5 : (1 / √5 : ℝ) ^ 2 = 1 / 5 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine h.bound_of (k := 5) (M := 6) (T := ex6) (fun F a b n hc hk o => ?_) (fun m h1 h2 => (show m = 6 by omega) ▸ step_six) le_rfl
  by_cases h3 : n = 2 ∨ n = 3
  · have ho : ∀ q : ℝ, (q < absCos (vec a) (vec b) → Extends vec a b F) → absCos (vec a) (vec b) ≤ q := fun q hq => by
      by_contra hcon; exact o.2 (hq (not_le.1 hcon))
    rcases h3 with rfl | rfl
    · exact ho _ (TwoTerminals.two_bases isRays_vec o.1 hc)
    · exact ho _ (TwoTerminals.three_bases isRays_vec o.1 hc)
  · refine (leaf_bound hc hk o).trans ?_
    unfold bd; interval_cases n <;> first | omega | norm_num [tab, ex6]

end NineCuts
