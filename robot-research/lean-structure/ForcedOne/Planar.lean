import ForcedOne.Vectors

/-! # At most four crosses: a direction that closes all mistakes but two

Seen from `u` (heights 1) the two rays of a mistake are the ends of two perpendicular arrows.  Four
right-angled quadrants cannot cover all directions of a plane unless two of them share a border. -/

open scoped InnerProductSpace
open TriangleRules FifteenActive SeventeenActive

namespace ForcedOne

/-- Mistakes `k`, each with two rays `pt k false`, `pt k true` of height 1 over `u`, seen from `u` at a
right angle; rays of different mistakes are never in one plane with `u`. -/
structure Crosses {ι : Type} (u : E) (pt : ι → Bool → E) : Prop where
  unit : ⟪u, u⟫_ℝ = 1
  height : ∀ k b, ⟪pt k b, u⟫_ℝ = 1
  cross : ∀ k, ⟪pt k false, pt k true⟫_ℝ = 1
  ne : ∀ k b, pt k b ≠ u
  skew : ∀ i j, i ≠ j → ∀ b b' d, ⟪d, u⟫_ℝ = 0 → ⟪pt i b, d⟫_ℝ = 0 → ⟪pt j b', d⟫_ℝ = 0 → d = 0

variable {ι : Type} {u : E} {pt : ι → Bool → E}

/-- Moving a little: positive stays positive. -/
lemma nudge [Finite ι] {i0 : ι} {X Y : E} (hX : ⟪X, u⟫_ℝ = 0) (hY : ⟪Y, u⟫_ℝ = 0)
    (h : ∀ k, k ≠ i0 → ∃ b, 0 < ⟪pt k b, X⟫_ℝ) {b0 : Bool} (h0 : 0 ≤ ⟪pt i0 b0, X⟫_ℝ)
    (h1 : 0 < ⟪pt i0 b0, Y⟫_ℝ) : ∃ Z : E, ⟪Z, u⟫_ℝ = 0 ∧ ∀ k, ∃ b, 0 < ⟪pt k b, Z⟫_ℝ := by
  have ev : ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ k, k ≠ i0 → ∃ b, 0 < ⟪pt k b, X + e • Y⟫_ℝ := by
    rw [Filter.eventually_all]
    intro k
    by_cases hk : k = i0
    · exact Filter.Eventually.of_forall fun _ h => absurd hk h
    obtain ⟨b, hb⟩ := h k hk
    have hc : Continuous fun e : ℝ => ⟪pt k b, X + e • Y⟫_ℝ := by fun_prop
    have := (hc.tendsto 0).eventually (lt_mem_nhds (a := 0) (by simpa using hb))
    filter_upwards [nhdsWithin_le_nhds this] with e he _ using ⟨b, he⟩
  obtain ⟨e, he, hpos⟩ := (ev.and self_mem_nhdsWithin).exists
  refine ⟨X + e • Y, by rw [inner_add_left, real_inner_smul_left, hX, hY]; simp, fun k => ?_⟩
  by_cases hk : k = i0
  · subst hk
    refine ⟨b0, ?_⟩
    rw [inner_add_right, real_inner_smul_right]
    have := mul_pos (show (0 : ℝ) < e from hpos) h1
    linarith
  · exact he k hk

/-- **Four quadrants do not cover.** -/
theorem Crosses.escape [Fintype ι] (h : Crosses u pt) (h4 : Fintype.card ι ≤ 4) (i0 : ι) :
    ∃ X : E, ⟪X, u⟫_ℝ = 0 ∧ ∀ k, ∃ b, 0 < ⟪pt k b, X⟫_ℝ := by
  classical
  set P := pt i0 false - u with hP
  set Q := pt i0 true - u with hQ
  have hu : u ≠ 0 := by rintro rfl; simpa using h.unit
  have P0 : P ≠ 0 := sub_ne_zero.2 (h.ne _ _)
  have Q0 : Q ≠ 0 := sub_ne_zero.2 (h.ne _ _)
  have Pu : ⟪P, u⟫_ℝ = 0 := by rw [hP, inner_sub_left, h.height, h.unit, sub_self]
  have Qu : ⟪Q, u⟫_ℝ = 0 := by rw [hQ, inner_sub_left, h.height, h.unit, sub_self]
  have uP := symm0 Pu
  have uQ := symm0 Qu
  have PQ : ⟪P, Q⟫_ℝ = 0 := by
    rw [hP, inner_sub_left, uQ, hQ, inner_sub_right, h.cross, h.height]; norm_num
  have ef : pt i0 false = u + P := by rw [hP]; abel
  have et : pt i0 true = u + Q := by rw [hQ]; abel
  have PP : 0 < ⟪P, P⟫_ℝ := real_inner_self_pos.2 P0
  have QQ : 0 < ⟪Q, Q⟫_ℝ := real_inner_self_pos.2 Q0
  have fP : ⟪pt i0 false, P⟫_ℝ = ⟪P, P⟫_ℝ := by rw [ef, inner_add_left, uP, zero_add]
  have fQ : ⟪pt i0 false, Q⟫_ℝ = 0 := by rw [ef, inner_add_left, uQ, zero_add, PQ]
  have tQ : ⟪pt i0 true, Q⟫_ℝ = ⟪Q, Q⟫_ℝ := by rw [et, inner_add_left, uQ, zero_add]
  have tP : ⟪pt i0 true, P⟫_ℝ = 0 := by rw [et, inner_add_left, uP, zero_add, symm0 PQ]
  let f : Fin 4 → E := ![P, Q, -P, -Q]
  by_cases key : ∃ m, ∀ k, k ≠ i0 → ∃ b, 0 < ⟪pt k b, f m⟫_ℝ
  · obtain ⟨m, hm⟩ := key
    fin_cases m
    · exact nudge (Y := P) Pu Pu hm (b0 := false) (show 0 ≤ ⟪pt i0 false, P⟫_ℝ from (fP ▸ PP).le) (fP ▸ PP)
    · exact nudge (Y := Q) Qu Qu hm (b0 := true) (show 0 ≤ ⟪pt i0 true, Q⟫_ℝ from (tQ ▸ QQ).le) (tQ ▸ QQ)
    · exact nudge (Y := Q) (X := -P) (by rw [inner_neg_left, Pu, neg_zero]) Qu hm (b0 := true)
        (by rw [inner_neg_right, tP, neg_zero]) (tQ ▸ QQ)
    · exact nudge (Y := P) (X := -Q) (by rw [inner_neg_left, Qu, neg_zero]) Pu hm (b0 := false)
        (by rw [inner_neg_right, fQ, neg_zero]) (fP ▸ PP)
  · exfalso
    push Not at key
    choose g g1 g2 using key
    have inj : Function.Injective fun m => (⟨g m, g1 m⟩ : {k // k ≠ i0}) := by
      intro m m' e
      by_contra hne
      have e : g m = g m' := congrArg Subtype.val e
      set k := g m with hk
      have b1 := g2 m
      have b2 := g2 m'
      rw [← e] at b2
      rw [← hk] at b1
      have hki : k ≠ i0 := g1 m
      have nP : ∀ b, ⟪pt k b, P⟫_ℝ ≠ 0 := fun b e => P0 (h.skew k i0 hki b true P Pu e tP)
      have nQ : ∀ b, ⟪pt k b, Q⟫_ℝ ≠ 0 := fun b e => Q0 (h.skew k i0 hki b false Q Qu e fQ)
      -- coordinates of the two arrows of `k` along `P` and `Q`
      have co : ∀ b, ∃ α β : ℝ, pt k b - u = α • P + β • Q := fun b =>
        mem_span_pair P0 Q0 hu PQ uP uQ (by
          rw [inner_sub_right, h.unit, real_inner_comm, h.height, sub_self])
      obtain ⟨α, β, c0⟩ := co false
      obtain ⟨γ, δ, c1⟩ := co true
      have c0' : pt k false = u + (α • P + β • Q) := by rw [← c0]; abel
      have c1' : pt k true = u + (γ • P + δ • Q) := by rw [← c1]; abel
      have QP := symm0 PQ
      have p0 : ⟪pt k false, P⟫_ℝ = α * ⟪P, P⟫_ℝ := by
        rw [c0', inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, uP, QP]; ring
      have p1 : ⟪pt k true, P⟫_ℝ = γ * ⟪P, P⟫_ℝ := by
        rw [c1', inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, uP, QP]; ring
      have q0 : ⟪pt k false, Q⟫_ℝ = β * ⟪Q, Q⟫_ℝ := by
        rw [c0', inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, uQ, PQ]; ring
      have q1 : ⟪pt k true, Q⟫_ℝ = δ * ⟪Q, Q⟫_ℝ := by
        rw [c1', inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, uQ, PQ]; ring
      have cr1 : α * γ * ⟪P, P⟫_ℝ + β * δ * ⟪Q, Q⟫_ℝ = 0 := by
        have h1 := h.cross k
        rw [c0', c1'] at h1
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, uP, uQ,
          Pu, Qu, PQ, QP, h.unit] at h1
        linear_combination h1
      have a0 : α ≠ 0 := fun e => nP false (by rw [p0, e, zero_mul])
      have a1 : γ ≠ 0 := fun e => nP true (by rw [p1, e, zero_mul])
      have a2 : β ≠ 0 := fun e => nQ false (by rw [q0, e, zero_mul])
      have a3 : δ ≠ 0 := fun e => nQ true (by rw [q1, e, zero_mul])
      -- what a bad direction says
      have sP : ∀ X, X = P → (∀ b, ⟪pt k b, X⟫_ℝ ≤ 0) → α < 0 ∧ γ < 0 := by
        rintro _ rfl hb
        have h0 := hb false; have h1 := hb true
        rw [p0] at h0; rw [p1] at h1
        exact ⟨lt_of_le_of_ne (nonpos_of_mul_nonpos_left h0 PP) a0,
          lt_of_le_of_ne (nonpos_of_mul_nonpos_left h1 PP) a1⟩
      have sP' : ∀ X, X = -P → (∀ b, ⟪pt k b, X⟫_ℝ ≤ 0) → 0 < α ∧ 0 < γ := by
        rintro _ rfl hb
        have h0 := hb false; have h1 := hb true
        rw [inner_neg_right, p0, neg_nonpos] at h0; rw [inner_neg_right, p1, neg_nonpos] at h1
        exact ⟨lt_of_le_of_ne (nonneg_of_mul_nonneg_left h0 PP) a0.symm,
          lt_of_le_of_ne (nonneg_of_mul_nonneg_left h1 PP) a1.symm⟩
      have sQ : ∀ X, X = Q → (∀ b, ⟪pt k b, X⟫_ℝ ≤ 0) → β < 0 ∧ δ < 0 := by
        rintro _ rfl hb
        have h0 := hb false; have h1 := hb true
        rw [q0] at h0; rw [q1] at h1
        exact ⟨lt_of_le_of_ne (nonpos_of_mul_nonpos_left h0 QQ) a2,
          lt_of_le_of_ne (nonpos_of_mul_nonpos_left h1 QQ) a3⟩
      have sQ' : ∀ X, X = -Q → (∀ b, ⟪pt k b, X⟫_ℝ ≤ 0) → 0 < β ∧ 0 < δ := by
        rintro _ rfl hb
        have h0 := hb false; have h1 := hb true
        rw [inner_neg_right, q0, neg_nonpos] at h0; rw [inner_neg_right, q1, neg_nonpos] at h1
        exact ⟨lt_of_le_of_ne (nonneg_of_mul_nonneg_left h0 QQ) a2.symm,
          lt_of_le_of_ne (nonneg_of_mul_nonneg_left h1 QQ) a3.symm⟩
      have rP : ∀ {s : Fin 4}, (∀ b, ⟪pt k b, f s⟫_ℝ ≤ 0) → (s = 0 ∧ α < 0 ∧ γ < 0) ∨
          (s = 1 ∧ β < 0 ∧ δ < 0) ∨ (s = 2 ∧ 0 < α ∧ 0 < γ) ∨ (s = 3 ∧ 0 < β ∧ 0 < δ) := by
        intro s hs
        fin_cases s
        · exact Or.inl ⟨rfl, sP _ rfl hs⟩
        · exact Or.inr (Or.inl ⟨rfl, sQ _ rfl hs⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, sP' _ rfl hs⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, sQ' _ rfl hs⟩))
      have no : 0 < α * γ → 0 < β * δ → False := fun h1 h2 => by
        have := mul_pos h1 PP; have := mul_pos h2 QQ; linarith
      rcases rP b1 with ⟨r, x1, x2⟩ | ⟨r, x1, x2⟩ | ⟨r, x1, x2⟩ | ⟨r, x1, x2⟩ <;>
        rcases rP b2 with ⟨r', y1, y2⟩ | ⟨r', y1, y2⟩ | ⟨r', y1, y2⟩ | ⟨r', y1, y2⟩ <;>
        first
          | exact hne (r.trans r'.symm)
          | linarith
          | (refine no ?_ ?_ <;>
              first | exact mul_pos_of_neg_of_neg (by assumption) (by assumption)
                    | exact mul_pos (by assumption) (by assumption))
    have := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq] at this
    omega

/-- **A vertex.**  If all `e k` are on the positive side of `X0`, some `X` has value 1 on two of them and at
least 1 on all. -/
theorem vertex [Fintype ι] {e : ι → E}
    (ne : ∀ k, cr u (e k) ≠ 0)
    (skew : ∀ i j, i ≠ j → ∀ d, ⟪d, u⟫_ℝ = 0 → ⟪e i, d⟫_ℝ = 0 → ⟪e j, d⟫_ℝ = 0 → d = 0)
    {i0 i1 : ι} (h01 : i0 ≠ i1) {X0 : E} (h0 : ⟪X0, u⟫_ℝ = 0) (hpos : ∀ k, 0 < ⟪e k, X0⟫_ℝ) :
    ∃ i j, i ≠ j ∧ ∃ X : E, ⟪X, u⟫_ℝ = 0 ∧ ⟪e i, X⟫_ℝ = 1 ∧ ⟪e j, X⟫_ℝ = 1 ∧ ∀ k, 1 ≤ ⟪e k, X⟫_ℝ := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun k => ⟪e k, X0⟫_ℝ) ⟨i0, Finset.mem_univ _⟩
  set m := ⟪e i, X0⟫_ℝ with hm
  have m0 : 0 < m := hpos i
  set X1 := m⁻¹ • X0 with hX1
  have x1u : ⟪X1, u⟫_ℝ = 0 := by rw [hX1, real_inner_smul_left, h0, mul_zero]
  have x1i : ⟪e i, X1⟫_ℝ = 1 := by rw [hX1, real_inner_smul_right, ← hm, inv_mul_cancel₀ m0.ne']
  have x1k : ∀ k, 1 ≤ ⟪e k, X1⟫_ℝ := fun k => by
    rw [hX1, real_inner_smul_right, inv_mul_eq_div, one_le_div m0]; exact hi k (Finset.mem_univ _)
  clear_value X1
  obtain ⟨d, d0, du, di, k1, hk1⟩ : ∃ d : E, d ≠ 0 ∧ ⟪d, u⟫_ℝ = 0 ∧ ⟪e i, d⟫_ℝ = 0 ∧ ∃ k, ⟪e k, d⟫_ℝ < 0 := by
    obtain ⟨k, hk⟩ : ∃ k, k ≠ i := by
      by_cases h : i0 = i
      · exact ⟨i1, fun h' => h01 (h.trans h'.symm)⟩
      · exact ⟨i0, h⟩
    have hd := cr_left u (e i)
    have hd' := symm0 (cr_right u (e i))
    have hne : ⟪e k, cr u (e i)⟫_ℝ ≠ 0 := fun h => ne i (skew k i hk _ hd h hd')
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨_, ne i, hd, hd', k, h⟩
    · exact ⟨-cr u (e i), neg_ne_zero.2 (ne i), by rw [inner_neg_left, hd, neg_zero],
        by rw [inner_neg_right, hd', neg_zero], k, by rw [inner_neg_right]; linarith⟩
  let T : ι → ℝ := fun k => (⟪e k, X1⟫_ℝ - 1) / (-⟪e k, d⟫_ℝ)
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun k => ⟪e k, d⟫_ℝ < 0) T
    ⟨k1, by simpa using hk1⟩
  have hj : ⟪e j, d⟫_ℝ < 0 := by simpa using hj
  have tj : 0 ≤ T j := div_nonneg (sub_nonneg.2 (x1k j)) (by linarith)
  have hv : ∀ k, ⟪e k, X1 + T j • d⟫_ℝ = ⟪e k, X1⟫_ℝ + T j * ⟪e k, d⟫_ℝ := fun k => by
    rw [inner_add_right, real_inner_smul_right]
  refine ⟨i, j, ?_, X1 + T j • d, by rw [inner_add_left, real_inner_smul_left, x1u, du]; simp, ?_, ?_, ?_⟩
  · rintro rfl; rw [di] at hj; exact lt_irrefl _ hj
  · rw [hv, x1i, di]; ring
  · rw [hv]; simp only [T]; field_simp [hj.ne]; ring
  · intro k
    rw [hv]
    by_cases hk : ⟪e k, d⟫_ℝ < 0
    · have h1 := hmin k (by simpa using hk)
      have h2 : T k * -⟪e k, d⟫_ℝ = ⟪e k, X1⟫_ℝ - 1 := div_mul_cancel₀ _ (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ -⟪e k, d⟫_ℝ by linarith)]
    · nlinarith [mul_nonneg tj (not_lt.1 hk), x1k k]

/-- **Two to four mistakes in general position**: a direction `v` at right angles to a ray of one mistake and
a ray of another that closes all the others. -/
theorem Crosses.direction [Fintype ι] (h : Crosses u pt) (h4 : Fintype.card ι ≤ 4) {i0 i1 : ι}
    (h01 : i0 ≠ i1) : ∃ i j, i ≠ j ∧ ∃ b b' v, v ≠ 0 ∧ ⟪pt i b, v⟫_ℝ = 0 ∧ ⟪pt j b', v⟫_ℝ = 0 ∧
      ∀ k, Closed v (pt k false) (pt k true) := by
  have hu : u ≠ 0 := by rintro rfl; simpa using h.unit
  obtain ⟨X0, x0, hX0⟩ := h.escape h4 i0
  choose b hb using hX0
  obtain ⟨i, j, hij, X, xu, xi, xj, xk⟩ := vertex (u := u) (e := fun k => pt k (b k))
    (fun k e => by
      obtain ⟨r, hr⟩ := par_of_cr hu e
      have h1 := h.height k (b k)
      rw [hr, real_inner_smul_left, h.unit, mul_one] at h1
      exact h.ne k (b k) (by rw [hr, h1, one_smul]))
    (fun i j hij d => h.skew i j hij _ _ d) h01 x0 hb
  refine ⟨i, j, hij, b i, b j, X - u, ?_, ?_, ?_, fun k => ?_⟩
  · intro e
    have : ⟪X - u, u⟫_ℝ = -1 := by rw [inner_sub_left, xu, h.unit]; norm_num
    rw [e, inner_zero_left] at this; norm_num at this
  · rw [inner_sub_right, xi, h.height, sub_self]
  · rw [inner_sub_right, xj, h.height, sub_self]
  · have hc := h.cross k
    have hk := xk k
    cases hbk : b k <;> simp only [hbk] at hk
    · exact closed_of_far h.unit (h.height _ _) (h.height _ _) hc xu hk
    · exact (closed_of_far h.unit (h.height _ _) (h.height _ _) (by rw [real_inner_comm]; exact hc) xu hk).symm

end ForcedOne
