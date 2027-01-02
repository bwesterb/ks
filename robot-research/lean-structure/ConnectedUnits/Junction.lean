import TwoForests.Forests

/-!
# Products of turns with an integral matrix between them

A general form of the step "W between two D": a row that is large outside the slot `a`, an **arbitrary** integral orthogonal matrix `N`, and a nonintegral turn at the slot `r`
of the next frame.  If `1 - N a r ^ 2` is a unit (the squared sine of the angle between the two pivots), nothing cancels.
-/

open Matrix IntegralTurns TwoForests

namespace ConnectedUnits

variable {K : Type*} [Field K] {P : ValuationSubring K}

theorem two_others : ∀ a : Fin 3, ∃ w c : Fin 3, w ≠ a ∧ c ≠ a ∧ w ≠ c := by decide

theorem junction {X N M : M3 K} (hX : X * Xᵀ = 1) (hN : N * Nᵀ = 1) (hM : M * Mᵀ = 1) {a r t : Fin 3} {g : P.ValueGroup} (g1 : 1 < g) {i : Fin 3}
    (b : Big P (X i) a g) (iN : Int P N) (u : P.valuation (1 - N a r ^ 2) = 1) (pM : IsPivot M r t) (nM : ¬Int P M) : Big P ((X * N * M) i) t (g * TwoForests.height P M) := by
  obtain ⟨w, c, wa, ca, wc⟩ := two_others a
  obtain ⟨o, o', or, or', oo⟩ := two_others r
  have g0 : 0 < g := lt_trans zero_lt_one g1
  have h1 : 1 < TwoForests.height P M := lt_of_not_ge fun h => nM (int_iff.2 h)
  have hs : ∀ l, l ≠ r → ∀ j, j ≠ t → P.valuation (M l j) = TwoForests.height P M := fun l hl j hj => (entry_height hM pM nM hl hj).1
  set h := TwoForests.height P M with hh
  have h0 : 0 < h := lt_trans zero_lt_one h1
  have iN' : ∀ i j, P.valuation (N i j) ≤ 1 := fun i j => mem_iff.1 (iN i j)
  have le : ∀ l, P.valuation (X i l) ≤ g := fun l => by
    by_cases e : l = a
    · rw [e]; exact b.1.le
    · exact (b.2 l e).le
  have q : ∀ j, (X * N) i j = X i a * N a j + X i w * N w j + X i c * N c j := fun j => by rw [mul_apply, sum3 (Ne.symm wa) ca (Ne.symm wc)]
  have qle : ∀ j, P.valuation ((X * N) i j) ≤ g := fun j => by
    rw [mul_apply]; refine Valuation.map_sum_le _ fun l _ => ?_
    rw [map_mul]; exact (mul_le_of_le_one_right' (iN' l j)).trans (le l)
  have rowX := row_one hX i (Ne.symm wa) ca (Ne.symm wc)
  have colr : N a r ^ 2 + N w r ^ 2 + N c r ^ 2 = 1 := by
    have := row_one (M := Nᵀ) (by rw [transpose_transpose]; exact mul_eq_one_comm.1 hN) r (Ne.symm wa) ca (Ne.symm wc)
    simpa only [transpose_apply] using this
  -- the coordinate at the next pivot is large
  have vr : P.valuation ((X * N) i r) = g := by
    set A := X i w * N w r with hA
    set B := X i c * N c r with hB
    have lA : P.valuation A ≤ g := by rw [hA, map_mul]; exact (mul_le_of_le_one_right' (iN' w r)).trans (le w)
    have lB : P.valuation B ≤ g := by rw [hB, map_mul]; exact (mul_le_of_le_one_right' (iN' c r)).trans (le c)
    have key : (A + B) * (A - B) = X i w ^ 2 * (1 - N a r ^ 2) - (1 - X i a ^ 2) * N c r ^ 2 := by
      rw [hA, hB]; linear_combination X i w ^ 2 * colr + N c r ^ 2 * (-rowX)
    have v1 : P.valuation ((A + B) * (A - B)) = g ^ 2 := by
      have a1 : P.valuation (X i w ^ 2 * (1 - N a r ^ 2)) = g ^ 2 := by rw [map_mul, u, mul_one, map_pow, b.2 w wa]
      rw [key, Valuation.map_sub_eq_of_lt_left, a1]
      rw [a1, map_mul, map_pow]
      have s : P.valuation (1 - X i a ^ 2) < g ^ 2 :=
        Valuation.map_sub_lt _ (by rw [map_one]; exact one_lt_pow₀ g1 two_ne_zero) (by rw [map_pow]; exact pow_lt_pow_left₀ b.1 zero_le two_ne_zero)
      exact (mul_le_of_le_one_right' (pow_le_one₀ zero_le (iN' c r))).trans_lt s
    have vs : P.valuation (A + B) = g := by
      refine le_antisymm (Valuation.map_add_le _ lA lB) ?_
      by_contra lt; push Not at lt
      rw [map_mul, sq] at v1
      exact absurd v1 (ne_of_lt ((mul_le_mul_right (Valuation.map_sub_le (v := P.valuation) lA lB) _).trans_lt (mul_lt_mul_of_pos_right lt g0)))
    have e : (X * N) i r = (A + B) + X i a * N a r := by rw [q]; ring
    rw [e, Valuation.map_add_eq_of_lt_left, vs]
    rw [vs, map_mul]; exact (mul_le_of_le_one_right' (iN' a r)).trans_lt b.1
  have rowQ := row_one (orth_mul hX hN) i (Ne.symm or) or' (Ne.symm oo)
  have pm : ∀ j, (X * N * M) i j = (X * N) i r * M r j + (X * N) i o * M o j + (X * N) i o' * M o' j := fun j => by rw [mul_apply, sum3 (Ne.symm or) or' (Ne.symm oo)]
  constructor
  · have : P.valuation (M r t) = 1 := by rcases pM.unit with e | e <;> rw [e] <;> simp
    rw [pm, pM.col o or, pM.col o' or', mul_zero, mul_zero, add_zero, add_zero, map_mul, this, mul_one, vr]
    exact lt_mul_of_one_lt_right g0 h1
  · intro j hj
    rw [pm, pM.row j hj, mul_zero, zero_add]
    set A := (X * N) i o * M o j with hA
    set B := (X * N) i o' * M o' j with hB
    have lA : P.valuation A ≤ g * h := by rw [hA, map_mul, hs o or j hj]; exact mul_le_mul_left (qle o) _
    have lB : P.valuation B ≤ g * h := by rw [hB, map_mul, hs o' or' j hj]; exact mul_le_mul_left (qle o') _
    have colM : M o j ^ 2 + M o' j ^ 2 = 1 := by
      have t' := row_one (M := Mᵀ) (by rw [transpose_transpose]; exact mul_eq_one_comm.1 hM) j (Ne.symm or) or' (Ne.symm oo)
      simp only [transpose_apply] at t'
      rw [pM.row j hj] at t'; linear_combination t'
    have key : (A + B) * (A - B) = M o' j ^ 2 * (X * N) i r ^ 2 + ((X * N) i o ^ 2 - M o' j ^ 2) := by
      rw [hA, hB]; linear_combination (X * N) i o ^ 2 * colM - M o' j ^ 2 * rowQ
    have gh0 : 0 < g * h := mul_pos g0 h0
    have v1 : P.valuation ((A + B) * (A - B)) = (g * h) ^ 2 := by
      have a1 : P.valuation (M o' j ^ 2 * (X * N) i r ^ 2) = (g * h) ^ 2 := by rw [map_mul, map_pow, map_pow, hs o' or' j hj, vr, ← mul_pow, mul_comm]
      have g2 : g ^ 2 < (g * h) ^ 2 := pow_lt_pow_left₀ (lt_mul_of_one_lt_right g0 h1) zero_le two_ne_zero
      have h2 : h ^ 2 < (g * h) ^ 2 := pow_lt_pow_left₀ (lt_mul_of_one_lt_left h0 g1) zero_le two_ne_zero
      rw [key, Valuation.map_add_eq_of_lt_left, a1]
      rw [a1]; exact Valuation.map_sub_lt _ (by rw [map_pow]; exact (pow_le_pow_left₀ zero_le (qle o) 2).trans_lt g2) (by rw [map_pow, hs o' or' j hj]; exact h2)
    refine le_antisymm (Valuation.map_add_le _ lA lB) ?_
    by_contra lt; push Not at lt
    rw [map_mul, sq] at v1
    exact absurd v1 (ne_of_lt ((mul_le_mul_right (Valuation.map_sub_le (v := P.valuation) lA lB) _).trans_lt (mul_lt_mul_of_pos_right lt gh0)))

/-- Four integral entries in two rows and two columns make an orthogonal matrix integral. -/
theorem int_of_four {M : M3 K} (hM : M * Mᵀ = 1) {a b c d : Fin 3} (ab : a ≠ b) (cd : c ≠ d) (h1 : M a c ∈ P) (h2 : M a d ∈ P) (h3 : M b c ∈ P) (h4 : M b d ∈ P) : Int P M := by
  have root : ∀ {z : K}, z ^ 2 ∈ P → z ∈ P := fun {z} h => by
    rw [← P.valuation_le_one_iff] at h ⊢
    rw [map_pow] at h; exact (pow_le_one_iff_of_nonneg zero_le two_ne_zero).1 h
  obtain ⟨e, e1, e2, e3⟩ := third a b ab
  obtain ⟨f, f1, f2, f3⟩ := third c d cd
  have row : ∀ i, M i c ∈ P → M i d ∈ P → M i f ∈ P := fun i h k => root (by
    rw [show M i f ^ 2 = 1 - M i c ^ 2 - M i d ^ 2 by linear_combination row_one hM i cd f1 f2]
    exact sub_mem (sub_mem P.one_mem (pow_mem h 2)) (pow_mem k 2))
  have col : ∀ j, M a j ∈ P → M b j ∈ P → M e j ∈ P := fun j h k => root (by
    have t := row_one (M := Mᵀ) (by rw [transpose_transpose]; exact mul_eq_one_comm.1 hM) j ab e1 e2
    simp only [transpose_apply] at t
    rw [show M e j ^ 2 = 1 - M a j ^ 2 - M b j ^ 2 by linear_combination t]
    exact sub_mem (sub_mem P.one_mem (pow_mem h 2)) (pow_mem k 2))
  have ha : ∀ j, M a j ∈ P := fun j => by rcases f3 j with rfl | rfl | rfl; exacts [h1, h2, row a h1 h2]
  have hb : ∀ j, M b j ∈ P := fun j => by rcases f3 j with rfl | rfl | rfl; exacts [h3, h4, row b h3 h4]
  intro i j
  rcases e3 i with rfl | rfl | rfl; exacts [ha j, hb j, col j (ha j) (hb j)]

/-! ### Continuing along a path -/

variable {V Φ : Type} {Y : System K V Φ}

/-- A row of the transition matrix from `X` to `G` is large outside the slot of `v`. -/
def Large (Y : System K V Φ) (P : ValuationSubring K) (X G : Φ) (v : V) : Prop := ∃ i g, 1 < g ∧ Big P (Y.trans X G i) (Y.slot G v) g

/-- After `X`, a nonintegral turn at `p` from `F` gives a large row. -/
def Start (Y : System K V Φ) (P : ValuationSubring K) (X F : Φ) (p : V) : Prop := ∀ G, Y.mem p F → Y.mem p G → ¬Y.Rel P F G → Large Y P X G p

theorem Large.not_rel {X G : Φ} {v : V} (h : Large Y P X G v) : ¬Y.Rel P X G := fun r => by
  obtain ⟨i, g, g1, b⟩ := h
  obtain ⟨j, hj⟩ := b.not_mem g1
  exact hj (r i j)

theorem start_rel {X F : Φ} (h : Y.Rel P X F) (p : V) : Start Y P X F p := fun G a b n => by
  obtain ⟨i, hi⟩ := big_start (Y.trans_orth X F) h (Y.trans_orth F G) (Y.pivot a b) n
  rw [Y.trans_mul] at hi; exact ⟨i, _, one_lt_dist n, hi⟩

theorem Large.start {X F : Φ} {u p : V} (h : Large Y P X F u) (hu : Y.mem u F) (up : u ≠ p) : Start Y P X F p := fun G a b n => by
  obtain ⟨i, g, g1, hi⟩ := h
  refine ⟨i, _, one_lt_mul_of_lt_of_le' g1 (one_lt_dist n).le, ?_⟩
  rw [← Y.trans_mul X F G, row_mul]
  exact hi.step (fun k => up (Y.inj F u p hu a k)) (Y.pivot a b) (one_lt_dist n) fun i j hi hj => (entry_height (Y.trans_orth F G) (Y.pivot a b) n hi hj).1

/-- The junction of two paths whose ends are at distance zero and whose pivots `e`, `p` have a squared sine that is a unit. -/
theorem Large.junction {X F F' : Φ} {e p : V} (h : Large Y P X F e) (r : Y.Rel P F F') (u : P.valuation (1 - Y.trans F F' (Y.slot F e) (Y.slot F' p) ^ 2) = 1) :
    Start Y P X F' p := fun G a b n => by
  obtain ⟨i, g, g1, hi⟩ := h
  have := ConnectedUnits.junction (Y.trans_orth X F) (Y.trans_orth F F') (Y.trans_orth F' G) g1 hi r u (Y.pivot a b) n
  rw [Y.trans_mul, Y.trans_mul] at this
  exact ⟨i, _, one_lt_mul_of_lt_of_le' g1 (one_lt_dist n).le, this⟩

/-- Along a path of nonintegral turns. -/
theorem Start.along {X F G : Φ} {p q : V} (h : Start Y P X F p) (c : Chain Y.mem (Y.Rel P) p q F G) : Large Y P X G q ∧ Y.mem q G := by
  induction c with
  | one a b n => exact ⟨h _ a b n, b⟩
  | snoc _ ne a b n ih =>
    obtain ⟨k, m⟩ := ih h
    exact ⟨k.start m ne.symm _ a b n, b⟩

/-- **Along a path whose pivots alternate between `D` and `W`**, with nonintegral turns at `D` and integral turns at `W`. -/
theorem Start.alternate {L : V → Lab} {X F G : Φ} {p q : V} (h : Start Y P X F p) (hp : L p = .D)
    (dw : ∀ u v F, Y.mem u F → Y.mem v F → u ≠ v → (L u).IsRow → (L v).IsRow → (L u = .D → L v = .W) ∧ (L u = .W → L v = .D))
    (hD : ∀ v F G, F ≠ G → Y.mem v F → Y.mem v G → L v = .D → ¬Y.Rel P F G) (hW : ∀ v F G, Y.mem v F → Y.mem v G → L v = .W → Y.Rel P F G)
    (sine : ∀ d w e F G, F ≠ G → Y.mem d F → Y.mem w F → Y.mem w G → Y.mem e G → L d = .D → L w = .W → L e = .D → P.valuation (1 - Y.trans F G (Y.slot F d) (Y.slot G e) ^ 2) = 1)
    (c : Chain (inc Y.mem (side L) true) Eq p q F G) : Y.mem q G ∧ (L q).IsRow ∧
      (L q = .D ∧ Large Y P X G q ∨ L q = .W ∧ ∃ E a, L a = .D ∧ Y.mem a E ∧ Y.mem q E ∧ E ≠ G ∧ Y.Rel P E G ∧ Large Y P X E a) := by
  induction c with
  | one a b n => exact ⟨b.2, side_true.1 b.1, Or.inl ⟨hp, h _ a.2 b.2 (hD _ _ _ n a.2 b.2 hp)⟩⟩
  | @snoc q v F G H c ne a b n ih =>
    obtain ⟨m, rq, k⟩ := ih h
    have rv := side_true.1 a.1
    obtain ⟨d1, d2⟩ := dw q v G m a.2 ne.symm rq rv
    refine ⟨b.2, rv, ?_⟩
    rcases k with ⟨lq, k⟩ | ⟨lq, E, e, le, eE, qE, EG, r, k⟩
    · exact Or.inr ⟨d1 lq, G, q, lq, m, a.2, n, hW v G H a.2 b.2 (d1 lq), k⟩
    · have lv := d2 lq
      exact Or.inl ⟨lv, k.junction r (sine e q v E G EG eE qE m a.2 le lq lv) H a.2 b.2 (hD v G H n a.2 b.2 lv)⟩

end ConnectedUnits
