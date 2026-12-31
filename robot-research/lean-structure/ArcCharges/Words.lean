import ArcCharges.Prices
import HalfTurn.Pentagon

/-!
# Mixed words of arcs A and B around a ring of any length

At each ray of a closed ring `r 0, ..., r (m - 1)` one of the two arcs is chosen (`w i = true`: B).  The frames `g i` of the edges are turned one
into the next; the word gives a permutation `spin w m` of the three axes.

* `quarter_of_moves`: if the permutation moves some axis, the arcs together are at least 90 degrees;
* `half_of_moves`: if it moves all three axes, at least 180 degrees; `half_lt`: more, if the rays are different and no three rays in a row are
  orthogonal.

B5 is the word `BBBBB`.  The bounds 180 degrees come from HalfTurn (060b).
-/

open scoped InnerProductSpace
open TriangleRules BowTies FrameRings Real

namespace ArcCharges

/-- The permutation of the three slots along the first `k` letters.  Slots: 0 the first ray of the edge, 1 the second, 2 the third axis; A
exchanges 0 and 1, B is `0 → 2 → 1 → 0`. -/
def spin (w : ℕ → Bool) : ℕ → Equiv.Perm (Fin 3)
  | 0 => 1
  | k + 1 => HalfTurn.mapAB (!w k) * spin w k

/-- The arc at the ray `r (i + 1)`: A or B. -/
noncomputable def arcOf (r : ℕ → E) (w : ℕ → Bool) (i : ℕ) : ℝ :=
  if w i then π / 2 - lineAngle (r i) (r (i + 2)) else lineAngle (r i) (r (i + 2))

/-- A closed ring of right angles, written with period `m`. -/
structure Closed (m : ℕ) (r : ℕ → E) : Prop where
  per : ∀ i, r (i + m) = r i
  ne_zero : ∀ i, r i ≠ 0
  orth : ∀ i, ⟪r i, r (i + 1)⟫_ℝ = 0

variable {m : ℕ} {r : ℕ → E} {w : ℕ → Bool}

theorem ainv {S : Type*} (p : Equiv.Perm S) (j : S) : p (p⁻¹ j) = j := p.apply_symm_apply j

theorem not_parallel_of_orth {a b : E} (hb : b ≠ 0) (h : ⟪a, b⟫_ℝ = 0) : ¬Parallel a b := by
  rintro ⟨s, rfl⟩
  rw [real_inner_smul_right] at h
  rcases mul_eq_zero.1 h with h | h
  · rw [h, zero_smul] at hb; exact hb rfl
  · rw [inner_self_eq_zero.1 h, smul_zero] at hb; exact hb rfl

/-- The frames of the edges, a function of the edge. -/
theorem Closed.frames (h : Closed m r) : ∃ g : ℕ → Fin 3 → E, (∀ i, IsAxes (g i)) ∧ (∀ i, g i 0 = r i) ∧ (∀ i, g i 1 = r (i + 1)) ∧
    ∀ i, g (i + m) = g i := by
  have : ∀ a b : E, ∃ n : E, a ≠ 0 → b ≠ 0 → ⟪a, b⟫_ℝ = 0 → n ≠ 0 ∧ ⟪n, a⟫_ℝ = 0 ∧ ⟪n, b⟫_ℝ = 0 := fun a b => by
    by_cases k : a ≠ 0 ∧ b ≠ 0 ∧ ⟪a, b⟫_ℝ = 0
    · obtain ⟨n, hn⟩ := OneCut.exists_perp2 k.1 fun s hs => not_parallel_of_orth k.2.1 k.2.2 ⟨s, hs⟩
      exact ⟨n, fun _ _ _ => hn⟩
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ k⟩
  choose n hn using this
  refine ⟨fun i => ![r i, r (i + 1), n (r i) (r (i + 1))], fun i => ?_, fun i => rfl, fun i => rfl, fun i => ?_⟩
  · obtain ⟨n0, n1, n2⟩ := hn _ _ (h.ne_zero i) (h.ne_zero (i + 1)) (h.orth i)
    have a := h.orth i
    refine ⟨fun j => ?_, fun j k hjk => ?_⟩
    · fin_cases j
      exacts [h.ne_zero _, h.ne_zero _, n0]
    · fin_cases j <;> fin_cases k <;> first | exact absurd rfl hjk | assumption | rwa [real_inner_comm]
  · simp only [h.per, show i + m + 1 = i + 1 + m by ring]

/-- One letter: the turning from one edge frame to the next is the length of the arc. -/
theorem turning_letter {f g : Fin 3 → E} (hf : IsAxes f) (hg : IsAxes g) (h : f 1 = g 0) (b : Bool) :
    turning f (fun l => g (HalfTurn.mapAB (!b) l)) = if b then π / 2 - lineAngle (f 0) (g 1) else lineAngle (f 0) (g 1) := by
  have h1 : ∀ b, HalfTurn.mapAB b 1 = 0 := by decide
  have s : SameLine (f 1) (g (HalfTurn.mapAB (!b) 1)) := by rw [h1, h]; exact SameLine.refl _
  rw [← turning_eq hf (hg.comp _) (by decide : (1 : Fin 3) ≠ 0) s]
  cases b
  · have : HalfTurn.mapAB (!false) 0 = 1 := by decide
    rw [this]; rfl
  · have : HalfTurn.mapAB (!true) 0 = 2 := by decide
    rw [this]
    simp only [ite_true]
    have e := hg.sum_cosSq (hf.ne_zero 0)
    rw [Fin.sum_univ_three, ← h, cosSq_eq_zero (hf.orth 0 1 (by decide)), zero_add] at e
    rw [lineAngle_eq, lineAngle_eq, ← arcsin_eq_pi_div_two_sub_arccos, arcsin_eq_arccos (sqrt_nonneg _), sq_sqrt (cosSq_nonneg _ _)]
    congr 2; linarith

/-- The axes along the word. -/
theorem word_axes (h : Closed m r) (w : ℕ → Bool) : ∃ g : ℕ → Fin 3 → E, (∀ i, IsAxes (g i)) ∧ (∀ i, g i 0 = r i) ∧ (∀ i, g i 1 = r (i + 1)) ∧
    (∀ i, g (i + m) = g i) ∧ (∀ k, turning (fun l => g k (spin w k l)) (fun l => g (k + 1) (spin w (k + 1) l)) = arcOf r w k) ∧
    ∀ k, ∃ i, SameLine (g k (spin w k i)) (g (k + 1) (spin w (k + 1) i)) := by
  obtain ⟨g, g1, g2, g3, g4⟩ := h.frames
  refine ⟨g, g1, g2, g3, g4, fun k => ?_, fun k => ?_⟩
  · have e : turning (fun l => g k (spin w k l)) (fun l => g (k + 1) (spin w (k + 1) l)) =
        turning (g k) (fun l => g (k + 1) (HalfTurn.mapAB (!w k) l)) := by
      unfold turning
      rw [← Equiv.sum_comp (spin w k) (fun i => lineAngle (g k i) (g (k + 1) (HalfTurn.mapAB (!w k) i)))]
      rfl
    rw [e, turning_letter (g1 k) (g1 (k + 1)) ((g3 k).trans (g2 (k + 1)).symm), g2, g3]; rfl
  · refine ⟨(spin w k)⁻¹ 1, ?_⟩
    have : HalfTurn.mapAB (!w k) 1 = 0 := by cases w k <;> decide
    simp only [spin, Equiv.Perm.mul_apply, ainv, this, g2, g3]
    exact SameLine.refl _

theorem line_step {f g : Fin 3 → E} (hf : IsAxes f) (hg : IsAxes g) (h : ∃ i, SameLine (f i) (g i)) (j : Fin 3) :
    lineAngle (f j) (g j) ≤ turning f g := by
  obtain ⟨i, hi⟩ := h
  by_cases e : i = j
  · subst e
    rw [hi.lineAngle (hf.ne_zero _)]
    unfold turning
    exact div_nonneg (Finset.sum_nonneg fun _ _ => lineAngle_nonneg _ _) (by norm_num)
  · exact (turning_eq hf hg e hi).le

/-- **A word that moves an axis: at least 90 degrees.** -/
theorem quarter_of_moves (h : Closed m r) (hm : 0 < m) {i : Fin 3} (hi : spin w m i ≠ i) :
    π / 2 ≤ ∑ k ∈ Finset.range m, arcOf r w k := by
  obtain ⟨g, g1, -, -, g4, g5, g6⟩ := word_axes h w
  have o : ⟪g 0 (spin w 0 i), g m (spin w m i)⟫_ℝ = 0 := by
    have : g m = g 0 := by have := g4 0; rwa [zero_add] at this
    rw [this]; exact (g1 0).orth _ _ fun e => hi e.symm
  refine (fan_le (y := fun k => g k (spin w k i)) hm o).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← g5]
  exact line_step ((g1 k).comp _) ((g1 (k + 1)).comp _) (g6 k) i

/-- **A word that moves all three axes: at least 180 degrees.** -/
theorem half_of_moves (h : Closed m r) (hs : MovesAll (spin w m)) : π ≤ ∑ k ∈ Finset.range m, arcOf r w k := by
  obtain ⟨g, g1, -, -, g4, g5, g6⟩ := word_axes h w
  have e : g m = g 0 := by have := g4 0; rwa [zero_add] at this
  have := HalfTurn.pi_le_turning m (fun k l => g k (spin w k l)) (fun k _ => (g1 k).comp _) (fun k _ => g6 k) fun i => by
    show ⟪g m (spin w m i), g 0 (spin w 0 i)⟫_ℝ = 0
    rw [e]; exact (g1 0).orth _ _ (hs i)
  simpa only [g5] using this

/-- Two lines of one frame are equal or at right angles. -/
theorem same_or_orth {f g : Fin 3 → E} (hf : IsAxes f) (h : SameFrame f g) (i j : Fin 3) : Parallel (f i) (g j) ∨ ⟪f i, g j⟫_ℝ = 0 := by
  obtain ⟨p, hp⟩ := h
  have := hp (p⁻¹ j)
  rw [ainv] at this
  by_cases e : p⁻¹ j = i
  · rw [e] at this
    obtain ⟨s, -, hs⟩ := this
    exact Or.inl ⟨s, hs⟩
  · right
    rw [real_inner_comm]
    exact this.orth (hf.orth _ _ e)

theorem Closed.mod (h : Closed m r) (i : ℕ) : r i = r (i % m) := by
  conv_lhs => rw [← Nat.mod_add_div i m]
  induction i / m with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← add_assoc, h.per, ih]

theorem two_ne (hm : 3 ≤ m) (k : ℕ) : k % m ≠ (k + 2) % m := fun z => by
  have z : (k + 0) % m = (k + 2) % m := z
  have z : (0 : ℕ) ≡ 2 [MOD m] := Nat.ModEq.add_left_cancel' k z
  have := Nat.le_of_dvd (by norm_num) (Nat.modEq_zero_iff_dvd.1 z.symm)
  omega

/-- **More than 180 degrees**, if the rays of the ring are different and no three in a row are orthogonal. -/
theorem half_lt (h : Closed m r) (hm : 3 ≤ m) (hs : MovesAll (spin w m)) (hd : ∀ i < m, ∀ j < m, i ≠ j → ¬Parallel (r i) (r j))
    (hn : ∀ i, ⟪r i, r (i + 2)⟫_ℝ ≠ 0) : π < ∑ k ∈ Finset.range m, arcOf r w k := by
  obtain ⟨g, g1, g2, g3, g4, g5, g6⟩ := word_axes h w
  have e : g m = g 0 := by have := g4 0; rwa [zero_add] at this
  have m0 : 0 < m := by omega
  have hd' : ∀ i j, i % m ≠ j % m → ¬Parallel (r i) (r j) := by
    intro i j hij
    rw [h.mod i, h.mod j]
    exact hd _ (Nat.mod_lt _ m0) _ (Nat.mod_lt _ m0) hij
  have := HalfTurn.pi_lt_turning m (fun k l => g k (spin w k l)) (fun k _ => (g1 k).comp _) (fun k _ => g6 k) ⟨spin w m, hs, fun i => ?_⟩ ?_
  · simpa only [g5] using this
  · show SameLine (g m (spin w m i)) (g 0 (spin w m i))
    rw [e]; exact SameLine.refl _
  · intro k hk l hl hkl hf
    have hf : SameFrame (g k) (g l) := by
      obtain ⟨p, hp⟩ := hf
      refine ⟨(spin w k)⁻¹.trans (p.trans (spin w l)), fun i => ?_⟩
      have := hp ((spin w k)⁻¹ i)
      simp only [ainv] at this
      exact this
    have a := fun i j => same_or_orth (g1 k) hf i j
    have a00 := a 0 0
    have a01 := a 0 1
    have a10 := a 1 0
    have a11 := a 1 1
    rw [g2, g2] at a00
    rw [g2, g3] at a01
    rw [g3, g2] at a10
    rw [g3, g3] at a11
    have k1 : k % m = k := Nat.mod_eq_of_lt hk
    have l1 : l % m = l := Nat.mod_eq_of_lt hl
    have b00 := a00.resolve_left (hd' _ _ (by omega))
    have b11 := a11.resolve_left (hd' _ _ fun q => hkl (by
      have : k % m = l % m := Nat.ModEq.add_right_cancel' 1 q
      omega))
    by_cases c1 : (k + 1) % m = l % m
    · have q2 : r (l + 1) = r (k + 2) := by
        rw [h.mod (l + 1), h.mod (k + 2)]; congr 1; exact (Nat.ModEq.add_right 1 c1).symm
      rw [q2] at a01
      exact a01.elim (hd' _ _ (two_ne hm k)) (hn k)
    · by_cases c2 : (l + 1) % m = k % m
      · have q2 : r (k + 1) = r (l + 2) := by
          rw [h.mod (k + 1), h.mod (l + 2)]; congr 1; exact (Nat.ModEq.add_right 1 c2).symm
        rw [q2] at a10
        exact a10.elim (hd' _ _ (two_ne hm l).symm) fun o => hn l (by rwa [real_inner_comm])
      · exact no_four (h.ne_zero k) (h.ne_zero (k + 1)) (h.ne_zero l) (h.ne_zero (l + 1)) (h.orth k) b00
          (a10.resolve_left (hd' _ _ c1)) (by rw [real_inner_comm]; exact a01.resolve_left (hd' _ _ fun z => c2 z.symm))
          (by rw [real_inner_comm]; exact b11) (by rw [real_inner_comm]; exact h.orth l)

/-! ### The word `BB...B` and the charge B5 -/

theorem spin_B (n : ℕ) : spin (fun _ => true) (3 * n) = 1 := by
  have h : ∀ k, spin (fun _ => true) (k + 3) = spin (fun _ => true) k := fun k => by
    have e : HalfTurn.mapAB (!true) * (HalfTurn.mapAB (!true) * (HalfTurn.mapAB (!true))) = 1 := by decide
    simp only [spin]
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ _ (HalfTurn.mapAB (!true)), e, one_mul]
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, h, ih]

/-- **`BB...B` moves all three axes exactly if 3 does not divide the length.** -/
theorem spin_B_moves (m : ℕ) : MovesAll (spin (fun _ => true) m) ↔ ¬3 ∣ m := by
  have s1 : MovesAll (HalfTurn.mapAB (!true)) := by decide
  have s2 : MovesAll (HalfTurn.mapAB (!true) * HalfTurn.mapAB (!true)) := by decide
  have s0 : ¬MovesAll (1 : Equiv.Perm (Fin 3)) := by decide
  obtain ⟨q, t, ht, rfl⟩ : ∃ q t, t < 3 ∧ m = 3 * q + t := ⟨m / 3, m % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 3).symm⟩
  interval_cases t
  · rw [add_zero, spin_B]; exact iff_of_false s0 (by omega)
  · refine iff_of_true ?_ (by omega)
    show MovesAll (HalfTurn.mapAB (!true) * spin (fun _ => true) (3 * q))
    rw [spin_B, mul_one]; exact s1
  · refine iff_of_true ?_ (by omega)
    show MovesAll (HalfTurn.mapAB (!true) * (HalfTurn.mapAB (!true) * spin (fun _ => true) (3 * q)))
    rw [spin_B, mul_one]; exact s2

variable {V : Type*} {x : V → E} {c : Charge V}

theorem closed_of (h0 : ∀ i, x (c.at i) ≠ 0) (h : ∀ i, ⟪x (c.at i), x (c.at (i + 1))⟫_ℝ = 0) : Closed c.len fun i => x (c.at i) :=
  ⟨fun i => by rw [c.at_add_len], h0, h⟩

/-- In a ring of five, with rays at distance two on different lines, the rays at distance two are not orthogonal. -/
theorem five_not_orth (m5 : c.len = 5) (h0 : ∀ i, x (c.at i) ≠ 0) (h : ∀ i, ⟪x (c.at i), x (c.at (i + 1))⟫_ℝ = 0)
    (hs : ∀ i, ¬Parallel (x (c.at i)) (x (c.at (i + 2)))) (i : ℕ) : ⟪x (c.at i), x (c.at (i + 2))⟫_ℝ ≠ 0 := by
  intro o
  -- `i`, `i+1`, `i+2` is a base; `i+3` and `i+4` lie in the planes of `i+2` and `i`
  have p5 : c.at (i + 5) = c.at i := by have := c.at_add_len i; rwa [m5] at this
  have p6 : c.at (i + 6) = c.at (i + 1) := by have := c.at_add_len (i + 1); rw [m5] at this; exact this
  have e34 : ⟪x (c.at (i + 3)), x (c.at (i + 4))⟫_ℝ = 0 := h (i + 3)
  have e45 : ⟪x (c.at (i + 4)), x (c.at i)⟫_ℝ = 0 := by have := h (i + 4); rwa [show i + 4 + 1 = i + 5 by ring, p5] at this
  have e23 : ⟪x (c.at (i + 2)), x (c.at (i + 3))⟫_ℝ = 0 := h (i + 2)
  have e01 := h i
  have e12 : ⟪x (c.at (i + 1)), x (c.at (i + 2))⟫_ℝ = 0 := h (i + 1)
  have s30 : ¬Parallel (x (c.at (i + 3))) (x (c.at i)) := by have := hs (i + 3); rwa [show i + 3 + 2 = i + 5 by ring, p5] at this
  have s41 : ¬Parallel (x (c.at (i + 4))) (x (c.at (i + 1))) := by
    have := hs (i + 4); rwa [show i + 4 + 2 = i + 6 by ring, p6] at this
  -- `i+2` and `i+4` are both at right angles to `i+3` and `i`
  exact hs (i + 2) (parallel_of_orth (h0 _) (h0 _) s30 e23 (by rw [real_inner_comm]; exact o) (by rw [real_inner_comm]; exact e34) e45)

theorem arcOf_shift (r : ℕ → E) (h : ∀ i, r (i + m) = r i) (w : ℕ → Bool) (hw : ∀ i, w (i + m) = w i) (i : ℕ) :
    arcOf r w (i + m) = arcOf r w i := by
  unfold arcOf; rw [hw, h, show i + m + 2 = i + 2 + m by ring, h]

theorem lengths_B (hk : c.kind = .B) (hm : 0 < c.len) :
    lengths x c.turns = ∑ i ∈ Finset.range c.len, arcOf (fun i => x (c.at i)) (fun _ => true) i := by
  unfold lengths Charge.turns
  rw [hk]
  simp only [List.map_map]
  rw [← OddRings.sum_shift (f := arcOf (fun i => x (c.at i)) (fun _ => true))
    (arcOf_shift _ (fun i => by rw [c.at_add_len]) _ fun _ => rfl) (c.len - 1), sum_map_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (c.turnAt true i).length x = _
  unfold Turn.length Charge.turnAt arcOf
  simp only [ite_true]
  rw [show i + (c.len - 1) + 2 = i + 1 + c.len by omega, c.at_add_len]

/-- **The price of B5.** -/
theorem cost_B (hk : c.kind = .B) (m5 : c.len = 5) (h0 : ∀ i, x (c.at i) ≠ 0) (h : ∀ i, ⟪x (c.at i), x (c.at (i + 1))⟫_ℝ = 0)
    (hs : ∀ i, ¬Parallel (x (c.at i)) (x (c.at (i + 2)))) : (c.price : ℝ) / 40 * (π / 2) < lengths x c.turns := by
  rw [lengths_B hk (by omega)]
  have hc := closed_of h0 h
  have hc' : ∀ i, c.at (i + 5) = c.at i := fun i => by have := c.at_add_len i; rwa [m5] at this
  have sym : ∀ {a b : E}, a ≠ 0 → b ≠ 0 → ¬Parallel a b → ¬Parallel b a := by
    rintro a b ha hb hn ⟨s, hs⟩
    have s0 : s ≠ 0 := by rintro rfl; rw [zero_smul] at hs; exact ha hs
    exact hn ⟨s⁻¹, by rw [hs, smul_smul, inv_mul_cancel₀ s0, one_smul]⟩
  have := half_lt (w := fun _ => true) hc (by omega) ((spin_B_moves _).2 (by omega)) ?_ (five_not_orth m5 h0 h hs)
  · unfold Charge.price; rw [hk]; push_cast; linarith
  · rw [m5]
    have s1 : ∀ i, ¬Parallel (x (c.at i)) (x (c.at (i + 1))) := fun i => not_parallel_of_orth (h0 _) (h i)
    have s3 : ¬Parallel (x (c.at 3)) (x (c.at 0)) := by have := hs 3; rwa [hc' 0] at this
    have s4 : ¬Parallel (x (c.at 4)) (x (c.at 1)) := by have := hs 4; rwa [show 4 + 2 = 1 + 5 by norm_num, hc'] at this
    have s5 : ¬Parallel (x (c.at 4)) (x (c.at 0)) := by have := s1 4; rwa [hc' 0] at this
    have S := fun {a b} => sym (h0 a) (h0 b)
    intro i hi j hj hij
    interval_cases i <;> interval_cases j <;> first
      | exact absurd rfl hij | exact s1 _ | exact hs _ | exact s3 | exact s4 | exact s5
      | exact S (s1 _) | exact S (hs _) | exact S s3 | exact S s4 | exact S s5

end ArcCharges
