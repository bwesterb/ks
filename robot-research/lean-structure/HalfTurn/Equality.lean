import HalfTurn.Loop

/-! # When 180 degrees is attained (060b, section 4)

The turns may have any size.  A sequence of turns that costs exactly 180 degrees consists of two quarter-turns, or of
three turns the second of which is a quarter-turn; then the third and the first one are two parts of the other
quarter-turn when the loop is closed. -/

open Real Quaternion

namespace HalfTurn

/-- Next turns are about different axes. -/
def Alternating (l : Word) : Prop := l.IsChain fun a b => a.1 ≠ b.1

theorem star_cycling {p : ℍ[ℝ]} (h : IsCycling p) : IsCycling (star p) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  exact ⟨by simpa using h0, by simpa using h1, by simpa using h2, by simpa using h3⟩

/-- Two turns that cycle the axes are at least quarter-turns. -/
theorem two_ge {i j : Fin 3} (hij : i ≠ j) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hp : IsCycling (turn i a * turn j b)) :
    π / 2 ≤ |a| ∧ π / 2 ≤ |b| := by
  refine ⟨not_lt.1 fun h => not_two hij ha h hp, not_lt.1 fun h => not_two (a := -b) (b := -a) hij.symm (neg_ne_zero.2 hb)
    (by rwa [abs_neg]) ?_⟩
  have := star_cycling hp
  rw [star_mul, star_turn, star_turn] at this
  exact this

theorem alternating_undo {l : Word} (h : Alternating l) : Alternating (undo l) := by
  unfold Alternating undo at *
  rw [List.isChain_reverse, List.isChain_map]
  exact h.imp fun a b h => h.symm

/-- At a cost of 180 degrees the second of three or more turns is at least a quarter-turn. -/
theorem second_ge {a b c : Fin 3 × ℝ} {l : Word} (hp : IsCycling (val (a :: b :: c :: l)))
    (h : cost (a :: b :: c :: l) = π) (h0 : ∀ d ∈ a :: b :: c :: l, d.2 ≠ 0) (hl : Alternating (a :: b :: c :: l)) :
    π / 2 ≤ |b.2| := by
  by_contra hn
  push Not at hn
  unfold Alternating at hl
  rw [List.isChain_cons_cons, List.isChain_cons_cons] at hl
  exact (loop_lt (i := a.1) (j := b.1) (k := c.1) hl.1 hl.2.1 (h0 a (by simp)) (h0 b (by simp)) (h0 c (by simp)) hn l hp).ne'
    h

/-- **Equality.** -/
theorem equality {l : Word} (hp : IsCycling (val l)) (h : cost l = π) (h0 : ∀ d ∈ l, d.2 ≠ 0) (hl : Alternating l) :
    (∃ i j a b, l = [(i, a), (j, b)] ∧ i ≠ j ∧ |a| = π / 2 ∧ |b| = π / 2) ∨
    ∃ i j k a b c, l = [(i, a), (j, b), (k, c)] ∧ i ≠ j ∧ j ≠ k ∧ |b| = π / 2 ∧ |a| + |c| = π / 2 := by
  have hpi := pi_pos
  rcases l with _ | ⟨⟨i, a⟩, _ | ⟨⟨j, b⟩, _ | ⟨⟨k, c⟩, _ | ⟨d, m⟩⟩⟩⟩
  · rw [cost_nil] at h; linarith
  · exfalso
    rw [val_one] at hp
    obtain ⟨-, h1, h2, h3⟩ := hp
    fin_cases i <;> simp [turn] at h1 h2 h3
  · left
    unfold Alternating at hl
    rw [List.isChain_cons_cons] at hl
    rw [val_cons, val_one] at hp
    have a0 : a ≠ 0 := h0 (i, a) (by simp)
    have b0 : b ≠ 0 := h0 (j, b) (by simp)
    have ij : i ≠ j := hl.1
    obtain ⟨h1, h2⟩ := two_ge ij a0 b0 hp
    rw [cost_cons, cost_one] at h
    simp only at h
    exact ⟨i, j, a, b, rfl, ij, by linarith, by linarith⟩
  · right
    have hb := second_ge hp h h0 hl
    unfold Alternating at hl
    rw [List.isChain_cons_cons, List.isChain_cons_cons] at hl
    have a0 : a ≠ 0 := h0 (i, a) (by simp)
    have b0 : b ≠ 0 := h0 (j, b) (by simp)
    have c0 : c ≠ 0 := h0 (k, c) (by simp)
    have ij : i ≠ j := hl.1
    have jk : j ≠ k := hl.2.1
    refine ⟨i, j, k, a, b, c, rfl, ij, jk, ?_⟩
    obtain ⟨i', s, hs, hc⟩ := turn_mul_cycling hp i
    have hc := hc a
    rw [cost_cons, cost_cons, cost_one] at h
    simp only at h hb
    have as : |s * a| = |a| := by rw [abs_mul]; rcases hs with rfl | rfl <;> simp
    have sa : s * a ≠ 0 := by rw [← abs_pos, as]; exact abs_pos.2 a0
    have a1 := abs_pos.2 a0
    have c1 := abs_pos.2 c0
    -- the loop started after the first turn
    have e : val [(i, a), (j, b), (k, c)] = turn j b * turn k c * turn i' (s * a) := by
      have h1 : turn i a * val [(i, a), (j, b), (k, c)] = turn i a * (turn j b * turn k c * turn i' (s * a)) := by
        rw [hc]; simp only [val_cons, val_nil, mul_one, mul_assoc]
      have h3 : star (turn i a) * turn i a = 1 := by rw [star_mul_self, normSq_turn]; simp
      have h4 := congrArg (fun q => star (turn i a) * q) h1
      simp only [← mul_assoc] at h4
      rwa [h3, one_mul, one_mul] at h4
    rw [e] at hp
    by_cases hk : k = i'
    · subst hk
      rw [mul_assoc, ← turn_add] at hp
      have hcs := abs_add_le c (s * a)
      have h5 := pi_le_cost [(j, b), (k, c + s * a)] (by rw [val_cons, val_one]; exact hp)
      rw [cost_cons, cost_one] at h5
      simp only at h5
      have h6 := (two_ge jk b0 (by rw [← abs_pos]; linarith) hp).2
      exact ⟨by linarith, by linarith⟩
    · exfalso
      have := loop_lt jk hk b0 c0 sa (by linarith) [] (by
        simp only [val_cons, val_nil, mul_one, ← mul_assoc]; exact hp)
      simp only [cost_cons, cost_nil] at this
      linarith
  · exfalso
    have hb := second_ge hp h h0 hl
    -- the last but one turn, from the way back
    obtain ⟨r, y, z, e⟩ : ∃ r y z, (k, c) :: d :: m = r ++ [y, z] := by
      have : ∀ (m : Word) (u v : Fin 3 × ℝ), ∃ r y z, u :: v :: m = r ++ [y, z] := by
        intro m
        induction m with
        | nil => exact fun u v => ⟨[], u, v, rfl⟩
        | cons w m ih => exact fun u v => by obtain ⟨r, y, z, e⟩ := ih v w; exact ⟨u :: r, y, z, by rw [e]; rfl⟩
      exact this m _ _
    rw [e] at hp h h0 hl
    have hu : undo ((i, a) :: (j, b) :: (r ++ [y, z])) = (z.1, -z.2) :: (y.1, -y.2) :: (undo r ++ [(j, -b), (i, -a)]) := by
      simp [undo]
    obtain ⟨u, m', hm⟩ : ∃ u m', undo r ++ [(j, -b), (i, -a)] = u :: m' := by
      rcases undo r with _ | ⟨u, m'⟩
      exacts [⟨_, _, rfl⟩, ⟨u, m' ++ _, rfl⟩]
    have hy := second_ge (a := (z.1, -z.2)) (b := (y.1, -y.2)) (c := u) (l := m')
      (by rw [← hm, ← hu, val_undo]; exact star_cycling hp) (by rw [← hm, ← hu, cost_undo]; exact h) (by
        rw [← hm, ← hu]
        intro d hd
        simp only [undo, List.mem_reverse, List.mem_map] at hd
        obtain ⟨a', h1, rfl⟩ := hd
        exact neg_ne_zero.2 (h0 a' h1)) (by rw [← hm, ← hu]; exact alternating_undo hl)
    simp only [abs_neg] at hy
    have a1 := abs_pos.2 (h0 (i, a) (by simp))
    rw [cost_cons, cost_cons, cost_append, cost_cons, cost_one] at h
    simp only at h hb a1
    linarith [cost_nonneg r, abs_nonneg z.2]

end HalfTurn
