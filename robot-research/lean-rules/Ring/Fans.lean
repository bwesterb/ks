import Ring.Plane

/-! The two fans that are used: one cross (`K = 1`) and two crosses (`K = 2`). -/

namespace Ring

/-- `m` quarter turns. -/
def Jn (m : ℤ) (x : P2) : P2 :=
  if m % 4 = 0 then x else if m % 4 = 1 then J x else if m % 4 = 2 then -x else -(J x)

theorem J_neg (x : P2) : J (-x) = -J x := by ext <;> simp [J]

theorem Jn_succ (m : ℤ) (x : P2) : Jn (m + 1) x = J (Jn m x) := by
  have h : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases h with h | h | h | h
  · have h' : (m + 1) % 4 = 1 := by omega
    simp [Jn, h, h']
  · have h' : (m + 1) % 4 = 2 := by omega
    simp [Jn, h, h', J_J]
  · have h' : (m + 1) % 4 = 3 := by omega
    simp [Jn, h, h', J_neg]
  · have h' : (m + 1) % 4 = 0 := by omega
    simp [Jn, h, h', J_neg, J_J]

theorem pd_neg_neg (x y : P2) : pd (-x) (-y) = pd x y := by simp [pd]

theorem pd_Jn (m : ℤ) (x y : P2) : pd (Jn m x) (Jn m y) = pd x y := by
  unfold Jn
  split_ifs <;> simp [pd_J_J, pd_neg_neg]

theorem J_Jn (m : ℤ) (x : P2) : J (Jn m x) = Jn m (J x) := by
  unfold Jn
  split_ifs <;> simp [J_neg]

theorem at_even {u : ℤ → P2} (k : ℤ) {x : P2} {t : ℝ} (ht : 0 < t) (h : x = t • u k) :
    At u (2 * k) x := by
  refine Or.inl ⟨by omega, t, ht, ?_⟩
  have : 2 * k / 2 = k := by omega
  rw [this]; exact h

theorem at_odd {u : ℤ → P2} (k : ℤ) {x : P2} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : x = s • u k + t • u (k + 1)) : At u (2 * k + 1) x := by
  refine Or.inr ⟨by omega, s, t, hs, ht, ?_⟩
  have : (2 * k + 1) / 2 = k := by omega
  rw [this]; exact h

theorem at_J_raw {u : ℤ → P2} {K : ℤ} (rot : ∀ k, u (k + K) = J (u k)) {p : ℤ} {x : P2}
    (h : At u p x) : At u (p + 2 * K) (J x) := by
  have h1 : (p + 2 * K) % 2 = p % 2 := by omega
  have h2 : (p + 2 * K) / 2 = p / 2 + K := by omega
  have h3 : p / 2 + K + 1 = p / 2 + 1 + K := by ring
  unfold At; rw [h1, h2, h3, rot, rot]
  rcases h with ⟨hp, t, ht, rfl⟩ | ⟨hp, s, t, hs, ht, rfl⟩
  · exact Or.inl ⟨hp, t, ht, by rw [J_smul]⟩
  · exact Or.inr ⟨hp, s, t, hs, ht, by rw [J_add, J_smul, J_smul]⟩

/-- If the vectors of the first quarter have a position, all nonzero vectors have. -/
theorem cover_of_quadrant {u : ℤ → P2} {K : ℤ} (hK : 0 < K) (rot : ∀ k, u (k + K) = J (u k))
    (h : ∀ x : P2, 0 < x.1 → 0 ≤ x.2 → ∃ p, 0 ≤ p ∧ p < 2 * K ∧ At u p x) :
    ∀ x : P2, x ≠ 0 → ∃ p, 0 ≤ p ∧ p < 8 * K ∧ At u p x := by
  intro x hx
  have cases : (0 < x.1 ∧ 0 ≤ x.2) ∨ (0 < x.2 ∧ x.1 ≤ 0) ∨ (x.1 < 0 ∧ x.2 ≤ 0) ∨
      (x.2 < 0 ∧ 0 ≤ x.1) := by
    by_contra hc
    push_neg at hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    apply hx
    have e1 : x.1 = 0 := by
      rcases lt_trichotomy x.1 0 with g | g | g
      · have := h3 g; have := h2 this; linarith
      · exact g
      · have := h1 g; have := h4 this; linarith
    have e2 : x.2 = 0 := by
      rcases lt_trichotomy x.2 0 with g | g | g
      · have := h4 g; linarith
      · exact g
      · have := h2 g; linarith
    ext <;> simp [e1, e2]
  rcases cases with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
  · obtain ⟨p, p0, p1, hp⟩ := h x c1 c2
    exact ⟨p, p0, by omega, hp⟩
  · obtain ⟨p, p0, p1, hp⟩ := h (x.2, -x.1) c1 (by simpa using c2)
    refine ⟨p + 2 * K, by omega, by omega, ?_⟩
    have := at_J_raw rot hp
    have e : J (x.2, -x.1) = x := by ext <;> simp [J]
    rwa [e] at this
  · obtain ⟨p, p0, p1, hp⟩ := h (-x.1, -x.2) (by simpa using c1) (by simpa using c2)
    refine ⟨p + 2 * K + 2 * K, by omega, by omega, ?_⟩
    have := at_J_raw rot (at_J_raw rot hp)
    have e : J (J (-x.1, -x.2)) = x := by ext <;> simp [J]
    rwa [e] at this
  · obtain ⟨p, p0, p1, hp⟩ := h (-x.2, x.1) (by simpa using c1) c2
    refine ⟨p + 2 * K + 2 * K + 2 * K, by omega, by omega, ?_⟩
    have := at_J_raw rot (at_J_raw rot (at_J_raw rot hp))
    have e : J (J (J (-x.2, x.1))) = x := by ext <;> simp [J]
    rwa [e] at this

/-! ### One cross -/

/-- The four half-lines of one cross. -/
def u1 (k : ℤ) : P2 := Jn k (1, 0)

theorem u1_0 : u1 0 = (1, 0) := by simp [u1, Jn]
theorem u1_1 : u1 1 = (0, 1) := by simp [u1, Jn, J]

/-- The fan of one cross. -/
def fan1 : Fan 1 where
  u := u1
  hK := by norm_num
  rot := fun k => Jn_succ k _
  pos := by
    intro i d h0 h1
    have : d = 0 := by omega
    subst this
    rw [add_zero]; unfold u1; rw [pd_Jn]; norm_num [pd]
  cover := by
    apply cover_of_quadrant (by norm_num) (fun k => Jn_succ k _)
    intro x h1 h2
    rcases h2.lt_or_eq with h2 | h2
    · refine ⟨2 * 0 + 1, by norm_num, by norm_num, at_odd 0 h1 h2 ?_⟩
      rw [zero_add, u1_0, u1_1]; ext <;> simp
    · refine ⟨2 * 0, by norm_num, by norm_num, at_even 0 h1 ?_⟩
      rw [u1_0]; ext <;> simp [← h2]

/-! ### Two crosses -/

/-- The eight half-lines of two crosses; the second cross passes through `b`, which lies
strictly inside the first quarter. -/
def u2 (b : P2) (k : ℤ) : P2 := Jn (k / 2) (if k % 2 = 0 then (1, 0) else b)

theorem u2_0 (b : P2) : u2 b 0 = (1, 0) := by simp [u2, Jn]
theorem u2_1 (b : P2) : u2 b 1 = b := by simp [u2, Jn]
theorem u2_2 (b : P2) : u2 b 2 = (0, 1) := by simp [u2, Jn, J]

theorem u2_rot (b : P2) (k : ℤ) : u2 b (k + 2) = J (u2 b k) := by
  have h1 : (k + 2) / 2 = k / 2 + 1 := by omega
  have h2 : (k + 2) % 2 = k % 2 := by omega
  unfold u2; rw [h1, h2, Jn_succ]

/-- The fan of two crosses. -/
def fan2 (b : P2) (hb1 : 0 < b.1) (hb2 : 0 < b.2) : Fan 2 where
  u := u2 b
  hK := by norm_num
  rot := u2_rot b
  pos := by
    intro i d h0 h1
    have hd : d = 0 ∨ d = 1 := by omega
    rcases hd with rfl | rfl
    · rw [add_zero]; unfold u2; rw [pd_Jn]
      split_ifs
      · norm_num [pd]
      · simp only [pd]; nlinarith
    · have hi : i % 2 = 0 ∨ i % 2 = 1 := by omega
      rcases hi with hi | hi
      · have e1 : (i + 1) / 2 = i / 2 := by omega
        have e2 : (i + 1) % 2 = 1 := by omega
        unfold u2; rw [e1, e2, pd_Jn]; simp [hi, pd, hb1]
      · have e1 : (i + 1) / 2 = i / 2 + 1 := by omega
        have e2 : (i + 1) % 2 = 0 := by omega
        unfold u2; rw [e1, e2, Jn_succ, J_Jn, pd_Jn]; simp [hi, pd, J, hb2]
  cover := by
    apply cover_of_quadrant (by norm_num) (u2_rot b)
    intro x h1 h2
    rcases h2.lt_or_eq with h2 | h2
    · rcases lt_trichotomy (b.1 * x.2) (b.2 * x.1) with h | h | h
      · refine ⟨2 * 0 + 1, by norm_num, by norm_num,
          at_odd 0 (s := x.1 - b.1 * x.2 / b.2) (t := x.2 / b.2) ?_ (by positivity) ?_⟩
        · rw [sub_pos, div_lt_iff₀ hb2]; linarith
        · rw [zero_add, u2_0, u2_1]; ext <;> simp <;> field_simp <;> ring
      · refine ⟨2 * 1, by norm_num, by norm_num, at_even 1 (t := x.1 / b.1) (by positivity) ?_⟩
        rw [u2_1]; ext <;> simp <;> field_simp
        linarith
      · refine ⟨2 * 1 + 1, by norm_num, by norm_num,
          at_odd 1 (s := x.1 / b.1) (t := x.2 - b.2 * x.1 / b.1) (by positivity) ?_ ?_⟩
        · rw [sub_pos, div_lt_iff₀ hb1]; linarith
        · have : (1 : ℤ) + 1 = 2 := by norm_num
          rw [this, u2_1, u2_2]; ext <;> simp <;> field_simp <;> ring
    · refine ⟨2 * 0, by norm_num, by norm_num, at_even 0 h1 ?_⟩
      rw [u2_0]; ext <;> simp [← h2]

end Ring
