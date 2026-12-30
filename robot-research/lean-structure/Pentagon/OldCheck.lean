import Pentagon.CheckerSound

/-! A table of rational numbers that obeys the older rules (008): checked by the kernel. -/

namespace Pentagon

open Linear (key mask)

/-- entry of the table: `N` holds the numerators, 40 binary digits each -/
def val (n N a b : ℕ) : ℕ := (N >>> (40 * key n a b)) % 2 ^ 40

def jn (n M a b : ℕ) : Bool := M.testBit (key n a b)

/-- `D ≤ H(x)` without square roots, everything times `d` -/
def okH (d D x : ℕ) : Bool := decide (D ≤ x) && decide (x * (x + D) ^ 2 ≤ (x - D) ^ 2 * d)

def okRing (n N d a b c e' e : ℕ) : Bool :=
  let x0 := val n N e b
  let x1 := val n N a c
  let x2 := val n N b e'
  let x3 := val n N c e
  let x4 := val n N e' a
  let S := x0 + x1 + x2 + x3 + x4
  let D := 2 * d - S
  decide (S ≤ 2 * d) && (okH d D x0 && okH d D x1 && okH d D x2 && okH d D x3 && okH d D x4)

def oldCheck (G : Ring.Graph) (N d : ℕ) : Bool :=
  let n := G.n
  let M := mask n G.edges
  let R := List.range n
  let E2 := G.edges ++ G.edges.map fun e => (e.2, e.1)
  decide (0 < d) &&
  (E2.all fun e => decide (e.1 < n) && decide (e.2 < n) && decide (val n N e.1 e.2 = 0)) &&
  (R.all fun v => R.all fun w => decide (val n N v w ≤ d)) &&
  (E2.all fun e => R.all fun z => !(jn n M e.1 z && jn n M e.2 z) ||
    R.all fun v => decide (v = e.1) || decide (v = e.2) || decide (v = z) ||
      decide (val n N v e.1 + val n N v e.2 + val n N v z = d)) &&
  (E2.all fun e => R.all fun v => decide (v = e.1) || decide (v = e.2) ||
    decide (val n N v e.1 + val n N v e.2 ≤ d)) &&
  (E2.all fun e => R.all fun p => !(jn n M p e.1) || decide (p = e.2) ||
    R.all fun q => !(jn n M e.2 q) || decide (p = q) || decide (e.1 = q) ||
      decide (d ≤ val n N p e.2 + val n N p q + val n N e.1 q)) &&
  (E2.all fun f => R.all fun c => !(jn n M f.2 c) || decide (f.1 = c) ||
    R.all fun e => !(jn n M e f.1) || decide (f.2 = e) || decide (c = e) ||
      R.all fun g => !(jn n M c g && jn n M g e) || decide (f.1 = g) || decide (f.2 = g) ||
        okRing n N d f.1 f.2 c g e)

theorem key_comm (n a b : ℕ) : key n a b = key n b a := by
  unfold key; split_ifs with h1 h2 h2
  · have : a = b := by omega
    rw [this]
  · rfl
  · rfl
  · omega

theorem mask_of_mem {n : ℕ} : ∀ {K : List (ℕ × ℕ)} {e : ℕ × ℕ}, e ∈ K →
    (mask n K).testBit (key n e.1 e.2) = true := by
  intro K
  induction K with
  | nil => intro e h; simp at h
  | cons f K ih =>
    intro e h
    simp only [mask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq]
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (ih h)

theorem okH_sound {d D x : ℕ} (hd : 0 < d) (h : okH d D x = true) : (D : ℝ) / d ≤ H (x / d) := by
  simp only [okH, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h2' : (x : ℝ) * (x + D) ^ 2 ≤ (x - D) ^ 2 * d := by
    have := (Nat.cast_le (α := ℝ)).2 h2
    push_cast [Nat.cast_sub h1] at this; exact this
  have h1' : (D : ℝ) / d ≤ x / d := by gcongr
  have k : (x / d : ℝ) * (x / d + D / d) ^ 2 ≤ (x / d - D / d) ^ 2 := by
    have : (x / d - D / d : ℝ) ^ 2 - (x / d : ℝ) * (x / d + D / d) ^ 2
        = ((x - D) ^ 2 * d - x * (x + D) ^ 2) / d ^ 3 := by field_simp
    have : 0 ≤ (((x : ℝ) - D) ^ 2 * d - x * (x + D) ^ 2) / d ^ 3 := div_nonneg (by linarith) (by positivity)
    linarith
  have x0 : (0 : ℝ) ≤ x / d := by positivity
  have D0 : (0 : ℝ) ≤ D / d := by positivity
  generalize (x : ℝ) / d = X at *
  generalize (D : ℝ) / d = Y at *
  have hs := Real.sq_sqrt x0
  have s0 := Real.sqrt_nonneg X
  unfold H
  generalize √X = s at *
  rw [le_div_iff₀ (by linarith)]
  have : s * (X + Y) ≤ X - Y :=
    abs_le_of_sq_le_sq' (by rw [mul_pow, hs]; exact k) (by linarith) |>.2
  linarith

theorem old_sound {G : Ring.Graph} {N d : ℕ} (h : oldCheck G N d = true) :
    OldRules G fun v w => (val G.n N v w : ℝ) / d := by
  simp only [oldCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨hd, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have mem : ∀ {v w}, G.Adj v w → (v, w) ∈ G.edges ++ G.edges.map fun e => (e.2, e.1) := by
    rintro v w (h | h)
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_map.2 ⟨_, h, rfl⟩)
  have lt : ∀ {v w}, G.Adj v w → v < G.n ∧ w < G.n := fun h => (h1 _ (mem h)).1
  have J : ∀ {v w}, G.Adj v w → ¬ jn G.n (mask G.n G.edges) v w = false := by
    rintro v w (h | h) c
    · rw [jn, mask_of_mem h] at c; cases c
    · rw [jn, key_comm, mask_of_mem h] at c; cases c
  constructor
  · intro v w; simp only [val, key_comm]
  · intros; positivity
  · intro v hv w hw; rw [div_le_one d0]; exact_mod_cast h2 v hv w hw
  · intro v w h; rw [(h1 _ (mem h)).2]; simp
  · intro v hv x y z xy xz yz vx vy vz
    rcases h3 _ (mem xy) z (lt xz).2 with (c | c) | c
    · exact absurd c (J xz)
    · exact absurd c (J yz)
    · rcases c v hv with ((c | c) | c) | c
      · exact absurd c vx
      · exact absurd c vy
      · exact absurd c vz
      · rw [← add_div, ← add_div, div_eq_one_iff_eq d0.ne']; exact_mod_cast c
  · intro v hv a b ab va vb
    rcases h4 _ (mem ab) v hv with (c | c) | c
    · exact absurd c va
    · exact absurd c vb
    · rw [← add_div, div_le_one d0]; exact_mod_cast c
  · intro p a b q pa ab bq pb pq aq
    rcases h5 _ (mem ab) p (lt pa).1 with (c | c) | c
    · exact absurd c (J pa)
    · exact absurd c pb
    · rcases c q (lt bq).2 with ((c | c) | c) | c
      · exact absurd c (J bq)
      · exact absurd c pq
      · exact absurd c aq
      · rw [← add_div, ← add_div, one_le_div d0]; exact_mod_cast c
  · intro r inj adj x
    have ne : ∀ {i j}, i ≠ j → r i ≠ r j := fun h c => h (inj c)
    have ab : G.Adj (r 0) (r 1) := adj 0
    have bc : G.Adj (r 1) (r 2) := adj 1
    have cg : G.Adj (r 2) (r 3) := adj 2
    have ge : G.Adj (r 3) (r 4) := adj 3
    have ea : G.Adj (r 4) (r 0) := adj 4
    have c := ((h6 _ (mem ab) (r 2) (lt bc).2).resolve_left (by
      rintro (c | c); exacts [J bc c, ne (by decide) c]))
    have c := ((c (r 4) (lt ea).1).resolve_left (by
      rintro ((c | c) | c); exacts [J ea c, ne (by decide) c, ne (by decide) c]))
    have c := ((c (r 3) (lt cg).2).resolve_left (by
      rintro (((c | c) | c) | c); exacts [J cg c, J ge c, ne (by decide) c, ne (by decide) c]))
    simp only [okRing, Bool.and_eq_true, decide_eq_true_eq] at c
    obtain ⟨hS, ⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩ := c
    have e : defect x = ((2 * d - (val G.n N (r 4) (r 1) + val G.n N (r 0) (r 2) + val G.n N (r 1) (r 3)
        + val G.n N (r 2) (r 4) + val G.n N (r 3) (r 0)) : ℕ) : ℝ) / d := by
      rw [defect_eq, Nat.cast_sub hS]
      change 2 - ((val G.n N (r 4) (r 1) : ℝ) / d + (val G.n N (r 0) (r 2) : ℝ) / d + (val G.n N (r 1) (r 3) : ℝ) / d
        + (val G.n N (r 2) (r 4) : ℝ) / d + (val G.n N (r 3) (r 0) : ℝ) / d) = _
      push_cast; field_simp
    refine ⟨by rw [e]; positivity, fun i => ?_⟩
    rw [e]
    fin_cases i
    · exact okH_sound hd c0
    · exact okH_sound hd c1
    · exact okH_sound hd c2
    · exact okH_sound hd c3
    · exact okH_sound hd c4

end Pentagon
