import SavingsProof.Cells

/-!
# The table of savings is true: `savings_table`

Every angle of `[0, π/2]` is `π/4 ∓ 2 arctan T` with `T` in one of the cells; there the four functions are at most the numbers of the cell, and the sums of the table only fall if the
functions grow.
-/

open Real Set

namespace SavingsProof

open BlockedCandidates

/-- `u` bounds the four polynomials at `T`. -/
def Bd (T : ℝ) (u : Row) : Prop := pe pL T ≤ u.1 ∧ pe pC T ≤ u.2.1 ∧ pe pN T ≤ u.2.2.1 ∧ pe pF T ≤ u.2.2.2

lemma row_sound {i : ℕ} {u : Row} (h : rowOK i u = true) {T : ℝ} (t0 : 0 ≤ T) (h0 : (i:ℝ) / (4096:ℕ) ≤ T) (h1 : T ≤ (i + 1) / (4096:ℕ)) : Bd T u := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have k : ∀ (l : List ℤ) (z : ℕ), -(z : ℤ) ≤ low 4096 i (i + 1) (psm (-1) l) → pe l T ≤ z := fun l z hz => by
    have a := low_le (m := 4096) (a := i) (b := i + 1) (by norm_num) t0 h0 (by push_cast at h1 ⊢; exact h1) (psm (-1) l)
    rw [pe_sm] at a
    have : (-z : ℝ) ≤ low 4096 i (i + 1) (psm (-1) l) := by exact_mod_cast hz
    push_cast at a; linarith
  exact ⟨k _ _ h.1.1.1, k _ _ h.1.1.2, k _ _ h.1.2, k _ _ h.2⟩

lemma rows_sound {n : ℕ} : ∀ (l : List Row) (i : ℕ), rowsOK i l = true → i ≤ n → n < i + l.length → ∃ u ∈ l, rowOK n u = true
  | [], i, _, h1, h2 => by simp at h2; omega
  | u :: l, i, h, h1, h2 => by
    simp only [rowsOK, Bool.and_eq_true] at h
    rcases h1.eq_or_lt with rfl | h3
    · exact ⟨u, by simp, h.1⟩
    · obtain ⟨v, hv, h4⟩ := rows_sound l (i + 1) h.2 h3 (by simp at h2; omega)
      exact ⟨v, by simp [hv], h4⟩

/-- The cell of `T`. -/
lemma find {T : ℝ} (hT : T ∈ Icc 0 TT) : ∃ k < 8, ∃ u ∈ cells.getD k [], Bd T u := by
  obtain ⟨n, hn, a, b⟩ := cell (m := 4096) (n := 1697) (by norm_num) hT.1 (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hT.2 (by positivity)) TT_lt.2)
  have hk : n / 213 < 8 := by omega
  have len : ∀ k < 8, (cells.getD k []).length = if k = 7 then 206 else 213 := by decide +kernel
  have c := all_checked _ hk
  simp only [allOK, Bool.and_eq_true] at c
  obtain ⟨u, hu, h⟩ := rows_sound (n := n) _ _ c.1.1.1 (by omega) (by rw [len _ hk]; split_ifs <;> omega)
  exact ⟨n / 213, hk, u, hu, row_sound h hT.1 a b⟩

/-- `l, c, j, j'` bound `LL θ`, `CC θ`, `JJ θ`, `JJ (π/2 - θ)`, times 1000. -/
def Num (θ : ℝ) (l c j j' : ℕ) : Prop := 1000 * LL θ ≤ l ∧ 1000 * CC θ ≤ c ∧ 1000 * JJ θ ≤ j ∧ 1000 * JJ (π / 2 - θ) ≤ j'

/-- Every angle has the numbers of a cell, on the near side (`s = false`) or the far side. -/
lemma angle {θ : ℝ} (h : θ ∈ Icc 0 (π / 2)) : ∃ k < 8, ∃ u ∈ cells.getD k [], ∃ s : Bool,
    if s then Num θ u.1 u.2.1 u.2.2.2 u.2.2.1 else Num θ u.1 u.2.1 u.2.2.1 u.2.2.2 := by
  have hπ := pi_pos
  have par : ∀ x, 0 ≤ x → x ≤ π / 4 → ∃ T ∈ Icc 0 TT, 2 * arctan T = x := fun x x0 x1 => by
    refine ⟨tan (x / 2), ⟨tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith), ?_⟩, by rw [arctan_tan (by linarith) (by linarith)]; ring⟩
    rw [← tan_arctan TT, at_TT]
    exact strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  rcases le_total θ (π / 4) with g | g
  · obtain ⟨T, hT, e⟩ := par (π / 4 - θ) (by linarith) (by linarith [h.1])
    obtain ⟨k, hk, u, hu, b1, b2, b3, b4⟩ := find hT
    have e1 : θ = π / 4 - 2 * arctan T := by linarith
    have e2 : π / 2 - θ = π / 4 + 2 * arctan T := by linarith
    refine ⟨k, hk, u, hu, false, ?_⟩
    simp only [Bool.false_eq_true, if_false]
    unfold Num
    rw [e2, e1]
    exact ⟨(ll_poly hT).1.trans b1, (cc_poly hT).1.trans b2, (near_poly hT).trans b3, (far_poly hT).trans b4⟩
  · obtain ⟨T, hT, e⟩ := par (θ - π / 4) (by linarith) (by linarith [h.2])
    obtain ⟨k, hk, u, hu, b1, b2, b3, b4⟩ := find hT
    have e1 : θ = π / 4 + 2 * arctan T := by linarith
    have e2 : π / 2 - θ = π / 4 - 2 * arctan T := by linarith
    refine ⟨k, hk, u, hu, true, ?_⟩
    simp only [if_true]
    unfold Num
    rw [e2, e1]
    exact ⟨(ll_poly hT).2.trans b1, (cc_poly hT).2.trans b2, (far_poly hT).trans b4, (near_poly hT).trans b3⟩

/-! ### The parts of a sum -/

lemma own_eq (b : Bool) (θ : ℝ) : 68000 * own b θ = base b - 68 * (1000 * LL θ) - cw b * (1000 * CC θ) := by
  unfold own base cw; cases b <;> simp <;> ring

lemma ow_le (b : Bool) {θ : ℝ} {l c : ℕ} (h1 : 1000 * LL θ ≤ l) (h2 : 1000 * CC θ ≤ c) : (base b : ℝ) - 68 * l - cw b * c ≤ 68000 * own b θ := by
  rw [own_eq]
  have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (cw b))
  linarith

lemma sv_le (b : Bool) (k : Kind) {J : ℝ} {j : ℕ} (h : 1000 * J ≤ j) : (sv (prm b k) j : ℝ) ≤ 4000 * save b k J := by
  -- the natural subtraction
  have su : ∀ x y : ℕ, ((x - y : ℕ) : ℝ) = max 0 ((x : ℝ) - y) := fun x y => by
    rcases le_total y x with e | e
    · rw [Nat.cast_sub e, max_eq_right (sub_nonneg.2 (by exact_mod_cast e))]
    · rw [Nat.sub_eq_zero_of_le e, Nat.cast_zero, max_eq_left (sub_nonpos.2 (by exact_mod_cast e))]
  have mL : ∀ x y : ℕ, ((mn x y : ℕ) : ℝ) ≤ x ∧ ((mn x y : ℕ) : ℝ) ≤ y := fun x y => by
    unfold mn
    cases e : Nat.ble x y with
    | true => exact ⟨le_rfl, by exact_mod_cast Nat.le_of_ble_eq_true e⟩
    | false =>
      have : ¬x ≤ y := fun g => by rw [Nat.ble_eq_true_of_le g] at e; exact absurd e (by simp)
      exact ⟨by exact_mod_cast (not_le.1 this).le, le_rfl⟩
  have key : ∀ p q : ℕ, (sv (p, q) j : ℝ) ≤ max 0 ((p : ℝ) - j) ∧ (sv (p, q) j : ℝ) ≤ max 0 ((q : ℝ) - 2 * j) := fun p q => by
    have := mL (p - j) (q - 2 * j)
    rw [su, su] at this; push_cast at this; exact this
  have m0 : ∀ {x y : ℝ}, x ≤ 2000 * y → max 0 x ≤ 4000 * (max 0 y / 2) := fun {x y} h =>
    max_le (by have := le_max_left 0 y; linarith) (by have := le_max_right 0 y; linarith)
  have mi : ∀ {s x y x' y' : ℝ}, s ≤ max 0 x → s ≤ max 0 y → x ≤ 2000 * x' → y ≤ 2000 * y' → s ≤ 4000 * (max 0 (min x' y') / 2) := fun {s x y x' y'} h1 h2 h h' => by
    rcases min_choice x' y' with e | e <;> rw [e]
    · exact h1.trans (m0 h)
    · exact h2.trans (m0 h')
  have big : ∀ q : ℕ, (sv (10 ^ 12, q) j : ℝ) ≤ max 0 ((q : ℝ) - 2 * j) := fun q => (key _ _).2
  rcases k with _ | (_ | _ | i) | (_ | _ | i)
  · refine (big (if b then 319528000 else 622096000)).trans (m0 ?_); cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> push_cast <;> linarith
  · exact mi (key 158828000 317654000).1 (key 158828000 317654000).2 (by push_cast; linarith) (by push_cast; linarith)
  · exact (big 453952000).trans (m0 (by push_cast; linarith))
  · exact (big 622096000).trans (m0 (by push_cast; linarith))
  · exact mi (key 142904000 417394000).1 (key 142904000 417394000).2 (by push_cast; linarith) (by push_cast; linarith)
  · exact mi (key 311048000 447904000).1 (key 311048000 447904000).2 (by push_cast; linarith) (by push_cast; linarith)
  · exact (big 622096000).trans (m0 (by push_cast; linarith))

lemma one_sound {b : Bool} {k k' : Kind} {t : ℕ} {θ : ℝ} {u : Row} (c : oneOK (68000 * t) (base b) (cw b) (prm b k) (prm b k') u = true)
    (h : Num θ u.1 u.2.1 u.2.2.1 u.2.2.2 ∨ Num θ u.1 u.2.1 u.2.2.2 u.2.2.1) : (t : ℝ) ≤ own b θ + save b k (JJ θ) + save b k' (JJ (π / 2 - θ)) := by
  simp only [oneOK, Bool.and_eq_true] at c
  have c1 := Nat.le_of_ble_eq_true c.1
  have c2 := Nat.le_of_ble_eq_true c.2
  have c1 : (68000 * t + 68 * u.1 + cw b * u.2.1 : ℝ) ≤ base b + 17 * sv (prm b k) u.2.2.1 + 17 * sv (prm b k') u.2.2.2 := by exact_mod_cast c1
  have c2 : (68000 * t + 68 * u.1 + cw b * u.2.1 : ℝ) ≤ base b + 17 * sv (prm b k) u.2.2.2 + 17 * sv (prm b k') u.2.2.1 := by exact_mod_cast c2
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
    · have a := ow_le b h1 h2; have a1 := sv_le b k h3; have a2 := sv_le b k' h4
      linarith

lemma two_ways {θ : ℝ} {u : Row} {s : Bool} (h : if s then Num θ u.1 u.2.1 u.2.2.2 u.2.2.1 else Num θ u.1 u.2.1 u.2.2.1 u.2.2.2) :
    Num θ u.1 u.2.1 u.2.2.1 u.2.2.2 ∨ Num θ u.1 u.2.1 u.2.2.2 u.2.2.1 := by
  cases s with
  | false => exact Or.inl (by simpa using h)
  | true => exact Or.inr (by simpa using h)

lemma mem_bool (b : Bool) : b ∈ [false, true] := by cases b <;> simp

theorem singles_true (b : Bool) : ∀ r ∈ singles, ∀ θ ∈ Icc 0 (π / 2),
    (if b then (r.2.2.2 : ℝ) else r.2.2.1) ≤ own b θ + save b r.1 (JJ θ) + save b r.2.1 (JJ (π / 2 - θ)) := by
  intro r hr θ hθ
  obtain ⟨k, hk, u, hu, s, h⟩ := angle hθ
  have c := all_checked k hk
  simp only [allOK, Bool.and_eq_true] at c
  have c := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 c.1.1.2 b (mem_bool b)) r hr) u hu
  have := one_sound c (two_ways h)
  cases b <;> simpa using this

theorem triples_true (b : Bool) : ∀ θ ∈ Icc 0 (π / 2),
    (if b then (234809 : ℝ) else 226103) ≤ 3 * (own b θ + LL θ / 2 - (JJ θ + JJ (π / 2 - θ)) / 8) := by
  intro θ hθ
  obtain ⟨k, hk, u, hu, s, h⟩ := angle hθ
  have c := all_checked k hk
  simp only [allOK, Bool.and_eq_true] at c
  have c := List.all_eq_true.1 c.1.2 u hu
  simp only [Bool.and_eq_true] at c
  have c1 := Nat.le_of_ble_eq_true c.1
  have c2 := Nat.le_of_ble_eq_true c.2
  have c1 : (136000 * 226103 + 204 * u.1 + 51 * (u.2.2.1 + u.2.2.2) : ℝ) ≤ 6 * 10575632000 := by exact_mod_cast c1
  have c2 : (136000 * 234809 + 204 * u.1 + 192 * u.2.1 + 51 * (u.2.2.1 + u.2.2.2) : ℝ) ≤ 6 * 14545000000 := by exact_mod_cast c2
  have o := own_eq b θ
  rcases two_ways h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> cases b <;>
    simp only [base, cw, Bool.false_eq_true, if_false, if_true] at o ⊢ <;> push_cast at o <;> linarith

/-! ### Two private rays -/

lemma opt_cases {o : Opt} (h : o ∈ opts) : (o.1 = 0 ∨ o.1 = 1) ∧ (o.2.1 = 0 ∨ o.2.1 = 1) ∧ o.2.2 ≤ 2 ∧ (o.2.1, o.1, 2 - o.2.2) ∈ opts := by
  revert o; decide

/-- What `partOK` says: `z - 10¹²` bounds the share of the angle `θ`. -/
lemma part_le {b : Bool} {k : Kind} {o : Opt} (ho : o ∈ opts) {θ : ℝ} {z l c j j' : ℕ} (h : Num θ l c j j')
    (g : partOK (2 * cw b) (10 ^ 12 + 2 * base b) (prm b k) o z l c j j' = true) :
    (z : ℝ) - 10 ^ 12 ≤ 136000 * (own b θ + o.1 * (LL θ / 2) - o.2.1 * (JJ (π / 2 - θ) / 4) + o.2.2 * (save b k (JJ θ) / 2)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨a, b', -, -⟩ := opt_cases ho
  have s := mul_le_mul_of_nonneg_left (sv_le b k h3) (Nat.cast_nonneg (α := ℝ) o.2.2)
  have w := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (cw b))
  have e := own_eq b θ
  have g := Nat.le_of_ble_eq_true g
  have g : (z + 68 * ((2 - o.1 : ℕ) : ℝ) * l + 2 * cw b * c + 34 * o.2.1 * j' : ℝ) ≤ 10 ^ 12 + 2 * base b + 17 * o.2.2 * sv (prm b k) j := by exact_mod_cast g
  rcases a with a | a <;> rcases b' with b' | b' <;> rw [a, b'] at g ⊢ <;> norm_num at g ⊢ <;> linarith

theorem doubles_true (b : Bool) : ∀ r ∈ doubles, ∀ θ ∈ Icc 0 (π / 2), ∀ θ' ∈ Icc 0 (π / 2),
    (if b then (r.2.2 : ℝ) else r.2.1) ≤ own b θ + own b θ' + max 0 (LL θ' - JJ (π / 2 - θ) / 2) / 2 +
      max 0 (LL θ - JJ (π / 2 - θ') / 2) / 2 + max (save b r.1 (JJ θ)) (save b r.1 (JJ θ')) := by
  intro r hr θ hθ θ' hθ'
  have q := List.all_eq_true.1 (pairs_checked b) r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at q
  obtain ⟨len, q⟩ := q
  -- one angle
  have one : ∀ θ ∈ Icc 0 (π / 2), ∃ R ∈ pairT b r.1, ∀ o ∈ opts, 0 < getO R o →
      (getO R o : ℝ) - 10 ^ 12 ≤ 136000 * (own b θ + o.1 * (LL θ / 2) - o.2.1 * (JJ (π / 2 - θ) / 4) + o.2.2 * (save b r.1 (JJ θ) / 2)) := by
    intro θ hθ
    obtain ⟨k, hk, u, hu, s, h⟩ := angle hθ
    have c := all_checked k hk
    simp only [allOK, Bool.and_eq_true] at c
    have c := List.all_eq_true.1 (List.all_eq_true.1 c.2 b (mem_bool b)) r hr
    rw [Bool.and_eq_true] at c
    have mem : ∀ i < 16, (pairT b r.1).getD i [] ∈ pairT b r.1 := fun i hi => by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    cases s with
    | false =>
      simp only [Bool.false_eq_true, if_false] at h
      refine ⟨_, mem k (by omega), fun o ho p => ?_⟩
      rcases Bool.or_eq_true_iff.1 (List.all_eq_true.1 c.1 o ho) with c | c
      · exact absurd (Nat.eq_of_beq_eq_true c) p.ne'
      · exact part_le ho h (List.all_eq_true.1 c u hu)
    | true =>
      simp only [if_true] at h
      refine ⟨_, mem (k + 8) (by omega), fun o ho p => ?_⟩
      rcases Bool.or_eq_true_iff.1 (List.all_eq_true.1 c.2 o ho) with c | c
      · exact absurd (Nat.eq_of_beq_eq_true c) p.ne'
      · exact part_le ho h (List.all_eq_true.1 c u hu)
  obtain ⟨R, hR, a⟩ := one θ hθ
  obtain ⟨R', hR', a'⟩ := one θ' hθ'
  obtain ⟨o, ho, w⟩ := List.any_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 q R hR) R' hR')
  obtain ⟨o1, o2, o3, ho'⟩ := opt_cases ho
  simp only [Bool.and_eq_true] at w
  have a := a o ho (Nat.le_of_ble_eq_true w.1.1)
  have a' := a' _ ho' (Nat.le_of_ble_eq_true w.1.2)
  have w := Nat.le_of_ble_eq_true w.2
  have w : (136000 * (if b then (r.2.2 : ℝ) else r.2.1)) + 2 * 10 ^ 12 ≤ getO R o + getO R' (o.2.1, o.1, 2 - o.2.2) := by
    have : ((136000 * (if b then r.2.2 else r.2.1) + 2 * 10 ^ 12 : ℕ) : ℝ) ≤ ((getO R o + getO R' (o.2.1, o.1, 2 - o.2.2) : ℕ) : ℝ) := by exact_mod_cast w
    cases b <;> norm_num at this ⊢ <;> linarith
  simp only [Nat.cast_sub o3, Nat.cast_ofNat] at a'
  have m1 : (o.2.1 : ℝ) * (LL θ' / 2 - JJ (π / 2 - θ) / 4) ≤ max 0 (LL θ' - JJ (π / 2 - θ) / 2) / 2 := by
    have x := le_max_left 0 (LL θ' - JJ (π / 2 - θ) / 2); have y := le_max_right 0 (LL θ' - JJ (π / 2 - θ) / 2)
    rcases o2 with e | e <;> rw [e] <;> push_cast <;> linarith
  have m2 : (o.1 : ℝ) * (LL θ / 2 - JJ (π / 2 - θ') / 4) ≤ max 0 (LL θ - JJ (π / 2 - θ') / 2) / 2 := by
    have x := le_max_left 0 (LL θ - JJ (π / 2 - θ') / 2); have y := le_max_right 0 (LL θ - JJ (π / 2 - θ') / 2)
    rcases o1 with e | e <;> rw [e] <;> push_cast <;> linarith
  have m3 : (o.2.2 : ℝ) * (save b r.1 (JJ θ) / 2) + (2 - o.2.2) * (save b r.1 (JJ θ') / 2) ≤ max (save b r.1 (JJ θ)) (save b r.1 (JJ θ')) := by
    have x := le_max_left (save b r.1 (JJ θ)) (save b r.1 (JJ θ')); have y := le_max_right (save b r.1 (JJ θ)) (save b r.1 (JJ θ'))
    have z : (o.2.2 : ℝ) ≤ 2 := by exact_mod_cast o3
    nlinarith [mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α := ℝ) o.2.2), mul_le_mul_of_nonneg_left y (sub_nonneg.2 z)]
  linarith

/-- **The table of 046f, section 3**, as stated in `BlockedCandidates.SavingsTable`. -/
theorem savings_table : SavingsTable := fun b => ⟨singles_true b, doubles_true b, triples_true b⟩

end SavingsProof
