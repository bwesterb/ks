import PentagonCut.Table
import PentagonCut.Angles

/-!
# The checker of `Table.lean` is sound
-/

namespace PentagonCut
namespace Tab

/-- `y` (times the scale) lies in the interval. -/
def In (I : Iv) (y : ℝ) : Prop := (I.l : ℝ) ≤ 10000000 * y ∧ 10000000 * y ≤ I.u

theorem S_eq : (S : ℝ) = 10000000 := by unfold S; norm_num

theorem sub_ge (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · have : (a : ℝ) ≤ b := by exact_mod_cast h
    linarith [Nat.cast_nonneg (α := ℝ) (a - b)]

theorem sub_le {a b : ℕ} {z : ℝ} (h0 : 0 ≤ z) (h : (a : ℝ) - b ≤ z) : ((a - b : ℕ) : ℝ) ≤ z := by
  rcases le_total b a with h' | h'
  · rwa [Nat.cast_sub h']
  · rw [Nat.sub_eq_zero_of_le h']; simpa using h0

theorem max_le' {a b : ℕ} {z : ℝ} (h1 : (a : ℝ) ≤ z) (h2 : (b : ℝ) ≤ z) : ((Nat.max a b : ℕ) : ℝ) ≤ z := by
  rcases Nat.le_total a b with h | h
  · rw [show Nat.max a b = b from Nat.max_eq_right h]; exact h2
  · rw [show Nat.max a b = a from Nat.max_eq_left h]; exact h1

theorem le_min' {a b : ℕ} {z : ℝ} (h1 : z ≤ (a : ℝ)) (h2 : z ≤ (b : ℝ)) : z ≤ ((Nat.min a b : ℕ) : ℝ) := by
  rcases Nat.le_total a b with h | h
  · rw [show Nat.min a b = a from Nat.min_eq_left h]; exact h1
  · rw [show Nat.min a b = b from Nat.min_eq_right h]; exact h2

theorem mk_sound {l u : ℕ} {f : Iv → Bool} {y : ℝ} (h : In ⟨l, u⟩ y) (hf : ∀ I, In I y → f I = true) : mk l u f = true := by
  have : l ≤ u := by exact_mod_cast h.1.trans h.2
  unfold mk
  rw [fc_eq, fc_eq, Nat.ble_eq_true_of_le this]
  exact hf _ h

/-- The three numbers at a vertex fit the box. -/
structure Fits (X : Box) (y q z : ℝ) : Prop where
  a : (X.a : ℝ) ≤ 10000000 * y
  A : 10000000 * y ≤ X.A
  b : (X.b : ℝ) ≤ 10000000 * q
  B : 10000000 * q ≤ X.B
  c : (X.c : ℝ) ≤ 10000000 * z
  C : 10000000 * z ≤ X.C

theorem vstep_sound {X : Box} {I J : Iv} {f : Iv → Iv → Bool} {y z : ℝ} (hX : Fits X y (1 - z - y) z) (y0 : 0 ≤ y) (z0 : 0 ≤ z)
    (hI : In I y) (hJ : In J z) (hf : ∀ I J, In I y → In J z → f I J = true) : vstep X I J f = true := by
  have hS := S_eq
  unfold vstep
  refine mk_sound (y := y) ⟨max_le' hI.1 hX.a, le_min' hI.2 hX.A⟩ fun I hI => ?_
  refine mk_sound (y := z) ⟨max_le' hJ.1 hX.c, le_min' hJ.2 hX.C⟩ fun J hJ => ?_
  have hB := hX.B
  have hb := hX.b
  have s1 : ((S - J.u - X.B : ℕ) : ℝ) ≤ 10000000 * y := by
    rw [Nat.sub_sub]
    refine sub_le (by positivity) ?_
    push_cast; linarith [hJ.2]
  have s2 : ((S - I.u - X.B : ℕ) : ℝ) ≤ 10000000 * z := by
    rw [Nat.sub_sub]
    refine sub_le (by positivity) ?_
    push_cast; linarith [hI.2]
  refine mk_sound (y := y) ⟨max_le' hI.1 s1, hI.2⟩ fun I' hI' => ?_
  refine mk_sound (y := z) ⟨max_le' hJ.1 s2, hJ.2⟩ fun J' hJ' => ?_
  have s3 : 10000000 * y ≤ ((S - J'.l - X.b : ℕ) : ℝ) := by
    rw [Nat.sub_sub]
    refine le_trans ?_ (sub_ge _ _)
    push_cast; linarith [hJ'.1]
  have s4 : 10000000 * z ≤ ((S - I'.l - X.b : ℕ) : ℝ) := by
    rw [Nat.sub_sub]
    refine le_trans ?_ (sub_ge _ _)
    push_cast; linarith [hI'.1]
  refine mk_sound (y := y) ⟨hI'.1, le_min' hI'.2 s3⟩ fun K hK => ?_
  exact mk_sound (y := z) ⟨hJ'.1, le_min' hJ'.2 s4⟩ fun L hL => hf K L hK hL

theorem rstep_sound {I J K : Iv} {f : Iv → Bool} {x y z : ℝ} (x1 : x ≤ 1) (z1 : z ≤ 1) (h : y = (1 - x) * (1 - z))
    (hI : In I x) (hJ : In J y) (hK : In K z) (hf : ∀ J, In J y → f J = true) : rstep I J K f = true := by
  have hS := S_eq
  have S0 : 0 < S := by unfold S; norm_num
  have x0 : 0 ≤ 1 - x := by linarith
  have z0 : 0 ≤ 1 - z := by linarith
  have ey : 10000000 * y = (10000000 * (1 - x)) * (10000000 * (1 - z)) / 10000000 := by rw [h]; ring
  have p1 : ((S - I.u : ℕ) : ℝ) ≤ 10000000 * (1 - x) := sub_le (by positivity) (by linarith [hI.2])
  have p2 : ((S - K.u : ℕ) : ℝ) ≤ 10000000 * (1 - z) := sub_le (by positivity) (by linarith [hK.2])
  have q1 : 10000000 * (1 - x) ≤ ((S - I.l : ℕ) : ℝ) := le_trans (by linarith [hI.1]) (sub_ge _ _)
  have q2 : 10000000 * (1 - z) ≤ ((S - K.l : ℕ) : ℝ) := le_trans (by linarith [hK.1]) (sub_ge _ _)
  refine mk_sound (y := y) ⟨max_le' hJ.1 ?_, le_min' hJ.2 ?_⟩ hf
  · refine Nat.cast_div_le.trans ?_
    rw [ey, hS]; push_cast
    exact div_le_div_of_nonneg_right (mul_le_mul p1 p2 (by positivity) (by positivity)) (by norm_num)
  · have := Nat.lt_div_mul_add S0 (a := (S - I.l) * (S - K.l))
    have h2 : (((S - I.l) * (S - K.l) : ℕ) : ℝ) ≤ ((S - I.l) * (S - K.l) / S : ℕ) * S + S := by exact_mod_cast this.le
    rw [ey, div_le_iff₀ (by norm_num), ← hS]
    push_cast at h2 ⊢
    have := mul_le_mul q1 q2 (by positivity) (by positivity)
    rw [hS] at *
    linarith

theorem possible_sound {X0 X1 X2 X3 X4 : Box} {w0 w1 w2 w3 w4 : ℝ} (p0 : 0 ≤ w0) (p1 : 0 ≤ w1) (p2 : 0 ≤ w2) (p3 : 0 ≤ w3) (p4 : 0 ≤ w4)
    (l0 : w0 ≤ 1) (l1 : w1 ≤ 1) (l2 : w2 ≤ 1) (l3 : w3 ≤ 1) (l4 : w4 ≤ 1)
    (r0 : w0 = (1 - w4) * (1 - w1)) (r1 : w1 = (1 - w0) * (1 - w2)) (r2 : w2 = (1 - w1) * (1 - w3)) (r3 : w3 = (1 - w2) * (1 - w4))
    (r4 : w4 = (1 - w3) * (1 - w0)) (h0 : Fits X0 w4 (1 - w0 - w4) w0) (h1 : Fits X1 w0 (1 - w1 - w0) w1) (h2 : Fits X2 w1 (1 - w2 - w1) w2)
    (h3 : Fits X3 w2 (1 - w3 - w2) w3) (h4 : Fits X4 w3 (1 - w4 - w3) w4) (n : ℕ) :
    ∀ y0 y1 y2 y3 y4, In y0 w0 → In y1 w1 → In y2 w2 → In y3 w3 → In y4 w4 → possible X0 X1 X2 X3 X4 n y0 y1 y2 y3 y4 = true := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro y0 y1 y2 y3 y4 i0 i1 i2 i3 i4
    unfold possible
    refine vstep_sound h0 p4 p0 i4 i0 fun y4 y0 i4 i0 => vstep_sound h1 p0 p1 i0 i1 fun y0 y1 i0 i1 => vstep_sound h2 p1 p2 i1 i2 fun y1 y2 i1 i2 =>
      vstep_sound h3 p2 p3 i2 i3 fun y2 y3 i2 i3 => vstep_sound h4 p3 p4 i3 i4 fun y3 y4 i3 i4 =>
      rstep_sound l4 l1 r0 i4 i0 i1 fun y0 i0 => rstep_sound l0 l2 r1 i0 i1 i2 fun y1 i1 => rstep_sound l1 l3 r2 i1 i2 i3 fun y2 i2 =>
      rstep_sound l2 l4 r3 i2 i3 i4 fun y3 i3 => rstep_sound l3 l0 r4 i3 i4 i0 fun y4 i4 => ih y0 y1 y2 y3 y4 i0 i1 i2 i3 i4

/-! ### The box at a vertex -/

theorem U_ge (m : ℕ) : 10000000 * cap m ≤ U m := by
  rcases Nat.lt_or_ge m 9 with h | h
  · interval_cases m <;> simp only [cap, U] <;> norm_num
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [cap_ge h, show U (k + 9) = 10000000 from rfl]; norm_num

theorem U_mono_cap {m n : ℕ} (h : m ≤ n) : 10000000 * cap m ≤ U n := le_trans (by linarith [cap_mono h]) (U_ge n)

open Classical in
/-- The status of a row. -/
noncomputable def st (P P' : Prop) : ℕ := if P then 1 else if P' then 2 else 0

theorem st_one {P P' : Prop} : st P P' = 1 ↔ P := by unfold st; split_ifs <;> simp_all
theorem st_two {P P' : Prop} (h : ¬(P ∧ P')) : st P P' = 2 ↔ P' := by unfold st; split_ifs <;> simp_all
theorem st_mem (P P' : Prop) : st P P' ∈ St := by unfold st St; split_ifs <;> simp

theorem nb (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h]
    cases h' : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h') h

theorem hi_sound {ka kb s : ℕ} {z : ℝ} (z1 : z ≤ 1) (h1 : s ≠ 1 → 10000000 * z ≤ U ka) (h2 : s ≠ 2 → 10000000 * z ≤ U kb) :
    10000000 * z ≤ hi ka kb s := by
  have hS := S_eq
  unfold hi
  refine le_min' ?_ ?_
  · by_cases h : s = 1
    · subst h; change _ ≤ ((S : ℕ) : ℝ); linarith
    · rw [show Nat.beq s 1 = false by simpa [nb] using h]; exact h1 h
  · by_cases h : s = 2
    · subst h; change _ ≤ ((S : ℕ) : ℝ); linarith
    · rw [show Nat.beq s 2 = false by simpa [nb] using h]; exact h2 h

theorem lo_sound {ka kb p q : ℕ} {z : ℝ} (z0 : 0 ≤ z) (h1 : p ≠ 1 → q ≠ 1 → 10000000 * (1 - z) ≤ U ka)
    (h2 : p ≠ 2 → q ≠ 2 → 10000000 * (1 - z) ≤ U kb) : (lo ka kb p q : ℝ) ≤ 10000000 * z := by
  have hS := S_eq
  unfold lo
  have key : ∀ v k, (p ≠ v → q ≠ v → 10000000 * (1 - z) ≤ U k) → (((bif Nat.beq p v || Nat.beq q v then 0 else S - U k) : ℕ) : ℝ) ≤ 10000000 * z := by
    intro v k h
    by_cases hp : p = v
    · subst hp; simpa [nb] using z0
    by_cases hq : q = v
    · subst hq; simpa [nb] using z0
    rw [show (Nat.beq p v || Nat.beq q v) = false by simp [nb, hp, hq], Bool.cond_false]
    exact sub_le (by positivity) (by linarith [h hp hq])
  exact max_le' (key 1 ka h1) (key 2 kb h2)

theorem side_sound {v k l s r ml mr : ℕ} (h1 : k ≤ 8 → s = v ∨ l = v ∨ r = v) (h2 : l = v → ml = 0 → s = v) (h3 : r = v → mr = 0 → s = v) :
    side v k l s r ml mr = true := by
  unfold side
  have hk : k ≤ 8 ∨ Nat.ble 9 k = true := by
    rcases Nat.lt_or_ge 8 k with h | h
    · exact Or.inr (Nat.ble_eq_true_of_le h)
    · exact Or.inl h
  simp only [nb]
  by_cases hs : s = v
  · simp [hs]
  have a1 : l = v → ml ≠ 0 := fun h h' => hs (h2 h h')
  have a2 : r = v → mr ≠ 0 := fun h h' => hs (h3 h h')
  rcases hk with h | h
  · rcases h1 h with h | h | h
    · exact absurd h hs
    · by_cases hr : r = v <;> simp_all
    · by_cases hl : l = v <;> simp_all
  · by_cases hl : l = v <;> by_cases hr : r = v <;> simp_all

/-- The entry of `T` for `r` and `r'` bases. -/
def red (r r' : ℕ) : ℕ × ℕ := if r = 0 then (0, 1) else if r' = 0 then (1, 0) else (1, 1)

theorem red_mem (r r' : ℕ) : red r r' ∈ T := by unfold red T; split_ifs <;> simp

theorem red_le {r r' : ℕ} (h : 1 ≤ r + r') : (red r r').1 ≤ r ∧ (red r r').2 ≤ r' ∧ ((red r r').1 = 0 → r = 0) ∧ ((red r r').2 = 0 → r' = 0) := by
  unfold red; split_ifs <;> simp <;> omega

variable {t : Fin 5 → ℝ} {b b' : ℕ} {r r' : Fin 5 → ℕ} {e e' R P R' P' : Fin 5 → Prop}

theorem box_sound (hA : SideRules t b r e R P) (hB : SideRules t b' r' e' R' P') (t0 : ∀ i, 0 < t i) (t1 : ∀ i, t i < 1)
    (ts : ∀ i, t i + t (i + 3) < 1) (hr : ∀ i, 1 ≤ r i + r' i) (dS : ∀ i, ¬(R i ∧ R' i)) (dP : ∀ i, ¬(P i ∧ P' i)) (i : Fin 5) :
    ∃ X, Fits X (t (i + 3)) (1 - t i - t (i + 3)) (t i) ∧ ∀ f, box b b' (red (r (i + 3)) (r' (i + 3))) (red (r i) (r' i)) (red (r (i + 2)) (r' (i + 2))) (st (P (i + 3)) (P' (i + 3))) (st (R i) (R' i))
      (st (P i) (P' i)) f = f X := by
  obtain ⟨a1, a2, a3, a4⟩ := red_le (hr i)
  obtain ⟨-, -, l3, l4⟩ := red_le (hr (i + 3))
  obtain ⟨-, -, m3, m4⟩ := red_le (hr (i + 2))
  have one := fun P P' => (@st_one P P')
  have two := fun i => st_two (dP i)
  have twoS := st_two (dS i)
  set ka := b - (red (r i) (r' i)).1 with hka
  set kb := b' - (red (r i) (r' i)).2 with hkb
  have ka' : b - r i ≤ ka := by omega
  have kb' : b' - r' i ≤ kb := by omega
  have sA : side 1 ka (st (P (i + 3)) (P' (i + 3))) (st (R i) (R' i)) (st (P i) (P' i)) (red (r (i + 3)) (r' (i + 3))).1
      (red (r (i + 2)) (r' (i + 2))).1 = true := by
    refine side_sound (fun h => ?_) (fun h h' => ?_) fun h h' => ?_
    · rw [one, one, one]
      rcases hA.some_row i (by omega) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · rw [one] at h ⊢
      have := hA.drop_left (i + 3) h (l3 h'); rwa [i32] at this
    · rw [one] at h ⊢
      exact hA.drop_right i h (m3 h')
  have sB : side 2 kb (st (P (i + 3)) (P' (i + 3))) (st (R i) (R' i)) (st (P i) (P' i)) (red (r (i + 3)) (r' (i + 3))).2
      (red (r (i + 2)) (r' (i + 2))).2 = true := by
    refine side_sound (fun h => ?_) (fun h h' => ?_) fun h h' => ?_
    · rw [twoS, two, two]
      rcases hB.some_row i (by omega) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · rw [twoS]; rw [two] at h
      have := hB.drop_left (i + 3) h (l4 h'); rwa [i32] at this
    · rw [twoS]; rw [two] at h
      exact hB.drop_right i h (m4 h')
  have q0 : 0 < 1 - t i - t (i + 3) := by linarith [ts i]
  have mA : ∀ {z : ℝ} {k : ℕ}, z ≤ cap k → k ≤ ka → 10000000 * z ≤ U ka := fun h hk => le_trans (by linarith) (U_mono_cap hk)
  have mB : ∀ {z : ℝ} {k : ℕ}, z ≤ cap k → k ≤ kb → 10000000 * z ≤ U kb := fun h hk => le_trans (by linarith) (U_mono_cap hk)
  have nP := fun P P' => not_congr (@st_one P P')
  have hA1 : 10000000 * t (i + 3) ≤ hi ka kb (st (P (i + 3)) (P' (i + 3))) := hi_sound (t1 _).le
    (fun h => mA (hA.no_pair (i + 3) ((nP _ _).1 h)) (by rw [i32]; omega)) (fun h => mB (hB.no_pair (i + 3) ((not_congr (two _)).1 h)) (by rw [i32]; omega))
  have hB1 : 10000000 * (1 - t i - t (i + 3)) ≤ hi ka kb (st (R i) (R' i)) := hi_sound (by linarith [t0 i, t0 (i + 3)])
    (fun h => mA (hA.no_single i ((nP _ _).1 h)) ka') (fun h => mB (hB.no_single i ((not_congr twoS).1 h)) kb')
  have hC1 : 10000000 * t i ≤ hi ka kb (st (P i) (P' i)) := hi_sound (t1 _).le
    (fun h => mA (hA.no_pair i ((nP _ _).1 h)) (by omega)) (fun h => mB (hB.no_pair i ((not_congr (two _)).1 h)) (by omega))
  have ne : ∀ {n : ℕ} {z : ℝ}, 0 < z → 10000000 * z ≤ n → Nat.beq n 0 = false := fun {n z} hz h => by
    have : (0 : ℝ) < n := by linarith
    have : 0 < n := by exact_mod_cast this
    simpa [nb] using this.ne'
  refine ⟨⟨lo ka kb (st (R i) (R' i)) (st (P i) (P' i)), hi ka kb (st (P (i + 3)) (P' (i + 3))),
      lo (ka + 1) (kb + 1) (st (P (i + 3)) (P' (i + 3))) (st (P i) (P' i)), hi ka kb (st (R i) (R' i)),
      lo ka kb (st (P (i + 3)) (P' (i + 3))) (st (R i) (R' i)), hi ka kb (st (P i) (P' i))⟩, ⟨?_, hA1, ?_, hB1, ?_, hC1⟩, fun f => by
    unfold box
    rw [fc_eq, fc_eq, sA, sB, Bool.and_self, Bool.cond_true, fc_eq, fc_eq, fc_eq, ne (t0 _) hA1, ne q0 hB1, ne (t0 _) hC1, Bool.or_self,
      Bool.or_self, Bool.cond_false, fc_eq, fc_eq, fc_eq]⟩
  · refine lo_sound (t0 _).le (fun h h' => ?_) fun h h' => ?_
    · exact mA (hA.only_left i ((nP _ _).1 h) ((nP _ _).1 h')) ka'
    · exact mB (hB.only_left i ((not_congr twoS).1 h) ((not_congr (two _)).1 h')) kb'
  · refine lo_sound q0.le (fun h h' => ?_) fun h h' => ?_
    · refine le_trans ?_ (U_mono_cap (show b - r i + 1 ≤ ka + 1 by omega))
      linarith [hA.only_single i ((nP _ _).1 h') ((nP _ _).1 h)]
    · refine le_trans ?_ (U_mono_cap (show b' - r' i + 1 ≤ kb + 1 by omega))
      linarith [hB.only_single i ((not_congr (two _)).1 h') ((not_congr (two _)).1 h)]
  · refine lo_sound (t0 _).le (fun h h' => ?_) fun h h' => ?_
    · exact mA (hA.only_right i ((nP _ _).1 h') ((nP _ _).1 h)) ka'
    · exact mB (hB.only_right i ((not_congr twoS).1 h') ((not_congr (two _)).1 h)) kb'

/-- **The checker is sound.**  More general than the text: no upper bound for the number of bases through a vertex, no condition on edges. -/
theorem check_sound {g : List ℕ → List ℕ → List (ℕ × ℕ) → Bool} (hc : ∀ v ∈ T, ∀ w ∈ T, check g b b' v w = true) (hA : SideRules t b r e R P) (hB : SideRules t b' r' e' R' P')
    (t0 : ∀ i, 0 < t i) (t1 : ∀ i, t i < 1) (rel : ∀ i, t i = (1 - t (i + 3)) * (1 - t (i + 2))) (hr : ∀ i, 1 ≤ r i + r' i)
    (dS : ∀ i, ¬(R i ∧ R' i)) (dP : ∀ i, ¬(P i ∧ P' i)) :
    g [st (P 0) (P' 0), st (P 2) (P' 2), st (P 4) (P' 4), st (P 1) (P' 1), st (P 3) (P' 3)]
      [st (R 0) (R' 0), st (R 2) (R' 2), st (R 4) (R' 4), st (R 1) (R' 1), st (R 3) (R' 3)]
      [red (r 0) (r' 0), red (r 2) (r' 2), red (r 4) (r' 4), red (r 1) (r' 1), red (r 3) (r' 3)] = true := by
  have ts : ∀ i, t i + t (i + 3) < 1 := fun i => by
    have h := rel i
    have h1 := t0 (i + 2)
    have h2 := t1 (i + 3)
    nlinarith
  have B := box_sound hA hB t0 t1 ts hr dS dP
  obtain ⟨X0, F0, e0⟩ := B 0
  obtain ⟨X1, F1, e1⟩ := B 2
  obtain ⟨X2, F2, e2⟩ := B 4
  obtain ⟨X3, F3, e3⟩ := B 1
  obtain ⟨X4, F4, e4⟩ := B 3
  change Fits X0 (t 3) (1 - t 0 - t 3) (t 0) at F0
  change Fits X1 (t 0) (1 - t 2 - t 0) (t 2) at F1
  change Fits X2 (t 2) (1 - t 4 - t 2) (t 4) at F2
  change Fits X3 (t 4) (1 - t 1 - t 4) (t 1) at F3
  change Fits X4 (t 1) (1 - t 3 - t 1) (t 3) at F4
  have h := hc _ (red_mem (r 3) (r' 3)) _ (red_mem (r 0) (r' 0))
  unfold check at h
  simp only [List.all_eq_true] at h
  have h := h _ (st_mem (P 3) (P' 3)) _ (st_mem (P 0) (P' 0)) _ (st_mem (R 0) (R' 0)) _ (red_mem (r 2) (r' 2))
  rw [show box b b' (red (r 3) (r' 3)) (red (r 0) (r' 0)) (red (r 2) (r' 2)) (st (P 3) (P' 3)) (st (R 0) (R' 0)) (st (P 0) (P' 0)) = fun f => f X0
    from funext e0] at h
  simp only [List.all_eq_true] at h
  have h := h _ (st_mem (P 2) (P' 2)) _ (st_mem (R 2) (R' 2)) _ (red_mem (r 4) (r' 4))
  rw [show box b b' (red (r 0) (r' 0)) (red (r 2) (r' 2)) (red (r 4) (r' 4)) (st (P 0) (P' 0)) (st (R 2) (R' 2)) (st (P 2) (P' 2)) = fun f => f X1
    from funext e1] at h
  simp only [List.all_eq_true] at h
  have h := h _ (st_mem (P 4) (P' 4)) _ (st_mem (R 4) (R' 4)) _ (red_mem (r 1) (r' 1))
  rw [show box b b' (red (r 2) (r' 2)) (red (r 4) (r' 4)) (red (r 1) (r' 1)) (st (P 2) (P' 2)) (st (R 4) (R' 4)) (st (P 4) (P' 4)) = fun f => f X2
    from funext e2] at h
  simp only [List.all_eq_true] at h
  have h := h _ (st_mem (P 1) (P' 1)) _ (st_mem (R 1) (R' 1))
  rw [show box b b' (red (r 4) (r' 4)) (red (r 1) (r' 1)) (red (r 3) (r' 3)) (st (P 4) (P' 4)) (st (R 1) (R' 1)) (st (P 1) (P' 1)) = fun f => f X3
    from funext e3] at h
  simp only [List.all_eq_true] at h
  have h := h _ (st_mem (R 3) (R' 3))
  rw [show box b b' (red (r 1) (r' 1)) (red (r 3) (r' 3)) (red (r 0) (r' 0)) (st (P 1) (P' 1)) (st (R 3) (R' 3)) (st (P 3) (P' 3)) = fun f => f X4
    from funext e4] at h
  have p := possible_sound (t0 0).le (t0 2).le (t0 4).le (t0 1).le (t0 3).le (t1 0).le (t1 2).le (t1 4).le (t1 1).le (t1 3).le (rel 0)
    (rel 2) (rel 4) (rel 1) (rel 3) F0 F1 F2 F3 F4 4 full full full full full
  have fu : ∀ i, In full (t i) := fun i => ⟨by simpa [full] using (t0 i).le, by
    change _ ≤ ((S : ℕ) : ℝ); rw [S_eq]; linarith [t1 i]⟩
  beta_reduce at h
  rwa [p (fu _) (fu _) (fu _) (fu _) (fu _), Bool.not_true, Bool.false_or] at h

/-- The conclusion `eleven` in words. -/
theorem eleven_sound (hr : ∀ i, 1 ≤ r i + r' i) (dS : ∀ i, ¬(R i ∧ R' i)) (dP : ∀ i, ¬(P i ∧ P' i))
    (h : eleven b b' [st (P 0) (P' 0), st (P 2) (P' 2), st (P 4) (P' 4), st (P 1) (P' 1), st (P 3) (P' 3)]
      [st (R 0) (R' 0), st (R 2) (R' 2), st (R 4) (R' 4), st (R 1) (R' 1), st (R 3) (R' 3)]
      [red (r 0) (r' 0), red (r 2) (r' 2), red (r 4) (r' 4), red (r 1) (r' 1), red (r 3) (r' 3)] = true) :
    (b ≤ 6 ∧ ∀ i, P i ∧ ¬R i ∧ 1 ≤ r i) ∨ (b' ≤ 6 ∧ ∀ i, P' i ∧ ¬R' i ∧ 1 ≤ r' i) := by
  unfold eleven at h
  simp only [List.map_cons, List.map_nil, Bool.or_eq_true] at h
  have one := fun P P' => (@st_one P P')
  rcases h with h | h
  · simp only [good, nb, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      Nat.ble_eq] at h
    obtain ⟨⟨⟨h6, p0, p1, p2, p3, p4⟩, s0, s1, s2, s3, s4⟩, q0, q1, q2, q3, q4⟩ := h
    have a1 : ∀ i, P i ∧ ¬R i ∧ ((red (r i) (r' i)).1 ≠ 0) := by
      intro i
      fin_cases i
      · exact ⟨(one _ _).1 p0.symm, fun h => s0 ((one _ _).2 h).symm, by simpa using (Nat.pos_iff_ne_zero.1 q0)⟩
      · exact ⟨(one _ _).1 p3.symm, fun h => s3 ((one _ _).2 h).symm, by simpa using (Nat.pos_iff_ne_zero.1 q3)⟩
      · exact ⟨(one _ _).1 p1.symm, fun h => s1 ((one _ _).2 h).symm, by simpa using (Nat.pos_iff_ne_zero.1 q1)⟩
      · exact ⟨(one _ _).1 p4.symm, fun h => s4 ((one _ _).2 h).symm, by simpa using (Nat.pos_iff_ne_zero.1 q4)⟩
      · exact ⟨(one _ _).1 p2.symm, fun h => s2 ((one _ _).2 h).symm, by simpa using (Nat.pos_iff_ne_zero.1 q2)⟩
    exact Or.inl ⟨h6, fun i => ⟨(a1 i).1, (a1 i).2.1, by have := (a1 i).2.2; have := (red_le (hr i)).1; omega⟩⟩
  · simp only [good, nb, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      Nat.ble_eq] at h
    obtain ⟨⟨⟨h6, p0, p1, p2, p3, p4⟩, s0, s1, s2, s3, s4⟩, q0, q1, q2, q3, q4⟩ := h
    have two := fun i => st_two (dP i)
    have twoS := fun i => st_two (dS i)
    have a1 : ∀ i, P' i ∧ ¬R' i ∧ ((red (r i) (r' i)).2 ≠ 0) := by
      intro i
      fin_cases i
      · exact ⟨(two _).1 p0.symm, fun h => s0 ((twoS _).2 h).symm, by simpa using (Nat.pos_iff_ne_zero.1 q0)⟩
      · exact ⟨(two _).1 p3.symm, fun h => s3 ((twoS _).2 h).symm, by simpa using (Nat.pos_iff_ne_zero.1 q3)⟩
      · exact ⟨(two _).1 p1.symm, fun h => s1 ((twoS _).2 h).symm, by simpa using (Nat.pos_iff_ne_zero.1 q1)⟩
      · exact ⟨(two _).1 p4.symm, fun h => s4 ((twoS _).2 h).symm, by simpa using (Nat.pos_iff_ne_zero.1 q4)⟩
      · exact ⟨(two _).1 p2.symm, fun h => s2 ((twoS _).2 h).symm, by simpa using (Nat.pos_iff_ne_zero.1 q2)⟩
    exact Or.inr ⟨h6, fun i => ⟨(a1 i).1, (a1 i).2.1, by have := (a1 i).2.2; have := (red_le (hr i)).2.1; omega⟩⟩

theorem notBoth_sound (dS : ∀ i, ¬(R i ∧ R' i)) {p : List ℕ} {v : List (ℕ × ℕ)}
    (h : notBoth p [st (R 0) (R' 0), st (R 2) (R' 2), st (R 4) (R' 4), st (R 1) (R' 1), st (R 3) (R' 3)] v = true) :
    (∀ i, ¬R i) ∨ ∀ i, ¬R' i := by
  have twoS := fun i => st_two (dS i)
  have one := fun P P' => (@st_one P P')
  simp only [notBoth, nb, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  rcases h with ⟨s0, s1, s2, s3, s4⟩ | ⟨s0, s1, s2, s3, s4⟩
  · left; intro i; fin_cases i
    · exact fun h => s0 ((one _ _).2 h).symm
    · exact fun h => s3 ((one _ _).2 h).symm
    · exact fun h => s1 ((one _ _).2 h).symm
    · exact fun h => s4 ((one _ _).2 h).symm
    · exact fun h => s2 ((one _ _).2 h).symm
  · right; intro i; fin_cases i
    · exact fun h => s0 ((twoS _).2 h).symm
    · exact fun h => s3 ((twoS _).2 h).symm
    · exact fun h => s1 ((twoS _).2 h).symm
    · exact fun h => s4 ((twoS _).2 h).symm
    · exact fun h => s2 ((twoS _).2 h).symm

end Tab
end PentagonCut
