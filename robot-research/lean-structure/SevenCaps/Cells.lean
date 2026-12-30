import SevenCaps.Rows

/-!
# The tree of cells

`leaf_sound`: what an accepted cell gives for every base whose squared heights lie in it.  `tri_sound`: every ordered
point of an accepted tree lies in an accepted cell.
-/

open MeasureTheory Metric Set Real CapCircles

namespace SevenCaps

variable {X : ℕ → ℝ} {u : ℝ → AddCircle Per} {loc : AddCircle Per → ℝ} {z : ℕ → ℝ}
  {gap : ℝ → ℝ → Set (AddCircle Per)}

/-! ### Spacings that do not depend on the vertex -/

theorem farOK_sound (H : Config X u loc z gap) {N i j s k : ℕ} (hk : k < 3) (hN : 0 < N) (hi : i ≤ N) (hj : j ≤ N)
    (hx : (i : ℝ) / N ≤ X k) (hy : (j : ℝ) / N ≤ X (k + 1)) (h : farOK N i j s = true) (hs : s % 2 ≠ 0) :
    ((s / 2 : ℕ) : ℝ) ≤ z (k + 1) - z k := by
  have hP := Per_pos
  obtain ⟨D1, D2⟩ := H.step k hk
  unfold farOK at h
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true] at h
  set g := s / 2
  rcases h with (h | h) | ⟨h, h'⟩
  · exact absurd (Nat.eq_of_beq_eq_true h) hs
  · have h1 : ((4 * g : ℕ) : ℝ) ≤ ((W : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true h
    rw [W_cast] at h1; push_cast at h1; linarith
  · have h2 := Nat.le_of_ble_eq_true h
    obtain ⟨h3, h4⟩ := of_decide_eq_true h'
    by_contra hcon
    push Not at hcon
    have h2' : 2 * (g : ℝ) ≤ Per := by rw [← W_cast]; exact_mod_cast h2
    have hc := cosLo_sound g h2
    have hlt : Real.cos (rad g) < Real.cos (rad (z (k + 1) - z k)) := by
      apply Real.cos_lt_cos_of_nonneg_of_le_pi (rad_nonneg (by linarith)) (rad_le_pi h2')
      have := Real.pi_pos
      unfold rad Per; gcongr
    have ho := H.orth k hk
    set c := Real.cos (rad (z (k + 1) - z k))
    have hS := S_pos
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have x1 := H.X_lt k; have y1 := H.X_lt (k + 1)
    have x0 := H.X_nonneg k; have y0 := H.X_nonneg (k + 1)
    set e : ℝ := -((cosLo g : ℝ) / S) with he
    have h3' : (cosLo g : ℝ) ≤ 0 := by exact_mod_cast h3
    have e0 : 0 ≤ e := by rw [he, neg_nonneg]; exact div_nonpos_of_nonpos_of_nonneg h3' hS.le
    have hce : -c < e := by rw [he]; linarith
    have p1 : 0 < 1 - X k := by linarith
    have p2 : 0 < 1 - X (k + 1) := by linarith
    -- in numbers: `e² (N - i)(N - j) ≤ i j`
    have h4' : e ^ 2 * (((N : ℝ) - i) * (N - j)) ≤ i * j := by
      have h5 : (((cosLo g) ^ 2 * ((N - i) * (N - j) : ℕ) : ℤ) : ℝ) ≤ ((((i * j * (S * S) : ℕ) : ℤ)) : ℝ) := by
        exact_mod_cast h4
      push_cast at h5
      rw [Nat.cast_sub hi, Nat.cast_sub hj] at h5
      have : e ^ 2 * (((N : ℝ) - i) * (N - j)) = (cosLo g : ℝ) ^ 2 * ((N - i) * (N - j)) / (S * S) := by
        rw [he]; field_simp
      rw [this, div_le_iff₀ (by positivity)]
      exact h5
    have i0 : (0 : ℝ) ≤ i / N := by positivity
    have j0 : (0 : ℝ) ≤ j / N := by positivity
    have h6 : e ^ 2 * ((1 - X k) * (1 - X (k + 1))) ≤ X k * X (k + 1) := by
      calc e ^ 2 * ((1 - X k) * (1 - X (k + 1))) ≤ e ^ 2 * ((1 - i / N) * (1 - j / N)) := by
            gcongr
            linarith
        _ = e ^ 2 * (((N : ℝ) - i) * (N - j)) / (N * N) := by field_simp
        _ ≤ (i * j) / (N * N) := by gcongr
        _ = i / N * (j / N) := by field_simp
        _ ≤ X k * X (k + 1) := by gcongr
    have h7 : e * (√(1 - X k) * √(1 - X (k + 1))) ≤ √(X k) * √(X (k + 1)) := by
      rw [← Real.sqrt_mul p1.le, ← Real.sqrt_mul x0]
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact h6
    have p3 : 0 < √(1 - X k) * √(1 - X (k + 1)) := mul_pos (Real.sqrt_pos.2 p1) (Real.sqrt_pos.2 p2)
    have := mul_lt_mul_of_pos_left hce p3
    linarith

theorem source_ok {s a b : ℕ} {k : ℕ → ℕ} (h : source s a b k < 2 * LIM) :
    ∃ L, source s a b k = k L ∧ ((s % 2 ≠ 0 ∧ L = s / 2) ∨
      (s % 2 = 0 ∧ sep (arc a (s / 2)) (arc b (s / 2)) = true ∧ L = arc a (s / 2) + arc b (s / 2))) := by
  unfold source at h ⊢
  rcases hb : Nat.beq (s % 2) 1 with _ | _
  · rw [hb, Bool.cond_false] at h
    obtain ⟨h1, h2⟩ := cond_ok h
    refine ⟨_, by rw [Bool.cond_false, h2], Or.inr ⟨?_, h1, rfl⟩⟩
    by_contra hcon
    have : s % 2 = 1 := by omega
    rw [this] at hb
    exact absurd hb (by decide)
  · have := Nat.eq_of_beq_eq_true hb
    exact ⟨_, by rw [Bool.cond_true], Or.inl ⟨by omega, rfl⟩⟩

/-! ### All rows -/

/-- Sum over the rows with bounds `σ 0`, `σ 1`, … for the scores. -/
noncomputable def rowSum : List Row → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | R :: l, σ => R.w * R.l ^ 2 * σ 0 + rowSum l fun n => σ (n + 1)

/-- Sum over the single circles with bounds `T c`. -/
noncomputable def circleSum : List (ℕ × ℕ) → (ℕ × ℕ → ℝ) → ℝ
  | [], _ => 0
  | c :: l, T => c.2 * T c + circleSum l T

/-- One base against the whole law: bounds for its gap on every circle, for its score in every row, with weighted sum
at most `v`. -/
def BaseOK (Λ : Law) (gap : ℝ → ℝ → Set (AddCircle Per)) (v : ℝ) : Prop :=
  ∃ (T : ℕ × ℕ → ℝ) (σ : ℕ → ℝ), (∀ c ∈ Λ.circles, volume.real (gapAt gap (Λ.radii.getD c.1 0)) ≤ T c) ∧
    (∀ n R, Λ.rows[n]? = some R → 0 < R.w → HasPieces volume (R.d : ℝ) (R.l / 4) (gapAt gap (Λ.radii.getD R.r 0))
      (gapAt gap (Λ.radii.getD R.s 0)) (σ n)) ∧
    circleSum Λ.circles T + rowSum Λ.rows σ ≤ v

section Leaf
variable {l : Fin 3 → ℝ} (hl : IsWeight l) (H : Config X u loc z gap) {radii : List ℕ} {x y w : Fin 3 → ℕ}
  (hA : ∀ ρ, Arcs X (radii.getD ρ 0) (avg l fun v => arc (x v) ρ) (avg l fun v => arc (y v) ρ) (avg l fun v => arc (w v) ρ))
include hl H hA

theorem circles_sound (L : List (ℕ × ℕ)) : ∃ T : ℕ × ℕ → ℝ, (∀ c ∈ L, volume.real (gapAt gap (radii.getD c.1 0)) ≤ T c) ∧
    circleSum L T ≤ avg l (fun v => (circlesVal (x v) (y v) (w v) L : ℕ)) := by
  refine ⟨fun c => avg l fun v => ((W - 2 * (arc (x v) c.1 + arc (y v) c.1 + arc (w v) c.1) : ℕ) : ℝ), fun c _ => ?_, ?_⟩
  · have h := H.gap_measure (h := radii.getD c.1 0) (a := pick (avg l fun v => (arc (x v) c.1 : ℝ))
      (avg l fun v => (arc (y v) c.1 : ℝ)) (avg l fun v => (arc (w v) c.1 : ℝ))) (fun k hk => by
        interval_cases k
        exacts [(hA c.1).h₀, (hA c.1).h₁, (hA c.1).h₂])
    simp only [pick] at h
    refine h.trans ?_
    have h1 : ∀ v, Per - 2 * ((arc (x v) c.1 : ℝ) + arc (y v) c.1 + arc (w v) c.1) ≤
        ((W - 2 * (arc (x v) c.1 + arc (y v) c.1 + arc (w v) c.1) : ℕ) : ℝ) := fun v => by
      have := cast_sub_ge W (2 * (arc (x v) c.1 + arc (y v) c.1 + arc (w v) c.1))
      rw [W_cast] at this; push_cast at this; exact this
    refine le_trans (le_of_eq ?_) (avg_mono hl h1)
    unfold avg; linear_combination (-Per) * hl.sum
  · induction L with
    | nil => simp only [circleSum, circlesVal, Nat.cast_zero]; rw [avg_const hl]
    | cons c L ih =>
      simp only [circleSum, circlesVal, Nat.cast_add]
      rw [avg_add]
      refine add_le_add (le_of_eq ?_) ih
      rw [← avg_mul]
      simp only [Nat.cast_mul]

theorem rows_sound {L₀ L₁ L₂ : Fin 3 → ℕ} (hL₀ : avg l (fun v => (L₀ v : ℝ)) ≤ z 1 - z 0)
    (hL₁ : avg l (fun v => (L₁ v : ℝ)) ≤ z 2 - z 1) (hL₂ : avg l (fun v => (L₂ v : ℝ)) ≤ z 3 - z 2) (L : List Row) :
    (∀ R ∈ L, 4 ≤ R.l) → ∀ c, (∀ v, rowsVal (x v) (y v) (w v) (L₀ v) (L₁ v) (L₂ v) L c < LIM) →
    ∃ σ : ℕ → ℝ, (∀ n R, L[n]? = some R → 0 < R.w → HasPieces volume (R.d : ℝ) (R.l / 4) (gapAt gap (radii.getD R.r 0))
      (gapAt gap (radii.getD R.s 0)) (σ n)) ∧
      rowSum L σ ≤ avg l (fun v => (rowsVal (x v) (y v) (w v) (L₀ v) (L₁ v) (L₂ v) L c : ℕ)) := by
  induction L with
  | nil =>
    intro _ c _
    refine ⟨fun _ => 0, by simp, ?_⟩
    simp only [rowSum, rowsVal, Nat.cast_zero]; rw [avg_const hl]
  | cons R L ih =>
    intro h4 c hv
    simp only [rowsVal] at hv
    obtain ⟨σ, h1, h2⟩ := ih (fun R hR => h4 R (by simp [hR])) (c / 16777216) (fun v => by have := hv v; omega)
    have hm : 4 ≤ R.l := h4 R (by simp)
    have hm' : (4 : ℝ) ≤ R.l := by exact_mod_cast hm
    refine ⟨fun n => match n with
      | 0 => avg l (fun v => (rowVal R (x v) (y v) (w v) (L₀ v) (L₁ v) (L₂ v) (c % 16777216) : ℕ)) / R.l ^ 2
      | n + 1 => σ n, ?_, ?_⟩
    · intro n R' hn hw
      cases n with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
        subst hn
        refine row_pieces hl H hm (hA _) (hA _) hL₀ hL₁ hL₂ fun v => ?_
        have h5 := hv v
        have := Nat.le_mul_of_pos_left (rowVal R (x v) (y v) (w v) (L₀ v) (L₁ v) (L₂ v) (c % 16777216)) hw
        omega
      | succ n =>
        simp only [List.getElem?_cons_succ] at hn
        exact h1 n R' hn hw
    · simp only [rowSum, rowsVal, Nat.cast_add]
      rw [avg_add]
      refine add_le_add (le_of_eq ?_) h2
      simp only [Nat.cast_mul]
      rw [avg_mul]
      field_simp

end Leaf

/-- **All vertices of a cell.** -/
theorem vertices_sound {l : Fin 3 → ℝ} (hl : IsWeight l) (H : Config X u loc z gap) {Λ : Law}
    (hrow : ∀ R ∈ Λ.rows, 4 ≤ R.l) {x y w : Fin 3 → ℕ}
    (hA : ∀ ρ, Arcs X (Λ.radii.getD ρ 0) (avg l fun v => arc (x v) ρ) (avg l fun v => arc (y v) ρ)
      (avg l fun v => arc (w v) ρ)) {N i j k s₀ s₁ s₂ c lim : ℕ} (hN : 0 < N) (hi : i ≤ N) (hj : j ≤ N) (hk : k ≤ N)
    (hx : (i : ℝ) / N ≤ X 0) (hy : (j : ℝ) / N ≤ X 1) (hz : (k : ℝ) / N ≤ X 2)
    (f₀ : farOK N i j s₀ = true) (f₁ : farOK N j k s₁ = true) (f₂ : farOK N k i s₂ = true) (hlim : lim ≤ LIM)
    (hv : ∀ v, 7 * vertexVal Λ s₀ s₁ s₂ c (x v) (y v) (w v) < lim) : ∃ t, 7 * t < (lim : ℝ) ∧ BaseOK Λ gap t := by
  have hv' : ∀ v, vertexVal Λ s₀ s₁ s₂ c (x v) (y v) (w v) < LIM := fun v => by have := hv v; omega
  have h0 := fun v => source_ok (lt_of_lt_of_le (hv' v) (by omega))
  choose L₀ e₀ q₀ using h0
  have h1 := fun v => source_ok (lt_of_lt_of_le (lt_of_eq_of_lt (e₀ v).symm (hv' v)) (by omega : LIM ≤ 2 * LIM))
  choose L₁ e₁ q₁ using h1
  have h2 := fun v => source_ok (lt_of_lt_of_le (lt_of_eq_of_lt (e₁ v).symm (lt_of_eq_of_lt (e₀ v).symm (hv' v)))
    (by omega : LIM ≤ 2 * LIM))
  choose L₂ e₂ q₂ using h2
  have ev : ∀ v, vertexVal Λ s₀ s₁ s₂ c (x v) (y v) (w v) = circlesVal (x v) (y v) (w v) Λ.circles +
      rowsVal (x v) (y v) (w v) (L₀ v) (L₁ v) (L₂ v) Λ.rows c := fun v => (e₀ v).trans ((e₁ v).trans (e₂ v))
  -- the three common spacings
  have key : ∀ (s a b : ℕ) (hab : a < b) (hb : b ≤ 3) (hne : b ≠ a + 3) (L P Q : Fin 3 → ℕ),
      (s % 2 ≠ 0 → ((s / 2 : ℕ) : ℝ) ≤ z b - z a) →
      (∀ ρ, HalfOK (Λ.radii.getD ρ 0) (X a) (avg l fun v => arc (P v) ρ)) →
      (∀ ρ, HalfOK (Λ.radii.getD ρ 0) (X b) (avg l fun v => arc (Q v) ρ)) →
      (∀ v, (s % 2 ≠ 0 ∧ L v = s / 2) ∨ (s % 2 = 0 ∧ sep (arc (P v) (s / 2)) (arc (Q v) (s / 2)) = true ∧
        L v = arc (P v) (s / 2) + arc (Q v) (s / 2))) → avg l (fun v => (L v : ℝ)) ≤ z b - z a := by
    intro s a b hab hb hne L P Q hfar hP hQ hq
    by_cases hs : s % 2 = 0
    · have h3 : ∀ v, sep (arc (P v) (s / 2)) (arc (Q v) (s / 2)) = true ∧
          L v = arc (P v) (s / 2) + arc (Q v) (s / 2) := fun v => by
        rcases hq v with h | h
        · exact absurd hs h.1
        · exact h.2
      have := H.sum_le hab hb hne (hP (s / 2)) (hQ (s / 2)) (sep_avg hl fun v => (h3 v).1)
      rw [← avg_add] at this
      refine le_trans (le_of_eq ?_) this
      congr 1; funext v; rw [(h3 v).2]; push_cast; rfl
    · have h3 : ∀ v, L v = s / 2 := fun v => by
        rcases hq v with h | h
        · exact h.2
        · exact absurd h.1 hs
      simp only [h3]
      rw [avg_const hl]
      exact hfar hs
  have g₀ := key s₀ 0 1 (by norm_num) (by norm_num) (by norm_num) L₀ x y
    (farOK_sound H (k := 0) (by norm_num) hN hi hj hx hy f₀) (fun ρ => (hA ρ).h₀) (fun ρ => (hA ρ).h₁) q₀
  have g₁ := key s₁ 1 2 (by norm_num) (by norm_num) (by norm_num) L₁ y w
    (farOK_sound H (k := 1) (by norm_num) hN hj hk hy hz f₁) (fun ρ => (hA ρ).h₁) (fun ρ => (hA ρ).h₂) q₁
  have g₂ := key s₂ 2 3 (by norm_num) (by norm_num) (by norm_num) L₂ w x
    (farOK_sound H (k := 2) (by norm_num) hN hk hi hz (by rw [H.X_three]; exact hx) f₂) (fun ρ => (hA ρ).h₂)
    (fun ρ => by rw [H.X_three]; exact (hA ρ).h₀) q₂
  obtain ⟨T, t1, t2⟩ := circles_sound hl H hA Λ.circles
  obtain ⟨σ, r1, r2⟩ := rows_sound hl H hA g₀ g₁ g₂ Λ.rows hrow c (fun v => by have := hv' v; rw [ev v] at this; omega)
  refine ⟨avg l (fun v => (vertexVal Λ s₀ s₁ s₂ c (x v) (y v) (w v) : ℕ)), ?_, T, σ, t1, r1, ?_⟩
  · rw [← avg_mul]
    exact avg_lt hl fun v => by exact_mod_cast hv v
  · refine (add_le_add t2 r2).trans (le_of_eq ?_)
    rw [← avg_add]
    congr 1; funext v; rw [ev v]; push_cast; rfl

/-! ### Cells -/

/-- The point with squared heights `X` has coordinates `a`, `b`, `c` (between 0 and 1) in the cell `(i, j, k) / N`, of
the first type (`t = true`, `a + b + c = 1`) or the second (`a + b + c = 2`). -/
structure InCell (X : ℕ → ℝ) (N i j k : ℕ) (t : Bool) (a b c : ℝ) : Prop where
  N_pos : 0 < N
  a0 : 0 ≤ a
  a1 : a ≤ 1
  b0 : 0 ≤ b
  b1 : b ≤ 1
  c0 : 0 ≤ c
  c1 : c ≤ 1
  x : X 0 = (i + a) / N
  y : X 1 = (j + b) / N
  z : X 2 = (k + c) / N
  sum : a + b + c = if t then 1 else 2

theorem leaf_sound (H : Config X u loc z gap) {Λ : Law} (hrow : ∀ R ∈ Λ.rows, 4 ≤ R.l) {N i j k : ℕ} {t : Bool}
    {a b c : ℝ} (hc : InCell X N i j k t a b c) {P Q R s₀ s₁ s₂ ch lim : ℕ} (hP : ArcsOK Λ.radii P N i)
    (hQ : ArcsOK Λ.radii Q N j) (hR : ArcsOK Λ.radii R N k) (hlim : lim ≤ LIM)
    (h : leafOK Λ lim N i j k t P Q R s₀ s₁ s₂ ch = true) : ∃ v, 7 * v < (lim : ℝ) ∧ BaseOK Λ gap v := by
  obtain ⟨hN, a0, a1, b0, b1, c0, c1, hx, hy, hz, hs⟩ := hc
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have le : ∀ (i : ℕ) (k : ℕ) (a : ℝ), 0 ≤ a → X k = (i + a) / N → i ≤ N ∧ (i : ℝ) / N ≤ X k := by
    intro i k a ha hX
    have h1 := H.X_lt k
    have h2 : (i : ℝ) / N ≤ X k := by rw [hX]; gcongr; linarith
    refine ⟨?_, h2⟩
    have h3 := h2.trans h1.le
    rw [div_le_one hN'] at h3
    exact_mod_cast h3
  obtain ⟨i1, i2⟩ := le i 0 a a0 hx
  obtain ⟨j1, j2⟩ := le j 1 b b0 hy
  obtain ⟨k1, k2⟩ := le k 2 c c0 hz
  unfold leafOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨f₀, f₁⟩, f₂⟩, h⟩ := h
  have hp := fun ρ => hP ρ a a0 a1
  have hq := fun ρ => hQ ρ b b0 b1
  have hr := fun ρ => hR ρ c c0 c1
  cases t with
  | true =>
    simp only [Bool.cond_true, Bool.and_eq_true, Nat.blt_eq] at h
    simp only [ite_true] at hs
    refine vertices_sound (l := ![a, b, c]) ⟨fun v => by fin_cases v <;> assumption, hs⟩ H hrow
      (x := ![up P, P, P]) (y := ![Q, up Q, Q]) (w := ![R, R, up R]) (fun ρ => ⟨?_, ?_, ?_⟩) hN i1 j1 k1 i2 j2 k2
      f₀ f₁ f₂ hlim (fun v => by fin_cases v; exacts [h.1.1, h.1.2, h.2])
    · have e : avg ![a, b, c] (fun v => ((arc (![up P, P, P] v) ρ : ℕ) : ℝ)) = (1 - a) * arc P ρ + a * arc (up P) ρ := by
        simp only [avg, Matrix.cons_val]; linear_combination (arc P ρ : ℝ) * hs
      rw [e, hx]; exact hp ρ
    · have e : avg ![a, b, c] (fun v => ((arc (![Q, up Q, Q] v) ρ : ℕ) : ℝ)) = (1 - b) * arc Q ρ + b * arc (up Q) ρ := by
        simp only [avg, Matrix.cons_val]; linear_combination (arc Q ρ : ℝ) * hs
      rw [e, hy]; exact hq ρ
    · have e : avg ![a, b, c] (fun v => ((arc (![R, R, up R] v) ρ : ℕ) : ℝ)) = (1 - c) * arc R ρ + c * arc (up R) ρ := by
        simp only [avg, Matrix.cons_val]; linear_combination (arc R ρ : ℝ) * hs
      rw [e, hz]; exact hr ρ
  | false =>
    simp only [Bool.cond_false, Bool.and_eq_true, Nat.blt_eq] at h
    simp only [Bool.false_eq_true, ite_false] at hs
    refine vertices_sound (l := ![1 - a, 1 - b, 1 - c])
      ⟨fun v => by fin_cases v <;> simp <;> assumption, by simp; linarith⟩ H hrow
      (x := ![P, up P, up P]) (y := ![up Q, Q, up Q]) (w := ![up R, up R, R]) (fun ρ => ⟨?_, ?_, ?_⟩) hN i1 j1 k1 i2 j2 k2
      f₀ f₁ f₂ hlim (fun v => by fin_cases v; exacts [h.1.1, h.1.2, h.2])
    · have e : avg ![1 - a, 1 - b, 1 - c] (fun v => ((arc (![P, up P, up P] v) ρ : ℕ) : ℝ)) =
          (1 - a) * arc P ρ + a * arc (up P) ρ := by
        simp only [avg, Matrix.cons_val]; linear_combination (-(arc (up P) ρ : ℝ)) * hs
      rw [e, hx]; exact hp ρ
    · have e : avg ![1 - a, 1 - b, 1 - c] (fun v => ((arc (![up Q, Q, up Q] v) ρ : ℕ) : ℝ)) =
          (1 - b) * arc Q ρ + b * arc (up Q) ρ := by
        simp only [avg, Matrix.cons_val]; linear_combination (-(arc (up Q) ρ : ℝ)) * hs
      rw [e, hy]; exact hq ρ
    · have e : avg ![1 - a, 1 - b, 1 - c] (fun v => ((arc (![up R, up R, R] v) ρ : ℕ) : ℝ)) =
          (1 - c) * arc R ρ + c * arc (up R) ρ := by
        simp only [avg, Matrix.cons_val]; linear_combination (-(arc (up R) ρ : ℝ)) * hs
      rw [e, hz]; exact hr ρ

/-- **The tree covers all ordered points.** -/
theorem tri_sound (H : Config X u loc z gap) (h01 : X 1 ≤ X 0) (h12 : X 2 ≤ X 1) {Λ : Law}
    (hrow : ∀ R ∈ Λ.rows, 4 ≤ R.l) {lim : ℕ} (hlim : lim ≤ LIM) :
    ∀ (T : Tri) (N i j k : ℕ) (t : Bool) (P Q R : Line) (a b c : ℝ), InCell X N i j k t a b c → j ≤ i → k ≤ j →
      LineOK Λ.radii P N i → LineOK Λ.radii Q N j → LineOK Λ.radii R N k →
      triOK Λ lim T N i j k t P Q R = true → ∃ v, 7 * v < (lim : ℝ) ∧ BaseOK Λ gap v := by
  intro T
  induction T with
  | skip =>
    intro N i j k t P Q R a b c _ hij hjk _ _ _ h
    simp only [triOK, Bool.or_eq_true, Nat.blt_eq] at h
    omega
  | leaf s₀ s₁ s₂ ch =>
    intro N i j k t P Q R a b c hc _ _ hP hQ hR h
    exact leaf_sound H hrow hc hP.val hQ.val hR.val hlim h
  | split A B C D iA iB iC iD =>
    intro N i j k t P Q R a b c hc hij hjk hP hQ hR h
    obtain ⟨hN, a0, a1, b0, b1, c0, c1, hx, hy, hz, hs⟩ := hc
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    -- equal numbers: the coordinates are ordered
    have oab : i = j → b ≤ a := fun e => by
      rw [hx, hy, e, div_le_div_iff_of_pos_right hN'] at h01; linarith
    have obc : j = k → c ≤ b := fun e => by
      rw [hy, hz, e, div_le_div_iff_of_pos_right hN'] at h12; linarith
    have lo : ∀ (i : ℕ) (a : ℝ), ((i : ℝ) + a) / N = (((2 * i : ℕ) : ℝ) + 2 * a) / ((2 * N : ℕ) : ℝ) := fun i a => by
      push_cast; field_simp
    have hi : ∀ (i : ℕ) (a : ℝ), ((i : ℝ) + a) / N = (((2 * i + 1 : ℕ) : ℝ) + (2 * a - 1)) / ((2 * N : ℕ) : ℝ) :=
      fun i a => by push_cast; field_simp; ring
    cases t with
    | true =>
      simp only [triOK, Bool.and_eq_true] at h
      simp only [ite_true] at hs
      obtain ⟨⟨⟨hA, hB⟩, hC⟩, hD⟩ := h
      rcases le_or_gt (1 / 2) a with ha | ha
      · exact iB _ _ _ _ _ _ _ _ (2 * a - 1) (2 * b) (2 * c) ⟨by omega, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, hx.trans (hi _ _), hy.trans (lo _ _), hz.trans (lo _ _), by simp; linarith⟩ (by omega)
          (by omega) hP.right hQ.left hR.left hB
      rcases le_or_gt (1 / 2) b with hb | hb
      · have : i ≠ j := fun e => by have := oab e; linarith
        exact iC _ _ _ _ _ _ _ _ (2 * a) (2 * b - 1) (2 * c) ⟨by omega, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, hx.trans (lo _ _), hy.trans (hi _ _), hz.trans (lo _ _), by simp; linarith⟩ (by omega)
          (by omega) hP.left hQ.right hR.left hC
      rcases le_or_gt (1 / 2) c with hc | hc
      · have : j ≠ k := fun e => by have := obc e; linarith
        exact iD _ _ _ _ _ _ _ _ (2 * a) (2 * b) (2 * c - 1) ⟨by omega, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, hx.trans (lo _ _), hy.trans (lo _ _), hz.trans (hi _ _), by simp; linarith⟩ (by omega)
          (by omega) hP.left hQ.left hR.right hD
      · exact iA _ _ _ _ _ _ _ _ (2 * a) (2 * b) (2 * c) ⟨by omega, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, hx.trans (lo _ _), hy.trans (lo _ _), hz.trans (lo _ _), by simp; linarith⟩ (by omega)
          (by omega) hP.left hQ.left hR.left hA
    | false =>
      simp only [triOK, Bool.and_eq_true] at h
      simp only [Bool.false_eq_true, ite_false] at hs
      obtain ⟨⟨⟨hA, hB⟩, hC⟩, hD⟩ := h
      rcases lt_or_ge a (1 / 2) with ha | ha
      · have : i ≠ j := fun e => by have := oab e; linarith
        exact iB _ _ _ _ _ _ _ _ (2 * a) (2 * b - 1) (2 * c - 1) ⟨by omega, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, hx.trans (lo _ _), hy.trans (hi _ _), hz.trans (hi _ _), by simp; linarith⟩
          (by omega) (by omega) hP.left hQ.right hR.right hB
      rcases lt_or_ge b (1 / 2) with hb | hb
      · have : j ≠ k := fun e => by have := obc e; linarith
        exact iC _ _ _ _ _ _ _ _ (2 * a - 1) (2 * b) (2 * c - 1) ⟨by omega, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, hx.trans (hi _ _), hy.trans (lo _ _), hz.trans (hi _ _), by simp; linarith⟩
          (by omega) (by omega) hP.right hQ.left hR.right hC
      rcases lt_or_ge c (1 / 2) with hc | hc
      · exact iD _ _ _ _ _ _ _ _ (2 * a - 1) (2 * b - 1) (2 * c) ⟨by omega, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, hx.trans (hi _ _), hy.trans (hi _ _), hz.trans (lo _ _), by simp; linarith⟩
          (by omega) (by omega) hP.right hQ.right hR.left hD
      · exact iA _ _ _ _ _ _ _ _ (2 * a - 1) (2 * b - 1) (2 * c - 1) ⟨by omega, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, hx.trans (hi _ _), hy.trans (hi _ _), hz.trans (hi _ _), by simp; linarith⟩
          (by omega) (by omega) hP.right hQ.right hR.right hA

end SevenCaps
