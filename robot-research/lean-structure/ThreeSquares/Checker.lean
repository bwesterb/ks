import ThreeSquares.Space

/-!
# The checker for certificates, and its soundness

A certificate is a list of rows, each one natural number: two bits for the kind, six vertices of
five bits, then the multiplier `m`.
Kinds: 0 and 1, `v a b c`, base sum with multiplier `m` or `-m`; 2, `a b c u v w`, three squares
with multiplier `-m`; 3, `p a b q`, path rule with multiplier `m`.
The sums `Σ m c(pair)` of the positive rows and of the negative rows are kept as one natural number
each, with a digit in base `2 ^ 20` for every pair.
Nothing here has to be trusted: `sound` is proved.
-/

open scoped InnerProductSpace

namespace ThreeSquares

open TriangleRules

/-! ### The program -/

/-- The place of a pair in any order. -/
def pl (i j : ℕ) : ℕ := bif Nat.blt i j then place i j else place j i

/-- Kind, vertices, multiplier. -/
def kd (r : ℕ) : ℕ := r % 4
def vx (r i : ℕ) : ℕ := (r >>> (5 * i + 2)) % 32
def mu (r : ℕ) : ℕ := r >>> 32

/-- The three pairs of a row. -/
def pr (r : ℕ) : ℕ × ℕ × ℕ :=
  match kd r with
  | 0 => (pl (vx r 0) (vx r 1), pl (vx r 0) (vx r 2), pl (vx r 0) (vx r 3))
  | 1 => (pl (vx r 0) (vx r 1), pl (vx r 0) (vx r 2), pl (vx r 0) (vx r 3))
  | 2 => (pl (vx r 3) (vx r 4), pl (vx r 3) (vx r 5), pl (vx r 4) (vx r 5))
  | _ => (pl (vx r 0) (vx r 3), pl (vx r 0) (vx r 2), pl (vx r 1) (vx r 3))

def same : Bool → Bool → Bool
  | true, b => b
  | false, b => !b

/-- The row counts as positive. -/
def isPos (r : ℕ) : Bool := Nat.beq (kd r) 0 || Nat.beq (kd r) 3

/-- `Σ m (g pair₁ + g pair₂ + g pair₃)` over the rows of one sign. -/
def lin {R : Type} [Semiring R] (b : Bool) (g : ℕ → R) : List ℕ → R
  | [] => 0
  | r :: rs => (bif same (isPos r) b then
      (mu r : R) * (g (pr r).1 + g (pr r).2.1 + g (pr r).2.2) else 0) + lin b g rs

/-- The same as one natural number, quick to compute. -/
def pack (b : Bool) : List ℕ → ℕ
  | [] => 0
  | r :: rs => (bif same (isPos r) b then
      mu r * (2 ^ (20 * (pr r).1) + 2 ^ (20 * (pr r).2.1) + 2 ^ (20 * (pr r).2.2)) else 0) + pack b rs

/-- Sum of the multipliers of one sign. -/
def tot (b : Bool) : List ℕ → ℕ
  | [] => 0
  | r :: rs => (bif same (isPos r) b then mu r else 0) + tot b rs

def ed (len bits i j : ℕ) : Bool := !Nat.beq i j && bitAt len bits (pl i j)

def ne (i j : ℕ) : Bool := !Nat.beq i j

/-- The right angles a row needs, and vertices below `n`. -/
def okRow (n len bits r : ℕ) : Bool :=
  match kd r with
  | 0 => rowBase
  | 1 => rowBase
  | 2 => Nat.blt (vx r 0) n && (Nat.blt (vx r 1) n && (Nat.blt (vx r 2) n && (Nat.blt (vx r 3) n &&
      (Nat.blt (vx r 4) n && (Nat.blt (vx r 5) n &&
      (ed len bits (vx r 0) (vx r 1) && (ed len bits (vx r 0) (vx r 2) &&
      (ed len bits (vx r 1) (vx r 2) && (ed len bits (vx r 3) (vx r 0) &&
      (ed len bits (vx r 4) (vx r 1) && (ed len bits (vx r 5) (vx r 2) &&
      (ne (vx r 3) (vx r 4) && (ne (vx r 3) (vx r 5) && ne (vx r 4) (vx r 5))))))))))))))
  | _ => Nat.blt (vx r 0) n && (Nat.blt (vx r 1) n && (Nat.blt (vx r 2) n && (Nat.blt (vx r 3) n &&
      (ed len bits (vx r 0) (vx r 1) && (ed len bits (vx r 1) (vx r 2) &&
      (ed len bits (vx r 2) (vx r 3) &&
      (ne (vx r 0) (vx r 3) && (ne (vx r 0) (vx r 2) && ne (vx r 1) (vx r 3)))))))))
where
  rowBase : Bool :=
    Nat.blt (vx r 0) n && (Nat.blt (vx r 1) n && (Nat.blt (vx r 2) n && (Nat.blt (vx r 3) n &&
      (ed len bits (vx r 1) (vx r 2) && (ed len bits (vx r 1) (vx r 3) &&
      (ed len bits (vx r 2) (vx r 3) &&
      (ne (vx r 0) (vx r 1) && (ne (vx r 0) (vx r 2) && ne (vx r 0) (vx r 3)))))))))

def okAll (n len bits : ℕ) : List ℕ → Bool
  | [] => true
  | r :: rs => okRow n len bits r && okAll n len bits rs

/-- What is left of the positive rows at pairs that are no right angle. -/
def excess (len bits P N : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => (bif bitAt len bits j then 0 else
      (P >>> (20 * j)) % 1048576 - (N >>> (20 * j)) % 1048576) + excess len bits P N j

/-- The certificate `rows` is valid for the graph with these digits. -/
def valid (n len bits : ℕ) (rows : List ℕ) : Bool :=
  okAll n len bits rows && (Nat.blt (3 * tot true rows) 1048576 &&
    (Nat.blt (3 * tot false rows) 1048576 &&
    Nat.blt (tot false rows + excess len bits (pack true rows) (pack false rows) (n * (n - 1) / 2))
      (tot true rows)))

/-- `n`, `len`, `bits` belong to the string `s` and the certificate is valid. -/
def check (s : String) (n len bits : ℕ) (rows : List ℕ) : Bool :=
  Nat.beq (g6Order s) n && (Nat.beq (g6Len s) len && (Nat.beq (g6Bits s) bits &&
    valid n len bits rows))

/-- The graph has a valid certificate. -/
def Certified (s : String) : Prop := ∃ n len bits rows, check s n len bits rows = true

/-! ### Places of pairs -/

theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := by
  unfold Nat.blt; rw [Nat.ble_eq]; exact Iff.rfl

theorem ne_iff {a b : ℕ} : ne a b = true ↔ a ≠ b := by
  unfold ne
  rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]

theorem tri_succ (j : ℕ) : (j + 1) * (j + 1 - 1) / 2 = j * (j - 1) / 2 + j := by
  have := Nat.triangle_succ j
  simpa using this

theorem tri_mono {j k : ℕ} (h : j < k) : j * (j - 1) / 2 + j ≤ k * (k - 1) / 2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [tri_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · have := ih h; omega
    · subst h; exact le_rfl

theorem place_lt {i j n : ℕ} (h : i < j) (hj : j < n) : place i j < n * (n - 1) / 2 := by
  have := tri_mono hj; unfold place; omega

theorem place_inj {i j i' j' : ℕ} (h : i < j) (h' : i' < j') (e : place i j = place i' j') :
    i = i' ∧ j = j' := by
  unfold place at e
  rcases lt_trichotomy j j' with l | l | l
  · have := tri_mono l; omega
  · subst l; omega
  · have := tri_mono l; omega

theorem pl_eq (i j : ℕ) (h : i ≠ j) : pl i j = place (min i j) (max i j) := by
  unfold pl
  rcases lt_or_gt_of_ne h with l | l
  · rw [show Nat.blt i j = true from blt_iff.2 l, min_eq_left l.le, max_eq_right l.le]; rfl
  · rw [show Nat.blt i j = false from by
      rw [Bool.eq_false_iff]; intro e; have : i < j := blt_iff.1 e; omega,
      min_eq_right l.le, max_eq_left l.le]; rfl

theorem pl_lt {i j n : ℕ} (h : i ≠ j) (hi : i < n) (hj : j < n) : pl i j < n * (n - 1) / 2 := by
  rw [pl_eq i j h]; exact place_lt (by omega) (by omega)

/-- The value at the place of a pair. -/
noncomputable def atPlace (c : ℕ → ℕ → ℝ) (p : ℕ) : ℝ :=
  open Classical in
  if h : ∃ q : ℕ × ℕ, q.1 < q.2 ∧ place q.1 q.2 = p then c h.choose.1 h.choose.2 else 0

theorem atPlace_place (c : ℕ → ℕ → ℝ) {i j : ℕ} (h : i < j) : atPlace c (place i j) = c i j := by
  have hq : ∃ q : ℕ × ℕ, q.1 < q.2 ∧ place q.1 q.2 = place i j := ⟨(i, j), h, rfl⟩
  unfold atPlace
  rw [dite_eq_left hq]
  obtain ⟨a, b⟩ := place_inj hq.choose_spec.1 h hq.choose_spec.2
  rw [a, b]

theorem atPlace_pl {c : ℕ → ℕ → ℝ} (hc : ∀ i j, c i j = c j i) {i j : ℕ} (h : i ≠ j) :
    atPlace c (pl i j) = c i j := by
  rw [pl_eq i j h, atPlace_place c (by omega)]
  rcases lt_or_gt_of_ne h with l | l
  · rw [min_eq_left l.le, max_eq_right l.le]
  · rw [min_eq_right l.le, max_eq_left l.le, hc]

/-! ### Sums over rows as sums over places -/

/-- The number at place `j`. -/
def coef (b : Bool) (rows : List ℕ) (j : ℕ) : ℕ := lin b (fun p => if p = j then 1 else 0) rows

theorem lin_eq {R : Type} [CommSemiring R] (b : Bool) (g : ℕ → R) (Q : ℕ) (rows : List ℕ)
    (h : ∀ r ∈ rows, (pr r).1 < Q ∧ (pr r).2.1 < Q ∧ (pr r).2.2 < Q) :
    lin b g rows = ∑ j ∈ Finset.range Q, (coef b rows j : R) * g j := by
  induction rows with
  | nil => simp [lin, coef]
  | cons r rs ih =>
    obtain ⟨h1, h2, h3⟩ := h r (by simp)
    have ih := ih (fun r hr => h r (by simp [hr]))
    unfold coef at ih ⊢
    simp only [lin]
    rw [ih]
    cases hb : same (isPos r) b
    · simp
    · have one : ∀ p, p < Q → ∑ j ∈ Finset.range Q, (if p = j then (1 : R) else 0) * g j = g p := by
        intro p hp
        simp [Finset.sum_ite_eq, hp]
      simp only [Bool.cond_true]
      push_cast
      simp only [add_mul, mul_add, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      rw [one _ h1, one _ h2, one _ h3]

theorem coef_le (b : Bool) (rows : List ℕ) (j : ℕ) : coef b rows j ≤ 3 * tot b rows := by
  induction rows with
  | nil => simp [coef, lin, tot]
  | cons r rs ih =>
    unfold coef at ih ⊢
    simp only [lin, tot]
    cases same (isPos r) b
    · simpa using ih
    · simp only [Bool.cond_true, Nat.cast_id]
      have : ((if (pr r).1 = j then 1 else 0) + (if (pr r).2.1 = j then 1 else 0)
          + (if (pr r).2.2 = j then 1 else 0) : ℕ) ≤ 3 := by split_ifs <;> omega
      have := Nat.mul_le_mul_left (mu r) this
      omega

theorem pack_eq (b : Bool) (rows : List ℕ) : pack b rows = lin b (fun p => 1048576 ^ p) rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [pack, lin, ih, Nat.cast_id, pow_mul]
    norm_num

/-- A digit of a number given by its digits. -/
theorem digit {B : ℕ} {f : ℕ → ℕ} (hf : ∀ j, f j < B) :
    ∀ Q j, j < Q → (∑ i ∈ Finset.range Q, f i * B ^ i) / B ^ j % B = f j := by
  have hB : 0 < B := (Nat.zero_le _).trans_lt (hf 0)
  intro Q j hj
  have low : ∀ j, ∑ i ∈ Finset.range j, f i * B ^ i < B ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have : (f j + 1) * B ^ j ≤ B * B ^ j := Nat.mul_le_mul_right _ (hf j)
      linarith
  obtain ⟨d, rfl⟩ : ∃ d, Q = j + 1 + d := ⟨Q - (j + 1), by omega⟩
  have : ∑ i ∈ Finset.range (j + 1 + d), f i * B ^ i = ∑ i ∈ Finset.range j, f i * B ^ i
      + B ^ j * (f j + B * ∑ i ∈ Finset.range d, f (j + 1 + i) * B ^ i) := by
    rw [Finset.sum_range_add, Finset.sum_range_succ, mul_add, Finset.mul_sum, Finset.mul_sum,
      add_assoc, mul_comm (f j)]
    congr 2
    apply Finset.sum_congr rfl
    intro i _; ring
  rw [this, Nat.add_mul_div_left _ _ (pow_pos hB j), Nat.div_eq_of_lt (low j), zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf j)]

/-! ### Soundness -/

section sound
variable {n len bits : ℕ} {c : ℕ → ℕ → ℝ}

/-- What the squared cosines satisfy. -/
structure Good (n len bits : ℕ) (c : ℕ → ℕ → ℝ) : Prop where
  comm : ∀ i j, c i j = c j i
  nonneg : ∀ i j, 0 ≤ c i j
  le_one : ∀ i j, c i j ≤ 1
  zero : ∀ i j, i < j → bitAt len bits (place i j) = true → c i j = 0
  base : ∀ v a b d, v < n → a < n → b < n → d < n → ed len bits a b = true →
    ed len bits a d = true → ed len bits b d = true → c v a + c v b + c v d = 1
  three : ∀ a b d u v w, a < n → b < n → d < n → u < n → v < n → w < n → ed len bits a b = true →
    ed len bits a d = true → ed len bits b d = true → ed len bits u a = true →
    ed len bits v b = true → ed len bits w d = true → c u v + c u w + c v w ≤ 1
  path : ∀ p a b q, p < n → a < n → b < n → q < n → ed len bits p a = true →
    ed len bits a b = true → ed len bits b q = true → 1 ≤ c p q + c p b + c a q

/-- Every row: its places are in range and its inequality holds. -/
theorem row_sound (G : Good n len bits c) {r : ℕ} (h : okRow n len bits r = true) :
    ((pr r).1 < n * (n - 1) / 2 ∧ (pr r).2.1 < n * (n - 1) / 2 ∧ (pr r).2.2 < n * (n - 1) / 2) ∧
    (isPos r = true → 1 ≤ atPlace c (pr r).1 + atPlace c (pr r).2.1 + atPlace c (pr r).2.2) ∧
    (isPos r = false → atPlace c (pr r).1 + atPlace c (pr r).2.1 + atPlace c (pr r).2.2 ≤ 1) := by
  have hk : kd r < 4 := Nat.mod_lt _ (by norm_num)
  unfold okRow at h
  unfold pr isPos
  generalize kd r = k at *
  have hbase : okRow.rowBase n len bits r = true →
      (pl (vx r 0) (vx r 1) < n * (n - 1) / 2 ∧ pl (vx r 0) (vx r 2) < n * (n - 1) / 2 ∧
        pl (vx r 0) (vx r 3) < n * (n - 1) / 2) ∧
      atPlace c (pl (vx r 0) (vx r 1)) + atPlace c (pl (vx r 0) (vx r 2))
        + atPlace c (pl (vx r 0) (vx r 3)) = 1 := by
    intro h
    simp only [okRow.rowBase, Bool.and_eq_true, blt_iff, ne_iff] at h
    obtain ⟨h0, h1, h2, h3, e1, e2, e3, n1, n2, n3⟩ := h
    refine ⟨⟨pl_lt n1 h0 h1, pl_lt n2 h0 h2, pl_lt n3 h0 h3⟩, ?_⟩
    rw [atPlace_pl G.comm n1, atPlace_pl G.comm n2, atPlace_pl G.comm n3]
    exact G.base _ _ _ _ h0 h1 h2 h3 e1 e2 e3
  interval_cases k
  · obtain ⟨a, b⟩ := hbase h
    exact ⟨a, fun _ => b.ge, fun _ => b.le⟩
  · obtain ⟨a, b⟩ := hbase h
    exact ⟨a, fun _ => b.ge, fun _ => b.le⟩
  · simp only [Bool.and_eq_true, blt_iff, ne_iff] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, e1, e2, e3, e4, e5, e6, n1, n2, n3⟩ := h
    refine ⟨⟨pl_lt n1 h3 h4, pl_lt n2 h3 h5, pl_lt n3 h4 h5⟩, fun e => by simp at e, fun _ => ?_⟩
    simp only
    rw [atPlace_pl G.comm n1, atPlace_pl G.comm n2, atPlace_pl G.comm n3]
    exact G.three _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 e1 e2 e3 e4 e5 e6
  · simp only [Bool.and_eq_true, blt_iff, ne_iff] at h
    obtain ⟨h0, h1, h2, h3, e1, e2, e3, n1, n2, n3⟩ := h
    refine ⟨⟨pl_lt n1 h0 h3, pl_lt n2 h0 h2, pl_lt n3 h1 h3⟩, fun _ => ?_, fun e => by simp at e⟩
    simp only
    rw [atPlace_pl G.comm n1, atPlace_pl G.comm n2, atPlace_pl G.comm n3]
    exact G.path _ _ _ _ h0 h1 h2 h3 e1 e2 e3

theorem rows_sound (G : Good n len bits c) {rows : List ℕ} (h : okAll n len bits rows = true) :
    (∀ r ∈ rows, (pr r).1 < n * (n - 1) / 2 ∧ (pr r).2.1 < n * (n - 1) / 2 ∧
      (pr r).2.2 < n * (n - 1) / 2) ∧
    (tot true rows : ℝ) ≤ lin true (atPlace c) rows ∧
    lin false (atPlace c) rows ≤ (tot false rows : ℝ) := by
  induction rows with
  | nil => simp [tot, lin]
  | cons r rs ih =>
    simp only [okAll, Bool.and_eq_true] at h
    obtain ⟨i1, i2, i3⟩ := ih h.2
    obtain ⟨r1, r2, r3⟩ := row_sound G h.1
    have hm : (0 : ℝ) ≤ mu r := Nat.cast_nonneg _
    refine ⟨?_, ?_, ?_⟩
    · intro r' hr'
      rcases List.mem_cons.1 hr' with rfl | hr'
      · exact r1
      · exact i1 r' hr'
    · simp only [tot, lin]
      cases hp : isPos r
      · simpa [same] using i2
      · have := mul_le_mul_of_nonneg_left (r2 hp) hm
        simp only [same, Bool.cond_true]; push_cast; linarith
    · simp only [tot, lin]
      cases hp : isPos r
      · have := mul_le_mul_of_nonneg_left (r3 hp) hm
        simp only [same, Bool.not_false, Bool.cond_true]; push_cast; linarith
      · simpa [same] using i3

theorem atPlace_mem (G : Good n len bits c) (j : ℕ) : 0 ≤ atPlace c j ∧ atPlace c j ≤ 1 ∧
    (bitAt len bits j = true → atPlace c j = 0) := by
  by_cases h : ∃ q : ℕ × ℕ, q.1 < q.2 ∧ place q.1 q.2 = j
  · obtain ⟨⟨i, k⟩, hq, rfl⟩ := h
    simp only at hq ⊢
    rw [atPlace_place c hq]
    exact ⟨G.nonneg _ _, G.le_one _ _, G.zero _ _ hq⟩
  · unfold atPlace; rw [dite_eq_right h]; simp

theorem excess_sound (G : Good n len bits c) {P N : ℕ} {f g : ℕ → ℕ} : ∀ Q,
    (∀ j < Q, P / 1048576 ^ j % 1048576 = f j) → (∀ j < Q, N / 1048576 ^ j % 1048576 = g j) →
    ∑ j ∈ Finset.range Q, (f j : ℝ) * atPlace c j - ∑ j ∈ Finset.range Q, (g j : ℝ) * atPlace c j
      ≤ (excess len bits P N Q : ℝ) := by
  intro Q
  induction Q with
  | zero => simp [excess]
  | succ Q ih =>
    intro hP hN
    have ih := ih (fun j hj => hP j (by omega)) (fun j hj => hN j (by omega))
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    obtain ⟨c0, c1, cz⟩ := atPlace_mem G Q
    have e : ∀ X : ℕ, X >>> (20 * Q) = X / 1048576 ^ Q := by
      intro X; rw [Nat.shiftRight_eq_div_pow, pow_mul]; norm_num
    simp only [excess, e, hP Q (by omega), hN Q (by omega)]
    cases hb : bitAt len bits Q
    · simp only [Bool.cond_false]
      push_cast
      have h1 : (f Q : ℝ) ≤ g Q + ((f Q - g Q : ℕ) : ℝ) := by
        exact_mod_cast (by omega : f Q ≤ g Q + (f Q - g Q))
      have h2 : (0 : ℝ) ≤ ((f Q - g Q : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right h1 c0]
    · simp only [Bool.cond_true, cz hb]; push_cast; linarith

theorem valid_sound (G : Good n len bits c) (rows : List ℕ) : valid n len bits rows = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  simp only [valid, Bool.and_eq_true, blt_iff] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨r1, r2, r3⟩ := rows_sound G h1
  rw [lin_eq true (atPlace c) _ rows r1] at r2
  rw [lin_eq false (atPlace c) _ rows r1] at r3
  have dig : ∀ b, 3 * tot b rows < 1048576 → ∀ j < n * (n - 1) / 2,
      pack b rows / 1048576 ^ j % 1048576 = coef b rows j := by
    intro b hb j hj
    rw [pack_eq, lin_eq b _ _ rows r1]
    exact digit (f := coef b rows) (fun j => (coef_le b rows j).trans_lt hb) _ j hj
  have := excess_sound G _ (dig true h2) (dig false h3)
  have h4' : (tot false rows : ℝ) + (excess len bits (pack true rows) (pack false rows)
      (n * (n - 1) / 2) : ℝ) < tot true rows := by exact_mod_cast h4
  linarith

end sound

/-- **Soundness**, strong form: a valid certificate excludes nonzero vectors with the right angles
of the graph, also with several vertices on one line. -/
theorem sound' {s : String} {n len bits : ℕ} {rows : List ℕ}
    (h : check s n len bits rows = true) : NoRays s := by
  rintro ⟨x, x0, hx⟩
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h1 := Nat.eq_of_beq_eq_true h1
  have h2 := Nat.eq_of_beq_eq_true h2
  have h3 := Nat.eq_of_beq_eq_true h3
  subst h1 h2 h3
  let X : ℕ → E := fun i => if hi : i < g6Order s then x ⟨i, hi⟩ else 0
  have X0 : ∀ i, i < g6Order s → X i ≠ 0 := by
    intro i hi; simp only [X, dite_eq_left hi]; exact x0 _
  have XE : ∀ i j, i < g6Order s → j < g6Order s → ed (g6Len s) (g6Bits s) i j = true →
      ⟪X i, X j⟫_ℝ = 0 := by
    intro i j hi hj e
    simp only [ed, Bool.and_eq_true] at e
    have hij : i ≠ j := ne_iff.1 e.1
    rw [pl_eq i j hij] at e
    simp only [X, dite_eq_left hi, dite_eq_left hj]
    exact hx _ _ ⟨fun h => hij (by simpa using h), e.2⟩
  have G : Good (g6Order s) (g6Len s) (g6Bits s) (fun i j => cosSq (X i) (X j)) := by
    refine ⟨fun i j => cosSq_comm _ _, fun i j => cosSq_nonneg _ _, fun i j => cosSq_le_one _ _,
      ?_, ?_, ?_, ?_⟩
    · intro i j hij e
      by_cases hj : j < g6Order s
      · refine cosSq_orth (XE i j (by omega) hj ?_)
        simp only [ed, Bool.and_eq_true]
        refine ⟨ne_iff.2 hij.ne, ?_⟩
        rw [pl_eq i j hij.ne, min_eq_left hij.le, max_eq_right hij.le]; exact e
      · refine cosSq_orth ?_
        simp only [X, dite_eq_right hj, inner_zero_right]
    · intro v a b d hv ha hb hd e1 e2 e3
      exact baseSum _ _ _ _ ⟨X0 a ha, X0 b hb, X0 d hd, XE a b ha hb e1, XE a d ha hd e2,
        XE b d hb hd e3⟩ (X0 v hv)
    · intro a b d u v w ha hb hd hu hv hw e1 e2 e3 e4 e5 e6
      exact threeSquares _ _ _ _ _ _ ⟨X0 a ha, X0 b hb, X0 d hd, XE a b ha hb e1, XE a d ha hd e2,
        XE b d hb hd e3⟩ (X0 u hu) (X0 v hv) (X0 w hw) (XE u a hu ha e4) (XE v b hv hb e5)
        (XE w d hw hd e6)
    · intro p a b q hp ha hb hq e1 e2 e3
      exact pathRule _ _ _ _ (X0 p hp) (X0 a ha) (X0 b hb) (X0 q hq) (XE p a hp ha e1)
        (XE a b ha hb e2) (XE b q hb hq e3)
  rw [valid_sound G rows] at h4
  exact Bool.noConfusion h4

theorem NoRays.notEmbeddable {s : String} (h : NoRays s) : NotEmbeddable s :=
  fun ⟨x, hx⟩ => h ⟨x, hx.ne_zero, hx.orth⟩

/-- **Soundness**: a valid certificate shows that the graph has no embedding. -/
theorem sound {s : String} {n len bits : ℕ} {rows : List ℕ}
    (h : check s n len bits rows = true) : NotEmbeddable s := (sound' h).notEmbeddable

theorem Certified.noRays {s : String} (h : Certified s) : NoRays s := by
  obtain ⟨_, _, _, _, h⟩ := h; exact sound' h

end ThreeSquares
