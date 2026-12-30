import TwelveInterior.Clauses

/-!
# The clauses hold in every `World` (math-model 047, sections 2, 3 and 5)
-/

namespace TwelveInterior

/-- Truth of the variable number `k`. -/
def Inst.H (I : Inst) (p : ℕ → ℝ × ℝ) (k : ℕ) : Prop := Hold (oc I.C) p (I.tab.get k)

/-- The clause `A` holds in every world of the instance. -/
def Val (I : Inst) (A : ℕ) : Prop := ∀ p, World (oc I.C) p → True' I.n (I.H p) A

/-! ### Codes -/

variable {c : ℕ → ℕ} {p : ℕ → ℝ × ℝ} {C : ℕ}

lemma dec1 (k a b d e : ℕ) (hk : k < 16) (ha : a < 16) (hb : b < 16) (hd : d < 16) (he : e < 16) :
    cod k a b d e % 16 = k ∧ cod k a b d e / 16 % 16 = a ∧ cod k a b d e / 256 % 16 = b ∧
      cod k a b d e / 4096 % 16 = d ∧ cod k a b d e / 65536 % 16 = e := by
  unfold cod; omega

section Codes
variable {x y z u w i : ℕ} (hx : x < 16) (hy : y < 16) (hz : z < 16) (hu : u < 16) (hw : w < 16) (hi : i < 16)
include hx hy

lemma hold0 : Hold c p (cod 0 x y 0 0) ↔ Perp p x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := dec1 0 x y 0 0 (by omega) hx hy (by omega) (by omega)
  simp only [Hold, h1, h2, h3]
lemma hold1 : Hold c p (cod 1 x y 0 0) ↔ Edge c p x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := dec1 1 x y 0 0 (by omega) hx hy (by omega) (by omega)
  simp only [Hold, h1, h2, h3]
include hi in
lemma hold2 : Hold c p (cod 2 i x y 0) ↔ Eqv p i x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := dec1 2 i x y 0 (by omega) hi hx hy (by omega)
  simp only [Hold, h1, h2, h3, h4]
include hi in
lemma hold3 : Hold c p (cod 3 i x y 0) ↔ Leq p i x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := dec1 3 i x y 0 (by omega) hi hx hy (by omega)
  simp only [Hold, h1, h2, h3, h4]
include hz in
lemma hold4 : Hold c p (cod 4 x y z 0) ↔ Perp p x y ∧ Perp p x z ∧ Perp p y z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := dec1 4 x y z 0 (by omega) hx hy hz (by omega)
  simp only [Hold, h1, h2, h3, h4]
include hz in
lemma hold5 : Hold c p (cod 5 x y z 0) ↔ Edge c p y z ∧ Eqv p (c y ^^^ c z) x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := dec1 5 x y z 0 (by omega) hx hy hz (by omega)
  simp only [Hold, h1, h2, h3, h4]
include hu hw in
lemma hold6 : Hold c p (cod 6 x y u w) ↔ Edge c p x y ∧ Edge c p u w ∧ Eqv p (c x ^^^ c y) x u := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := dec1 6 x y u w (by omega) hx hy hu hw
  simp only [Hold, h1, h2, h3, h4, h5]
end Codes

lemma Perp.symm {x y : ℕ} (h : Perp p x y) : Perp p y x := by unfold Perp; rw [dot_comm]; exact h
lemma perp_comm {x y : ℕ} : Perp p x y ↔ Perp p y x := ⟨Perp.symm, Perp.symm⟩
lemma eqv_comm {i x y : ℕ} : Eqv p i x y ↔ Eqv p i y x := ⟨Eq.symm, Eq.symm⟩
lemma edge_comm {x y : ℕ} : Edge c p x y ↔ Edge c p y x := by
  unfold Edge; rw [perp_comm, eqv_comm, Nat.xor_comm]

section Codes2
variable {x y i : ℕ} (hx : x < 11) (hy : y < 11) (hi : i < 4)
include hx hy

lemma hP : Hold c p (cP x y) ↔ Perp p x y := by
  unfold cP; cases h : Nat.blt x y <;> simp only [Bool.cond_true, Bool.cond_false]
  · rw [hold0 (by omega) (by omega), perp_comm]
  · rw [hold0 (by omega) (by omega)]
lemma hD : Hold c p (cD x y) ↔ Edge c p x y := by
  unfold cD; cases h : Nat.blt x y <;> simp only [Bool.cond_true, Bool.cond_false]
  · rw [hold1 (by omega) (by omega), edge_comm]
  · rw [hold1 (by omega) (by omega)]
include hi
lemma hQ : Hold c p (cQ i x y) ↔ Eqv p i x y := by
  unfold cQ; cases h : Nat.blt x y <;> simp only [Bool.cond_true, Bool.cond_false]
  · rw [hold2 (by omega) (by omega) (by omega), eqv_comm]
  · rw [hold2 (by omega) (by omega) (by omega)]
lemma hL : Hold c p (cL i x y) ↔ Leq p i x y := hold3 (by omega) (by omega) (by omega)
end Codes2

/-! ### From codes to the clause as a mask -/

lemma blt_iff {x y : ℕ} : Nat.blt x y = true ↔ x < y := by
  unfold Nat.blt; rw [Nat.ble_eq]; exact Iff.rfl

/-- Truth of a coded literal. -/
def LitC (c : ℕ → ℕ) (p : ℕ → ℝ × ℝ) (s : ℕ) : Prop := if s % 2 = 0 then Hold c p (s / 2) else ¬Hold c p (s / 2)

@[simp] lemma litC_pos {n : ℕ} : LitC c p (2 * n) ↔ Hold c p n := by
  unfold LitC; rw [ite_eq_left (by omega), show 2 * n / 2 = n by omega]
@[simp] lemma litC_neg {n : ℕ} : LitC c p (2 * n + 1) ↔ ¬Hold c p n := by
  unfold LitC; rw [ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega]

lemma testBit_bit {x y : ℕ} : (bit x).testBit y = true ↔ x = y := by
  unfold bit
  show (1 <<< x).testBit y = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp

lemma testBit_maskOf {ls : List ℕ} {l : ℕ} : (maskOf ls).testBit l = true ↔ l ∈ ls := by
  induction ls with
  | nil => simp [maskOf]
  | cons a ls ih =>
    have : (maskOf (a :: ls)) = bit a ||| maskOf ls := rfl
    rw [this, Nat.testBit_or, Bool.or_eq_true, testBit_bit, ih, List.mem_cons, eq_comm]

lemma beqL_eq {a b : List ℕ} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [beqL]
  | cons x a ih =>
    cases b with
    | nil => simp [beqL] at h
    | cons y b =>
      simp only [beqL, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, ih h.2]

lemma lit_of_code {I : Inst} {l : ℕ} (hl : l < 2 * I.n) (h : LitC (oc I.C) p (I.litCode l)) :
    Lit I.n (I.H p) l := by
  unfold Inst.litCode at h
  unfold Lit Inst.H
  by_cases h1 : l < I.n
  · have : Nat.blt l I.n = true := blt_iff.2 h1
    rw [this, Bool.cond_true, litC_pos] at h
    exact Or.inl ⟨h1, h⟩
  · have : Nat.blt l I.n = false := by rw [← Bool.not_eq_true, blt_iff]; exact h1
    rw [this, Bool.cond_false, litC_neg] at h
    exact Or.inr ⟨by omega, hl, h⟩

/-! ### The small clauses -/

section Small
variable (hp : World (oc C) p)
include hp

lemma nz {x : ℕ} (hx : x < 11) : Nz (p x) := hp.ne x hx

lemma perp_oct {x y : ℕ} (hx : x < 11) (hy : y < 11) (h : Perp p x y) : oc C x ≠ oc C y := by
  have := (perp_facts (nz hp hx) (nz hp hy) h).1
  rwa [hp.oct x hx, hp.oct y hy] at this

/-- The two exponents of equation (3). -/
noncomputable def ex (C : ℕ) (p : ℕ → ℝ × ℝ) (b : Bool) (x y : ℕ) : ℝ :=
  if b then lg (cyc (lab C x y)) (p x) + lg (cyc (lab C x y)) (p y)
  else -lg (cyc (cyc (lab C x y))) (p x) - lg (cyc (cyc (lab C x y))) (p y)

lemma ex_sum {x y : ℕ} (hx : x < 11) (hy : y < 11) (h : Perp p x y) :
    Real.exp (ex C p true x y) + Real.exp (ex C p false x y) = 1 := by
  have := (perp_facts (nz hp hx) (nz hp hy) h).2
  rw [hp.oct x hx, hp.oct y hy] at this
  exact this

lemma ex_neg {x y : ℕ} (hx : x < 11) (hy : y < 11) (h : Perp p x y) (b : Bool) : ex C p b x y < 0 := by
  have h1 := ex_sum hp hx hy h
  have a := Real.exp_pos (ex C p true x y); have b' := Real.exp_pos (ex C p false x y)
  cases b <;> exact Real.exp_lt_one_iff.1 (by linarith)

lemma val_oc {x i : ℕ} (hx : x < 11) : val i (p x) = if pos (oc C x) i then lg i (p x) else -lg i (p x) := by
  unfold val; rw [hp.oct x hx]
end Small

lemma lg_sum (q : ℝ × ℝ) : lg 1 q + lg 2 q + lg 3 q = 0 := by norm_num [lg, -Real.log_abs]

lemma oc_lt (C x : ℕ) : oc C x < 4 := by
  have : oc C x = (C >>> (2 * x)) &&& 3 := rfl
  rw [this]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by norm_num)

lemma lab_mem {x y : ℕ} (h : oc C x ≠ oc C y) : lab C x y = 1 ∨ lab C x y = 2 ∨ lab C x y = 3 := by
  have hx := oc_lt C x; have hy := oc_lt C y
  unfold lab
  show oc C x ^^^ oc C y = 1 ∨ oc C x ^^^ oc C y = 2 ∨ oc C x ^^^ oc C y = 3
  generalize oc C x = a at *; generalize oc C y = b at *
  interval_cases a <;> interval_cases b <;> first | exact absurd rfl h | decide

/-- Different octants: the sign classes agree exactly for the label of the pair. -/
lemma pos_lab {x y i : ℕ} (h : oc C x ≠ oc C y) (hi : i = 1 ∨ i = 2 ∨ i = 3) :
    pos (oc C x) i = pos (oc C y) i ↔ i = lab C x y := by
  have hx := oc_lt C x; have hy := oc_lt C y
  unfold lab
  show _ ↔ i = oc C x ^^^ oc C y
  generalize oc C x = a at *; generalize oc C y = b at *
  rcases hi with rfl | rfl | rfl <;> interval_cases a <;> interval_cases b <;>
    first | exact absurd rfl h | decide

/-! ### Linear certificates -/

section Linear
variable (hp : World (oc C) p)

/-- The value of a row. -/
noncomputable def Row.value (C : ℕ) (p : ℕ → ℝ × ℝ) : Row → ℝ
  | .q i x y => val i (p x) - val i (p y)
  | .e b x y => ex C p b x y

/-- The statement of a row is true. -/
def Row.True (C : ℕ) (p : ℕ → ℝ × ℝ) (r : Row) : Prop := Hold (oc C) p r.code

lemma lg_split {i : ℕ} (hi : i = 1 ∨ i = 2 ∨ i = 3) (q : ℝ × ℝ) :
    lg i q = al i * Real.log |q.1| + be i * Real.log |q.2| := by
  rcases hi with rfl | rfl | rfl <;> norm_num [lg, al, be, -Real.log_abs, sub_eq_add_neg]

lemma cyc_mem {i : ℕ} : cyc i = 1 ∨ cyc i = 2 ∨ cyc i = 3 := by unfold cyc; omega

/-- The linear form with coefficients `f v` at `log|s|` and `g v` at `log|t|` of the ray `v`. -/
noncomputable def form (p : ℕ → ℝ × ℝ) (f g : ℕ → ℤ) : ℝ :=
  ∑ v ∈ Finset.range 11, ((f v : ℝ) * Real.log |(p v).1| + (g v : ℝ) * Real.log |(p v).2|)

lemma form_add (f g f' g' : ℕ → ℤ) : form p (fun v => f v + f' v) (fun v => g v + g' v) =
    form p f g + form p f' g' := by
  unfold form; rw [← Finset.sum_add_distrib]; congr 1; ext v; push_cast; ring

lemma form_mul (m : ℤ) (f g : ℕ → ℤ) : form p (fun v => m * f v) (fun v => m * g v) = m * form p f g := by
  unfold form; rw [Finset.mul_sum]; congr 1; ext v; push_cast; ring

lemma form_one {x : ℕ} (hx : x < 11) (a b : ℤ) : form p (fun v => bif v == x then a else 0)
    (fun v => bif v == x then b else 0) = a * Real.log |(p x).1| + b * Real.log |(p x).2| := by
  unfold form
  rw [Finset.sum_eq_single x]
  · simp
  · intro v _ h
    have : (v == x) = false := by simpa using h
    simp [this]
  · intro h; exact absurd (Finset.mem_range.2 hx) h

include hp in
lemma value_form {r : Row} (h : r.good C = true) :
    r.value C p = form p (fun v => r.coef C al v) (fun v => r.coef C be v) := by
  cases r with
  | q i x y =>
    simp only [Row.good, Bool.and_eq_true, blt_iff] at h
    obtain ⟨⟨⟨⟨hx, hy⟩, h1⟩, h2⟩, -⟩ := h
    have hi : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    have e : ∀ f : ℕ → ℤ, (fun v => (Row.q i x y).coef C f v) = fun v =>
        (bif v == x then (bif pos (oc C x) i then f i else -f i) else 0) +
        (-1) * (bif v == y then (bif pos (oc C y) i then f i else -f i) else 0) := fun f => by
      ext v; simp only [Row.coef]; ring
    rw [e, e, form_add, form_mul, form_one hx, form_one hy, Row.value, val_oc hp hx, val_oc hp hy,
      lg_split hi, lg_split hi]
    cases pos (oc C x) i <;> cases pos (oc C y) i <;> simp <;> ring
  | e b x y =>
    simp only [Row.good, Bool.and_eq_true, blt_iff] at h
    have e : ∀ f : ℕ → ℤ, (fun v => (Row.e b x y).coef C f v) = fun v =>
        (bif v == x then (bif b then f (cyc (lab C x y)) else -f (cyc (cyc (lab C x y)))) else 0) +
        (bif v == y then (bif b then f (cyc (lab C x y)) else -f (cyc (cyc (lab C x y)))) else 0) := fun f => rfl
    rw [e, e, form_add, form_one h.1, form_one h.2, Row.value, ex, lg_split cyc_mem, lg_split cyc_mem,
      lg_split cyc_mem, lg_split cyc_mem]
    cases b <;> simp <;> ring

/-- The sum of the rows. -/
noncomputable def sumV (C : ℕ) (p : ℕ → ℝ × ℝ) : List (ℤ × Row) → ℝ
  | [] => 0
  | (m, r) :: l => m * r.value C p + sumV C p l

include hp in
lemma sum_form {l : List (ℤ × Row)} (h : goods C l = true) :
    sumV C p l = form p (fun v => total C al v l) (fun v => total C be v l) := by
  induction l with
  | nil => simp [sumV, total, form]
  | cons a l ih =>
    obtain ⟨m, r⟩ := a
    simp only [goods, Bool.and_eq_true] at h
    simp only [sumV, total]
    rw [form_add, form_mul, ih h.2, value_form hp h.1]

lemma form_zero {f g : ℕ → ℤ} (h : ∀ v < 11, f v = 0 ∧ g v = 0) : form p f g = 0 := by
  unfold form
  refine Finset.sum_eq_zero fun v hv => ?_
  obtain ⟨a, b⟩ := h v (Finset.mem_range.1 hv)
  rw [a, b]; simp

lemma zeros_iff {l : List (ℤ × Row)} {n : ℕ} (h : zeros C l n = true) :
    ∀ v < n, total C al v l = 0 ∧ total C be v l = 0 := by
  induction n with
  | zero => intro v hv; omega
  | succ n ih =>
    simp only [zeros, Bool.and_eq_true, beq_iff_eq] at h
    intro v hv
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with h1 | rfl
    exacts [ih h.2 v h1, h.1]

lemma zeros'_iff {l : List (ℤ × Row)} {g : (ℕ → ℤ) → ℕ → ℤ} {n : ℕ} (h : zeros' C g l n = true) :
    ∀ v < n, total C al v l + g al v = 0 ∧ total C be v l + g be v = 0 := by
  induction n with
  | zero => intro v hv; omega
  | succ n ih =>
    simp only [zeros', Bool.and_eq_true, beq_iff_eq] at h
    intro v hv
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with h1 | rfl
    exacts [ih h.2 v h1, h.1]

include hp in
/-- True rows: the sum is not positive, and negative if a strict row has a positive factor. -/
lemma sum_nonpos {l : List (ℤ × Row)} (h : goods C l = true) (hs : signs l = true)
    (ht : ∀ a ∈ l, a.2.True C p) : sumV C p l ≤ 0 ∧ (strict l = true → sumV C p l < 0) := by
  induction l with
  | nil => simp [sumV, strict]
  | cons a l ih =>
    obtain ⟨m, r⟩ := a
    simp only [goods, signs, Bool.and_eq_true] at h hs
    obtain ⟨i1, i2⟩ := ih h.2 hs.2 fun a ha => ht a (List.mem_cons_of_mem _ ha)
    have t := ht (m, r) (by simp)
    cases r with
    | q i x y =>
      have hg := h.1
      simp only [Row.good, Bool.and_eq_true, blt_iff] at hg
      have t' : Eqv p i x y := (hQ hg.1.1.1.1 hg.1.1.1.2 hg.1.1.2).1 t
      have z : Row.value C p (.q i x y) = 0 := sub_eq_zero.2 t'
      simp only [sumV, strict, z, mul_zero, zero_add, Bool.false_or]
      exact ⟨i1, i2⟩
    | e b x y =>
      have hg := h.1
      simp only [Row.good, Bool.and_eq_true, blt_iff] at hg
      have t' : Perp p x y := (hP hg.1 hg.2).1 t
      have z : Row.value C p (.e b x y) < 0 := ex_neg hp hg.1 hg.2 t' b
      have m0 : (0 : ℝ) ≤ m := by exact_mod_cast of_decide_eq_true hs.1
      simp only [sumV, strict, Bool.or_eq_true]
      refine ⟨by nlinarith, fun h => ?_⟩
      rcases h with h | h
      · have : (0 : ℝ) < m := by exact_mod_cast of_decide_eq_true h
        nlinarith
      · have := i2 h; nlinarith

lemma not_all_of_lin {l : List (ℤ × Row)} (h : ¬∀ a ∈ l, a.2.True C p) :
    ∃ s ∈ negs l, LitC (oc C) p s := by
  push Not at h
  obtain ⟨a, ha, h⟩ := h
  exact ⟨2 * a.2.code + 1, List.mem_map.2 ⟨a, ha, rfl⟩, litC_neg.2 h⟩

include hp in
lemma lin_false {l : List (ℤ × Row)} (h1 : goods C l = true) (h2 : signs l = true) (h3 : strict l = true)
    (h4 : zeros C l 11 = true) (ht : ∀ a ∈ l, a.2.True C p) : False := by
  have := (sum_nonpos hp h1 h2 ht).2 h3
  rw [sum_form hp h1, form_zero (zeros_iff h4)] at this
  exact lt_irrefl _ this

include hp in
lemma diff_false {l : List (ℤ × Row)} {m : ℤ} {b b' : Bool} {x y x' y' : ℕ} (hx : x < 11) (hy : y < 11)
    (hx' : x' < 11) (hy' : y' < 11) (h1 : goods C l = true) (h2 : signs l = true) (h0 : 0 ≤ m)
    (h4 : zeros' C (fun f v => addDiff m b x y b' x' y' C f v) l 11 = true)
    (ht : ∀ a ∈ l, a.2.True C p) (hd : ex C p b x y ≤ ex C p b' x' y')
    (h3 : strict l = true ∨ (0 < m ∧ ex C p b x y < ex C p b' x' y')) : False := by
  have s := sum_nonpos hp h1 h2 ht
  have e : sumV C p l + m * (ex C p b x y - ex C p b' x' y') = 0 := by
    have g1 : (Row.e b x y).good C = true := by simp [Row.good, hx, hy]
    have g2 : (Row.e b' x' y').good C = true := by simp [Row.good, hx', hy']
    have e1 := value_form hp g1
    have e2 := value_form hp g2
    simp only [Row.value] at e1 e2
    rw [sum_form hp h1, e1, e2]
    have : (form p (fun v => (Row.e b x y).coef C al v) (fun v => (Row.e b x y).coef C be v) -
        form p (fun v => (Row.e b' x' y').coef C al v) (fun v => (Row.e b' x' y').coef C be v)) =
        form p (fun v => (Row.e b x y).coef C al v + (-1) * (Row.e b' x' y').coef C al v)
          (fun v => (Row.e b x y).coef C be v + (-1) * (Row.e b' x' y').coef C be v) := by
      rw [form_add, form_mul]; push_cast; ring
    rw [this, ← form_mul, ← form_add]
    refine form_zero fun v hv => ?_
    have := zeros'_iff h4 v hv
    simp only [addDiff] at this
    constructor
    · rw [← this.1]; ring
    · rw [← this.2]; ring
  have m0 : (0 : ℝ) ≤ m := by exact_mod_cast h0
  rcases h3 with h3 | ⟨h3, h5⟩
  · have := s.2 h3; nlinarith
  · have : (0 : ℝ) < m := by exact_mod_cast h3
    have := s.1; nlinarith

end Linear

/-! ### All small clauses -/

lemma lt11_iff {x : ℕ} : lt11 x = true ↔ x < 11 := blt_iff
lemma is3_iff {i : ℕ} : is3 i = true ↔ i = 1 ∨ i = 2 ∨ i = 3 := by
  simp only [is3, Bool.and_eq_true, blt_iff]; omega
lemma ne'_iff {x y : ℕ} : ne' x y = true ↔ x ≠ y := by
  simp only [ne', Bool.or_eq_true, blt_iff]; omega

lemma fin_label {i : ℕ} (hi : i = 1 ∨ i = 2 ∨ i = 3) : ∃ j : Fin 3, (j : ℕ) + 1 = i := by
  rcases hi with rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

section Desc
variable (hp : World (oc C) p)
include hp

lemma hLe {i x y : ℕ} (hx : x < 11) (hy : y < 11) (hi : i = 1 ∨ i = 2 ∨ i = 3) (h : oc C x = oc C y) :
    Hold (oc C) p (cLe C i x y) ↔ lg i (p x) ≤ lg i (p y) := by
  have e1 := val_oc hp (i := i) hx
  have e2 := val_oc hp (i := i) hy
  rw [← h] at e2
  unfold cLe
  cases hc : pos (oc C x) i <;> simp only [hc, Bool.cond_true, Bool.cond_false] at e1 e2 ⊢
  · rw [hL hy hx (by omega), Leq, e1, e2]; simp
  · rw [hL hx hy (by omega), Leq, e1, e2]; simp

/-- Same octant, two equal labels: the same number. -/
lemma two_labels {x y i j : ℕ} (hx : x < 11) (hy : y < 11) (h : oc C x = oc C y) (hi : i = 1 ∨ i = 2 ∨ i = 3)
    (hj : j = 1 ∨ j = 2 ∨ j = 3) (hij : i ≠ j) (h1 : Eqv p i x y) (h2 : Eqv p j x y) : x = y := by
  obtain ⟨i', rfl⟩ := fin_label hi
  obtain ⟨j', rfl⟩ := fin_label hj
  exact hp.inj x hx y hy (eq_of_two (nz hp hx) (nz hp hy) (by rw [hp.oct x hx, hp.oct y hy, h])
    (by rintro rfl; exact hij rfl) h1 h2)

theorem desc_true (d : Desc) (hd : d.good C = true) : ∃ s ∈ d.lits C, LitC (oc C) p s := by
  cases d with
  | tot i x y =>
    simp only [Desc.good, Bool.and_eq_true, lt11_iff, is3_iff] at hd
    obtain ⟨⟨hi, hx⟩, hy⟩ := hd
    have i4 : i < 4 := by omega
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_pos, hL hx hy i4, hL hy hx i4]
    exact le_total _ _
  | q1 i x y =>
    simp only [Desc.good, Bool.and_eq_true, lt11_iff, is3_iff] at hd
    obtain ⟨⟨hi, hx⟩, hy⟩ := hd
    have i4 : i < 4 := by omega
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_pos, litC_neg, hL hx hy i4, hQ hx hy i4]
    have : Eqv p i x y → Leq p i x y := le_of_eq
    tauto
  | q2 i x y =>
    simp only [Desc.good, Bool.and_eq_true, lt11_iff, is3_iff] at hd
    obtain ⟨⟨hi, hx⟩, hy⟩ := hd
    have i4 : i < 4 := by omega
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_pos, litC_neg, hL hy hx i4, hQ hx hy i4]
    have : Eqv p i x y → Leq p i y x := ge_of_eq
    tauto
  | q3 i x y =>
    simp only [Desc.good, Bool.and_eq_true, lt11_iff, is3_iff] at hd
    obtain ⟨⟨hi, hx⟩, hy⟩ := hd
    have i4 : i < 4 := by omega
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_pos, litC_neg, hL hx hy i4, hL hy hx i4, hQ hx hy i4]
    have : Leq p i x y → Leq p i y x → Eqv p i x y := le_antisymm
    tauto
  | tr i x y z =>
    simp only [Desc.good, Bool.and_eq_true, lt11_iff, is3_iff] at hd
    obtain ⟨⟨⟨hi, hx⟩, hy⟩, hz⟩ := hd
    have i4 : i < 4 := by omega
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_pos, litC_neg, hL hx hy i4, hL hy hz i4, hL hx hz i4]
    have : Leq p i x y → Leq p i y z → Leq p i x z := le_trans
    tauto
  | g1 b x y =>
    simp only [Desc.good, Bool.and_eq_true, lt11_iff, ne'_iff] at hd
    obtain ⟨⟨hx, hy⟩, ho⟩ := hd
    have hl := lab_mem ho
    have j3 : cyc (lab C x y) = 1 ∨ cyc (lab C x y) = 2 ∨ cyc (lab C x y) = 3 := cyc_mem
    have k3 : cyc (cyc (lab C x y)) = 1 ∨ cyc (cyc (lab C x y)) = 2 ∨ cyc (cyc (lab C x y)) = 3 := cyc_mem
    have j4 : cyc (lab C x y) < 4 := by omega
    have k4 : cyc (cyc (lab C x y)) < 4 := by omega
    have jn : cyc (lab C x y) ≠ lab C x y := by unfold cyc; omega
    have kn : cyc (cyc (lab C x y)) ≠ lab C x y := by unfold cyc; omega
    have pj := (pos_lab ho j3).not.2 jn
    have pk := (pos_lab ho k3).not.2 kn
    by_cases h : Perp p x y
    · have h1 := ex_neg hp hx hy h true
      have h2 := ex_neg hp hx hy h false
      simp only [ex, ite_true, Bool.false_eq_true, ite_false] at h1 h2
      refine ⟨_, by simp only [Desc.lits, List.mem_cons]; exact Or.inr (Or.inl rfl), litC_neg.2 ?_⟩
      cases b <;> simp only [Bool.cond_true, Bool.cond_false]
      · cases ha : pos (oc C x) (cyc (cyc (lab C x y))) <;> cases hb : pos (oc C y) (cyc (cyc (lab C x y))) <;>
          first
          | exact absurd (ha.trans hb.symm) pk
          | (simp only [Bool.cond_true, Bool.cond_false]
             first | rw [hL hx hy k4] | rw [hL hy hx k4]
             rw [Leq, val_oc hp hx, val_oc hp hy, ha, hb, not_le]; simp; linarith)
      · cases ha : pos (oc C x) (cyc (lab C x y)) <;> cases hb : pos (oc C y) (cyc (lab C x y)) <;>
          first
          | exact absurd (ha.trans hb.symm) pj
          | (simp only [Bool.cond_true, Bool.cond_false]
             first | rw [hL hx hy j4] | rw [hL hy hx j4]
             rw [Leq, val_oc hp hx, val_oc hp hy, ha, hb, not_le]; simp; linarith)
    · exact ⟨2 * cP x y + 1, by simp [Desc.lits], litC_neg.2 (by rw [hP hx hy]; exact h)⟩
  | d1 x y =>
    simp only [Desc.good, Bool.and_eq_true, lt11_iff, ne'_iff] at hd
    obtain ⟨⟨hx, hy⟩, ho⟩ := hd
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_pos, litC_neg, hD hx hy, hP hx hy, Edge]
    tauto
  | d2 x y =>
    simp only [Desc.good, Bool.and_eq_true, lt11_iff, ne'_iff] at hd
    obtain ⟨⟨hx, hy⟩, ho⟩ := hd
    have hl := lab_mem ho
    have e : lab C x y = oc C x ^^^ oc C y := rfl
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_pos, litC_neg, hD hx hy, hQ hx hy (show lab C x y < 4 by omega)]
    simp only [Edge, e]
    tauto
  | d3 x y =>
    simp only [Desc.good, Bool.and_eq_true, lt11_iff, ne'_iff] at hd
    obtain ⟨⟨hx, hy⟩, ho⟩ := hd
    have hl := lab_mem ho
    have e : lab C x y = oc C x ^^^ oc C y := rfl
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_pos, litC_neg, hD hx hy, hP hx hy, hQ hx hy (show lab C x y < 4 by omega)]
    simp only [Edge, e]
    tauto
  | g2 a b e f =>
    simp only [Desc.good, Bool.and_eq_true, lt11_iff, ne'_iff] at hd
    obtain ⟨⟨⟨⟨⟨ha, hb⟩, he⟩, hf⟩, hab⟩, hef⟩ := hd
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_neg, hP ha he, hP ha hf, hP hb he, hP hb hf]
    have : Perp p a e → Perp p a f → Perp p b e → Perp p b f → False :=
      no_square (fun h => hab (hp.inj a ha b hb h)) (fun h => hef (hp.inj e he f hf h))
    tauto
  | g4 i x y z =>
    simp only [Desc.good, Bool.and_eq_true, lt11_iff, is3_iff, ne'_iff, beq_iff_eq] at hd
    obtain ⟨⟨⟨⟨⟨hi, hx⟩, hy⟩, hz⟩, hxy⟩, hpos⟩ := hd
    have i4 : i < 4 := by omega
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_neg, hP hx hz, hP hy hz, hQ hx hy i4]
    have : Eqv p i x y → Perp p x z → Perp p y z → False := fun h => by
      obtain ⟨j, rfl⟩ := fin_label hi
      exact no_common (nz hp hz) (fun h => hxy (hp.inj x hx y hy h)) j
        ((same_iff_val (nz hp hx) (nz hp hy) j).2 ⟨by rw [hp.oct x hx, hp.oct y hy]; exact hpos, h⟩)
    tauto
  | g5a i j x y =>
    simp only [Desc.good, Bool.and_eq_true, lt11_iff, is3_iff, ne'_iff, Nat.beq_eq] at hd
    obtain ⟨⟨⟨⟨⟨⟨hi, hj⟩, hij⟩, hx⟩, hy⟩, hxy⟩, ho⟩ := hd
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_neg, hQ hx hy (show i < 4 by omega), hQ hx hy (show j < 4 by omega)]
    have := two_labels hp hx hy ho hi hj hij
    tauto
  | g5b i j k x y =>
    simp only [Desc.good, Bool.and_eq_true, lt11_iff, is3_iff, ne'_iff, Nat.beq_eq] at hd
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hi, hj⟩, hk⟩, hij⟩, hik⟩, hjk⟩, hx⟩, hy⟩, ho⟩ := hd
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_neg, litC_pos, hLe hp hx hy hi ho, hLe hp hx hy hj ho, hLe hp hy hx hk ho.symm]
    have h1 := lg_sum (p x); have h2 := lg_sum (p y)
    by_contra hc
    push Not at hc
    obtain ⟨a, b, c⟩ := hc
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl <;>
      first | exact hij rfl | exact hik rfl | exact hjk rfl | linarith
  | g5c x y =>
    simp only [Desc.good, Bool.and_eq_true, lt11_iff, ne'_iff, Nat.beq_eq] at hd
    obtain ⟨⟨⟨hx, hy⟩, hxy⟩, ho⟩ := hd
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_neg, hLe hp hx hy (Or.inl rfl) ho, hLe hp hx hy (Or.inr (Or.inl rfl)) ho,
      hLe hp hx hy (Or.inr (Or.inr rfl)) ho]
    have h1 := lg_sum (p x); have h2 := lg_sum (p y)
    by_contra hc
    push Not at hc
    obtain ⟨a, b, c⟩ := hc
    have e1 : lg 1 (p x) = lg 1 (p y) := by linarith
    have e2 : lg 2 (p x) = lg 2 (p y) := by linarith
    refine hxy (two_labels hp hx hy ho (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) ?_ ?_) <;>
      (rw [Eqv, val_oc hp hx, val_oc hp hy, ho]; simp only [e1, e2])
  | sym x y =>
    simp only [Desc.good, Bool.and_eq_true, lt11_iff, Nat.beq_eq, blt_iff] at hd
    obtain ⟨⟨hxy, hy⟩, ho⟩ := hd
    refine ⟨2 * cL 1 x y, by simp [Desc.lits], litC_pos.2 ?_⟩
    rw [hL (by omega) hy (by decide)]
    exact hp.sorted x y hxy hy ho
  | t1 x y z =>
    simp only [Desc.good, Bool.and_eq_true, lt11_iff] at hd
    obtain ⟨⟨hx, hy⟩, hz⟩ := hd
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_neg, litC_pos, hP hx hy, hold4 (show x < 16 by omega) (show y < 16 by omega) (show z < 16 by omega)]
    tauto
  | t2 x y z =>
    simp only [Desc.good, Bool.and_eq_true, lt11_iff] at hd
    obtain ⟨⟨hx, hy⟩, hz⟩ := hd
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_neg, litC_pos, hP hx hz, hold4 (show x < 16 by omega) (show y < 16 by omega) (show z < 16 by omega)]
    tauto
  | t3 x y z =>
    simp only [Desc.good, Bool.and_eq_true, lt11_iff] at hd
    obtain ⟨⟨hx, hy⟩, hz⟩ := hd
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_neg, litC_pos, hP hy hz, hold4 (show x < 16 by omega) (show y < 16 by omega) (show z < 16 by omega)]
    tauto
  | m1 x y z =>
    simp only [Desc.good, Bool.and_eq_true, lt11_iff] at hd
    obtain ⟨⟨hx, hy⟩, hz⟩ := hd
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_neg, litC_pos, hD hy hz, hold5 (show x < 16 by omega) (show y < 16 by omega) (show z < 16 by omega)]
    tauto
  | m2 x y z =>
    simp only [Desc.good, Bool.and_eq_true, lt11_iff] at hd
    obtain ⟨⟨hx, hy⟩, hz⟩ := hd
    have l4 : lab C y z < 4 := Nat.xor_lt_two_pow (n := 2) (oc_lt C y) (oc_lt C z)
    have e : lab C y z = oc C y ^^^ oc C z := rfl
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_neg, litC_pos, hQ hx hy l4, hold5 (show x < 16 by omega) (show y < 16 by omega) (show z < 16 by omega)]
    simp only [e]
    tauto
  | o1 y z u w =>
    simp only [Desc.good, Bool.and_eq_true, lt11_iff] at hd
    obtain ⟨⟨⟨hy, hz⟩, hu⟩, hw⟩ := hd
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_neg, litC_pos, hD hy hz, hold6 (show y < 16 by omega) (show z < 16 by omega) (show u < 16 by omega) (show w < 16 by omega)]
    tauto
  | o2 y z u w =>
    simp only [Desc.good, Bool.and_eq_true, lt11_iff] at hd
    obtain ⟨⟨⟨hy, hz⟩, hu⟩, hw⟩ := hd
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_neg, litC_pos, hD hu hw, hold6 (show y < 16 by omega) (show z < 16 by omega) (show u < 16 by omega) (show w < 16 by omega)]
    tauto
  | o3 y z u w =>
    simp only [Desc.good, Bool.and_eq_true, lt11_iff] at hd
    obtain ⟨⟨⟨hy, hz⟩, hu⟩, hw⟩ := hd
    have l4 : lab C y z < 4 := Nat.xor_lt_two_pow (n := 2) (oc_lt C y) (oc_lt C z)
    have e : lab C y z = oc C y ^^^ oc C z := rfl
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_neg, litC_pos, hQ hy hu l4, hold6 (show y < 16 by omega) (show z < 16 by omega) (show u < 16 by omega) (show w < 16 by omega)]
    simp only [e]
    tauto
  | lin l =>
    simp only [Desc.good, Bool.and_eq_true] at hd
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hd
    exact not_all_of_lin fun ht => lin_false hp h1 h2 h3 h4 ht
  | comp b x y b' x' y' m₁ l₁ m₂ l₂ =>
    simp only [Desc.good, Bool.and_eq_true, lt11_iff, decide_eq_true_eq, Bool.or_eq_true] at hd
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, hx'⟩, hy'⟩, g1⟩, g2⟩, s1⟩, s2⟩, t1⟩, n1⟩, n2⟩, t2⟩, z1⟩, z2⟩ := hd
    by_cases c1 : Perp p x y
    swap
    · exact ⟨2 * cP x y + 1, by simp [Desc.lits], litC_neg.2 (by rw [hP hx hy]; exact c1)⟩
    by_cases c2 : Perp p x' y'
    swap
    · exact ⟨2 * cP x' y' + 1, by simp [Desc.lits], litC_neg.2 (by rw [hP hx' hy']; exact c2)⟩
    by_cases c3 : ∀ a ∈ l₁, a.2.True C p
    swap
    · obtain ⟨s, hs, h⟩ := not_all_of_lin c3
      exact ⟨s, by simp [Desc.lits, hs], h⟩
    by_cases c4 : ∀ a ∈ l₂, a.2.True C p
    swap
    · obtain ⟨s, hs, h⟩ := not_all_of_lin c4
      exact ⟨s, by simp [Desc.lits, hs], h⟩
    exfalso
    have e1 := ex_sum hp hx hy c1
    have e2 := ex_sum hp hx' hy' c2
    by_cases c5 : ex C p b x y ≤ ex C p b' x' y'
    · exact diff_false hp hx hy hx' hy' g1 s1 n1 z1 c3 c5 (Or.inl t1)
    · have c6 : ex C p (!b) x y < ex C p (!b') x' y' := by
        rw [not_le] at c5
        have c7 := Real.exp_lt_exp.2 c5
        rw [← Real.exp_lt_exp]
        cases b <;> cases b' <;> simp only [Bool.not_true, Bool.not_false] <;> linarith
      exact diff_false hp hx hy hx' hy' g2 s2 n2 z2 c4 c6.le (t2.imp id fun h => ⟨h, c6⟩)

end Desc

theorem val_ax (I : Inst) (d : Desc) (ls : List ℕ) (A : ℕ) (h : I.okAx d ls A = true) : Val I A := by
  simp only [Inst.okAx, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩ := h
  intro p hp
  obtain ⟨s, hs, hl⟩ := desc_true hp d h1
  rw [← beqL_eq h2] at hs
  obtain ⟨l, hl1, rfl⟩ := List.mem_map.1 hs
  exact ⟨l, testBit_maskOf.2 hl1, lit_of_code (blt_iff.1 (List.all_eq_true.1 h3 l hl1)) hl⟩

/-! ### The clause of a choice `(a, S)` -/

lemma mem_pairs {x y : ℕ} : (x, y) ∈ pairs ↔ x < y ∧ y < 11 := by
  simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩; exact ⟨hb, ha⟩
  · rintro ⟨h1, h2⟩; exact ⟨y, h2, x, h1, rfl, rfl⟩

section Cands
variable {x y z u w i : ℕ}

lemma candA (h : x < y) (hy : y < 11) (ho : oc C x ≠ oc C y) :
    ⟨0, bit x ||| bit y, 0, cod 0 x y 0 0⟩ ∈ cands C := by
  unfold cands
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))
  exact List.mem_flatMap.2 ⟨(x, y), List.mem_filter.2 ⟨mem_pairs.2 ⟨h, hy⟩, ne'_iff.2 ho⟩, by simp⟩

lemma candB (h : x < y) (hy : y < 11) (ho : oc C x ≠ oc C y) :
    ⟨4 + lab C x y, 0, bit x ||| bit y, cod 1 x y 0 0⟩ ∈ cands C := by
  unfold cands
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))
  exact List.mem_flatMap.2 ⟨(x, y), List.mem_filter.2 ⟨mem_pairs.2 ⟨h, hy⟩, ne'_iff.2 ho⟩, by simp⟩

lemma candC (h : x < y) (hy : y < 11) (hi : i = 1 ∨ i = 2 ∨ i = 3) (ho : pos (oc C x) i ≠ pos (oc C y) i) :
    ⟨i, bit x ||| bit y, 0, cod 2 i x y 0⟩ ∈ cands C := by
  unfold cands
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
  exact List.mem_flatMap.2 ⟨(x, y), mem_pairs.2 ⟨h, hy⟩, List.mem_map.2 ⟨i, List.mem_filter.2
    ⟨by simpa using hi, by simpa using ho⟩, rfl⟩⟩

lemma candT (h : x < y) (hz : y < z) (h11 : z < 11) (o1 : oc C x ≠ oc C y) (o2 : oc C x ≠ oc C z)
    (o3 : oc C y ≠ oc C z) : ⟨0, 0, bit x ||| bit y ||| bit z, cod 4 x y z 0⟩ ∈ cands C := by
  unfold cands
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  exact List.mem_flatMap.2 ⟨(x, y), List.mem_filter.2 ⟨mem_pairs.2 ⟨h, by omega⟩, ne'_iff.2 o1⟩,
    List.mem_map.2 ⟨z, List.mem_filter.2 ⟨List.mem_range.2 h11, by
      simp only [Bool.and_eq_true, blt_iff, ne'_iff]; exact ⟨⟨hz, o2⟩, o3⟩⟩, rfl⟩⟩

lemma candM (h : y < z) (hz : z < 11) (hx : x < 11) (o1 : oc C y ≠ oc C z) (xy : x ≠ y) (xz : x ≠ z)
    (hq : pos (oc C x) (lab C y z) = pos (oc C y) (lab C y z)) :
    ⟨lab C y z, bit x, bit y ||| bit z, cod 5 x y z 0⟩ ∈ cands C := by
  unfold cands
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  exact List.mem_flatMap.2 ⟨(y, z), List.mem_filter.2 ⟨mem_pairs.2 ⟨h, hz⟩, ne'_iff.2 o1⟩,
    List.mem_map.2 ⟨x, List.mem_filter.2 ⟨List.mem_range.2 hx, by
      simp only [Bool.and_eq_true, ne'_iff, beq_iff_eq]; exact ⟨⟨xy, xz⟩, hq⟩⟩, rfl⟩⟩

lemma candO (h : y < z) (hz : z < 11) (h' : u < w) (hw : w < 11) (o1 : oc C y ≠ oc C z)
    (o2 : oc C u ≠ oc C w) (yu : y < u) (hl : lab C y z = lab C u w)
    (hq : pos (oc C u) (lab C y z) ≠ pos (oc C y) (lab C y z)) :
    ⟨lab C y z, 0, bit y ||| bit z ||| (bit u ||| bit w), cod 6 y z u w⟩ ∈ cands C := by
  unfold cands
  refine List.mem_append_right _ ?_
  exact List.mem_flatMap.2 ⟨(y, z), List.mem_filter.2 ⟨mem_pairs.2 ⟨h, hz⟩, ne'_iff.2 o1⟩,
    List.mem_map.2 ⟨(u, w), List.mem_filter.2 ⟨mem_pairs.2 ⟨h', hw⟩, by
      simp only [Bool.and_eq_true, blt_iff, ne'_iff, Nat.beq_eq, bne_iff_ne]
      exact ⟨⟨⟨yu, o2⟩, hl⟩, hq⟩⟩, rfl⟩⟩
end Cands

lemma applies_iff {a S : ℕ} {d : Cand} (hl : d.l = 0 ∨ (d.l < 4 ∧ d.l ≠ a) ∨ d.l = 4 + a)
    (hI : ∀ k, d.I.testBit k = true → S.testBit k = true)
    (hO : ∀ k, d.O.testBit k = true → S.testBit k = false) : d.applies a S = true := by
  simp only [Cand.applies, Bool.and_eq_true, Nat.beq_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rcases hl with h | ⟨h1, h2⟩ | h
    · have : Nat.beq d.l 0 = true := by rw [h]; rfl
      rw [this]; rfl
    · cases Nat.beq d.l 0
      · have : Nat.blt d.l 4 = true := blt_iff.2 h1
        rw [this]; exact ne'_iff.2 h2
      · rfl
    · have h0 : Nat.beq d.l 0 = false := by
        rw [← Bool.not_eq_true, Nat.beq_eq]; omega
      have h1 : Nat.blt d.l 4 = false := by rw [← Bool.not_eq_true, blt_iff]; omega
      rw [h0, h1]; simpa using h
  · show S &&& d.I = d.I
    refine Nat.eq_of_testBit_eq fun k => ?_
    rw [Nat.testBit_and]
    have := hI k
    cases h : d.I.testBit k <;> simp_all
  · show S &&& d.O = 0
    refine Nat.eq_of_testBit_eq fun k => ?_
    rw [Nat.testBit_and, Nat.zero_testBit]
    have := hO k
    cases h : d.O.testBit k <;> simp_all

/-- **Every choice meets an obstacle of the list.** -/
theorem row_true (hp : World (oc C) p) {a : ℕ} (ha : a = 1 ∨ a = 2 ∨ a = 3) (S : ℕ) :
    ∃ d ∈ cands C, d.applies a S = true ∧ Hold (oc C) p d.n := by
  by_contra hc
  push Not at hc
  obtain ⟨a, rfl⟩ := fin_label ha
  refine hp.blocked a {k | S.testBit k = true} ?_
  have cl : ∀ {i j : Fin 3}, i ≠ j → (i : ℕ) + 1 ≠ j + 1 := fun h e => h (Fin.ext (by omega))
  have i3 : ∀ i : Fin 3, (i : ℕ) + 1 = 1 ∨ (i : ℕ) + 1 = 2 ∨ (i : ℕ) + 1 = 3 := fun i => by omega
  have ne : ∀ {r s : Fin 11}, Perp p r s → oc C r ≠ oc C s := fun {r s} h => perp_oct hp r.2 s.2 h
  have sm : ∀ {i : Fin 3} {r s : Fin 11}, Same i (vec (p r)) (vec (p s)) →
      pos (oc C r) (i + 1) = pos (oc C s) (i + 1) ∧ Eqv p (i + 1) r s := fun {i r s} h => by
    have := (same_iff_val (nz hp r.2) (nz hp s.2) i).1 h
    rwa [hp.oct r r.2, hp.oct s s.2] at this
  have op : ∀ {i : Fin 3} {r s : Fin 11}, Opp i (vec (p r)) (vec (p s)) →
      pos (oc C r) (i + 1) ≠ pos (oc C s) (i + 1) ∧ Eqv p (i + 1) r s := fun {i r s} h => by
    have := (opp_iff_val (nz hp r.2) (nz hp s.2) i).1 h
    rwa [hp.oct r r.2, hp.oct s s.2] at this
  -- a side edge, in increasing order
  have sd : ∀ {i : Fin 3} {r s : Fin 11}, Side i (vec (p r)) (vec (p s)) →
      oc C r ≠ oc C s ∧ lab C r s = i + 1 ∧ Edge (oc C) p r s := fun {i r s} h => by
    have h1 : Perp p r s := h.1
    obtain ⟨h2, h3⟩ := sm h.2
    have h4 := (pos_lab (ne h1) (i3 i)).1 h2
    refine ⟨ne h1, h4.symm, h1, ?_⟩
    rw [h4] at h3; exact h3
  have lc : ∀ x y, lab C x y = lab C y x := fun x y => Nat.xor_comm _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- two rays of S at a right angle
    have key : ∀ r s : Fin 11, S.testBit r = true → S.testBit s = true → Perp p r s → (r : ℕ) < s → False := by
      intro r s hr hs h hrs
      refine hc _ (candA hrs s.2 (ne h)) (applies_iff (Or.inl rfl) ?_ (by simp)) ?_
      · intro k hk
        rw [Nat.testBit_or, Bool.or_eq_true, testBit_bit, testBit_bit] at hk
        rcases hk with rfl | rfl <;> assumption
      · exact (hold0 (by omega) (by omega)).2 h
    intro r hr s hs h
    have h : Perp p r s := h
    rcases lt_trichotomy (r : ℕ) s with h1 | h1 | h1
    · exact key r s hr hs h h1
    · exact ne h (by rw [h1])
    · exact key s r hs hr h.symm h1
  · -- a base missed
    have key : ∀ r s t : Fin 11, S.testBit r = false → S.testBit s = false → S.testBit t = false →
        Perp p r s → Perp p r t → Perp p s t → (r : ℕ) < s → (s : ℕ) < t → False := by
      intro r s t hr hs ht h1 h2 h3 h4 h5
      refine hc _ (candT h4 h5 t.2 (ne h1) (ne h2) (ne h3)) (applies_iff (Or.inl rfl) (by simp) ?_) ?_
      · intro k hk
        rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, testBit_bit, testBit_bit,
          testBit_bit] at hk
        rcases hk with (rfl | rfl) | rfl <;> assumption
      · exact (hold4 (by omega) (by omega) (by omega)).2 ⟨h1, h2, h3⟩
    intro r s t h1 h2 h3
    have h1 : Perp p r s := h1
    have h2 : Perp p r t := h2
    have h3 : Perp p s t := h3
    by_contra hn
    simp only [Set.mem_setOf_eq, not_or, Bool.not_eq_true] at hn
    obtain ⟨a1, a2, a3⟩ := hn
    have n1 : (r : ℕ) ≠ s := fun e => ne h1 (by rw [e])
    have n2 : (r : ℕ) ≠ t := fun e => ne h2 (by rw [e])
    have n3 : (s : ℕ) ≠ t := fun e => ne h3 (by rw [e])
    rcases lt_or_gt_of_ne n1 with b1 | b1 <;> rcases lt_or_gt_of_ne n2 with b2 | b2 <;>
      rcases lt_or_gt_of_ne n3 with b3 | b3
    · exact key r s t a1 a2 a3 h1 h2 h3 b1 b3
    · exact key r t s a1 a3 a2 h2 h1 h3.symm b2 b3
    · omega
    · exact key t r s a3 a1 a2 h2.symm h3.symm h1 b2 b1
    · exact key s r t a2 a1 a3 h1.symm h3 h2 b1 b2
    · omega
    · exact key s t r a2 a3 a1 h3 h1.symm h2.symm b3 b2
    · exact key t s r a3 a2 a1 h3.symm h2.symm h1.symm b3 b1
  · -- a side edge of label a missed
    have key : ∀ r s : Fin 11, S.testBit r = false → S.testBit s = false → Side a (vec (p r)) (vec (p s)) →
        (r : ℕ) < s → False := by
      intro r s hr hs h hrs
      obtain ⟨h1, h2, h3⟩ := sd h
      refine hc _ (candB hrs s.2 h1) (applies_iff (Or.inr (Or.inr (by simp only [h2]))) (by simp) ?_) ?_
      · intro k hk
        rw [Nat.testBit_or, Bool.or_eq_true, testBit_bit, testBit_bit] at hk
        rcases hk with rfl | rfl <;> assumption
      · exact (hold1 (by omega) (by omega)).2 h3
    intro r s h
    by_contra hn
    simp only [Set.mem_setOf_eq, not_or, Bool.not_eq_true] at hn
    rcases lt_trichotomy (r : ℕ) s with h1 | h1 | h1
    · exact key r s hn.1 hn.2 h h1
    · exact (sd h).1 (by rw [h1])
    · exact key s r hn.2 hn.1 ⟨by rw [dot_comm]; exact h.1, fun j k hj hk => by linarith [h.2 k j hk hj]⟩ h1
  · -- two zeros at a right angle
    have key : ∀ i : Fin 3, i ≠ a → ∀ r s : Fin 11, S.testBit r = true → S.testBit s = true →
        pos (oc C r) (i + 1) ≠ pos (oc C s) (i + 1) → Eqv p (i + 1) r s → (r : ℕ) < s → False := by
      intro i hi r s hr hs h1 h2 hrs
      refine hc _ (candC hrs s.2 (i3 i) h1) (applies_iff (Or.inr (Or.inl ⟨by simp only; omega, cl hi⟩)) ?_ (by simp)) ?_
      · intro k hk
        rw [Nat.testBit_or, Bool.or_eq_true, testBit_bit, testBit_bit] at hk
        rcases hk with rfl | rfl <;> assumption
      · exact (hold2 (by omega) (by omega) (by omega)).2 h2
    intro i hi r hr s hs h
    obtain ⟨h1, h2⟩ := op h
    rcases lt_trichotomy (r : ℕ) s with h3 | h3 | h3
    · exact key i hi r s hr hs h1 h2 h3
    · exact h1 (by rw [h3])
    · exact key i hi s r hs hr h1.symm h2.symm h3
  · -- zero and one
    have key : ∀ i : Fin 3, i ≠ a → ∀ r s t : Fin 11, S.testBit r = true → S.testBit s = false →
        S.testBit t = false → oc C s ≠ oc C t → lab C s t = i + 1 → Edge (oc C) p s t →
        pos (oc C r) (i + 1) = pos (oc C s) (i + 1) → Eqv p (i + 1) r s → (s : ℕ) < t → False := by
      intro i hi r s t hr hs ht h1 h2 h3 h4 h5 h6
      have n1 : (r : ℕ) ≠ s := fun e => by rw [e, hs] at hr; exact absurd hr (by simp)
      have n2 : (r : ℕ) ≠ t := fun e => by rw [e, ht] at hr; exact absurd hr (by simp)
      refine hc _ (candM h6 t.2 r.2 h1 n1 n2 (by rw [h2]; exact h4))
        (applies_iff (Or.inr (Or.inl ⟨by simp only [h2]; omega, by simp only [h2]; exact cl hi⟩)) ?_ ?_) ?_
      · intro k hk
        rw [testBit_bit] at hk
        rw [← hk]; exact hr
      · intro k hk
        rw [Nat.testBit_or, Bool.or_eq_true, testBit_bit, testBit_bit] at hk
        rcases hk with rfl | rfl <;> assumption
      · refine (hold5 (by omega) (by omega) (by omega)).2 ⟨h3, ?_⟩
        rw [show oc C s ^^^ oc C t = i + 1 from h2]; exact h5
    intro i hi r hr s t hs ht h h'
    simp only [Set.mem_setOf_eq, Bool.not_eq_true] at hs ht hr
    obtain ⟨h1, h2, h3⟩ := sd h
    obtain ⟨h4, h5⟩ := sm h'
    obtain ⟨h6, h7⟩ := sm h.2
    rcases lt_trichotomy (s : ℕ) t with h8 | h8 | h8
    · exact key i hi r s t hr hs ht h1 h2 h3 h4 h5 h8
    · exact h1 (by rw [h8])
    · exact key i hi r t s hr ht hs h1.symm (by rw [lc]; exact h2) (edge_comm.1 h3) (h4.trans h6)
        (Eq.trans h5 h7) h8
  · -- two ones at a right angle
    have key : ∀ i : Fin 3, i ≠ a → ∀ s t s' t' : Fin 11, S.testBit s = false → S.testBit t = false →
        S.testBit s' = false → S.testBit t' = false → oc C s ≠ oc C t → lab C s t = i + 1 →
        Edge (oc C) p s t → oc C s' ≠ oc C t' → lab C s' t' = i + 1 → Edge (oc C) p s' t' →
        pos (oc C s) (i + 1) ≠ pos (oc C s') (i + 1) → Eqv p (i + 1) s s' →
        (s : ℕ) < t → (s' : ℕ) < t' → (s : ℕ) < s' → False := by
      intro i hi s t s' t' a1 a2 a3 a4 b1 b2 b3 c1 c2 c3 d1 d2 e1 e2 e3
      refine hc _ (candO e1 t.2 e2 t'.2 b1 c1 e3 (b2.trans c2.symm) (by rw [b2]; exact d1.symm))
        (applies_iff (Or.inr (Or.inl ⟨by simp only [b2]; omega, by simp only [b2]; exact cl hi⟩)) (by simp) ?_) ?_
      · intro k hk
        rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true,
          testBit_bit, testBit_bit, testBit_bit, testBit_bit] at hk
        rcases hk with (rfl | rfl) | (rfl | rfl) <;> assumption
      · refine (hold6 (by omega) (by omega) (by omega) (by omega)).2 ⟨b3, c3, ?_⟩
        rw [show oc C s ^^^ oc C t = i + 1 from b2]; exact d2
    have key2 : ∀ i : Fin 3, i ≠ a → ∀ s t s' t' : Fin 11, S.testBit s = false → S.testBit t = false →
        S.testBit s' = false → S.testBit t' = false → oc C s ≠ oc C t → lab C s t = i + 1 →
        Edge (oc C) p s t → oc C s' ≠ oc C t' → lab C s' t' = i + 1 → Edge (oc C) p s' t' →
        pos (oc C s) (i + 1) ≠ pos (oc C s') (i + 1) → Eqv p (i + 1) s s' →
        (s : ℕ) < t → (s' : ℕ) < t' → False := by
      intro i hi s t s' t' a1 a2 a3 a4 b1 b2 b3 c1 c2 c3 d1 d2 e1 e2
      rcases lt_trichotomy (s : ℕ) s' with h | h | h
      · exact key i hi s t s' t' a1 a2 a3 a4 b1 b2 b3 c1 c2 c3 d1 d2 e1 e2 h
      · exact d1 (by rw [h])
      · exact key i hi s' t' s t a3 a4 a1 a2 c1 c2 c3 b1 b2 b3 d1.symm d2.symm e2 e1 h
    intro i hi s t s' t' hs ht hs' ht' h h' h''
    simp only [Set.mem_setOf_eq, Bool.not_eq_true] at hs ht hs' ht'
    obtain ⟨b1, b2, b3⟩ := sd h
    obtain ⟨c1, c2, c3⟩ := sd h'
    obtain ⟨d1, d2⟩ := op h''
    obtain ⟨f1, f2⟩ := sm h.2
    obtain ⟨g1, g2⟩ := sm h'.2
    have b2' := (lc t s).trans b2
    have c2' := (lc t' s').trans c2
    rcases lt_trichotomy (s : ℕ) t with e1 | e1 | e1
    · rcases lt_trichotomy (s' : ℕ) t' with e2 | e2 | e2
      · exact key2 i hi s t s' t' hs ht hs' ht' b1 b2 b3 c1 c2 c3 d1 d2 e1 e2
      · exact c1 (by rw [e2])
      · exact key2 i hi s t t' s' hs ht ht' hs' b1 b2 b3 c1.symm c2' (edge_comm.1 c3) (by rw [← g1]; exact d1)
          (Eq.trans d2 g2) e1 e2
    · exact b1 (by rw [e1])
    · rcases lt_trichotomy (s' : ℕ) t' with e2 | e2 | e2
      · exact key2 i hi t s s' t' ht hs hs' ht' b1.symm b2' (edge_comm.1 b3) c1 c2 c3 (by rw [← f1]; exact d1)
          (Eq.trans f2.symm d2) e1 e2
      · exact c1 (by rw [e2])
      · exact key2 i hi t s t' s' ht hs ht' hs' b1.symm b2' (edge_comm.1 b3) c1.symm c2' (edge_comm.1 c3)
          (by rw [← f1, ← g1]; exact d1) (Eq.trans f2.symm (Eq.trans d2 g2)) e1 e2

lemma testBit_rowMask {a S k : ℕ} {l : List Cand} (h : ∃ d ∈ l, d.applies a S = true ∧ d.n = k) :
    (rowMask a S l).testBit k = true := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    obtain ⟨d, hd, h1, h2⟩ := h
    have e : ∀ m : ℕ, (Nat.lor (bit b.n) m).testBit k = ((bit b.n).testBit k || m.testBit k) := fun m =>
      Nat.testBit_or _ _ _
    rcases List.mem_cons.1 hd with rfl | hd
    · simp only [rowMask, h1, Bool.cond_true, e, Bool.or_eq_true]
      exact Or.inl (testBit_bit.2 h2)
    · have := ih ⟨d, hd, h1, h2⟩
      cases hb : b.applies a S <;> simp only [rowMask, hb, Bool.cond_true, Bool.cond_false, e, Bool.or_eq_true]
      · exact this
      · exact Or.inr this

theorem val_row (I : Inst) (hI : I.okObs = true) (a S A : ℕ)
    (h : (is3 a && Nat.beq (rowMask a S I.obs) A) = true) : Val I A := by
  simp only [Bool.and_eq_true, is3_iff, Nat.beq_eq] at h
  obtain ⟨ha, rfl⟩ := h
  simp only [Inst.okObs, Bool.and_eq_true, decide_eq_true_eq] at hI
  intro p hp
  obtain ⟨d, hd, h1, h2⟩ := row_true hp ha S
  rw [← hI.1] at hd
  obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
  exact ⟨d'.n, testBit_rowMask ⟨d', hd', h1, rfl⟩, Or.inl ⟨blt_iff.1 (List.all_eq_true.1 hI.2 d' hd'), h2⟩⟩

/-- The octants as bits of a number. -/
theorem to_oc (n₀ n₁ n₂ C : ℕ) (h : ((List.range 11).all fun x => Nat.beq (octs n₀ n₁ n₂ x) (oc C x)) = true)
    (H : ∀ p, ¬World (oc C) p) (p : ℕ → ℝ × ℝ) : ¬World (octs n₀ n₁ n₂) p := by
  have e : ∀ x < 11, octs n₀ n₁ n₂ x = oc C x := fun x hx =>
    Nat.eq_of_beq_eq_true (List.all_eq_true.1 h x (List.mem_range.2 hx))
  intro hp
  exact H p ⟨hp.ne, fun k hk => (hp.oct k hk).trans (e k hk), hp.inj, fun j k h1 h2 h3 =>
    hp.sorted j k h1 h2 (by rw [e j (by omega), e k h2, h3]), hp.blocked⟩

end TwelveInterior
