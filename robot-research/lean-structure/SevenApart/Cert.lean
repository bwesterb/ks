import SevenApart.Statement

/-!
# Exact certificates (027e, section 2)

A quadratic form in the vectors `b 0, b 1, …` with whole coefficients is a list of rows: the coefficient of `‖b n‖²`, then the
coefficients of `2 b n · b (n+1)`, `2 b n · b (n+2)`, ….  `psd` eliminates one vector after the other with positive pivots
(without divisions).  `certOK` adds up the identities listed in the text with the given coefficients.
-/

open scoped InnerProductSpace
open TriangleRules

namespace SevenApart

abbrev Mat := List (ℤ × List ℤ)

section form
variable (b : ℕ → E)

noncomputable def lin : List ℤ → ℕ → E
  | [], _ => 0
  | a :: l, n => (a : ℝ) • b n + lin l (n + 1)

noncomputable def form : Mat → ℕ → ℝ
  | [], _ => 0
  | (p, r) :: M, n => p * ‖b n‖ ^ 2 + 2 * ⟪b n, lin b r (n + 1)⟫_ℝ + form M (n + 1)

end form

def addL : ℕ → ℤ → List ℤ → List ℤ
  | 0, w, [] => [w]
  | 0, w, a :: l => (a + w) :: l
  | t + 1, w, [] => 0 :: addL t w []
  | t + 1, w, a :: l => a :: addL t w l

/-- Adds `2 w b i · b (i + t)`. -/
def addM : ℕ → ℕ → ℤ → Mat → Mat
  | 0, 0, w, [] => [(2 * w, [])]
  | 0, 0, w, (p, r) :: M => (p + 2 * w, r) :: M
  | 0, t + 1, w, [] => [(0, addL t w [])]
  | 0, t + 1, w, (p, r) :: M => (p, addL t w r) :: M
  | i + 1, t, w, [] => (0, []) :: addM i t w []
  | i + 1, t, w, x :: M => x :: addM i t w M

/-- `a l`. -/
def scl (a : ℤ) : List ℤ → List ℤ
  | [] => []
  | y :: l => a * y :: scl a l

/-- `p l - a l'`. -/
def comb (p a : ℤ) : List ℤ → List ℤ → List ℤ
  | [], l' => scl (-a) l'
  | x :: l, [] => p * x :: scl p l
  | x :: l, y :: l' => (p * x - a * y) :: comb p a l l'

/-- `p M`. -/
def sclM (p : ℤ) : Mat → Mat
  | [] => []
  | (q, s) :: M => (p * q, scl p s) :: sclM p M

/-- `p M - r rᵀ`. -/
def sch (p : ℤ) : List ℤ → Mat → Mat
  | [], M => sclM p M
  | a :: r, [] => (-(a * a), scl (-a) r) :: sch p r []
  | a :: r, (q, s) :: M => (p * q - a * a, comb p a s r) :: sch p r M

/-- Elimination with positive pivots; the first argument bounds the number of steps. -/
def psd : ℕ → Mat → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, (p, r) :: M => decide (0 < p) && psd n (sch p r M)

section sound
variable (b : ℕ → E)

theorem lin_addL (t : ℕ) (w : ℤ) (l : List ℤ) (n : ℕ) : lin b (addL t w l) n = lin b l n + (w : ℝ) • b (n + t) := by
  induction t generalizing l n with
  | zero => cases l <;> simp [addL, lin, add_smul]; abel
  | succ t ih =>
    have e : n + (t + 1) = n + 1 + t := by omega
    cases l <;> simp [addL, lin, ih, e, add_assoc]

theorem form_addM (i t : ℕ) (w : ℤ) (M : Mat) (n : ℕ) :
    form b (addM i t w M) n = form b M n + 2 * w * ⟪b (n + i), b (n + i + t)⟫_ℝ := by
  induction i generalizing M n with
  | zero =>
    cases t with
    | zero =>
      rcases M with _ | ⟨⟨p, r⟩, M⟩ <;> simp [addM, form, lin]; ring
    | succ t =>
      have e : n + (t + 1) = n + 1 + t := by omega
      rcases M with _ | ⟨⟨p, r⟩, M⟩ <;>
        simp only [addM, form, lin_addL, add_zero, e, inner_add_right, real_inner_smul_right, lin, inner_zero_right, Int.cast_zero] <;> ring
  | succ i ih =>
    have e : n + (i + 1) = n + 1 + i := by omega
    rcases M with _ | ⟨⟨p, r⟩, M⟩ <;> simp only [addM, form, ih, e, lin, inner_zero_right, Int.cast_zero] <;> ring

theorem lin_scl (a : ℤ) (l : List ℤ) (n : ℕ) : lin b (scl a l) n = (a : ℝ) • lin b l n := by
  induction l generalizing n with
  | nil => simp [scl, lin]
  | cons y l ih => simp only [scl, lin, ih]; push_cast; module

theorem lin_comb (p a : ℤ) (l l' : List ℤ) (n : ℕ) : lin b (comb p a l l') n = (p : ℝ) • lin b l n - (a : ℝ) • lin b l' n := by
  induction l generalizing l' n with
  | nil => simp only [comb, lin_scl, lin]; push_cast; module
  | cons x l ih =>
    cases l' with
    | nil => simp only [comb, lin_scl, lin]; push_cast; module
    | cons y l' => simp only [comb, lin, ih]; push_cast; module

theorem form_sclM (p : ℤ) (M : Mat) (n : ℕ) : form b (sclM p M) n = p * form b M n := by
  induction M generalizing n with
  | nil => simp [sclM, form]
  | cons x M ih =>
    obtain ⟨q, s⟩ := x
    simp only [sclM, form, ih, lin_scl, real_inner_smul_right]; push_cast; ring

theorem form_sch (p : ℤ) (r : List ℤ) (M : Mat) (n : ℕ) : form b (sch p r M) n = p * form b M n - ‖lin b r n‖ ^ 2 := by
  have sq : ∀ (a : ℤ) (x y : E), ‖(a : ℝ) • x + y‖ ^ 2 = a * a * ‖x‖ ^ 2 + 2 * (a * ⟪x, y⟫_ℝ) + ‖y‖ ^ 2 := fun a x y => by
    rw [norm_add_sq_real, norm_smul, real_inner_smul_left, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  induction r generalizing M n with
  | nil => simp [sch, form_sclM, lin]
  | cons a r ih =>
    rcases M with _ | ⟨⟨q, s⟩, M⟩ <;>
    · simp only [sch, form, ih, lin_comb, lin_scl, lin, inner_sub_right, real_inner_smul_right, sq]
      push_cast; ring

theorem psd_sound (k : ℕ) (M : Mat) (h : psd k M = true) (n : ℕ) : 0 ≤ form b M n := by
  induction k generalizing M n with
  | zero => cases M with
    | nil => simp [form]
    | cons x M => simp [psd] at h
  | succ k ih =>
    rcases M with _ | ⟨⟨p, r⟩, M⟩
    · simp [form]
    · simp only [psd, Bool.and_eq_true, decide_eq_true_eq] at h
      have h1 := ih _ h.2 (n + 1)
      rw [form_sch] at h1
      have hp : (0 : ℝ) < p := by exact_mod_cast h.1
      have h2 := sq_nonneg ‖(p : ℝ) • b n + lin b r (n + 1)‖
      rw [norm_add_sq_real, norm_smul, real_inner_smul_left, mul_pow, Real.norm_eq_abs, sq_abs] at h2
      simp only [form]
      refine nonneg_of_mul_nonneg_right (a := (p : ℝ)) ?_ hp
      nlinarith

end sound

/-! ### The identities -/

/-- One unavailable occurrence: its cause, the coefficient of its first line (the weight `w` for cause 0, else the coefficient of
`‖b‖² = b · A`), the coefficients of the right angles with the earlier ones of its row, the coefficient of `‖b‖² = b · V`. -/
structure Rec where
  c : ℕ
  w : ℤ
  o : List ℤ
  r : ℤ

/-- Coefficients are in units of `1 / SC`. -/
def SC : ℤ := 1000000000

def base (k n : ℕ) : ℕ := bif Nat.blt n (2 * k) then n - n % 2 else 2 * k

/-- Adds `2 w b i · b j`. -/
def put (i j : ℕ) (w : ℤ) (M : Mat) : Mat := bif Nat.ble i j then addM i (j - i) w M else addM j (i - j) w M

def putO (n m : ℕ) (o : List ℤ) : ℕ → Mat → Mat
  | 0, M => M
  | l + 1, M => put n (m + l) (o.getD l 0) (putO n m o l M)

def putRec (k n : ℕ) (x : Rec) (M : Mat) : Mat :=
  let M := putO n (base k n) x.o (n - base k n) M
  let M := bif Nat.beq x.c 0 then put n n x.w M else put n n x.w (put n (2 * x.c - 2) (-x.w) (put n (2 * x.c - 1) (-x.w) M))
  bif Nat.blt n (2 * k) then put n n x.r (put n (2 * k) (-x.r) (put n (2 * k + 1) (-x.r) (put n (2 * k + 2) (-x.r) M)))
  else put n n (-SC) M

def build (k : ℕ) : ℕ → List Rec → Mat
  | _, [] => []
  | n, x :: l => putRec k n x (build k (n + 1) l)

/-- The sum of the weights of the occurrences with cause 0. -/
def lowSum : List Rec → ℤ
  | [] => 0
  | x :: l => (bif Nat.beq x.c 0 then x.w else 0) + lowSum l

/-- The certificate is valid for `k` forced rays and the threshold `a / b`. -/
def certOK (k : ℕ) (a b : ℕ) (l : List Rec) : Bool :=
  Nat.beq l.length (2 * k + 3) && l.all (fun x => !Nat.beq x.c 0 || decide (0 ≤ x.w)) && decide (lowSum l * a < SC * b) &&
    psd (2 * k + 3) (build k 0 l)

/-- What is used about the vectors `b n` of the unavailable occurrences, `cc n` being their causes. -/
structure Vecs (b : ℕ → E) (cc : ℕ → ℕ) (k : ℕ) (d : ℝ) : Prop where
  low : ∀ n < 2 * k + 3, cc n = 0 → ‖b n‖ ^ 2 ≤ d
  par : ∀ n < 2 * k + 3, cc n ≠ 0 → ‖b n‖ ^ 2 = ⟪b n, b (2 * cc n - 2)⟫_ℝ + ⟪b n, b (2 * cc n - 1)⟫_ℝ
  orth : ∀ n < 2 * k + 3, ∀ m, base k n ≤ m → m < n → ⟪b n, b m⟫_ℝ = 0
  res : ∀ n < 2 * k, ‖b n‖ ^ 2 = ⟪b n, b (2 * k)⟫_ℝ + ⟪b n, b (2 * k + 1)⟫_ℝ + ⟪b n, b (2 * k + 2)⟫_ℝ
  last : ‖b (2 * k)‖ ^ 2 + ‖b (2 * k + 1)‖ ^ 2 + ‖b (2 * k + 2)‖ ^ 2 = 1

variable {b : ℕ → E} {cc : ℕ → ℕ} {k : ℕ} {d : ℝ}

theorem form_put (i j : ℕ) (w : ℤ) (M : Mat) : form b (put i j w M) 0 = form b M 0 + 2 * w * ⟪b i, b j⟫_ℝ := by
  unfold put
  rcases h : Nat.ble i j with _ | _
  · have : ¬i ≤ j := fun h' => by rw [Eq.mpr Nat.ble_eq h'] at h; exact Bool.noConfusion h
    rw [Bool.cond_false, form_addM, zero_add, show j + (i - j) = i by omega, real_inner_comm]
  · have : i ≤ j := Nat.le_of_ble_eq_true h
    rw [Bool.cond_true, form_addM, zero_add, show i + (j - i) = j by omega]

theorem form_putO (n m : ℕ) (o : List ℤ) (l : ℕ) (M : Mat) (h : ∀ j < l, ⟪b n, b (m + j)⟫_ℝ = 0) :
    form b (putO n m o l M) 0 = form b M 0 := by
  induction l with
  | zero => rfl
  | succ l ih => rw [putO, form_put, h l (by omega), ih fun j hj => h j (by omega)]; ring

theorem form_putRec (hV : Vecs b cc k d) {n : ℕ} (hn : n < 2 * k + 3) (x : Rec) (hx : x.c = cc n) (hw : x.c = 0 → 0 ≤ x.w) (M : Mat) :
    form b (putRec k n x M) 0 ≤ form b M 0 + 2 * d * ((bif Nat.beq x.c 0 then x.w else 0 : ℤ) : ℝ) -
      2 * SC * (if 2 * k ≤ n then ‖b n‖ ^ 2 else 0) := by
  have hb : base k n ≤ n := by unfold base; cases h : Nat.blt n (2 * k) <;> simp only [Bool.cond_true, Bool.cond_false]
                               · have : ¬n < 2 * k := fun h' => by rw [Eq.mpr Nat.blt_eq h'] at h; exact Bool.noConfusion h
                                 omega
                               · omega
  have h1 := form_putO (b := b) n (base k n) x.o (n - base k n) M (fun j hj => hV.orth n hn _ (by omega) (by omega))
  set M₁ := putO n (base k n) x.o (n - base k n) M with hM₁
  have h2 : form b (bif Nat.beq x.c 0 then put n n x.w M₁ else put n n x.w (put n (2 * x.c - 2) (-x.w) (put n (2 * x.c - 1) (-x.w) M₁))) 0 ≤
      form b M 0 + 2 * d * ((bif Nat.beq x.c 0 then x.w else 0 : ℤ) : ℝ) := by
    by_cases h0 : x.c = 0
    · rw [Eq.mpr Nat.beq_eq h0, Bool.cond_true, Bool.cond_true, form_put, h1, real_inner_self_eq_norm_sq]
      have a1 := hV.low n hn (hx ▸ h0)
      have a2 : (0 : ℝ) ≤ x.w := by exact_mod_cast hw h0
      nlinarith
    · rw [Bool.eq_false_iff.2 (fun h => h0 (Eq.mp Nat.beq_eq h)), Bool.cond_false, Bool.cond_false, form_put, form_put, form_put, h1,
        real_inner_self_eq_norm_sq, hV.par n hn (hx ▸ h0), ← hx]
      push_cast
      apply le_of_eq; ring
  unfold putRec
  simp only []
  rw [← hM₁]
  refine le_trans (le_of_eq ?_) (sub_le_sub_right h2 _)
  by_cases h3 : n < 2 * k
  · rw [Eq.mpr Nat.blt_eq h3, Bool.cond_true, form_put, form_put, form_put, form_put, real_inner_self_eq_norm_sq, hV.res n h3,
      ite_eq_right (by omega)]
    push_cast; ring
  · rw [Bool.eq_false_iff.2 (fun h => h3 (Eq.mp Nat.blt_eq h)), Bool.cond_false, form_put, real_inner_self_eq_norm_sq, ite_eq_left (by omega)]
    push_cast; ring

theorem form_build (hV : Vecs b cc k d) (l : List Rec) (n : ℕ) (hn : n + l.length = 2 * k + 3)
    (hc : ∀ j (h : j < l.length), l[j].c = cc (n + j)) (hw : ∀ x ∈ l, x.c = 0 → 0 ≤ x.w) :
    form b (build k n l) 0 ≤ 2 * d * (lowSum l : ℝ) - 2 * SC * ∑ j ∈ Finset.range l.length, (if 2 * k ≤ n + j then ‖b (n + j)‖ ^ 2 else 0) := by
  induction l generalizing n with
  | nil => simp [build, form, lowSum]
  | cons x l ih =>
    rw [List.length_cons] at hn
    have h1 := ih (n + 1) (by omega) (fun j h => by
      have := hc (j + 1) (by rw [List.length_cons]; omega)
      rw [List.getElem_cons_succ] at this
      rw [this]; congr 1; omega) (fun y hy => hw y (List.mem_cons_of_mem _ hy))
    have h2 := form_putRec hV (n := n) (by omega) x (by have := hc 0 (by simp); simpa using this) (hw x (by simp)) (build k (n + 1) l)
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [build, lowSum]
    have e : ∀ j, n + (j + 1) = n + 1 + j := fun j => by omega
    have e' : ∑ j ∈ Finset.range l.length, (if 2 * k ≤ n + (j + 1) then ‖b (n + (j + 1))‖ ^ 2 else 0) =
        ∑ j ∈ Finset.range l.length, (if 2 * k ≤ n + 1 + j then ‖b (n + 1 + j)‖ ^ 2 else 0) :=
      Finset.sum_congr rfl fun j _ => by rw [e]
    rw [e', add_zero]
    push_cast at h2 ⊢
    linarith

/-- **A valid certificate excludes its list of causes.** -/
theorem certOK_sound {l : List Rec} {α β : ℕ} (h : certOK k α β l = true) (hβ : 0 < β) (hd : d ≤ (α : ℝ) / β)
    (hc : ∀ j (h : j < l.length), l[j].c = cc j) : ¬Vecs b cc k d := by
  intro hV
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 : l.length = 2 * k + 3 := Eq.mp Nat.beq_eq h1
  have hw : ∀ x ∈ l, x.c = 0 → 0 ≤ x.w := fun x hx h0 => (h2 x hx).resolve_left (by rw [h0]; simp)
  have h5 := form_build hV l 0 (by omega) (fun j h => by rw [zero_add]; exact hc j h) hw
  have h6 := psd_sound b _ _ h4 0
  have h7 : ∑ j ∈ Finset.range l.length, (if 2 * k ≤ 0 + j then ‖b (0 + j)‖ ^ 2 else 0) = 1 := by
    rw [h1, Finset.sum_range_add, Finset.sum_eq_zero, zero_add, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      simp only [zero_add, add_zero]; exact hV.last
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [ite_eq_right (by omega)]
  rw [h7] at h5
  have l0 : ∀ l : List Rec, (∀ x ∈ l, x.c = 0 → 0 ≤ x.w) → 0 ≤ lowSum l := by
    intro l
    induction l with
    | nil => intro _; exact le_refl _
    | cons x l ih =>
      intro h
      have a := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      have b := h x (by simp)
      simp only [lowSum]
      by_cases h0 : x.c = 0
      · rw [Eq.mpr Nat.beq_eq h0, Bool.cond_true]; have := b h0; omega
      · rw [Bool.eq_false_iff.2 (fun h => h0 (Eq.mp Nat.beq_eq h)), Bool.cond_false]; omega
  have h8 : (0 : ℝ) ≤ lowSum l := by exact_mod_cast l0 l hw
  have h9 : (lowSum l : ℝ) * α < SC * β := by exact_mod_cast h3
  have hβ' : (0 : ℝ) < β := by exact_mod_cast hβ
  have h10 : d * lowSum l < SC := by
    calc d * lowSum l ≤ α / β * lowSum l := mul_le_mul_of_nonneg_right hd h8
      _ < SC := by rw [div_mul_eq_mul_div, div_lt_iff₀ hβ']; linarith
  linarith

end SevenApart
