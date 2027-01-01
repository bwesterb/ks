import ThreeColours.Search

/-!
# Refutations of the squared-cosine equations, checked by the kernel

A solution gives every pair of vertices a number `D i j` in `[0, 1]`.  The state is one natural number with a field of 17 bits for a lower bound of `2^16 D i j` and one for a lower bound of
`2^16 (1 - D i j)`.  A certificate is a sequence of rules, each raising a few bounds, and of splits (`D i j ≤ m` or `D i j ≥ m`); it ends when the two bounds of a pair add up to more than `2^16`. -/

namespace SmallThreeColours

/-- `f x`, with `x` evaluated first (for the kernel). -/
@[reducible] def force {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) x
theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by cases x <;> rfl

theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := by rw [Nat.blt_eq]

/-! ### Fields -/

def get (T f : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul 17 f)) 131072
def set (T f x : ℕ) : ℕ := Nat.xor T (Nat.shiftLeft (Nat.xor (get T f) x) (Nat.mul 17 f))

theorem get_bit (T f i : ℕ) : (get T f).testBit i = (decide (i < 17) && T.testBit (17 * f + i)) := by
  change ((T >>> (17 * f)) % 2 ^ 17).testBit i = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem get_set {T f x : ℕ} (hx : x < 131072) (g : ℕ) : get (set T f x) g = if g = f then x else get T g := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [get_bit]
  change (decide (i < 17) && (T ^^^ ((get T f ^^^ x) <<< (17 * f))).testBit (17 * g + i)) = _
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_xor, get_bit]
  have big : ∀ k, 17 ≤ k → x.testBit k = false := fun k hk => Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hk : 2 ^ 17 ≤ 2 ^ k))
  by_cases h : g = f
  · subst h
    rw [if_pos rfl, Nat.add_sub_cancel_left]
    by_cases hi : i < 17
    · cases h1 : T.testBit (17 * g + i) <;> cases h2 : x.testBit i <;> simp [hi]
    · rw [big i (by omega)]; simp [hi]
  · rw [if_neg h, get_bit]
    by_cases hi : i < 17
    · rcases Nat.lt_or_gt_of_ne h with q | q
      · have : ¬17 * g + i ≥ 17 * f := by omega
        simp [this]
      · rw [big _ (by omega)]
        have : ¬17 * g + i - 17 * f < 17 := by omega
        simp [this]
    · simp [hi]

/-! ### Raising a bound -/

/-- Raise the field `f` to `x`; `g` is the field of the complement.  `true`: the bounds contradict each other. -/
def raise (T f g x : ℕ) (k : ℕ → Bool) : Bool :=
  force x fun x => cond (Nat.ble x (get T f)) (k T) (cond (Nat.blt 65536 (Nat.add x (get T g))) true (force (set T f x) k))

/-- The bounds hold for the numbers `v`. -/
def Inv (N : ℕ) (v : ℕ → ℝ) (T : ℕ) : Prop := ∀ f < N, (get T f : ℝ) ≤ v f

theorem raise_sound {N : ℕ} {v : ℕ → ℝ} {T f g x : ℕ} {k : ℕ → Bool} (I : Inv N v T) (hg : g < N) (hfg : v f + v g = 65536) (hx : (x : ℝ) ≤ v f)
    (hk : ∀ T', Inv N v T' → k T' = true → False) (h : raise T f g x k = true) : False := by
  unfold raise at h; rw [force_eq] at h
  cases h1 : Nat.ble x (get T f) <;> rw [h1] at h
  · rw [cond_false] at h
    cases h2 : Nat.blt 65536 (Nat.add x (get T g)) <;> rw [h2] at h
    · rw [cond_false, force_eq] at h
      have b : ¬65536 < x + get T g := fun q => by
        have := blt_iff.2 q; exact Bool.false_ne_true (h2.symm.trans this)
      refine hk _ (fun f' hf' => ?_) h
      rw [get_set (by omega)]
      split
      · next e => rw [e]; exact hx
      · exact I f' hf'
    · have q := blt_iff.1 h2
      have := I g hg
      have : (65536 : ℝ) < x + get T g := by exact_mod_cast q
      linarith
  · exact hk T I h

/-! ### The rules -/

/-- The field of the lower bound of `D i j`; the next one is that of `1 - D i j`. -/
def key (n i j : ℕ) : ℕ := Nat.mul 2 (cond (Nat.blt i j) (Nat.add (Nat.mul n i) j) (Nat.add (Nat.mul n j) i))

/-- `X + Y + Z = 1`: the bounds of `X` and `1 - X`. -/
def sum1 (T X Y Z : ℕ) (k : ℕ → Bool) : Bool :=
  raise T (Nat.succ X) X (Nat.add (get T Y) (get T Z)) fun T => raise T X (Nat.succ X) (Nat.sub (Nat.add (get T (Nat.succ Y)) (get T (Nat.succ Z))) 65536) k
/-- `X + Y ≤ 1`. -/
def pair1 (T X Y : ℕ) (k : ℕ → Bool) : Bool := raise T (Nat.succ X) X (get T Y) k
/-- `Z = (1 - X) (1 - Y)`: the bounds of `Z`. -/
def prodZ (T X Y Z : ℕ) (k : ℕ → Bool) : Bool :=
  raise T Z (Nat.succ Z) (Nat.div (Nat.mul (get T (Nat.succ X)) (get T (Nat.succ Y))) 65536) fun T =>
    raise T (Nat.succ Z) Z (Nat.div (Nat.sub 4294967296 (Nat.mul (Nat.sub 65536 (get T X)) (Nat.sub 65536 (get T Y)))) 65536) k
/-- `Z = (1 - X) (1 - Y)`: the bounds of `X`. -/
def prodX (T X Y Z : ℕ) (k : ℕ → Bool) : Bool :=
  raise T (Nat.succ X) X (Nat.div (Nat.mul (get T Z) 65536) (Nat.sub 65536 (get T Y))) fun T =>
    raise T X (Nat.succ X) (Nat.div (Nat.sub (Nat.mul 65536 (get T (Nat.succ Y))) (Nat.mul (Nat.sub 65536 (get T (Nat.succ Z))) 65536)) (get T (Nat.succ Y))) k

section
variable {N : ℕ} {v : ℕ → ℝ} {T X Y Z : ℕ} {k : ℕ → Bool}

/-- The fields `X`, `X + 1` belong to a number `v X / 2^16` in `[0, 1]`. -/
structure Var (N : ℕ) (v : ℕ → ℝ) (X : ℕ) : Prop where
  lt : X + 1 < N
  add : v X + v (X + 1) = 65536
  pos : 0 ≤ v X
  pos' : 0 ≤ v (X + 1)

theorem sum1_sound (I : Inv N v T) (hX : Var N v X) (hY : Var N v Y) (hZ : Var N v Z) (e : v X + v Y + v Z = 65536) (hk : ∀ T', Inv N v T' → k T' = true → False)
    (h : sum1 T X Y Z k = true) : False := by
  refine raise_sound I (by have := hX.lt; omega) (by rw [add_comm]; exact hX.add) ?_ (fun T I h => raise_sound I hX.lt hX.add ?_ hk h) h
  · have h1 := I Y (by have := hY.lt; omega); have h2 := I Z (by have := hZ.lt; omega)
    have := hX.add
    change ((get T Y + get T Z : ℕ) : ℝ) ≤ v (X + 1); push_cast; linarith
  · have h1 := I (Y + 1) hY.lt; have h2 := I (Z + 1) hZ.lt
    have a := hX.add; have b := hY.add; have c := hZ.add; have := hX.pos
    change ((get T (Y + 1) + get T (Z + 1) - 65536 : ℕ) : ℝ) ≤ v X
    rcases le_total (get T (Y + 1) + get T (Z + 1)) 65536 with q | q
    · rw [Nat.sub_eq_zero_of_le q]; simpa using this
    · rw [Nat.cast_sub q]; push_cast; linarith

theorem pair1_sound (I : Inv N v T) (hX : Var N v X) (hY : Var N v Y) (e : v X + v Y ≤ 65536) (hk : ∀ T', Inv N v T' → k T' = true → False)
    (h : pair1 T X Y k = true) : False := by
  refine raise_sound I (by have := hX.lt; omega) (by rw [add_comm]; exact hX.add) ?_ hk h
  have h1 := I Y (by have := hY.lt; omega)
  have := hX.add
  change ((get T Y : ℕ) : ℝ) ≤ v (X + 1); linarith

theorem div_le' {a b : ℕ} {r : ℝ} (hr : 0 ≤ r) (h : 0 < b → (a : ℝ) ≤ r * b) : ((a / b : ℕ) : ℝ) ≤ r := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simpa using hr
  · have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    exact Nat.cast_div_le.trans ((div_le_iff₀ hb').2 (h hb))

theorem sub_cast_le {a b : ℕ} {r : ℝ} (hr : 0 ≤ r) (h : (a : ℝ) - b ≤ r) : ((a - b : ℕ) : ℝ) ≤ r := by
  rcases le_total a b with q | q
  · rw [Nat.sub_eq_zero_of_le q]; simpa using hr
  · rw [Nat.cast_sub q]; exact h

theorem sub_cast_ge {a b : ℕ} : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total a b with q | q
  · rw [Nat.sub_eq_zero_of_le q]; have : (a : ℝ) ≤ b := by exact_mod_cast q
    simp; linarith
  · rw [Nat.cast_sub q]

theorem prodZ_sound (I : Inv N v T) (hX : Var N v X) (hY : Var N v Y) (hZ : Var N v Z) (e : 65536 * v Z = v (X + 1) * v (Y + 1)) (hk : ∀ T', Inv N v T' → k T' = true → False)
    (h : prodZ T X Y Z k = true) : False := by
  refine raise_sound I hZ.lt hZ.add ?_ (fun T I h => raise_sound I (by have := hZ.lt; omega) (by rw [add_comm]; exact hZ.add) ?_ hk h) h
  · have h1 := I (X + 1) hX.lt; have h2 := I (Y + 1) hY.lt
    refine div_le' hZ.pos fun _ => ?_
    change ((get T (X + 1) * get T (Y + 1) : ℕ) : ℝ) ≤ _
    push_cast
    have := mul_le_mul h1 h2 (Nat.cast_nonneg _) hX.pos'
    linarith
  · have h1 := I X (by have := hX.lt; omega); have h2 := I Y (by have := hY.lt; omega)
    have a := hX.add; have b := hY.add; have c := hZ.add
    refine div_le' hZ.pos' fun _ => ?_
    refine sub_cast_le (mul_nonneg hZ.pos' (by positivity)) ?_
    change ((4294967296 : ℕ) : ℝ) - (((65536 - get T X) * (65536 - get T Y) : ℕ) : ℝ) ≤ _
    have g1 : v (X + 1) ≤ ((65536 - get T X : ℕ) : ℝ) := le_trans (by push_cast; linarith) sub_cast_ge
    have g2 : v (Y + 1) ≤ ((65536 - get T Y : ℕ) : ℝ) := le_trans (by push_cast; linarith) sub_cast_ge
    have := mul_le_mul g1 g2 hY.pos' (Nat.cast_nonneg _)
    rw [Nat.cast_mul]; push_cast at *; nlinarith

theorem prodX_sound (I : Inv N v T) (hX : Var N v X) (hY : Var N v Y) (hZ : Var N v Z) (e : 65536 * v Z = v (X + 1) * v (Y + 1)) (hk : ∀ T', Inv N v T' → k T' = true → False)
    (h : prodX T X Y Z k = true) : False := by
  refine raise_sound I (by have := hX.lt; omega) (by rw [add_comm]; exact hX.add) ?_ (fun T I h => raise_sound I hX.lt hX.add ?_ hk h) h
  · have h1 := I Z (by have := hZ.lt; omega); have h2 := I Y (by have := hY.lt; omega)
    have b := hY.add
    refine div_le' hX.pos' fun _ => ?_
    change ((get T Z * 65536 : ℕ) : ℝ) ≤ v (X + 1) * ((65536 - get T Y : ℕ) : ℝ)
    have g2 : v (Y + 1) ≤ ((65536 - get T Y : ℕ) : ℝ) := le_trans (by push_cast; linarith) sub_cast_ge
    have := mul_le_mul_of_nonneg_left g2 hX.pos'
    push_cast; linarith
  · have h1 := I (Z + 1) hZ.lt; have h2 := I (Y + 1) hY.lt
    have a := hX.add; have c := hZ.add
    refine div_le' hX.pos fun _ => ?_
    refine sub_cast_le (mul_nonneg hX.pos (Nat.cast_nonneg _)) ?_
    change ((65536 * get T (Y + 1) : ℕ) : ℝ) - (((65536 - get T (Z + 1)) * 65536 : ℕ) : ℝ) ≤ _
    have g : v Z ≤ ((65536 - get T (Z + 1) : ℕ) : ℝ) := le_trans (by push_cast; linarith) sub_cast_ge
    have := mul_le_mul_of_nonneg_left h2 hX.pos'
    rw [Nat.cast_mul, Nat.cast_mul]; push_cast at *
    have : v X = 65536 - v (X + 1) := by linarith
    rw [this]; nlinarith
end

/-! ### Certificates -/

/-- `x` and `y` are different vertices joined in the code `c`. -/
def adj (n c x y : ℕ) : Bool := and (Nat.blt x n) (and (Nat.blt y n) (and (not (Nat.beq x y)) (Nat.testBit c (Nat.add (Nat.mul n x) y))))
/-- `u` is a vertex different from `x`. -/
def off (n u x : ℕ) : Bool := and (Nat.blt u n) (not (Nat.beq u x))
def nib (C a : ℕ) : ℕ := Nat.mod (Nat.shiftRight C a) 16

/-- The certificate `C`, read from its lowest digits: the kind (3 bits), up to four vertices (4 bits each); for a split the value `m` (17 bits) and the length (16 bits) of the certificate for `D ≤ m`. -/
def one (n c : ℕ) (ih : ℕ → ℕ → Bool) (T C : ℕ) : Bool := force C fun C =>
    force (nib C 3) fun x => force (nib C 7) fun y => force (nib C 11) fun z => force (nib C 15) fun u =>
    cond (Nat.testBit C 2)
      (cond (off n y x) (cond (Nat.blt x n)
        (cond (raise T (Nat.succ (key n x y)) (key n x y) (Nat.sub 65536 (Nat.mod (Nat.shiftRight C 11) 131072)) fun T => ih T (Nat.mod (Nat.shiftRight C 44) (Nat.pow 2 (Nat.mod (Nat.shiftRight C 28) 65536))))
          (raise T (key n x y) (Nat.succ (key n x y)) (Nat.mod (Nat.shiftRight C 11) 131072) fun T => ih T (Nat.shiftRight C (Nat.add 44 (Nat.mod (Nat.shiftRight C 28) 65536)))) false) false) false)
      (cond (Nat.testBit C 1)
        (cond (Nat.testBit C 0)
          (cond (adj n c x y) (raise T (Nat.succ (key n x y)) (key n x y) 65536 fun T => ih T (Nat.shiftRight C 11)) false)
          (cond (and (adj n c x y) (and (adj n c y z) (and (adj n c z u) (and (off n x z) (and (off n x u) (off n y u))))))
            (prodZ T (key n x z) (key n y u) (key n x u) fun T => prodX T (key n x z) (key n y u) (key n x u) fun T => prodX T (key n y u) (key n x z) (key n x u) fun T => ih T (Nat.shiftRight C 19)) false))
        (cond (Nat.testBit C 0)
          (cond (and (adj n c x y) (and (off n z x) (off n z y)))
            (pair1 T (key n z x) (key n z y) fun T => pair1 T (key n z y) (key n z x) fun T => ih T (Nat.shiftRight C 15)) false)
          (cond (and (adj n c x y) (and (adj n c x z) (and (adj n c y z) (and (off n u x) (and (off n u y) (off n u z))))))
            (sum1 T (key n u x) (key n u y) (key n u z) fun T => sum1 T (key n u y) (key n u z) (key n u x) fun T => sum1 T (key n u z) (key n u x) (key n u y) fun T => ih T (Nat.shiftRight C 19)) false)))
/-- The certificate with at most `fuel` steps. -/
def run (n c : ℕ) (fuel : ℕ) : ℕ → ℕ → Bool := Nat.rec (fun _ _ => false) (fun _ ih => one n c ih) fuel

/-- A solution of the equations for the graph with the code `c`. -/
structure Sol (n c : ℕ) (D : ℕ → ℕ → ℝ) : Prop where
  symm : ∀ i j, D i j = D j i
  nonneg : ∀ i j, 0 ≤ D i j
  le_one : ∀ i j, D i j ≤ 1
  edge : ∀ x y, adj n c x y = true → D x y = 0
  base : ∀ x y z u, adj n c x y = true → adj n c x z = true → adj n c y z = true → off n u x = true → off n u y = true → off n u z = true → D u x + D u y + D u z = 1
  pair : ∀ x y u, adj n c x y = true → off n u x = true → off n u y = true → D u x + D u y ≤ 1
  path : ∀ p x y q, adj n c p x = true → adj n c x y = true → adj n c y q = true → off n p y = true → off n p q = true → off n x q = true → D p q = (1 - D p y) * (1 - D x q)

/-- The number of a field. -/
noncomputable def val (n : ℕ) (D : ℕ → ℕ → ℝ) (f : ℕ) : ℝ := if f % 2 = 0 then 65536 * D (f / 2 / n) (f / 2 % n) else 65536 * (1 - D (f / 2 / n) (f / 2 % n))

section
variable {n c : ℕ} {D : ℕ → ℕ → ℝ}

theorem val_key (S : Sol n c D) {i j : ℕ} (hi : i < n) (hj : j < n) : val n D (key n i j) = 65536 * D i j ∧ val n D (key n i j + 1) = 65536 * (1 - D i j) := by
  have go : ∀ a b, b < n → val n D (2 * (n * a + b)) = 65536 * D a b ∧ val n D (2 * (n * a + b) + 1) = 65536 * (1 - D a b) := fun a b hb => by
    have e1 : (n * a + b) / n = a := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, add_zero]
    have e2 : (n * a + b) % n = b := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    unfold val
    rw [if_pos (by omega), if_neg (by omega), show 2 * (n * a + b) / 2 = n * a + b by omega, show (2 * (n * a + b) + 1) / 2 = n * a + b by omega, e1, e2]
    exact ⟨rfl, rfl⟩
  unfold key
  cases Nat.blt i j
  · have := go j i hi; rw [S.symm j i] at this; exact this
  · exact go i j hj

theorem var_key (S : Sol n c D) {i j : ℕ} (hi : i < n) (hj : j < n) : Var (2 * (n * n)) (val n D) (key n i j) := by
  obtain ⟨h1, h2⟩ := val_key S hi hj
  have a := S.nonneg i j; have b := S.le_one i j
  refine ⟨?_, by rw [h1, h2]; ring, by rw [h1]; positivity, by rw [h2]; nlinarith⟩
  have go : ∀ a b, a < n → b < n → 2 * (n * a + b) + 1 < 2 * (n * n) := fun a b ha hb => by
    have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt ha); rw [Nat.mul_succ] at this; omega
  unfold key
  cases Nat.blt i j
  · exact go j i hj hi
  · exact go i j hi hj

theorem adj_lt {x y : ℕ} (h : adj n c x y = true) : x < n ∧ y < n := by
  unfold adj at h; rw [Bool.and_eq_true, Bool.and_eq_true] at h; exact ⟨blt_iff.1 h.1, blt_iff.1 h.2.1⟩
theorem off_lt {x y : ℕ} (h : off n x y = true) : x < n := by unfold off at h; rw [Bool.and_eq_true] at h; exact blt_iff.1 h.1

theorem of_cond {a b : Bool} (h : cond a b false = true) : a = true ∧ b = true := by cases a <;> simp_all

/-- **A certificate refutes the equations.** -/
theorem run_sound (S : Sol n c D) : ∀ (fuel T C : ℕ), Inv (2 * (n * n)) (val n D) T → run n c fuel T C = true → False := by
  intro fuel
  induction fuel with
  | zero => intro T C _ h; cases h
  | succ fuel ih =>
    intro T C I h
    change one n c (run n c fuel) T C = true at h
    unfold one at h
    rw [force_eq, force_eq, force_eq, force_eq, force_eq] at h
    generalize nib C 3 = x at h
    generalize nib C 7 = y at h
    generalize nib C 11 = z at h
    generalize nib C 15 = u at h
    have K : ∀ C' T', Inv (2 * (n * n)) (val n D) T' → run n c fuel T' C' = true → False := fun C' T' I' h' => ih T' C' I' h'
    cases h2 : Nat.testBit C 2 <;> rw [h2] at h
    · cases h1 : Nat.testBit C 1 <;> rw [h1] at h <;> cases h0 : Nat.testBit C 0 <;> rw [h0] at h <;> simp only [cond_false, cond_true] at h
      · obtain ⟨a, h⟩ := of_cond h
        simp only [Bool.and_eq_true] at a
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a
        have hx := adj_lt a1; have hz := (adj_lt a2).2; have hu := off_lt a4
        have vx := var_key S hu hx.1; have vy := var_key S hu hx.2; have vz := var_key S hu hz
        have e := S.base x y z u a1 a2 a3 a4 a5 a6
        have ex := (val_key S hu hx.1).1; have ey := (val_key S hu hx.2).1; have ez := (val_key S hu hz).1
        exact sum1_sound I vx vy vz (by rw [ex, ey, ez]; linarith) (fun T I h => sum1_sound I vy vz vx (by rw [ex, ey, ez]; linarith) (fun T I h => sum1_sound I vz vx vy (by rw [ex, ey, ez]; linarith) (K _) h) h) h
      · obtain ⟨a, h⟩ := of_cond h
        simp only [Bool.and_eq_true] at a
        obtain ⟨a1, a2, a3⟩ := a
        have hx := adj_lt a1; have hz := off_lt a2
        have vx := var_key S hz hx.1; have vy := var_key S hz hx.2
        have e := S.pair x y z a1 a2 a3
        have ex := (val_key S hz hx.1).1; have ey := (val_key S hz hx.2).1
        exact pair1_sound I vx vy (by rw [ex, ey]; linarith) (fun T I h => pair1_sound I vy vx (by rw [ex, ey]; linarith) (K _) h) h
      · obtain ⟨a, h⟩ := of_cond h
        simp only [Bool.and_eq_true] at a
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a
        have hx := adj_lt a1; have hz := adj_lt a3
        have vx := var_key S hx.1 hz.1; have vy := var_key S hx.2 hz.2; have vz := var_key S hx.1 hz.2
        have e := S.path x y z u a1 a2 a3 a4 a5 a6
        have ex := (val_key S hx.1 hz.1).2; have ey := (val_key S hx.2 hz.2).2; have ez := (val_key S hx.1 hz.2).1
        exact prodZ_sound I vx vy vz (by rw [ex, ey, ez, e]; ring) (fun T I h => prodX_sound I vx vy vz (by rw [ex, ey, ez, e]; ring) (fun T I h => prodX_sound I vy vx vz (by rw [ex, ey, ez, e]; ring) (K _) h) h) h
      · obtain ⟨a, h⟩ := of_cond h
        have hx := adj_lt a
        have v := var_key S hx.1 hx.2
        have ex := (val_key S hx.1 hx.2).2
        exact raise_sound I (by have := v.lt; omega) (by rw [add_comm]; exact v.add) (by change ((65536 : ℕ) : ℝ) ≤ val n D (key n x y + 1); rw [ex, S.edge x y a]; norm_num) (K _) h
    · rw [cond_true] at h
      obtain ⟨a, h⟩ := of_cond h
      obtain ⟨a', h⟩ := of_cond h
      have hy := off_lt a; have hx := blt_iff.1 a'
      have v := var_key S hx hy
      obtain ⟨hl, hr⟩ := of_cond h
      generalize Nat.mod (Nat.shiftRight C 11) 131072 = m at hl hr
      rcases le_total (val n D (key n x y)) m with q | q
      · exact raise_sound I (by have := v.lt; omega) (by rw [add_comm]; exact v.add) (sub_cast_le v.pos' (by have := v.add; push_cast; linarith)) (K _) hl
      · exact raise_sound I v.lt v.add q (K _) hr

/-- The refutation from the empty state. -/
def refuted (n c C : ℕ) : Bool := run n c 1000 0 C

theorem refuted_sound {C : ℕ} (h : refuted n c C = true) (S : Sol n c D) : False := by
  refine run_sound S 1000 0 C (fun f hf => ?_) h
  have : get 0 f = 0 := by change (0 >>> (17 * f)) % 131072 = 0; simp
  rw [this, Nat.cast_zero]
  have hn : 0 < n := by rcases Nat.eq_zero_or_pos n with rfl | h <;> omega
  unfold val
  have a := S.nonneg (f / 2 / n) (f / 2 % n); have b := S.le_one (f / 2 / n) (f / 2 % n)
  split
  · positivity
  · nlinarith
end

end SmallThreeColours
