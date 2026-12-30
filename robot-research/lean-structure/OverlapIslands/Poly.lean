import Mathlib

/-!
# A checker for "this polynomial is nonnegative on an interval"

`val c X Y = ∑ cᵢ Xⁱ Yⁿ⁻ⁱ` for a list `c` of whole numbers.  If all `cᵢ ≥ 0`, the form is `≥ 0` for
`X, Y ≥ 0`; if not, the quadrant is cut along `X = Y` and both halves are rewritten to a quadrant.
-/

namespace OverlapIslands

/-- `∑ cᵢ Xⁱ Yⁿ⁻ⁱ`. -/
noncomputable def val : List ℤ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | c :: cs, X, Y => c * Y ^ cs.length + X * val cs X Y

/-- One step of the substitution: `(p + α X' + β Y) g + c Xᵏ`. -/
def st (α β : ℤ) (p : ℤ) : List ℤ → ℤ → List ℤ
  | [], c => [α * p + c]
  | g :: gs, c => (α * p + β * g) :: st α β g gs c

/-- Substitution `Y ↦ α X + β Y`. -/
def tr (α β : ℤ) : List ℤ → List ℤ → List ℤ
  | g, [] => g
  | g, c :: cs => tr α β (st α β 0 g c) cs

@[simp] lemma st_length (α β p : ℤ) (g : List ℤ) (c : ℤ) : (st α β p g c).length = g.length + 1 := by
  induction g generalizing p with
  | nil => rfl
  | cons g gs ih => simp [st, ih]

lemma st_val (α β p : ℤ) (g : List ℤ) (c : ℤ) (X Y : ℝ) :
    val (st α β p g c) X Y = α * p * Y ^ g.length + (α * X + β * Y) * val g X Y + c * X ^ g.length := by
  induction g generalizing p with
  | nil => simp [st, val]
  | cons g gs ih => simp only [st, val, ih, st_length, List.length_cons]; push_cast; ring

lemma tr_length (α β : ℤ) (g c : List ℤ) : (tr α β g c).length = g.length + c.length := by
  induction c generalizing g with
  | nil => rfl
  | cons c cs ih => simp [tr, ih]; omega

lemma tr_val (α β : ℤ) (g c : List ℤ) (X Y : ℝ) :
    val (tr α β g c) X Y = val g X Y * (α * X + β * Y) ^ c.length + X ^ g.length * val c X (α * X + β * Y) := by
  induction c generalizing g with
  | nil => simp [tr, val]
  | cons c cs ih => simp only [tr, ih, st_val, st_length, val, List.length_cons]; push_cast; ring

lemma sub_val (α β : ℤ) (c : List ℤ) (X Y : ℝ) : val (tr α β [] c) X Y = val c X (α * X + β * Y) := by
  rw [tr_val]; simp [val]

lemma val_append (c d : List ℤ) (X Y : ℝ) : val (c ++ d) X Y = val c X Y * Y ^ d.length + X ^ c.length * val d X Y := by
  induction c with
  | nil => simp [val]
  | cons c cs ih => simp only [List.cons_append, val, ih, List.length_append, List.length_cons]; ring

lemma val_reverse (c : List ℤ) (X Y : ℝ) : val c.reverse X Y = val c Y X := by
  induction c with
  | nil => rfl
  | cons c cs ih => rw [List.reverse_cons, val_append, ih]; simp [val]; ring

/-- All members `≥ 0`. -/
def allNN : List ℤ → Bool
  | [] => true
  | c :: cs => (decide (0 ≤ c)) && allNN cs

lemma allNN_val {c : List ℤ} (h : allNN c = true) {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) : 0 ≤ val c X Y := by
  induction c with
  | nil => simp [val]
  | cons c cs ih =>
    simp only [allNN, Bool.and_eq_true, decide_eq_true_eq] at h
    have : (0:ℝ) ≤ c := by exact_mod_cast h.1
    simp only [val]; have := ih h.2; positivity

/-- **The checker**: at most `n` cuts in a row. -/
def chk : ℕ → List ℤ → Bool
  | 0, c => allNN c
  | n + 1, c => allNN c || (chk n (tr 1 2 [] c) && chk n (tr 1 2 [] c.reverse))

theorem chk_val {n : ℕ} {c : List ℤ} (h : chk n c = true) {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) : 0 ≤ val c X Y := by
  induction n generalizing c X Y with
  | zero => exact allNN_val h hX hY
  | succ n ih =>
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact allNN_val h hX hY
    · rcases le_total X Y with e | e
      · have := ih h1 hX (by linarith : 0 ≤ (Y - X) / 2)
        rw [sub_val] at this; convert this using 2; push_cast; ring
      · have := ih h2 hY (by linarith : 0 ≤ (X - Y) / 2)
        rw [sub_val, val_reverse] at this; convert this using 1
        push_cast; congr 1; ring

/-! ### Polynomials in one variable: `Y = 1` -/

/-- `∑ cᵢ xⁱ`. -/
noncomputable def pe (c : List ℤ) (x : ℝ) : ℝ := val c x 1

@[simp] lemma pe_nil (x : ℝ) : pe [] x = 0 := rfl
@[simp] lemma pe_cons (c : ℤ) (cs : List ℤ) (x : ℝ) : pe (c :: cs) x = c + x * pe cs x := by simp [pe, val]

/-- `cᵢ ↦ cᵢ s rⁱ`. -/
def scl (r : ℤ) : ℤ → List ℤ → List ℤ
  | _, [] => []
  | s, c :: cs => (s * c) :: scl r (s * r) cs

lemma scl_length (r s : ℤ) (c : List ℤ) : (scl r s c).length = c.length := by
  induction c generalizing s with
  | nil => rfl
  | cons c cs ih => simp [scl, ih]

lemma scl_val (r s : ℤ) (c : List ℤ) (X Y : ℝ) : val (scl r s c) X Y = s * val c (r * X) Y := by
  induction c generalizing s with
  | nil => simp [scl, val]
  | cons c cs ih => simp only [scl, val, ih, scl_length]; push_cast; ring

lemma val_smul (c : List ℤ) (t X Y : ℝ) : val c (t * X) (t * Y) * t = t ^ c.length * val c X Y := by
  induction c with
  | nil => simp [val]
  | cons c cs ih =>
    simp only [val, List.length_cons]
    have : (↑c * (t * Y) ^ cs.length + t * X * val cs (t * X) (t * Y)) * t =
      ↑c * (t * Y) ^ cs.length * t + t * X * (val cs (t * X) (t * Y) * t) := by ring
    rw [this, ih, mul_pow]; ring

/-- The polynomial is `≥ 0` on `[0, b/d]`. -/
def pos (n : ℕ) (b d : ℤ) (c : List ℤ) : Bool := chk n (tr d d [] (scl b 1 c))

theorem pos_pe {n : ℕ} {b d : ℤ} {c : List ℤ} (h : pos n b d c = true) (hb : 0 < b) (hd : 0 < d) {x : ℝ}
    (h0 : 0 ≤ x) (h1 : x ≤ b / d) : 0 ≤ pe c x := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have h2 : 0 ≤ (b:ℝ) - d * x := by rw [le_div_iff₀ hd'] at h1; linarith
  have := chk_val h (mul_nonneg hd'.le h0) h2
  rw [sub_val, scl_val] at this
  have e := val_smul c (b * d) x 1
  have : 0 ≤ val c (b * d * x) (b * d * 1) := by
    convert this using 1; push_cast; rw [one_mul]; congr 1 <;> ring
  have k : 0 ≤ (b * d : ℝ) ^ c.length * val c x 1 := by rw [← e]; positivity
  exact (mul_nonneg_iff_of_pos_left (by positivity)).1 k

/-- The polynomial in `1 - x`. -/
def flip (c : List ℤ) : List ℤ := (tr 1 (-1) [] c.reverse).reverse

lemma flip_pe (c : List ℤ) (x : ℝ) : pe (flip c) x = pe c (1 - x) := by
  unfold pe flip
  rw [val_reverse, sub_val, val_reverse]; congr 1; push_cast; ring

/-- Sum. -/
def add : List ℤ → List ℤ → List ℤ
  | [], d => d
  | c, [] => c
  | c :: cs, d :: ds => (c + d) :: add cs ds

lemma add_pe (c d : List ℤ) (x : ℝ) : pe (add c d) x = pe c x + pe d x := by
  induction c generalizing d with
  | nil => simp [add]
  | cons c cs ih =>
    cases d with
    | nil => simp [add]
    | cons d ds => simp only [add, pe_cons, ih]; push_cast; ring

/-- Multiple. -/
def sm (r : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: cs => (r * c) :: sm r cs

lemma sm_pe (r : ℤ) (c : List ℤ) (x : ℝ) : pe (sm r c) x = r * pe c x := by
  induction c with
  | nil => simp [sm]
  | cons c cs ih => simp only [sm, pe_cons, ih]; push_cast; ring

/-- Product. -/
def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c :: cs, d => add (sm c d) (0 :: mul cs d)

lemma mul_pe (c d : List ℤ) (x : ℝ) : pe (mul c d) x = pe c x * pe d x := by
  induction c with
  | nil => simp [mul]
  | cons c cs ih => simp only [mul, add_pe, sm_pe, pe_cons, ih]; push_cast; ring

/-- The polynomial in `x²`. -/
def dbl : List ℤ → List ℤ
  | [] => []
  | [c] => [c]
  | c :: cs => c :: 0 :: dbl cs

lemma dbl_pe (c : List ℤ) (x : ℝ) : pe (dbl c) x = pe c (x ^ 2) := by
  induction c with
  | nil => simp [dbl]
  | cons c cs ih =>
    cases cs with
    | nil => simp [dbl]
    | cons d ds => 
      have e : dbl (c :: d :: ds) = c :: 0 :: dbl (d :: ds) := rfl
      rw [e, pe_cons, pe_cons, ih, pe_cons c]; push_cast; ring

end OverlapIslands
