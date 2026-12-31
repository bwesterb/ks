import TwoTerminals.Hand
import SevenApart.Cert

/-!
# Certificates with several test vectors (027g, section 3)

`Cfg`: a list of rays with their bases, pairs, right angles; `Sat`: unit vectors with these properties.  The unknowns are the test vectors
`V a` and their projections `Q a j` onto the rays.  `rowsOf` writes them as whole combinations of a few free ones (`f`), by the vector
equations of the text; `gram` adds the given multiples of the zero products; `psdB` eliminates with exact divisions.
`Cert.sound`: a valid certificate gives `x·y < P`.
-/

open scoped InnerProductSpace
open TriangleRules
open SevenApart (Mat lin form scl comb sclM sch lin_scl lin_comb form_sclM form_sch)

namespace TwoTerminals

/-! ### Lists of whole numbers -/

/-- `acc + c l`. -/
def ax (c : ℤ) : List ℤ → List ℤ → List ℤ
  | [], acc => acc
  | x :: l, [] => c * x :: ax c l []
  | x :: l, y :: acc => (c * x + y) :: ax c l acc

/-- Adds `w` times the product of the vectors with coefficients `r` and `l`. -/
def outr (w : ℤ) (l : List ℤ) : List ℤ → List (List ℤ) → List (List ℤ)
  | [], G => G
  | c :: r, [] => ax (w * c) l [] :: outr w l r []
  | c :: r, g :: G => (bif c == 0 then g else ax (w * c) l g) :: outr w l r G

/-- `Σ f (n+i) · (row i)`, the rows starting with `f m`. -/
noncomputable def val (f : ℕ → E) : List (List ℤ) → ℕ → ℕ → ℝ
  | [], _, _ => 0
  | g :: G, n, m => ⟪f n, lin f g m⟫_ℝ + val f G (n + 1) m

def heads : List (List ℤ) → List ℤ
  | [] => []
  | g :: G => g.headD 0 :: heads G

def tails : List (List ℤ) → List (List ℤ)
  | [] => []
  | g :: G => g.tail :: tails G

/-- Twice the quadratic form, as a symmetric matrix. -/
def sym : ℕ → List (List ℤ) → Mat
  | _, [] => []
  | 0, _ :: _ => []
  | k + 1, g :: G => (2 * g.headD 0, ax 1 g.tail (heads G)) :: sym k (tails G)

def divL (q : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: l => x / q :: divL q l

def divM (q : ℤ) : Mat → Mat
  | [] => []
  | (p, r) :: M => (p / q, divL q r) :: divM q M

def eqL (q : ℤ) : List ℤ → List ℤ → Bool
  | [], [] => true
  | x :: l, y :: l' => decide (q * x = y) && eqL q l l'
  | _, _ => false

/-- `q M = M'`. -/
def eqM (q : ℤ) : Mat → Mat → Bool
  | [], [] => true
  | (p, r) :: M, (p', r') :: M' => decide (q * p = p') && (eqL q r r' && eqM q M M')
  | _, _ => false

/-- Elimination with positive pivots; every step is divided by the pivot before (exactly). -/
def psdB : ℕ → ℤ → Mat → Bool
  | _, _, [] => true
  | 0, _, _ :: _ => false
  | n + 1, q, (p, r) :: M => decide (0 < p) && (eqM q (divM q (sch p r M)) (sch p r M) && psdB n p (divM q (sch p r M)))

section lists
variable (f : ℕ → E)

theorem lin_ax (c : ℤ) (l acc : List ℤ) (n : ℕ) : lin f (ax c l acc) n = lin f acc n + (c : ℝ) • lin f l n := by
  induction l generalizing acc n with
  | nil => simp [ax, lin]
  | cons x l ih =>
    cases acc with
    | nil => simp only [ax, lin, ih]; push_cast; module
    | cons y acc => simp only [ax, lin, ih]; push_cast; module

theorem val_outr (w : ℤ) (l r : List ℤ) (G : List (List ℤ)) (n m : ℕ) :
    val f (outr w l r G) n m = val f G n m + w * ⟪lin f l m, lin f r n⟫_ℝ := by
  induction r generalizing G n with
  | nil => simp [outr, lin]
  | cons c r ih =>
    cases G with
    | nil =>
      simp only [outr, val, ih, lin_ax, lin, inner_add_right, real_inner_smul_right, inner_zero_right, real_inner_comm (f n)]
      push_cast; ring
    | cons g G =>
      rcases h : (c == 0) with _ | _
      · simp only [outr, h, Bool.cond_false, val, ih, lin_ax, lin, inner_add_right, real_inner_smul_right, real_inner_comm (f n)]
        push_cast; ring
      · obtain rfl : c = 0 := by simpa using h
        simp only [outr, h, Bool.cond_true, val, ih, lin, Int.cast_zero, zero_smul, zero_add]; ring

theorem lin_head (g : List ℤ) (m : ℕ) : lin f g m = ((g.headD 0 : ℤ) : ℝ) • f m + lin f g.tail (m + 1) := by
  cases g <;> simp [lin]

theorem heads_length (G : List (List ℤ)) : (tails G).length = G.length := by
  induction G with
  | nil => rfl
  | cons g G ih => simp [tails, ih]

theorem val_split (G : List (List ℤ)) (n m : ℕ) : val f G n m = ⟪f m, lin f (heads G) n⟫_ℝ + val f (tails G) n (m + 1) := by
  induction G generalizing n with
  | nil => simp [val, heads, tails, lin]
  | cons g G ih =>
    simp only [val, heads, tails, lin, ih (n + 1), inner_add_right, real_inner_smul_right]
    rw [lin_head f g m, inner_add_right, real_inner_smul_right, real_inner_comm (f m) (f n)]; ring

theorem form_sym (k : ℕ) (G : List (List ℤ)) (hk : G.length ≤ k) (n : ℕ) : form f (sym k G) n = 2 * val f G n n := by
  induction k generalizing G n with
  | zero => cases G with
    | nil => simp [sym, form, val]
    | cons g G => simp at hk
  | succ k ih => cases G with
    | nil => simp [sym, form, val]
    | cons g G =>
      rw [List.length_cons] at hk
      simp only [sym, form, val]
      rw [ih _ (by rw [heads_length]; omega), val_split f G (n + 1) n, lin_head f g n, lin_ax]
      simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      push_cast; ring

theorem eqL_sound {q : ℤ} {l l' : List ℤ} (h : eqL q l l' = true) : l' = scl q l := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons y l' => simp [eqL] at h
  | cons x l ih => cases l' with
    | nil => simp [eqL] at h
    | cons y l' =>
      simp only [eqL, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [ih h.2, ← h.1]; rfl

theorem eqM_sound {q : ℤ} {M M' : Mat} (h : eqM q M M' = true) : M' = sclM q M := by
  induction M generalizing M' with
  | nil => cases M' with
    | nil => rfl
    | cons y l' => simp [eqM] at h
  | cons x l ih => cases M' with
    | nil => simp [eqM] at h
    | cons y l' =>
      obtain ⟨p, r⟩ := x
      obtain ⟨p', r'⟩ := y
      simp only [eqM, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [ih h.2.2, ← h.1, eqL_sound h.2.1]; rfl

theorem sch_length (p : ℤ) (r : List ℤ) (M : Mat) : M.length ≤ (sch p r M).length := by
  have l1 : ∀ M : Mat, (sclM p M).length = M.length := fun M => by
    induction M with
    | nil => rfl
    | cons x M ih => obtain ⟨a, b⟩ := x; simp [sclM, ih]
  induction r generalizing M with
  | nil => simp [sch, l1]
  | cons a r ih => cases M with
    | nil => simp
    | cons x M => obtain ⟨u, v⟩ := x; simp only [sch, List.length_cons]; have := ih M; omega

/-- The form is not negative, and it is zero only if all vectors are. -/
theorem psdB_sound (k : ℕ) (q : ℤ) (hq : 0 < q) (M : Mat) (h : psdB k q M = true) (n : ℕ) :
    0 ≤ form f M n ∧ (form f M n = 0 → ∀ i < M.length, f (n + i) = 0) := by
  induction k generalizing M n q with
  | zero => cases M with
    | nil => simp [form]
    | cons x M => simp [psdB] at h
  | succ k ih =>
    rcases M with _ | ⟨⟨p, r⟩, M⟩
    · simp [form]
    · simp only [psdB, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hp, h1, h2⟩ := h
      set D := divM q (sch p r M)
      obtain ⟨i1, i2⟩ := ih p hp D h2 (n + 1)
      have e := eqM_sound h1
      have e1 : (q : ℝ) * form f D (n + 1) = p * form f M (n + 1) - ‖lin f r (n + 1)‖ ^ 2 := by rw [← form_sch, e, form_sclM]
      have hq' : (0 : ℝ) < q := by exact_mod_cast hq
      have hp' : (0 : ℝ) < p := by exact_mod_cast hp
      have e2 : (p : ℝ) * form f ((p, r) :: M) n = ‖(p : ℝ) • f n + lin f r (n + 1)‖ ^ 2 + q * form f D (n + 1) := by
        rw [e1, norm_add_sq_real, norm_smul, real_inner_smul_left, mul_pow, Real.norm_eq_abs, sq_abs]
        simp only [form]; ring
      have n1 := sq_nonneg ‖(p : ℝ) • f n + lin f r (n + 1)‖
      have n2 := mul_nonneg hq'.le i1
      refine ⟨nonneg_of_mul_nonneg_right (by rw [e2]; exact add_nonneg n1 n2) hp', fun h0 => ?_⟩
      rw [h0, mul_zero] at e2
      have z1 : form f D (n + 1) = 0 := (mul_eq_zero.1 (by linarith : (q : ℝ) * form f D (n + 1) = 0)).resolve_left hq'.ne'
      have z2 : (p : ℝ) • f n + lin f r (n + 1) = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
      have len : M.length ≤ D.length := by
        have : (sclM q D).length = D.length := by
          generalize D = D'
          induction D' with
          | nil => rfl
          | cons x M ih => obtain ⟨a, b⟩ := x; simp [sclM, ih]
        rw [← this, ← e]; exact sch_length p r M
      have rest : ∀ i < D.length, f (n + 1 + i) = 0 := i2 z1
      -- all vectors of the row are zero, or the row is longer than the matrix
      have rl : r.length ≤ D.length := by
        have : r.length ≤ (sch p r M).length := by
          clear h1 h2 e e1 e2 z2 len rest i1 i2 z1 n2 D h0 n1
          induction r generalizing M with
          | nil => simp
          | cons a r ih =>
            rcases M with _ | ⟨⟨u, v⟩, M⟩
            · have := ih []; simp only [sch, List.length_cons]; omega
            · have := ih M; simp only [sch, List.length_cons]; omega
        have l2 : (sclM q D).length = D.length := by
          generalize D = D'
          induction D' with
          | nil => rfl
          | cons x M ih => obtain ⟨a, b⟩ := x; simp [sclM, ih]
        rw [e, l2] at this; exact this
      have lz : ∀ (r : List ℤ) (m : ℕ), (∀ i < r.length, f (m + i) = 0) → lin f r m = 0 := by
        intro r
        induction r with
        | nil => intro m _; rfl
        | cons a r ih =>
          intro m h
          rw [lin, ih (m + 1) (fun i hi => by have := h (i + 1) (by simp; omega); rwa [show m + (i + 1) = m + 1 + i by omega] at this)]
          have := h 0 (by simp)
          rw [add_zero] at this; rw [this]; simp
      rw [lz r (n + 1) fun i hi => rest i (by omega), add_zero] at z2
      have fn : f n = 0 := (smul_eq_zero.1 z2).resolve_left hp'.ne'
      intro i hi
      rw [List.length_cons] at hi
      cases i with
      | zero => exact fn
      | succ i => rw [show n + (i + 1) = n + 1 + i by omega]; exact rest i (by omega)

end lists

/-! ### Configurations -/

/-- `n` rays; `full`: bases; `pair (a, i, j)`: rays `i`, `j` of a base whose third ray is at a right angle to the prescribed ray `a`;
`edge`: further right angles; `zero (a, j)`: ray `j` is at a right angle to the prescribed ray `a`. -/
structure Cfg where
  n : ℕ
  full : List (ℕ × ℕ × ℕ)
  pair : List (ℕ × ℕ × ℕ)
  edge : List (ℕ × ℕ)
  zero : List (ℕ × ℕ)

structure Sat (c : Cfg) (z : ℕ → E) (u : ℕ → E) : Prop where
  u0 : ‖u 0‖ = 1
  u1 : ‖u 1‖ = 1
  unit : ∀ j < c.n, ‖z j‖ = 1
  full : ∀ t ∈ c.full, Base (z t.1) (z t.2.1) (z t.2.2)
  pair : ∀ t ∈ c.pair, ∃ w, Base (z t.2.1) (z t.2.2) w ∧ ⟪u t.1, w⟫_ℝ = 0
  edge : ∀ t ∈ c.edge, ⟪z t.1, z t.2⟫_ℝ = 0
  zero : ∀ t ∈ c.zero, ⟪u t.1, z t.2⟫_ℝ = 0

/-- The test vectors: the two prescribed rays, and the projection of the first onto ray 0. -/
noncomputable def tv (z u : ℕ → E) (a : ℕ) : E := if a = 2 then ⟪u 0, z 0⟫_ℝ • z 0 else u a

/-- Unknown `a (n+1) + j`: the projection of test vector `a` onto ray `j`; for `j = n` the test vector itself. -/
noncomputable def unk (n : ℕ) (z u : ℕ → E) (a j : ℕ) : E := if j = n then tv z u a else ⟪tv z u a, z j⟫_ℝ • z j

/-- How an unknown is written in terms of others. -/
inductive Step where
  /-- `Q a j` is free vector number `k` -/
  | free (a j k : ℕ)
  /-- `Q a j = 0` because of a right angle to the prescribed ray `a` -/
  | zero (a j : ℕ)
  /-- `Q a j = V a - Q a i - Q a k` for a base -/
  | full (a j i k : ℕ)
  /-- `Q a j = V a - Q a i` for a pair -/
  | pair (a j i : ℕ)
  /-- `V 2 = Q 0 0` -/
  | two
  /-- `Q 2 0 = V 2` -/
  | own
  /-- `Q 2 j = 0` for a right angle between the rays 0 and `j` -/
  | rgt (j : ℕ)

abbrev Rows := List (Option (List ℤ))

def Rows.at (R : Rows) (n a j : ℕ) : Option (List ℤ) := R.getD (a * (n + 1) + j) none

def unitV : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => 0 :: unitV k

/-- The triple `i, j, k` is a base in some order. -/
def isFull (c : Cfg) (i j k : ℕ) : Bool := c.full.any fun t =>
  (Nat.beq t.1 i && ((Nat.beq t.2.1 j && Nat.beq t.2.2 k) || (Nat.beq t.2.1 k && Nat.beq t.2.2 j))) ||
  ((Nat.beq t.2.1 i && ((Nat.beq t.1 j && Nat.beq t.2.2 k) || (Nat.beq t.1 k && Nat.beq t.2.2 j))) ||
  (Nat.beq t.2.2 i && ((Nat.beq t.1 j && Nat.beq t.2.1 k) || (Nat.beq t.1 k && Nat.beq t.2.1 j))))

def isPair (c : Cfg) (a i j : ℕ) : Bool := c.pair.any fun t =>
  Nat.beq t.1 a && ((Nat.beq t.2.1 i && Nat.beq t.2.2 j) || (Nat.beq t.2.1 j && Nat.beq t.2.2 i))

/-- All right angles between the rays: inside the bases and pairs first, then the others. -/
def Cfg.rights (c : Cfg) (ord : List (ℕ × ℕ)) : Bool := ord.all fun e =>
  c.full.any (fun t => (Nat.beq t.1 e.1 && Nat.beq t.2.1 e.2) || ((Nat.beq t.1 e.1 && Nat.beq t.2.2 e.2) || (Nat.beq t.2.1 e.1 && Nat.beq t.2.2 e.2))) ||
    (c.pair.any (fun t => Nat.beq t.2.1 e.1 && Nat.beq t.2.2 e.2) || c.edge.any fun t => Nat.beq t.1 e.1 && Nat.beq t.2 e.2)

def putR : ℕ → List ℤ → Rows → Rows
  | 0, r, [] => [some r]
  | 0, r, _ :: R => some r :: R
  | i + 1, r, [] => none :: putR i r []
  | i + 1, r, x :: R => x :: putR i r R

/-- One step; the free vectors `fr` are listed as pairs (test vector, ray). -/
def stepR (c : Cfg) (E : List (ℕ × ℕ)) (fr : List (ℕ × ℕ)) (R : Rows) : Step → Rows
  | .free a j k => bif (fr.getD k (99, 99)).1 == a && (fr.getD k (99, 99)).2 == j && Nat.blt k fr.length && Nat.ble j c.n then putR (a * (c.n + 1) + j) (unitV k) R else R
  | .zero a j => bif Nat.blt a 2 && Nat.blt j c.n && c.zero.any (fun t => Nat.beq t.1 a && Nat.beq t.2 j) then putR (a * (c.n + 1) + j) [] R else R
  | .full a j i k => bif Nat.blt a 3 && Nat.blt j c.n && Nat.blt i c.n && Nat.blt k c.n && isFull c j i k then
      match R.at c.n a c.n, R.at c.n a i, R.at c.n a k with
      | some v, some x, some y => putR (a * (c.n + 1) + j) (ax (-1) x (ax (-1) y v)) R
      | _, _, _ => R
      else R
  | .pair a j i => bif Nat.blt a 2 && Nat.blt j c.n && Nat.blt i c.n && isPair c a j i then
      match R.at c.n a c.n, R.at c.n a i with
      | some v, some x => putR (a * (c.n + 1) + j) (ax (-1) x v) R
      | _, _ => R
      else R
  | .two => bif Nat.blt 0 c.n then match R.at c.n 0 0 with | some v => putR (2 * (c.n + 1) + c.n) v R | none => R else R
  | .own => bif Nat.blt 0 c.n then match R.at c.n 2 c.n with | some v => putR (2 * (c.n + 1)) v R | none => R else R
  | .rgt j => bif Nat.blt j c.n && (E.any (fun e => (Nat.beq e.1 0 && Nat.beq e.2 j) || (Nat.beq e.2 0 && Nat.beq e.1 j))) then
      putR (2 * (c.n + 1) + j) [] R else R

/-! ### Soundness of the steps -/

section steps
variable {c : Cfg} {z u : ℕ → E}

/-- The free vectors. -/
noncomputable def frv (n : ℕ) (z u : ℕ → E) (fr : List (ℕ × ℕ)) (k : ℕ) : E := unk n z u (fr.getD k (99, 99)).1 (fr.getD k (99, 99)).2

def RowsOK (n : ℕ) (z u : ℕ → E) (f : ℕ → E) (R : Rows) : Prop := ∀ a j r, j ≤ n → R.at n a j = some r → lin f r 0 = unk n z u a j

theorem putR_getD (i k : ℕ) (r : List ℤ) (R : Rows) : (putR i r R).getD k none = if k = i then some r else R.getD k none := by
  induction i generalizing k R with
  | zero => cases R <;> cases k <;> simp [putR]
  | succ i ih =>
    cases R with
    | nil => cases k with
      | zero => simp [putR]
      | succ k => simp only [putR, List.getD_cons_succ, ih]; simp
    | cons x R => cases k with
      | zero => simp [putR]
      | succ k => simp only [putR, List.getD_cons_succ, ih]; simp

theorem index_inj {n a j a' j' : ℕ} (h : j ≤ n) (h' : j' ≤ n) (e : a * (n + 1) + j = a' * (n + 1) + j') : a = a' ∧ j = j' := by
  have e1 : (a * (n + 1) + j) / (n + 1) = a := by
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have e2 : (a' * (n + 1) + j') / (n + 1) = a' := by
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have : a = a' := by rw [← e1, ← e2, e]
  subst this
  exact ⟨rfl, by omega⟩

theorem RowsOK.put {n : ℕ} {f : ℕ → E} {R : Rows} (h : RowsOK n z u f R) {a j : ℕ} {r : List ℤ} (hj : j ≤ n)
    (hr : lin f r 0 = unk n z u a j) : RowsOK n z u f (putR (a * (n + 1) + j) r R) := by
  intro a' j' r' hj' e
  rw [Rows.at, putR_getD] at e
  split_ifs at e with h1
  · obtain ⟨rfl, rfl⟩ := index_inj hj' hj h1
    rw [← Option.some.inj e]; exact hr
  · exact h a' j' r' hj' e

theorem lin_unitV (f : ℕ → E) (k n : ℕ) : lin f (unitV k) n = f (n + k) := by
  induction k generalizing n with
  | zero => simp [unitV, lin]
  | succ k ih => rw [unitV, lin, ih]; simp; congr 1; omega

theorem isFull_sound (h : Sat c z u) {i j k : ℕ} (hf : isFull c i j k = true) : Base (z i) (z j) (z k) := by
  simp only [isFull, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hf
  obtain ⟨t, ht, hf⟩ := hf
  have B := h.full t ht
  have s1 : ∀ {a b c : E}, Base a b c → Base a c b := fun B => ⟨B.a1, B.c1, B.b1, B.ac, B.ab, by rw [real_inner_comm]; exact B.bc⟩
  have s2 : ∀ {a b c : E}, Base a b c → Base b a c := fun B => ⟨B.b1, B.a1, B.c1, by rw [real_inner_comm]; exact B.ab, B.bc, B.ac⟩
  rcases hf with ⟨e1, ⟨e2, e3⟩ | ⟨e2, e3⟩⟩ | ⟨e1, ⟨e2, e3⟩ | ⟨e2, e3⟩⟩ | ⟨e1, ⟨e2, e3⟩ | ⟨e2, e3⟩⟩ <;> rw [e1, e2, e3] at B
  · exact B
  · exact s1 B
  · exact s2 B
  · exact s1 (s2 B)
  · exact s2 (s1 B)
  · exact s1 (s2 (s1 B))

theorem isPair_sound (h : Sat c z u) {a i j : ℕ} (hf : isPair c a i j = true) : ∃ w, Base (z i) (z j) w ∧ ⟪u a, w⟫_ℝ = 0 := by
  simp only [isPair, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hf
  obtain ⟨t, ht, e0, hf⟩ := hf
  obtain ⟨w, B, hw⟩ := h.pair t ht
  rw [e0] at hw
  rcases hf with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at B
  · exact ⟨w, B, hw⟩
  · exact ⟨w, ⟨B.b1, B.a1, B.c1, by rw [real_inner_comm]; exact B.ab, B.bc, B.ac⟩, hw⟩

theorem rights_sound (h : Sat c z u) {O : List (ℕ × ℕ)} (hf : c.rights O = true) : ∀ e ∈ O, ⟪z e.1, z e.2⟫_ℝ = 0 := by
  intro e he
  rw [Cfg.rights, List.all_eq_true] at hf
  have := hf e he
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at this
  rcases this with ⟨t, ht, ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ | ⟨t, ht, e1, e2⟩ | ⟨t, ht, e1, e2⟩ <;> rw [← e1, ← e2]
  · exact (h.full t ht).ab
  · exact (h.full t ht).ac
  · exact (h.full t ht).bc
  · obtain ⟨w, B, -⟩ := h.pair t ht; exact B.ab
  · exact h.edge t ht

theorem expand' {a b w : E} (B : Base a b w) (v : E) : v = ⟪v, a⟫_ℝ • a + ⟪v, b⟫_ℝ • b + ⟪v, w⟫_ℝ • w :=
  SevenApart.expand B.a1 B.b1 B.c1 B.ab B.ac B.bc v

theorem stepR_ok (h : Sat c z u) {O fr : List (ℕ × ℕ)} (hO : ∀ e ∈ O, ⟪z e.1, z e.2⟫_ℝ = 0) {R : Rows}
    (hR : RowsOK c.n z u (frv c.n z u fr) R) (s : Step) : RowsOK c.n z u (frv c.n z u fr) (stepR c O fr R s) := by
  have ite' : ∀ {b : Bool} {R' : Rows}, (b = true → RowsOK c.n z u (frv c.n z u fr) R') →
      RowsOK c.n z u (frv c.n z u fr) (bif b then R' else R) := fun {b R'} h => by
    cases b
    · exact hR
    · exact h rfl
  have lt : ∀ {a b : ℕ}, Nat.blt a b = true → a < b := fun h => Eq.mp Nat.blt_eq h
  have nq : ∀ a {j}, j < c.n → unk c.n z u a j = ⟪tv z u a, z j⟫_ℝ • z j := fun a j hj => by unfold unk; rw [ite_eq_right (by omega)]
  have np : ∀ a, unk c.n z u a c.n = tv z u a := fun a => by unfold unk; rw [ite_eq_left rfl]
  have t2 : ∀ {a}, a < 2 → tv z u a = u a := fun h => by unfold tv; rw [ite_eq_right (by omega)]
  cases s with
  | free a j k =>
    refine ite' fun hb => ?_
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    refine hR.put (Nat.le_of_ble_eq_true hb.2) ?_
    rw [lin_unitV, zero_add, frv, hb.1.1.1, hb.1.1.2]
  | zero a j =>
    refine ite' fun hb => ?_
    simp only [Bool.and_eq_true, List.any_eq_true, Nat.beq_eq] at hb
    obtain ⟨⟨h1, h2⟩, t, ht, e1, e2⟩ := hb
    have := h.zero t ht
    rw [e1, e2] at this
    refine hR.put (lt h2).le ?_
    rw [nq a (lt h2), t2 (lt h1), this, zero_smul]; rfl
  | full a j i k =>
    refine ite' fun hb => ?_
    simp only [Bool.and_eq_true] at hb
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hb
    split
    · rename_i v x y ev ex ey
      refine hR.put (lt h2).le ?_
      rw [lin_ax, lin_ax, hR a _ _ le_rfl ev, hR a _ _ (lt h3).le ex, hR a _ _ (lt h4).le ey, np, nq a (lt h2), nq a (lt h3), nq a (lt h4)]
      have := expand' (isFull_sound h h5) (tv z u a)
      push_cast
      nth_rw 1 [this]; module
    · exact hR
  | pair a j i =>
    refine ite' fun hb => ?_
    simp only [Bool.and_eq_true] at hb
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h5⟩ := hb
    split
    · rename_i v x ev ex
      refine hR.put (lt h2).le ?_
      rw [lin_ax, hR a _ _ le_rfl ev, hR a _ _ (lt h3).le ex, np, nq a (lt h2), nq a (lt h3), t2 (lt h1)]
      obtain ⟨w, B, hw⟩ := isPair_sound h h5
      have := expand' B (u a)
      rw [hw] at this
      push_cast
      nth_rw 1 [this]; module
    · exact hR
  | two =>
    refine ite' fun hb => ?_
    split
    · rename_i v ev
      refine hR.put le_rfl ?_
      rw [hR 0 0 _ (by omega) ev, np, nq 0 (lt hb), t2 (by norm_num)]
      simp [tv]
    · exact hR
  | own =>
    refine ite' fun hb => ?_
    split
    · rename_i v ev
      refine hR.put (j := 0) (by omega) ?_
      rw [hR 2 _ _ le_rfl ev, np, nq 2 (lt hb)]
      simp only [tv, ite_true, real_inner_smul_left, one_of (h.unit 0 (lt hb)), mul_one]
    · exact hR
  | rgt j =>
    refine ite' fun hb => ?_
    simp only [Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true, Nat.beq_eq] at hb
    obtain ⟨h1, e, he, h2⟩ := hb
    have o : ⟪z 0, z j⟫_ℝ = 0 := by
      have := hO e he
      rcases h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at this
      · exact this
      · rw [real_inner_comm]; exact this
    refine hR.put (lt h1).le ?_
    rw [nq 2 (lt h1)]
    simp only [tv, ite_true, real_inner_smul_left, o, mul_zero, zero_smul]; rfl

end steps

/-! ### The certificate -/

/-- `fr`: the free unknowns; `st`: the steps; `ord`: the right angles in the order of the coefficients; `W`: for each ordered pair of test
vectors the coefficients of `(Q a j - V a) · Q b j` and of `Q a i · Q b j`; `w`: the coefficient of `‖V 0‖² - ‖V 1‖²`.  Unit `10⁻⁹`. -/
structure Cert where
  fr : List (ℕ × ℕ)
  st : List Step
  ord : List (ℕ × ℕ)
  W : List (List ℤ × List ℤ)
  w : ℤ

def addJ (R : Rows) (n a b : ℕ) : ℕ → List ℤ → List (List ℤ) → List (List ℤ)
  | _, [], G => G
  | j, w :: l, G => match Nat.ble j n && !(w == 0), R.at n a j, R.at n a n, R.at n b j with
    | true, some r, some v, some s => addJ R n a b (j + 1) l (outr 1 (ax w r (ax (-w) v [])) s G)
    | _, _, _, _ => addJ R n a b (j + 1) l G

def addE (R : Rows) (n a b : ℕ) : List (ℕ × ℕ) → List ℤ → List (List ℤ) → List (List ℤ)
  | e :: O, w :: l, G => match Nat.blt e.1 n && Nat.blt e.2 n && !(w == 0), R.at n a e.1, R.at n b e.2 with
    | true, some r, some s => addE R n a b O l (outr w r s G)
    | _, _, _ => addE R n a b O l G
  | _, _, G => G

def addW (R : Rows) (n : ℕ) (O : List (ℕ × ℕ)) : List (ℕ × ℕ) → List (List ℤ × List ℤ) → List (List ℤ) → List (List ℤ)
  | t :: P, w :: W, G => addW R n O P W (addE R n t.1 t.2 O w.2 (addJ R n t.1 t.2 0 w.1 G))
  | _, _, G => G

def pairs2 : List (ℕ × ℕ) := [(0, 0), (0, 1), (1, 0), (1, 1)]
def pairs3 : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]

def finR (B w : ℤ) (x y : List ℤ) (G : List (List ℤ)) : Bool :=
  let H := outr (B + w) x x (outr (B - w) y y (outr (-2000000000) x y G))
  Nat.ble x.length H.length && psdB H.length 1 (sym H.length H)

/-- The certificate is valid for the bound `B / 10⁹`. -/
def Cert.okR (R : Rows) (c : Cfg) (C : Cert) (B : ℤ) : Bool :=
  match R.at c.n 0 c.n, R.at c.n 1 c.n with
  | some x, some y => finR B C.w x y (addW R c.n C.ord (bif Nat.beq C.W.length 4 then pairs2 else pairs3) C.W [])
  | _, _ => false

def Cert.ok (c : Cfg) (C : Cert) (B : ℤ) : Bool := c.rights C.ord && C.okR (C.st.foldl (stepR c C.ord C.fr) []) c B

section cert
variable {c : Cfg} {z u : ℕ → E} {f : ℕ → E} {R : Rows}

theorem unk_J (h : Sat c z u) {j : ℕ} (hj : j ≤ c.n) (a b : ℕ) : ⟪unk c.n z u a j - unk c.n z u a c.n, unk c.n z u b j⟫_ℝ = 0 := by
  unfold unk
  rw [ite_eq_left rfl]
  split_ifs with h1
  · simp
  · rw [inner_sub_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left, one_of (h.unit j (by omega))]; ring

theorem unk_E {i j : ℕ} (h : ⟪z i, z j⟫_ℝ = 0) (hi : i < c.n) (hj : j < c.n) (a b : ℕ) : ⟪unk c.n z u a i, unk c.n z u b j⟫_ℝ = 0 := by
  unfold unk
  rw [ite_eq_right (by omega), ite_eq_right (by omega), real_inner_smul_left, real_inner_smul_right, h]; ring

theorem val_addJ (h : Sat c z u) (hR : RowsOK c.n z u f R) (a b : ℕ) (l : List ℤ) (j : ℕ) (G : List (List ℤ)) :
    val f (addJ R c.n a b j l G) 0 0 = val f G 0 0 := by
  induction l generalizing j G with
  | nil => rfl
  | cons w l ih =>
    rw [addJ]
    split
    · rename_i r v s hb er ev es
      rw [Bool.and_eq_true] at hb
      have hj := Nat.le_of_ble_eq_true hb.1
      rw [ih, val_outr, lin_ax, lin_ax, hR a j r hj er, hR a _ v le_rfl ev, hR b j s hj es]
      have := unk_J h hj a b
      rw [inner_sub_left] at this
      simp only [lin, inner_add_left, real_inner_smul_left, inner_zero_left]
      push_cast
      linear_combination (w : ℝ) * this
    · exact ih _ _

theorem val_addE (hR : RowsOK c.n z u f R) (a b : ℕ) (O : List (ℕ × ℕ)) (hO : ∀ e ∈ O, ⟪z e.1, z e.2⟫_ℝ = 0) (l : List ℤ)
    (G : List (List ℤ)) : val f (addE R c.n a b O l G) 0 0 = val f G 0 0 := by
  induction O generalizing l G with
  | nil => rfl
  | cons e O ih =>
    have ih := ih fun e he => hO e (List.mem_cons_of_mem _ he)
    cases l with
    | nil => rfl
    | cons w l =>
      rw [addE]
      split
      · rename_i r s hb er es
        simp only [Bool.and_eq_true] at hb
        have hi : e.1 < c.n := Eq.mp Nat.blt_eq hb.1.1
        have hj : e.2 < c.n := Eq.mp Nat.blt_eq hb.1.2
        rw [ih, val_outr, hR a _ r hi.le er, hR b _ s hj.le es, unk_E (hO e (by simp)) hi hj]; ring
      · exact ih _ _

theorem val_addW (h : Sat c z u) (hR : RowsOK c.n z u f R) (O : List (ℕ × ℕ)) (hO : ∀ e ∈ O, ⟪z e.1, z e.2⟫_ℝ = 0) (P : List (ℕ × ℕ))
    (W : List (List ℤ × List ℤ)) (G : List (List ℤ)) : val f (addW R c.n O P W G) 0 0 = val f G 0 0 := by
  induction P generalizing W G with
  | nil => rfl
  | cons t P ih =>
    cases W with
    | nil => rfl
    | cons w W => rw [addW, ih, val_addE hR _ _ _ hO, val_addJ h hR]

/-- **A valid certificate gives `x·y < B / 10⁹`.** -/
theorem Cert.sound (h : Sat c z u) {C : Cert} {B : ℤ} (hC : C.ok c B = true) : ⟪u 0, u 1⟫_ℝ < B / 1000000000 := by
  rw [Cert.ok, Bool.and_eq_true] at hC
  have hO := rights_sound h hC.1
  have hR : RowsOK c.n z u (frv c.n z u C.fr) (C.st.foldl (stepR c C.ord C.fr) []) := by
    have : ∀ (st : List Step) (R : Rows), RowsOK c.n z u (frv c.n z u C.fr) R →
        RowsOK c.n z u (frv c.n z u C.fr) (st.foldl (stepR c C.ord C.fr) R) := by
      intro st
      induction st with
      | nil => exact fun R h => h
      | cons s st ih => exact fun R hR => ih _ (stepR_ok h hO hR s)
    exact this _ _ fun a j r _ e => by simp [Rows.at] at e
  have hC := hC.2
  unfold Cert.okR at hC
  split at hC
  · rename_i x y ex ey
    have lx := hR 0 _ x le_rfl ex
    have ly := hR 1 _ y le_rfl ey
    simp only [unk, ite_true, tv, show ¬(0 : ℕ) = 2 by omega, show ¬(1 : ℕ) = 2 by omega, ite_false] at lx ly
    simp only [finR, Bool.and_eq_true] at hC
    set f := frv c.n z u C.fr
    set G := addW (C.st.foldl (stepR c C.ord C.fr) []) c.n C.ord (bif Nat.beq C.W.length 4 then pairs2 else pairs3) C.W []
    set H := outr (B + C.w) x x (outr (B - C.w) y y (outr (-2000000000) x y G)) with hH
    have vH : val f H 0 0 = 2 * B - 2000000000 * ⟪u 0, u 1⟫_ℝ := by
      rw [hH, val_outr, val_outr, val_outr, val_addW h hR _ hO, lx, ly, one_of h.u0, one_of h.u1]
      simp only [val]; push_cast; ring
    have ps := psdB_sound f _ 1 one_pos _ hC.2 0
    rw [form_sym f _ _ le_rfl, vH] at ps
    have ne : (2 : ℝ) * B - 2000000000 * ⟪u 0, u 1⟫_ℝ ≠ 0 := fun h0 => by
      have z0 := ps.2 (by rw [h0, mul_zero])
      have sl : ∀ (k : ℕ) (G : List (List ℤ)), G.length ≤ k → (sym k G).length = G.length := by
        intro k
        induction k with
        | zero => intro G hG; cases G with
          | nil => rfl
          | cons g G => simp at hG
        | succ k ih => intro G hG; cases G with
          | nil => rfl
          | cons g G =>
            rw [List.length_cons] at hG
            simp only [sym, List.length_cons]; rw [ih _ (by rw [heads_length]; omega), heads_length]
      rw [sl _ _ le_rfl] at z0
      have lz : ∀ (r : List ℤ) (m : ℕ), (∀ i < r.length, f (m + i) = 0) → lin f r m = 0 := by
        intro r
        induction r with
        | nil => intro m _; rfl
        | cons a r ih =>
          intro m h
          rw [lin, ih (m + 1) (fun i hi => by have := h (i + 1) (by simp; omega); rwa [show m + (i + 1) = m + 1 + i by omega] at this)]
          have := h 0 (by simp)
          rw [add_zero] at this; rw [this]; simp
      have := lz x 0 fun i hi => z0 i (lt_of_lt_of_le hi (Nat.le_of_ble_eq_true hC.1))
      rw [lx] at this
      have n1 := h.u0
      rw [this, norm_zero] at n1
      norm_num at n1
    have : 0 < 2 * (2 * (B : ℝ) - 2000000000 * ⟪u 0, u 1⟫_ℝ) := lt_of_le_of_ne ps.1 fun h => ne (by linarith)
    rw [lt_div_iff₀ (by norm_num)]; linarith
  · exact absurd hC (by simp)

end cert

end TwoTerminals
