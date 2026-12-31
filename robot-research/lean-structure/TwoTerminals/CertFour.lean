import TwoTerminals.Table
import SevenApart.Cert

/-!
# The certificates for four bases (027f, "Four bases. Reduction to two cases")

`b 0`, `b 1`: the projections of `w = x + y` onto the planes at right angles to `x` and `y`; `b 2, …, b 10`: the projections of `w` onto the
nine rays that are ruled out, in the order of the list.  (The text divides `w` by its length.)
-/

open scoped InnerProductSpace
open TriangleRules
open SevenApart (Mat form put form_put psd psd_sound)

namespace TwoTerminals

/-- A certificate: number of the class, `T`, the coefficients of the identities 1, 2, 3, 4 of the text, in units of `10⁻⁸`. -/
structure C4 where
  c : ℕ
  T : ℤ
  A : List ℤ
  O : List ℤ
  B : List ℤ
  W : ℤ

/-- The place in the list of the ruled out ray number `n`. -/
def slot (n : ℕ) : ℕ := bif Nat.blt n 6 then 3 * (n / 2) + n % 2 else n + 3

/-- Adds `2w (‖b (n+2)‖² - b (n+2) · A)`, `A` the projection onto the plane of the cause `c`. -/
def resA (c n : ℕ) (w : ℤ) (M : Mat) : Mat :=
  put (n + 2) (n + 2) w (bif Nat.ble c 1 then put (n + 2) c (-w) M else put (n + 2) (2 * c - 2) (-w) (put (n + 2) (2 * c - 1) (-w) M))

def addA (L : ℕ) : ℕ → List ℤ → Mat → Mat
  | _, [], M => M
  | n, w :: l, M => resA (dig L (slot n)) n w (addA L (n + 1) l M)

def addO : List (ℕ × ℕ) → List ℤ → Mat → Mat
  | (i, j) :: P, w :: l, M => put i j w (addO P l M)
  | _, _, M => M

/-- Adds `2w (‖b i‖² - b i · V)`. -/
def addV : List ℕ → List ℤ → Mat → Mat
  | i :: P, w :: l, M => put i i w (put i 8 (-w) (put i 9 (-w) (put i 10 (-w) (addV P l M))))
  | _, _, M => M

def rights : List (ℕ × ℕ) := [(3, 2), (5, 4), (7, 6), (9, 8), (10, 8), (10, 9)]

def C4.mat (C : C4) : Mat :=
  put 0 0 (C.T + C.W) (put 1 1 (C.T - C.W) (put 8 8 (-200000000) (put 9 9 (-200000000) (put 10 10 (-200000000)
    (addA (cls C.c) 0 C.A (addO rights C.O (addV [2, 3, 4, 5, 6, 7, 0, 1] C.B [])))))))

def C4.ok (C : C4) : Bool :=
  decide (0 < C.T) && decide (9 * C.T < 4000000000) && Nat.ble C.A.length 9 && Nat.ble 4 C.c && Nat.blt C.c 20 && psd 11 C.mat

/-- The nine occurrences: what the certificates use. -/
structure Vecs (L : ℕ) (b : ℕ → E) : Prop where
  low : ∀ n < 9, dig L (slot n) ≤ 1 → ‖b (n + 2)‖ ^ 2 = ⟪b (n + 2), b (dig L (slot n))⟫_ℝ
  par : ∀ n < 9, 2 ≤ dig L (slot n) →
    ‖b (n + 2)‖ ^ 2 = ⟪b (n + 2), b (2 * dig L (slot n) - 2)⟫_ℝ + ⟪b (n + 2), b (2 * dig L (slot n) - 1)⟫_ℝ
  orth : ∀ q ∈ rights, ⟪b q.1, b q.2⟫_ℝ = 0
  res : ∀ i < 11, ‖b i‖ ^ 2 = ⟪b i, b 8⟫_ℝ + ⟪b i, b 9⟫_ℝ + ⟪b i, b 10⟫_ℝ

variable {L : ℕ} {b : ℕ → E}

theorem form_addA (h : Vecs L b) (M : Mat) (l : List ℤ) (n : ℕ) (hn : n + l.length ≤ 9) : form b (addA L n l M) 0 = form b M 0 := by
  induction l generalizing n with
  | nil => rfl
  | cons w l ih =>
    rw [List.length_cons] at hn
    rw [addA, resA, form_put, real_inner_self_eq_norm_sq]
    rcases Nat.lt_or_ge 1 (dig L (slot n)) with hc | hc
    · rw [Bool.eq_false_iff.2 (fun h => by have := Nat.le_of_ble_eq_true h; omega : Nat.ble (dig L (slot n)) 1 ≠ true), Bool.cond_false,
        form_put, form_put, ih (n + 1) (by omega), h.par n (by omega) hc]
      push_cast; ring
    · rw [Eq.mpr Nat.ble_eq hc, Bool.cond_true, form_put, ih (n + 1) (by omega), h.low n (by omega) hc]
      push_cast; ring

theorem form_addO (M : Mat) (P : List (ℕ × ℕ)) (hP : ∀ q ∈ P, ⟪b q.1, b q.2⟫_ℝ = 0) (l : List ℤ) : form b (addO P l M) 0 = form b M 0 := by
  induction P generalizing l with
  | nil => rfl
  | cons q P ih =>
    cases l with
    | nil => rfl
    | cons w l => rw [addO, form_put, ih (fun q hq => hP q (List.mem_cons_of_mem _ hq)), hP q (by simp)]; ring

theorem form_addV (h : Vecs L b) (M : Mat) (P : List ℕ) (hP : ∀ i ∈ P, i < 11) (l : List ℤ) : form b (addV P l M) 0 = form b M 0 := by
  induction P generalizing l with
  | nil => rfl
  | cons i P ih =>
    cases l with
    | nil => rfl
    | cons w l =>
      rw [addV, form_put, form_put, form_put, form_put, ih (fun q hq => hP q (List.mem_cons_of_mem _ hq)), real_inner_self_eq_norm_sq,
        h.res i (hP i (by simp))]
      push_cast; ring

/-- A valid certificate: `T (‖b 0‖² + ‖b 1‖²) ≥ 2 (‖b 8‖² + ‖b 9‖² + ‖b 10‖²)`. -/
theorem C4.sound {C : C4} (hC : C.ok = true) (h : Vecs (cls C.c) b) (h01 : ‖b 0‖ ^ 2 = ‖b 1‖ ^ 2) :
    2 * (‖b 8‖ ^ 2 + ‖b 9‖ ^ 2 + ‖b 10‖ ^ 2) ≤ (C.T : ℝ) / 100000000 * (‖b 0‖ ^ 2 + ‖b 1‖ ^ 2) := by
  simp only [C4.ok, Bool.and_eq_true, decide_eq_true_eq] at hC
  have h1 := psd_sound b _ _ hC.2 0
  rw [C4.mat, form_put, form_put, form_put, form_put, form_put, form_addA h _ _ _ (by have := Nat.le_of_ble_eq_true hC.1.1.1.2; omega),
    form_addO _ _ h.orth, form_addV h _ _ (by decide)] at h1
  simp only [real_inner_self_eq_norm_sq, h01, form] at h1
  push_cast at h1
  rw [h01]; linarith

/-! ### The vectors of a configuration -/

/-- `b 0`, `b 1` and the projections of `w` onto the rays that are ruled out. -/
noncomputable def bv (w : E) (z : ℕ → E) (u : ℕ → E) (i : ℕ) : E :=
  if i < 2 then w - ⟪w, u i⟫_ℝ • u i else ⟪w, z (slot (i - 2))⟫_ℝ • z (slot (i - 2))

theorem slot_lt {n : ℕ} (hn : n < 9) : slot n < 12 := by interval_cases n <;> decide

/-- The list has forced rays exactly where it should. -/
def shape (L : ℕ) : Bool := allN (fun n => Nat.blt (dig L (slot n)) 5 && Nat.ble (dig L (slot n)) (slot n / 3 + 1)) 9

theorem shape_ok : allN (fun c => Nat.blt c 4 || shape (cls c)) 20 = true := by decide +kernel

theorem vecs_of {z u : ℕ → E} (h : OK 4 L z u) (hs : shape L = true) (w : E) : Vecs L (bv w z u) := by
  have sh := allN_sound hs
  have un : ∀ n < 9, ‖z (slot n)‖ = 1 := fun n hn => h.unit _ (slot_lt hn)
  have bn : ∀ n, bv w z u (n + 2) = ⟪w, z (slot n)⟫_ℝ • z (slot n) := fun n => by unfold bv; rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  have sq : ∀ n < 9, ‖bv w z u (n + 2)‖ ^ 2 = ⟪w, z (slot n)⟫_ℝ ^ 2 := fun n hn => by
    rw [bn, norm_smul, un n hn, mul_one, Real.norm_eq_abs, sq_abs]
  have exp : ∀ j < 4, w = ⟪w, z (3 * j)⟫_ℝ • z (3 * j) + ⟪w, z (3 * j + 1)⟫_ℝ • z (3 * j + 1) + ⟪w, z (3 * j + 2)⟫_ℝ • z (3 * j + 2) := fun j hj =>
    let B := h.base j hj
    SevenApart.expand B.a1 B.b1 B.c1 B.ab B.ac B.bc w
  have e8 : bv w z u 8 + bv w z u 9 + bv w z u 10 = w := by
    rw [bn 6, bn 7, bn 8]; exact (exp 3 (by norm_num)).symm
  refine ⟨fun n hn hc => ?_, fun n hn hc => ?_, ?_, fun i hi => ?_⟩
  · have o := h.pole _ (slot_lt hn) (by omega)
    rw [sq n hn, bn]
    unfold bv
    rw [ite_eq_left (by omega), real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_comm w (z (slot n)),
      real_inner_comm (u _) (z (slot n)), o]
    ring
  · have k := sh n hn
    rw [Bool.and_eq_true] at k
    have k1 : dig L (slot n) < 5 := Eq.mp Nat.blt_eq k.1
    obtain ⟨-, o⟩ := h.link _ (slot_lt hn) hc (by omega)
    rw [sq n hn, ← inner_add_right, bn]
    obtain ⟨c, hc'⟩ : ∃ c, dig L (slot n) = c + 2 := ⟨dig L (slot n) - 2, by omega⟩
    rw [hc'] at o k1 ⊢
    have e := exp c (by omega)
    have c3 : c < 3 := by omega
    have s1 : slot (2 * c) = 3 * c := by clear hc' o k1 e; interval_cases c <;> rfl
    have s2 : slot (2 * c + 1) = 3 * c + 1 := by clear hc' o k1 e s1; interval_cases c <;> rfl
    rw [show 2 * (c + 2) - 2 = 2 * c + 2 by omega, show 2 * (c + 2) - 1 = 2 * c + 1 + 2 by omega, bn, bn, s1, s2]
    rw [show 3 * (c + 2) - 4 = 3 * c + 2 by omega] at o
    have e := eq_sub_of_add_eq e.symm
    rw [e, real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_comm w (z (slot n)),
      real_inner_comm (z (3 * c + 2)) (z (slot n)), o]
    ring
  · have r : ∀ i j, i < 9 → j < 9 → slot i / 3 = slot j / 3 → i ≠ j → ⟪bv w z u (i + 2), bv w z u (j + 2)⟫_ℝ = 0 := by
      intro i j hi hj h1 h2
      rw [bn, bn, real_inner_smul_left, real_inner_smul_right, h.lnk (slot_lt hi) (slot_lt hj) (by
        simp only [lnk, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true']
        refine Or.inl ⟨h1, Bool.eq_false_iff.2 fun h' => ?_⟩
        have h' := Eq.mp Nat.beq_eq h'
        clear e8 exp sq bn un sh
        interval_cases i <;> interval_cases j <;> first | exact h2 rfl | (revert h'; decide))]
      ring
    intro q hq
    simp only [rights, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact r 1 0 (by norm_num) (by norm_num) rfl (by norm_num)
    · exact r 3 2 (by norm_num) (by norm_num) rfl (by norm_num)
    · exact r 5 4 (by norm_num) (by norm_num) rfl (by norm_num)
    · exact r 7 6 (by norm_num) (by norm_num) rfl (by norm_num)
    · exact r 8 6 (by norm_num) (by norm_num) rfl (by norm_num)
    · exact r 8 7 (by norm_num) (by norm_num) rfl (by norm_num)
  · rw [← inner_add_right, ← inner_add_right, e8]
    rcases Nat.lt_or_ge i 2 with h2 | h2
    · have ui : ‖u i‖ = 1 := by interval_cases i; exacts [h.u0, h.u1]
      unfold bv
      rw [ite_eq_left h2, ← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, one_of ui, real_inner_comm w (u i)]
      ring
    · obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
      rw [sq n (by omega), bn, real_inner_smul_left, real_inner_comm w]; ring

/-- **A class with a certificate has `x·y < 11/20`.** -/
theorem C4.bound {C : C4} (hC : C.ok = true) {z u : ℕ → E} (h : OK 4 (cls C.c) z u) : ⟪u 0, u 1⟫_ℝ < 11 / 20 := by
  by_contra hp
  push Not at hp
  have hC' := hC
  simp only [C4.ok, Bool.and_eq_true, decide_eq_true_eq] at hC'
  have c1 : 4 ≤ C.c := Nat.le_of_ble_eq_true hC'.1.1.2
  have c2 : C.c < 20 := Eq.mp Nat.blt_eq hC'.1.2
  have sh := allN_sound shape_ok C.c c2
  rw [Bool.or_eq_true] at sh
  have sh := sh.resolve_left (fun h => by have : C.c < 4 := Eq.mp Nat.blt_eq h; omega)
  set p := ⟪u 0, u 1⟫_ℝ with hp'
  set w := u 0 + u 1 with hw
  have V := vecs_of h sh w
  have p' : ⟪u 1, u 0⟫_ℝ = p := real_inner_comm _ _
  have w0 : ⟪w, u 0⟫_ℝ = 1 + p := by rw [hw, inner_add_left, one_of h.u0, p']
  have w1 : ⟪w, u 1⟫_ℝ = 1 + p := by rw [hw, inner_add_left, one_of h.u1, ← hp']; ring
  have ww : ⟪w, w⟫_ℝ = 2 * (1 + p) := by nth_rw 2 [hw]; rw [inner_add_right, w0, w1]; ring
  have b0 : ‖bv w z u 0‖ ^ 2 = (1 + p) * (1 - p) := by
    unfold bv
    rw [ite_eq_left (by norm_num), ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, one_of h.u0, real_inner_comm w (u 0), w0, ww]
    ring
  have b1 : ‖bv w z u 1‖ ^ 2 = (1 + p) * (1 - p) := by
    unfold bv
    rw [ite_eq_left (by norm_num), ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, one_of h.u1, real_inner_comm w (u 1), w1, ww]
    ring
  have k := C4.sound hC V (b0.trans b1.symm)
  have s : ‖bv w z u 8‖ ^ 2 + ‖bv w z u 9‖ ^ 2 + ‖bv w z u 10‖ ^ 2 = ⟪w, w⟫_ℝ := by
    have B := h.base 3 (by norm_num)
    have := B.inner w w
    rw [this]
    have e : ∀ i, 8 ≤ i → ‖z (i + 1)‖ = 1 → ‖bv w z u i‖ ^ 2 = ⟪w, z (i + 1)⟫_ℝ * ⟪w, z (i + 1)⟫_ℝ := by
      intro i hi h1
      have : slot (i - 2) = i + 1 := by
        unfold slot
        rw [Bool.eq_false_iff.2 (fun h => by have : i - 2 < 6 := Eq.mp Nat.blt_eq h; omega : Nat.blt (i - 2) 6 ≠ true), Bool.cond_false]; omega
      unfold bv; rw [ite_eq_right (by omega), this, norm_smul, h1, mul_one, Real.norm_eq_abs, sq_abs]; ring
    rw [e 8 (by norm_num) B.a1, e 9 (by norm_num) B.b1, e 10 (by norm_num) B.c1]
  rw [s, ww, b0, b1] at k
  have T1 : (9 : ℝ) * C.T < 4000000000 := by exact_mod_cast hC'.1.1.1.1.2
  have T0 : (0 : ℝ) < C.T := by exact_mod_cast hC'.1.1.1.1.1
  have p1 : 0 < 1 + p := by linarith
  have : (1 + p) * 4 ≤ (1 + p) * ((C.T : ℝ) / 100000000 * (2 * (1 - p))) := by linarith
  have := le_of_mul_le_mul_left this p1
  nlinarith

end TwoTerminals
