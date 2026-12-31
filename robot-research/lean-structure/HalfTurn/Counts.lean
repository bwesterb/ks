import HalfTurn.FiveRing
import HalfTurn.Tables

/-!
# The rings of five of two systems (math-model 060c, section 3), counted by the kernel

Conway-Kochen (31 rays, whole numbers) and Peres (33 rays, over `ℤ[√2]`).  A ring is counted once: its first ray has the
smallest number, and the second a smaller number than the last. -/

open scoped InnerProductSpace
open Real TriangleRules BowTies FrameRings

namespace HalfTurn

abbrev Z2 := ℤ × ℤ
abbrev Vec := Z2 × Z2 × Z2

/-- `a + b √2`. -/
noncomputable def toR (a : Z2) : ℝ := a.1 + a.2 * √2

def mul2 (a b : Z2) : Z2 := (a.1 * b.1 + 2 * (a.2 * b.2), a.1 * b.2 + a.2 * b.1)
def dot2 (u v : Vec) : Z2 :=
  let a := mul2 u.1 v.1
  let b := mul2 u.2.1 v.2.1
  let c := mul2 u.2.2 v.2.2
  (a.1 + b.1 + c.1, a.2 + b.2 + c.2)

/-- `a + b √2 > 0`. -/
def pos2 (a : Z2) : Bool :=
  (decide (0 ≤ a.1) && decide (0 ≤ a.2) && decide (a ≠ (0, 0))) || (decide (0 < a.1) && decide (2 * (a.2 * a.2) < a.1 * a.1)) ||
    (decide (0 < a.2) && decide (a.1 * a.1 < 2 * (a.2 * a.2)))

/-- `|u|² |v|² - 2 (u·v)²`: positive exactly if cos² < 1/2. -/
def rest (u v : Vec) : Z2 :=
  let d := dot2 u v
  let e := mul2 d d
  let f := mul2 (dot2 u u) (dot2 v v)
  (f.1 - 2 * e.1, f.2 - 2 * e.2)

/-- The ray in space. -/
noncomputable def toE (u : Vec) : E := !₂[toR u.1, toR u.2.1, toR u.2.2]

theorem toR_mul (a b : Z2) : toR (mul2 a b) = toR a * toR b := by
  have : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  unfold toR mul2; push_cast; linear_combination -(a.2 * b.2 : ℝ) * this

theorem inner_toE (u v : Vec) : ⟪toE u, toE v⟫_ℝ = toR (dot2 u v) := by
  have : ⟪toE u, toE v⟫_ℝ = toR u.1 * toR v.1 + toR u.2.1 * toR v.2.1 + toR u.2.2 * toR v.2.2 := by
    simp [toE, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  rw [this, ← toR_mul, ← toR_mul, ← toR_mul]
  simp only [toR, dot2]; push_cast; ring

theorem toR_zero {a : Z2} : toR a = 0 ↔ a = (0, 0) := by
  constructor
  · intro h
    unfold toR at h
    by_cases h2 : a.2 = 0
    · rw [h2] at h
      have : (a.1 : ℝ) = 0 := by simpa using h
      exact Prod.ext (by exact_mod_cast this) h2
    · exfalso
      have h3 : (a.2 : ℝ) ≠ 0 := by exact_mod_cast h2
      refine irrational_sqrt_two ⟨-(a.1 : ℚ) / a.2, ?_⟩
      push_cast
      rw [div_eq_iff h3]; linarith
  · rintro rfl; simp [toR]

theorem toR_pos {a : Z2} : 0 < toR a ↔ pos2 a = true := by
  have s2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have s0 : 0 < √2 := by positivity
  have imp : ∀ a : Z2, pos2 a = true → 0 < toR a := by
    intro a h
    simp only [pos2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    unfold toR
    rcases h with (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · have k1 : (0 : ℝ) ≤ a.1 := by exact_mod_cast h1
      have k2 : (0 : ℝ) ≤ a.2 := by exact_mod_cast h2
      refine lt_of_le_of_ne (by positivity) fun e => h3 (toR_zero.1 e.symm)
    · have k1 : (0 : ℝ) < a.1 := by exact_mod_cast h1
      have k2 : (2 : ℝ) * (a.2 * a.2) < a.1 * a.1 := by exact_mod_cast h2
      have : |a.2 * √2| < a.1 := abs_lt_of_sq_lt_sq (by rw [mul_pow, s2]; linarith) k1.le
      linarith [(abs_lt.1 this).1]
    · have k1 : (0 : ℝ) < a.2 := by exact_mod_cast h1
      have k2 : (a.1 * a.1 : ℝ) < 2 * (a.2 * a.2) := by exact_mod_cast h2
      have : |(a.1 : ℝ)| < a.2 * √2 := abs_lt_of_sq_lt_sq (by rw [mul_pow, s2]; linarith) (by positivity)
      linarith [(abs_lt.1 this).1]
  refine ⟨fun h => ?_, imp a⟩
  by_contra hn
  -- otherwise `a = 0` or `-a > 0`
  have : a = (0, 0) ∨ pos2 (-a.1, -a.2) = true := by
    by_cases h0 : a = (0, 0)
    · exact Or.inl h0
    · right
      have h0' : ¬(-a.1, -a.2) = ((0, 0) : Z2) := fun e => h0 (by
        have e1 := congrArg Prod.fst e
        have e2 := congrArg Prod.snd e
        simp only at e1 e2
        exact Prod.ext (by show a.1 = 0; omega) (by show a.2 = 0; omega))
      have irr : a.1 * a.1 ≠ 2 * (a.2 * a.2) := by
        intro e
        have e' : (a.1 * a.1 : ℝ) = 2 * (a.2 * a.2) := by exact_mod_cast e
        have : toR a * toR (a.1, -a.2) = 0 := by
          unfold toR; push_cast; linear_combination e' - (a.2 * a.2 : ℝ) * s2
        rcases mul_eq_zero.1 this with k | k
        · exact h0 (toR_zero.1 k)
        · have := toR_zero.1 k
          have e1 := congrArg Prod.fst this
          have e2 := congrArg Prod.snd this
          simp only at e1 e2
          exact h0 (Prod.ext e1 (by show a.2 = 0; omega))
      simp only [pos2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, h0, h0', ne_eq, not_false_eq_true, and_true,
        neg_mul_neg] at hn ⊢
      omega
  rcases this with h0 | h0
  · rw [toR_zero.2 h0] at h; exact lt_irrefl _ h
  · have := imp _ h0
    unfold toR at this h
    push_cast at this
    linarith

theorem rest_real (u v : Vec) : toR (rest u v) = ⟪toE u, toE u⟫_ℝ * ⟪toE v, toE v⟫_ℝ - 2 * ⟪toE u, toE v⟫_ℝ ^ 2 := by
  rw [inner_toE, inner_toE, inner_toE, pow_two, ← toR_mul, ← toR_mul]
  simp only [toR, rest]; push_cast; ring

/-! ### Rings of five in a list of rays -/

section
variable {n : ℕ}

/-- Bit `j` of entry `i`. -/
def bit (t : List ℕ) (i j : Fin n) : Bool := (t.getD i 0).testBit j

/-- All rings of five, each once. -/
def rings (t : List ℕ) (n : ℕ) : List (Fin n × Fin n × Fin n × Fin n × Fin n) :=
  (List.finRange n).flatMap fun a =>
    ((List.finRange n).filter fun b => bit t a b && decide (a < b)).flatMap fun b =>
      ((List.finRange n).filter fun c => bit t b c && decide (a < c)).flatMap fun c =>
        ((List.finRange n).filter fun d => bit t c d && (decide (a < d) && decide (b ≠ d))).flatMap fun d =>
          ((List.finRange n).filter fun e => bit t d e && (bit t e a && (decide (b < e) && decide (c ≠ e)))).map fun e =>
            (a, b, c, d, e)

theorem mem_rings {t : List ℕ} {a b c d e : Fin n} : (a, b, c, d, e) ∈ rings t n ↔
    (bit t a b ∧ a < b) ∧ (bit t b c ∧ a < c) ∧ (bit t c d ∧ a < d ∧ b ≠ d) ∧ bit t d e ∧ bit t e a ∧ b < e ∧ c ≠ e := by
  simp only [rings, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, List.mem_map, Bool.and_eq_true,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a', b', h1, c', h2, d', h3, e', h4, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨a, b, h1, c, h2, d, h3, e, h4, rfl, rfl, rfl, rfl, rfl⟩

/-- All five pairs of next-but-one rays have their bit in the table. -/
def allBits (t : List ℕ) (r : Fin n × Fin n × Fin n × Fin n × Fin n) : Bool :=
  bit t r.2.2.2.2 r.2.1 && (bit t r.1 r.2.2.1 && (bit t r.2.1 r.2.2.2.1 && (bit t r.2.2.1 r.2.2.2.2 && bit t r.2.2.2.1 r.1)))

/-- The tables are right, and no two rays are equal. -/
def tablesOK (R : Fin n → Vec) (p l m : List ℕ) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    (bit p i j == decide (dot2 (R i) (R j) = (0, 0))) && ((bit l i j == pos2 (rest (R i) (R j))) &&
      ((bit m i j == !pos2 (-(rest (R i) (R j)).1, -(rest (R i) (R j)).2)) &&
        ((i == j) || decide (mul2 (dot2 (R i) (R j)) (dot2 (R i) (R j)) ≠ mul2 (dot2 (R i) (R i)) (dot2 (R j) (R j))))))

variable {R : Fin n → Vec} {p l m : List ℕ}

theorem tables (h : tablesOK R p l m = true) (h0 : ∀ i, R i ≠ ((0, 0), (0, 0), (0, 0))) :
    (∀ i, toE (R i) ≠ 0) ∧ (∀ i j, bit p i j = true ↔ ⟪toE (R i), toE (R j)⟫_ℝ = 0) ∧
    (∀ i j, bit l i j = true ↔ cosSq (toE (R i)) (toE (R j)) < 1 / 2) ∧
    (∀ i j, bit m i j = true ↔ cosSq (toE (R i)) (toE (R j)) ≤ 1 / 2) ∧
    ∀ i j, i ≠ j → ¬∃ r : ℝ, toE (R j) = r • toE (R i) := by
  have nz : ∀ i, toE (R i) ≠ 0 := by
    intro i e
    have c := fun k => congrArg (fun z : E => z k) e
    refine h0 i (Prod.ext (toR_zero.1 ?_) (Prod.ext (toR_zero.1 ?_) (toR_zero.1 ?_)))
    · simpa [toE] using c 0
    · simpa [toE] using c 1
    · simpa [toE] using c 2
  simp only [tablesOK, List.all_eq_true, List.mem_finRange, true_imp_iff, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    decide_eq_true_eq] at h
  have half : ∀ i j, cosSq (toE (R i)) (toE (R j)) < 1 / 2 ↔ 0 < toR (rest (R i) (R j)) := fun i j => by
    have a := inner_self_pos (nz i)
    have b := inner_self_pos (nz j)
    unfold cosSq
    rw [rest_real, div_lt_iff₀ (mul_pos a b)]
    constructor <;> intro h <;> linarith
  have half' : ∀ i j, cosSq (toE (R i)) (toE (R j)) ≤ 1 / 2 ↔ ¬0 < toR (-(rest (R i) (R j)).1, -(rest (R i) (R j)).2) := fun i j => by
    have a := inner_self_pos (nz i)
    have b := inner_self_pos (nz j)
    have e : toR (-(rest (R i) (R j)).1, -(rest (R i) (R j)).2) = -toR (rest (R i) (R j)) := by
      simp only [toR]; push_cast; ring
    unfold cosSq
    rw [e, rest_real, div_le_iff₀ (mul_pos a b)]
    constructor <;> intro h <;> linarith
  refine ⟨nz, fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j hij => ?_⟩
  · rw [(h i j).1, decide_eq_true_eq, inner_toE, toR_zero]
  · rw [(h i j).2.1, half, toR_pos]
  · rw [(h i j).2.2.1, half', toR_pos]; simp
  · rintro ⟨r, hr⟩
    rcases (h i j).2.2.2 with e | e
    · exact hij e
    · apply e
      have k : toR (mul2 (dot2 (R i) (R j)) (dot2 (R i) (R j))) = toR (mul2 (dot2 (R i) (R i)) (dot2 (R j) (R j))) := by
        rw [toR_mul, toR_mul, ← inner_toE, ← inner_toE, ← inner_toE, hr, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_right]; ring
      have k2 : toR ((mul2 (dot2 (R i) (R j)) (dot2 (R i) (R j))).1 - (mul2 (dot2 (R i) (R i)) (dot2 (R j) (R j))).1,
          (mul2 (dot2 (R i) (R j)) (dot2 (R i) (R j))).2 - (mul2 (dot2 (R i) (R i)) (dot2 (R j) (R j))).2) = 0 := by
        unfold toR at k ⊢; push_cast; linarith
      have k3 := toR_zero.1 k2
      have e1 := congrArg Prod.fst k3
      have e2 := congrArg Prod.snd k3
      simp only at e1 e2
      exact Prod.ext (by omega) (by omega)

/-- The rings of five of the rays `R`, each once, with a condition on the five squared cosines. -/
def ringSet (R : Fin n → Vec) (P : ℝ → Prop) : Set (Fin 5 → Fin n) :=
  {r | (∀ i, r 0 ≤ r i) ∧ r 1 < r 4 ∧ Ring5 (fun i => toE (R (r i))) ∧ ∀ i, P (csq (fun i => toE (R (r i))) i)}

/-- The list holds exactly these rings. -/
theorem ringSet_ncard (h : tablesOK R p l m = true) (h0 : ∀ i, R i ≠ ((0, 0), (0, 0), (0, 0))) (hn : (rings p n).Nodup)
    {P : ℝ → Prop} {f : Fin n × Fin n × Fin n × Fin n × Fin n → Bool}
    (hf : ∀ r : Fin 5 → Fin n, f (r 0, r 1, r 2, r 3, r 4) = true ↔ ∀ i, P (csq (fun i => toE (R (r i))) i)) :
    (ringSet R P).ncard = ((rings p n).filter f).length := by
  obtain ⟨nz, t1, -, -, np⟩ := tables h h0
  have e : ringSet R P = (fun r : Fin n × Fin n × Fin n × Fin n × Fin n => ![r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2]) ''
      (((rings p n).filter f).toFinset : Set _) := by
    ext r
    simp only [Set.mem_image, List.coe_toFinset, Set.mem_ofPred_eq, List.mem_filter]
    have eta : ![r 0, r 1, r 2, r 3, r 4] = r := by funext i; fin_cases i <;> rfl
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have ne : ∀ i, r (i + 2) ≠ r i := fun i e => h3.apart i ⟨1, by show toE (R (r (i + 2))) = (1 : ℝ) • toE (R (r i)); rw [e, one_smul]⟩
      have ne1 : ∀ i, r i ≠ r (i + 1) := fun i e => by
        have : ⟪toE (R (r i)), toE (R (r (i + 1)))⟫_ℝ = 0 := h3.orth i
        rw [← e] at this
        exact nz _ (inner_self_eq_zero.1 this)
      refine ⟨(r 0, r 1, r 2, r 3, r 4), ⟨mem_rings.2 ⟨⟨(t1 _ _).2 (h3.orth 0), lt_of_le_of_ne (h1 1) (ne1 0)⟩,
        ⟨(t1 _ _).2 (h3.orth 1), lt_of_le_of_ne (h1 2) (ne 0).symm⟩,
        ⟨(t1 _ _).2 (h3.orth 2), lt_of_le_of_ne (h1 3) (ne 3), (ne 1).symm⟩,
        (t1 _ _).2 (h3.orth 3), (t1 _ _).2 (h3.orth 4), h2, (ne 2).symm⟩, (hf r).2 h4⟩, eta⟩
    · rintro ⟨⟨a, b, c, d, e⟩, ⟨h1, h2⟩, rfl⟩
      obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2, c3⟩, d1, e1, e2, e3⟩ := mem_rings.1 h1
      refine ⟨fun i => ?_, e2, ⟨fun i => nz _, fun i => ?_, fun i => ?_⟩, (hf ![a, b, c, d, e]).1 h2⟩
      · fin_cases i
        exacts [le_rfl, a2.le, b2.le, c2.le, (a2.trans e2).le]
      · fin_cases i
        exacts [(t1 _ _).1 a1, (t1 _ _).1 b1, (t1 _ _).1 c1, (t1 _ _).1 d1, (t1 _ _).1 e1]
      · fin_cases i
        exacts [np _ _ b2.ne, np _ _ c3, np _ _ e3, np _ _ c2.ne', np _ _ e2.ne']
  rw [e, Set.ncard_image_of_injective _ fun r s h => ?_, Set.ncard_coe_finset, List.toFinset_card_of_nodup (hn.filter _)]
  have h := fun i => congrFun h i
  exact Prod.ext (h 0) (Prod.ext (h 1) (Prod.ext (h 2) (Prod.ext (h 3) (h 4))))

theorem allBits_iff {t : List ℕ} {P : ℝ → Prop} (ht : ∀ i j, bit t i j = true ↔ P (cosSq (toE (R i)) (toE (R j))))
    (r : Fin 5 → Fin n) : allBits t (r 0, r 1, r 2, r 3, r 4) = true ↔ ∀ i, P (csq (fun i => toE (R (r i))) i) := by
  simp only [allBits, Bool.and_eq_true, ht]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩ i
    fin_cases i <;> assumption
  · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4⟩

/-- **The three counts**: all rings, rings that cycle for every choice, rings that cycle for some choice. -/
theorem counts (h : tablesOK R p l m = true) (h0 : ∀ i, R i ≠ ((0, 0), (0, 0), (0, 0))) (hn : (rings p n).Nodup) :
    (ringSet R fun _ => True).ncard = (rings p n).length ∧
    (ringSet R (· < 1 / 2)).ncard = ((rings p n).filter (allBits l)).length ∧
    (ringSet R (· ≤ 1 / 2)).ncard = ((rings p n).filter (allBits m)).length := by
  obtain ⟨-, -, t2, t3, -⟩ := tables h h0
  refine ⟨?_, ringSet_ncard h h0 hn (allBits_iff (P := (· < 1 / 2)) t2),
    ringSet_ncard h h0 hn (allBits_iff (P := (· ≤ 1 / 2)) t3)⟩
  rw [ringSet_ncard h h0 hn (f := fun _ => true) (by simp)]; simp

end

def ck (i : Fin 31) : Vec := ckRays.getD i default
def peres (i : Fin 33) : Vec := peresRays.getD i default

/-- **Conway-Kochen, 31 rays**: 70 rings of five; 6 cycle the axes for every choice of shortest turns, and 18 for some
choice (6 forced and 12 possible in the table of the text). -/
theorem ck_counts : (ringSet ck fun _ => True).ncard = 70 ∧ (ringSet ck (· < 1 / 2)).ncard = 6 ∧
    (ringSet ck (· ≤ 1 / 2)).ncard = 18 := by
  obtain ⟨a, b, c⟩ := counts (R := ck) (p := ckPerp) (l := ckLess) (m := ckMost) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  rw [a, b, c]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Peres, 33 rays**: 72 rings of five; none cycles for every choice, 36 for some choice. -/
theorem peres_counts : (ringSet peres fun _ => True).ncard = 72 ∧ (ringSet peres (· < 1 / 2)).ncard = 0 ∧
    (ringSet peres (· ≤ 1 / 2)).ncard = 36 := by
  obtain ⟨a, b, c⟩ := counts (R := peres) (p := peresPerp) (l := peresLess) (m := peresMost) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [a, b, c]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### One choice for each tied link

The columns "relevant bits" and "cycling for every assignment" of the table.  Two frames with the common ray `v` that
differ by exactly 45 degrees have two shortest matchings.  A frame `{v, a, _}` is named by the least number of its rays other
than `v` (`least`); the matching `true` takes the least slot to the least slot.  These two theorems are computations with
these definitions, as in `pentagons.py`; they are not linked to `ShortChoice`. -/

/-- The least ray other than `v` in the frame of the right angle `v`, `a`. -/
def least {n : ℕ} (p : List ℕ) (v a : Fin n) : Fin n :=
  (((List.finRange n).filter fun w => bit p v w && bit p a w).head?).elim a (min a)

/-- The matching needed at the pivot `v` between the neighbours `a`, `b`, if the link is tied: `a` must not go to `b`. -/
def need {n : ℕ} (p l : List ℕ) (links : List (ℕ × ℕ × ℕ)) (a v b : Fin n) : List (ℕ × Bool) :=
  if bit l a b then [] else
    let x := least p v a
    let y := least p v b
    [(links.idxOf ((v : ℕ), ((min x y : Fin n) : ℕ), ((max x y : Fin n) : ℕ)), (a == x) == (b == y))]

/-- The needs of all rings that can cycle. -/
def terms (n : ℕ) (p l m : List ℕ) (links : List (ℕ × ℕ × ℕ)) : List (List (ℕ × Bool)) :=
  ((rings p n).filter (allBits m)).map fun r =>
    need p l links r.2.2.2.2 r.1 r.2.1 ++ need p l links r.1 r.2.1 r.2.2.1 ++ need p l links r.2.1 r.2.2.1 r.2.2.2.1 ++
      need p l links r.2.2.1 r.2.2.2.1 r.2.2.2.2 ++ need p l links r.2.2.2.1 r.2.2.2.2 r.1

/-- The number of rings that cycle for the assignment `s` (bit `k` is the matching of the link `k`). -/
def cycling (t : List (List (ℕ × Bool))) (s : ℕ) : ℕ := (t.filter fun r => r.all fun b => s.testBit b.1 == b.2).length

/-- Conway-Kochen: three tied links matter, no ring needs exactly one, and each of the 8 assignments cycles 9 rings. -/
theorem ck_assignments : terms 31 ckPerp ckLess ckMost ckLinks = ckTerms ∧ ckLinks.length = 3 ∧
    (∀ t ∈ ckTerms, t.length = 0 ∨ t.length = 2) ∧ ∀ s < 8, cycling ckTerms s = 9 := by decide +kernel

/-- Peres: nine tied links matter, every ring that can cycle needs two, and each of the 512 assignments cycles 9 rings. -/
theorem peres_assignments : terms 33 peresPerp peresLess peresMost peresLinks = peresTerms ∧ peresLinks.length = 9 ∧
    (∀ t ∈ peresTerms, t.length = 2) ∧ ∀ s < 512, cycling peresTerms s = 9 := by decide +kernel

end HalfTurn
