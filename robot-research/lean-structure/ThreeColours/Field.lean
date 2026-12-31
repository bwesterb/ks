import ThreeColours.Four
import ThreeColours.Data4
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The four rows exist, and their squared cosines generate ℚ(√5), ℚ(√2), ℚ(u), ℚ(√5). -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares
open SevenAndThree (RealRays NoSquare)

namespace ThreeColours

/-! ### Exact arithmetic -/

/-- `a + b t + c t²`. -/
abbrev Q3 := ℚ × ℚ × ℚ

/-- `t²`, `t³`, `t⁴`. -/
abbrev Rule := Q3 × Q3 × Q3

noncomputable def evQ (t : ℝ) (a : Q3) : ℝ := a.1 + a.2.1 * t + a.2.2 * t ^ 2

def Rule.Holds (R : Rule) (t : ℝ) : Prop := t ^ 2 = evQ t R.1 ∧ t ^ 3 = evQ t R.2.1 ∧ t ^ 4 = evQ t R.2.2

def addQ (a b : Q3) : Q3 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def subQ (a b : Q3) : Q3 := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

def mulQ (R : Rule) (a b : Q3) : Q3 :=
  let c2 := a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1
  let c3 := a.2.1 * b.2.2 + a.2.2 * b.2.1
  let c4 := a.2.2 * b.2.2
  (a.1 * b.1 + c2 * R.1.1 + c3 * R.2.1.1 + c4 * R.2.2.1, a.1 * b.2.1 + a.2.1 * b.1 + c2 * R.1.2.1 + c3 * R.2.1.2.1 + c4 * R.2.2.2.1, c2 * R.1.2.2 + c3 * R.2.1.2.2 + c4 * R.2.2.2.2)

variable {t : ℝ} {R : Rule}

theorem evQ_add (a b : Q3) : evQ t (addQ a b) = evQ t a + evQ t b := by simp only [evQ, addQ]; push_cast; ring

theorem evQ_sub (a b : Q3) : evQ t (subQ a b) = evQ t a - evQ t b := by simp only [evQ, subQ]; push_cast; ring

theorem evQ_mul (h : R.Holds t) (a b : Q3) : evQ t (mulQ R a b) = evQ t a * evQ t b := by
  obtain ⟨h2, h3, h4⟩ := h
  simp only [evQ, mulQ] at *
  push_cast
  linear_combination (-(a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1 : ℝ)) * h2 - (a.2.1 * b.2.2 + a.2.2 * b.2.1 : ℝ) * h3 - (a.2.2 * b.2.2 : ℝ) * h4

def powQ (R : Rule) (a : Q3) : ℕ → Q3
  | 0 => (1, 0, 0)
  | n + 1 => mulQ R (powQ R a n) a

theorem evQ_pow (h : R.Holds t) (a : Q3) : ∀ n, evQ t (powQ R a n) = evQ t a ^ n
  | 0 => by simp [powQ, evQ]
  | n + 1 => by rw [powQ, evQ_mul h, evQ_pow h a n, pow_succ]

/-- The value of a polynomial. -/
def Pol.evQ (R : Rule) (X Y : Q3) : Pol → Q3
  | [] => (0, 0, 0)
  | m :: p => addQ (mulQ R (mulQ R ((m.1 : ℚ), 0, 0) (powQ R X m.2.1)) (powQ R Y m.2.2)) (Pol.evQ R X Y p)

theorem evQ_pol (h : R.Holds t) (X Y : Q3) : ∀ p : Pol, ThreeColours.evQ t (p.evQ R X Y) = p.ev (ThreeColours.evQ t X) (ThreeColours.evQ t Y)
  | [] => by simp [Pol.evQ, Pol.ev, ThreeColours.evQ]
  | m :: p => by
    rw [Pol.evQ, evQ_add, evQ_pol h X Y p, evQ_mul h, evQ_mul h, evQ_pow h, evQ_pow h]
    simp [Pol.ev, ThreeColours.evQ]

/-- A partner whose product with `a` is rational. -/
def partner (cubic : Bool) (R : Rule) (a : Q3) : Q3 :=
  if cubic then
    let b := mulQ R a (0, 1, 0)
    let c := mulQ R a (0, 0, 1)
    (b.2.1 * c.2.2 - c.2.1 * b.2.2, c.2.1 * a.2.2 - a.2.1 * c.2.2, a.2.1 * b.2.2 - b.2.1 * a.2.2)
  else (a.1 + R.1.2.1 * a.2.1, -a.2.1, 0)

/-- `a` is not zero. -/
def unitQ (cubic : Bool) (R : Rule) (a : Q3) : Bool := let w := mulQ R a (partner cubic R a); w.1 != 0 && w.2.1 == 0 && w.2.2 == 0

theorem unitQ_ne (h : R.Holds t) {cubic : Bool} {a : Q3} (ha : unitQ cubic R a = true) : evQ t a ≠ 0 := by
  intro h0
  have := evQ_mul h a (partner cubic R a)
  simp only [unitQ, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at ha
  rw [h0, zero_mul, evQ, ha.1.2, ha.2] at this
  apply ha.1.1
  simpa using this

/-! ### A row in the field -/

/-- The coordinate `j` of the ray `i`. -/
def valOf (v : List (List Q3)) (i : Fin 18) (j : ℕ) : Q3 := (v.getD i []).getD j (0, 0, 0)

def qdQ (R : Rule) (X Y : Q3) (v : List (List Q3)) (i j : Fin 18) : Q3 :=
  addQ (addQ (mulQ R (mulQ R X (valOf v i 0)) (valOf v j 0)) (mulQ R (mulQ R Y (valOf v i 1)) (valOf v j 1))) (mulQ R (valOf v i 2) (valOf v j 2))

def crQ (R : Rule) (v : List (List Q3)) (i j : Fin 18) (a b : ℕ) : Q3 := subQ (mulQ R (valOf v i a) (valOf v j b)) (mulQ R (valOf v i b) (valOf v j a))

/-- All checks for a row: the values, the right angles, the different lines. -/
def RowOk (cubic : Bool) (R : Rule) (X Y : Q3) (P : List (List Pol)) (v : List (List Q3)) (g : List ℕ) : Prop :=
  (∀ i : Fin 18, ∀ j < 3, ((P.getD i []).getD j []).evQ R X Y = valOf v i j) ∧ (∀ i j : Fin 18, i ≠ j → if adjb g i j then qdQ R X Y v i j = (0, 0, 0) else unitQ cubic R (qdQ R X Y v i j) = true) ∧
    (∀ i j : Fin 18, i ≠ j → unitQ cubic R (crQ R v i j 0 1) = true ∨ unitQ cubic R (crQ R v i j 0 2) = true ∨ unitQ cubic R (crQ R v i j 1 2) = true)

instance (cubic : Bool) (R : Rule) (X Y : Q3) (P : List (List Pol)) (v : List (List Q3)) (g : List ℕ) : Decidable (RowOk cubic R X Y P v g) := by unfold RowOk; infer_instance

theorem vec_inj {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {p q : Fin 3 → ℝ} (h : vec x y p = vec x y q) : p = q := by
  have h0 := congrArg (fun v : E => v 0) h
  have h1 := congrArg (fun v : E => v 1) h
  have h2 := congrArg (fun v : E => v 2) h
  simp [vec, (Real.sqrt_pos.2 hx).ne', (Real.sqrt_pos.2 hy).ne'] at h0 h1 h2
  funext i; fin_cases i <;> assumption

theorem RowOk.exists {cubic : Bool} {X Y : Q3} {P : List (List Pol)} {v : List (List Q3)} {g : List ℕ} (hr : RowOk cubic R X Y P v g) (h : R.Holds t) (hx : 0 < evQ t X) (hy : 0 < evQ t Y) :
    ∃ z : Fin 18 → E, RealRays z ∧ orthGraph z = maskGraph 18 g := by
  obtain ⟨h1, h2, h3⟩ := hr
  have c : ∀ (i : Fin 18) (j : Fin 3), at' P (evQ t X) (evQ t Y) i j = evQ t (valOf v i j) := fun i j => by rw [← h1 i j j.2, evQ_pol h]; rfl
  have hq : ∀ i j, qd (evQ t X) (evQ t Y) (at' P (evQ t X) (evQ t Y) i) (at' P (evQ t X) (evQ t Y) j) = evQ t (qdQ R X Y v i j) := fun i j => by
    simp only [qd, c, qdQ, evQ_add, evQ_mul h]; rfl
  have cross : ∀ i j : Fin 18, i ≠ j → ∀ r : ℝ, at' P (evQ t X) (evQ t Y) j ≠ r • at' P (evQ t X) (evQ t Y) i := fun i j hij r e => by
    have e' : ∀ k : Fin 3, evQ t (valOf v j k) = r * evQ t (valOf v i k) := fun k => by rw [← c, ← c, e]; rfl
    have k : ∀ a b : Fin 3, evQ t (crQ R v i j a b) = 0 := fun a b => by rw [crQ, evQ_sub, evQ_mul h, evQ_mul h, e', e']; ring
    rcases h3 i j hij with u | u | u
    · exact unitQ_ne h u (k 0 1)
    · exact unitQ_ne h u (k 0 2)
    · exact unitQ_ne h u (k 1 2)
  refine ⟨fun i => vec (evQ t X) (evQ t Y) (at' P (evQ t X) (evQ t Y) i), ⟨fun i e => ?_, fun i j hij r e => ?_⟩, ?_⟩
  · obtain ⟨j, hj⟩ : ∃ j : Fin 18, j ≠ i := exists_ne i
    exact cross j i hj 0 (vec_inj hx hy (by rw [zero_smul]; exact (show vec _ _ _ = 0 from e).trans (by ext i; fin_cases i <;> simp [vec])))
  · exact cross i j hij r (vec_inj hx hy (by rw [vec_smul]; exact e))
  · ext i j
    change (i ≠ j ∧ ⟪vec _ _ _, vec _ _ _⟫_ℝ = 0) ↔ (i ≠ j ∧ adjb g i j = true)
    refine and_congr_right fun hij => ?_
    rw [inner_vec hx hy, hq]
    have := h2 i j hij
    split_ifs at this with ha
    · simp [ha, this, evQ]
    · exact iff_of_false (unitQ_ne h this) ha

set_option maxRecDepth 100000 in
theorem ok6 : RowOk false ((1, -1, 0), (-1, 2, 0), (2, -3, 0)) (0, 1, 0) (0, 1, 0) pos6 val6 (row 6) := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok59 : RowOk false ((2, 0, 0), (0, 2, 0), (4, 0, 0)) (0, 1 / 2, 0) (1, 0, 0) pos59 val59 (row 59) := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok71 : RowOk true ((0, 0, 1), (1, 3 / 2, -1), (-1, -1 / 2, 5 / 2)) (-3 / 2, 1, 1) (0, 1, 0) pos71 val71 (row 71) := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok73 : RowOk false ((1, 1, 0), (1, 2, 0), (2, 3, 0)) (-1, 1, 0) (0, 1, 0) pos73 val73 (row 73) := by decide +kernel

theorem root71 : ∃ u : ℝ, 0 < u ∧ 2 * u ^ 3 + 2 * u ^ 2 - 3 * u - 2 = 0 := by
  have hc : ContinuousOn (fun u : ℝ => 2 * u ^ 3 + 2 * u ^ 2 - 3 * u - 2) (Set.Icc 1 2) := by fun_prop
  obtain ⟨u, hu, h⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hc (show (0 : ℝ) ∈ Set.Icc _ _ by constructor <;> norm_num)
  exact ⟨u, by linarith [hu.1], h⟩

theorem sqrt5 : √5 ^ 2 = 5 ∧ 1 < √5 := ⟨Real.sq_sqrt (by norm_num), by rw [Real.lt_sqrt (by norm_num)]; norm_num⟩

theorem four_exist : ∀ h ∈ four, ∃ z : Fin 18 → E, RealRays z ∧ orthGraph z = maskGraph 18 (row h) := by
  intro h hh
  simp only [four, List.mem_cons, List.not_mem_nil, or_false] at hh
  obtain ⟨s5, s5'⟩ := sqrt5
  rcases hh with rfl | rfl | rfl | rfl
  · refine ok6.exists (t := (√5 - 1) / 2) ⟨?_, ?_, ?_⟩ ?_ ?_ <;> simp only [evQ] <;> push_cast
    · linear_combination s5 / 4
    · linear_combination (√5 - 3) / 8 * s5
    · linear_combination (√5 ^ 2 - 4 * √5 + 11) / 16 * s5
    · linarith
    · linarith
  · have s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have p2 : 0 < √2 := by positivity
    refine ok59.exists (t := √2) ⟨?_, ?_, ?_⟩ ?_ ?_ <;> simp only [evQ] <;> push_cast
    · linear_combination s2
    · linear_combination √2 * s2
    · linear_combination (√2 ^ 2 + 2) * s2
    · linarith
    · norm_num
  · obtain ⟨u, hu, e⟩ := root71
    refine ok71.exists (t := u) ⟨?_, ?_, ?_⟩ ?_ ?_ <;> simp only [evQ] <;> push_cast
    · ring
    · linear_combination e / 2
    · linear_combination (u - 1) / 2 * e
    · have : u * (-3 / 2 + 1 * u + 1 * u ^ 2) = 1 := by linear_combination e / 2
      exact (pos_iff_pos_of_mul_pos (by rw [this]; norm_num)).1 hu
    · linarith
  · refine ok73.exists (t := (√5 + 1) / 2) ⟨?_, ?_, ?_⟩ ?_ ?_ <;> simp only [evQ] <;> push_cast
    · linear_combination s5 / 4
    · linear_combination (√5 + 3) / 8 * s5
    · linear_combination (√5 ^ 2 + 4 * √5 + 11) / 16 * s5
    · linarith
    · linarith

/-! ### Rigidity -/

theorem cubic_unique {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (eu : 2 * u ^ 3 + 2 * u ^ 2 - 3 * u - 2 = 0) (ev : 2 * v ^ 3 + 2 * v ^ 2 - 3 * v - 2 = 0) : u = v := by
  have h1 : 0 < 2 * u ^ 2 + 2 * u - 3 := by
    have : u * (2 * u ^ 2 + 2 * u - 3) = 2 := by linear_combination eu
    exact (pos_iff_pos_of_mul_pos (by rw [this]; norm_num)).1 hu
  have h2 : (2 * u ^ 2 + 2 * u - 3 + 2 * u * v + 2 * v ^ 2 + 2 * v) * (u - v) = 0 := by linear_combination eu - ev
  have := (mul_eq_zero.1 h2).resolve_left (by positivity)
  linarith

theorem param_unique {h : ℕ} {x y x' y' : ℝ} (p : Param h x y) (p' : Param h x' y') : x = x' ∧ y = y' := by
  obtain ⟨hx, hy, p⟩ := p
  obtain ⟨hx', hy', p'⟩ := p'
  split_ifs at p p' with h1 h2 h3
  · have : (y + y' + 1) * (y - y') = 0 := by linear_combination p.2 - p'.2
    have := (mul_eq_zero.1 this).resolve_left (by positivity)
    exact ⟨by rw [p.1, p'.1]; linarith, by linarith⟩
  · have : (x + x') * (x - x') = 0 := by linear_combination (p.2 - p'.2) / 2
    have := (mul_eq_zero.1 this).resolve_left (by positivity)
    exact ⟨by linarith, by rw [p.1, p'.1]⟩
  · obtain rfl := cubic_unique hy hy' (by linarith) (by linarith)
    exact ⟨mul_right_cancel₀ hy.ne' (p.1.trans p'.1.symm), rfl⟩
  · have a : 1 < y := by nlinarith
    have : (y + y' - 1) * (y - y') = 0 := by linear_combination p.2 - p'.2
    have := (mul_eq_zero.1 this).resolve_left (by linarith)
    obtain rfl : y = y' := by linarith
    exact ⟨mul_right_cancel₀ hy.ne' (p.1.trans p'.1.symm), rfl⟩

theorem four_rigid {h : ℕ} (hh : h ∈ four) {V W : Type} {x : V → E} {y : W → E} (hx : RealRays x) (hy : RealRays y) (e : maskGraph 18 (row h) ≃g orthGraph x) (f : maskGraph 18 (row h) ≃g orthGraph y) :
    IsCopy x y := by
  obtain ⟨a, b, U, p, H⟩ := known h hh V x hx e
  obtain ⟨a', b', U', p', H'⟩ := known h hh W y hy f
  obtain ⟨rfl, rfl⟩ := param_unique p p'
  refine ⟨f.toEquiv.symm.trans e.toEquiv, U'.symm.trans U, fun w => ?_⟩
  obtain ⟨i, rfl⟩ := f.surjective w
  obtain ⟨r, hr⟩ := H i
  obtain ⟨s, hs⟩ := H' i
  have s0 : s ≠ 0 := by rintro rfl; exact hy.1 (f i) (by rw [hs, zero_smul])
  refine ⟨r * s⁻¹, ?_⟩
  have e1 : (f.toEquiv.symm.trans e.toEquiv) (f i) = e i := congrArg e (f.symm_apply_apply i)
  rw [e1, hr, hs, map_smul, smul_smul, inv_mul_cancel_right₀ s0]
  simp

/-! ### The fields -/

theorem irreducible_cubic : Irreducible (2 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 - 3 * Polynomial.X - 2 : Polynomial ℚ) := by
  have hd : (2 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 - 3 * Polynomial.X - 2 : Polynomial ℚ).natDegree = 3 := by compute_degree!
  have h0 : (2 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 - 3 * Polynomial.X - 2 : Polynomial ℚ) ≠ 0 := fun h => by rw [h] at hd; simp at hd
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  refine Multiset.eq_zero_of_forall_notMem fun q hq => ?_
  have hr : 2 * q ^ 3 + 2 * q ^ 2 - 3 * q - 2 = 0 := by simpa [Polynomial.IsRoot] using (Polynomial.mem_roots h0).1 hq
  have hi : IsIntegral ℤ (2 * q) := ⟨Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 - 6 * Polynomial.X - 8, by monicity!, by simp; linear_combination 4 * hr⟩
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  have hk' : (k : ℚ) = 2 * q := by simpa using hk
  have e : k * (k ^ 2 + 2 * k - 6) = 8 := by
    have : (k : ℚ) * ((k : ℚ) ^ 2 + 2 * k - 6) = 8 := by rw [hk']; linear_combination 4 * hr
    exact_mod_cast this
  have dv : k ∣ 8 := ⟨_, e.symm⟩
  have b1 : k ≤ 8 := Int.le_of_dvd (by norm_num) dv
  have b2 : -8 ≤ k := by have := Int.le_of_dvd (by norm_num) (neg_dvd.2 dv); omega
  interval_cases k <;> omega

theorem Pol.ev_mem {K : IntermediateField ℚ ℝ} {x y : ℝ} (hx : x ∈ K) (hy : y ∈ K) (p : Pol) : p.ev x y ∈ K := by
  refine list_sum_mem fun a ha => ?_
  obtain ⟨m, _, rfl⟩ := List.mem_map.1 ha
  exact mul_mem (mul_mem (intCast_mem K _) (pow_mem hx _)) (pow_mem hy _)

theorem cosSq_on {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {U : E ≃ₗᵢ[ℝ] E} {u v : E} {p q : Fin 3 → ℝ} (hu : On U x y u p) (hv : On U x y v q) (u0 : u ≠ 0) (v0 : v ≠ 0) :
    cosSq u v = qd x y p q ^ 2 / (qd x y p p * qd x y q q) := by
  obtain ⟨r, rfl⟩ := hu
  obtain ⟨s, rfl⟩ := hv
  have r0 : r ≠ 0 := by rintro rfl; exact u0 (zero_smul _ _)
  have s0 : s ≠ 0 := by rintro rfl; exact v0 (zero_smul _ _)
  rw [cosSq, real_inner_smul_left, real_inner_smul_right, U.inner_map_map, inner_vec hx hy, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right, U.inner_map_map,
    inner_vec hx hy, real_inner_smul_left, real_inner_smul_right, U.inner_map_map, inner_vec hx hy]
  field_simp

/-- The seeds `a, b, r, s` of a row. -/
def seedOf (h : ℕ) : Fin 18 × Fin 18 × Fin 18 × Fin 18 := if h = 6 then (1, 2, 7, 9) else if h = 59 then (0, 1, 3, 6) else if h = 71 then (0, 1, 4, 5) else (0, 2, 3, 12)

theorem seed_pos : ∀ h ∈ four, ∀ x y : ℝ, at' (pos h) x y (seedOf h).1 = ![1, 0, 0] ∧ at' (pos h) x y (seedOf h).2.1 = ![0, 1, 0] ∧ at' (pos h) x y (seedOf h).2.2.1 = ![0, 1, 1] ∧ at' (pos h) x y (seedOf h).2.2.2 = ![1, 0, 1] := by
  intro h hh x y
  simp only [four, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp [at', pos, seedOf, pos6, pos59, pos71, pos73, Pol.ev]

theorem gen_mem {h : ℕ} (hh : h ∈ four) {x y u : ℝ} (p : Param h x y) (hu : 0 < u) (eu : 2 * u ^ 3 + 2 * u ^ 2 - 3 * u - 2 = 0) (K : IntermediateField ℚ ℝ) : generator u h ∈ K ↔ x ∈ K ∧ y ∈ K := by
  obtain ⟨s5, s5'⟩ := sqrt5
  have two : (2 : ℝ) ∈ K := ofNat_mem K 2
  obtain ⟨hx, hy, p⟩ := p
  simp only [four, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl <;> norm_num [generator] at p ⊢
  · obtain ⟨rfl, p⟩ := p
    have : √5 = 2 * x + 1 := by
      have : (√5 + 2 * x + 1) * (√5 - (2 * x + 1)) = 0 := by linear_combination s5 - 4 * p
      have := (mul_eq_zero.1 this).resolve_left (by positivity)
      linarith
    rw [and_self]
    refine ⟨fun h => ?_, fun h => by rw [this]; exact add_mem (mul_mem two h) (one_mem _)⟩
    have e : x = (√5 - 1) / 2 := by linarith
    rw [e]; exact div_mem (sub_mem h (one_mem _)) two
  · obtain ⟨rfl, p⟩ := p
    have s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have : √2 = 2 * x := by
      have : (√2 + 2 * x) * (√2 - 2 * x) = 0 := by linear_combination s2 - 2 * p
      have := (mul_eq_zero.1 this).resolve_left (by positivity)
      linarith
    refine ⟨fun h => ⟨?_, one_mem _⟩, fun h => by rw [this]; exact mul_mem two h.1⟩
    have e : x = √2 / 2 := by linarith
    rw [e]; exact div_mem h two
  · obtain rfl := cubic_unique hy hu (by linarith) eu
    have e : x = y⁻¹ := eq_inv_of_mul_eq_one_left p.1
    exact ⟨fun h => ⟨by rw [e]; exact inv_mem h, h⟩, fun h => h.2⟩
  · have a : 1 < y := by nlinarith [p.2]
    have : √5 = 2 * y - 1 := by
      have : (√5 + 2 * y - 1) * (√5 - (2 * y - 1)) = 0 := by linear_combination s5 - 4 * p.2
      have := (mul_eq_zero.1 this).resolve_left (by linarith)
      linarith
    have e : x = y⁻¹ := eq_inv_of_mul_eq_one_left p.1
    refine ⟨fun h => ?_, fun h => by rw [this]; exact sub_mem (mul_mem two h.2) (one_mem _)⟩
    have hyK : y ∈ K := by
      have e : y = (√5 + 1) / 2 := by linarith
      rw [e]; exact div_mem (add_mem h (one_mem _)) two
    exact ⟨by rw [e]; exact inv_mem hyK, hyK⟩

theorem four_field {h : ℕ} (hh : h ∈ four) {V : Type} {z : V → E} (hz : RealRays z) (e : maskGraph 18 (row h) ≃g orthGraph z) {u : ℝ} (hu : 0 < u) (eu : 2 * u ^ 3 + 2 * u ^ 2 - 3 * u - 2 = 0) :
    cosineField z = IntermediateField.adjoin ℚ {generator u h} := by
  obtain ⟨x, y, U, p, H⟩ := known h hh V z hz e
  have hx := p.1
  have hy := p.2.1
  apply le_antisymm
  · rw [cosineField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨⟨v, w⟩, rfl⟩
    obtain ⟨i, rfl⟩ := e.surjective v
    obtain ⟨j, rfl⟩ := e.surjective w
    obtain ⟨kx, ky⟩ := (gen_mem hh p hu eu (IntermediateField.adjoin ℚ {generator u h})).1 (IntermediateField.subset_adjoin ℚ _ rfl)
    have m : ∀ i j, qd x y (at' (pos h) x y i) (at' (pos h) x y j) ∈ IntermediateField.adjoin ℚ {generator u h} := fun i j =>
      add_mem (add_mem (mul_mem (mul_mem kx (Pol.ev_mem kx ky _)) (Pol.ev_mem kx ky _)) (mul_mem (mul_mem ky (Pol.ev_mem kx ky _)) (Pol.ev_mem kx ky _))) (mul_mem (Pol.ev_mem kx ky _) (Pol.ev_mem kx ky _))
    change cosSq (z (e i)) (z (e j)) ∈ IntermediateField.adjoin ℚ {generator u h}
    rw [cosSq_on hx hy (H i) (H j) (hz.1 _) (hz.1 _)]
    exact div_mem (pow_mem (m i j) 2) (mul_mem (m i i) (m j j))
  · rw [IntermediateField.adjoin_simple_le_iff, gen_mem hh p hu eu]
    obtain ⟨p1, p2, p3, p4⟩ := seed_pos h hh x y
    have c1 : cosSq (z (e (seedOf h).1)) (z (e (seedOf h).2.2.2)) = x / (x + 1) := by
      rw [cosSq_on hx hy (H _) (H _) (hz.1 _) (hz.1 _), p1, p4]; simp [qd]; field_simp
    have c2 : cosSq (z (e (seedOf h).2.1)) (z (e (seedOf h).2.2.1)) = y / (y + 1) := by
      rw [cosSq_on hx hy (H _) (H _) (hz.1 _) (hz.1 _), p2, p3]; simp [qd]; field_simp
    have back : ∀ s : ℝ, 0 < s → s / (s + 1) ∈ cosineField z → s ∈ cosineField z := fun s hs hm => by
      have : s = s / (s + 1) / (1 - s / (s + 1)) := by
        have : 1 - s / (s + 1) = 1 / (s + 1) := by field_simp; ring
        rw [this]; field_simp
      rw [this]; exact div_mem hm (sub_mem (one_mem _) hm)
    exact ⟨back x hx (c1 ▸ IntermediateField.subset_adjoin ℚ _ ⟨(_, _), rfl⟩), back y hy (c2 ▸ IntermediateField.subset_adjoin ℚ _ ⟨(_, _), rfl⟩)⟩

theorem fourRigid : FourRigid := by
  refine ⟨fun h hh V W x y hx hy ⟨e⟩ ⟨f⟩ => four_rigid hh hx hy e f, irreducible_cubic, ?_⟩
  obtain ⟨u, hu, eu⟩ := root71
  exact ⟨u, hu, eu, fun h hh V x hx ⟨e⟩ => four_field hh hx e hu eu⟩

end ThreeColours
