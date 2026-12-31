import DenseFifteen.Num24
import FourLoose.Cover

/-!
# Approximate values for the eighteen rays and one more base

As `FourLoose/Approx.lean`, with one more ray: `17` is `e = N(c, d)`, and `18, 19, 20` is a base found from three of its contacts, `N(a, b)`, `N(18, c)`,
`N(18, 19)`.  The parameter `u` is known up to `2 ^ (-120)`.
-/

set_option exponentiation.threshold 1000

open scoped InnerProductSpace
open TriangleRules

namespace DenseFifteen

open FourLoose (Z3 Ne Ap small norB norB_ev nearB nearB_ev raysB raysB_ev rayP rv nor form V3 Nr form_err natAbs_le pT pV pev beqT)

/-- The approximate data. -/
structure Dt where
  (A : ℤ)
  (a b c : ℕ)
  (T V : ℤ)
  (n : List ℤ)
  (W : List Z3)
  (k0 k1 k2 k3 : ℤ)
  (P : ℕ)

/-- The entry `(i, j)` of the table is right. -/
def enB (T V : ℤ) (P i j : ℕ) (p q : Z3) : Bool := let e := en P i j
  Nat.ble e.natAbs (2 ^ 41) && Nat.ble (T * p.x * q.x + p.y * q.y * 2 ^ 110 + V * p.z * q.z - e * 2 ^ 290).natAbs (2 ^ 290)

lemma enB_ev {ε u : ℝ} (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 2 ^ 49) {T V : ℤ} (hT : Ne ε (u ^ 2 - 1) T) (hV : Ne ε (1 + u - u ^ 2) V)
    (T1 : |(T : ℝ) / 2 ^ 110| ≤ 2) (V1 : |(V : ℝ) / 2 ^ 110| ≤ 2) {p q : Z3} (sp : small p = true) (sq : small q = true) {x y : V3} (hx : Ap ε x p) (hy : Ap ε y q)
    {P i j : ℕ} (h : enB T V P i j p q = true) : Nr (form u x y) (en P i j) := by
  have k := form_err e0 (e1.trans (by norm_num)) hT hV T1 V1 sp sq hx hy
  simp only [enB, Bool.and_eq_true] at h
  have h1 := natAbs_le h.1; have h2 := natAbs_le h.2
  generalize en P i j = e at *
  refine ⟨?_, ?_⟩
  · have a : |((T * p.x * q.x + p.y * q.y * 2 ^ 110 + V * p.z * q.z : ℤ) : ℝ) / 2 ^ 330 - e / 2 ^ 40| ≤ 1 / 2 ^ 40 := by
      have : ((T * p.x * q.x + p.y * q.y * 2 ^ 110 + V * p.z * q.z : ℤ) : ℝ) / 2 ^ 330 - e / 2 ^ 40 =
          ((T * p.x * q.x + p.y * q.y * 2 ^ 110 + V * p.z * q.z - e * 2 ^ 290 : ℤ) : ℝ) / 2 ^ 330 := by push_cast; field_simp <;> ring
      rw [this, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 330 by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (le_of_eq ?_)
      push_cast; ring
    have b : 300 * ε + 1 / 2 ^ 40 ≤ 1 / 2 ^ 39 := by
      have : 300 * ε ≤ 300 * (1 / 2 ^ 49) := by linarith
      refine (add_le_add this le_rfl).trans ?_
      norm_num
    rw [abs_le] at *
    constructor <;> linarith [k.1, k.2, a.1, a.2]
  · rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 40 by positivity), div_le_iff₀ (by positivity)]
    refine h1.trans (le_of_eq ?_); norm_num

/-- The 21 rays: 17 of the family, `e`, and the base. -/
noncomputable def zd (D : Dt) (u : ℝ) (i : ℕ) : V3 :=
  let r := fun i => ((D.n.getD i 0 : ℝ) / 2 ^ 20) • rv u i
  let y1 := ((D.k1 : ℝ) / 2 ^ 20) • nor u (r D.a) (r D.b)
  let y2 := ((D.k2 : ℝ) / 2 ^ 20) • nor u y1 (r D.c)
  if i < 17 then r i else if i = 17 then ((D.k0 : ℝ) / 2 ^ 20) • nor u (r 15) (r 16) else if i = 18 then y1 else if i = 19 then y2 else
    ((D.k3 : ℝ) / 2 ^ 20) • nor u y1 y2

/-- The vector `i` of the data. -/
def Dt.w (D : Dt) (i : ℕ) : Z3 := D.W.getD i (.mk 0 0 0)

/-- One row of the table of inner products. -/
def rowE (T V : ℤ) (P i : ℕ) (p : Z3) : ℕ → List Z3 → Bool
  | _, [] => true
  | j, q :: l => enB T V P i j p q && rowE T V P i p (j + 1) l

def allE (T V : ℤ) (P : ℕ) (W : List Z3) : ℕ → List Z3 → Bool
  | _, [] => true
  | i, p :: l => rowE T V P i p 0 W && allE T V P W (i + 1) l

lemma rowE_ev {T V : ℤ} {P i : ℕ} {p : Z3} : ∀ {l : List Z3} {j}, rowE T V P i p j l = true → ∀ k < l.length, enB T V P i (j + k) p (l.getD k (.mk 0 0 0)) = true
  | [], _, _, k, hk => by simp at hk
  | q :: l, j, h, k, hk => by
    simp only [rowE, Bool.and_eq_true] at h
    cases k with
    | zero => exact h.1
    | succ k => rw [show j + (k + 1) = j + 1 + k by omega]; simpa using rowE_ev h.2 k (by simpa using hk)

lemma allE_ev {T V : ℤ} {P : ℕ} {W : List Z3} : ∀ {l : List Z3} {i}, allE T V P W i l = true → ∀ k < l.length, ∀ m < W.length,
    enB T V P (i + k) m (l.getD k (.mk 0 0 0)) (W.getD m (.mk 0 0 0)) = true
  | [], _, _, k, hk => by simp at hk
  | p :: l, i, h, k, hk => by
    simp only [allE, Bool.and_eq_true] at h
    cases k with
    | zero => intro m hm; simpa using rowE_ev h.1 m hm
    | succ k => rw [show i + (k + 1) = i + 1 + k by omega]; simpa using allE_ev h.2 k (by simpa using hk)

/-- **The data are right.** -/
def dtB (D : Dt) : Bool :=
  Nat.beq D.W.length 21 && Nat.blt D.a 17 && Nat.blt D.b 17 && Nat.blt D.c 17 && D.W.all small &&
  nearB D.A (2 ^ 20) pT D.T && nearB D.A (2 ^ 20) pV D.V && Nat.ble D.T.natAbs (2 ^ 111) && Nat.ble D.V.natAbs (2 ^ 111) &&
  raysB D.A 17 rayP D.n D.W && norB D.T D.V D.k0 (D.w 15) (D.w 16) (D.w 17) &&
  norB D.T D.V D.k1 (D.w D.a) (D.w D.b) (D.w 18) && norB D.T D.V D.k2 (D.w 18) (D.w D.c) (D.w 19) && norB D.T D.V D.k3 (D.w 18) (D.w 19) (D.w 20) &&
  allE D.T D.V D.P D.W 0 D.W

/-- **All inner products of the 21 rays are near the table.** -/
theorem approx {D : Dt} (h : dtB D = true) {u : ℝ} (h0 : 0 ≤ u) (h2 : u ≤ 2) (h1 : (D.A : ℝ) ≤ 2 ^ 120 * u) (h1' : 2 ^ 120 * u ≤ D.A + 1) :
    ∀ i < 21, ∀ j < 21, Nr (form u (zd D u i) (zd D u j)) (en D.P i j) := by
  simp only [dtB, Bool.and_eq_true, beqT, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨l, la⟩, lb⟩, lc⟩, sm⟩, nT⟩, nV⟩, bT⟩, bV⟩, r⟩, n0⟩, n1⟩, n2⟩, n3⟩, all⟩ := h
  have hT := nearB_ev h0 h2 h1 h1' nT
  have hV := nearB_ev h0 h2 h1 h1' nV
  have eT : ((2 ^ 20 : ℤ) : ℝ) / 2 ^ 20 * pev pT u = u ^ 2 - 1 := by simp only [pT, pev]; push_cast; ring
  have eV : ((2 ^ 20 : ℤ) : ℝ) / 2 ^ 20 * pev pV u = 1 + u - u ^ 2 := by simp only [pV, pev]; push_cast; ring
  rw [eT] at hT; rw [eV] at hV
  have two : ∀ {a : ℤ}, Nat.ble a.natAbs (2 ^ 111) = true → |(a : ℝ) / 2 ^ 110| ≤ 2 := fun h => by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 110 by positivity), div_le_iff₀ (by positivity)]
    exact (natAbs_le h).trans (le_of_eq (by norm_num))
  have T1 := two bT; have V1 := two bV
  have s : ∀ i < 21, small (D.w i) = true := fun i hi => List.all_eq_true.1 sm _ (by
    unfold Dt.w; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
  have mono : ∀ {ε δ : ℝ} {v w}, ε ≤ δ → Ap ε v w → Ap δ v w := fun h k => ⟨k.1.trans h, k.2.1.trans h, k.2.2.trans h⟩
  have R : ∀ i < 17, Ap (1 / 2 ^ 100) (((D.n.getD i 0 : ℝ) / 2 ^ 20) • rv u i) (D.w i) := fun i hi => raysB_ev h0 h2 h1 h1' 17 _ _ _ r i hi
  have a0 := norB_ev le_rfl (by norm_num) hT hV T1 V1 n0 (s _ (by omega)) (s _ (by omega)) (R _ (by norm_num)) (R _ (by norm_num))
  have a1 := norB_ev le_rfl (by norm_num) hT hV T1 V1 n1 (s _ (by omega)) (s _ (by omega)) (R _ la) (R _ lb)
  have w1 : (1 : ℝ) / 2 ^ 100 ≤ 2 ^ 17 * (1 / 2 ^ 100) := by norm_num
  have w2 : (2 : ℝ) ^ 17 * (1 / 2 ^ 100) ≤ 2 ^ 17 * (2 ^ 17 * (1 / 2 ^ 100)) := by norm_num
  have a2 := norB_ev w1 (by norm_num) (hT.trans w1) (hV.trans w1) T1 V1 n2 (s _ (by omega)) (s _ (by omega)) a1 (mono w1 (R _ lc))
  have a3 := norB_ev (w1.trans w2) (by norm_num) (hT.trans (w1.trans w2)) (hV.trans (w1.trans w2)) T1 V1 n3 (s _ (by omega)) (s _ (by omega)) (mono w2 a1) a2
  have w3 : (2 : ℝ) ^ 17 * (2 ^ 17 * (1 / 2 ^ 100)) ≤ 1 / 2 ^ 49 := by norm_num
  have w4 : (2 : ℝ) ^ 17 * (2 ^ 17 * (2 ^ 17 * (1 / 2 ^ 100))) ≤ 1 / 2 ^ 49 := by norm_num
  have Z : ∀ i < 21, Ap (1 / 2 ^ 49) (zd D u i) (D.w i) := fun i hi => by
    unfold zd
    by_cases h17 : i < 17
    · rw [if_pos h17]; exact mono ((w1.trans w2).trans w3) (R i h17)
    by_cases e17 : i = 17
    · subst e17; rw [if_neg (by norm_num), if_pos rfl]; exact mono (w2.trans w3) a0
    by_cases e18 : i = 18
    · subst e18; rw [if_neg (by norm_num), if_neg (by norm_num), if_pos rfl]; exact mono (w2.trans w3) a1
    by_cases e19 : i = 19
    · subst e19; rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_pos rfl]; exact mono w3 a2
    · obtain rfl : i = 20 := by omega
      rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]; exact mono w4 a3
  intro i hi j hj
  have e := allE_ev all i (by omega) j (by omega)
  rw [zero_add] at e
  have w0 := (w1.trans w2).trans w3
  exact enB_ev (by positivity) le_rfl (hT.trans w0) (hV.trans w0) T1 V1 (s i hi) (s j hj) (Z i hi) (Z j hj) e

end DenseFifteen
