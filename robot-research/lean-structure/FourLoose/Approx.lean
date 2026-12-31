import FourLoose.Poly
import FourLoose.Numeric

/-!
# Approximate values at a root

`u` is known up to `2 ^ (-120)`.  A `Dat` holds whole numbers for the 17 active rays and the three rays `17, 18, 19` of a base that is found from them,
`N(a, b)`, `N(17, c)`, `N(17, 18)`; `apB` checks that they are near, and that the packed table `P` holds the inner products.
-/

set_option exponentiation.threshold 1000

namespace FourLoose

/-- A triple of whole numbers, for the triple divided by `2 ^ 110`. -/
inductive Z3
  | mk (a b c : ℤ)

def Z3.x : Z3 → ℤ | mk a _ _ => a
def Z3.y : Z3 → ℤ | mk _ a _ => a
def Z3.z : Z3 → ℤ | mk _ _ a => a

/-- The approximate data for one root. -/
structure Dat where
  (A : ℤ)
  (a b c : ℕ)
  (T V : ℤ)
  (n : List ℤ)
  (W : List Z3)
  (k1 k2 k3 : ℤ)
  (P : ℕ)

lemma nA (a : ℤ) : ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]

/-- `x` is near `a / 2 ^ 110`. -/
def Ne (ε x : ℝ) (a : ℤ) : Prop := |x - a / 2 ^ 110| ≤ ε

/-- Horner with rounding: a value for `2 ^ 120 p(u)` and a bound for its error. -/
def fp (A : ℤ) : List ℤ → ℤ × ℕ
  | [] => (0, 0)
  | a :: p => match fp A p with
    | (w, e) => (a * 2 ^ 120 + (A * w) / 2 ^ 120, 2 * e + w.natAbs / 2 ^ 120 + 2)

lemma fp_ev {A : ℤ} {u : ℝ} (h0 : 0 ≤ u) (h2 : u ≤ 2) (h1 : (A : ℝ) ≤ 2 ^ 120 * u) (h1' : 2 ^ 120 * u ≤ A + 1) :
    ∀ p, |2 ^ 120 * pev p u - ((fp A p).1 : ℝ)| ≤ ((fp A p).2 : ℝ)
  | [] => by simp [fp, pev]
  | a :: p => by
    have ih := fp_ev h0 h2 h1 h1' p
    simp only [fp, pev]
    generalize (fp A p).1 = w at *
    generalize (fp A p).2 = e' at *
    obtain ⟨e, he⟩ : ∃ e : ℝ, e = (e' : ℝ) := ⟨_, rfl⟩
    rw [← he] at ih
    set v := pev p u
    have hd1 : ((A * w / 2 ^ 120 : ℤ) : ℝ) ≤ (A * w : ℝ) / 2 ^ 120 := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Int.ediv_mul_le (A * w) (by positivity : (2 ^ 120 : ℤ) ≠ 0)
    have hd2 : (A * w : ℝ) / 2 ^ 120 ≤ ((A * w / 2 ^ 120 : ℤ) : ℝ) + 1 := by
      rw [div_le_iff₀ (by positivity)]; exact_mod_cast (Int.lt_ediv_add_one_mul_self (A * w) (by positivity : (0 : ℤ) < 2 ^ 120)).le
    have hw : |(w : ℝ)| ≤ 2 ^ 120 * (((w.natAbs / 2 ^ 120 : ℕ) : ℝ) + 1) := by
      have := (Nat.lt_div_mul_add (a := w.natAbs) (by positivity : 0 < 2 ^ 120)).le
      have k : ((w.natAbs : ℕ) : ℝ) = |(w : ℝ)| := nA _
      rw [← k]
      calc ((w.natAbs : ℕ) : ℝ) ≤ ((w.natAbs / 2 ^ 120 * 2 ^ 120 + 2 ^ 120 : ℕ) : ℝ) := by exact_mod_cast this
        _ = _ := by push_cast; ring
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ((w.natAbs / 2 ^ 120 : ℕ) : ℝ) := ⟨_, rfl⟩
    rw [← hm] at hw
    have r1 : |u * (2 ^ 120 * v - w)| ≤ 2 * e := by rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul h2 ih (abs_nonneg _) (by norm_num)
    have r2 : |(w : ℝ) * (u - A / 2 ^ 120)| ≤ m + 1 := by
      have a1 : |u - A / 2 ^ 120| ≤ 1 / 2 ^ 120 := by
        rw [abs_le]; constructor
        · have : (A : ℝ) / 2 ^ 120 ≤ u := by rw [div_le_iff₀ (by positivity)]; linarith
          have : (0 : ℝ) < 1 / 2 ^ 120 := by positivity
          linarith
        · have : u ≤ ((A : ℝ) + 1) / 2 ^ 120 := by rw [le_div_iff₀ (by positivity)]; linarith
          rw [add_div] at this; linarith
      rw [abs_mul]
      refine (mul_le_mul hw a1 (abs_nonneg _) ((abs_nonneg _).trans hw)).trans (le_of_eq ?_)
      field_simp
    have e1 : 2 ^ 120 * (a + u * v) - ((a * 2 ^ 120 + A * w / 2 ^ 120 : ℤ) : ℝ) = u * (2 ^ 120 * v - w) + w * (u - A / 2 ^ 120) + ((A * w : ℝ) / 2 ^ 120 - ((A * w / 2 ^ 120 : ℤ) : ℝ)) := by
      push_cast; field_simp; ring
    rw [e1]
    have e2 : ((2 * e' + w.natAbs / 2 ^ 120 + 2 : ℕ) : ℝ) = 2 * e + m + 2 := by rw [he, hm]; push_cast; ring
    rw [e2]
    rw [abs_le] at *
    constructor <;> linarith [r1.1, r1.2, r2.1, r2.2]

/-- The value `n / 2 ^ 20 * p(u)` is near `w / 2 ^ 110`. -/
def nearB (A n : ℤ) (p : List ℤ) (w : ℤ) : Bool := match fp A p with
  | (v, e) => Nat.ble ((n * v - w * 2 ^ 30).natAbs + n.natAbs * e) (2 ^ 40)

lemma nearB_ev {A n w : ℤ} {p : List ℤ} {u : ℝ} (h0 : 0 ≤ u) (h2 : u ≤ 2) (h1 : (A : ℝ) ≤ 2 ^ 120 * u) (h1' : 2 ^ 120 * u ≤ A + 1) (h : nearB A n p w = true) :
    Ne (1 / 2 ^ 100) (n / 2 ^ 20 * pev p u) w := by
  have k := fp_ev h0 h2 h1 h1' p
  unfold nearB at h
  generalize (fp A p) = r at *
  obtain ⟨v, e⟩ := r
  have h := Nat.le_of_ble_eq_true h
  change |2 ^ 120 * pev p u - (v : ℝ)| ≤ (e : ℝ) at k
  have h' : |((n * v - w * 2 ^ 30 : ℤ) : ℝ)| + |(n : ℝ)| * e ≤ 2 ^ 40 := by
    have a1 : (((n * v - w * 2 ^ 30).natAbs : ℕ) : ℝ) = |((n * v - w * 2 ^ 30 : ℤ) : ℝ)| := nA _
    have a2 : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := nA _
    rw [← a1, ← a2]; exact_mod_cast h
  have r1 : |(n : ℝ) * (2 ^ 120 * pev p u - v)| ≤ |(n : ℝ)| * e := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left k (abs_nonneg _)
  have e1 : (n : ℝ) / 2 ^ 20 * pev p u - w / 2 ^ 110 = (n * (2 ^ 120 * pev p u - v) + ((n * v - w * 2 ^ 30 : ℤ) : ℝ)) / 2 ^ 140 := by
    push_cast; field_simp; ring
  unfold Ne
  rw [e1, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 140 by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have := (abs_add_le (↑n * (2 ^ 120 * pev p u - ↑v)) ((n * v - w * 2 ^ 30 : ℤ) : ℝ)).trans (add_le_add r1 le_rfl)
  have := this.trans ((add_comm _ _).trans_le h')
  calc _ ≤ (2 : ℝ) ^ 40 * 2 ^ 100 := mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by ring

/-- A triple near `W`. -/
def Ap (ε : ℝ) (v : V3) (w : Z3) : Prop := Ne ε v.1 w.x ∧ Ne ε v.2.1 w.y ∧ Ne ε v.2.2 w.z

/-- All three numbers are at most `8 * 2 ^ 110`. -/
def small (w : Z3) : Bool := Nat.ble w.x.natAbs (2 ^ 113) && Nat.ble w.y.natAbs (2 ^ 113) && Nat.ble w.z.natAbs (2 ^ 113)

lemma small_ev {a : ℤ} (h : Nat.ble a.natAbs (2 ^ 113) = true) : |(a : ℝ) / 2 ^ 110| ≤ 8 := by
  have h := Nat.le_of_ble_eq_true h
  have a1 : ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := nA _
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 110 by positivity), div_le_iff₀ (by positivity), ← a1]
  calc _ ≤ ((2 ^ 113 : ℕ) : ℝ) := by exact_mod_cast h
    _ = _ := by norm_num

/-- The common normal, in the coordinates of `form u`. -/
def nor (u : ℝ) (p q : V3) : V3 :=
  ((1 + u - u ^ 2) * (p.2.1 * q.2.2 - p.2.2 * q.2.1), (u ^ 2 - 1) * (1 + u - u ^ 2) * (p.2.2 * q.1 - p.1 * q.2.2), (u ^ 2 - 1) * (p.1 * q.2.1 - p.2.1 * q.1))

lemma form_nor (u : ℝ) (p q : V3) : form u (nor u p q) p = 0 ∧ form u (nor u p q) q = 0 := by constructor <;> simp only [form, nor] <;> ring

lemma form_comm (u : ℝ) (p q : V3) : form u p q = form u q p := by simp only [form]; ring
lemma form_smul (u c : ℝ) (p q : V3) : form u (c • p) q = c * form u p q := by simp [form]; ring

section
variable {ε t v t0 v0 : ℝ} (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 2 ^ 40) (ht : |t - t0| ≤ ε) (hv : |v - v0| ≤ ε) (t1 : |t0| ≤ 2) (v1 : |v0| ≤ 2)
include e0 e1

omit e1 in
lemma mul_err {x a y b δ δ' m m' : ℝ} (hx : |x - a| ≤ δ) (hy : |y - b| ≤ δ') (ha : |a| ≤ m) (hb : |b| ≤ m') : |x * y - a * b| ≤ δ * δ' + δ * m' + m * δ' := by
  have e : x * y - a * b = (x - a) * (y - b) + (x - a) * b + a * (y - b) := by ring
  rw [e]
  have k1 := mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have k2 := mul_le_mul hx hb (abs_nonneg _) ((abs_nonneg _).trans hx)
  have k3 := mul_le_mul ha hy (abs_nonneg _) ((abs_nonneg _).trans ha)
  rw [← abs_mul] at k1 k2 k3
  exact (abs_add_three _ _ _).trans (by linarith)

lemma cross_err {x a y b x' a' y' b' : ℝ} (hx : |x - a| ≤ ε) (hy : |y - b| ≤ ε) (ha : |a| ≤ 8) (hb : |b| ≤ 8) (hx' : |x' - a'| ≤ ε) (hy' : |y' - b'| ≤ ε)
    (ha' : |a'| ≤ 8) (hb' : |b'| ≤ 8) : |(x * y - x' * y') - (a * b - a' * b')| ≤ 33 * ε ∧ |a * b - a' * b'| ≤ 128 := by
  have k1 := mul_err e0 hx hy ha hb
  have k2 := mul_err e0 hx' hy' ha' hb'
  have m1 := mul_le_mul ha hb (abs_nonneg _) (by norm_num)
  have m2 := mul_le_mul ha' hb' (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at m1 m2
  have q : ε * ε ≤ ε / 2 := by
    have : ε ≤ 1 / 2 := e1.trans (by norm_num)
    nlinarith
  rw [abs_le] at k1 k2 m1 m2
  constructor <;> rw [abs_le] <;> constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, m1.1, m1.2, m2.1, m2.2]

include ht hv t1 v1

lemma scale_err {c d k : ℝ} (hc : |c - d| ≤ 33 * ε) (hd : |d| ≤ 128) (hk : |k| ≤ 64) :
    |k * (v * c) - k * (v0 * d)| ≤ 2 ^ 16 * ε ∧ |k * (t * c) - k * (t0 * d)| ≤ 2 ^ 16 * ε ∧ |k * (t * v * c) - k * (t0 * v0 * d)| ≤ 2 ^ 16 * ε := by
  have q : ε * ε ≤ ε / 1000 := by
    have : ε ≤ 1 / 1000 := e1.trans (by norm_num)
    nlinarith
  have a1 := mul_err e0 hv hc v1 hd
  have a2 := mul_err e0 ht hc t1 hd
  have a0 := mul_err e0 ht hv t1 v1
  have b0 : |t0 * v0| ≤ 4 := by rw [abs_mul]; nlinarith [abs_nonneg t0, abs_nonneg v0]
  have a3 := mul_err (δ := 5 * ε) e0 (by nlinarith) hc b0 hd
  have sc : ∀ {p q r : ℝ}, |p - q| ≤ r → |k * p - k * q| ≤ 64 * r := fun h => by
    rw [← mul_sub, abs_mul]; exact mul_le_mul hk h (abs_nonneg _) (by norm_num)
  refine ⟨(sc a1).trans ?_, (sc a2).trans ?_, (sc a3).trans ?_⟩ <;> nlinarith
end

/-- `w` is near `k N(p, q)`, in whole numbers. -/
def norB (T V k : ℤ) (p q w : Z3) : Bool :=
  Nat.ble k.natAbs (64 * 2 ^ 20) &&
  Nat.ble (k * V * (p.y * q.z - p.z * q.y) - w.x * 2 ^ 240).natAbs (2 ^ 250) &&
  Nat.ble (k * T * V * (p.z * q.x - p.x * q.z) - w.y * 2 ^ 350).natAbs (2 ^ 360) &&
  Nat.ble (k * T * (p.x * q.y - p.y * q.x) - w.z * 2 ^ 240).natAbs (2 ^ 250)

lemma natAbs_le {a : ℤ} {b : ℕ} (h : Nat.ble a.natAbs b = true) : |(a : ℝ)| ≤ b := by
  have h := Nat.le_of_ble_eq_true h
  have a1 : ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := nA _
  rw [← a1]; exact_mod_cast h

lemma norB_ev {ε u : ℝ} (e0 : 1 / 2 ^ 100 ≤ ε) (e1 : ε ≤ 1 / 2 ^ 40) {T V k : ℤ} {p q w : Z3} (hT : Ne ε (u ^ 2 - 1) T) (hV : Ne ε (1 + u - u ^ 2) V)
    (T1 : |(T : ℝ) / 2 ^ 110| ≤ 2) (V1 : |(V : ℝ) / 2 ^ 110| ≤ 2) (h : norB T V k p q w = true) (sp : small p = true) (sq : small q = true)
    {x y : V3} (hx : Ap ε x p) (hy : Ap ε y q) : Ap (2 ^ 17 * ε) (((k : ℝ) / 2 ^ 20) • nor u x y) w := by
  simp only [norB, small, Bool.and_eq_true] at h sp sq
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  have ε0 : 0 ≤ ε := le_trans (by positivity) e0
  have k1 := natAbs_le h0; have k2 := natAbs_le h1; have k3 := natAbs_le h2; have k4 := natAbs_le h3
  have hk : |(k : ℝ) / 2 ^ 20| ≤ 64 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 20 by positivity), div_le_iff₀ (by positivity)]; exact k1.trans (by norm_num)
  have p1 := small_ev sp.1.1; have p2 := small_ev sp.1.2; have p3 := small_ev sp.2
  have q1 := small_ev sq.1.1; have q2 := small_ev sq.1.2; have q3 := small_ev sq.2
  obtain ⟨x1, x2, x3⟩ := hx; obtain ⟨y1, y2, y3⟩ := hy
  unfold Ne at *
  have c1 := cross_err ε0 e1 x2 y3 p2 q3 x3 y2 p3 q2
  have c2 := cross_err ε0 e1 x3 y1 p3 q1 x1 y3 p1 q3
  have c3 := cross_err ε0 e1 x1 y2 p1 q2 x2 y1 p2 q1
  have s1 := (scale_err ε0 e1 hT hV T1 V1 c1.1 c1.2 hk).1
  have s2 := (scale_err ε0 e1 hT hV T1 V1 c2.1 c2.2 hk).2.2
  have s3 := (scale_err ε0 e1 hT hV T1 V1 c3.1 c3.2 hk).2.1
  have fin : ∀ {r s t : ℝ}, |r - s| ≤ 2 ^ 16 * ε → |s - t| ≤ 1 / 2 ^ 100 → |r - t| ≤ 2 ^ 17 * ε := fun h h' => by
    rw [abs_le] at *; constructor <;> linarith [h.1, h.2, h'.1, h'.2]
  have div : ∀ {r : ℝ} {z : ℤ} {b : ℕ} {m : ℕ}, r = (z : ℝ) / 2 ^ (m + 100) → |(z : ℝ)| ≤ b → b = 2 ^ m → |r| ≤ 1 / 2 ^ 100 := by
    rintro r z b m rfl hz rfl
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ (m + 100) by positivity), div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add]
    exact mul_le_mul_of_nonneg_right (hz.trans (by push_cast; exact le_rfl)) (by positivity)
  refine ⟨fin s1 (div (m := 250) ?_ k2 rfl), fin s2 (div (m := 360) ?_ k3 rfl), fin s3 (div (m := 250) ?_ k4 rfl)⟩ <;> push_cast <;> field_simp <;> ring

lemma form_err {ε u : ℝ} (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 2 ^ 40) {T V : ℤ} (hT : Ne ε (u ^ 2 - 1) T) (hV : Ne ε (1 + u - u ^ 2) V)
    (T1 : |(T : ℝ) / 2 ^ 110| ≤ 2) (V1 : |(V : ℝ) / 2 ^ 110| ≤ 2) {p q : Z3} (sp : small p = true) (sq : small q = true) {x y : V3} (hx : Ap ε x p) (hy : Ap ε y q) :
    |form u x y - ((T * p.x * q.x + p.y * q.y * 2 ^ 110 + V * p.z * q.z : ℤ) : ℝ) / 2 ^ 330| ≤ 300 * ε := by
  simp only [small, Bool.and_eq_true] at sp sq
  have p1 := small_ev sp.1.1; have p2 := small_ev sp.1.2; have p3 := small_ev sp.2
  have q1 := small_ev sq.1.1; have q2 := small_ev sq.1.2; have q3 := small_ev sq.2
  obtain ⟨x1, x2, x3⟩ := hx; obtain ⟨y1, y2, y3⟩ := hy
  unfold Ne at *
  have qq : ε * ε ≤ ε / 1000 := by
    have : ε ≤ 1 / 1000 := e1.trans (by norm_num)
    nlinarith
  have b : ∀ {a b : ℝ}, |a| ≤ 2 → |b| ≤ 8 → |a * b| ≤ 16 := fun h h' => by
    have := mul_le_mul h h' (abs_nonneg _) (by norm_num); rw [← abs_mul] at this; linarith
  have a1 := mul_err e0 hT x1 T1 p1
  have a1' := mul_err (δ := 11 * ε) e0 (a1.trans (by linarith)) y1 (b T1 p1) q1
  have a2 := mul_err e0 x2 y2 p2 q2
  have a3 := mul_err e0 hV x3 V1 p3
  have a3' := mul_err (δ := 11 * ε) e0 (a3.trans (by linarith)) y3 (b V1 p3) q3
  have e : ((T * p.x * q.x + p.y * q.y * 2 ^ 110 + V * p.z * q.z : ℤ) : ℝ) / 2 ^ 330 = (T : ℝ) / 2 ^ 110 * (p.x / 2 ^ 110) * (q.x / 2 ^ 110) +
      p.y / 2 ^ 110 * (q.y / 2 ^ 110) + V / 2 ^ 110 * (p.z / 2 ^ 110) * (q.z / 2 ^ 110) := by push_cast; field_simp <;> ring
  rw [e]
  unfold form
  rw [abs_le] at a1' a2 a3' ⊢
  constructor <;> linarith [a1'.1, a1'.2, a2.1, a2.2, a3'.1, a3'.2]

/-- The entry `(i, j)` of the table is right. -/
def entB (T V : ℤ) (P i j : ℕ) (p q : Z3) : Bool := let e := ent P i j
  Nat.ble e.natAbs (2 ^ 41) && Nat.ble (T * p.x * q.x + p.y * q.y * 2 ^ 110 + V * p.z * q.z - e * 2 ^ 290).natAbs (2 ^ 290)

lemma entB_ev {ε u : ℝ} (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 2 ^ 49) {T V : ℤ} (hT : Ne ε (u ^ 2 - 1) T) (hV : Ne ε (1 + u - u ^ 2) V)
    (T1 : |(T : ℝ) / 2 ^ 110| ≤ 2) (V1 : |(V : ℝ) / 2 ^ 110| ≤ 2) {p q : Z3} (sp : small p = true) (sq : small q = true) {x y : V3} (hx : Ap ε x p) (hy : Ap ε y q)
    {P i j : ℕ} (h : entB T V P i j p q = true) : Nr (form u x y) (ent P i j) := by
  have k := form_err e0 (e1.trans (by norm_num)) hT hV T1 V1 sp sq hx hy
  simp only [entB, Bool.and_eq_true] at h
  have h1 := natAbs_le h.1; have h2 := natAbs_le h.2
  generalize ent P i j = e at *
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

/-! ### All together -/

/-- The three rays of a base from two contacts `a`, `b` of one slot and a contact `c` of the second. -/
noncomputable def zz (D : Dat) (u : ℝ) (i : ℕ) : V3 :=
  let r := fun i => ((D.n.getD i 0 : ℝ) / 2 ^ 20) • rv u i
  let y1 := ((D.k1 : ℝ) / 2 ^ 20) • nor u (r D.a) (r D.b)
  let y2 := ((D.k2 : ℝ) / 2 ^ 20) • nor u y1 (r D.c)
  if i < 17 then r i else if i = 17 then y1 else if i = 18 then y2 else ((D.k3 : ℝ) / 2 ^ 20) • nor u y1 y2

/-- The vector `i` of the data. -/
def Dat.w (D : Dat) (i : ℕ) : Z3 := D.W.getD i (.mk 0 0 0)

/-- The active rays are right. -/
def raysB (A : ℤ) : ℕ → List (List ℤ × List ℤ × List ℤ) → List ℤ → List Z3 → Bool
  | 0, _, _, _ => true
  | k + 1, r :: rs, n :: ns, w :: ws => nearB A n r.1 w.x && nearB A n r.2.1 w.y && nearB A n r.2.2 w.z && raysB A k rs ns ws
  | _ + 1, _, _, _ => false

lemma raysB_ev {A : ℤ} {u : ℝ} (h0 : 0 ≤ u) (h2 : u ≤ 2) (h1 : (A : ℝ) ≤ 2 ^ 120 * u) (h1' : 2 ^ 120 * u ≤ A + 1) :
    ∀ k rs ns ws, raysB A k rs ns ws = true → ∀ i < k, Ap (1 / 2 ^ 100) (((ns.getD i 0 : ℝ) / 2 ^ 20) •
      ((pev (rs.getD i ([], [], [])).1 u, pev (rs.getD i ([], [], [])).2.1 u, pev (rs.getD i ([], [], [])).2.2 u) : V3)) (ws.getD i (.mk 0 0 0))
  | 0, _, _, _, _, i, hi => by omega
  | k + 1, r :: rs, n :: ns, w :: ws, h, i, hi => by
    simp only [raysB, Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨nearB_ev h0 h2 h1 h1' h.1.1.1, nearB_ev h0 h2 h1 h1' h.1.1.2, nearB_ev h0 h2 h1 h1' h.1.2⟩
    | succ i => simpa using raysB_ev h0 h2 h1 h1' k rs ns ws h.2 i (by omega)
  | _ + 1, [], _, _, h, _, _ => by simp [raysB] at h
  | _ + 1, _ :: _, [], _, h, _, _ => by simp [raysB] at h
  | _ + 1, _ :: _, _ :: _, [], h, _, _ => by simp [raysB] at h

/-- One row of the table of inner products. -/
def rowE (T V : ℤ) (P i : ℕ) (p : Z3) : ℕ → List Z3 → Bool
  | _, [] => true
  | j, q :: l => entB T V P i j p q && rowE T V P i p (j + 1) l

def allE (T V : ℤ) (P : ℕ) (W : List Z3) : ℕ → List Z3 → Bool
  | _, [] => true
  | i, p :: l => rowE T V P i p 0 W && allE T V P W (i + 1) l

lemma rowE_ev {T V : ℤ} {P i : ℕ} {p : Z3} : ∀ {l : List Z3} {j}, rowE T V P i p j l = true → ∀ k < l.length, entB T V P i (j + k) p (l.getD k (.mk 0 0 0)) = true
  | [], _, _, k, hk => by simp at hk
  | q :: l, j, h, k, hk => by
    simp only [rowE, Bool.and_eq_true] at h
    cases k with
    | zero => exact h.1
    | succ k => rw [show j + (k + 1) = j + 1 + k by omega]; simpa using rowE_ev h.2 k (by simpa using hk)

lemma allE_ev {T V : ℤ} {P : ℕ} {W : List Z3} : ∀ {l : List Z3} {i}, allE T V P W i l = true → ∀ k < l.length, ∀ m < W.length,
    entB T V P (i + k) m (l.getD k (.mk 0 0 0)) (W.getD m (.mk 0 0 0)) = true
  | [], _, _, k, hk => by simp at hk
  | p :: l, i, h, k, hk => by
    simp only [allE, Bool.and_eq_true] at h
    cases k with
    | zero => intro m hm; simpa using rowE_ev h.1 m hm
    | succ k => rw [show i + (k + 1) = i + 1 + k by omega]; simpa using allE_ev h.2 k (by simpa using hk)

/-- **The data are right.** -/
def apB (D : Dat) : Bool :=
  Nat.beq D.W.length 20 && Nat.blt D.a 17 && Nat.blt D.b 17 && Nat.blt D.c 17 && D.W.all small &&
  nearB D.A (2 ^ 20) pT D.T && nearB D.A (2 ^ 20) pV D.V && Nat.ble D.T.natAbs (2 ^ 111) && Nat.ble D.V.natAbs (2 ^ 111) &&
  raysB D.A 17 rayP D.n D.W &&
  norB D.T D.V D.k1 (D.w D.a) (D.w D.b) (D.w 17) && norB D.T D.V D.k2 (D.w 17) (D.w D.c) (D.w 18) && norB D.T D.V D.k3 (D.w 17) (D.w 18) (D.w 19) &&
  allE D.T D.V D.P D.W 0 D.W

/-- **All inner products of the 20 rays are near the table.** -/
theorem approx {D : Dat} (h : apB D = true) {u : ℝ} (h0 : 0 ≤ u) (h2 : u ≤ 2) (h1 : (D.A : ℝ) ≤ 2 ^ 120 * u) (h1' : 2 ^ 120 * u ≤ D.A + 1) :
    ∀ i < 20, ∀ j < 20, Nr (form u (zz D u i) (zz D u j)) (ent D.P i j) := by
  simp only [apB, Bool.and_eq_true, beqT, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨l, la⟩, lb⟩, lc⟩, sm⟩, nT⟩, nV⟩, bT⟩, bV⟩, r⟩, n1⟩, n2⟩, n3⟩, all⟩ := h
  have hT := nearB_ev h0 h2 h1 h1' nT
  have hV := nearB_ev h0 h2 h1 h1' nV
  have eT : ((2 ^ 20 : ℤ) : ℝ) / 2 ^ 20 * pev pT u = u ^ 2 - 1 := by simp only [pT, pev]; push_cast; ring
  have eV : ((2 ^ 20 : ℤ) : ℝ) / 2 ^ 20 * pev pV u = 1 + u - u ^ 2 := by simp only [pV, pev]; push_cast; ring
  rw [eT] at hT; rw [eV] at hV
  have two : ∀ {a : ℤ}, Nat.ble a.natAbs (2 ^ 111) = true → |(a : ℝ) / 2 ^ 110| ≤ 2 := fun h => by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 110 by positivity), div_le_iff₀ (by positivity)]
    exact (natAbs_le h).trans (le_of_eq (by norm_num))
  have T1 := two bT; have V1 := two bV
  have s : ∀ i < 20, small (D.w i) = true := fun i hi => List.all_eq_true.1 sm _ (by
    unfold Dat.w; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
  have mono : ∀ {ε δ : ℝ} {v w}, ε ≤ δ → Ap ε v w → Ap δ v w := fun h k => ⟨k.1.trans h, k.2.1.trans h, k.2.2.trans h⟩
  have R : ∀ i < 17, Ap (1 / 2 ^ 100) (((D.n.getD i 0 : ℝ) / 2 ^ 20) • rv u i) (D.w i) := fun i hi => raysB_ev h0 h2 h1 h1' 17 _ _ _ r i hi
  have a1 := norB_ev le_rfl (by norm_num) hT hV T1 V1 n1 (s _ (by omega)) (s _ (by omega)) (R _ la) (R _ lb)
  have w1 : (1 : ℝ) / 2 ^ 100 ≤ 2 ^ 17 * (1 / 2 ^ 100) := by norm_num
  have w2 : (2 : ℝ) ^ 17 * (1 / 2 ^ 100) ≤ 2 ^ 17 * (2 ^ 17 * (1 / 2 ^ 100)) := by norm_num
  have a2 := norB_ev w1 (by norm_num) (hT.trans w1) (hV.trans w1) T1 V1 n2 (s _ (by omega)) (s _ (by omega)) a1 (mono w1 (R _ lc))
  have a3 := norB_ev (w1.trans w2) (by norm_num) (hT.trans (w1.trans w2)) (hV.trans (w1.trans w2)) T1 V1 n3 (s _ (by omega)) (s _ (by omega)) (mono w2 a1) a2
  have w3 : (2 : ℝ) ^ 17 * (2 ^ 17 * (1 / 2 ^ 100)) ≤ 1 / 2 ^ 49 := by norm_num
  have w4 : (2 : ℝ) ^ 17 * (2 ^ 17 * (2 ^ 17 * (1 / 2 ^ 100))) ≤ 1 / 2 ^ 49 := by norm_num
  have Z : ∀ i < 20, Ap (1 / 2 ^ 49) (zz D u i) (D.w i) := fun i hi => by
    unfold zz
    by_cases h17 : i < 17
    · rw [if_pos h17]; exact mono ((w1.trans w2).trans w3) (R i h17)
    by_cases e17 : i = 17
    · subst e17; rw [if_neg (by norm_num), if_pos rfl]; exact mono (w2.trans w3) a1
    by_cases e18 : i = 18
    · subst e18; rw [if_neg (by norm_num), if_neg (by norm_num), if_pos rfl]; exact mono w3 a2
    · obtain rfl : i = 19 := by omega
      rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]; exact mono w4 a3
  intro i hi j hj
  have e := allE_ev all i (by omega) j (by omega)
  rw [zero_add] at e
  have w0 := (w1.trans w2).trans w3
  exact entB_ev (by positivity) le_rfl (hT.trans w0) (hV.trans w0) T1 V1 (s i hi) (s j hj) (Z i hi) (Z j hj) e

end FourLoose
