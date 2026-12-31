import SevenAndThree.Data
import ThirtyContacts.Exact

/-!
# The cubic field of 056bp23 and coordinates in it

`Triple` is `a + b t + c t^2` with integers and `t^3 + t^2 - t - 2 = 0`; `ev` evaluates it in any commutative ring with such a `t`.  `ev_zero`: over the reals only the zero triple vanishes.  So a dot
is zero exactly if its triple is zero (`Has.dot`), and it is certainly not zero if its residue modulo a prime is not zero (`Near.dot`).  `Has.cross`, `Near.cross`: the common perpendicular.
-/

open scoped InnerProductSpace
open TriangleRules ThirtyContacts

namespace SevenAndThree

/-- `a + b t + c t^2`. -/
abbrev Triple := ℤ × ℤ × ℤ

/-- Three coordinates. -/
abbrev Vec := Triple × Triple × Triple

def add (p q : Triple) : Triple := (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2)
def sub (p q : Triple) : Triple := (p.1 - q.1, p.2.1 - q.2.1, p.2.2 - q.2.2)
/-- Multiplication by `t`: `t^3 = 2 + t - t^2`. -/
def shift (p : Triple) : Triple := (2 * p.2.2, p.1 + p.2.2, p.2.1 - p.2.2)
def mul (p q : Triple) : Triple :=
  let r := p.2.2 * q.2.2
  let s := p.2.1 * q.2.2 + p.2.2 * q.2.1 - r
  (p.1 * q.1 + 2 * s, p.1 * q.2.1 + p.2.1 * q.1 + s + 2 * r, p.1 * q.2.2 + p.2.1 * q.2.1 + p.2.2 * q.1 + r - s)

/-- The dot for the metric `diag(t, t, 1)`. -/
def dot (p q : Vec) : Triple := add (shift (add (mul p.1 q.1) (mul p.2.1 q.2.1))) (mul p.2.2 q.2.2)

/-- The common perpendicular for that metric. -/
def cross (p q : Vec) : Vec := (sub (mul p.2.1 q.2.2) (mul p.2.2 q.2.1), sub (mul p.2.2 q.1) (mul p.1 q.2.2), shift (sub (mul p.1 q.2.1) (mul p.2.1 q.1)))

section ring
variable {R : Type*} [CommRing R] (t : R)

/-- The value of a triple. -/
def ev (p : Triple) : R := p.1 + p.2.1 * t + p.2.2 * t ^ 2

variable {t} (ht : t ^ 3 + t ^ 2 - t - 2 = 0)
theorem ev_add (p q : Triple) : ev t (add p q) = ev t p + ev t q := by simp only [ev, add]; push_cast; ring
theorem ev_sub (p q : Triple) : ev t (sub p q) = ev t p - ev t q := by simp only [ev, sub]; push_cast; ring
include ht
theorem ev_shift (p : Triple) : ev t (shift p) = t * ev t p := by simp only [ev, shift]; push_cast; linear_combination (-(p.2.2 : R)) * ht
theorem ev_mul (p q : Triple) : ev t (mul p q) = ev t p * ev t q := by
  simp only [ev, mul]; push_cast
  linear_combination (-(p.2.1 * q.2.2 + p.2.2 * q.2.1 - p.2.2 * q.2.2 + p.2.2 * q.2.2 * t : R)) * ht
theorem ev_dot (p q : Vec) : ev t (dot p q) = t * (ev t p.1 * ev t q.1 + ev t p.2.1 * ev t q.2.1) + ev t p.2.2 * ev t q.2.2 := by
  simp only [dot, ev_add, ev_shift ht, ev_mul ht]
end ring

/-- The norm of `a + b t + c t^2`. -/
def norm3 (a b c : ℤ) : ℤ := a * ((a + c) * (a - b + 2 * c) - (b - c) * (b + c)) - b * (2 * c * (a - b + 2 * c) - (b - c) * (2 * b - 2 * c)) + c * (2 * c * (b + c) - (a + c) * (2 * b - 2 * c))

theorem norm3_mod : ∀ a b c : ZMod 3, a * ((a + c) * (a - b + 2 * c) - (b - c) * (b + c)) - b * (2 * c * (a - b + 2 * c) - (b - c) * (2 * b - 2 * c)) + c * (2 * c * (b + c) - (a + c) * (2 * b - 2 * c)) = 0 →
    a = 0 ∧ b = 0 ∧ c = 0 := by decide

theorem norm3_zero (n : ℕ) : ∀ a b c : ℤ, a.natAbs + b.natAbs + c.natAbs ≤ n → norm3 a b c = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  induction n with
  | zero => intro a b c h _; omega
  | succ n ih =>
    intro a b c h N
    have k := congrArg (Int.cast : ℤ → ZMod 3) N
    simp only [norm3] at k; push_cast at k
    obtain ⟨ha, hb, hc⟩ := norm3_mod _ _ _ k
    obtain ⟨a, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).1 ha
    obtain ⟨b, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).1 hb
    obtain ⟨c, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c 3).1 hc
    push_cast at *
    by_cases z : a = 0 ∧ b = 0 ∧ c = 0
    · obtain ⟨rfl, rfl, rfl⟩ := z; simp
    · have := ih a b c (by omega) (by simp only [norm3] at N ⊢; linarith)
      exact absurd this z

/-- `X^3 + X^2 - X - 2` has no zero modulo 3, so a value `a + b t + c t^2` is zero only for the zero triple. -/
theorem ev_zero {t : ℝ} (ht : t ^ 3 + t ^ 2 - t - 2 = 0) {p : Triple} (h : ev t p = 0) : p = (0, 0, 0) := by
  obtain ⟨a, b, c⟩ := p
  simp only [ev] at h
  have N : norm3 a b c = 0 := by
    have : ((norm3 a b c : ℤ) : ℝ) = 0 := by
      simp only [norm3]; push_cast
      have r1 : (2 * c + (a + c) * t + (b - c) * t ^ 2 : ℝ) = 0 := by linear_combination t * h - (c : ℝ) * ht
      have r2 : (2 * b - 2 * c + (b + c) * t + (a - b + 2 * c) * t ^ 2 : ℝ) = 0 := by linear_combination t * r1 - (b - c : ℝ) * ht
      linear_combination ((a + c) * (a - b + 2 * c) - (b - c) * (b + c) : ℝ) * h - (b * (a - b + 2 * c) - c * (b + c) : ℝ) * r1 + (b * (b - c) - c * (a + c) : ℝ) * r2
    exact_mod_cast this
  obtain ⟨rfl, rfl, rfl⟩ := norm3_zero _ a b c (le_refl _) N
  rfl

/-! ### Rays with exact coordinates -/

variable {X Y Z : E} {t C : ℝ}

/-- The axes of 056bp23: the metric is `C diag(t, t, 1)`. -/
structure Cubic (X Y Z : E) (t C : ℝ) : Prop where
  axes : Axes X Y Z t (t ^ 2 - 1) C
  root : t ^ 3 + t ^ 2 - t - 2 = 0

/-- The ray `v` has the exact coordinates `p`. -/
def Has (X Y Z : E) (t : ℝ) (v : E) (p : Vec) : Prop := At X Y Z v (ev t p.1) (ev t p.2.1) (ev t p.2.2)

theorem Cubic.metric (h : Cubic X Y Z t C) (a b c a' b' c' : ℝ) : t * (t ^ 2 - 1) * (1 + t) * a * a' + t * b * b' + c * c' = t * (a * a' + b * b') + c * c' := by
  linear_combination (t * a * a') * h.root

theorem Has.dot (h : Cubic X Y Z t C) {v w : E} {p q : Vec} (hv : Has X Y Z t v p) (hw : Has X Y Z t w q) : ⟪v, w⟫_ℝ = 0 ↔ dot p q = (0, 0, 0) := by
  constructor
  · intro z
    have := h.axes.zero hv hw z
    rw [h.metric, ← ev_dot h.root] at this
    exact ev_zero h.root this
  · intro z
    obtain ⟨r, -, rfl⟩ := hv; obtain ⟨s, -, rfl⟩ := hw
    rw [real_inner_smul_left, real_inner_smul_right, h.axes.dot, h.metric, ← ev_dot h.root, z]
    simp [ev]

/-- **The common perpendicular** of two different rays with exact coordinates. -/
theorem Has.cross (h : Cubic X Y Z t C) {u v w : E} {p q : Vec} (hv : Has X Y Z t v p) (hw : Has X Y Z t w q) (u0 : u ≠ 0) (vw : LinearIndependent ℝ ![v, w]) (uv : ⟪u, v⟫_ℝ = 0) (uw : ⟪u, w⟫_ℝ = 0) :
    Has X Y Z t u (cross p q) := by
  have tp := h.axes.xpos
  have e1 : ev t (SevenAndThree.cross p q).1 = ev t p.2.1 * ev t q.2.2 - ev t p.2.2 * ev t q.2.1 := by simp only [SevenAndThree.cross, ev_sub, ev_mul h.root]
  have e2 : ev t (SevenAndThree.cross p q).2.1 = ev t p.2.2 * ev t q.1 - ev t p.1 * ev t q.2.2 := by simp only [SevenAndThree.cross, ev_sub, ev_mul h.root]
  have e3 : ev t (SevenAndThree.cross p q).2.2 = t * (ev t p.1 * ev t q.2.1 - ev t p.2.1 * ev t q.1) := by simp only [SevenAndThree.cross, ev_sub, ev_mul h.root, ev_shift h.root]
  unfold Has
  refine h.axes.step _ _ _ hv hw u0 vw uv uw ?_ ?_ ?_
  · -- the two rays would be parallel
    by_contra z; push Not at z
    rw [e1, e2, e3] at z
    obtain ⟨z1, z2, z3⟩ := z
    replace z3 := (mul_eq_zero.1 z3).resolve_left tp.ne'
    obtain ⟨r, r0, rfl⟩ := hv; obtain ⟨s, s0, rfl⟩ := hw
    generalize ev t p.1 = a at *; generalize ev t p.2.1 = b at *; generalize ev t p.2.2 = c at *
    generalize ev t q.1 = a' at *; generalize ev t q.2.1 = b' at *; generalize ev t q.2.2 = c' at *
    have dep : ∀ m n : ℝ, m * a = n * a' → m * b = n * b' → m * c = n * c' → m = 0 ∧ n = 0 := fun m n h1 h2 h3 => by
      have e : m • pt X Y Z a b c = n • pt X Y Z a' b' c' := by
        simp only [pt, smul_add, smul_smul, h1, h2, h3]
      have := LinearIndependent.pair_iff.1 vw (m * r⁻¹) (-(n * s⁻¹)) (by
        rw [smul_smul, smul_smul, neg_mul, neg_smul, mul_assoc, inv_mul_cancel₀ r0, mul_assoc, inv_mul_cancel₀ s0, mul_one, mul_one, e, add_neg_cancel])
      exact ⟨(mul_eq_zero.1 this.1).resolve_right (inv_ne_zero r0), (mul_eq_zero.1 (neg_eq_zero.1 this.2)).resolve_right (inv_ne_zero s0)⟩
    have k1 := dep a' a (by ring) (by linear_combination -z3) (by linear_combination z2)
    have k2 := dep b' b (by linear_combination z3) (by ring) (by linear_combination -z1)
    have k3 := dep c' c (by linear_combination -z2) (by linear_combination z1) (by ring)
    have := (dep 1 0 (by rw [k1.2]; ring) (by rw [k2.2]; ring) (by rw [k3.2]; ring)).1
    exact one_ne_zero this
  · rw [h.metric, e1, e2, e3]; ring
  · rw [h.metric, e1, e2, e3]; ring

/-! ### Residues -/

/-- Three residues. -/
abbrev Res := ℕ × ℕ × ℕ

def dotN (p q : Res) : ℕ := Nat.mod (Nat.add (Nat.mul rho (Nat.add (Nat.mul p.1 q.1) (Nat.mul p.2.1 q.2.1))) (Nat.mul p.2.2 q.2.2)) modulus

/-- `a b - c d` modulo the prime. -/
def det2 (a b c d : ℕ) : ℕ := Nat.mod (Nat.add (Nat.mul a b) (Nat.sub modulus (Nat.mod (Nat.mul c d) modulus))) modulus

def crossN (p q : Res) : Res := (det2 p.2.1 q.2.2 p.2.2 q.2.1, det2 p.2.2 q.1 p.1 q.2.2, Nat.mod (Nat.mul rho (det2 p.1 q.2.1 p.2.1 q.1)) modulus)

theorem rho_root : ((rho : ZMod modulus)) ^ 3 + (rho : ZMod modulus) ^ 2 - rho - 2 = 0 := by
  have : (((rho ^ 3 + rho ^ 2 : ℕ) : ZMod modulus)) = ((rho + 2 : ℕ) : ZMod modulus) := (ZMod.natCast_eq_natCast_iff _ _ _).2 (by decide +kernel)
  push_cast at this; linear_combination this

/-- `r` are the residues of `p`. -/
def IsRes (r : Res) (p : Vec) : Prop := (r.1 : ZMod modulus) = ev (rho : ZMod modulus) p.1 ∧ (r.2.1 : ZMod modulus) = ev (rho : ZMod modulus) p.2.1 ∧ (r.2.2 : ZMod modulus) = ev (rho : ZMod modulus) p.2.2

theorem cast_mod (n : ℕ) : ((Nat.mod n modulus : ℕ) : ZMod modulus) = n := ZMod.natCast_mod n modulus

theorem cast_det2 (a b c d : ℕ) : ((det2 a b c d : ℕ) : ZMod modulus) = a * b - c * d := by
  have le : c * d % modulus ≤ modulus := (Nat.mod_lt _ (by decide)).le
  rw [det2, cast_mod]
  change ((a * b + (modulus - c * d % modulus) : ℕ) : ZMod modulus) = _
  rw [Nat.cast_add, Nat.cast_sub le, ZMod.natCast_mod, ZMod.natCast_self]; push_cast; ring

theorem IsRes.dot {r s : Res} {p q : Vec} (h : IsRes r p) (k : IsRes s q) : ((dotN r s : ℕ) : ZMod modulus) = ev (rho : ZMod modulus) (SevenAndThree.dot p q) := by
  rw [ev_dot rho_root, ← h.1, ← h.2.1, ← h.2.2, ← k.1, ← k.2.1, ← k.2.2, dotN, cast_mod]
  change ((rho * (r.1 * s.1 + r.2.1 * s.2.1) + r.2.2 * s.2.2 : ℕ) : ZMod modulus) = _
  push_cast; ring

theorem IsRes.cross {r s : Res} {p q : Vec} (h : IsRes r p) (k : IsRes s q) : IsRes (crossN r s) (SevenAndThree.cross p q) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [crossN, SevenAndThree.cross, cast_det2, ev_sub, ev_mul rho_root, h.1, h.2.1, h.2.2, k.1, k.2.1, k.2.2]
  · simp only [crossN, SevenAndThree.cross, cast_det2, ev_sub, ev_mul rho_root, h.1, h.2.1, h.2.2, k.1, k.2.1, k.2.2]
  · simp only [crossN, SevenAndThree.cross, cast_mod, ev_sub, ev_mul rho_root, ev_shift rho_root]
    change ((rho * det2 r.1 s.2.1 r.2.1 s.1 : ℕ) : ZMod modulus) = _
    rw [Nat.cast_mul, cast_det2, h.1, h.2.1, k.1, k.2.1]

/-- The ray `v` has exact coordinates with the residues `r`. -/
def Near (X Y Z : E) (t : ℝ) (v : E) (r : Res) : Prop := ∃ p, Has X Y Z t v p ∧ IsRes r p

/-- A dot with a residue that is not zero is not zero. -/
theorem Near.dot (h : Cubic X Y Z t C) {v w : E} {r s : Res} (hv : Near X Y Z t v r) (hw : Near X Y Z t w s) (z : ⟪v, w⟫_ℝ = 0) : dotN r s = 0 := by
  obtain ⟨p, hp, rp⟩ := hv; obtain ⟨q, hq, rq⟩ := hw
  have e := rp.dot rq
  rw [(Has.dot h hp hq).1 z] at e
  simp only [ev, Int.cast_zero, zero_mul, add_zero] at e
  have := (ZMod.natCast_eq_zero_iff _ _).1 e
  exact Nat.eq_zero_of_dvd_of_lt this (Nat.mod_lt _ (by decide))

theorem Near.cross (h : Cubic X Y Z t C) {u v w : E} {r s : Res} (hv : Near X Y Z t v r) (hw : Near X Y Z t w s) (u0 : u ≠ 0) (vw : LinearIndependent ℝ ![v, w]) (uv : ⟪u, v⟫_ℝ = 0) (uw : ⟪u, w⟫_ℝ = 0) :
    Near X Y Z t u (crossN r s) := by
  obtain ⟨p, hp, rp⟩ := hv; obtain ⟨q, hq, rq⟩ := hw
  exact ⟨_, Has.cross h hp hq u0 vw uv uw, rp.cross rq⟩

end SevenAndThree
