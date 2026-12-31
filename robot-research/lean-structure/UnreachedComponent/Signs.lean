import UnreachedComponent.Hand

/-!
# The sign test of section 3

For a path `p, x, y, q` of right angles (`p = q` allowed) and `D(x, y, p) = sign det(x, y, p)`:  `sign (p · q) = - D(x, y, p) D(y, x, q)`, `D(x, y, p) = - D(x, p, y)`.
A certificate is a list of paths whose equations add up to a contradiction modulo 2.
-/

namespace UnreachedComponent.Signs

open Hand

def det (x y p : Fin 3 → ℝ) : ℝ := dt (crs x y) p

theorem det_swap (x y p : Fin 3 → ℝ) : det x p y = -det x y p := by unfold det dt crs; simp; ring

/-- The equation of a path. -/
theorem path {x y p q : Fin 3 → ℝ} (h1 : dt x y = 0) (h2 : dt x p = 0) (h3 : dt y q = 0) : dt p q * (dt x x * dt y y) = -(det x y p * det y x q) := by
  unfold det
  simp only [crs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, dt] at *
  linear_combination ((x 0 * y 0 + x 1 * y 1 + x 2 * y 2) * (p 0 * q 0 + p 1 * q 1 + p 2 * q 2) - (y 0 * p 0 + y 1 * p 1 + y 2 * p 2) * (x 0 * q 0 + x 1 * q 1 + x 2 * q 2)) * h1 +
    ((x 0 * q 0 + x 1 * q 1 + x 2 * q 2) * (y 0 * y 0 + y 1 * y 1 + y 2 * y 2) - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) * (y 0 * q 0 + y 1 * q 1 + y 2 * q 2)) * h2 +
    (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) * (y 0 * p 0 + y 1 * p 1 + y 2 * p 2) * h3

theorem dt_self {x : Fin 3 → ℝ} (h : x ≠ 0) : 0 < dt x x := by
  by_contra hn
  refine h (ext3 ?_ ?_ ?_) <;> unfold dt at hn <;> simp only [Pi.zero_apply] <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

theorem det_ne {x y p : Fin 3 → ℝ} (h1 : dt x y = 0) (h2 : dt x p = 0) (h0 : x ≠ 0) (hc : crs y p ≠ 0) : det x y p ≠ 0 := fun h => by
  have e : det x y p ^ 2 = dt x x * dt (crs y p) (crs y p) := by
    unfold det
    simp only [crs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, dt] at *
    linear_combination (-(x 0 * y 0 + x 1 * y 1 + x 2 * y 2) * (p 0 * p 0 + p 1 * p 1 + p 2 * p 2) + (y 0 * p 0 + y 1 * p 1 + y 2 * p 2) * (x 0 * p 0 + x 1 * p 1 + x 2 * p 2)) * h1 +
      ((x 0 * y 0 + x 1 * y 1 + x 2 * y 2) * (y 0 * p 0 + y 1 * p 1 + y 2 * p 2) - (x 0 * p 0 + x 1 * p 1 + x 2 * p 2) * (y 0 * y 0 + y 1 * y 1 + y 2 * y 2)) * h2
  rw [h] at e
  have := mul_pos (dt_self h0) (dt_self hc)
  linarith

/-! ### Certificates -/

/-- `w` places labels below 32 with the right angles `L` (codes `32 i + j`, both orders); labels from `n` on have positive mutual products. -/
structure Placed (n : ℕ) (L : List ℕ) (w : ℕ → Fin 3 → ℝ) : Prop where
  edge : ∀ i j, j < 32 → 32 * i + j ∈ L → dt (w i) (w j) = 0 ∧ w i ≠ 0
  apart : ∀ x y p, y < 32 → p < 32 → 32 * x + y ∈ L → 32 * x + p ∈ L → y ≠ p → crs (w y) (w p) ≠ 0
  pos : ∀ p q, n ≤ p → n ≤ q → p ∈ L.map (· / 32) → q ∈ L.map (· / 32) → 0 < dt (w p) (w q)

def dcode (x y p : ℕ) : ℕ := bif Nat.ble y p then 1024 * (x + 1) + 32 * y + p else 1024 * (x + 1) + 32 * p + y
def pcode (p q : ℕ) : ℕ := bif Nat.ble p q then 32 * p + q else 32 * q + p
def flip (y p : ℕ) : ℕ := bif Nat.ble y p then 0 else 1

/-- The unknowns of the equation of the path `p, x, y, q`. -/
def rowOf (n x y p q : ℕ) : ℕ := (2 ^ dcode x y p ^^^ 2 ^ dcode y x q) ^^^ bif Nat.beq p q || (Nat.ble n p && Nat.ble n q) then 0 else 2 ^ pcode p q

def goodPath (L : List ℕ) (x y p q : ℕ) : Bool :=
  (Nat.blt x 32 && (Nat.blt y 32 && (Nat.blt p 32 && Nat.blt q 32))) && (L.any (Nat.beq (32 * x + y)) && (L.any (Nat.beq (32 * y + x)) && (L.any (Nat.beq (32 * x + p)) &&
    (L.any (Nat.beq (32 * p + x)) && (L.any (Nat.beq (32 * y + q)) && (L.any (Nat.beq (32 * q + y)) && (!Nat.beq y p && !Nat.beq x q)))))))

def refutes (n : ℕ) (L : List ℕ) (C : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  C.all (fun c => goodPath L c.1 c.2.1 c.2.2.1 c.2.2.2) && (Nat.beq (C.foldr (fun c r => rowOf n c.1 c.2.1 c.2.2.1 c.2.2.2 ^^^ r) 0) 0 &&
    Nat.beq (C.foldr (fun c r => 1 + flip c.2.1 c.2.2.1 + flip c.1 c.2.2.2 + r) 0 % 2) 1)

/-- The sign as an element of `ZMod 2`. -/
noncomputable def sg (r : ℝ) : ZMod 2 := if r < 0 then 1 else 0

theorem sg_neg {r : ℝ} (h : r ≠ 0) : sg (-r) = sg r + 1 := by
  unfold sg
  rcases lt_or_gt_of_ne h with h | h
  · rw [ite_eq_right (by linarith), ite_eq_left h]; rfl
  · rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]; rfl

theorem sg_prod {a b c k : ℝ} (hk : 0 < k) (h : a * k = -(b * c)) (hb : b ≠ 0) (hc : c ≠ 0) : sg b + sg c + sg a = 1 := by
  unfold sg
  rcases lt_or_gt_of_ne hb with b1 | b1 <;> rcases lt_or_gt_of_ne hc with c1 | c1
  · have : a < 0 := by have := mul_pos_of_neg_of_neg b1 c1; by_contra hn; nlinarith
    rw [ite_eq_left b1, ite_eq_left c1, ite_eq_left this]; rfl
  · have : ¬a < 0 := by have := mul_neg_of_neg_of_pos b1 c1; intro hn; nlinarith
    rw [ite_eq_left b1, ite_eq_right (by linarith), ite_eq_right this]; rfl
  · have : ¬a < 0 := by have := mul_neg_of_pos_of_neg b1 c1; intro hn; nlinarith
    rw [ite_eq_right (by linarith), ite_eq_left c1, ite_eq_right this]; rfl
  · have : a < 0 := by have := mul_pos b1 c1; by_contra hn; nlinarith
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left this]; rfl

noncomputable def var (w : ℕ → Fin 3 → ℝ) (i : ℕ) : ZMod 2 :=
  if i < 1024 then sg (dt (w (i / 32)) (w (i % 32))) else sg (det (w (i / 1024 - 1)) (w (i / 32 % 32)) (w (i % 32)))

noncomputable def val (w : ℕ → Fin 3 → ℝ) (m : ℕ) : ZMod 2 := ∑ i ∈ Finset.range 40000, if Nat.testBit m i then var w i else 0

theorem val_xor (w : ℕ → Fin 3 → ℝ) (a b : ℕ) : val w (a ^^^ b) = val w a + val w b := by
  unfold val
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.testBit_xor]
  have two : var w i + var w i = 0 := CharTwo.add_self_eq_zero _
  cases Nat.testBit a i <;> cases Nat.testBit b i <;> simp [two]

theorem val_zero (w : ℕ → Fin 3 → ℝ) : val w 0 = 0 := by simp [val]

theorem val_pow (w : ℕ → Fin 3 → ℝ) {k : ℕ} (h : k < 40000) : val w (2 ^ k) = var w k := by
  unfold val
  rw [Finset.sum_eq_single k]
  · simp [Nat.testBit_two_pow]
  · intro b _ hb
    rw [Nat.testBit_two_pow]; simp [Ne.symm hb]
  · intro hn; exact absurd (Finset.mem_range.2 h) hn

theorem dt_comm (u v : Fin 3 → ℝ) : dt u v = dt v u := by unfold dt; ring

theorem val_det (w : ℕ → Fin 3 → ℝ) {x y p : ℕ} (hx : x < 32) (hy : y < 32) (hp : p < 32) (h0 : det (w x) (w y) (w p) ≠ 0) :
    val w (2 ^ dcode x y p) = sg (det (w x) (w y) (w p)) + (flip y p : ZMod 2) := by
  have key : ∀ a b, a < 32 → b < 32 → val w (2 ^ (1024 * (x + 1) + 32 * a + b)) = sg (det (w x) (w a) (w b)) := fun a b ha hb => by
    rw [val_pow w (by omega)]
    unfold var
    rw [ite_eq_right (by omega), show (1024 * (x + 1) + 32 * a + b) / 1024 - 1 = x by omega, show (1024 * (x + 1) + 32 * a + b) / 32 % 32 = a by omega,
      show (1024 * (x + 1) + 32 * a + b) % 32 = b by omega]
  unfold dcode flip
  cases h : Nat.ble y p
  · simp only [Bool.cond_false, Nat.cast_one]
    rw [key p y hp hy, det_swap, sg_neg h0]
  · simp only [Bool.cond_true, Nat.cast_zero, add_zero]
    exact key y p hy hp

theorem val_dot (w : ℕ → Fin 3 → ℝ) {p q : ℕ} (hp : p < 32) (hq : q < 32) : val w (2 ^ pcode p q) = sg (dt (w p) (w q)) := by
  have key : ∀ a b, a < 32 → b < 32 → val w (2 ^ (32 * a + b)) = sg (dt (w a) (w b)) := fun a b ha hb => by
    rw [val_pow w (by omega)]
    unfold var
    rw [ite_eq_left (by omega), show (32 * a + b) / 32 = a by omega, show (32 * a + b) % 32 = b by omega]
  unfold pcode
  cases h : Nat.ble p q
  · rw [Bool.cond_false, key q p hq hp, dt_comm]
  · rw [Bool.cond_true]; exact key p q hp hq

/-- **A certificate refutes a placement.** -/
theorem sound {n : ℕ} {L : List ℕ} {C : List (ℕ × ℕ × ℕ × ℕ)} (h : refutes n L C = true) {w : ℕ → Fin 3 → ℝ} (P : Placed n L w) : False := by
  unfold refutes at h
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq, Nat.beq_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have mem : ∀ {k}, L.any (Nat.beq k) = true → k ∈ L := fun h => by
    obtain ⟨a, ha, e⟩ := List.any_eq_true.1 h; exact Nat.beq_eq.mp e ▸ ha
  -- every row
  have row : ∀ c ∈ C, val w (rowOf n c.1 c.2.1 c.2.2.1 c.2.2.2) = ((1 + flip c.2.1 c.2.2.1 + flip c.1 c.2.2.2 : ℕ) : ZMod 2) := by
    rintro ⟨x, y, p, q⟩ hc
    have g := h1 _ hc
    unfold goodPath at g
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at g
    obtain ⟨⟨x1, y1, p1, q1⟩, xy, yx, xp, px, yq, qy, n1, n2⟩ := g
    have n1' : y ≠ p := fun e => by rw [e, Nat.beq_refl] at n1; simp at n1
    have n2' : x ≠ q := fun e => by rw [e, Nat.beq_refl] at n2; simp at n2
    have xy := mem xy; have yx := mem yx; have xp := mem xp; have yq := mem yq; have px := mem px; have qy := mem qy
    have x0 := (P.edge _ _ y1 xy).2; have y0 := (P.edge _ _ x1 yx).2
    have d1 := det_ne (P.edge _ _ y1 xy).1 (P.edge _ _ p1 xp).1 x0 (P.apart _ _ _ y1 p1 xy xp n1')
    have d2 := det_ne (P.edge _ _ x1 yx).1 (P.edge _ _ q1 yq).1 y0 (P.apart _ _ _ x1 q1 yx yq n2')
    have eq := path (P.edge _ _ y1 xy).1 (P.edge _ _ p1 xp).1 (P.edge _ _ q1 yq).1
    have s := sg_prod (mul_pos (dt_self x0) (dt_self y0)) eq d1 d2
    have last : val w (bif Nat.beq p q || (Nat.ble n p && Nat.ble n q) then 0 else 2 ^ pcode p q) = sg (dt (w p) (w q)) := by
      cases h : Nat.beq p q || (Nat.ble n p && Nat.ble n q)
      · rw [Bool.cond_false]; exact val_dot w p1 q1
      · rw [Bool.cond_true, val_zero]
        have : 0 < dt (w p) (w q) := by
          rw [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.ble_eq] at h
          rcases h with rfl | ⟨a, b⟩
          · exact dt_self (P.edge _ _ x1 px).2
          · exact P.pos p q a b (List.mem_map.2 ⟨_, px, by omega⟩) (List.mem_map.2 ⟨_, qy, by omega⟩)
        unfold sg; rw [ite_eq_right (by linarith)]
    unfold rowOf
    simp only
    rw [val_xor, val_xor, last, val_det w x1 y1 p1 d1, val_det w y1 x1 q1 d2]
    push_cast
    linear_combination s
  have sum : ∀ D : List (ℕ × ℕ × ℕ × ℕ), (∀ c ∈ D, c ∈ C) → val w (D.foldr (fun c r => rowOf n c.1 c.2.1 c.2.2.1 c.2.2.2 ^^^ r) 0) =
      ((D.foldr (fun c r => 1 + flip c.2.1 c.2.2.1 + flip c.1 c.2.2.2 + r) 0 : ℕ) : ZMod 2) := by
    intro D
    induction D with
    | nil => intro _; simp [val_zero]
    | cons c D ih =>
      intro hD
      rw [List.foldr_cons, List.foldr_cons, val_xor, row c (hD c (by simp)), ih fun c hc => hD c (by simp [hc]), ← Nat.cast_add]
  have e := sum C fun _ h => h
  rw [h2, val_zero] at e
  have := (ZMod.natCast_eq_zero_iff _ 2).1 e.symm
  omega

end UnreachedComponent.Signs
