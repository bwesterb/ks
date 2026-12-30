import FiveUntouched.Choose

/-!
# Boxes, tables, and the count over several orders
-/

open Classical

namespace FiveUntouched
namespace Chk

open Lean Elab Tactic Meta in
/-- Proves `a = true` by letting the kernel compute `a` (the proof term is `Eq.refl true`). -/
elab "kernel_refl" : tactic => do
  let g ← getMainGoal
  let some (ty, _, b) := (← whnfR (← instantiateMVars (← g.getType))).eq? | throwError "no equation"
  g.assign (mkApp2 (mkConst ``Eq.refl [levelOne]) ty b)

/-- The unit of the fixed-point bounds. -/
def S : ℕ := 1073741824

/-- `lo i ≤ f i * S ≤ hi i`. -/
def Bd : List ℝ → List (ℕ × ℕ) → Prop
  | x :: f, q :: b => (q.1 : ℝ) ≤ x * S ∧ x * S ≤ q.2 ∧ Bd f b
  | [], [] => True
  | _, _ => False

theorem S_pos : (0 : ℝ) < S := by norm_num [S]

/-- Can the monomial (`p` above, `n` below the bar) be 1 in the box `b`?  Common factors are cancelled on the way.
`x1, y2` are lower and upper bound of the upper part, `y1, x2` of the lower part, times one power of `S`. -/
def pz (b : List (ℕ × ℕ)) : List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  List.rec (fun _ _ x1 x2 y1 y2 => Bool.rec false (Nat.ble y1 y2) (Nat.ble x1 x2))
    (fun q _ ih p n x1 x2 y1 y2 =>
      Bool.rec
        (ih (tl p) (tl n) (Nat.mul x1 (Nat.pow 1073741824 (Nat.sub (hd n) (hd p)))) (Nat.mul x2 (Nat.pow q.2 (Nat.sub (hd n) (hd p))))
          (Nat.mul y1 (Nat.pow q.1 (Nat.sub (hd n) (hd p)))) (Nat.mul y2 (Nat.pow 1073741824 (Nat.sub (hd n) (hd p)))))
        (ih (tl p) (tl n) (Nat.mul x1 (Nat.pow q.1 (Nat.sub (hd p) (hd n)))) (Nat.mul x2 (Nat.pow 1073741824 (Nat.sub (hd p) (hd n))))
          (Nat.mul y1 (Nat.pow 1073741824 (Nat.sub (hd p) (hd n)))) (Nat.mul y2 (Nat.pow q.2 (Nat.sub (hd p) (hd n)))))
        (Nat.ble (hd n) (hd p))) b

theorem pv_hd (x : ℝ) (f : List ℝ) (a : List ℕ) : pv (x :: f) a = x ^ hd a * pv f (tl a) := by
  cases a with
  | nil => show (1 : ℝ) = x ^ 0 * pv f []; rw [pv_nil]; simp
  | cons n a => rfl

theorem pz_sound : ∀ {f : List ℝ} {b : List (ℕ × ℕ)}, Pos f → Bd f b → ∀ (p n : List ℕ) (x1 x2 y1 y2 : ℕ) (P N : ℝ),
    (x1 : ℝ) ≤ P → P ≤ y2 → (y1 : ℝ) ≤ N → N ≤ x2 → P * pv f p = N * pv f n → pz b p n x1 x2 y1 y2 = true := by
  intro f
  induction f with
  | nil =>
    intro b _ hb p n x1 x2 y1 y2 P N h1 h2 h3 h4 h
    match b, hb with
    | [], _ =>
      simp only [pv, mul_one] at h
      subst h
      have a1 : Nat.ble x1 x2 = true := by rw [Nat.ble_eq]; exact_mod_cast h1.trans h4
      have a2 : Nat.ble y1 y2 = true := by rw [Nat.ble_eq]; exact_mod_cast h3.trans h2
      show Bool.rec false (Nat.ble y1 y2) (Nat.ble x1 x2) = true
      rw [a1, a2]
  | cons x f ih =>
    intro b hf hb p n x1 x2 y1 y2 P N h1 h2 h3 h4 h
    match b, hb with
    | q :: b, ⟨q1, q2, hb⟩ =>
      have x0 := hf x (by simp)
      have hS := S_pos
      have P0 : 0 ≤ P := (Nat.cast_nonneg _).trans h1
      have N0 : 0 ≤ N := (Nat.cast_nonneg _).trans h3
      have xS : 0 ≤ x * S := by positivity
      rw [pv_hd, pv_hd] at h
      have IH := fun a b c d e f' g i => ih (fun y hy => hf y (by simp [hy])) hb (tl p) (tl n) a b c d e f' g i
      show Bool.rec (pz b _ _ _ _ _ _) (pz b _ _ _ _ _ _) (Nat.ble (hd n) (hd p)) = true
      cases hc : Nat.ble (hd n) (hd p)
      · have hlt : hd p ≤ hd n := by
          by_contra h5
          have : hd n ≤ hd p := by omega
          rw [← Nat.ble_eq, hc] at this; simp at this
        obtain ⟨d, hd'⟩ := Nat.exists_eq_add_of_le hlt
        have e : Nat.sub (hd n) (hd p) = d := by show hd n - hd p = d; omega
        rw [hd', pow_add] at h
        have xp : x ^ hd p ≠ 0 := (pow_pos x0 _).ne'
        show pz b _ _ _ _ _ _ = true
        rw [e]
        refine IH _ _ _ _ (P * (S : ℝ) ^ d) (N * (x * S) ^ d) ?_ ?_ ?_ ?_ ?_
        · show ((x1 * S ^ d : ℕ) : ℝ) ≤ _; push_cast; exact mul_le_mul_of_nonneg_right h1 (by positivity)
        · show _ ≤ ((y2 * S ^ d : ℕ) : ℝ); push_cast; exact mul_le_mul_of_nonneg_right h2 (by positivity)
        · show ((y1 * q.1 ^ d : ℕ) : ℝ) ≤ _; push_cast
          exact mul_le_mul h3 (pow_le_pow_left₀ (Nat.cast_nonneg _) q1 d) (by positivity) N0
        · show _ ≤ ((x2 * q.2 ^ d : ℕ) : ℝ); push_cast
          exact mul_le_mul h4 (pow_le_pow_left₀ xS q2 d) (by positivity) (Nat.cast_nonneg _)
        · apply mul_left_cancel₀ xp
          rw [mul_pow]
          linear_combination ((S : ℝ) ^ d) * h
      · rw [Nat.ble_eq] at hc
        obtain ⟨d, hd'⟩ := Nat.exists_eq_add_of_le hc
        have e : Nat.sub (hd p) (hd n) = d := by show hd p - hd n = d; omega
        rw [hd', pow_add] at h
        have xp : x ^ hd n ≠ 0 := (pow_pos x0 _).ne'
        show pz b _ _ _ _ _ _ = true
        rw [e]
        refine IH _ _ _ _ (P * (x * S) ^ d) (N * (S : ℝ) ^ d) ?_ ?_ ?_ ?_ ?_
        · show ((x1 * q.1 ^ d : ℕ) : ℝ) ≤ _; push_cast
          exact mul_le_mul h1 (pow_le_pow_left₀ (Nat.cast_nonneg _) q1 d) (by positivity) P0
        · show _ ≤ ((y2 * q.2 ^ d : ℕ) : ℝ); push_cast
          exact mul_le_mul h2 (pow_le_pow_left₀ xS q2 d) (by positivity) (Nat.cast_nonneg _)
        · show ((y1 * S ^ d : ℕ) : ℝ) ≤ _; push_cast; exact mul_le_mul_of_nonneg_right h3 (by positivity)
        · show _ ≤ ((x2 * S ^ d : ℕ) : ℝ); push_cast; exact mul_le_mul_of_nonneg_right h4 (by positivity)
        · apply mul_left_cancel₀ xp
          rw [mul_pow]
          linear_combination ((S : ℝ) ^ d) * h

def allz : List ℕ → Bool
  | [] => true
  | x :: a => x == 0 && allz a

theorem allz_pv {f : List ℝ} : ∀ {a : List ℕ}, allz a = true → pv f a = 1 := by
  induction f with
  | nil => intros; rfl
  | cons x f ih =>
    intro a h
    cases a with
    | nil => rfl
    | cons n a =>
      simp only [allz, Bool.and_eq_true, beq_iff_eq] at h
      simp only [pv, h.1, ih h.2, pow_zero, one_mul]

/-- A power of `r (1 + t)`. -/
def hlf (p n : List ℕ) : Bool := match p with
  | x :: 0 :: 0 :: y :: r => x == y && allz r && allz n
  | _ => false

theorem hlf_val {x0 x1 x2 x3 : ℝ} {f : List ℝ} {p n : List ℕ} (h : hlf p n = true) :
    pv (x0 :: x1 :: x2 :: x3 :: f) p = (x0 * x3) ^ p.headI ∧ pv (x0 :: x1 :: x2 :: x3 :: f) n = 1 := by
  unfold hlf at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    exact ⟨by simp only [pv, allz_pv h1, List.headI, mul_pow]; ring, allz_pv h2⟩
  · simp at h

def hd0 : List ℕ → Bool
  | [] => false
  | x :: _ => !(x == 0)

/-- A nonzero power of `r (1 + t)`? -/
def isH (a : Mono) : Bool :=
  let p := sub a.1 a.2
  let n := sub a.2 a.1
  (hd0 p && hlf p n) || (hd0 n && hlf n p)

/-- Can the monomial be 1 in the box?  `nh`: `r (1 + t) ≠ 1` is known. -/
def possB (b : List (ℕ × ℕ)) (nh : Bool) (a : Mono) : Bool :=
  pz b a.1 a.2 1 1 1 1 && !(nh && (Nat.beq (hd (tl a.1)) (hd (tl a.2)) && isH a))

def unitB (a : Mono) : Bool :=
  let p := sub a.1 a.2
  let n := sub a.2 a.1
  (allz p && allz n) || hlf p n || hlf n p

section
variable {x0 x1 x2 x3 : ℝ} {f : List ℝ}

theorem hd0_ne {p : List ℕ} (h : hd0 p = true) : p.headI ≠ 0 := by
  cases p with
  | nil => simp [hd0] at h
  | cons x p => simpa [hd0] using h

theorem pow_ne_one' {y : ℝ} (hy : 0 < y) (h1 : y ≠ 1) {n : ℕ} (hn : n ≠ 0) : y ^ n ≠ 1 := fun h =>
  h1 ((pow_eq_one_iff_of_nonneg hy.le hn).1 h)

theorem possB_sound {b : List (ℕ × ℕ)} {nh : Bool} (hf : Pos (x0 :: x1 :: x2 :: x3 :: f)) (hb : Bd (x0 :: x1 :: x2 :: x3 :: f) b)
    (hn : nh = true → x0 * x3 ≠ 1) (a : Mono) (h : val (x0 :: x1 :: x2 :: x3 :: f) a = 1) : possB b nh a = true := by
  have y0 : 0 < x0 * x3 := mul_pos (hf x0 (by simp)) (hf x3 (by simp))
  unfold possB
  rw [Bool.and_eq_true]
  constructor
  · unfold val at h
    rw [div_eq_one_iff_eq (pv_pos hf _).ne'] at h
    exact pz_sound hf hb _ _ 1 1 1 1 1 1 (by simp) (by simp) (by simp) (by simp) (by rw [h])
  · rw [Bool.not_eq_true', ← Bool.not_eq_true]
    intro h1
    simp only [Bool.and_eq_true, isH, Bool.or_eq_true] at h1
    rw [← val_red hf] at h
    unfold val red at h
    rw [div_eq_one_iff_eq (pv_pos hf _).ne'] at h
    simp only at h
    obtain ⟨h1, -, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := h1
    · obtain ⟨k1, k2⟩ := hlf_val (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (f := f) h3
      rw [k1, k2] at h
      exact pow_ne_one' y0 (hn h1) (hd0_ne h2) h
    · obtain ⟨k1, k2⟩ := hlf_val (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (f := f) h3
      rw [k1, k2] at h
      exact pow_ne_one' y0 (hn h1) (hd0_ne h2) h.symm

theorem unitB_sound (hf : Pos (x0 :: x1 :: x2 :: x3 :: f)) (h1 : x0 * x3 = 1) (a : Mono) (h : unitB a = true) :
    val (x0 :: x1 :: x2 :: x3 :: f) a = 1 := by
  rw [← val_red hf]
  unfold val red
  unfold unitB at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (⟨h2, h3⟩ | h2) | h2
  · simp only [allz_pv h2, allz_pv h3, div_one]
  · obtain ⟨k1, k2⟩ := hlf_val (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (f := f) h2
    simp only [k1, k2, h1, one_pow, div_one]
  · obtain ⟨k1, k2⟩ := hlf_val (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (f := f) h2
    simp only [k1, k2, h1, one_pow, div_one]
end

/-! ### Tables -/

def un : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => 0 :: un k
/-- The factor `k` : 0 `r`, 1 `t`, 2 `1+r`, 3 `1+t`, 4 `1+rt`, 5 `1+r+rt`. -/
def u (k : ℕ) : Mono := (un k, [])
def NN (i : Fin 3) : Mono := if i = 0 then ([], []) else if i = 1 then u 0 else mul (u 0) (u 1)
def MM (i : Fin 3) : Mono := if i = 0 then mul (u 0) (u 3) else if i = 1 then u 4 else u 2

def GG (o : Fin 3) (l : Fin 4) : Mono := mul (MM (idx o l)) (inv (NN (idx o l)))
def DD (o : Fin 3) (l l' : Fin 4) : Mono :=
  if (l = 0 ∧ l' = 1) ∨ (l = 1 ∧ l' = 0) then mul (mul (NN (o + 2)) (u 5)) (inv (mul (MM o) (MM (o + 1))))
  else if (l = 0 ∧ l' = 2) ∨ (l = 2 ∧ l' = 0) then mul (mul (NN o) (NN (o + 2))) (inv (mul (MM o) (MM (o + 2))))
  else mul (mul (NN o) (u 5)) (inv (mul (MM (o + 1)) (MM (o + 2))))

/-- The six factors. -/
noncomputable def ff (c : Fin 3 → ℝ) (e : List ℝ) : List ℝ :=
  (c 1 / c 0) :: (c 2 / c 1) :: (1 + c 1 / c 0) :: (1 + c 2 / c 1) :: (1 + c 1 / c 0 * (c 2 / c 1)) ::
    (1 + c 1 / c 0 + c 1 / c 0 * (c 2 / c 1)) :: e

section
variable {c : Fin 3 → ℝ} (hc : Heights c) {e : List ℝ} (he : Pos e)
include hc

theorem half_prod : c 1 / c 0 * (1 + c 2 / c 1) = 1 ↔ c 0 = 1 / 2 := by
  have h0 := hc.pos 0; have h1 := hc.pos 1; have s := hc.sum
  have : c 1 / c 0 * (1 + c 2 / c 1) = (c 1 + c 2) / c 0 := by field_simp
  rw [this, div_eq_one_iff_eq h0.ne']
  constructor <;> intro h <;> linarith

include he

theorem ff_pos : Pos (ff c e) := by
  have h0 := hc.pos 0; have h1 := hc.pos 1; have h2 := hc.pos 2
  intro x hx
  unfold ff at hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | hx
  all_goals first | positivity | exact he x hx

theorem val_NN (i : Fin 3) : val (ff c e) (NN i) = c i / c 0 := by
  have h0 := (hc.pos 0).ne'; have h1 := (hc.pos 1).ne'
  have hf := ff_pos hc he
  fin_cases i
  · show val _ ([], []) = c 0 / c 0; rw [div_self h0]; simp [val, pv_nil]
  · show val _ (u 0) = c 1 / c 0; simp [val, pv_nil, u, un, ff, pv]
  · show val _ (mul (u 0) (u 1)) = c 2 / c 0; rw [val_mul hf]; simp [val, pv_nil, u, un, ff, pv]; field_simp

theorem val_MM (i : Fin 3) : val (ff c e) (MM i) = (1 - c i) / c 0 := by
  have h0 := (hc.pos 0).ne'; have h1 := (hc.pos 1).ne'; have s := hc.sum
  have hf := ff_pos hc he
  fin_cases i
  · show val _ (mul (u 0) (u 3)) = (1 - c 0) / c 0; rw [val_mul hf]; simp [val, pv_nil, u, un, ff, pv]; field_simp; linarith
  · show val _ (u 4) = (1 - c 1) / c 0; simp [val, pv_nil, u, un, ff, pv]; field_simp; linarith
  · show val _ (u 2) = (1 - c 2) / c 0; simp [val, pv_nil, u, un, ff, pv]; field_simp; linarith

theorem val_F : val (ff c e) (u 5) = 1 / c 0 := by
  have h0 := (hc.pos 0).ne'; have h1 := (hc.pos 1).ne'; have s := hc.sum
  simp [val, pv_nil, u, un, ff, pv]; field_simp; linarith

omit he in
theorem m_pos (i : Fin 3) : 0 < 1 - c i := by
  have h0 := hc.pos 0; have h1 := hc.pos 1; have h2 := hc.pos 2; have s := hc.sum
  fin_cases i
  · show 0 < 1 - c 0; linarith
  · show 0 < 1 - c 1; linarith
  · show 0 < 1 - c 2; linarith

theorem val_GG (o : Fin 3) (l : Fin 4) : hn c o l = val (ff c e) (GG o l) := by
  have hf := ff_pos hc he
  have h0 := (hc.pos 0).ne'; have h1 := (hc.pos (idx o l)).ne'
  unfold GG hn
  rw [val_mul hf, val_inv, val_NN hc he, val_MM hc he]; field_simp

theorem val_DD (g : Fin 3) (x : ℝ) (side : Fin 2) (o : Fin 3) {l l' : Fin 4} (h3 : l ≠ 3) (h3' : l' ≠ 3) :
    dc c g x side o l l' = val (ff c e) (DD o l l') := by
  have hf := ff_pos hc he
  have h0 := (hc.pos 0).ne'
  have m0 := (m_pos hc o).ne'; have m1 := (m_pos hc (o + 1)).ne'; have m2 := (m_pos hc (o + 2)).ne'
  unfold dc DD
  rw [ite_eq_right h3, ite_eq_right h3']
  split_ifs <;> simp only [val_mul hf, val_inv, val_NN hc he, val_MM hc he, val_F hc he] <;> field_simp
end

/-! ### Several orders -/

def upd : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | 0, v, x :: a => mx x v :: a
  | k + 1, v, x :: a => x :: upd k v a

def updL : List ℕ → List ℕ → List ℕ → List ℕ
  | k :: ks, v :: vs, a => updL ks vs (upd k v a)
  | _, _, a => a

def jn (T : ℕ) : List (List ℕ × List (List ℕ)) → List ℕ → Bool
  | [], a => Nat.ble (T + 1) (tot a)
  | (ks, V) :: r, a => bif Nat.ble (T + 1) (tot a) then true else V.all fun v => jn T r (updL ks v a)

def DomN : (ℕ → ℕ) → List ℕ → Prop
  | _, [] => True
  | n, x :: a => x ≤ n 0 ∧ DomN (fun k => n (k + 1)) a

theorem upd_dom : ∀ {a : List ℕ} {n : ℕ → ℕ} {k v : ℕ}, DomN n a → v ≤ n k → DomN n (upd k v a) := by
  intro a
  induction a with
  | nil => intro n k v h _; cases k <;> exact h
  | cons x a ih =>
    intro n k v h hv
    cases k with
    | zero => exact ⟨by rw [mx_eq]; exact Nat.max_le.2 ⟨h.1, hv⟩, h.2⟩
    | succ k => exact ⟨h.1, ih h.2 hv⟩

theorem updL_dom {n : ℕ → ℕ} : ∀ {ks vs a : List ℕ}, DomN n a → List.Forall₂ (fun v k => v ≤ n k) vs ks → DomN n (updL ks vs a) := by
  intro ks
  induction ks with
  | nil => intro vs a h _; exact h
  | cons k ks ih =>
    intro vs a h hv
    cases hv with
    | cons h1 h2 => exact ih (upd_dom h h1) h2

theorem upd_len : ∀ {a : List ℕ} {k v : ℕ}, (upd k v a).length = a.length := by
  intro a
  induction a with
  | nil => intro k v; cases k <;> rfl
  | cons x a ih => intro k v; cases k <;> simp [upd, ih]
theorem updL_len : ∀ {ks vs a : List ℕ}, (updL ks vs a).length = a.length := by
  intro ks
  induction ks with
  | nil => intros; rfl
  | cons k ks ih => intro vs a; cases vs with
    | nil => rfl
    | cons v vs => simp only [updL, ih, upd_len]

theorem domN_tot : ∀ {a : List ℕ} {n : ℕ → ℕ}, DomN n a → tot a ≤ ∑ k ∈ Finset.range a.length, n k := by
  intro a
  induction a with
  | nil => intro n _; simp [tot]
  | cons x a ih =>
    intro n h
    rw [List.length_cons, Finset.sum_range_succ']
    have := ih h.2
    have := h.1
    show x + tot a ≤ _; omega

theorem jn_sound {T : ℕ} {n : ℕ → ℕ} : ∀ {todo : List (List ℕ × List (List ℕ))} {a : List ℕ}, jn T todo a = true → DomN n a →
    (∀ p ∈ todo, ∃ v ∈ p.2, List.Forall₂ (fun v k => v ≤ n k) v p.1) → T + 1 ≤ ∑ k ∈ Finset.range a.length, n k := by
  intro todo
  induction todo with
  | nil =>
    intro a h ha _
    simp only [jn, Nat.ble_eq] at h
    exact h.trans (domN_tot ha)
  | cons p r ih =>
    obtain ⟨ks, V⟩ := p
    intro a h ha hp
    simp only [jn, Bool.cond_eq_ite] at h
    split_ifs at h with h1
    · rw [Nat.ble_eq] at h1; exact h1.trans (domN_tot ha)
    · obtain ⟨v, hv, h2⟩ := hp _ (List.mem_cons_self ..)
      have := ih (List.all_eq_true.1 h v hv) (updL_dom ha h2) fun q hq => hp q (List.mem_cons_of_mem _ hq)
      rwa [updL_len] at this

/-! ### Intervals -/

def B (a : ℝ) (l h : ℕ) : Prop := (l : ℝ) ≤ a * S ∧ a * S ≤ h

theorem B_one : B 1 S S := by unfold B; simp
theorem B_add {a b : ℝ} {l h l' h' : ℕ} (h1 : B a l h) (h2 : B b l' h') : B (a + b) (l + l') (h + h') := by
  unfold B at *; push_cast; rw [add_mul]; exact ⟨add_le_add h1.1 h2.1, add_le_add h1.2 h2.2⟩
theorem B_mul {a b : ℝ} {l h l' h' : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : B a l h) (h2 : B b l' h') :
    B (a * b) (l * l' / S) (h * h' / S + 1) := by
  have hS := S_pos
  unfold B at *
  have e : a * b * S = (a * S) * (b * S) / S := by field_simp
  rw [e]
  constructor
  · refine Nat.cast_div_le.trans ?_
    push_cast
    exact div_le_div_of_nonneg_right (mul_le_mul h1.1 h2.1 (Nat.cast_nonneg _) (by positivity)) hS.le
  · have h3 : (h * h' : ℕ) < (h * h' / S + 1) * S := by
      have := Nat.div_add_mod (h * h') S
      have := Nat.mod_lt (h * h') (show 0 < S by decide)
      rw [add_mul, mul_comm (_ / _)]; omega
    have h4 : ((h * h' : ℕ) : ℝ) < ((h * h' / S + 1 : ℕ) : ℝ) * S := by exact_mod_cast h3
    rw [div_le_iff₀ hS]
    refine le_trans ?_ h4.le
    push_cast
    exact mul_le_mul h1.2 h2.2 (by positivity) (Nat.cast_nonneg _)
theorem B_inv {a : ℝ} {l h : ℕ} (ha : 0 < a) (hl : 0 < l) (h1 : B a l h) : B a⁻¹ (S * S / h) (S * S / l + 1) := by
  have hS := S_pos
  unfold B at *
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hh : (0 : ℝ) < h := hl'.trans_le (h1.1.trans h1.2)
  have e : a⁻¹ * S = (S * S) / (a * S) := by field_simp
  rw [e]
  constructor
  · refine Nat.cast_div_le.trans ?_
    push_cast
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) h1.2
  · have h3 : S * S < (S * S / l + 1) * l := by
      have := Nat.div_add_mod (S * S) l
      have := Nat.mod_lt (S * S) hl
      rw [add_mul, mul_comm (_ / _)]; omega
    have h4 : ((S * S : ℕ) : ℝ) < ((S * S / l + 1 : ℕ) : ℝ) * l := by exact_mod_cast h3
    rw [div_le_iff₀ (by positivity)]
    push_cast at h4 ⊢
    exact h4.le.trans (mul_le_mul_of_nonneg_left h1.1 (by positivity))

/-- Bounds of the six factors. -/
def bx (rl rh tl th : ℕ) (e : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let m := Nat.div (Nat.mul rl tl) S
  let m' := Nat.succ (Nat.div (Nat.mul rh th) S)
  (rl, rh) :: (tl, th) :: (Nat.add S rl, Nat.add S rh) :: (Nat.add S tl, Nat.add S th) :: (Nat.add S m, Nat.add S m') ::
    (Nat.add (Nat.add S rl) m, Nat.add (Nat.add S rh) m') :: e

theorem bd_ff {c : Fin 3 → ℝ} (hc : Heights c) {rl rh tl th : ℕ} {e : List ℝ} {el : List (ℕ × ℕ)} (h1 : B (c 1 / c 0) rl rh)
    (h2 : B (c 2 / c 1) tl th) (he : Bd e el) : Bd (ff c e) (bx rl rh tl th el) := by
  have h0 := hc.pos 0; have h1' := hc.pos 1; have h2' := hc.pos 2
  have m := B_mul (by positivity) (by positivity) h1 h2
  have a1 := B_add B_one h1
  have a2 := B_add B_one h2
  have a3 := B_add B_one m
  have a4 := B_add a1 m
  exact ⟨h1.1, h1.2, h2.1, h2.2, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, he⟩

end Chk
end FiveUntouched
