import PrimeRetraction.Step

/-!
# At a single prime the whole graph retracts (math-model 110c): READ THIS

Rays are given by integer triples; `dot` is their scalar product.  `Short n`: `n` is 1, 2, 3, 5 or 6.  The 37 rays of `G` are the triples `x` with `Short (dot x x)`, up to sign.
`Family p x`: the squared length of `x` is `d p^(2 a)` with `d` one of the five numbers.
-/

open Finset

namespace PrimeRetraction

/-- The family of 110c, infinite for every prime. -/
def Family (p : ℤ) (x : Z3) : Prop := ∃ a : ℕ, ∃ d, Short d ∧ dot x x = d * p ^ (2 * a)

open Classical in
/-- The chosen step at a cell. -/
noncomputable def turn (p : ℤ) (K : Set Z3) : Z3 → Z3 := if h : ∃ T, Step p K T then h.choose else id

open Classical in
/-- Going down `a` levels. -/
noncomputable def red (p : ℤ) : ℕ → Z3 → Z3
  | 0, x => x
  | a + 1, x => if ∀ i, p ∣ x i then red p a fun i => x i / p else red p a (turn p (Cell p x) x)

/-- Every isotropic line has a step. -/
def Steps (p : ℤ) : Prop := ∀ x : Z3, p ^ 2 ∣ dot x x → (¬∀ i, p ∣ x i) → ∃ T, Step p (Cell p x) T

variable {p : ℤ}

theorem turn_step (H : Steps p) {x : Z3} (xx : p ^ 2 ∣ dot x x) (hx : ¬∀ i, p ∣ x i) : Step p (Cell p x) (turn p (Cell p x)) := by
  have h := H x xx hx
  unfold turn; rw [dite_eq_left h]; exact h.choose_spec

theorem self_mem {x : Z3} (xx : p ^ 2 ∣ dot x x) : x ∈ Cell p x := ⟨⟨1, fun i => by simp⟩, xx⟩

/-- **Two rays of positive level at a right angle have the same isotropic line**, and the same cell. -/
theorem same_cell (hp : Prime p) {x y : Z3} (xx : p ^ 2 ∣ dot x x) (yy : p ^ 2 ∣ dot y y) (hx : ¬∀ i, p ∣ x i) (hy : ¬∀ i, p ∣ y i) (o : dot x y = 0) : Cell p x = Cell p y := by
  have pd : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
  obtain ⟨a, ha⟩ := pd.trans xx
  obtain ⟨b, hb⟩ := pd.trans yy
  have c : ∀ i, p ∣ cross x y i := by
    by_contra k
    have w0 : cross x y 0 = x 1 * y 2 - x 2 * y 1 := rfl
    have w1 : cross x y 1 = x 2 * y 0 - x 0 * y 2 := rfl
    have w2 : cross x y 2 = x 0 * y 1 - x 1 * y 0 := rfl
    unfold dot at ha hb o
    have fl : ∀ {a b : ℤ}, p ∣ a - b → p ∣ b - a := fun h => by rw [← neg_sub]; exact (dvd_neg.2 h)
    obtain ⟨l, hl⟩ := parallel hp k (w := x) (by
      have c01 : p ∣ cross x y 0 * x 1 - cross x y 1 * x 0 := ⟨y 2 * a, by rw [w0, w1]; linear_combination y 2 * ha - x 2 * o⟩
      have c12 : p ∣ cross x y 1 * x 2 - cross x y 2 * x 1 := ⟨y 0 * a, by rw [w1, w2]; linear_combination y 0 * ha - x 0 * o⟩
      have c20 : p ∣ cross x y 2 * x 0 - cross x y 0 * x 2 := ⟨y 1 * a, by rw [w0, w2]; linear_combination y 1 * ha - x 1 * o⟩
      intro i j
      fin_cases i <;> fin_cases j
      exacts [by simp, c01, fl c20, fl c01, by simp, c12, c20, fl c12, by simp])
    obtain ⟨m, hm⟩ := parallel hp k (w := y) (by
      have c01 : p ∣ cross x y 0 * y 1 - cross x y 1 * y 0 := ⟨-(x 2 * b), by rw [w0, w1]; linear_combination y 2 * o - x 2 * hb⟩
      have c12 : p ∣ cross x y 1 * y 2 - cross x y 2 * y 1 := ⟨-(x 0 * b), by rw [w1, w2]; linear_combination y 0 * o - x 0 * hb⟩
      have c20 : p ∣ cross x y 2 * y 0 - cross x y 0 * y 2 := ⟨-(x 1 * b), by rw [w0, w2]; linear_combination y 1 * o - x 1 * hb⟩
      intro i j
      fin_cases i <;> fin_cases j
      exacts [by simp, c01, fl c20, fl c01, by simp, c12, c20, fl c12, by simp])
    choose s hs using hl
    choose t ht using hm
    have ex : ∀ i, x i = l * cross x y i + p * s i := fun i => by linear_combination hs i
    have ey : ∀ i, y i = m * cross x y i + p * t i := fun i => by linear_combination ht i
    refine k fun i => ?_
    have g : ∀ i j, p ∣ x i * y j - x j * y i := fun i j => ⟨l * cross x y i * t j + s i * m * cross x y j + p * s i * t j - l * cross x y j * t i - s j * m * cross x y i - p * s j * t i, by
      rw [ex i, ex j, ey i, ey j]; ring⟩
    fin_cases i
    exacts [g 1 2, g 2 0, g 0 1]
  have g : ∀ i j, p ∣ x i * y j - x j * y i := by
    have fl : ∀ {a b : ℤ}, p ∣ a - b → p ∣ b - a := fun h => by rw [← neg_sub]; exact (dvd_neg.2 h)
    have c01 : p ∣ x 0 * y 1 - x 1 * y 0 := c 2
    have c12 : p ∣ x 1 * y 2 - x 2 * y 1 := c 0
    have c20 : p ∣ x 2 * y 0 - x 0 * y 2 := c 1
    intro i j
    fin_cases i <;> fin_cases j
    exacts [by simp, c01, fl c20, fl c01, by simp, c12, c20, fl c12, by simp]
  have yK : y ∈ Cell p x := ⟨parallel hp hx g, by rw [dot_comm, o]; exact dvd_zero _⟩
  have xK : x ∈ Cell p y := ⟨parallel hp hy fun i j => by have := g j i; convert this using 1; ring, by rw [o]; exact dvd_zero _⟩
  have sub : ∀ {x y : Z3}, p ^ 2 ∣ dot x x → y ∈ Cell p x → x ∈ Cell p y → Cell p x ⊆ Cell p y := fun xx yK xK v hv => by
    refine ⟨?_, integral xx hv yK⟩
    obtain ⟨⟨l, hl⟩, -⟩ := hv
    obtain ⟨⟨m, hm⟩, -⟩ := xK
    refine ⟨l * m, fun i => ?_⟩
    have := dvd_add (hl i) ((hm i).mul_left l)
    convert this using 1; ring
  exact Set.Subset.antisymm (sub xx yK xK) (sub yy xK yK)

theorem level_dvd {a : ℕ} {d : ℤ} {x : Z3} (h : dot x x = d * p ^ (2 * (a + 1))) : p ^ 2 ∣ dot x x := ⟨d * p ^ (2 * a), by rw [h]; ring⟩

theorem div_dot (p0 : p ≠ 0) {x y : Z3} (h : ∀ i, p ∣ x i) : p * dot (fun i => x i / p) y = dot x y := by
  have e : ∀ i, p * (x i / p) = x i := fun i => Int.mul_ediv_cancel' (h i)
  unfold dot; simp only
  linear_combination y 0 * e 0 + y 1 * e 1 + y 2 * e 2

theorem div_level (p0 : p ≠ 0) {a : ℕ} {d : ℤ} {x : Z3} (hx : dot x x = d * p ^ (2 * (a + 1))) (h : ∀ i, p ∣ x i) :
    dot (fun i => x i / p) (fun i => x i / p) = d * p ^ (2 * a) := by
  refine mul_left_cancel₀ p0 (mul_left_cancel₀ p0 ?_)
  rw [div_dot p0 h, dot_comm, div_dot p0 h, hx]; ring

theorem turn_level (p0 : p ≠ 0) (H : Steps p) {a : ℕ} {d : ℤ} {x : Z3} (hx : dot x x = d * p ^ (2 * (a + 1))) (h : ¬∀ i, p ∣ x i) :
    dot (turn p (Cell p x) x) (turn p (Cell p x) x) = d * p ^ (2 * a) := by
  have xx := level_dvd hx
  refine mul_left_cancel₀ (pow_ne_zero 2 p0) ?_
  rw [(turn_step H xx h).dot x (self_mem xx) x (self_mem xx), hx]; ring

/-- The level goes down to zero. -/
theorem red_short (p0 : p ≠ 0) (H : Steps p) {d : ℤ} : ∀ (a : ℕ) (x : Z3), dot x x = d * p ^ (2 * a) → dot (red p a x) (red p a x) = d := by
  intro a
  induction a with
  | zero => intro x h; simpa [red] using h
  | succ a ih =>
    intro x h
    unfold red
    split_ifs with k
    · exact ih _ (div_level p0 h k)
    · exact ih _ (turn_level p0 H h k)

/-- **Right angles are kept.** -/
theorem red_orth (hp : Prime p) (H : Steps p) {d d' : ℤ} (hd : Short d) (hd' : Short d') : ∀ (n a b : ℕ) (x y : Z3), a + b ≤ n → dot x x = d * p ^ (2 * a) → dot y y = d' * p ^ (2 * b) →
    dot x y = 0 → dot (red p a x) (red p b y) = 0 := by
  have p0 := hp.ne_zero
  -- a ray of positive level and a ray of level zero
  have mixed : ∀ {x y : Z3}, p ^ 2 ∣ dot x x → (¬∀ i, p ∣ x i) → Short (dot y y) → dot x y = 0 → dot (turn p (Cell p x) x) y = 0 := by
    intro x y xx hx hy o
    have S := turn_step H xx hx
    have e : dot (p • y) x = 0 := by
      have : dot (p • y) x = p * dot x y := by unfold dot; simp only [smul_apply']; ring
      rw [this, o, mul_zero]
    have yK : p • y ∈ Cell p x := ⟨⟨0, fun i => ⟨y i, by rw [smul_apply']; ring⟩⟩, by rw [e]; exact dvd_zero _⟩
    have a := S.dot x (self_mem xx) _ yK
    rw [dot_comm x, e] at a
    have a := (mul_eq_zero.1 a).resolve_left (pow_ne_zero 2 p0)
    rcases S.fix y hy yK with h | h
    · rwa [h] at a
    · rw [h] at a; unfold dot at a ⊢; simp only [Pi.neg_apply] at a; linear_combination -a
  intro n
  induction n with
  | zero =>
    intro a b x y ab hx hy o
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    exact o
  | succ n ih =>
    intro a b x y ab hx hy o
    cases a with
    | zero =>
      cases b with
      | zero => exact o
      | succ b =>
        have sx : Short (dot x x) := by rw [hx]; simpa using hd
        by_cases k : ∀ i, p ∣ y i
        · rw [show red p (b + 1) y = red p b fun i => y i / p by rw [red, ite_eq_left k]]
          refine ih 0 b x _ (by omega) hx (div_level p0 hy k) ?_
          rw [dot_comm]; exact (mul_eq_zero.1 ((div_dot p0 k).trans ((dot_comm _ _).trans o))).resolve_left p0
        · rw [show red p (b + 1) y = red p b (turn p (Cell p y) y) by rw [red, ite_eq_right k]]
          refine ih 0 b x _ (by omega) hx (turn_level p0 H hy k) ?_
          rw [dot_comm]; exact mixed (level_dvd hy) k sx (by rw [dot_comm]; exact o)
    | succ a =>
      by_cases kx : ∀ i, p ∣ x i
      · rw [show red p (a + 1) x = red p a fun i => x i / p by rw [red, ite_eq_left kx]]
        exact ih a b _ y (by omega) (div_level p0 hx kx) hy ((mul_eq_zero.1 ((div_dot p0 kx).trans o)).resolve_left p0)
      cases b with
      | zero =>
        have sy : Short (dot y y) := by rw [hy]; simpa using hd'
        rw [show red p (a + 1) x = red p a (turn p (Cell p x) x) by rw [red, ite_eq_right kx]]
        exact ih a 0 _ y (by omega) (turn_level p0 H hx kx) hy (mixed (level_dvd hx) kx sy o)
      | succ b =>
        by_cases ky : ∀ i, p ∣ y i
        · rw [show red p (b + 1) y = red p b fun i => y i / p by rw [red, ite_eq_left ky]]
          refine ih (a + 1) b x _ (by omega) hx (div_level p0 hy ky) ?_
          rw [dot_comm]; exact (mul_eq_zero.1 ((div_dot p0 ky).trans ((dot_comm _ _).trans o))).resolve_left p0
        rw [show red p (a + 1) x = red p a (turn p (Cell p x) x) by rw [red, ite_eq_right kx], show red p (b + 1) y = red p b (turn p (Cell p y) y) by rw [red, ite_eq_right ky]]
        have C := same_cell hp (level_dvd hx) (level_dvd hy) kx ky o
        refine ih a b _ _ (by omega) (turn_level p0 H hx kx) (turn_level p0 H hy ky) ?_
        have a := (turn_step H (level_dvd hx) kx).dot x (self_mem (level_dvd hx)) y (by rw [C]; exact self_mem (level_dvd hy))
        rw [o] at a
        rw [← C]; exact (mul_eq_zero.1 a).resolve_left (pow_ne_zero 2 p0)

theorem red_neg (H : Steps p) {d : ℤ} (p0 : p ≠ 0) : ∀ (a : ℕ) (x : Z3), dot x x = d * p ^ (2 * a) → red p a (-x) = -red p a x := by
  intro a
  induction a with
  | zero => intro x _; rfl
  | succ a ih =>
    intro x h
    have dn : (∀ i, p ∣ (-x) i) ↔ ∀ i, p ∣ x i := by simp
    have C : Cell p (-x) = Cell p x := by
      ext v
      have e : dot v (-x) = -dot v x := by unfold dot; simp only [Pi.neg_apply]; ring
      constructor
      · rintro ⟨⟨l, hl⟩, h⟩
        exact ⟨⟨-l, fun i => by have := hl i; simp only [Pi.neg_apply] at this; convert this using 1; ring⟩, by rw [e] at h; exact (dvd_neg.1 h)⟩
      · rintro ⟨⟨l, hl⟩, h⟩
        exact ⟨⟨-l, fun i => by have := hl i; simp only [Pi.neg_apply]; convert this using 1; ring⟩, by rw [e]; exact (dvd_neg.2 h)⟩
    by_cases k : ∀ i, p ∣ x i
    · rw [red, ite_eq_left (dn.2 k), red, ite_eq_left k, ← ih _ (div_level p0 h k)]
      congr 1; funext i
      simp only [Pi.neg_apply]; exact Int.neg_ediv_of_dvd (k i)
    · rw [red, ite_eq_right fun q => k (dn.1 q), red, ite_eq_right k, C, (turn_step H (level_dvd h) k).odd x (self_mem (level_dvd h)), ih _ (turn_level p0 H h k)]

open Classical in
/-- The level of a squared length. -/
noncomputable def level (p n : ℤ) : ℕ := if h : ∃ a : ℕ, ∃ d, Short d ∧ n = d * p ^ (2 * a) then h.choose else 0

/-- **The retraction.** -/
noncomputable def retract (p : ℤ) (x : Z3) : Z3 := red p (level p (dot x x)) x

theorem level_spec {x : Z3} (h : Family p x) : ∃ d, Short d ∧ dot x x = d * p ^ (2 * level p (dot x x)) := by
  have h' : ∃ a : ℕ, ∃ d, Short d ∧ dot x x = d * p ^ (2 * a) := h
  unfold level; rw [dite_eq_left h']; exact h'.choose_spec

theorem level_zero (p2 : 2 ≤ p) {n : ℤ} (h : Short n) : level p n = 0 := by
  have h' : ∃ a : ℕ, ∃ d, Short d ∧ n = d * p ^ (2 * a) := ⟨0, n, h, by simp⟩
  unfold level; rw [dite_eq_left h']
  obtain ⟨d, hd, e⟩ := h'.choose_spec
  by_contra k
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero k
  rw [hb] at e
  have q : 1 ≤ p ^ (2 * b) := one_le_pow₀ (by omega)
  have e' : n = d * (p * p) * p ^ (2 * b) := by rw [e]; rw [Nat.succ_eq_add_one]; ring
  have pp : 4 ≤ p * p := by nlinarith
  have n6 : n ≤ 6 := by rcases h with h | h | h | h | h <;> omega
  have d1 : 1 ≤ d := by rcases hd with h | h | h | h | h <;> omega
  have a1 : d * (p * p) ≤ n := by rw [e']; exact le_mul_of_one_le_right (by positivity) q
  have d2 : d < 2 := by nlinarith
  have d0 : d = 1 := by omega
  rw [d0, one_mul] at a1 e'
  have p3 : p < 3 := by nlinarith
  have p2' : p = 2 := by omega
  rw [p2'] at e'
  have : p ^ (2 * b) < 2 := by rw [p2']; by_contra z; push Not at z; omega
  rw [p2'] at this q
  have : (2:ℤ) ^ (2 * b) = 1 := by omega
  rw [this] at e'
  rcases h with h | h | h | h | h <;> omega

/-- The retraction from the steps. -/
theorem retraction_of_steps (hp : Prime p) (p2 : 2 ≤ p) (H : Steps p) :
    (∀ x, Family p x → Short (dot (retract p x) (retract p x))) ∧ (∀ x, Short (dot x x) → retract p x = x) ∧
    (∀ x, Family p x → retract p (-x) = -retract p x) ∧ ∀ x y, Family p x → Family p y → dot x y = 0 → dot (retract p x) (retract p y) = 0 := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x y hx hy o => ?_⟩
  · obtain ⟨d, hd, e⟩ := level_spec hx
    unfold retract; rw [red_short hp.ne_zero H _ x e]; exact hd
  · unfold retract; rw [level_zero p2 hx]; rfl
  · obtain ⟨d, hd, e⟩ := level_spec hx
    have n : dot (-x) (-x) = dot x x := by unfold dot; simp only [Pi.neg_apply]; ring
    unfold retract; rw [n]; exact red_neg H hp.ne_zero _ x e
  · obtain ⟨d, hd, e⟩ := level_spec hx
    obtain ⟨d', hd', e'⟩ := level_spec hy
    exact red_orth hp H hd hd' _ _ _ x y le_rfl e e' o

/-- **The theorem of 110c.**  For one prime from eleven upwards the map `retract p` takes the infinite family to the 37 rays, keeps every one of these, respects the sign, and keeps right
angles (so bases go to bases). -/
theorem retraction (hp : Prime p) (p11 : 11 ≤ p) :
    (∀ x, Family p x → Short (dot (retract p x) (retract p x))) ∧ (∀ x, Short (dot x x) → retract p x = x) ∧
    (∀ x, Family p x → retract p (-x) = -retract p x) ∧ ∀ x y, Family p x → Family p y → dot x y = 0 → dot (retract p x) (retract p y) = 0 :=
  retraction_of_steps hp (by omega) fun _ xx hx => exists_step hp p11 xx hx

/-- **The prime two**: no step is needed, a triple of squared length divisible by four is even. -/
theorem retraction_two :
    (∀ x, Family 2 x → Short (dot (retract 2 x) (retract 2 x))) ∧ (∀ x, Short (dot x x) → retract 2 x = x) ∧
    (∀ x, Family 2 x → retract 2 (-x) = -retract 2 x) ∧ ∀ x y, Family 2 x → Family 2 y → dot x y = 0 → dot (retract 2 x) (retract 2 y) = 0 := by
  refine retraction_of_steps Int.prime_two le_rfl fun x xx hx => absurd ?_ hx
  obtain ⟨k, hk⟩ := xx
  unfold dot at hk
  have sq : ∀ a : ℤ, a * a % 4 = a % 2 := fun a => by
    rcases Int.emod_two_eq_zero_or_one a with h | h
    · obtain ⟨b, rfl⟩ := Int.dvd_of_emod_eq_zero h
      rw [show 2 * b * (2 * b) = 4 * (b * b) by ring]; omega
    · obtain ⟨b, hb⟩ : ∃ b, a = 2 * b + 1 := ⟨a / 2, by omega⟩
      rw [hb, show (2 * b + 1) * (2 * b + 1) = 4 * (b * b + b) + 1 by ring]; omega
  have a0 := sq (x 0); have a1 := sq (x 1); have a2 := sq (x 2)
  have h0 : (2:ℤ) ∣ x 0 := by omega
  have h1 : (2:ℤ) ∣ x 1 := by omega
  have h2 : (2:ℤ) ∣ x 2 := by omega
  intro i; fin_cases i; exacts [h0, h1, h2]

/-- A colouring of a set of rays, with all right angles and all bases: of two rays at a right angle at most one is chosen, of three pairwise at right angles one is. -/
def Colours (S : Finset Z3) (f : Z3 → Prop) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, dot x y = 0 → ¬(f x ∧ f y)) ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, dot x y = 0 → dot x z = 0 → dot y z = 0 → f x ∨ f y ∨ f z

/-- **One cell** (110 section 5, computer-assisted): at most thirty of the 37 rays have a colouring. -/
def OneCell : Prop := ∀ S : Finset Z3, (∀ x ∈ S, Short (dot x x)) → #S ≤ 30 → ∃ f, Colours S f

/-- **At least 31 rays**: a family of at most thirty rays of the infinite family has a colouring, for `p = 2` and for every prime from eleven upwards. -/
theorem thirty (C : OneCell) (hp : Prime p) (h : p = 2 ∨ 11 ≤ p) (S : Finset Z3) (hS : ∀ x ∈ S, Family p x) (c : #S ≤ 30) : ∃ f, Colours S f := by
  obtain ⟨a, -, -, d⟩ : (∀ x, Family p x → Short (dot (retract p x) (retract p x))) ∧ (∀ x, Short (dot x x) → retract p x = x) ∧
    (∀ x, Family p x → retract p (-x) = -retract p x) ∧ ∀ x y, Family p x → Family p y → dot x y = 0 → dot (retract p x) (retract p y) = 0 := by
    rcases h with rfl | h
    · exact retraction_two
    · exact retraction hp h
  classical
  obtain ⟨f, f1, f2⟩ := C (S.image (retract p)) (fun x hx => by obtain ⟨y, hy, rfl⟩ := mem_image.1 hx; exact a y (hS y hy)) (card_image_le.trans c)
  have m : ∀ x ∈ S, retract p x ∈ S.image (retract p) := fun x hx => mem_image_of_mem _ hx
  exact ⟨fun x => f (retract p x), fun x hx y hy o => f1 _ (m x hx) _ (m y hy) (d x y (hS x hx) (hS y hy) o), fun x hx y hy z hz o1 o2 o3 =>
    f2 _ (m x hx) _ (m y hy) _ (m z hz) (d x y (hS x hx) (hS y hy) o1) (d x z (hS x hx) (hS z hz) o2) (d y z (hS y hy) (hS z hz) o3)⟩

end PrimeRetraction
