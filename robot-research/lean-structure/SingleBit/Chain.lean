import ParityBlocks.Place
import PathSigns.Sound
import ListedSigns.Tables

/-!
# A checker for graphs that signs and magnitudes leave (057zzba, section 3)

READ THIS.  `chain_sound`, `part_chain`.  A certificate `Chain` names a basis `i j k`, two rays `p, q` at right angles to `j` and to `k`, perhaps one more ray at right angles to a ray that has coordinates; then rays as
cross products of two earlier ones; then right angles that were not used.  Coordinates are polynomials in `a, b > 0` and `c ≠ 0`.  The dots at the unused right angles are zero; the certificate gives, for `c > 0` and
for `c < 0`, a combination of them (after factors that are not zero are taken out) in which all terms are positive.  The kernel computes with whole numbers only.  The certificates come from search/cert.py and are not trusted.
-/

open scoped InnerProductSpace
open TriangleRules PathSigns ThreeSquares ParityBlocks
open SevenAndThree (RealRays)

namespace SingleBit

/-! ### Polynomials in three variables -/

/-- Terms `(k, z)`: `z a^(k / 2^20) b^(k / 2^10 % 2^10) c^(k % 2^10)`. -/
abbrev Poly := List (ℕ × ℤ)

section
variable (a b c : ℝ)
noncomputable def mon (k : ℕ) : ℝ := a ^ (k / 1024 / 1024) * b ^ (k / 1024 % 1024) * c ^ (k % 1024)
noncomputable def val (p : Poly) : ℝ := (p.map fun t => (t.2 : ℝ) * mon a b c t.1).sum
end

def smallKey (k : ℕ) : Bool := Nat.blt (k % 1024) 512 && Nat.blt (k / 1024 % 1024) 512
def small (p : Poly) : Bool := p.all fun t => smallKey t.1
/-- Sum of two ordered lists (the order is not needed for correctness). -/
def addF : ℕ → Poly → Poly → Poly
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, t :: p, [] => t :: p
  | n + 1, (k, y) :: p, (l, z) :: q => bif Nat.blt k l then (k, y) :: addF n p ((l, z) :: q) else bif Nat.blt l k then (l, z) :: addF n ((k, y) :: p) q else (k, y + z) :: addF n p q
def scaleP (k : ℕ) (y : ℤ) (q : Poly) : Poly := q.map fun t => (k + t.1, y * t.2)
/-- `r + p q`. -/
def mulAdd : Poly → Poly → Poly → Poly
  | [], _, r => r
  | t :: p, q, r => addF 100000 (scaleP t.1 t.2 q) (mulAdd p q r)
/-- `Σ p q`. -/
def sums : List (Poly × Poly) → Poly
  | [] => []
  | t :: l => bif Nat.blt t.1.length t.2.length then mulAdd t.1 t.2 (sums l) else mulAdd t.2 t.1 (sums l)
def fits (l : List (Poly × Poly)) : Bool := l.all fun t => small t.1 && small t.2
def neg (p : Poly) : Poly := p.map fun t => (t.1, -t.2)
def isZero (p : Poly) : Bool := p.all fun t => t.2 == 0
/-- `Σ p q = 0`, all exponents small. -/
def vanish (l : List (Poly × Poly)) : Bool := fits l && isZero (sums l)
/-- No negative coefficient, one positive coefficient. -/
def positive (p : Poly) : Bool := (p.all fun t => decide (0 ≤ t.2)) && p.any fun t => decide (0 < t.2)
/-- `-c` for `c`. -/
def flip (p : Poly) : Poly := p.map fun t => (t.1, bif Nat.beq (t.1 % 1024 % 2) 0 then t.2 else -t.2)
def turn (e : Bool) (p : Poly) : Poly := bif e then flip p else p
def noC (p : Poly) : Bool := p.all fun t => t.1 % 1024 == 0

section
variable {a b c : ℝ}

theorem mon_add {k l : ℕ} (hk : smallKey k = true) (hl : smallKey l = true) : mon a b c (k + l) = mon a b c k * mon a b c l := by
  simp only [smallKey, Bool.and_eq_true, Nat.blt_eq] at hk hl
  have e1 : (k + l) % 1024 = k % 1024 + l % 1024 := by omega
  have e2 : (k + l) / 1024 % 1024 = k / 1024 % 1024 + l / 1024 % 1024 := by omega
  have e3 : (k + l) / 1024 / 1024 = k / 1024 / 1024 + l / 1024 / 1024 := by omega
  rw [mon, e1, e2, e3, mon, mon, pow_add, pow_add, pow_add]; ring

theorem val_nil : val a b c [] = 0 := rfl
theorem val_cons (t : ℕ × ℤ) (p : Poly) : val a b c (t :: p) = t.2 * mon a b c t.1 + val a b c p := by simp [val]
theorem val_append (p q : Poly) : val a b c (p ++ q) = val a b c p + val a b c q := by simp [val]

theorem val_add : ∀ n p q, val a b c (addF n p q) = val a b c p + val a b c q
  | 0, p, q => val_append p q
  | _ + 1, [], q => by rw [addF, val_nil, zero_add]
  | _ + 1, t :: p, [] => by rw [addF, val_nil, add_zero]
  | n + 1, (k, y) :: p, (l, z) :: q => by
    rw [addF]
    cases h1 : Nat.blt k l
    · cases h2 : Nat.blt l k
      · have : k = l := by
          have a1 : ¬k < l := fun e => by rw [Nat.blt_eq.mpr e] at h1; exact absurd h1 (by decide)
          have a2 : ¬l < k := fun e => by rw [Nat.blt_eq.mpr e] at h2; exact absurd h2 (by decide)
          omega
        subst this
        simp only [cond_false, val_cons, val_add n]; push_cast; ring
      · simp only [cond_false, cond_true, val_cons, val_add n]; ring
    · simp only [cond_true, val_cons, val_add n]; ring

theorem val_scale {k : ℕ} (hk : smallKey k = true) (y : ℤ) : ∀ {q : Poly}, small q = true → val a b c (scaleP k y q) = y * mon a b c k * val a b c q
  | [], _ => by simp [scaleP, val_nil]
  | t :: q, h => by
    rw [small, List.all_cons, Bool.and_eq_true] at h
    have := val_scale hk y (q := q) h.2
    simp only [scaleP, List.map_cons] at this ⊢
    rw [val_cons, this, val_cons, mon_add hk h.1]; push_cast; ring

theorem val_mulAdd {q : Poly} (hq : small q = true) (r : Poly) : ∀ {p : Poly}, small p = true → val a b c (mulAdd p q r) = val a b c p * val a b c q + val a b c r
  | [], _ => by simp [mulAdd, val_nil]
  | t :: p, h => by
    rw [small, List.all_cons, Bool.and_eq_true] at h
    rw [mulAdd, val_add, val_scale h.1 _ hq, val_mulAdd hq r h.2, val_cons]; ring

theorem val_sums : ∀ {l : List (Poly × Poly)}, fits l = true → val a b c (sums l) = (l.map fun t => val a b c t.1 * val a b c t.2).sum
  | [], _ => rfl
  | t :: l, h => by
    rw [fits, List.all_cons, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [sums, List.map_cons, List.sum_cons, ← val_sums h.2]
    cases Nat.blt t.1.length t.2.length
    · rw [cond_false, val_mulAdd h.1.1 _ h.1.2, mul_comm]
    · rw [cond_true, val_mulAdd h.1.2 _ h.1.1]

theorem val_neg (p : Poly) : val a b c (neg p) = -val a b c p := by
  induction p with
  | nil => simp [neg, val_nil]
  | cons t p ih => simp only [neg, List.map_cons, val_cons] at ih ⊢; rw [ih]; push_cast; ring

theorem val_zero : ∀ {p : Poly}, isZero p = true → val a b c p = 0
  | [], _ => rfl
  | t :: p, h => by rw [isZero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h; rw [val_cons, h.1, val_zero h.2]; simp

theorem vanish_sum {l : List (Poly × Poly)} (h : vanish l = true) : (l.map fun t => val a b c t.1 * val a b c t.2).sum = 0 := by
  rw [vanish, Bool.and_eq_true] at h; rw [← val_sums h.1, val_zero h.2]

theorem val_flip (p : Poly) : val a b c (flip p) = val a b (-c) p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    have e : ∀ m : ℕ, (-c) ^ m = if m % 2 = 0 then c ^ m else -c ^ m := fun m => by
      split_ifs with k
      · exact (Nat.even_iff.2 k).neg_pow c
      · exact (Nat.odd_iff.2 (by omega)).neg_pow c
    simp only [flip, List.map_cons, val_cons] at ih ⊢
    rw [ih, mon, mon, e]
    cases k : Nat.beq (t.1 % 1024 % 2) 0
    · have : ¬t.1 % 1024 % 2 = 0 := fun h => by rw [h, Nat.beq_refl] at k; exact absurd k (by decide)
      rw [ite_eq_right this, cond_false]; push_cast; ring
    · rw [ite_eq_left (Nat.eq_of_beq_eq_true k), cond_true]

theorem val_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {p : Poly} (h : positive p = true) : 0 < val a b c p := by
  rw [positive, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have m : ∀ k : ℕ, 0 < mon a b c k := fun k => mul_pos (mul_pos (pow_pos ha _) (pow_pos hb _)) (pow_pos hc _)
  have nn : ∀ q : Poly, (q.all fun t => decide (0 ≤ t.2)) = true → 0 ≤ val a b c q := fun q => by
    induction q with
    | nil => intro _; rfl
    | cons t q ih =>
      intro h; rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [val_cons]; exact add_nonneg (mul_nonneg (by exact_mod_cast h.1) (m _).le) (ih h.2)
  induction p with
  | nil => simp at h2
  | cons t p ih =>
    rw [List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at h2
    have h1' := h1; rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h1'
    rw [val_cons]
    rcases h2 with k | k
    · exact add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast k) (m _)) (nn p h1'.2)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by exact_mod_cast h1'.1) (m _).le) (ih h1'.2 k)

theorem val_noC (c' : ℝ) : ∀ {p : Poly}, noC p = true → val a b c p = val a b c' p
  | [], _ => rfl
  | t :: p, h => by
    rw [noC, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [val_cons, val_cons, val_noC c' h.2, mon, mon, h.1, pow_zero, pow_zero]
end

/-! ### Certificates -/

abbrev Vec := Poly × Poly × Poly
/-- The coordinates known so far. -/
abbrev Env := List (ℕ × Vec)

/-- A right angle `v w` that was not used, with dot `h g`; `h` is not zero; `u₀, u₁` the coefficients of `g` for `c > 0` and for `c < 0`. -/
structure Rest where
  v : ℕ
  w : ℕ
  h : Poly
  g : Poly
  u₀ : Poly
  u₁ : Poly

/-- The certificate. -/
structure Chain where
  i : ℕ
  j : ℕ
  k : ℕ
  p : ℕ
  q : ℕ
  /-- `(r, w, e, f)`: the ray `r` is at right angles to `w`, and `w, e, f` is a basis. -/
  free : Option (ℕ × ℕ × ℕ × ℕ)
  /-- `(p, q, r, V, s)`: the cross product of `q` and `r` is `s V`. -/
  steps : List (ℕ × ℕ × ℕ × Vec × Poly)
  rest : List Rest

def find : Env → ℕ → Option Vec
  | [], _ => none
  | t :: l, v => bif Nat.beq t.1 v then some t.2 else find l v

def one : Poly := [(0, 1)]
/-- `a`, `b`, `c`. -/
def pa : Poly := [(1048576, 1)]
def pb : Poly := [(1024, 1)]
def pc : Poly := [(1, 1)]

def seeds (C : Chain) : Env := [(C.i, one, [], []), (C.j, [], one, []), (C.k, [], [], one), (C.p, one, [], pa), (C.q, one, pb, [])]

/-- `x + c y`. -/
def shift (x y : Poly) : Poly := addF 100000 x (scaleP 1 1 y)
def okVec (u : Vec) : Bool := noC u.1 && noC u.2.1 && noC u.2.2 && small u.1 && small u.2.1 && small u.2.2

section
variable (n len B : ℕ)
def differ (v w : ℕ) : Bool := Nat.blt v n && Nat.blt w n && !Nat.beq v w

def start (C : Chain) : Option Env :=
  bif ed len B C.i C.j && ed len B C.i C.k && ed len B C.j C.k && ed len B C.p C.j && ed len B C.q C.k && differ n C.p C.i && differ n C.p C.k && differ n C.q C.i && differ n C.q C.j then
    match C.free with
    | none => some (seeds C)
    | some (r, w, e, f) => match find (seeds C) e, find (seeds C) f with
      | some x, some y => bif ed len B r w && ed len B w e && ed len B w f && ed len B e f && differ n r f && differ n r e && okVec x && okVec y then
          some ((r, shift x.1 y.1, shift x.2.1 y.2.1, shift x.2.2 y.2.2) :: seeds C) else none
      | _, _ => none
  else none

def okStep (V : Env) (t : ℕ × ℕ × ℕ × Vec × Poly) : Bool :=
  ed len B t.1 t.2.1 && ed len B t.1 t.2.2.1 && differ n t.2.1 t.2.2.1 && match find V t.2.1, find V t.2.2.1 with
    | some x, some y => let u := t.2.2.2.1; let s := neg t.2.2.2.2
      vanish [(x.2.1, y.2.2), (neg x.2.2, y.2.1), (s, u.1)] && vanish [(x.2.2, y.1), (neg x.1, y.2.2), (s, u.2.1)] && vanish [(x.1, y.2.1), (neg x.2.1, y.1), (s, u.2.2)]
    | _, _ => false

def okRest (V : Env) (R : Rest) : Bool :=
  ed len B R.v R.w && match find V R.v, find V R.w with
    | some x, some y => vanish [(x.1, y.1), (x.2.1, y.2.1), (x.2.2, y.2.2), (neg R.h, R.g)]
    | _, _ => false

/-- One sign of `c`. -/
def finish (C : Chain) (e : Bool) : Bool :=
  let l := C.rest.map fun R => (bif e then R.u₁ else R.u₀, R.g)
  (C.rest.all fun R => positive (turn e R.h) || positive (neg (turn e R.h))) && fits l && positive (turn e (sums l))

def runSteps (C : Chain) : List (ℕ × ℕ × ℕ × Vec × Poly) → Env → Bool
  | [], V => (C.rest.all fun R => okRest len B V R) && finish C false && finish C true
  | t :: l, V => okStep n len B V t && runSteps C l ((t.1, t.2.2.2.1) :: V)

/-- **The checker.** -/
def chainOk (C : Chain) : Bool := match start n len B C with
  | some V => runSteps n len B C C.steps V
  | none => false
end

/-! ### Soundness -/

theorem find_mem {v : ℕ} {u : Vec} : ∀ {V : Env}, find V v = some u → (v, u) ∈ V
  | [], h => by simp [find] at h
  | t :: l, h => by
    rw [find] at h
    cases e : Nat.beq t.1 v
    · rw [e, cond_false] at h; exact List.mem_cons_of_mem _ (find_mem h)
    · rw [e, cond_true, Option.some.injEq] at h
      have := Nat.eq_of_beq_eq_true e; subst this; subst h; exact List.mem_cons_self

section
variable {n len B : ℕ} {G : SimpleGraph (Fin n)} {v : ℕ → Fin n} {y : Fin n → E} (R : Read G len B v (· < n)) (H : RealRays y) (o : ∀ i j, G.Adj i j → ⟪y i, y j⟫_ℝ = 0)

/-- The coordinates are right. -/
def Good (v : ℕ → Fin n) (y : Fin n → E) (a b c : ℝ) (V : Env) : Prop := ∀ t ∈ V, On (y (v t.1)) (val a b c t.2.1) (val a b c t.2.2.1) (val a b c t.2.2.2)

include R in
theorem differ_ne {p q : ℕ} (h : differ n p q = true) : v p ≠ v q := fun e => by
  simp only [differ, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
  have := R.inj h.1.1 h.1.2 e
  rw [this] at h; have := h.2; rw [Nat.beq_refl] at this; exact absurd this (by decide)

variable {a b c : ℝ}

include R o in
theorem ed_zero {p q : ℕ} (h : ed len B p q = true) : ⟪y (v p), y (v q)⟫_ℝ = 0 := o _ _ (R.edge h).1

include R H o in
theorem step_good {V : Env} (g : Good v y a b c V) {t : ℕ × ℕ × ℕ × Vec × Poly} (h : okStep n len B V t = true) : Good v y a b c ((t.1, t.2.2.2.1) :: V) := by
  obtain ⟨p, q, r, u, s⟩ := t
  simp only [okStep, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  split at h4
  · rename_i x z e1 e2
    simp only [Bool.and_eq_true] at h4
    have k1 := vanish_sum (a := a) (b := b) (c := c) h4.1.1; have k2 := vanish_sum (a := a) (b := b) (c := c) h4.1.2; have k3 := vanish_sum (a := a) (b := b) (c := c) h4.2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_neg] at k1 k2 k3
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact (step H (g _ (find_mem e1)) (g _ (find_mem e2)) (differ_ne R h3) (ed_zero R o h1) (ed_zero R o h2) _ _ _ (val a b c s) (by linear_combination k1) (by linear_combination k2) (by linear_combination k3)).1
    · exact g t ht
  · exact absurd h4 (by decide)

include R o in
theorem rest_good {V : Env} (g : Good v y a b c V) {S : Rest} (h : okRest len B V S = true) : val a b c S.h * val a b c S.g = 0 := by
  rw [okRest, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  split at h2
  · rename_i x z e1 e2
    have k := vanish_sum (a := a) (b := b) (c := c) h2
    have d := (g _ (find_mem e1)).zero (g _ (find_mem e2)) (ed_zero R o h1)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_neg] at k
    linarith
  · exact absurd h2 (by decide)

theorem val_turn (e : Bool) (p : Poly) : val a b (if e then -c else c) (turn e p) = val a b c p := by
  cases e
  · rfl
  · exact (val_flip p).trans (by simp)

theorem finish_false (ha : 0 < a) (hb : 0 < b) {C : Chain} (z : ∀ S ∈ C.rest, val a b c S.h * val a b c S.g = 0) {e : Bool} (hc : 0 < if e then -c else c) (h : finish C e = true) : False := by
  rw [finish] at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h2, h3⟩, h4⟩ := h
  have z' : ∀ S ∈ C.rest, val a b c S.g = 0 := fun S hS => by
    refine (mul_eq_zero.1 (z S hS)).resolve_left ?_
    have := List.all_eq_true.1 h2 S hS
    rw [Bool.or_eq_true] at this
    rw [← val_turn e S.h]
    rcases this with k | k
    · exact (val_pos ha hb hc k).ne'
    · have := val_pos ha hb hc k; rw [val_neg] at this; exact fun h => by linarith
  have p := val_pos ha hb hc h4
  rw [val_turn, val_sums h3, List.map_map] at p
  refine absurd p (not_lt.2 (le_of_eq (List.sum_eq_zero fun r hr => ?_)))
  obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hr
  simp [z' S hS]

include R H o in
theorem run_false (ha : 0 < a) (hb : 0 < b) (hc : c ≠ 0) {C : Chain} : ∀ {l : List (ℕ × ℕ × ℕ × Vec × Poly)} {V : Env}, Good v y a b c V → runSteps n len B C l V = true → False
  | t :: l, V, g, h => by
    rw [runSteps, Bool.and_eq_true] at h; exact run_false ha hb hc (step_good R H o g h.1) h.2
  | [], V, g, h => by
    rw [runSteps, Bool.and_eq_true, Bool.and_eq_true] at h
    have z := fun S hS => rest_good R o g (List.all_eq_true.1 h.1.1 S hS)
    rcases lt_or_gt_of_ne hc with k | k
    · exact finish_false ha hb z (e := true) (by simpa using k) h.2
    · exact finish_false ha hb z (e := false) (by simpa using k) h.1.2

/-- **A ray at right angles to a member of a basis**: one more parameter. -/
theorem free_ray (H : RealRays y) {r w e f : Fin n} {e1 e2 e3 f1 f2 f3 : ℝ} (rw' : ⟪y r, y w⟫_ℝ = 0) (we : ⟪y w, y e⟫_ℝ = 0) (wf : ⟪y w, y f⟫_ℝ = 0) (ef : ⟪y e, y f⟫_ℝ = 0) (rf : r ≠ f) (re : r ≠ e)
    (he : On (y e) e1 e2 e3) (hf : On (y f) f1 f2 f3) : ∃ c : ℝ, c ≠ 0 ∧ On (y r) (e1 + c * f1) (e2 + c * f2) (e3 + c * f3) := by
  have nn : ∀ v, ⟪y v, y v⟫_ℝ ≠ 0 := fun v k => H.1 v (inner_self_eq_zero.1 k)
  have P := fun z => OneFailure.parseval (H.1 w) (H.1 e) (H.1 f) we wf ef (y r) z
  -- `y r` in the basis
  have eq : y r = (⟪y e, y r⟫_ℝ / ⟪y e, y e⟫_ℝ) • y e + (⟪y f, y r⟫_ℝ / ⟪y f, y f⟫_ℝ) • y f := by
    refine ext_inner_right ℝ fun z => ?_
    have := P z
    rw [rw'] at this
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, this, real_inner_comm (y r) (y e), real_inner_comm (y r) (y f)]; ring
  have a0 : ⟪y e, y r⟫_ℝ / ⟪y e, y e⟫_ℝ ≠ 0 := fun k => H.2 f r rf.symm _ (by rw [k, zero_smul, zero_add] at eq; exact eq)
  have b0 : ⟪y f, y r⟫_ℝ / ⟪y f, y f⟫_ℝ ≠ 0 := fun k => H.2 e r re.symm _ (by rw [k, zero_smul, add_zero] at eq; exact eq)
  generalize ⟪y e, y r⟫_ℝ / ⟪y e, y e⟫_ℝ = s at *
  generalize ⟪y f, y r⟫_ℝ / ⟪y f, y f⟫_ℝ = t at *
  obtain ⟨u, u0, p1, p2, p3⟩ := he; obtain ⟨m, m0, q1, q2, q3⟩ := hf
  refine ⟨t * m / (s * u), div_ne_zero (mul_ne_zero b0 m0) (mul_ne_zero a0 u0), s * u, mul_ne_zero a0 u0, ?_, ?_, ?_⟩ <;> rw [eq] <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · rw [p1, q1]; field_simp
  · rw [p2, q2]; field_simp
  · rw [p3, q3]; field_simp

theorem val_shift {x z : Poly} (hz : small z = true) : val a b c (shift x z) = val a b c x + c * val a b c z := by
  rw [shift, val_add, val_scale (by decide) _ hz]; simp [mon]
end

theorem seeds_good {n : ℕ} {v : ℕ → Fin n} {y : Fin n → E} {a b : ℝ} (c : ℝ) {C : Chain} (h1 : On (y (v C.i)) 1 0 0) (h2 : On (y (v C.j)) 0 1 0) (h3 : On (y (v C.k)) 0 0 1) (h4 : On (y (v C.p)) 1 0 a)
    (h5 : On (y (v C.q)) 1 b 0) : Good v y a b c (seeds C) := by
  have o : val a b c one = 1 := by simp [one, val_cons, val_nil, mon]
  have pa' : val a b c pa = a := by simp [pa, val_cons, val_nil, mon]
  have pb' : val a b c pb = b := by simp [pb, val_cons, val_nil, mon]
  intro t ht
  simp only [seeds, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> simpa only [o, pa', pb', val_nil]

/-- **Soundness.** -/
theorem chain_sound {n len bits : ℕ} (hn : 0 < n) (hlen : okPad n len bits = true) {C : Chain} (h : chainOk n len (2 * bits) C = true) : ¬∃ x, IsEmbedding (digitGraph n len bits) x := fun ⟨x, hx⟩ => by
  have R := read_digits (n := n) (len := len) (bits := bits) hn hlen
  have rx : RealRays x := ⟨hx.ne_zero, hx.not_parallel⟩
  have ox := hx.orth
  set v : ℕ → Fin n := fun i => ⟨i % n, Nat.mod_lt _ hn⟩
  rw [chainOk] at h
  split at h
  · rename_i V e
    rw [start] at e
    cases k : (ed len (2 * bits) C.i C.j && ed len (2 * bits) C.i C.k && ed len (2 * bits) C.j C.k && ed len (2 * bits) C.p C.j && ed len (2 * bits) C.q C.k && differ n C.p C.i && differ n C.p C.k && differ n C.q C.i && differ n C.q C.j)
    · rw [k, cond_false] at e; exact absurd e (by simp)
    rw [k, cond_true] at e
    simp only [Bool.and_eq_true] at k
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩ := k
    obtain ⟨φ, a, b, a0, b0, h1, h2, h3, h4, h5⟩ := normal rx (ed_zero R ox k1) (ed_zero R ox k2) (ed_zero R ox k3) (ed_zero R ox k4) (ed_zero R ox k5) (differ_ne R k6) (differ_ne R k7) (differ_ne R k8) (differ_ne R k9)
    have H := RealRays.map rx φ
    have o : ∀ i j, (digitGraph n len bits).Adj i j → ⟪φ (x i), φ (x j)⟫_ℝ = 0 := fun i j e => by rw [φ.inner_map_map]; exact ox i j e
    have g := fun c => seeds_good (v := v) (y := fun i => φ (x i)) (a := a) (b := b) c h1 h2 h3 h4 h5
    split at e
    · rw [Option.some.injEq] at e; subst e; exact run_false R H o a0 b0 one_ne_zero (g 1) h
    · rename_i r w e' f _
      split at e
      · rename_i X Y e1 e2
        cases k : (ed len (2 * bits) r w && ed len (2 * bits) w e' && ed len (2 * bits) w f && ed len (2 * bits) e' f && differ n r f && differ n r e' && okVec X && okVec Y)
        · rw [k, cond_false] at e; exact absurd e (by simp)
        rw [k, cond_true, Option.some.injEq] at e; subst e
        simp only [Bool.and_eq_true, okVec] at k
        obtain ⟨⟨⟨⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m5⟩, m6⟩, ⟨⟨⟨⟨⟨x1, x2⟩, x3⟩, -⟩, -⟩, -⟩⟩, ⟨⟨⟨⟨⟨y1, y2⟩, y3⟩, y4⟩, y5⟩, y6⟩⟩ := k
        obtain ⟨c, c0, hc⟩ := free_ray H (ed_zero R o m1) (ed_zero R o m2) (ed_zero R o m3) (ed_zero R o m4) (differ_ne R m5) (differ_ne R m6) (g 0 _ (find_mem e1)) (g 0 _ (find_mem e2))
        refine run_false (c := c) R H o a0 b0 c0 (fun t ht => ?_) h
        rcases List.mem_cons.1 ht with rfl | ht
        · simp only [val_shift y4, val_shift y5, val_shift y6]
          simp only [val_noC c x1, val_noC c x2, val_noC c x3, val_noC c y1, val_noC c y2, val_noC c y3] at hc
          exact hc
        · exact g c t ht
      · exact absurd e (by simp)
  · exact absurd h (by simp)

def chainAll (n len : ℕ) : List ℕ → List Chain → Bool
  | [], _ => true
  | b :: l, C :: cs => okPad n len b && chainOk n len (2 * b) C && chainAll n len l cs
  | _ :: _, [] => false

/-- **A list of graphs with certificates.** -/
theorem part_chain {n m : ℕ} (hn : 0 < n) (h62 : n ≤ 62) {l : List ℕ} {cs : List Chain} (sm : (l.all fun b => Nat.blt b (64 ^ m)) = true) (h : chainAll n (6 * m) l cs = true) : ListedSigns.Part n m l := by
  refine ⟨ListedSigns.all_small sm, fun b hb => (notEmbeddable_iff h62 (ListedSigns.all_small sm b hb)).2 ?_⟩
  clear sm
  induction l generalizing cs with
  | nil => exact absurd hb List.not_mem_nil
  | cons d l ih =>
    cases cs with
    | nil => exact absurd h (by simp [chainAll])
    | cons C cs =>
      simp only [chainAll, Bool.and_eq_true] at h
      rcases List.mem_cons.1 hb with rfl | hb
      · exact chain_sound hn h.1.1 h.1.2
      · exact ih h.2 hb

end SingleBit
