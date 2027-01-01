import PathSigns.Sound
import EvenPatterns.Checker

/-!
# The checker is sound

`tree_sound`: a tree that passes refutes unit vectors on different lines with right angles at the edges.
`check_sound`, `checkAll_sound`: so the graphs have no embedding.
-/

open scoped InnerProductSpace

namespace EvenPatterns

open TriangleRules ThreeSquares PathSigns

/-! ### Sums over places -/

/-- The sum `Σ m · f place`. -/
def lin (f : ℕ → ℝ) : List (ℕ × ℕ) → ℝ
  | [] => 0
  | (m, k) :: l => m * f k + lin f l

theorem beq_eq' (a b : ℕ) : Nat.beq a b = decide (a = b) := PathSigns.beq_eq a b

theorem lin_eq (f : ℕ → ℝ) (S : Finset ℕ) : ∀ X : List (ℕ × ℕ), (∀ e ∈ X, e.2 ∈ S) → lin f X = ∑ k ∈ S, (total k X : ℝ) * f k
  | [], _ => by simp [lin, total]
  | (m, r) :: l, h => by
    rw [lin, lin_eq f S l fun e he => h e (List.mem_cons_of_mem _ he)]
    have : ∀ k, (total k ((m, r) :: l) : ℝ) = (if r = k then (m : ℝ) else 0) + total k l := fun k => by
      change ((Nat.add _ _ : ℕ) : ℝ) = _
      rw [beq_eq']
      by_cases e : r = k <;> simp [e]
    simp only [this, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single_of_mem r (h (m, r) (by simp))]
    · simp
    · intro k _ hk; simp [Ne.symm hk]

theorem lin_congr {f : ℕ → ℝ} {X Y : List (ℕ × ℕ)} (h : ∀ e, e ∈ X ∨ e ∈ Y → f e.2 = 0 ∨ total e.2 X = total e.2 Y) : lin f X = lin f Y := by
  classical
  let S := (X ++ Y).map Prod.snd |>.toFinset
  have mem : ∀ e, e ∈ X ∨ e ∈ Y → e.2 ∈ S := fun e he => List.mem_toFinset.2 (List.mem_map.2 ⟨e, List.mem_append.2 he, rfl⟩)
  rw [lin_eq f S X fun e he => mem e (Or.inl he), lin_eq f S Y fun e he => mem e (Or.inr he)]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hk)
  rcases h e (List.mem_append.1 he) with z | z
  · rw [z, mul_zero, mul_zero]
  · rw [z]

theorem total_zero {k : ℕ} : ∀ {X : List (ℕ × ℕ)}, (∀ e ∈ X, e.2 ≠ k) → total k X = 0
  | [], _ => rfl
  | (m, r) :: l, h => by
    change Nat.add _ _ = 0
    rw [beq_eq', decide_eq_false (h (m, r) (by simp)), total_zero fun e he => h e (List.mem_cons_of_mem _ he)]; rfl

theorem lin_le {f : ℕ → ℝ} {X Y : List (ℕ × ℕ)} (neg : ∀ e, e ∈ X ∨ e ∈ Y → f e.2 ≤ 0) (h : ∀ e ∈ X, f e.2 = 0 ∨ total e.2 X ≤ total e.2 Y) : lin f Y ≤ lin f X := by
  classical
  let S := (X ++ Y).map Prod.snd |>.toFinset
  have mem : ∀ e, e ∈ X ∨ e ∈ Y → e.2 ∈ S := fun e he => List.mem_toFinset.2 (List.mem_map.2 ⟨e, List.mem_append.2 he, rfl⟩)
  rw [lin_eq f S X fun e he => mem e (Or.inl he), lin_eq f S Y fun e he => mem e (Or.inr he)]
  refine Finset.sum_le_sum fun k hk => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hk)
  have n := neg e (List.mem_append.1 he)
  by_cases c : ∃ e' ∈ X, e'.2 = e.2
  · obtain ⟨e', h1, h2⟩ := c
    rcases h e' h1 with z | z <;> rw [h2] at z
    · rw [z, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonpos_right (by exact_mod_cast z) n
  · push Not at c
    rw [total_zero c, Nat.cast_zero, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) n

theorem lin_lt {f : ℕ → ℝ} {X Y : List (ℕ × ℕ)} (neg : ∀ e, e ∈ X ∨ e ∈ Y → f e.2 ≤ 0) (h : ∀ e ∈ X, f e.2 = 0 ∨ total e.2 X ≤ total e.2 Y) {k : ℕ} (fk : f k < 0)
    (lt : total k X < total k Y) : lin f Y < lin f X := by
  -- one unit less at `k` leaves the hypotheses true
  have m : ∃ e ∈ Y, e.2 = k := by
    by_contra c; push Not at c; rw [total_zero c] at lt; exact Nat.not_lt_zero _ lt
  have t : ∀ j, total j ((1, k) :: X) = (if k = j then 1 else 0) + total j X := fun j => by
    change Nat.add _ _ = _
    rw [beq_eq']; by_cases e : k = j <;> simp [e]
  have := lin_le (f := f) (X := (1, k) :: X) (Y := Y) (fun e he => by
    rcases he with he | he
    · rcases List.mem_cons.1 he with rfl | he
      · exact fk.le
      · exact neg e (Or.inl he)
    · exact neg e (Or.inr he)) (fun e he => by
    rw [t]
    by_cases c : k = e.2
    · right; rw [ite_eq_left c, ← c]; omega
    · rw [ite_eq_right c, zero_add]
      rcases List.mem_cons.1 he with rfl | he
      · exact absurd rfl c
      · exact h e he)
  rw [lin, Nat.cast_one, one_mul] at this
  linarith

/-- Digits below the base are determined by the sum. -/
theorem digits_unique {B : ℕ} : ∀ (N : ℕ) (a b : ℕ → ℕ), (∀ k, a k < B) → (∀ k, b k < B) → ∑ k ∈ Finset.range N, a k * B ^ k = ∑ k ∈ Finset.range N, b k * B ^ k → ∀ k < N, a k = b k
  | 0, _, _, _, _, _ => fun k h => absurd h (Nat.not_lt_zero k)
  | N + 1, a, b, ha, hb, h => by
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at h
    have e : ∀ c : ℕ → ℕ, ∑ k ∈ Finset.range N, c (k + 1) * B ^ (k + 1) = B * ∑ k ∈ Finset.range N, c (k + 1) * B ^ k := fun c => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
    rw [e, e, pow_zero, mul_one, mul_one] at h
    have B0 : 0 < B := (Nat.zero_le _).trans_lt (ha 0)
    have h0 : a 0 = b 0 := by
      have := congrArg (· % B) h
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)] using this
    rw [h0] at h
    have := digits_unique N (fun k => a (k + 1)) (fun k => b (k + 1)) (fun k => ha _) (fun k => hb _) (Nat.eq_of_mul_eq_mul_left B0 (Nat.add_right_cancel h))
    intro k hk
    cases k with
    | zero => exact h0
    | succ k => exact this k (by omega)

theorem total_cons (k m r : ℕ) (l : List (ℕ × ℕ)) : total k ((m, r) :: l) = (if r = k then m else 0) + total k l := by
  change Nat.add _ _ = _
  rw [beq_eq']; by_cases e : r = k <;> simp [e]

theorem total_append (k : ℕ) (X Y : List (ℕ × ℕ)) : total k (X ++ Y) = total k X + total k Y := by
  induction X with
  | nil => rw [List.nil_append, total, zero_add]
  | cons e X ih => obtain ⟨m, r⟩ := e; rw [List.cons_append, total_cons, total_cons, ih, add_assoc]

theorem total_le (k : ℕ) (X : List (ℕ × ℕ)) : total k X ≤ all X := by
  induction X with
  | nil => exact le_rfl
  | cons e X ih =>
    obtain ⟨m, r⟩ := e
    rw [total_cons]
    change _ ≤ m + all X
    split_ifs <;> omega

theorem num_eq (p : ℕ → Bool) (N : ℕ) : ∀ X : List (ℕ × ℕ), (∀ e ∈ X, e.2 < N) → num p X = ∑ k ∈ Finset.range N, (if p k then total k X else 0) * (2 ^ 64) ^ k
  | [], _ => by simp [num, total]
  | (m, r) :: X, h => by
    have r1 := h (m, r) (by simp)
    change (bif p r then m <<< (64 * r) else 0) + num p X = _
    rw [num_eq p N X fun e he => h e (List.mem_cons_of_mem _ he)]
    have : ∀ k, (if p k then total k ((m, r) :: X) else 0) * (2 ^ 64) ^ k = (if r = k then (if p k then m else 0) * (2 ^ 64) ^ k else 0) + (if p k then total k X else 0) * (2 ^ 64) ^ k := fun k => by
      rw [total_cons]; by_cases a : p k = true <;> by_cases b : r = k <;> simp [a, b, add_mul]
    simp only [this, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 r1), Nat.shiftLeft_eq, pow_mul]
    cases p r <;> simp

theorem same_sound {p : ℕ → Bool} {X Y : List (ℕ × ℕ)} (h : same p X Y = true) (k : ℕ) (hk : p k = true) : total k X = total k Y := by
  simp only [same, Bool.and_eq_true] at h
  obtain ⟨⟨a, b⟩, c⟩ := h
  have a := Nat.le_of_ble_eq_true a; have b := Nat.le_of_ble_eq_true b; have c := Nat.eq_of_beq_eq_true c
  let N := k + 1 + ((X ++ Y).map Prod.snd).sum
  have big : ∀ e ∈ X ++ Y, e.2 < N := fun e he => by
    have := List.single_le_sum (l := (X ++ Y).map Prod.snd) (by simp) e.2 (List.mem_map.2 ⟨e, he, rfl⟩)
    simp only [N]; omega
  rw [num_eq p N X fun e he => big e (List.mem_append.2 (Or.inl he)), num_eq p N Y fun e he => big e (List.mem_append.2 (Or.inr he))] at c
  have bd : ∀ (Z : List (ℕ × ℕ)), all Z < 2 ^ 64 → ∀ k, (if p k then total k Z else 0) < 2 ^ 64 := fun Z hZ k => by
    have := total_le k Z; split_ifs <;> omega
  have := digits_unique N _ _ (bd X a) (bd Y b) c k (by simp only [N]; omega)
  simpa [hk] using this

/-! ### The situation at a node -/

variable {V : Type*} {G : SimpleGraph V} {len B : ℕ} {v : ℕ → V} {P : ℕ → Prop} {y : V → E}

/-- The dot product of two numbered rays. -/
noncomputable def D (y : V → E) (v : ℕ → V) (i j : ℕ) : ℝ := ⟪y (v i), y (v j)⟫_ℝ

theorem D_symm (i j : ℕ) : D y v i j = D y v j i := real_inner_comm _ _

/-- The value of a sign vector. -/
noncomputable def sv (y : V → E) (v : ℕ → V) (r : ℕ) : ZMod 2 :=
  ev (value v (fun p q => bit ⟪y p, y q⟫_ℝ) fun c a b => bit (W (y a) (y c) (y b))) r

/-- What holds of the three lists of a node. -/
structure State (y : V → E) (v : ℕ → V) (H Z K : List ℕ) : Prop where
  hyp : ∀ h ∈ H, sv y v h = 0
  zero : ∀ i j, i < 32 → j < 32 → mem (kD.pk i j) Z = true → D y v i j = 0
  nonzero : ∀ i j, i < 32 → j < 32 → mem (kD.pk i j) K = true → D y v i j ≠ 0

theorem pk_inj {i j i' j' : ℕ} (hi : i < 32) (hj : j < 32) (hi' : i' < 32) (hj' : j' < 32) (h : kD.pk i j = kD.pk i' j') : (i = i' ∧ j = j') ∨ (i = j' ∧ j = i') := by
  rcases pk_cases i j with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases pk_cases i' j' with ⟨c, d⟩ | ⟨c, d⟩ <;> rw [b, d] at h <;> omega

theorem mem_cons {k a : ℕ} {l : List ℕ} (h : mem k (a :: l) = true) : k = a ∨ mem k l = true := by
  rw [mem, beq_eq'] at h
  by_cases e : k = a
  · exact Or.inl e
  · rw [decide_eq_false e] at h; exact Or.inr h

theorem State.addH {H Z K : List ℕ} (s : State y v H Z K) {h : ℕ} (e : sv y v h = 0) : State y v (h :: H) Z K :=
  ⟨fun x hx => (List.mem_cons.1 hx).elim (fun k => k ▸ e) (s.hyp x), s.zero, s.nonzero⟩

theorem State.addZ {H Z K : List ℕ} (s : State y v H Z K) {i j : ℕ} (hi : i < 32) (hj : j < 32) (e : D y v i j = 0) : State y v H (kD.pk i j :: Z) K :=
  ⟨s.hyp, fun a b ha hb h => (mem_cons h).elim (fun k => by
    rcases pk_inj ha hb hi hj k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact e
    · rw [D_symm]; exact e) (s.zero a b ha hb), s.nonzero⟩

theorem State.addK {H Z K : List ℕ} (s : State y v H Z K) {i j : ℕ} (hi : i < 32) (hj : j < 32) (e : D y v i j ≠ 0) : State y v H Z (kD.pk i j :: K) :=
  ⟨s.hyp, s.zero, fun a b ha hb h => (mem_cons h).elim (fun k => by
    rcases pk_inj ha hb hi hj k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact e
    · rw [D_symm]; exact e) (s.nonzero a b ha hb)⟩

section
variable (U : UnitRays G y) (R : Read G len B v P)

theorem sv_xor (r s : ℕ) : sv y v (Nat.xor r s) = sv y v r + sv y v s := ev_xor _ _ _
theorem sv_zero : sv y v 0 = 0 := ev_zero _
theorem sv_one : sv y v 1 = 1 := ev_one
include U in
theorem sv_dt {i j : ℕ} (hi : i < 32) (hj : j < 32) (acc : ℕ) : sv y v (dt i j acc) = sv y v acc + bit (D y v i j) := ev_dt U.signSystem hi hj acc

theorem bk_lt (c n : ℕ) : bk c n < 32 := bt_lt _

include U R in
theorem status_sound {H Z K : List ℕ} (S : State y v H Z K) {i j w : ℕ} (hi : i < 32) (hj : j < 32) :
    (status len B Z K i j w = 0 → D y v i j = 0) ∧ (status len B Z K i j w = 1 → D y v i j ≠ 0) := by
  unfold status
  cases h1 : ed len B i j
  · cases h2 : mem (kD.pk i j) Z
    · cases h3 : mem (kD.pk i j) K
      · cases h4 : fromTo len B w i j
        · simp
        · refine ⟨by simp, fun _ => ?_⟩
          obtain ⟨s, t, k⟩ := fromTo_walk R h4
          exact U.dot_ne k
      · exact ⟨by simp, fun _ => S.nonzero i j hi hj h3⟩
    · exact ⟨fun _ => S.zero i j hi hj h2, by simp⟩
  · exact ⟨fun _ => U.orth _ _ (R.edge h1).1, by simp⟩

/-! ### Clauses -/

/-- The value of term `k` of the clause of `i, j` over `a, b, d`. -/
noncomputable def val (y : V → E) (v : ℕ → V) (c k : ℕ) : ℝ :=
  if k = 0 then -D y v (bk c 0) (bk c 5) else D y v (bk c 0) (bk c (5 * k + 5)) * D y v (bk c 5) (bk c (5 * k + 5))

/-- A list of terms: none is zero, the vectors give the signs, the sum is `r`, and the names differ and are at least `lo`. -/
structure Good (y : V → E) (v : ℕ → V) (c lo : ℕ) (T : List (ℕ × ℕ)) (r : ℝ) : Prop where
  sign : ∀ e ∈ T, val y v c e.1 ≠ 0 ∧ sv y v e.2 = bit (val y v c e.1)
  sum : (T.map fun e => val y v c e.1).sum = r
  low : ∀ e ∈ T, lo ≤ e.1
  nodup : (T.map Prod.fst).Nodup

theorem Good.mono {c lo : ℕ} {T : List (ℕ × ℕ)} {r : ℝ} (g : Good y v c (lo + 1) T r) : Good y v c lo T r := ⟨g.sign, g.sum, fun e he => (Nat.le_succ _).trans (g.low e he), g.nodup⟩

theorem term_sound {c k u s₁ s₂ : ℕ} {a b r : ℝ} {q : Option (List (ℕ × ℕ))} {T : List (ℕ × ℕ)} (e : val y v c k = a * b)
    (h1 : (s₁ = 0 → a = 0) ∧ (s₁ = 1 → a ≠ 0)) (h2 : (s₂ = 0 → b = 0) ∧ (s₂ = 1 → b ≠ 0)) (hu : a * b ≠ 0 → sv y v u = bit (a * b))
    (hq : ∀ T, q = some T → Good y v c (k + 1) T r) (h : term s₁ s₂ k u q = some T) : Good y v c k T (a * b + r) := by
  unfold term at h
  rw [beq_eq', beq_eq', beq_eq', beq_eq'] at h
  by_cases z1 : s₁ = 0
  · rw [decide_eq_true z1] at h; rw [h1.1 z1, zero_mul, zero_add]; exact (hq T h).mono
  by_cases z2 : s₂ = 0
  · rw [decide_eq_false z1, decide_eq_true z2] at h; rw [h2.1 z2, mul_zero, zero_add]; exact (hq T h).mono
  rw [decide_eq_false z1, decide_eq_false z2] at h
  by_cases o1 : s₁ = 1
  · by_cases o2 : s₂ = 1
    · rw [decide_eq_true o1, decide_eq_true o2] at h
      cases q with
      | none => exact absurd h (by simp [band])
      | some l =>
        obtain rfl := Option.some.inj h
        obtain ⟨g1, g2, g3, g4⟩ := hq l rfl
        have ne := mul_ne_zero (h1.2 o1) (h2.2 o2)
        refine ⟨fun x hx => ?_, by rw [List.map_cons, List.sum_cons, g2, e], fun x hx => ?_, ?_⟩
        rotate_left
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact le_rfl
          · exact (Nat.le_succ _).trans (g3 x hx)
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨fun m => ?_, g4⟩
          obtain ⟨x, hx, k'⟩ := List.mem_map.1 m
          have := g3 x hx; dsimp only at k'; omega
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨by rw [e]; exact ne, by rw [e]; exact hu ne⟩
        · exact g1 x hx
    · rw [decide_eq_true o1, decide_eq_false o2] at h; exact absurd h (by simp [band])
  · rw [decide_eq_false o1] at h; exact absurd h (by simp [band])

include U R in
theorem terms_sound {H Z K : List ℕ} (S : State y v H Z K) {c w : ℕ} {T : List (ℕ × ℕ)} (h : terms len B Z K c w = some T) : Good y v c 0 T 0 := by
  unfold terms at h
  have li := bk_lt c 0; have lj := bk_lt c 5; have la := bk_lt c 10; have lb := bk_lt c 15; have ld := bk_lt c 20
  have e0 : val y v c 0 = -D y v (bk c 0) (bk c 5) := by simp [val]
  have e1 : val y v c 1 = D y v (bk c 0) (bk c 10) * D y v (bk c 5) (bk c 10) := by simp [val]
  have e2 : val y v c 2 = D y v (bk c 0) (bk c 15) * D y v (bk c 5) (bk c 15) := by simp [val]
  have e3 : val y v c 3 = D y v (bk c 0) (bk c 20) * D y v (bk c 5) (bk c 20) := by simp [val]
  generalize bk c 0 = i at *; generalize bk c 5 = j at *; generalize bk c 10 = a at *; generalize bk c 15 = b at *; generalize bk c 20 = d at *
  cases g : (ed len B a b && ed len B a d && ed len B b d)
  · simp only [g] at h; exact absurd h (by simp)
  simp only [g, cond_true] at h
  simp only [Bool.and_eq_true] at g
  obtain ⟨⟨ab, ad⟩, bd⟩ := g
  have pr : ∀ x, x < 32 → D y v i x * D y v j x ≠ 0 → sv y v (dt i x (dt j x 0)) = bit (D y v i x * D y v j x) := fun x hx ne => by
    rw [sv_dt U li hx, sv_dt U lj hx, sv_zero, zero_add, bit_mul (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne), add_comm]
  have st : ∀ i j w, i < 32 → j < 32 → _ := fun i j w hi hj => status_sound (w := w) U R S hi hj
  have m := term_sound (y := y) (v := v) (c := c) (k := 0) (a := -D y v i j) (b := 1) (by rw [e0, mul_one]) ⟨fun k => by rw [(st i j _ li lj).1 k, neg_zero], fun k => neg_ne_zero.2 ((st i j _ li lj).2 k)⟩
    ⟨by simp, by simp⟩ (fun ne => by
      rw [mul_one] at ne ⊢
      rw [sv_xor, sv_dt U li lj, sv_zero, sv_one, zero_add, bit_neg' (neg_ne_zero.1 ne)])
    (fun T h => term_sound e1 (st i a _ li la) (st j a _ lj la) (pr a la)
      (fun T h => term_sound e2 (st i b _ li lb) (st j b _ lj lb) (pr b lb)
        (fun T h => term_sound (r := 0) e3 (st i d _ li ld) (st j d _ lj ld) (pr d ld) (fun T h => by
          obtain rfl := Option.some.inj h
          exact ⟨by simp, by simp, by simp, by simp⟩) h) h) h) h
  have f := (show IsFrame (y (v a)) (y (v b)) (y (v d)) from ⟨U.unit _, U.unit _, U.unit _, U.orth _ _ (R.edge ab).1, U.orth _ _ (R.edge ad).1, U.orth _ _ (R.edge bd).1⟩).inner (y (v i)) (y (v j))
  have z : -D y v i j * 1 + (D y v i a * D y v j a + (D y v i b * D y v j b + (D y v i d * D y v j d + 0))) = 0 := by unfold D; linarith
  rwa [z] at m

/-! ### Signs -/

theorem two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

theorem bit_eq {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (h : bit r = bit s) : 0 < r * s := by
  have := bit_mul hr hs
  rw [h] at this
  have z : bit s + bit s = 0 := by generalize bit s = q; revert q; decide
  rw [z] at this
  by_contra c
  have : bit (r * s) = 1 := by unfold bit; exact ite_eq_left (lt_of_le_of_ne (not_lt.1 c) (mul_ne_zero hr hs))
  simp_all

theorem bit_ne {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (h : bit r + bit s = 1) : r * s < 0 := by
  rw [← bit_mul hr hs] at h
  by_contra c
  have : bit (r * s) = 0 := by unfold bit; exact ite_eq_right c
  rw [this] at h; exact absurd h (by decide)

/-- If all further terms have the sign of the first, the sum is not zero. -/
theorem same_sign {a : ℝ} (ha : a ≠ 0) : ∀ l : List ℝ, (∀ b ∈ l, 0 < a * b) → a * (a + l.sum) > 0
  | [], _ => by rw [List.sum_nil, add_zero]; exact mul_self_pos.2 ha
  | b :: l, h => by
    have := same_sign ha l fun c hc => h c (List.mem_cons_of_mem _ hc)
    have := h b (by simp)
    rw [List.sum_cons]; nlinarith

/-- If all other terms have the sign opposite to `a` and all together have sum 0, then `|a|` is the sum of the other absolute values. -/
theorem other_sign {a : ℝ} (ha : a ≠ 0) : ∀ l : List ℝ, (∀ b ∈ l, a * b < 0) → |a| * l.sum = -a * (l.map fun b => |b|).sum
  | [], _ => by simp
  | b :: l, h => by
    have i := other_sign ha l fun c hc => h c (List.mem_cons_of_mem _ hc)
    have hb := h b (by simp)
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    have : |a| * b = -a * |b| := by
      rcases lt_or_gt_of_ne ha with n | n
      · have : 0 < b := by by_contra c; nlinarith
        rw [abs_of_neg n, abs_of_pos this]
      · have : b < 0 := by by_contra c; nlinarith
        rw [abs_of_pos n, abs_of_neg this]; ring
    linear_combination i + this

theorem abs_le_list : ∀ l : List ℝ, (∀ b ∈ l, b ≠ 0) → ∀ b ∈ l, |b| ≤ (l.map fun b => |b|).sum ∧ (2 ≤ l.length → |b| < (l.map fun b => |b|).sum)
  | [], _, b, hb => absurd hb (by simp)
  | c :: l, ne, b, hb => by
    rw [List.map_cons, List.sum_cons]
    have nn : 0 ≤ (l.map fun b => |b|).sum := List.sum_nonneg fun x hx => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg z
    have cp := abs_pos.2 (ne c (by simp))
    have IH := abs_le_list l fun b hb => ne b (List.mem_cons_of_mem _ hb)
    rcases List.mem_cons.1 hb with rfl | hb
    · refine ⟨by linarith, fun k => ?_⟩
      cases l with
      | nil => simp at k
      | cons d l =>
        have := (IH d (by simp)).1
        have := abs_pos.2 (ne d (by simp)); linarith
    · have := (IH b hb).1
      exact ⟨by linarith, fun _ => by linarith⟩

theorem greatest {a : ℝ} (ha : a ≠ 0) {l : List ℝ} (h : ∀ b ∈ l, a * b < 0) (s : a + l.sum = 0) : ∀ b ∈ l, |b| ≤ |a| ∧ (2 ≤ l.length → |b| < |a|) := by
  have := other_sign ha l h
  rw [show l.sum = -a by linarith] at this
  have e : |a| = (l.map fun b => |b|).sum := by apply mul_left_cancel₀ (neg_ne_zero.2 ha); linarith
  rw [e]
  exact abs_le_list l fun b hb z => by have := h b hb; rw [z, mul_zero] at this; exact lt_irrefl _ this

/-- Take the term `s` out of the list. -/
theorem take_out (f : ℕ → ℝ) {s : ℕ} : ∀ T : List (ℕ × ℕ), (T.map Prod.fst).Nodup → s ∈ T.map Prod.fst →
    f s + ((T.filter fun e => e.1 ≠ s).map fun e => f e.1).sum = (T.map fun e => f e.1).sum ∧ (T.filter fun e => e.1 ≠ s).length + 1 = T.length
  | [], _, h => absurd h (by simp)
  | (k, u) :: T, nd, h => by
    rw [List.map_cons, List.nodup_cons] at nd
    by_cases e : k = s
    · subst e
      have : (T.filter fun e => e.1 ≠ k) = T := List.filter_eq_self.2 fun x hx => by
        rw [decide_eq_true_eq]; exact fun c => nd.1 (List.mem_map.2 ⟨x, hx, c⟩)
      rw [List.filter_cons_of_neg (by simp), this]; simp
    · have m : s ∈ T.map Prod.fst := by
        rw [List.map_cons] at h; exact (List.mem_cons.1 h).resolve_left (Ne.symm e)
      obtain ⟨a, b⟩ := take_out f T nd.2 m
      rw [List.filter_cons_of_pos (by simpa using e), List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ← a, List.length_cons, List.length_cons, b]
      exact ⟨by ring, rfl⟩

/-! ### Comparisons -/

theorem find_mem {s u : ℕ} : ∀ {T : List (ℕ × ℕ)}, find s T = some u → (s, u) ∈ T
  | [], h => absurd h (by simp [find])
  | (k, w) :: T, h => by
    rw [find, beq_eq'] at h
    by_cases e : k = s
    · rw [decide_eq_true e] at h; obtain rfl := Option.some.inj h; rw [e]; simp
    · rw [decide_eq_false e] at h; exact List.mem_cons_of_mem _ (find_mem h)

theorem sv_sel {H Z K : List ℕ} (S : State y v H Z K) (l : List ℕ) : sv y v (sel H l) = 0 := ev_sel _ H S.hyp l

include U R in
theorem go_sv {k c acc : ℕ} (h : go len B k isOne c acc = true) : sv y v acc = 1 := go_one U.signSystem R h

include U R in
theorem opposite_sound {H Z K : List ℕ} (S : State y v H Z K) {s u : ℕ} : ∀ (T : List (ℕ × ℕ)) (pf : List (List ℕ × ℕ × ℕ)), opposite len B H s u T pf = true →
    ∀ e ∈ T, e.1 ≠ s → sv y v u + sv y v e.2 = 1
  | [], _, _, e, he, _ => absurd he (by simp)
  | (k, w) :: T, pf, h, e, he, ne => by
    by_cases c : k = s
    · have h : opposite len B H s u T pf = true := by cases pf <;> simpa [opposite, beq_eq', c] using h
      rcases List.mem_cons.1 he with rfl | he
      · exact absurd c ne
      · exact opposite_sound S T pf h e he ne
    · cases pf with
      | nil => exact absurd h (by simp [opposite, beq_eq', c])
      | cons p pf =>
        obtain ⟨hh, n, r⟩ := p
        have h : (go len B n isOne r (Nat.xor (Nat.xor u w) (sel H hh)) && opposite len B H s u T pf) = true := by simpa [opposite, beq_eq', c] using h
        rw [Bool.and_eq_true] at h
        rcases List.mem_cons.1 he with rfl | he
        · have := go_sv U R h.1
          rwa [sv_xor, sv_xor, sv_sel S, add_zero] at this
        · exact opposite_sound S T pf h.2 e he ne

/-- The logarithm at every place. -/
noncomputable def lg (y : V → E) (v : ℕ → V) : ℕ → ℝ := lval v (fun p q => Real.log |⟪y p, y q⟫_ℝ|) fun c a b => Real.log |W (y a) (y c) (y b)|

include U in
theorem lg_pk {i j : ℕ} (hi : i < 32) (hj : j < 32) : lg y v (kD.pk i j) = Real.log |D y v i j| := by
  have S := U.sizeSystem
  have z : ∀ i, i < 32 → Real.log |D y v i i| = 0 := fun i _ => S.closed _
  unfold lg lval
  rcases pk_cases i j with ⟨a, h⟩ | ⟨a, h⟩ <;> rw [h]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), show (32 * i + j) / 32 = i by omega, show (32 * i + j) % 32 = j by omega]; rfl
  · by_cases c : 32 * j + i = 0
    · rw [ite_eq_left c, show i = 0 by omega, show j = 0 by omega, z 0 (by norm_num)]
    · rw [ite_eq_right c, ite_eq_left (by omega), show (32 * j + i) / 32 = j by omega, show (32 * j + i) % 32 = i by omega, D_symm]; rfl

include U in
theorem lin_logs {m c k : ℕ} {l : List (ℕ × ℕ)} (h : val y v c k ≠ 0) : lin (lg y v) (logs m c k l) = m * Real.log |val y v c k| + lin (lg y v) l := by
  unfold logs
  rw [beq_eq']
  by_cases e : k = 0
  · rw [decide_eq_true e]
    change m * lg y v _ + _ = _
    rw [lg_pk U (bk_lt _ _) (bk_lt _ _), val, ite_eq_left e, abs_neg]
  · rw [decide_eq_false e]
    change m * lg y v _ + (m * lg y v _ + _) = _
    unfold val at h ⊢
    rw [ite_eq_right e] at h ⊢
    rw [lg_pk U (bk_lt _ _) (bk_lt _ _), lg_pk U (bk_lt _ _) (bk_lt _ _), abs_mul, Real.log_mul (abs_ne_zero.2 (left_ne_zero_of_mul h)) (abs_ne_zero.2 (right_ne_zero_of_mul h))]; ring

include U R in
theorem comp_sound {H Z K : List ℕ} (S : State y v H Z K) {q : Comp} (h : okComp len B H Z K q = true) : val y v q.c q.s ≠ 0 ∧ val y v q.c q.t ≠ 0 ∧
    Real.log |val y v q.c q.t| ≤ Real.log |val y v q.c q.s| ∧ (strict len B Z K q = true → 0 < q.m ∧ Real.log |val y v q.c q.t| < Real.log |val y v q.c q.s|) := by
  unfold okComp at h
  unfold strict
  cases e : terms len B Z K q.c q.w with
  | none => rw [e] at h; exact absurd h (by simp)
  | some T =>
    rw [e] at h
    dsimp only at h ⊢
    have g := terms_sound U R S e
    cases f : find q.s T with
    | none => rw [f] at h; exact absurd h (by simp)
    | some u =>
      rw [f] at h
      dsimp only at h
      cases f' : find q.t T with
      | none => rw [f'] at h; exact absurd h (by simp)
      | some u' =>
        rw [f'] at h
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq', decide_eq_false_iff_not] at h
        have ms := find_mem f; have mt := find_mem f'
        have gs := g.sign _ ms; have gt := g.sign _ mt
        obtain ⟨so, ln⟩ := take_out (val y v q.c) T g.nodup (List.mem_map.2 ⟨_, ms, rfl⟩)
        rw [g.sum] at so
        have key := greatest gs.1 (l := (T.filter fun e => e.1 ≠ q.s).map fun e => val y v q.c e.1) (fun b hb => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
          obtain ⟨hx, ne⟩ := List.mem_filter.1 hx
          have := opposite_sound U R S T q.pf h.2 x hx (by simpa using ne)
          have gx := g.sign x hx
          rw [gs.2, gx.2] at this
          exact bit_ne gs.1 gx.1 this) so (val y v q.c q.t) (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨mt, by simpa using Ne.symm h.1⟩, rfl⟩)
        refine ⟨gs.1, gt.1, Real.log_le_log (abs_pos.2 gt.1) key.1, fun st => ?_⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq', decide_eq_false_iff_not] at st
        have l3 := Nat.le_of_ble_eq_true st.2
        exact ⟨Nat.pos_of_ne_zero st.1, Real.log_lt_log (abs_pos.2 gt.1) (key.2 (by rw [List.length_map]; exact Nat.le_of_succ_le_succ (le_of_le_of_eq l3 ln.symm)))⟩

include U R in
theorem comps_sound {H Z K : List ℕ} (S : State y v H Z K) (X Y : List (ℕ × ℕ)) : ∀ Q : List Comp, Q.all (okComp len B H Z K) = true →
    lin (lg y v) (less Q X) - lin (lg y v) X ≤ lin (lg y v) (more Q Y) - lin (lg y v) Y ∧
    (Q.any (strict len B Z K) = true → lin (lg y v) (less Q X) - lin (lg y v) X < lin (lg y v) (more Q Y) - lin (lg y v) Y)
  | [], _ => by simp [less, more]
  | q :: Q, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨a, b, c, d⟩ := comp_sound U R S h.1
    obtain ⟨i, j⟩ := comps_sound S X Y Q h.2
    rw [less, more, lin_logs U b, lin_logs U a, List.any_cons, Bool.or_eq_true]
    have m0 : (0 : ℝ) ≤ q.m := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left c m0
    refine ⟨by linarith, fun k => ?_⟩
    rcases k with k | k
    · obtain ⟨p, l⟩ := d k
      have := mul_lt_mul_of_pos_left l (show (0 : ℝ) < q.m by exact_mod_cast p); linarith
    · have := j k; linarith

include U R in
theorem rows_sound : ∀ L : List (ℕ × ℕ), (L.all fun e => isRow len B e.2) = true → lin (lg y v) (dots L) = lin (lg y v) (wedges L) ∧
    ∀ e ∈ wedges L, lg y v e.2 ≤ 0 ∧ (inBase len B e.2 = true → lg y v e.2 = 0)
  | [], _ => by simp [dots, wedges]
  | (m, r) :: L, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨i, j⟩ := rows_sound L h.2
    have S := U.sizeSystem
    have w := (R.walk (show walk len B (bt r) (bt (r >>> 5)) (bt (r >>> 10)) (bt (r >>> 15)) = true from h.1)).1
    have e0 := lval_dot (v := v) S r
    rw [S.path _ _ _ _ w] at e0
    have e1 := lval_wedge (v := v) S (x := bt (r >>> 5)) (bt_lt r) (bt_lt (r >>> 10))
    have e2 := lval_wedge (v := v) S (x := bt (r >>> 10)) (bt_lt (r >>> 5)) (bt_lt (r >>> 15))
    have one : ∀ x i j, i < 32 → j < 32 → G.Adj (v x) (v i) → G.Adj (v x) (v j) → v i ≠ v j → lg y v (1024 * (x + 1) + kD.pk i j) ≤ 0 ∧
        (inBase len B (1024 * (x + 1) + kD.pk i j) = true → lg y v (1024 * (x + 1) + kD.pk i j) = 0) := fun x i j hi hj xi xj ij => by
      have e := lval_wedge (v := v) S (x := x) hi hj
      refine ⟨by unfold lg; rw [e]; exact S.nonpos _ _ _ xi xj ij, fun h => ?_⟩
      have a : G.Adj (v i) (v j) := by
        unfold inBase at h
        rcases pk_cases i j with ⟨_, k⟩ | ⟨_, k⟩ <;> rw [k] at h
        · rw [show (1024 * (x + 1) + (32 * i + j)) % 1024 / 32 = i by omega, show (1024 * (x + 1) + (32 * i + j)) % 32 = j by omega] at h
          exact (R.edge h).1
        · rw [show (1024 * (x + 1) + (32 * j + i)) % 1024 / 32 = j by omega, show (1024 * (x + 1) + (32 * j + i)) % 32 = i by omega] at h
          exact (R.edge h).1.symm
      unfold lg; rw [e]; exact S.base _ _ _ xi xj a
    refine ⟨?_, fun e he => ?_⟩
    · change m * lg y v (kD r) + _ = m * lg y v (k1 r) + (m * lg y v (k2 r) + _)
      rw [i]
      have : lg y v (kD r) = lg y v (k1 r) + lg y v (k2 r) := by unfold lg k1 k2; rw [e0, e1, e2]
      rw [this]; ring
    · rcases List.mem_cons.1 he with rfl | he
      · exact one _ _ _ (bt_lt _) (bt_lt _) w.pa.symm w.ab w.pb
      · rcases List.mem_cons.1 he with rfl | he
        · exact one _ _ _ (bt_lt _) (bt_lt _) w.ab.symm w.bq w.aq
        · exact j e he

include U R in
/-- What the weak form gives: `lin` of the comparisons, and the two ways to a contradiction. -/
theorem weak_sound {H Z K : List ℕ} (S : State y v H Z K) {Q : List Comp} {A N X : List (ℕ × ℕ)} (h : weak len B H Z K Q A N X = true) :
    lin (lg y v) (wedges N) ≤ lin (lg y v) (wedges A) ∧ Q.any (strict len B Z K) ≠ true ∧
    ∀ k, lg y v k < 0 → inBase len B k = false → total k X = 0 := by
  simp only [weak, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h3⟩, h4⟩, h5⟩, h7⟩ := h
  have c := comps_sound U R S (dots A) (dots N) Q h1
  obtain ⟨a1, a2⟩ := rows_sound U R A h3
  obtain ⟨n1, n2⟩ := rows_sound U R N h4
  have z : lg y v 0 = 0 := by unfold lg lval; exact ite_eq_left rfl
  have e := lin_congr (f := lg y v) (X := less Q (dots A)) (Y := more Q (dots N)) fun e he => by
    by_cases k : e.2 = 0
    · exact Or.inl (by rw [k, z])
    · exact Or.inr (same_sound h5 e.2 (by rw [beq_eq', decide_eq_false k]; rfl))
  have neg : ∀ e, e ∈ wedges N ∨ e ∈ wedges A → lg y v e.2 ≤ 0 := fun e he => he.elim (fun k => (n2 e k).1) fun k => (a2 e k).1
  have cf : ∀ e ∈ wedges N, lg y v e.2 = 0 ∨ total e.2 (wedges N) ≤ total e.2 (wedges A) := fun e he => by
    cases b : inBase len B e.2
    · have := same_sound h7 e.2 (by rw [b]; rfl)
      rw [total_append] at this; right; omega
    · exact Or.inl ((n2 e he).2 b)
  have l := lin_le neg cf
  refine ⟨by linarith [c.1], fun k => by linarith [c.2 k], fun k fk b => by_contra fun ne => ?_⟩
  have t := same_sound h7 k (by rw [b]; rfl)
  rw [total_append] at t
  have := lin_lt neg cf fk (k := k) (by omega)
  linarith [c.1]

include U R in
theorem sizes_sound {H Z K : List ℕ} (S : State y v H Z K) {Q : List Comp} {A N X : List (ℕ × ℕ)} : sizes len B H Z K Q A N X ≠ true := fun h => by
  rw [sizes, Bool.and_eq_true] at h
  exact (weak_sound U R S h.1).2.1 h.2

include U R in
theorem thin_sound {H Z K : List ℕ} (S : State y v H Z K) {e : ℕ} {Q : List Comp} {A N X : List (ℕ × ℕ)} : sizesThin len B H Z K e Q A N X ≠ true := fun h => by
  simp only [sizesThin, Bool.and_eq_true, neq_iff, beq_eq', decide_eq_true_eq] at h
  obtain ⟨w, ⟨⟨⟨ap, aq⟩, st⟩, pq⟩, lt⟩ := h
  cases X with
  | nil => exact absurd lt (by simp)
  | cons s X =>
  obtain ⟨m, k⟩ := s
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq', decide_eq_true_eq, decide_eq_false_iff_not] at lt
  obtain ⟨⟨m0, rfl⟩, ib⟩ := lt
  have hp := bk_lt e 5; have hq := bk_lt e 10
  generalize bk e 0 = a at *; generalize bk e 5 = p at *; generalize bk e 10 = q at *
  have t := total_cons (1024 * (a + 1) + kD.pk p q) m (1024 * (a + 1) + kD.pk p q) X
  rw [ite_eq_left rfl] at t
  refine m0 (Nat.eq_zero_of_add_eq_zero_right (t.symm.trans ((weak_sound U R S w).2.2 _ ?_ ib)))
  have d := (status_sound U R S hp hq).2 st
  have E := R.edge ap; have F := R.edge aq
  have ne : v p ≠ v q := fun k => pq (R.inj E.2.2 F.2.2 k)
  have W0 := U.wedge_ne E.1 F.1 ne
  have sq := W_sq (U.unit (v p)) (U.unit (v a)) (U.unit (v q)) (U.orth _ _ E.1.symm) (U.orth _ _ F.1)
  unfold lg
  rw [lval_wedge U.sizeSystem hp hq]
  refine Real.log_neg (abs_pos.2 W0) ?_
  have pos : 0 < ⟪y (v p), y (v q)⟫_ℝ ^ 2 := by have := d; unfold D at this; positivity
  exact (sq_lt_one_iff₀ (abs_nonneg _)).1 (by rw [sq_abs]; linarith)

/-! ### Trees -/

theorem first_other {c : ℕ} {T : List (ℕ × ℕ)} {e : ℕ × ℕ} (g : Good y v c 0 (e :: T) 0) (h : ∀ x ∈ T, sv y v e.2 = sv y v x.2) : False := by
  have ge := g.sign e (by simp)
  have := same_sign ge.1 (T.map fun x => val y v c x.1) fun b hb => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    have gx := g.sign x (List.mem_cons_of_mem _ hx)
    exact bit_eq ge.1 gx.1 (by rw [← ge.2, ← gx.2, h x hx])
  have s := g.sum
  rw [List.map_cons, List.sum_cons] at s
  rw [s, mul_zero] at this; exact lt_irrefl _ this

/-- Equal or different signs, as new hypotheses. -/
theorem same_or (a b : ℕ) : (sv y v a = sv y v b ∧ sv y v (Nat.xor a b) = 0) ∨ sv y v (Nat.xor (Nat.xor a b) 1) = 0 := by
  simp only [sv_xor, sv_one]
  generalize sv y v a = p; generalize sv y v b = q; revert p q; decide

include U R in
/-- **A tree that passes refutes the rays.** -/
theorem tree_sound (t : Tree) : ∀ H Z K : List ℕ, State y v H Z K → tree len B t H Z K ≠ true := by
  induction t with
  | stop => intro H Z K _ h; exact absurd h (by simp [tree])
  | leaf l k c =>
    intro H Z K S h
    have := go_sv U R (show go len B k isOne c (sel H l) = true from h)
    rw [sv_sel S] at this; exact absurd this (by decide)
  | clause c w t₁ t₂ t₃ i₁ i₂ i₃ =>
    intro H Z K S h
    unfold tree at h
    cases e : terms len B Z K c w with
    | none => rw [e] at h; exact absurd h (by simp)
    | some T =>
      rw [e] at h
      have g := terms_sound U R S e
      match T, g, h with
      | [], _, h => exact absurd h (by simp)
      | [_], g, _ => exact first_other g (by simp)
      | [a, b₁], g, h =>
        simp only [differ, force_eq] at h
        rcases same_or (y := y) (v := v) a.2 b₁.2 with s₁ | s₁
        · exact first_other g (by simpa using s₁.1)
        · exact i₁ _ _ _ (S.addH s₁) h
      | [a, b₁, b₂], g, h =>
        simp only [differ, agree, force_eq, Bool.and_eq_true] at h
        rcases same_or (y := y) (v := v) a.2 b₁.2 with s₁ | s₁
        · rcases same_or (y := y) (v := v) a.2 b₂.2 with s₂ | s₂
          · refine first_other g fun x hx => ?_
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            exacts [s₁.1, s₂.1]
          · exact i₂ _ _ _ ((S.addH s₁.2).addH s₂) h.2
        · exact i₁ _ _ _ (S.addH s₁) h.1
      | [a, b₁, b₂, b₃], g, h =>
        simp only [differ, agree, force_eq, Bool.and_eq_true] at h
        rcases same_or (y := y) (v := v) a.2 b₁.2 with s₁ | s₁
        · rcases same_or (y := y) (v := v) a.2 b₂.2 with s₂ | s₂
          · rcases same_or (y := y) (v := v) a.2 b₃.2 with s₃ | s₃
            · refine first_other g fun x hx => ?_
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl
              exacts [s₁.1, s₂.1, s₃.1]
            · exact i₃ _ _ _ (((S.addH s₁.2).addH s₂.2).addH s₃) h.2
          · exact i₂ _ _ _ ((S.addH s₁.2).addH s₂) h.1.2
        · exact i₁ _ _ _ (S.addH s₁) h.1.1
      | _ :: _ :: _ :: _ :: _ :: _, _, h => exact absurd h (by simp)
  | zero i j s t is it =>
    intro H Z K S h
    simp only [tree, Bool.and_eq_true] at h
    have hi : i < 32 := Nat.le_of_ble_eq_true h.1.1.1
    have hj : j < 32 := Nat.le_of_ble_eq_true h.1.1.2
    by_cases c : D y v i j = 0
    · exact is _ _ _ (S.addZ hi hj c) h.1.2
    · exact it _ _ _ (S.addK hi hj c) h.2
  | bit ps s t is it =>
    intro H Z K S h
    simp only [tree, force_eq, Bool.and_eq_true] at h
    rcases two (sv y v (signsOf ps)) with c | c
    · exact is _ _ _ (S.addH c) h.1
    · exact it _ _ _ (S.addH (by rw [sv_xor, c, sv_one]; decide)) h.2
  | size Q A N X => exact fun H Z K S h => sizes_sound U R S h
  | thin e Q A N X => exact fun H Z K S h => thin_sound U R S h

end

/-! ### Graphs and lists -/

theorem check_sound {n len bits : ℕ} (hn : 0 < n) {c : Cert} (h : check n len bits c = true) : ¬∃ x, IsEmbedding (digitGraph n len bits) x := by
  cases c with
  | parity c => exact parity_sound hn h
  | tree t =>
    rintro ⟨_, hx⟩
    obtain ⟨y, hy⟩ := exists_unit hx
    rw [check, Bool.and_eq_true] at h
    exact tree_sound hy (read_digits hn h.1) t [] [] [] ⟨by simp, fun _ _ _ _ k => absurd k (by simp [mem]), fun _ _ _ _ k => absurd k (by simp [mem])⟩ h.2

theorem checkAll_sound {n m : ℕ} (hn : 0 < n) (h62 : n ≤ 62) : ∀ (l : List ℕ) (cs : List Cert), checkAll n (6 * m) l cs = true → (∀ b ∈ l, b < 64 ^ m) →
    ∀ b ∈ l, NotEmbeddable (g6Of n m b)
  | [], _, _, _, b, hb => absurd hb (by simp)
  | s :: l, [], h, _, _, _ => absurd h (by simp [checkAll])
  | s :: l, c :: cs, h, small, b, hb => by
    rw [checkAll, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hb with rfl | hb
    · rw [notEmbeddable_iff h62 (small b (by simp))]; exact check_sound hn h.1
    · exact checkAll_sound hn h62 l cs h.2 (fun b hb => small b (List.mem_cons_of_mem _ hb)) b hb

end EvenPatterns
