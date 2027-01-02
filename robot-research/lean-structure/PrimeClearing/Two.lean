import PrimeClearing.Row

/-!
# Two primes, two component tests (math-model 110e, section 3)
-/

open PrimeRetraction Matrix

namespace PrimeClearing

/-- Representatives of squared lengths `A = 1`, `B = 5`, `C = 2`, `D = 6`, `W = 3`, integral away from 3 and 5, of different rays; every ray is in a base and has three neighbours. -/
structure Family15 {V : Type} (x : V → Q3) (L : V → ℤ) : Prop where
  len : ∀ v, dq (x v) (x v) = L v
  labels : ∀ v, L v = 1 ∨ L v = 2 ∨ L v = 3 ∨ L v = 5 ∨ L v = 6
  away : ∀ q : ℕ, q.Prime → q ≠ 3 → q ≠ 5 → ∀ v, AtV q (x v)
  rays : ∀ u v, u ≠ v → ∀ c : ℚ, x u ≠ c • x v
  base : ∀ v, ∃ u w, dq (x v) (x u) = 0 ∧ dq (x v) (x w) = 0 ∧ dq (x u) (x w) = 0
  degree : ∀ v, ∃ f : Fin 3 → V, Function.Injective f ∧ ∀ i, dq (x v) (x (f i)) = 0

/-- Connected inside the rays with a label in `s`, by right angles (the induced graph). -/
def Conn {V : Type} (x : V → Q3) (L : V → ℤ) (s : Set ℤ) : V → V → Prop := Relation.ReflTransGen fun u v => dq (x u) (x v) = 0 ∧ L u ∈ s ∧ L v ∈ s

theorem dq_comm (x y : Q3) : dq x y = dq y x := by unfold dq; ring

theorem three : Nat.Prime 3 := by norm_num
theorem five : Nat.Prime 5 := by norm_num

theorem nonsplit_iff (q : ℕ) (q0 : 0 < q) (d : ℤ) : Nonsplit q d ↔ ∀ r ∈ Finset.range q, ¬(q : ℤ) ∣ (r : ℤ) * r + d := by
  constructor
  · intro h r _ k; exact h ⟨r, k⟩
  · rintro h ⟨l, hl⟩
    have q0' : (0 : ℤ) < q := by exact_mod_cast q0
    have b := Int.emod_nonneg l q0'.ne'
    refine h (l % q).toNat (Finset.mem_range.2 (by have := Int.emod_lt_of_pos l q0'; omega)) ?_
    rw [Int.toNat_of_nonneg b]
    have e : l = q * (l / q) + l % q := (Int.mul_ediv_add_emod l q).symm
    have : l % q * (l % q) + d = l * l + d - q * (l / q * (l + l % q)) := by linear_combination (-(l + l % q)) * e
    rw [this]; exact dvd_sub hl (dvd_mul_right _ _)

theorem ns31 : Nonsplit 3 1 := (nonsplit_iff 3 (by norm_num) 1).2 (by decide)
theorem ns52 : Nonsplit 5 2 := (nonsplit_iff 5 (by norm_num) 2).2 (by decide)
theorem ns53 : Nonsplit 5 3 := (nonsplit_iff 5 (by norm_num) 3).2 (by decide)

/-- Squares of rationals that are integers. -/
theorem int_square {n : ℤ} {r : ℚ} (h : r ^ 2 = n) : ∃ m : ℤ, m * m = n := by
  have := (Rat.isSquare_intCast_iff (z := n)).1 ⟨r, by rw [← h]; ring⟩
  obtain ⟨m, hm⟩ := this; exact ⟨m, hm.symm⟩

/-- The product of the three squared lengths of a base is a square. -/
theorem base_square (x y z : Q3) (xy : dq x y = 0) (xz : dq x z = 0) (yz : dq y z = 0) :
    (x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) + x 2 * (y 0 * z 1 - y 1 * z 0)) ^ 2 = dq x x * dq y y * dq z z := by
  have g : (x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) + x 2 * (y 0 * z 1 - y 1 * z 0)) ^ 2 =
      dq x x * (dq y y * dq z z - dq y z ^ 2) - dq x y * (dq x y * dq z z - dq y z * dq x z) + dq x z * (dq x y * dq y z - dq y y * dq x z) := by unfold dq; ring
  rw [g, xy, xz, yz]; ring

/-- The five squared lengths. -/
def lengths : Finset ℤ := {1, 2, 3, 5, 6}
/-- The squares up to 225. -/
def squares : Finset ℤ := (Finset.range 16).image fun k : ℕ => ((k * k : ℕ) : ℤ)

theorem small : ∀ a ∈ lengths, ∀ b ∈ lengths, ∀ c ∈ lengths, a * b * c < 256 := by decide +kernel
/-- `AAA`, `ABB`, `ACC`, `WCD` in some order. -/
def BaseType (a b c : ℤ) : Prop := (a = 1 ∧ b = c) ∨ (b = 1 ∧ a = c) ∨ (c = 1 ∧ a = b) ∨ (a = 3 ∧ b = 2 ∧ c = 6) ∨ (a = 3 ∧ b = 6 ∧ c = 2) ∨ (a = 2 ∧ b = 3 ∧ c = 6) ∨
      (a = 2 ∧ b = 6 ∧ c = 3) ∨ (a = 6 ∧ b = 3 ∧ c = 2) ∨ (a = 6 ∧ b = 2 ∧ c = 3)
instance (a b c : ℤ) : Decidable (BaseType a b c) := by unfold BaseType; infer_instance
def NA (a b : ℤ) : Prop := a = 1 → b = 1 ∨ b = 2 ∨ b = 5
instance (a b : ℤ) : Decidable (NA a b) := by unfold NA; infer_instance
def NW (a b : ℤ) : Prop := a = 3 → b = 2 ∨ b = 6
instance (a b : ℤ) : Decidable (NW a b) := by unfold NW; infer_instance
theorem types : ∀ a ∈ lengths, ∀ b ∈ lengths, ∀ c ∈ lengths, a * b * c ∈ squares → NA a b → NA a c → NA b c → NW a b → NW a c → BaseType a b c := by decide +kernel

theorem zero_of_dq {y : Q3} (k : dq y y = 0) (i : Fin 3) : y i = 0 := by
  unfold dq at k
  have a0 := mul_self_nonneg (y 0); have a1 := mul_self_nonneg (y 1); have a2 := mul_self_nonneg (y 2)
  have h : y i * y i = 0 := by
    fin_cases i
    · change y 0 * y 0 = 0; linarith
    · change y 1 * y 1 = 0; linarith
    · change y 2 * y 2 = 0; linarith
  exact mul_self_eq_zero.1 h

section family
variable {V : Type} {x : V → Q3} {L : V → ℤ}

theorem pair_zero {q : ℕ} (hq : q.Prime) {a b : Q3} {d e : ℤ} (aa : dq a a = d) (bb : dq b b = e) (ab : dq a b = 0) : ∃ R : Matrix (Fin 3) (Fin 3) ℚ, R * Rᵀ = 1 ∧ AtV q (R *ᵥ a) ∧ AtV q (R *ᵥ b) := by
  obtain ⟨R, t, h⟩ := clear_all hq ![a, b] fun i j => by
    have z : At q 0 := by simpa using at_int hq 0
    fin_cases i <;> fin_cases j
    · change At q (dq a a); rw [aa]; exact at_int hq d
    · change At q (dq a b); rw [ab]; exact z
    · change At q (dq b a); rw [dq_comm, ab]; exact z
    · change At q (dq b b); rw [bb]; exact at_int hq e
  exact ⟨R, t.orth, h 0, h 1⟩

theorem excl {q : ℕ} (hq : q.Prime) {a b : Q3} {d e : ℤ} (aa : dq a a = d) (bb : dq b b = e) (ab : dq a b = 0) (ns : Nonsplit q d) (qe : (q : ℤ) ∣ e) (qe2 : ¬(q : ℤ) ^ 2 ∣ e) : False := by
  obtain ⟨R, o, h1, h2⟩ := pair_zero hq aa bb ab
  exact no_nonsplit_singular hq h1 h2 (by rw [dq_turn o, aa]) (by rw [dq_turn o, bb]) ns qe qe2 (by rw [dq_turn o, ab])

/-- **Neighbours of `A`**: only `A`, `B`, `C`. -/
theorem nbr_A (F : Family15 x L) {u v : V} (h : dq (x u) (x v) = 0) (hu : L u = 1) : L v = 1 ∨ L v = 2 ∨ L v = 5 := by
  have n := fun (q3 : (3 : ℤ) ∣ L v) (q9 : ¬(3 : ℤ) ^ 2 ∣ L v) => excl three (F.len u) (F.len v) h (by rw [hu]; exact ns31) (by exact_mod_cast q3) (by exact_mod_cast q9)
  rcases F.labels v with e | e | e | e | e
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact (n (by rw [e]) (by rw [e]; decide)).elim
  · exact Or.inr (Or.inr e)
  · exact (n (by rw [e]; decide) (by rw [e]; decide)).elim

/-- **Neighbours of `W`**: only `C` and `D`. -/
theorem nbr_W (F : Family15 x L) {u v : V} (h : dq (x u) (x v) = 0) (hu : L u = 3) : L v = 2 ∨ L v = 6 := by
  rcases F.labels v with e | e | e | e | e
  · rcases nbr_A F (by rw [dq_comm]; exact h) e with a | a | a <;> omega
  · exact Or.inl e
  · obtain ⟨R, o, h1, h2⟩ := pair_zero three (F.len u) (F.len v) h
    obtain ⟨k, hk⟩ := singular_pair three h1 h2 (by rw [dq_turn o, F.len]) (by rw [dq_turn o, F.len]) (by rw [hu]; decide) (by rw [hu]; decide) (by rw [e]; decide) (by rw [dq_turn o, h])
    rw [hu, e] at hk
    have : ∃ l : ℤ, ((3 : ℕ) : ℤ) ∣ l * l + 1 := ⟨k, by obtain ⟨m, hm⟩ := hk; exact ⟨m, by push_cast at hm ⊢; linarith⟩⟩
    exact (ns31 this).elim
  · exact (excl five (F.len u) (F.len v) h (by rw [hu]; exact ns53) (by rw [e]; decide) (by rw [e]; decide)).elim
  · exact Or.inr e

/-- **The base types** `AAA`, `ABB`, `ACC`, `WCD`, seen from one ray. -/
theorem base_type (F : Family15 x L) {u v w : V} (uv : dq (x u) (x v) = 0) (uw : dq (x u) (x w) = 0) (vw : dq (x v) (x w) = 0) :
    (L u = 1 ∧ L v = L w) ∨ (L v = 1 ∧ L u = L w) ∨ (L w = 1 ∧ L u = L v) ∨ (L u = 3 ∧ L v = 2 ∧ L w = 6) ∨ (L u = 3 ∧ L v = 6 ∧ L w = 2) ∨ (L u = 2 ∧ L v = 3 ∧ L w = 6) ∨
      (L u = 2 ∧ L v = 6 ∧ L w = 3) ∨ (L u = 6 ∧ L v = 3 ∧ L w = 2) ∨ (L u = 6 ∧ L v = 2 ∧ L w = 3) := by
  have s := base_square (x u) (x v) (x w) uv uw vw
  rw [F.len, F.len, F.len] at s
  obtain ⟨m, hm⟩ := int_square (n := L u * L v * L w) (by rw [s]; push_cast; ring)
  have mT : ∀ v, L v ∈ lengths := fun v => by rcases F.labels v with e | e | e | e | e <;> rw [e] <;> decide
  have b := small _ (mT u) _ (mT v) _ (mT w)
  rw [← hm] at b
  have b1 : m < 16 := by nlinarith
  have b2 : -16 < m := by nlinarith
  have mem : L u * L v * L w ∈ squares := Finset.mem_image.2 ⟨m.natAbs, Finset.mem_range.2 (by omega), by rw [← hm]; exact Int.natAbs_mul_self⟩
  exact types _ (mT u) _ (mT v) _ (mT w) mem (nbr_A F uv) (nbr_A F uw) (nbr_A F vw) (nbr_W F uv) (nbr_W F uw)

/-- A neighbour of `v` is at level zero when `v` is, for the nonsplit and the singular lengths. -/
theorem pass {q : ℕ} (hq : q.Prime) (F : Family15 x L) {u v : V} (h : dq (x u) (x v) = 0) (hu : AtV q (x u)) (c : Nonsplit q (L u) ∨ (q : ℤ) ∣ L u ∧ ¬(q : ℤ) ^ 2 ∣ L u) : AtV q (x v) := by
  have self : At q (dq (x v) (x v)) := by rw [F.len]; exact at_int hq _
  rcases c with c | c
  · exact nonsplit_row hq hu (F.len u) c self (by rw [h]; simpa using at_int hq 0)
  · exact singular_row hq hu (F.len u) c.1 c.2 self h

theorem pass_conn {q : ℕ} (hq : q.Prime) (F : Family15 x L) {s : Set ℤ} (hs : ∀ d ∈ s, Nonsplit q d ∨ (q : ℤ) ∣ d ∧ ¬(q : ℤ) ^ 2 ∣ d) {u v : V} (h : Conn x L s u v) (hu : AtV q (x u)) : AtV q (x v) := by
  induction h with
  | refl => exact hu
  | tail _ h ih => exact pass hq F h.1 ih (hs _ h.2.1)

theorem ok3 : ∀ d : ℤ, d = 1 ∨ d = 3 ∨ d = 6 → Nonsplit 3 d ∨ ((3 : ℕ) : ℤ) ∣ d ∧ ¬((3 : ℕ) : ℤ) ^ 2 ∣ d := by
  rintro d (rfl | rfl | rfl); exacts [Or.inl ns31, Or.inr (by decide), Or.inr (by decide)]
theorem ok5 : ∀ d : ℤ, d = 2 ∨ d = 3 ∨ d = 5 → Nonsplit 5 d ∨ ((5 : ℕ) : ℤ) ∣ d ∧ ¬((5 : ℕ) : ℤ) ^ 2 ∣ d := by
  rintro d (rfl | rfl | rfl); exacts [Or.inl ns52, Or.inl ns53, Or.inr (by decide)]

/-- Every `B` has an `A` beside it, every `C` an `A` or a `W`, every `D` a `W` and a `C`, every `W` a `D` and a `C`. -/
theorem mates (F : Family15 x L) (v : V) : (L v = 5 → ∃ u, dq (x u) (x v) = 0 ∧ L u = 1) ∧ (L v = 2 → ∃ u, dq (x u) (x v) = 0 ∧ (L u = 1 ∨ L u = 3)) ∧
    (L v = 6 → ∃ u, dq (x u) (x v) = 0 ∧ L u = 3) ∧ (L v = 3 → ∃ u, dq (x u) (x v) = 0 ∧ L u = 2) := by
  obtain ⟨u, w, vu, vw, uw⟩ := F.base v
  have uv := (dq_comm (x u) (x v)).trans vu
  have wv := (dq_comm (x w) (x v)).trans vw
  have A1 := nbr_A F uv; have A2 := nbr_A F wv
  have t := base_type F vu vw uw
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_cases k : L u = 1
    exacts [⟨u, uv, k⟩, ⟨w, wv, by omega⟩]
  · by_cases k : L u = 1 ∨ L u = 3
    exacts [⟨u, uv, k⟩, ⟨w, wv, by omega⟩]
  · by_cases k : L u = 3
    exacts [⟨u, uv, k⟩, ⟨w, wv, by omega⟩]
  · by_cases k : L u = 2
    exacts [⟨u, uv, k⟩, ⟨w, wv, by omega⟩]

theorem at_all_int {a : Q3} (h : ∀ q : ℕ, q.Prime → AtV q a) : ∃ z : Z3, ∀ k, a k = z k := by
  refine ⟨fun k => (a k).num, fun k => ?_⟩
  have : (a k).den = 1 := by
    by_contra n
    obtain ⟨p, hp, d⟩ := Nat.exists_prime_and_dvd n
    exact h p hp k d
  exact ((Rat.den_eq_one_iff _).1 this).symm

theorem self_at {q : ℕ} (hq : q.Prime) (F : Family15 x L) (v : V) : At q (dq (x v) (x v)) := by rw [F.len]; exact at_int hq _

/-- The family in new coordinates. -/
theorem Family15.turned (F : Family15 x L) {q : ℕ} (q35 : q = 3 ∨ q = 5) {R : Matrix (Fin 3) (Fin 3) ℚ} (t : Turn q R) : Family15 (fun v => R *ᵥ x v) L where
  len v := by rw [dq_turn t.orth, F.len]
  labels := F.labels
  away r hr r3 r5 v := at_turn (q := q) hr (t.away r hr (by rcases q35 with e | e <;> omega)) (F.away r hr r3 r5 v)
  rays u v uv c h := F.rays u v uv c (by
    have := congrArg (fun y => Rᵀ *ᵥ y) h
    simpa only [Matrix.mulVec_mulVec, mul_eq_one_comm.1 t.orth, Matrix.one_mulVec, Matrix.mulVec_smul] using this)
  base v := by obtain ⟨u, w, h⟩ := F.base v; exact ⟨u, w, by rw [dq_turn t.orth, dq_turn t.orth, dq_turn t.orth]; exact h⟩
  degree v := by obtain ⟨f, i, h⟩ := F.degree v; exact ⟨f, i, fun k => by rw [dq_turn t.orth]; exact h k⟩

/-- The star of a ray can be made integral at all primes at once when its label is nonsplit or singular both at 3 and at 5, or when it has largest level at the remaining prime. -/
theorem star_integral [Fintype V] (F : Family15 x L) (v : V) (h3 : Nonsplit 3 (L v) ∨ ((3 : ℕ) : ℤ) ∣ L v ∧ ¬((3 : ℕ) : ℤ) ^ 2 ∣ L v)
    (h5 : (Nonsplit 5 (L v) ∨ ((5 : ℕ) : ℤ) ∣ L v ∧ ¬((5 : ℕ) : ℤ) ^ 2 ∣ L v) ∨ ∀ u, lev 5 (x u) ≤ lev 5 (x v)) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℚ, R * Rᵀ = 1 ∧ ∀ u, u = v ∨ dq (x v) (x u) = 0 → ∃ z : Z3, ∀ k, (R *ᵥ x u) k = z k := by
  obtain ⟨R, t, hR⟩ : ∃ R, Turn 5 R ∧ ∀ u, u = v ∨ dq (x v) (x u) = 0 → AtV 5 (R *ᵥ x u) := by
    rcases h5 with h5 | h5
    · obtain ⟨R, t, h⟩ := clear_vector five (x v) (self_at five F v)
      refine ⟨R, t, ?_⟩
      rintro u (rfl | e)
      exacts [h, pass five (F.turned (Or.inr rfl) t) (u := v) (by rw [dq_turn t.orth]; exact e) h h5]
    · obtain ⟨R, t, h1, h2⟩ := descend_star five x v h5 (self_at five F)
      refine ⟨R, t, ?_⟩
      rintro u (rfl | e)
      exacts [h1, h2 u (by rw [dq_comm]; exact e)]
  have F' := F.turned (Or.inr rfl) t
  obtain ⟨T, s, h⟩ := clear_vector three (R *ᵥ x v) (self_at three F' v)
  have F'' := F'.turned (Or.inl rfl) s
  refine ⟨T * R, by rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R, t.orth, Matrix.one_mul, s.orth], fun u hu => at_all_int fun q hq => ?_⟩
  rw [← Matrix.mulVec_mulVec]
  by_cases q3 : q = 3
  · subst q3
    rcases hu with rfl | e
    exacts [h, pass three F'' (u := v) (by rw [dq_turn s.orth, dq_turn t.orth]; exact e) h h3]
  by_cases q5 : q = 5
  · subst q5; exact at_turn (q := 3) hq (s.away 5 hq (by norm_num)) (hR u hu)
  · exact F''.away q hq q3 q5 u

theorem sum_sq_one {z : Z3} (h : dot z z = 1) : ∃ i, (z i = 1 ∨ z i = -1) ∧ ∀ j, j ≠ i → z j = 0 := by
  have b : ∀ i, z i = -1 ∨ z i = 0 ∨ z i = 1 := fun i => by
    have : z i * z i ≤ 1 := by
      unfold dot at h
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> nlinarith [mul_self_nonneg (z 0), mul_self_nonneg (z 1), mul_self_nonneg (z 2)]
    have h1 : z i ≤ 1 := by nlinarith
    have h2 : -1 ≤ z i := by nlinarith
    omega
  have mem : ∀ i, z i ∈ ({-1, 0, 1} : Finset ℤ) := fun i => by rcases b i with e | e | e <;> rw [e] <;> decide
  have dec : ∀ a ∈ ({-1, 0, 1} : Finset ℤ), ∀ b ∈ ({-1, 0, 1} : Finset ℤ), ∀ c ∈ ({-1, 0, 1} : Finset ℤ), a * a + b * b + c * c = 1 →
      ((a = 1 ∨ a = -1) ∧ b = 0 ∧ c = 0) ∨ ((b = 1 ∨ b = -1) ∧ a = 0 ∧ c = 0) ∨ ((c = 1 ∨ c = -1) ∧ a = 0 ∧ b = 0) := by decide
  rcases dec _ (mem 0) _ (mem 1) _ (mem 2) h with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · refine ⟨0, a, fun j hj => ?_⟩
    fin_cases j; exacts [absurd rfl hj, b, c]
  · refine ⟨1, a, fun j hj => ?_⟩
    fin_cases j; exacts [b, absurd rfl hj, c]
  · refine ⟨2, a, fun j hj => ?_⟩
    fin_cases j; exacts [b, c, absurd rfl hj]

/-- **Only two lines**: no ray of length one with an integral star has all its neighbours of length one. -/
theorem no_unit_star (F : Family15 x L) (v : V) (hv : L v = 1) (all : ∀ u, dq (x v) (x u) = 0 → L u = 1) {R : Matrix (Fin 3) (Fin 3) ℚ} (o : R * Rᵀ = 1)
    (h : ∀ u, u = v ∨ dq (x v) (x u) = 0 → ∃ z : Z3, ∀ k, (R *ᵥ x u) k = z k) : False := by
  obtain ⟨f, inj, hf⟩ := F.degree v
  let g : Fin 4 → V := Fin.cons v f
  have hg : ∀ i, g i = v ∨ dq (x v) (x (g i)) = 0 := fun i => by
    refine Fin.cases (Or.inl rfl) (fun i => Or.inr (hf i)) i
  have g1 : ∀ i, L (g i) = 1 := fun i => (hg i).elim (fun e => by rw [e, hv]) (all _)
  choose z hz using fun i => h (g i) (hg i)
  have zz : ∀ i, dot (z i) (z i) = 1 := fun i => by
    have : ((dot (z i) (z i) : ℤ) : ℚ) = 1 := by
      have e := dq_turn o (x (g i)) (x (g i))
      rw [F.len, g1] at e
      unfold dq at e; rw [hz, hz, hz] at e
      unfold dot; push_cast; exact_mod_cast e
    exact_mod_cast this
  choose s hs hs' using fun i => sum_sq_one (zz i)
  obtain ⟨i, j, ij, e⟩ := Fintype.exists_ne_map_eq_of_card_lt s (by simp)
  -- the same axis: parallel
  have par : ∃ c : ℚ, x (g i) = c • x (g j) := by
    refine ⟨(z i (s i) : ℚ) * z j (s i), ?_⟩
    have k : R *ᵥ x (g i) = ((z i (s i) : ℚ) * z j (s i)) • (R *ᵥ x (g j)) := by
      ext k
      rw [Pi.smul_apply, smul_eq_mul, hz, hz]
      by_cases ks : k = s i
      · subst ks
        have hj := hs j; rw [← e] at hj
        rcases hj with a | a <;> rw [a] <;> push_cast <;> ring
      · rw [hs' i k ks, hs' j k (e ▸ ks)]; simp
    have := congrArg (fun y => Rᵀ *ᵥ y) k
    simpa only [Matrix.mulVec_mulVec, mul_eq_one_comm.1 o, Matrix.one_mulVec, Matrix.mulVec_smul] using this
  obtain ⟨c, hc⟩ := par
  by_cases gg : g i = g j
  · -- equal members: one of them is `v` itself
    have self : ∀ i, v ≠ f i := fun i hi => by
      have := hf i; rw [← hi, F.len, hv] at this; norm_num at this
    have inj4 : Function.Injective g := Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => self i hi.symm, inj⟩
    exact ij (inj4 gg)
  · exact F.rays _ _ gg c hc

/-- **The omission clause**: a `W` with two `C` neighbours at level zero at 3 is at level zero. -/
theorem two_C [Fintype V] (F : Family15 x L) {w c c' : V} (hw : L w = 3) (hc : L c = 2) (hc' : L c' = 2) (ne : c ≠ c') (wc : dq (x w) (x c) = 0) (wc' : dq (x w) (x c') = 0) (z : AtV 3 (x c)) (z' : AtV 3 (x c')) : AtV 3 (x w) := by
  obtain ⟨R, o, h⟩ := star_integral F w (ok3 _ (by omega)) (Or.inl (ok5 _ (by omega)))
  obtain ⟨a, ha⟩ := h c (Or.inr wc)
  obtain ⟨b, hb⟩ := h c' (Or.inr wc')
  have dd : ∀ {u v : V} {a b : Z3}, (∀ k, (R *ᵥ x u) k = a k) → (∀ k, (R *ᵥ x v) k = b k) → dq (x u) (x v) = (dot a b : ℤ) := fun ha hb => by
    rw [← dq_turn o]; unfold dq dot; rw [ha, ha, ha, hb, hb, hb]; push_cast; ring
  have aa : dot a a = 2 := by have := dd ha ha; rw [F.len, hc] at this; exact_mod_cast this.symm
  have bb : dot b b = 2 := by have := dd hb hb; rw [F.len, hc'] at this; exact_mod_cast this.symm
  have cs : dot a b ^ 2 ≤ 4 := by
    have : dot (cross a b) (cross a b) = dot a a * dot b b - dot a b ^ 2 := by simp [cross, dot]; ring
    have p : 0 ≤ dot (cross a b) (cross a b) := add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
    rw [aa, bb] at this; linarith
  have r1 : dot a b ≤ 2 := by nlinarith
  have r2 : -2 ≤ dot a b := by nlinarith
  have dab := dd ha hb
  have n0 : dot a b ≠ 0 := fun e => by
    rw [e] at dab
    have := base_type F wc wc' (by rw [dab]; rfl); omega
  -- equality in Cauchy--Schwarz
  have par : ∀ s : ℤ, s * s = 1 → dot a b = 2 * s → False := fun s ss e => F.rays c c' ne s (by
    have k : dq (x c - (s : ℚ) • x c') (x c - (s : ℚ) • x c') = 0 := by
      have : dq (x c - (s : ℚ) • x c') (x c - (s : ℚ) • x c') = dq (x c) (x c) - 2 * s * dq (x c) (x c') + s * s * dq (x c') (x c') := by
        unfold dq; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have ss' : (s : ℚ) * s = 1 := by exact_mod_cast ss
      rw [this, F.len, F.len, hc, hc', dab, e]; push_cast; linear_combination (-2) * ss'
    have v0 := zero_of_dq k
    ext i; have := v0 i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith)
  have pm : dot a b ^ 2 = 1 := by
    have : dot a b = -2 ∨ dot a b = -1 ∨ dot a b = 1 ∨ dot a b = 2 := by omega
    rcases this with e | e | e | e
    · exact (par (-1) (by norm_num) (by rw [e]; norm_num)).elim
    · rw [e]; norm_num
    · rw [e]; norm_num
    · exact (par 1 (by norm_num) (by rw [e]; norm_num)).elim
  have cc1 : dq (x c) (x c') ^ 2 = 1 := by rw [dab]; exact_mod_cast pm
  -- `W` is plus or minus the cross product
  have W := F.len w; rw [hw] at W
  have C1 := F.len c; rw [hc] at C1
  have C2 := F.len c'; rw [hc'] at C2
  generalize x w = w at *; generalize x c = p at *; generalize x c' = r at *
  let n : Q3 := ![p 1 * r 2 - p 2 * r 1, p 2 * r 0 - p 0 * r 2, p 0 * r 1 - p 1 * r 0]
  have nn : dq n n = 3 := by
    have : dq n n = dq p p * dq r r - dq p r ^ 2 := by simp [n, dq]; ring
    rw [this, C1, C2, cc1]; norm_num
  have n3 : AtV 3 n := fun k => by
    fin_cases k
    · exact at_sub three (at_mul three (z 1) (z' 2)) (at_mul three (z 2) (z' 1))
    · exact at_sub three (at_mul three (z 2) (z' 0)) (at_mul three (z 0) (z' 2))
    · exact at_sub three (at_mul three (z 0) (z' 1)) (at_mul three (z 1) (z' 0))
  have wn : dq w n ^ 2 = 9 := by
    have g : dq w n ^ 2 = dq w w * (dq p p * dq r r - dq p r ^ 2) - dq w p * (dq w p * dq r r - dq p r * dq w r) + dq w r * (dq w p * dq p r - dq p p * dq w r) := by
      simp [n, dq]; ring
    rw [g, wc, wc', W, C1, C2, cc1]; norm_num
  have fin : ∀ s : ℚ, s * s = 1 → dq w n = 3 * s → ∀ i, w i = s * n i := fun s ss e i => by
    have k : dq (w - s • n) (w - s • n) = 0 := by
      have : dq (w - s • n) (w - s • n) = dq w w - 2 * s * dq w n + s * s * dq n n := by unfold dq; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, W, nn, e]; push_cast; linear_combination (-3) * ss
    have := zero_of_dq k i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
  have : (dq w n - 3) * (dq w n + 3) = 0 := by linear_combination wn
  rcases mul_eq_zero.1 this with e | e
  · intro k; rw [fin 1 (by norm_num) (by linarith) k, one_mul]; exact n3 k
  · intro k; rw [fin (-1) (by norm_num) (by linarith) k, neg_one_mul]; exact at_neg three (n3 k)

end family
end PrimeClearing
