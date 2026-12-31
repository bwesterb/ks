import SwitchOffCap.Core

/-! # Rays with whole coordinates, and the exhaustive test of all selections by the kernel -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace SwitchOffCap

abbrev Z3 := ℤ × ℤ × ℤ

def dot (u v : Z3) : ℤ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- The squared length of the cross product. -/
def par (u v : Z3) : Bool := decide (u.1 * v.2.1 = u.2.1 * v.1) && decide (u.1 * v.2.2 = u.2.2 * v.1) && decide (u.2.1 * v.2.2 = u.2.2 * v.2.1)

noncomputable def vec (u : Z3) : E := !₂[(u.1 : ℝ), (u.2.1 : ℝ), (u.2.2 : ℝ)]

theorem inner_vec (u v : Z3) : ⟪vec u, vec v⟫_ℝ = (dot u v : ℝ) := by
  rw [BowTies.inner_coord]; simp [vec, dot]

theorem vec_ne {u : Z3} (h : dot u u ≠ 0) : vec u ≠ 0 := by
  intro e
  have := inner_vec u u
  rw [e, inner_zero_left] at this
  exact h (by exact_mod_cast this.symm)

theorem vec_par {u v : Z3} (h : par u v = false) (r : ℝ) : vec v ≠ r • vec u := by
  intro e
  have e0 : (v.1 : ℝ) = r * u.1 := by simpa [vec] using congrArg (fun w : E => w 0) e
  have e1 : (v.2.1 : ℝ) = r * u.2.1 := by simpa [vec] using congrArg (fun w : E => w 1) e
  have e2 : (v.2.2 : ℝ) = r * u.2.2 := by simpa [vec] using congrArg (fun w : E => w 2) e
  have k : par u v = true := by
    simp only [par, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : (u.1 : ℝ) * v.2.1 = u.2.1 * v.1 := by rw [e0, e1]; ring
      exact_mod_cast this
    · have : (u.1 : ℝ) * v.2.2 = u.2.2 * v.1 := by rw [e0, e2]; ring
      exact_mod_cast this
    · have : (u.2.1 : ℝ) * v.2.2 = u.2.2 * v.2.1 := by rw [e1, e2]; ring
      exact_mod_cast this
  rw [k] at h; exact absurd h (by decide)

/-- `2 (p·v)² > |p|² |v|²`. -/
def capB (p v : Z3) : Bool := decide (dot p p * dot v v < 2 * dot p v ^ 2)

theorem near_vec {p v : Z3} : Near (vec p) (vec v) ↔ capB p v = true := by
  rw [Near, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_vec, inner_vec, inner_vec, capB, decide_eq_true_eq]
  exact_mod_cast Iff.rfl

/-- Member `i` of a list of rays. -/
def at' (X : List Z3) (i : ℕ) : Z3 := X.getD i (0, 0, 0)

noncomputable def rays {n : ℕ} (X : List Z3) : Fin n → E := fun i => vec (at' X i)

/-- All vectors are nonzero, no two parallel. -/
def raysB (n : ℕ) (X : List Z3) : Bool := all n fun i => !decide (dot (at' X i) (at' X i) = 0) && all i fun j => !par (at' X j) (at' X i)

theorem par_symm (u v : Z3) : par u v = par v u := by
  rw [Bool.eq_iff_iff]
  simp only [par, Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> rintro ⟨⟨a, b⟩, c⟩ <;> exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

theorem raysB_ne {n : ℕ} {X : List Z3} (h : raysB n X = true) {i j : ℕ} (hi : i < n) (hj : j < n) (ne : i ≠ j) : par (at' X i) (at' X j) = false := by
  have key : ∀ i < n, ∀ j < i, par (at' X j) (at' X i) = false := fun i hi j hj => by
    have := all_iff.1 h i hi
    rw [Bool.and_eq_true] at this
    simpa using all_iff.1 this.2 j hj
  rcases Nat.lt_or_gt_of_ne ne with k | k
  · exact key j hj i k
  · rw [par_symm]; exact key i hi j k

theorem isRays {n : ℕ} {X : List Z3} (h : raysB n X = true) : IsRays (rays X : Fin n → E) := by
  refine ⟨fun i => vec_ne ?_, fun i j ne r => vec_par (raysB_ne h i.2 j.2 fun e => ne (Fin.ext e)) r⟩
  have := all_iff.1 h i i.2
  rw [Bool.and_eq_true] at this
  simpa using this.1

/-! ### All selections -/

theorem exists_number (S : ℕ → Prop) (n : ℕ) : ∃ s < 2 ^ n, ∀ i < n, s.testBit i = true ↔ S i := by
  classical
  induction n with
  | zero => exact ⟨0, by norm_num, by omega⟩
  | succ n ih =>
    obtain ⟨s, hs, h⟩ := ih
    by_cases k : S n
    · refine ⟨2 ^ n + s, by rw [pow_succ]; omega, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [Nat.testBit_two_pow_add_gt hi]; exact h i hi
      · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hs]; simpa using k
    · refine ⟨s, by rw [pow_succ]; omega, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h i hi
      · rw [Nat.testBit_eq_false_of_lt hs]; simpa using k

/-- No selection of the first `m` rays (the others are 0) meets the bases `B` and avoids the right angles `P`: all `2^m` are tried. -/
def noneB (m : ℕ) (P : List (ℕ × ℕ)) (B : List (ℕ × ℕ × ℕ)) : Bool :=
  let P' := P.map fun p => Nat.lor (bit p.1) (bit p.2)
  let B' := B.map fun b => Nat.lor (bit b.1) (Nat.lor (bit b.2.1) (bit b.2.2))
  forceL P' fun P' => forceL B' fun B' => all (2 ^ m) fun s =>
    bif allL B' fun b => bif dis b s then false else true then bif allL P' fun p => !Nat.beq (Nat.land p s) p then false else true else true

/-- The pairs `P` are right angles, the triples `B` are bases. -/
def orthB (n : ℕ) (X : List Z3) (P : List (ℕ × ℕ)) (B : List (ℕ × ℕ × ℕ)) : Bool :=
  (P.all fun p => decide (p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2 ∧ dot (at' X p.1) (at' X p.2) = 0)) &&
  B.all fun b => decide (b.1 < n ∧ b.2.1 < n ∧ b.2.2 < n ∧ b.1 ≠ b.2.1 ∧ b.1 ≠ b.2.2 ∧ b.2.1 ≠ b.2.2 ∧ dot (at' X b.1) (at' X b.2.1) = 0 ∧
    dot (at' X b.1) (at' X b.2.2) = 0 ∧ dot (at' X b.2.1) (at' X b.2.2) = 0)

/-- **The marked rays `m, …, n-1` cannot be 0 together.** -/
theorem not_off {n m : ℕ} {X : List Z3} {P : List (ℕ × ℕ)} {B : List (ℕ × ℕ × ℕ)} (ho : orthB n X P B = true) (h : noneB m P B = true) :
    ¬CanSwitchOff (rays X : Fin n → E) (allBases (rays X)) {i | m ≤ i.val} := by
  rintro ⟨c, h1, h2, h3⟩
  rw [orthB, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at ho
  obtain ⟨hP, hB⟩ := ho
  obtain ⟨s, hs, hb⟩ := exists_number (fun i => ∃ hi : i < n, (⟨i, hi⟩ : Fin n) ∈ c) m
  have low : ∀ {i : Fin n}, i ∈ c → i.val < m := fun {i} hi => by by_contra k; exact h2 i (not_lt.1 k) hi
  have bitc : ∀ {i : ℕ} (hi : i < n), (⟨i, hi⟩ : Fin n) ∈ c → s.testBit i = true := fun hi k => (hb _ (low k)).2 ⟨hi, k⟩
  have bitc' : ∀ {i : ℕ}, s.testBit i = true → ∃ hi : i < n, (⟨i, hi⟩ : Fin n) ∈ c := by
    intro i k
    by_cases him : i < m
    · exact (hb i him).1 k
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) (not_lt.1 him)))] at k
      exact absurd k (by decide)
  have k := all_iff.1 (by simpa only [noneB, forceL_eq] using h) s hs
  have b1 : allL (B.map fun b => Nat.lor (bit b.1) (Nat.lor (bit b.2.1) (bit b.2.2))) (fun b => bif dis b s then false else true) = true := by
    refine allL_iff.2 fun t ht => ?_
    obtain ⟨b, hb', rfl⟩ := List.mem_map.1 ht
    obtain ⟨l1, l2, l3, n1, n2, n3, o1, o2, o3⟩ := of_decide_eq_true (hB b hb')
    have base : IsBase (rays X : Fin n → E) {⟨b.1, l1⟩, ⟨b.2.1, l2⟩, ⟨b.2.2, l3⟩} := by
      refine SimpleGraph.is3Clique_triple_iff.2 ⟨⟨fun e => n1 (congrArg Fin.val e), ?_⟩, ⟨fun e => n2 (congrArg Fin.val e), ?_⟩,
        ⟨fun e => n3 (congrArg Fin.val e), ?_⟩⟩ <;> (change ⟪vec _, vec _⟫_ℝ = 0; rw [inner_vec]; exact_mod_cast ‹_›)
    obtain ⟨i, hi, ic⟩ := h3 _ base
    have ib := bitc i.2 ic
    have : dis (Nat.lor (bit b.1) (Nat.lor (bit b.2.1) (bit b.2.2))) s = false := by
      rw [← Bool.not_eq_true, dis_iff]
      intro k
      have := k i.val (by
        rw [lor_eq, lor_eq, Nat.testBit_or, Nat.testBit_or, tb_bit, tb_bit, tb_bit]
        rcases (by simpa using hi : i = ⟨b.1, l1⟩ ∨ i = ⟨b.2.1, l2⟩ ∨ i = ⟨b.2.2, l3⟩) with rfl | rfl | rfl <;> simp)
      rw [this] at ib; exact absurd ib (by decide)
    rw [this]; rfl
  have b2 : allL (P.map fun p => Nat.lor (bit p.1) (bit p.2)) (fun p => !Nat.beq (Nat.land p s) p) = true := by
    refine allL_iff.2 fun t ht => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
    obtain ⟨l1, l2, n1, o⟩ := of_decide_eq_true (hP p hp)
    have : ¬Nat.land (Nat.lor (bit p.1) (bit p.2)) s = Nat.lor (bit p.1) (bit p.2) := by
      intro k
      have g : ∀ i, i = p.1 ∨ i = p.2 → s.testBit i = true := by
        intro i hi
        have := congrArg (·.testBit i) k
        have one : (bit p.1 ||| bit p.2).testBit i = true := by
          rw [Nat.testBit_or, tb_bit, tb_bit]; rcases hi with rfl | rfl <;> simp
        simp only [land_eq, lor_eq, Nat.testBit_and, one, Bool.true_and] at this
        exact this
      obtain ⟨_, c1⟩ := bitc' (g _ (Or.inl rfl))
      obtain ⟨_, c2⟩ := bitc' (g _ (Or.inr rfl))
      exact h1 _ c1 _ c2 (fun e => n1 (congrArg Fin.val e)) (by change ⟪vec _, vec _⟫_ℝ = 0; rw [inner_vec]; exact_mod_cast o)
    rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]; exact this
  rw [b1, b2] at k
  exact absurd k (by decide)

/-! ### One selection -/

/-- The members of `s` are pairwise not at a right angle, and `s` meets every base of the family. -/
def someB (n : ℕ) (X : List Z3) (s : ℕ) : Bool := all n fun i => all i fun j =>
  bif decide (dot (at' X i) (at' X j) = 0) then
    bif tb s i then (bif tb s j then false else true) else bif tb s j then true else all n fun k =>
      bif decide (dot (at' X i) (at' X k) = 0) then bif decide (dot (at' X j) (at' X k) = 0) then tb s k else true else true
  else true

theorem dot_comm' (u v : Z3) : dot u v = dot v u := by simp only [dot]; ring

/-- The set of the bits of `s` is a selection for all bases of the family. -/
theorem some_on {n : ℕ} {X : List Z3} {s : ℕ} (h : someB n X s = true) :
    NoRightAngle (rays X : Fin n → E) {i | s.testBit i.val = true} ∧ ∀ t, IsBase (rays X : Fin n → E) t → ∃ i ∈ t, s.testBit i.val = true := by
  have zero : ∀ i j : Fin n, ⟪(rays X : Fin n → E) i, rays X j⟫_ℝ = 0 → dot (at' X i) (at' X j) = 0 := fun i j o => by
    change ⟪vec _, vec _⟫_ℝ = 0 at o; rw [inner_vec] at o; exact_mod_cast o
  have key : ∀ i < n, ∀ j < i, dot (at' X i) (at' X j) = 0 → ¬(s.testBit i = true ∧ s.testBit j = true) ∧
      ∀ k < n, dot (at' X i) (at' X k) = 0 → dot (at' X j) (at' X k) = 0 → s.testBit i = true ∨ s.testBit j = true ∨ s.testBit k = true := by
    intro i hi j hj o
    have := all_iff.1 (all_iff.1 h i hi) j hj
    simp only [tb_eq, Bool.cond_eq_ite, decide_eq_true_eq, o, ite_true] at this
    split_ifs at this with h1 h2 h2
    · exact ⟨fun k => h2 k.2, fun _ _ _ _ => Or.inl h1⟩
    · exact ⟨fun k => h1 k.1, fun _ _ _ _ => Or.inr (Or.inl h2)⟩
    · refine ⟨fun k => h1 k.1, fun k hk o1 o2 => Or.inr (Or.inr ?_)⟩
      have := all_iff.1 this k hk
      simpa [o1, o2] using this
  constructor
  · intro i hi j hj ne o
    have o := zero i j o
    rcases Nat.lt_or_gt_of_ne (fun e => ne (Fin.ext e)) with k | k
    · exact (key j j.2 i k (by rw [dot_comm']; exact o)).1 ⟨hj, hi⟩
    · exact (key i i.2 j k o).1 ⟨hi, hj⟩
  · intro t ht
    obtain ⟨a, b, c, ab, -, -, rfl⟩ := Finset.card_eq_three.1 ht.2
    obtain ⟨⟨-, o1⟩, ⟨-, o2⟩, ⟨-, o3⟩⟩ := SimpleGraph.is3Clique_triple_iff.1 ht
    have o1 := zero _ _ o1
    have o2 := zero _ _ o2
    have o3 := zero _ _ o3
    have : s.testBit a.val = true ∨ s.testBit b.val = true ∨ s.testBit c.val = true := by
      rcases Nat.lt_or_gt_of_ne (fun e => ab (Fin.ext e)) with k | k
      · have := (key b b.2 a k (by rw [dot_comm']; exact o1)).2 c c.2 o3 o2; tauto
      · exact (key a a.2 b k o1).2 c c.2 o2 o3
    rcases this with k | k | k
    exacts [⟨a, by simp, k⟩, ⟨b, by simp, k⟩, ⟨c, by simp, k⟩]

/-! ### Rings -/

def crossZ (u v : Z3) : Z3 := (u.2.1 * v.2.2 - u.2.2 * v.2.1, u.2.2 * v.1 - u.1 * v.2.2, u.1 * v.2.1 - u.2.1 * v.1)

/-- The rays of the ring and its normals. -/
noncomputable def ringY (Y : List Z3) {k : ℕ} (i : ZMod k) : E := vec (at' Y i.val)
def nZ (Y : List Z3) {k : ℕ} (i : ZMod k) : Z3 := crossZ (at' Y i.val) (at' Y (i + 1).val)
noncomputable def ringN (Y : List Z3) {k : ℕ} (i : ZMod k) : E := vec (nZ Y i)

theorem ring_of {k : ℕ} [NeZero k] {Y : List Z3} (h : raysB k Y = true)
    (h2 : ∀ i : ZMod k, dot (at' Y i.val) (at' Y (i + 1).val) = 0 ∧ dot (nZ Y i) (nZ Y i) ≠ 0) : Ring k (ringY Y) (ringN Y) where
  ne_zero i := (isRays h).ne_zero ⟨i.val, ZMod.val_lt i⟩
  not_parallel i j ne := (isRays h).not_parallel ⟨i.val, ZMod.val_lt i⟩ ⟨j.val, ZMod.val_lt j⟩ fun e => ne (ZMod.val_injective k (congrArg Fin.val e))
  orth i := by rw [ringY, ringY, inner_vec]; exact_mod_cast (h2 i).1
  normal_ne i := vec_ne (h2 i).2
  left i := by rw [ringN, ringY, inner_vec]; norm_cast; simp only [nZ, crossZ, dot]; ring
  right i := by rw [ringN, ringY, inner_vec]; norm_cast; simp only [nZ, crossZ, dot]; ring

end SwitchOffCap
