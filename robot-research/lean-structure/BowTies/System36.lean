import BowTies.Examples

/-!
# Control: the cell lemma on a real system

The system on 36 rays with two loose bases (`experiments/rigidity/moving36-whole.txt`), in whole
numbers.  Right angles are first checked against a table of bits; everything else uses the table.
-/

open scoped InnerProductSpace
open TriangleRules

namespace BowTies.Examples

open BowTies

/-! ### A system with two loose bases: 36 rays -/

/-- The 36 rays of `experiments/rigidity/moving36-whole.txt`. -/
def data36 : List Z3 :=
  [(1, 1, 2), (1, -1, -2), (1, 1, 0), (1, -1, 0), (2, 0, 1), (1, -1, 1),
   (1, -1, -1), (1, 1, 1), (1, 1, -1), (0, 1, 0), (1, 0, 1), (1, 0, -1),
   (0, 0, 1), (0, 1, 1), (0, 1, -1), (0, 2, -1), (1, 1, -2), (1, 0, 0),
   (0, 1, 2), (1, -2, -1), (0, 2, 1), (1, 0, -2), (2, -1, 1), (2, -1, -1),
   (1, 2, 1), (1, 2, -1), (2, 1, 1), (4, -13, 5), (0, 1, -2), (7, -4, 20),
   (8, -11, -5), (5, 10, 22), (2, -1, 0), (1, 2, 0), (16, 3, -5), (16, 13, -3)]

/-- The 36 rays, numbered. -/
def l36 (i : Fin 36) : Z3 := data36.getD i.val (0, 0, 0)

/-- The 36 rays as vectors. -/
noncomputable def x36 (i : Fin 36) : E := vec (l36 i)

/-- Their two loose bases. -/
def loose36 : Fin 2 → Fin 3 → Fin 36 := ![![27, 31, 34], ![29, 30, 35]]

/-- Row `i`, bit `j`: the rays `i` and `j` are at a right angle.  (Checked in `orth36`.) -/
def rows36 : List ℕ :=
  [33032, 32820, 4202, 70021, 2163202, 34376525830,
   100680708, 8472584, 4727817, 2235408, 34081600, 16778912,
   12885033484, 4342048, 75636928, 393219, 1048728, 269808128,
   33718272, 268436736, 268632064, 71303696, 8592040192, 8589951104,
   4563404832, 4295230528, 1210073152, 19394461696, 18481152, 52613349376,
   34963718144, 21609054208, 10787753984, 4307554304, 2818572288, 1610612768]

/-- Right angle, read from the table. -/
def orthB (i j : Fin 36) : Bool := (rows36.getD i.val 0).testBit j.val

theorem table_ok : ∀ i j : Fin 36, decide (idot (l36 i) (l36 j) = 0) = orthB i j := by
  decide +kernel

theorem orth36 {i j : Fin 36} : Orth x36 i j ↔ orthB i j = true := by
  rw [← table_ok, decide_eq_true_eq]; exact orth_iff (l := l36)

theorem isRays36 : IsRays x36 := isRays l36 (by decide +kernel) (by decide +kernel)

/-- No way to give a 1 to every triple in the list, when the rays whose bit in `m` is set are 0. -/
def refute : List (Fin 36 × Fin 36 × Fin 36) → ℕ → Bool
  | [], _ => false
  | t :: ts, m => [t.1, t.2.1, t.2.2].all fun v => m.testBit v.val ||
      refute ts (m ||| rows36.getD v.val 0)

/-- The triple is a base with rays in `S`. -/
def Good (S : Set (Fin 36)) (t : Fin 36 × Fin 36 × Fin 36) : Prop :=
  orthB t.1 t.2.1 = true ∧ orthB t.1 t.2.2 = true ∧ orthB t.2.1 t.2.2 = true ∧
    t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S

/-- The neighbours of a 1 are 0. -/
theorem zeros {S c : Set (Fin 36)} (hc : IsColouring x36 S c) {v : Fin 36} (hv : v ∈ c)
    (w : Fin 36) (hw : (rows36.getD v.val 0).testBit w.val = true) : w ∉ c := by
  have o : Orth x36 v w := orth36.2 hw
  exact fun h => hc.not_orth v hv w h (isRays36.ne_of_orth o) o

theorem refute_sound {S c : Set (Fin 36)} (hc : IsColouring x36 S c)
    (ts : List (Fin 36 × Fin 36 × Fin 36)) :
    ∀ m : ℕ, (∀ t ∈ ts, Good S t) → (∀ v : Fin 36, m.testBit v.val = true → v ∉ c) →
      refute ts m = true → False := by
  induction ts with
  | nil => intro m _ _ h; simp [refute] at h
  | cons t ts ih =>
    intro m ht hm h
    obtain ⟨h1, h2, h3, s1, s2, s3⟩ := ht t (by simp)
    obtain ⟨i, hi⟩ := hc.meets ![t.1, t.2.1, t.2.2] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | exact orth36.2 (by assumption) |
          exact (orth36.2 (by assumption)).symm)
      (by intro i; fin_cases i <;> assumption)
    have hv : ∀ v, v ∈ c → v ∈ [t.1, t.2.1, t.2.2] → False := by
      intro v hvc hvt
      rw [refute, List.all_eq_true] at h
      have := h v hvt
      rw [Bool.or_eq_true] at this
      rcases this with h | h
      · exact hm v h hvc
      · refine ih _ (fun t' ht' => ht t' (by simp [ht'])) ?_ h
        intro w hw
        rw [Nat.testBit_or, Bool.or_eq_true] at hw
        exact hw.elim (hm w) (zeros hc hvc w)
    fin_cases i
    · exact hv _ hi (by simp)
    · exact hv _ hi (by simp)
    · exact hv _ hi (by simp)

/-- The 17 bases of the core. -/
def coreTriples : List (Fin 36 × Fin 36 × Fin 36) := [(2, 3, 12), (1, 2, 5), (9, 12, 17), (4, 9, 21),
  (13, 14, 17), (8, 13, 22), (9, 10, 11), (6, 14, 26), (3, 7, 16), (8, 10, 19), (17, 20, 28),
  (5, 11, 24), (12, 32, 33), (7, 14, 23), (6, 10, 25), (15, 17, 18), (0, 3, 8)]

/-- The 36 rays are a Kochen-Specker system. -/
theorem isKS36 : IsKS x36 := by
  refine isKS_iff.2 ⟨isRays36, ?_⟩
  rintro ⟨c, hc⟩
  refine refute_sound hc (coreTriples ++ [(27, 31, 34), (29, 30, 35)]) 0 ?_ (by simp) (by decide +kernel)
  have : ∀ t ∈ coreTriples ++ [(27, 31, 34), (29, 30, 35)], orthB t.1 t.2.1 = true ∧
      orthB t.1 t.2.2 = true ∧ orthB t.2.1 t.2.2 = true := by
    have h : (coreTriples ++ [(27, 31, 34), (29, 30, 35)]).all (fun t => decide (
        orthB t.1 t.2.1 = true ∧ orthB t.1 t.2.2 = true ∧ orthB t.2.1 t.2.2 = true)) = true := by
      decide +kernel
    exact fun t ht => of_decide_eq_true (List.all_eq_true.1 h t ht)
  intro t ht
  obtain ⟨h1, h2, h3⟩ := this t ht
  exact ⟨h1, h2, h3, trivial, trivial, trivial⟩

theorem isLoose36 : ∀ j, IsLoose x36 (loose36 j) := by
  intro j
  refine ⟨isBase (l := l36) (by revert j; decide +kernel), ?_⟩
  have key : ∀ j k, ∀ v, orthB (loose36 j k) v = true →
      ∀ w, orthB (loose36 j k) w = true → orthB v w = true →
      ∃ m, v = loose36 j m := by decide +kernel
  rintro T hT ⟨i, k, e⟩ m
  by_cases him : i = m
  · exact ⟨k, him ▸ e⟩
  obtain ⟨n, h1, h2⟩ : ∃ n, i ≠ n ∧ m ≠ n := by
    have : ∀ i m : Fin 3, i ≠ m → ∃ n, i ≠ n ∧ m ≠ n := by decide
    exact this i m him
  have a := orth36.1 (hT i m him)
  have b := orth36.1 (hT i n h1)
  rw [e] at a b
  exact key j k (T m) a (T n) b (orth36.1 (hT m n h2))

/-- The 1s of the only colouring of the core. -/
def ones36 : List (Fin 36) := [3, 4, 5, 10, 17, 22, 23, 26, 32]

theorem mem_core36 (v : Fin 36) : v ∈ core loose36 ↔ ∀ j i, v ≠ loose36 j i := Iff.rfl

/-- The core has a colouring, so the hypotheses of the cell lemma can be met together. -/
theorem core_colouring36 : IsColouring x36 (core loose36) {v | v ∈ ones36} := by
  refine ⟨?_, ?_, ?_⟩
  · have : ∀ v ∈ ones36, ∀ j i, v ≠ loose36 j i := by decide +kernel
    exact this
  · have : ∀ v ∈ ones36, ∀ w ∈ ones36, v ≠ w → orthB v w ≠ true := by decide +kernel
    exact fun v hv w hw hne o => this v hv w hw hne (orth36.1 o)
  · have : ∀ u v, orthB u v = true → ∀ w, orthB u w = true →
        orthB v w = true → (∀ j i, u ≠ loose36 j i) →
        u ∈ ones36 ∨ v ∈ ones36 ∨ w ∈ ones36 := by decide +kernel
    intro T hT hS
    have o := fun i j h => orth36.1 (hT i j h)
    rcases this (T 0) (T 1) (o 0 1 (by decide)) (T 2) (o 0 2 (by decide)) (o 1 2 (by decide))
      (hS 0) with h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

/-- The cell lemma at work: `p = (3,3,3)` is in no gap. -/
theorem cell36 : (∀ j, ¬InGap x36 (loose36 j) (vec (3, 3, 3))) ∧
    ∃ v ∈ ones36, ∃ j i, Near (vec (3, 3, 3)) (x36 (loose36 j i)) ∧ Orth x36 v (loose36 j i) := by
  have hp : ∀ j, ¬InGap x36 (loose36 j) (vec (3, 3, 3)) := by
    have : ∀ j, ∃ i, idot (3,3,3) (3,3,3) * idot (l36 (loose36 j i)) (l36 (loose36 j i)) <
        2 * idot (3,3,3) (l36 (loose36 j i)) ^ 2 := by decide +kernel
    intro j h
    obtain ⟨i, hi⟩ := this j
    exact h i ((near_iff _ _).2 hi)
  exact ⟨hp, cell_lemma isKS36 loose36 isLoose36 _ hp _ core_colouring36⟩

/-- **The gap hypothesis is needed**: `p = (1,0,-2)` lies in both gaps, and the conclusion of the cell
lemma is false for it. -/
theorem cell_needs_gap : (∀ j, InGap x36 (loose36 j) (vec (1, 0, -2))) ∧
    ¬∃ v ∈ ones36, ∃ j i, Near (vec (1, 0, -2)) (x36 (loose36 j i)) ∧ Orth x36 v (loose36 j i) := by
  have : ∀ j i, ¬idot (1,0,-2) (1,0,-2) * idot (l36 (loose36 j i)) (l36 (loose36 j i)) <
      2 * idot (1,0,-2) (l36 (loose36 j i)) ^ 2 := by decide +kernel
  exact ⟨fun j i h => this j i ((near_iff _ _).1 h),
    fun ⟨_, _, j, i, h, _⟩ => this j i ((near_iff _ _).1 h)⟩

/-! ### Rays that are always 0 or 1 -/

theorem good_core : ∀ t ∈ coreTriples, Good (core loose36) t := by
  have h : coreTriples.all (fun t => decide (orthB t.1 t.2.1 = true ∧ orthB t.1 t.2.2 = true ∧
      orthB t.2.1 t.2.2 = true ∧ (∀ j i, t.1 ≠ loose36 j i) ∧
      (∀ j i, t.2.1 ≠ loose36 j i) ∧ ∀ j i, t.2.2 ≠ loose36 j i)) = true := by decide +kernel
  intro t ht
  have := List.all_eq_true.1 h t ht
  rw [decide_eq_true_eq] at this
  exact this

/-- In the core of the 36 rays, ray 3 is 1 in every colouring, by `always_one`: rays 2 and 12 of its
base are never 1. -/
theorem always_one36 : ∀ c, IsColouring x36 (core loose36) c → (3 : Fin 36) ∈ c := by
  refine always_one (B := ![3, 2, 12]) (isBase (l := l36) (by decide +kernel)) ?_ ?_ ?_
  · have : ∀ k j i, (![3, 2, 12] : Fin 3 → Fin 36) k ≠ loose36 j i := by decide +kernel
    exact this
  · intro c hc h
    exact refute_sound hc coreTriples _ good_core (zeros hc (show (2 : Fin 36) ∈ c from h))
      (by decide +kernel)
  · intro c hc h
    exact refute_sound hc coreTriples _ good_core (zeros hc (show (12 : Fin 36) ∈ c from h))
      (by decide +kernel)

/-- So ray 16 = (1,1,-2), the cross product of rays 3 and 4, is never 1 (`cross_always_zero`). -/
theorem always_zero36 : ∀ c, IsColouring x36 (core loose36 ∪ {16}) c → (16 : Fin 36) ∉ c := by
  refine cross_always_zero isRays36 (u := 3) (v := 4) (r := -1)
    (fun c hc => Or.inl (always_one36 c hc)) ?_
  ext i
  fin_cases i <;> simp [x36, vec, cross, l36, data36]

end BowTies.Examples
