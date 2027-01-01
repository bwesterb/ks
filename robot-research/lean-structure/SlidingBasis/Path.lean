import SlidingBasis.Main

/-! # Components that are paths of odd order, or odd cycles (section 1) -/

open scoped Classical
open Finset TriangleRules
open TwoThreefold (bases mul)
open LooseFull (Bas bg Full base_adj base_card base_eq)

namespace SlidingBasis

variable {V : Type} [Fintype V] {x : V → E} {S : Finset V}

/-- The common rays of two bases. -/
theorem common_eq (h : Family x) {A B : Bas (orthGraph x)} (n : A ≠ B) {a b : V} (aA : a ∈ A.1) (aB : a ∈ B.1) (bA : b ∈ A.1) (bB : b ∈ B.1) : a = b := by
  by_contra k
  exact n (Subtype.ext (base_eq h.thin A.2 B.2 k aA bA aB bB))

theorem common_two (h : Family x) {A B : Bas (orthGraph x)} (n : A ≠ B) {a : V} (aA : a ∈ A.1) (aB : a ∈ B.1) : mul (orthGraph x) a = 2 := by
  have : 1 < mul (orthGraph x) a := by
    rw [LooseFull.mul_eq]
    exact one_lt_card.2 ⟨A.1, mem_filter.2 ⟨A.2, aA⟩, B.1, mem_filter.2 ⟨B.2, aB⟩, fun e => n (Subtype.ext e)⟩
  have := h.le_two a; omega

/-- A member of a choice lies in a second base. -/
theorem second {F : Finset V} (h : Family x) (c : Choice (orthGraph x) S F) {B : Bas (orthGraph x)} {y : V} (yS : y ∈ S) (yB : y ∈ B.1) :
    ∃ D, (bg (orthGraph x)).Adj B D ∧ y ∈ D.1 ∧ D.1 ≠ F := by
  obtain ⟨D, hD, yD, ne, -⟩ := LooseFull.other (c.twice h.thirteen h.le_two y yS) B.2 yB
  exact ⟨⟨D, hD⟩, ⟨fun e => ne (congrArg Subtype.val e).symm, y, yB, yD⟩, yD, fun e => c.misses y yS (e ▸ yD)⟩

/-- **The rule without a length**: the missed base `A` has the neighbour `B`, and `B` has no neighbours but `A` and `D`.  Then there is a move after which `D` is missed; the common ray `a`
of `A` and `B` is a member, and only a common ray of `B` and `D` has left. -/
theorem step (h : Family x) {A B D : Bas (orthGraph x)} (c : Choice (orthGraph x) S A.1) (n : ∀ C, (bg (orthGraph x)).Adj B C → C = A ∨ C = D) {a : V} (aA : a ∈ A.1) (aB : a ∈ B.1)
    (AB : A ≠ B) : ∃ S' y, Move (orthGraph x) S A.1 S' D.1 a y B.1 := by
  obtain ⟨y, yS, yB⟩ := c.meets B.1 B.2 fun e => AB (Subtype.ext e).symm
  obtain ⟨D', adj, yD, ne⟩ := second h c yS yB
  rcases n D' adj with rfl | rfl
  · exact absurd rfl ne
  · exact ⟨_, y, aA, aB, yB, yD, B.2, D'.2, fun e => AB (Subtype.ext e).symm, fun e => adj.ne (Subtype.ext e).symm, yS, rfl⟩

/-- If the missed base has a neighbour that has no other neighbour, the neighbour has no member: impossible. -/
theorem no_end (h : Family x) {A B : Bas (orthGraph x)} (c : Choice (orthGraph x) S A.1) (n : ∀ C, (bg (orthGraph x)).Adj B C → C = A) (AB : A ≠ B) : False := by
  obtain ⟨y, yS, yB⟩ := c.meets B.1 B.2 fun e => AB (Subtype.ext e).symm
  obtain ⟨D', adj, yD, ne⟩ := second h c yS yB
  exact ne (congrArg Subtype.val (n D' adj))

/-- Reached with every member outside the bases in `K` still there. -/
def Kept (x : V → E) (K : Set (Bas (orthGraph x))) (S F S' F' : Finset V) : Prop :=
  Reached (orthGraph x) S F S' F' ∧ ∀ s ∈ S, (∀ B ∈ K, s ∉ B.1) → s ∈ S'

variable {K : Set (Bas (orthGraph x))}

theorem Kept.step (L : Sliding) (h : Family x) {F : Finset V} (c : Choice (orthGraph x) S F) {S₁ : Finset V} {A B D : Bas (orthGraph x)} (k : Kept x K S F S₁ A.1) (hB : B ∈ K)
    (n : ∀ C, (bg (orthGraph x)).Adj B C → C = A ∨ C = D) {a : V} (aA : a ∈ A.1) (aB : a ∈ B.1) (AB : A ≠ B) : ∃ S', Kept x K S F S' D.1 ∧ a ∈ S' := by
  obtain ⟨S', y, m⟩ := SlidingBasis.step h ((L V x h S F c).2 _ _ k.1).1 n aA aB AB
  refine ⟨S', ⟨k.1.move m, fun s hs out => ?_⟩, m.new ▸ mem_insert_self _ _⟩
  rw [m.new]
  exact mem_insert_of_mem (mem_erase.2 ⟨fun e => out B hB (e ▸ m.yB), k.2 s hs out⟩)

/-- A component of the graph of bases that is a path of the bases `f 0`, ..., `f (2 m)`. -/
structure PathPart (x : V → E) (m : ℕ) (f : ℕ → Bas (orthGraph x)) : Prop where
  inj : ∀ i ≤ 2 * m, ∀ j ≤ 2 * m, f i = f j → i = j
  adj : ∀ i < 2 * m, (bg (orthGraph x)).Adj (f i) (f (i + 1))
  only : ∀ i ≤ 2 * m, ∀ C, (bg (orthGraph x)).Adj (f i) C → (0 < i ∧ C = f (i - 1)) ∨ (i < 2 * m ∧ C = f (i + 1))

/-- A component that is a cycle of `n` bases, run through again and again. -/
structure CyclePart (x : V → E) (n : ℕ) (f : ℕ → Bas (orthGraph x)) : Prop where
  period : ∀ i, f (i + n) = f i
  adj : ∀ i, (bg (orthGraph x)).Adj (f i) (f (i + 1))
  only : ∀ i C, (bg (orthGraph x)).Adj (f (i + 1)) C → C = f i ∨ C = f (i + 2)

/-- **A path of odd order that contains the missed base.**  Every other base, starting with the first, can be made the missed one, and no others; every common ray of two neighbours on the
path enters in some reached choice; the members outside the path always stay. -/
theorem path (L : Sliding) (h : Family x) {m p : ℕ} {f : ℕ → Bas (orthGraph x)} (P : PathPart x m f) (hp : p ≤ 2 * m) (c : Choice (orthGraph x) S (f p).1) :
    (∀ j ≤ m, ∃ S', Kept x (f '' {i | i ≤ 2 * m}) S (f p).1 S' (f (2 * j)).1) ∧ (∀ S' F' j, j ≤ 2 * m → Kept x (f '' {i | i ≤ 2 * m}) S (f p).1 S' F' → F' = (f j).1 → j % 2 = 0) ∧
    ∀ i < 2 * m, ∀ a, a ∈ (f i).1 → a ∈ (f (i + 1)).1 → ∃ S' F', Kept x (f '' {i | i ≤ 2 * m}) S (f p).1 S' F' ∧ a ∈ S' := by
  set K := f '' {i | i ≤ 2 * m} with hK
  have inK : ∀ {i}, i ≤ 2 * m → f i ∈ K := fun h => ⟨_, h, rfl⟩
  have up : ∀ {S₁ i}, i + 2 ≤ 2 * m → Kept x K S (f p).1 S₁ (f i).1 → ∀ a, a ∈ (f i).1 → a ∈ (f (i + 1)).1 → ∃ S', Kept x K S (f p).1 S' (f (i + 2)).1 ∧ a ∈ S' :=
    fun {S₁ i} hi k a a1 a2 => k.step L h c (inK (i := i + 1) (by omega)) (fun C hC => by
      rcases P.only (i + 1) (by omega) C hC with ⟨-, e⟩ | ⟨-, e⟩
      · exact Or.inl e
      · exact Or.inr e) a1 a2 (P.adj i (by omega)).ne
  have down : ∀ {S₁ i}, i + 2 ≤ 2 * m → Kept x K S (f p).1 S₁ (f (i + 2)).1 → ∀ a, a ∈ (f (i + 1)).1 → a ∈ (f (i + 2)).1 → ∃ S', Kept x K S (f p).1 S' (f i).1 ∧ a ∈ S' :=
    fun {S₁ i} hi k a a1 a2 => k.step L h c (inK (i := i + 1) (by omega)) (fun C hC => by
      rcases P.only (i + 1) (by omega) C hC with ⟨-, e⟩ | ⟨-, e⟩
      · exact Or.inr e
      · exact Or.inl e) a2 a1 (P.adj (i + 1) (by omega)).ne.symm
  have com : ∀ i < 2 * m, ∃ a, a ∈ (f i).1 ∧ a ∈ (f (i + 1)).1 := fun i hi => (P.adj i hi).2
  have even : ∀ j, j ≤ 2 * m → ∀ S', Kept x K S (f p).1 S' (f j).1 → j % 2 = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj S' k
      match j, ih, hj, k with
      | 0, _, _, _ => rfl
      | 1, _, hj, k =>
        refine (no_end h ((L V x h S _ c).2 _ _ k.1).1 (B := f 0) (fun C hC => ?_) (P.adj 0 (by omega)).ne.symm).elim
        rcases P.only 0 (by omega) C hC with ⟨l, -⟩ | ⟨-, e⟩
        · omega
        · exact e
      | i + 2, ih, hj, k =>
        obtain ⟨a, a1, a2⟩ := com (i + 1) (by omega)
        obtain ⟨S'', k', -⟩ := down hj k a a1 a2
        have := ih i (by omega) (by omega) S'' k'; omega
  have start : Kept x K S (f p).1 S (f p).1 := ⟨.start, fun s hs _ => hs⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = 2 * q := ⟨p / 2, by have := even p hp S start; omega⟩
  have all : ∀ j ≤ m, ∃ S', Kept x K S (f (2 * q)).1 S' (f (2 * j)).1 := by
    have dn : ∀ d ≤ q, ∃ S', Kept x K S (f (2 * q)).1 S' (f (2 * (q - d))).1 := by
      intro d
      induction d with
      | zero => exact fun _ => ⟨S, start⟩
      | succ d ih =>
        intro hd
        obtain ⟨S₁, k⟩ := ih (by omega)
        obtain ⟨e, he⟩ : ∃ e, q - d = e + 1 := ⟨q - d - 1, by omega⟩
        rw [he] at k
        obtain ⟨a, a1, a2⟩ := com (2 * e + 1) (by omega)
        obtain ⟨S', k', -⟩ := down (i := 2 * e) (by omega) k a a1 a2
        rw [show q - (d + 1) = e by omega]; exact ⟨S', k'⟩
    have hi : ∀ d, q + d ≤ m → ∃ S', Kept x K S (f (2 * q)).1 S' (f (2 * (q + d))).1 := by
      intro d
      induction d with
      | zero => exact fun _ => ⟨S, start⟩
      | succ d ih =>
        intro hd
        obtain ⟨S₁, k⟩ := ih (by omega)
        obtain ⟨a, a1, a2⟩ := com (2 * (q + d)) (by omega)
        obtain ⟨S', k', -⟩ := up (i := 2 * (q + d)) (by omega) k a a1 a2
        exact ⟨S', k'⟩
    intro j hj
    rcases le_total j q with l | l
    · have := dn (q - j) (by omega); rwa [show q - (q - j) = j by omega] at this
    · have := hi (j - q) (by omega); rwa [show q + (j - q) = j by omega] at this
  refine ⟨all, fun S' F' j hj k e => even j hj S' (e ▸ k), fun i hi a a1 a2 => ?_⟩
  rcases Nat.mod_two_eq_zero_or_one i with e | e
  · obtain ⟨j, rfl⟩ : ∃ j, i = 2 * j := ⟨i / 2, by omega⟩
    obtain ⟨S₁, k⟩ := all j (by omega)
    obtain ⟨S', k', m⟩ := up (i := 2 * j) (by omega) k a a1 a2
    exact ⟨S', _, k', m⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = 2 * j + 1 := ⟨i / 2, by omega⟩
    obtain ⟨S₁, k⟩ := all (j + 1) (by omega)
    obtain ⟨S', k', m⟩ := down (i := 2 * j) (by omega) k a a1 a2
    exact ⟨S', _, k', m⟩

/-- **A cycle of odd length that contains the missed base**: every base on it can be made the missed one, and every common ray of two neighbours enters. -/
theorem cycle (L : Sliding) (h : Family x) {n : ℕ} (odd : n % 2 = 1) {f : ℕ → Bas (orthGraph x)} (P : CyclePart x n f) (c : Choice (orthGraph x) S (f 0).1) :
    ∀ i, (∃ S', Kept x (Set.range f) S (f 0).1 S' (f i).1) ∧ ∀ a, a ∈ (f i).1 → a ∈ (f (i + 1)).1 → ∃ S' F', Kept x (Set.range f) S (f 0).1 S' F' ∧ a ∈ S' := by
  have up : ∀ {S₁ i}, Kept x (Set.range f) S (f 0).1 S₁ (f i).1 → ∀ a, a ∈ (f i).1 → a ∈ (f (i + 1)).1 → ∃ S', Kept x (Set.range f) S (f 0).1 S' (f (i + 2)).1 ∧ a ∈ S' :=
    fun {S₁ i} k a a1 a2 => k.step L h c ⟨i + 1, rfl⟩ (P.only i) a1 a2 (P.adj i).ne
  have ev : ∀ j, ∃ S', Kept x (Set.range f) S (f 0).1 S' (f (2 * j)).1 := by
    intro j
    induction j with
    | zero => exact ⟨S, .start, fun s hs _ => hs⟩
    | succ j ih =>
      obtain ⟨S₁, k⟩ := ih
      obtain ⟨a, a1, a2⟩ := (P.adj (2 * j)).2
      obtain ⟨S', k', -⟩ := up k a a1 a2
      exact ⟨S', k'⟩
  have all : ∀ i, ∃ S', Kept x (Set.range f) S (f 0).1 S' (f i).1 := fun i => by
    rcases Nat.mod_two_eq_zero_or_one i with e | e
    · have := ev (i / 2); rwa [show 2 * (i / 2) = i by omega] at this
    · have := ev ((i + n) / 2); rwa [show 2 * ((i + n) / 2) = i + n by omega, P.period] at this
  refine fun i => ⟨all i, fun a a1 a2 => ?_⟩
  obtain ⟨S₁, k⟩ := all i
  obtain ⟨S', k', m⟩ := up k a a1 a2
  exact ⟨S', _, k', m⟩

/-- **The consequence**: a ray that enters is at a right angle to no member outside the component. -/
theorem compatible (L : Sliding) (h : Family x) {F : Finset V} (c : Choice (orthGraph x) S F) {a : V} (e : ∃ S' F', Kept x K S F S' F' ∧ a ∈ S') {s : V} (sS : s ∈ S)
    (out : ∀ B ∈ K, s ∉ B.1) : ¬(orthGraph x).Adj a s := by
  obtain ⟨S', F', k, aS⟩ := e
  exact ((L V x h S F c).2 _ _ k.1).1.indep a aS s (k.2 s sS out)

end SlidingBasis
