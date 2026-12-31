import CubicArrows.Sizes
import CubicArrows.Twelve
import SeparatedTargets.Main

/-! # Main theorems for ray-critical Kochen-Specker systems (math-model 056bh)

`x` is a finite set of rays in ℝ³ without a colouring, and deleting any ray leaves a colouring (`OneCut.RayCritical`).  `F = bases x` is the list
of all bases, `T` their number; all right angles count.  "Ray-critical" is used only where `h.crit` occurs.

Hypotheses on numbers of rays (results of searches) stand in front of the lines that need them; all counts of bases have none. -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts SeparatedTargets Classical
open ClosedNeighbourhood (basesIn degIn)

namespace CubicArrows

variable {V : Type} [Fintype V] {x : V → E} {D : Finset (Finset V)} {A B C t : Finset V} {a b u v w y z : V}

theorem sourceCritical_of (h : OneCut.RayCritical x) : SourceCritical x (bases x) := by
  intro A a v s
  obtain ⟨c, -, h1, h2⟩ := h.needed a
  refine ⟨c, h1, fun t ht => h2 t ?_ fun hat => (Finset.mem_erase.1 ht).1 (s.only t (Finset.mem_of_mem_erase ht) hat)⟩
  exact SimpleGraph.mem_cliqueFinset_iff.2 (Cutting.mem_bases.1 (Finset.mem_of_mem_erase ht))

/-- **An arrow in the words of the text**: `a` lies in exactly one base `A`, has three neighbours, and `v` is the one outside `A`. -/
theorem arrow_iff (h : OneCut.RayCritical x) : Source x (bases x) A a v ↔
    A ∈ bases x ∧ a ∈ A ∧ mult (bases x) a = 1 ∧ deg x a = 3 ∧ (orthGraph x).Adj a v ∧ v ∉ A := source_iff (listed_of h.ks)

/-- **Section 1.**  Some arrow points to `y`; `P = P(y)`.  At most `T - 10` bases are marked.  The other bases have colourings, all with `y = 1`,
and `y` lies in one of them.  `T - |P| ≥ 9 + r'(z)` for each neighbour `z` of `y`.  The union `V` of the other bases contains no further base; it
has at least 23 rays, and at least `19 + d'(z)` for each neighbour `z` of `y` in `V`. -/
theorem section_one (h : OneCut.RayCritical x) (hy : ∃ A a, Source x (bases x) A a y) :
    (pred x (bases x) {y}).card + 10 ≤ (bases x).card ∧
    ForcesOne (orthGraph x) (bases x \ pred x (bases x) {y}) y ∧
    (∃ t ∈ bases x \ pred x (bases x) {y}, y ∈ t) ∧
    (∀ z, (orthGraph x).Adj y z → (pred x (bases x) {y}).card + 9 + mult (bases x \ pred x (bases x) {y}) z ≤ (bases x).card) ∧
    basesIn x (cover (bases x \ pred x (bases x) {y})) = bases x \ pred x (bases x) {y} ∧
    (ForcedOne.OneNeeds 23 → 23 ≤ (cover (bases x \ pred x (bases x) {y})).ncard) ∧
    (ClosedNeighbourhood.OneDegree 19 → ∀ z ∈ cover (bases x \ pred x (bases x) {y}), (orthGraph x).Adj y z →
      degIn x (cover (bases x \ pred x (bases x) {y})) z + 19 ≤ (cover (bases x \ pred x (bases x) {y})).ncard) := by
  have hL := listed_of h.ks
  obtain ⟨A, a, s⟩ := hy
  have hA : A ∈ pred x (bases x) {y} := mem_pred.2 (.direct s rfl s.adj.1)
  obtain ⟨k1, k2⟩ := pred_forcesOne hL (sourceCritical_of h) ⟨A, hA⟩
  obtain ⟨k3, k4⟩ := pred_rays hL k2
  exact ⟨pred_card hL y, k1, k2, fun z => pred_neighbour hL, pred_basesIn, k3, fun h19 z hz k => k4 z hz k h19⟩

/-- **Section 1 at twelve bases, two marked bases.**  All neighbours of `y` are private in the residual list.  If both arrows point to `y`, every
neighbour of `y` is private.  Otherwise the second base does not contain `y`, at most one neighbour of `y` lies in two bases, and it is in the
second base. -/
theorem section_one_twelve (h : IsKS x) (hT : (bases x).card = 12) (h2 : (pred x (bases x) {y}).card = 2) :
    (∀ z, (orthGraph x).Adj y z → mult (bases x \ pred x (bases x) {y}) z ≤ 1) ∧
    ∃ A B a, A ≠ B ∧ pred x (bases x) {y} = {A, B} ∧ Source x (bases x) A a y ∧
      ((∃ b, Source x (bases x) B b y) ∧ (∀ z, (orthGraph x).Adj y z → mult (bases x) z ≤ 1) ∨
        (∃ b w, Source x (bases x) B b w ∧ PrivateSlot (bases x) A w) ∧ y ∉ B ∧ (∀ z, (orthGraph x).Adj y z → 2 ≤ mult (bases x) z → z ∈ B) ∧
          ∀ z z', (orthGraph x).Adj y z → (orthGraph x).Adj y z' → 2 ≤ mult (bases x) z → 2 ≤ mult (bases x) z' → z = z') :=
  ⟨fun z => pred_neighbour_eq (listed_of h) (by omega), two_marks_twelve (listed_of h) hT h2⟩

/-- **Section 2, any set `S` of nonmutual targets.**  The union of the sets `P(y)` is the marking `P(S)` that starts from all arrows into `S`; the
other bases never let all of `S` be 0; if `S` lies in one plane, at most `T - 9` bases are marked. -/
theorem section_two (h : IsKS x) {S : Set V} (hS : ∀ y ∈ S, Nonmutual x (bases x) y) :
    (∀ B, B ∈ pred x (bases x) S ↔ ∃ y ∈ S, B ∈ pred x (bases x) {y}) ∧
    (∀ c, Colours (orthGraph x) (bases x \ pred x (bases x) S) c → ∃ y ∈ S, y ∈ c) ∧
    ∀ n : E, n ≠ 0 → (∀ y ∈ S, ⟪n, x y⟫_ℝ = 0) → (pred x (bases x) S).card + 9 ≤ (bases x).card :=
  ⟨fun B => by simp only [mem_pred]; exact marked_union fun y hy => (hS y hy).2, fun _ => union_forbids (listed_of h),
    fun _ hn => union_plane (listed_of h) hn⟩

/-- **Section 2, two targets**: at most `T - 9` bases; at equality both targets lie in the residual bases, which have at least twenty rays. -/
theorem section_two_pair (h : IsKS x) (hyz : y ≠ z) : (pred x (bases x) {y, z}).card + 9 ≤ (bases x).card ∧
    ((pred x (bases x) {y, z}).card + 9 = (bases x).card → y ∈ cover (bases x \ pred x (bases x) {y, z}) ∧
      z ∈ cover (bases x \ pred x (bases x) {y, z}) ∧
      (OneCut.ZeroZeroNeeds 20 → 20 ≤ (cover (bases x \ pred x (bases x) {y, z})).ncard)) := by
  have hL := listed_of h
  refine ⟨union_pair hL hyz, fun he => ?_⟩
  obtain ⟨h1, h2⟩ := pair_present hL he
  refine ⟨h1, h2, fun h20 => ?_⟩
  have := pair_rays hL hyz h20
  rwa [Set.union_eq_left.2 (by rintro v (rfl | rfl); exacts [h1, h2])] at this

/-- **Section 2 at twelve bases**: the different two-element predecessor sets of nonmutual targets are at most three, any two meet, and they form
a star or a triangle.  (The triangle: `triangle`; at most three through one base, any `T`: `star_le_three`.) -/
theorem section_two_twelve (h : IsKS x) (hT : (bases x).card = 12) : (pairSets x (bases x)).card ≤ 3 ∧
    (∀ P ∈ pairSets x (bases x), ∀ R ∈ pairSets x (bases x), (P ∩ R).Nonempty) ∧
    ((∃ A, ∀ P ∈ pairSets x (bases x), A ∈ P) ∨
      ∃ A B C, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ pairSets x (bases x) = {{A, B}, {A, C}, {B, C}}) :=
  ⟨(pairSets_shape (listed_of h) hT.le).1, pairSets_meet (listed_of h) hT.le, (pairSets_shape (listed_of h) hT.le).2⟩

/-- **Section 2 at twelve bases, the triangle.**  There are three targets `y₁`, `y₂`, `y₃` with predecessor sets `BC`, `AC`, `AB`; each has two direct
arrows; every colouring of the other nine bases gives 1 to at least two of them, each two of them are the two in some colouring, and no two are at a
right angle. -/
theorem section_two_triangle (h : IsKS x) (hT : (bases x).card = 12) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (e : pairSets x (bases x) = {{A, B}, {A, C}, {B, C}}) :
    ∃ y₁ y₂ y₃, pred x (bases x) {y₁} = {B, C} ∧ pred x (bases x) {y₂} = {A, C} ∧ pred x (bases x) {y₃} = {A, B} ∧
    (((∃ b, Source x (bases x) B b y₁) ∧ ∃ c, Source x (bases x) C c y₁) ∧ ((∃ a, Source x (bases x) A a y₂) ∧ ∃ c, Source x (bases x) C c y₂) ∧
      (∃ a, Source x (bases x) A a y₃) ∧ ∃ b, Source x (bases x) B b y₃) ∧
    (∀ c, Colours (orthGraph x) (bases x \ {A, B, C}) c → (y₁ ∈ c ∨ y₂ ∈ c) ∧ (y₁ ∈ c ∨ y₃ ∈ c) ∧ (y₂ ∈ c ∨ y₃ ∈ c)) ∧
    ((∃ c, Colours (orthGraph x) (bases x \ {A, B, C}) c ∧ y₁ ∉ c ∧ y₂ ∈ c ∧ y₃ ∈ c) ∧
      (∃ c, Colours (orthGraph x) (bases x \ {A, B, C}) c ∧ y₂ ∉ c ∧ y₁ ∈ c ∧ y₃ ∈ c) ∧
      ∃ c, Colours (orthGraph x) (bases x \ {A, B, C}) c ∧ y₃ ∉ c ∧ y₁ ∈ c ∧ y₂ ∈ c) ∧
    ¬(orthGraph x).Adj y₁ y₂ ∧ ¬(orthGraph x).Adj y₁ y₃ ∧ ¬(orthGraph x).Adj y₂ y₃ := by
  obtain ⟨-, y₁, n₁, e₁⟩ := mem_pairSets.1 (show ({B, C} : Finset (Finset V)) ∈ pairSets x (bases x) by rw [e]; simp)
  obtain ⟨-, y₂, n₂, e₂⟩ := mem_pairSets.1 (show ({A, C} : Finset (Finset V)) ∈ pairSets x (bases x) by rw [e]; simp)
  obtain ⟨-, y₃, n₃, e₃⟩ := mem_pairSets.1 (show ({A, B} : Finset (Finset V)) ∈ pairSets x (bases x) by rw [e]; simp)
  exact ⟨y₁, y₂, y₃, e₁, e₂, e₃, triangle (listed_of h) hT n₁ n₂ n₃ hAB hAC hBC e₁ e₂ e₃⟩

/-- **Section 3.**  The links of mutual pairs form a forest; linked bases have no common ray. -/
theorem section_three (h : OneCut.RayCritical x) : (mutualGraph x (bases x)).IsAcyclic ∧
    ∀ A B, (mutualGraph x (bases x)).Adj A B → Disjoint A B :=
  ⟨mutual_forest (listed_of h.ks) (sourceCritical_of h), fun _ _ ⟨_, _, s, s'⟩ => linked_disjoint (listed_of h.ks) s s'⟩

/-- **Section 3, a tree `D` of `d ≥ 2` bases**: `d ≤ T - 9`; it has `2(d - 1)` endpoints; every other ray `u` of its bases is 0 in every colouring of
the other bases, `T - d ≥ 9 + r'(u)` and `|R ∪ {u}| ≥ 20 + [r'(u) > 0]`. -/
theorem section_three_tree (h : OneCut.RayCritical x) (hD : MutualTree x (bases x) D) :
    D.card + 9 ≤ (bases x).card ∧ {u | Endpoint x (bases x) D u}.ncard + 2 = 2 * D.card ∧
    ∀ u ∈ free x (bases x) D, (∀ c, Colours (orthGraph x) (bases x \ D) c → u ∉ c) ∧ D.card + 9 + mult (bases x \ D) u ≤ (bases x).card ∧
      (ThreeLoose.ZeroNeeds 20 → 20 ≤ (cover (bases x \ D) ∪ {u}).ncard) ∧
      (ClosedNeighbourhood.ZeroInBaseNeeds 21 → 0 < mult (bases x \ D) u → 21 ≤ (cover (bases x \ D) ∪ {u}).ncard) := by
  have hL := listed_of h.ks
  have hs := sourceCritical_of h
  exact ⟨tree_card hL hs hD, card_endpoints hL hs hD, fun u hu => ⟨fun _ => free_never hL hD hu, free_mult hL hD hu, tree_rays hL hD hu⟩⟩

/-- **Section 4: `d = T - 9`.**  No base of the tree meets a base outside it.  A ray of `U` has two neighbours in the nine residual bases, these are
never all 0, and it is not a source.  Every ray `a` of a residual base `B` has a residual neighbour outside `B`, and if `z` is the only one, `z` is at a
right angle to no ray of `U`.  No arrow enters the tree from outside. -/
theorem section_four (h : OneCut.RayCritical x) (hD : MutualTree x (bases x) D) (he : D.card + 9 = (bases x).card) :
    (∀ A ∈ D, ∀ B ∈ bases x, B ∉ D → Disjoint A B) ∧
    (∀ u ∈ free x (bases x) D, (∀ g, ∃ w ∈ cover (bases x \ D), (orthGraph x).Adj u w ∧ w ≠ g) ∧
      (∀ c, Colours (orthGraph x) (bases x \ D) c → ∃ w ∈ c, w ∈ cover (bases x \ D) ∧ (orthGraph x).Adj u w) ∧ ∀ A z, ¬Source x (bases x) A u z) ∧
    (∀ B ∈ bases x \ D, ∀ a ∈ B, (∃ z ∈ cover (bases x \ D), z ∉ B ∧ (orthGraph x).Adj a z) ∧
      ∀ z, (orthGraph x).Adj a z → (∀ w ∈ cover (bases x \ D), w ∉ B → (orthGraph x).Adj a w → w = z) →
        ∀ u ∈ free x (bases x) D, ¬(orthGraph x).Adj z u) ∧
    ∀ B a w, B ∉ D → Source x (bases x) B a w → w ∉ cover D := by
  have hL := listed_of h.ks
  have hs := sourceCritical_of h
  exact ⟨fun A hA B hB hn => tree_apart hL hD he hA hB hn,
    fun u hu => ⟨free_two hL hD he hu, fun _ => free_blocked hL hD hu, fun _ _ => free_no_source hL hD he hu⟩,
    fun B hB a ha => ⟨residual_extra hL hD he hs hB ha, fun z haz hz u hu =>
      single_avoids hL hD he (fun t ht => Cutting.mem_bases.2 ht) hB ha haz hz hu⟩,
    fun B a w hB s => no_arrow_in hL hD he hs hB s⟩

/-- **Section 4 at twelve bases**: a tree has at most three bases.  With three it is a path `A - B - C`; it has nine rays and the nine other
bases force five of them to 0, or `A` and `C` share a ray and these numbers are eight and four; each of `A`, `C` has two of the forced rays, at a
right angle. -/
theorem section_four_twelve (h : OneCut.RayCritical x) (hT : (bases x).card = 12) (hD : MutualTree x (bases x) D) :
    D.card ≤ 3 ∧ (D.card = 3 → ∃ A B C, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ D = {A, B, C} ∧ (mutualGraph x (bases x)).Adj A B ∧
      (mutualGraph x (bases x)).Adj B C ∧ ¬(mutualGraph x (bases x)).Adj A C ∧ Disjoint A B ∧ Disjoint B C ∧
      ((Disjoint A C ∧ (D.biUnion id).card = 9 ∧ (free x (bases x) D).ncard = 5) ∨
        ((A ∩ C).card = 1 ∧ (D.biUnion id).card = 8 ∧ (free x (bases x) D).ncard = 4)) ∧
      (∃ u ∈ A, ∃ v ∈ A, u ∈ free x (bases x) D ∧ v ∈ free x (bases x) D ∧ (orthGraph x).Adj u v) ∧
      ∃ u ∈ C, ∃ v ∈ C, u ∈ free x (bases x) D ∧ v ∈ free x (bases x) D ∧ (orthGraph x).Adj u v) := by
  have hL := listed_of h.ks
  have hs := sourceCritical_of h
  exact ⟨by have := tree_card hL hs hD; omega, three_bases hL hs hD⟩

end CubicArrows
