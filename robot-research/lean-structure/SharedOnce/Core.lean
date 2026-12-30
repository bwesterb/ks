import SharedOnce.Types
import SharedOnce.Ten
import SharedOnce.Win

/-!
# The core of five odd rings

At most 13 shared rays, every ray in at most two bases, five odd rings: the bases that meet the rings are ten, six with three and four
with two rays of the rings, all 13 shared rays lie on rings, and the ten bases have a perfect matching (`Ten.lean`).
-/

open scoped InnerProductSpace
open Classical TriangleRules
open NoFourfold (Covered Shared through)
open OddCycles

namespace SharedOnce
variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- The bases that meet `U`. -/
noncomputable def core (T : Finset (Finset V)) (U : Finset V) : Finset (Finset V) := T.filter fun A => ∃ v ∈ A, v ∈ U

/-- Joined by a ray of `U`. -/
def coreG (U : Finset V) : SimpleGraph (Finset V) where
  Adj A B := A ≠ B ∧ ∃ v ∈ U, v ∈ A ∧ v ∈ B
  symm := ⟨fun _ _ ⟨h, v, h1, h2, h3⟩ => ⟨h.symm, v, h1, h3, h2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma mem_core {U : Finset V} {A : Finset V} : A ∈ core T U ↔ A ∈ T ∧ ∃ v ∈ A, v ∈ U := Finset.mem_filter

lemma flat_three (hF : FlatBudget.Flat T) {v : V} {A B C : Finset V} (hA : A ∈ T) (hB : B ∈ T) (hC : C ∈ T) (vA : v ∈ A) (vB : v ∈ B)
    (vC : v ∈ C) (AB : A ≠ B) (AC : A ≠ C) : B = C := by
  by_contra BC
  have := (Finset.card_le_card (show ({A, B, C} : Finset (Finset V)) ⊆ through T v from fun X hX => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl <;> exact FlatBudget.mem_through.2 ⟨by assumption, by assumption⟩)).trans (hF v)
  rw [Finset.card_eq_three.2 ⟨A, B, C, AB, AC, BC, rfl⟩] at this
  omega

section
variable (hx : BowTies.IsRays x) (hT : Turns.Bases x T) (hF : FlatBudget.Flat T) {U : Finset V} {q : V → F} (hN : Web T U q)
include hF hN

omit hF in
lemma other {v : V} (hv : v ∈ U) (A : Finset V) : ∃ B ∈ T, B ≠ A ∧ v ∈ B := repeated (hN.two v hv) A

lemma is_linked {v : V} (hv : v ∈ U) {A : Finset V} (hA : A ∈ T) (vA : v ∈ A) : A ∈ linked T v := by
  have sub : linked T v ⊆ through T v := fun B hB =>
    FlatBudget.mem_through.2 ⟨(Finset.mem_filter.1 hB).1, (Finset.mem_filter.1 hB).2.1⟩
  rw [Finset.eq_of_subset_of_card_le sub (by rw [hN.two v hv]; exact hF v)]
  exact FlatBudget.mem_through.2 ⟨hA, vA⟩

include hT in
/-- A base of the core has three rays of `U`, or two of the same type. -/
lemma size {A : Finset V} (hA : A ∈ core T U) : (A.filter (· ∈ U)).card = 3 ∨
    (A.filter (· ∈ U)).card = 2 ∧ ∃ s, s ≠ zero ∧ ∀ z ∈ A.filter (· ∈ U), q z = s := by
  obtain ⟨hA, v, vA, vU⟩ := mem_core.1 hA
  have c2 : (A.erase v).card = 2 := by rw [Finset.card_erase_of_mem vA, (hT A hA).card_eq]
  obtain ⟨u, w, uw, e⟩ := Finset.card_eq_two.1 c2
  have hu : u ∈ A.erase v := by rw [e]; simp
  have hw : w ∈ A.erase v := by rw [e]; simp
  obtain ⟨uv, hu⟩ := Finset.mem_erase.1 hu
  obtain ⟨wv, hw⟩ := Finset.mem_erase.1 hw
  have p := hN.par v vU A (is_linked hF hN vU hA vA) u hu w hw uv.symm wv.symm uw
  have eA : A = {v, u, w} := by rw [← e, Finset.insert_erase vA]
  have v0 := (hN.mem v).1 vU
  by_cases u0 : q u = zero
  · have uU : u ∉ U := fun h => (hN.mem u).1 h u0
    have wv' : q w = q v := plus_left _ _ (by rwa [u0] at p)
    have wU : w ∈ U := (hN.mem w).2 (by rwa [wv'])
    have : A.filter (· ∈ U) = {v, w} := by
      ext z; rw [Finset.mem_filter, eA]; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h | h | h, h'⟩
        · exact Or.inl h
        · exact absurd (h ▸ h') uU
        · exact Or.inr h
      · rintro (h | h)
        · exact ⟨Or.inl h, h ▸ vU⟩
        · exact ⟨Or.inr (Or.inr h), h ▸ wU⟩
    rw [this]
    refine Or.inr ⟨Finset.card_pair wv.symm, q v, v0, fun z hz => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rfl
    · exact wv'
  have uU := (hN.mem u).2 u0
  by_cases w0 : q w = zero
  · have wU : w ∉ U := fun h => (hN.mem w).1 h w0
    have uv' : q u = q v := plus_right _ _ (by rwa [w0] at p)
    have : A.filter (· ∈ U) = {v, u} := by
      ext z; rw [Finset.mem_filter, eA]; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h | h | h, h'⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (h ▸ h') wU
      · rintro (h | h)
        · exact ⟨Or.inl h, h ▸ vU⟩
        · exact ⟨Or.inr (Or.inl h), h ▸ uU⟩
    rw [this]
    refine Or.inr ⟨Finset.card_pair uv.symm, q v, v0, fun z hz => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rfl
    · exact uv'
  · have wU := (hN.mem w).2 w0
    left
    rw [Finset.filter_true_of_mem, (hT A hA).card_eq]
    intro z hz; rw [eA] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption

include hx hT

/-- The degree in the core. -/
lemma deg_eq {A : Finset V} (hA : A ∈ core T U) : (nb (coreG U) (core T U) A).card = (A.filter (· ∈ U)).card := by
  have hA' := (mem_core.1 hA).1
  have h : ∀ v ∈ U, ∃ B ∈ T, B ≠ A ∧ v ∈ B := fun v hv => other hN hv A
  choose! f f1 f2 f3 using h
  symm
  refine Finset.card_bij (fun v _ => f v) (fun v hv => ?_) (fun v hv u hu e => ?_) fun B hB => ?_
  · obtain ⟨vA, vU⟩ := Finset.mem_filter.1 hv
    exact mem_nb.2 ⟨mem_core.2 ⟨f1 v vU, v, f3 v vU, vU⟩, (f2 v vU).symm, v, vU, vA, f3 v vU⟩
  · obtain ⟨vA, vU⟩ := Finset.mem_filter.1 hv
    obtain ⟨uA, uU⟩ := Finset.mem_filter.1 hu
    by_contra n
    exact f2 v vU (share_two hx hT (f1 v vU) hA' n (f3 v vU) (by rw [e]; exact f3 u uU) vA uA)
  · obtain ⟨hB, n, v, vU, vA, vB⟩ := mem_nb.1 hB
    exact ⟨v, Finset.mem_filter.2 ⟨vA, vU⟩, flat_three hF hA' (f1 v vU) (mem_core.1 hB).1 vA (f3 v vU) vB (f2 v vU).symm n⟩

omit hN in
/-- No triangles and no four-cycles: right angles. -/
lemma thin (U : Finset V) : Thin (coreG U) (core T U) := by
  have sep := TwoAverages.separate_of_rays hx hT
  have ad : ∀ {A u w}, A ∈ T → u ∈ A → w ∈ A → u ≠ w → BowTies.Orth x u w := fun hA h1 h2 n => ((hT _ hA).isClique h1 h2 n).2
  constructor
  · rintro A hA B hB C hC ⟨AB, u, -, uA, uB⟩ ⟨BC, v, -, vB, vC⟩ ⟨CA, w, -, wC, wA⟩
    replace hA := (mem_core.1 hA).1; replace hB := (mem_core.1 hB).1; replace hC := (mem_core.1 hC).1
    have uv : u ≠ v := fun e => BC (flat_three hF hA hB hC uA uB (e ▸ vC) AB CA.symm)
    have vw : v ≠ w := fun e => BC.symm (flat_three hF hA hC hB wA wC (e ▸ vB) CA.symm AB)
    have uw : u ≠ w := fun e => BC (flat_three hF hA hB hC uA uB (e ▸ wC) AB CA.symm)
    exact AB (TwoAverages.no_three (TwoAverages.clique hT) sep hA hB hC uw.symm uv vw.symm wA uA uB vB vC wC)
  · rintro A hA B hB C hC D hD AC BD ⟨AB, a, -, aA, aB⟩ ⟨BC, b, -, bB, bC⟩ ⟨CD, c, -, cC, cD⟩ ⟨DA, d, -, dD, dA⟩
    replace hA := (mem_core.1 hA).1; replace hB := (mem_core.1 hB).1; replace hC := (mem_core.1 hC).1; replace hD := (mem_core.1 hD).1
    have ab : a ≠ b := fun e => AC (flat_three hF hB hA hC aB aA (e ▸ bC) AB.symm BC)
    have bc : b ≠ c := fun e => BD (flat_three hF hC hB hD bC bB (e ▸ cD) BC.symm CD)
    have cd : c ≠ d := fun e => AC.symm (flat_three hF hD hC hA cD cC (e ▸ dA) CD.symm DA)
    have da : d ≠ a := fun e => BD.symm (flat_three hF hA hD hB dA dD (e ▸ aB) DA.symm AB)
    have ac : a ≠ c := fun e => AC (flat_three hF hB hA hC aB aA (e ▸ cC) AB.symm BC)
    have bd : b ≠ d := fun e => BD (flat_three hF hC hB hD bC bB (e ▸ dD) BC.symm CD)
    exact BowTies.no_ring_of_four hx ac bd (ad hB aB bB ab) (ad hC bC cC bc) (ad hD cD dD cd) (ad hA dA aA da)

/-- **The core of five odd rings** has ten bases and a perfect matching, and `U` has 13 rays. -/
theorem core_ten (h13 : U.card ≤ 13) (rare : ∀ s, s ≠ zero → (U.filter fun v => q v = s).card + 11 ≤ U.card) (ne : U.Nonempty) :
    U.card = 13 ∧ (core T U).card = 10 ∧ SharedDegree.Matchable (coreG U) (core T U) := by
  let C := core T U
  have d23 : ∀ A ∈ C, (nb (coreG U) C A).card = 2 ∨ (nb (coreG U) C A).card = 3 := fun A hA => by
    rw [deg_eq hx hT hF hN hA]
    rcases size hT hF hN hA with h | h
    · exact Or.inr h
    · exact Or.inl h.1
  -- double counting of the pairs base, ray
  have sum : ∑ A ∈ C, (nb (coreG U) C A).card = 2 * U.card := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := C) (t := U) (fun A v => v ∈ A)
    rw [Finset.sum_congr rfl fun A hA => deg_eq hx hT hF hN hA]
    refine Eq.trans (Finset.sum_congr rfl fun A _ => ?_) (this.trans ?_)
    · congr 1; ext v; simp only [Finset.bipartiteAbove, Finset.mem_filter]; tauto
    · rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← hN.two v hv]
      congr 1; ext A
      rw [Finset.bipartiteBelow, Finset.mem_filter]
      exact ⟨fun h => is_linked hF hN hv (mem_core.1 h.1).1 h.2, fun h =>
        ⟨mem_core.2 ⟨(Finset.mem_filter.1 h).1, v, (Finset.mem_filter.1 h).2.1, hv⟩, (Finset.mem_filter.1 h).2.1⟩⟩
  let D₂ := C.filter fun A => ¬(nb (coreG U) C A).card = 3
  let D₃ := C.filter fun A => (nb (coreG U) C A).card = 3
  have cs : D₃.card + D₂.card = C.card := Finset.card_filter_add_card_filter_not _
  have tot : 3 * D₃.card + 2 * D₂.card = 2 * U.card := by
    rw [← sum, ← Finset.sum_filter_add_sum_filter_not C (fun A => (nb (coreG U) C A).card = 3),
      Finset.sum_congr rfl fun a ha => (Finset.mem_filter.1 ha).2, Finset.sum_const,
      Finset.sum_congr rfl fun a ha => (d23 a (Finset.mem_filter.1 ha).1).resolve_right (Finset.mem_filter.1 ha).2, Finset.sum_const,
      smul_eq_mul, smul_eq_mul, mul_comm, mul_comm D₂.card]
  obtain ⟨v, hv⟩ := ne
  have r1 := rare (q v) ((hN.mem v).1 hv)
  have p1 : 0 < (U.filter fun u => q u = q v).card := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨hv, rfl⟩⟩
  -- the bases with two rays of `U`
  have two : ∀ A ∈ D₂, (A.filter (· ∈ U)).card = 2 ∧ ∃ s, s ≠ zero ∧ A.filter (· ∈ U) = U.filter fun v => q v = s := by
    intro A hA
    obtain ⟨hA, h3⟩ := Finset.mem_filter.1 hA
    obtain ⟨c2, s, s0, hs⟩ := (size hT hF hN hA).resolve_left (by rwa [← deg_eq hx hT hF hN hA])
    have := rare s s0
    exact ⟨c2, s, s0, Finset.eq_of_subset_of_card_le (fun z hz => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hz).2, hs z hz⟩) (by omega)⟩
  have b6 : 2 * D₂.card ≤ U.card := by
    have dj : ((D₂ : Set (Finset V)).PairwiseDisjoint fun A => A.filter (· ∈ U)) := by
      intro A hA B hB n
      refine Finset.disjoint_left.2 fun z h1 h2 => n ?_
      replace h1 : z ∈ A.filter (· ∈ U) := h1
      replace h2 : z ∈ B.filter (· ∈ U) := h2
      obtain ⟨c, s, -, e⟩ := two A hA
      obtain ⟨-, t, -, e'⟩ := two B hB
      have st : s = t := by
        rw [e] at h1; rw [e'] at h2
        exact (Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2
      have ee : A.filter (· ∈ U) = B.filter (· ∈ U) := by rw [e, e', st]
      obtain ⟨a, ha, b, hb, ab⟩ := Finset.one_lt_card.1 (show 1 < (A.filter (· ∈ U)).card by omega)
      have ha' := ha; have hb' := hb
      rw [ee] at ha' hb'
      exact share_two hx hT (mem_core.1 (Finset.mem_filter.1 hA).1).1 (mem_core.1 (Finset.mem_filter.1 hB).1).1 ab
        (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 hb).1 (Finset.mem_filter.1 ha').1 (Finset.mem_filter.1 hb').1
    have h := Finset.card_biUnion dj
    rw [Finset.sum_congr rfl fun A hA => (two A hA).1, Finset.sum_const, smul_eq_mul] at h
    have : D₂.biUnion (fun A => A.filter (· ∈ U)) ⊆ U := fun z hz => by
      obtain ⟨A, -, h⟩ := Finset.mem_biUnion.1 hz; exact (Finset.mem_filter.1 h).2
    have := Finset.card_le_card this
    omega
  have b0 : U.card ≤ 12 → D₂.card = 0 := by
    intro h
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro A hA
    obtain ⟨c, s, s0, e⟩ := two A hA
    have := rare s s0
    rw [← e] at this; omega
  have th := thin hx hT hF U
  -- few bases of degree two: a ball of ten bases
  have big : D₂.card ≤ 1 → 10 ≤ C.card := by
    intro h
    obtain ⟨A, hA, nA⟩ : ∃ A ∈ D₃, ∀ B ∈ D₂, A ∉ nb (coreG U) C B := by
      by_contra hc
      push Not at hc
      have sub : D₃ ⊆ D₂.biUnion fun B => nb (coreG U) C B := fun A hA => by
        obtain ⟨B, hB, h⟩ := hc A hA; exact Finset.mem_biUnion.2 ⟨B, hB, h⟩
      have := (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul _ _ 2 fun B hB =>
        ((d23 B (Finset.mem_filter.1 hB).1).resolve_right (Finset.mem_filter.1 hB).2).le)
      omega
    obtain ⟨AC, A3⟩ := Finset.mem_filter.1 hA
    have := ball th subset_rfl (fun B _ => Finset.filter_subset _ _) AC
    rw [Finset.sum_congr rfl fun B hB => by
      have hB := mem_nb.1 hB
      by_contra h3
      exact nA B (Finset.mem_filter.2 ⟨hB.1, h3⟩) (mem_nb.2 ⟨AC, hB.2.symm⟩), Finset.sum_const, A3, smul_eq_mul] at this
    exact this
  have c : U.card = 13 ∧ D₃.card = 6 ∧ D₂.card = 4 := by
    by_cases h : D₂.card ≤ 1
    · have := big h; omega
    · by_cases h' : U.card ≤ 12
      · have := b0 h'; omega
      · omega
  have c10 : C.card = 10 := by omega
  exact ⟨c.1, c10, ten_matchable th c10 d23 c.2.1⟩

end

end SharedOnce
