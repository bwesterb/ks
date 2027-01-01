import LowLines.Statement
import LowLines.Frame

/-! # Section 2 of 066f and the theorem

`restricted_21`, `restricted_22`: section 2; `line21`, `line22`: the two exclusions; `twentySix`: the statement `IntegralTurns.TwentySix`; `patterns`: 31 lines are left. -/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away side
open TwoThreefold (bases mul Place mem_bases third)
open OrdinaryInteriors (Arranged line outside Form remaining mem_outside FlatSystem)

namespace LowLines

variable {V : Type} [Fintype V] {x : V → E}

/-- The number of triples of `L` with the point `i`. -/
def cnt (L : List (Finset (Fin 29))) (i : Fin 29) : ℕ := (L.toFinset.filter fun t => i ∈ t).card

/-- **A family whose bases are the line `L`, with the frame `{1, 5, 6}`**: the multiplicities and the ordinary interiors `3, 7, c`. -/
theorem interiors (T : OrdinaryInteriors.Three) (h : IsKS x) (h29 : Fintype.card V = 29) {L : List (Finset (Fin 29))} {c : Fin 29} {e : Fin 29 ↪ V}
    (he : bases (orthGraph x) = L.toFinset.map (Finset.mapEmbedding e).toEmbedding) (k12 : L.toFinset.card = 12) (k2 : ∀ i, 1 ≤ cnt L i ∧ cnt L i ≤ 2)
    (kt : ({1, 5, 6} : Finset (Fin 29)) ∈ L) (k0 : ({0, 1, 2} : Finset (Fin 29)) ∈ L) (ord : ∀ i, cnt L i = 2 ↔ i ∈ ({0, 1, 5, 6, 3, 7, c} : Finset (Fin 29))) :
    (∀ i, mul (orthGraph x) (e i) = cnt L i) ∧ FlatSystem x ∧ outside (orthGraph x) (({1, 5, 6} : Finset (Fin 29)).map e) = ({3, 7, c} : Finset (Fin 29)).map e := by
  have sur : Function.Surjective e := ((Fintype.bijective_iff_injective_and_card e).2 ⟨e.injective, by simp [h29]⟩).2
  have me : ∀ i, mul (orthGraph x) (e i) = cnt L i := fun i => by
    rw [NineOff.mul_eq, he, Finset.filter_map, Finset.card_map, cnt]
    congr 1; ext s
    simp [Function.comp]
  have mem : ∀ {s}, s ∈ L → s.map e ∈ bases (orthGraph x) := fun {s} hs => by
    rw [he]; exact Finset.mem_map.2 ⟨s, List.mem_toFinset.2 hs, rfl⟩
  have S : FlatSystem x := ⟨h, by omega, by rw [he, Finset.card_map, k12], fun v => by obtain ⟨i, rfl⟩ := sur v; rw [me]; exact (k2 i).2⟩
  have two : ∀ v ∈ ({1, 5, 6} : Finset (Fin 29)).map e, mul (orthGraph x) v = 2 := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hv
    rw [me, ord]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    tauto
  refine ⟨me, S, Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_⟩
  · obtain ⟨m, no⟩ := mem_outside.1 hv
    obtain ⟨i, rfl⟩ := sur v
    rw [me, ord] at m
    refine Finset.mem_map.2 ⟨i, ?_, rfl⟩
    -- the axes and the ray 0 are neighbours of an axis
    have bad : ∀ {s : Finset (Fin 29)} {j : Fin 29}, s ∈ L → j ∈ s → i ∈ s → j ≠ i → j ∈ ({1, 5, 6} : Finset (Fin 29)) → False := fun {s j} hs js is n jt =>
      no (e j) (Finset.mem_map_of_mem e jt) ((mem_bases.1 (mem hs)).1 _ (Finset.mem_map_of_mem e js) _ (Finset.mem_map_of_mem e is) fun q => n (e.injective q))
    simp only [Finset.mem_insert, Finset.mem_singleton] at m ⊢
    rcases m with rfl | rfl | rfl | rfl | m
    · exact (bad k0 (j := 1) (by decide) (by decide) (by decide) (by decide)).elim
    · exact (bad kt (j := 5) (by decide) (by decide) (by decide) (by decide)).elim
    · exact (bad kt (j := 1) (by decide) (by decide) (by decide) (by decide)).elim
    · exact (bad kt (j := 1) (by decide) (by decide) (by decide) (by decide)).elim
    · exact m
  · refine le_trans ?_ (T x S (by omega) _ (mem kt) two)
    rw [Finset.card_map]; exact Finset.card_le_three

/-- **The restriction**: `A = {0, 3, 4}`, `D = {3, 7, 8}`. -/
theorem restricted {L : List (Finset (Fin 29))} {c : Fin 29} {e : Fin 29 ↪ V} {p : Fin 3 → V} {d : ℕ}
    (he : bases (orthGraph x) = L.toFinset.map (Finset.mapEmbedding e).toEmbedding) (k0 : ({0, 1, 2} : Finset (Fin 29)) ∈ L) (kA : ({0, 3, 4} : Finset (Fin 29)) ∈ L)
    (kD : ({3, 7, 8} : Finset (Fin 29)) ∈ L) (me : mul (orthGraph x) (e 0) = 2) (hp : Finset.univ.image p = ({1, 5, 6} : Finset (Fin 29)).map e)
    (o : outside (orthGraph x) (({1, 5, 6} : Finset (Fin 29)).map e) = ({3, 7, c} : Finset (Fin 29)).map e)
    (cA : (({0, 3, 4} : Finset (Fin 29)) ∩ {3, 7, c}).card = 1) (cD : (({3, 7, 8} : Finset (Fin 29)) ∩ {3, 7, c}).card = d) : Restricted (orthGraph x) p d := by
  have mem : ∀ {s}, s ∈ L → s.map e ∈ bases (orthGraph x) := fun {s} hs => by
    rw [he]; exact Finset.mem_map.2 ⟨s, List.mem_toFinset.2 hs, rfl⟩
  have pin : ∀ i, p i ∈ ({1, 5, 6} : Finset (Fin 29)).map e := fun i => by rw [← hp]; exact Finset.mem_image_of_mem p (Finset.mem_univ i)
  have off : ∀ {s : Finset (Fin 29)}, Disjoint s {1, 5, 6} → ∀ i, p i ∉ s.map e := fun {s} ds i hi => by
    exact Finset.disjoint_left.1 ((Finset.disjoint_map e).2 ds) hi (pin i)
  refine ⟨_, mem kA, _, mem kD, fun q => ?_, off (by decide), off (by decide), ⟨e 0, Finset.mem_map_of_mem e (by decide), me, ?_⟩,
    ⟨e 3, Finset.mem_map_of_mem e (by decide), Finset.mem_map_of_mem e (by decide), ?_⟩, ?_, ?_⟩
  · exact absurd (Finset.map_injective e q) (by decide)
  · have : e 1 ∈ Finset.univ.image p := by rw [hp]; exact Finset.mem_map_of_mem e (by decide)
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 this
    refine ⟨i, ?_⟩
    rw [hi]
    exact (mem_bases.1 (mem k0)).1 _ (Finset.mem_map_of_mem e (by decide)) _ (Finset.mem_map_of_mem e (by decide)) fun q => absurd (e.injective q) (by decide)
  · rw [hp, o]; exact Finset.mem_map_of_mem e (by simp)
  · rw [hp, o, ← Finset.map_inter, Finset.card_map]; exact cA
  · rw [hp, o, ← Finset.map_inter, Finset.card_map]; exact cD

/-- A critical part that contains all rays is the family. -/
theorem needed_all (h : IsKS x) (P : V → Prop) [F : Fintype {z // P z}] (hc : OneCut.RayCritical fun z : {z // P z} => x z) (all : ∀ v, P v) (q : V) :
    Needed (orthGraph x) q := by
  obtain ⟨c, c1, c2, c3⟩ := hc.needed ⟨q, all q⟩
  refine ⟨Subtype.val '' c, ?_, ?_, fun s hs qs => ?_⟩
  · rintro ⟨z, hz, e⟩; exact c1 ((Subtype.ext e : z = ⟨q, all q⟩) ▸ hz)
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ g
    exact c2 a ha b hb ⟨fun k => g.1 (congrArg Subtype.val k), g.2⟩
  · have hs' : s ∈ bases (orthGraph x) := by rw [bases, SimpleGraph.mem_cliqueFinset_iff]; exact (@SimpleGraph.mem_cliqueFinset_iff _ _ (_) (_) (_) _ _).1 hs
    have m := EightOffFrame.part_mem h P hs' fun v _ => all v
    have m := (@SimpleGraph.mem_cliqueFinset_iff _ _ (_) (_) (_) _ _).1 m
    obtain ⟨z, z1, z2⟩ := c3 _ ((@SimpleGraph.mem_cliqueFinset_iff _ _ (_) (_) (_) _ _).2 m) fun k => qs (Finset.mem_subtype.1 k)
    exact ⟨z.1, Finset.mem_subtype.1 z1, z, z2, rfl⟩

/-- **A covered family with exactly twelve bases is ray-critical** (056x): each deletion loses a base. -/
theorem critical (T : TwelveThroughThirty.TwelveBases) (h : IsKS x) (h30 : Fintype.card V ≤ 30) (hT : NineOff.numB x = 12)
    (cov : ∀ v, ∃ t ∈ bases (orthGraph x), v ∈ t) : TwoThreefold.Twelve x := by
  obtain ⟨S, hS⟩ := TwoRings.exists_critical_sub h
  have c : Fintype.card {z // z ∈ S} ≤ 30 := (Fintype.card_subtype_le _).trans h30
  have b12 : NineOff.numB x ≤ NineOff.numB fun z : {z // z ∈ S} => x z := by rw [hT]; exact T _ hS.ks c
  obtain ⟨all, -, -⟩ := ExtraPairThirty.part_full h (fun z => z ∈ S) b12
  exact ⟨h, needed_all h (fun z => z ∈ S) hS fun v => by obtain ⟨t, t1, t2⟩ := cov v; exact all t t1 v t2, h30, hT⟩

theorem covered_of {L : List (Finset (Fin 29))} (h29 : Fintype.card V = 29) (A : Arranged x 29 L) (k : ∀ i, 1 ≤ cnt L i) : ∀ v, ∃ t ∈ bases (orthGraph x), v ∈ t := by
  obtain ⟨e, he⟩ := A
  have sur : Function.Surjective e := ((Fintype.bijective_iff_injective_and_card e).2 ⟨e.injective, by simp [h29]⟩).2
  intro v
  obtain ⟨i, rfl⟩ := sur v
  obtain ⟨s, hs⟩ := Finset.card_pos.1 (k i)
  obtain ⟨s1, s2⟩ := Finset.mem_filter.1 hs
  exact ⟨s.map e, by rw [he]; exact Finset.mem_map.2 ⟨s, s1, rfl⟩, Finset.mem_map_of_mem e s2⟩

/-- The common step for both lines. -/
theorem no_line (C : Cited) {d : ℕ} (R : NoRestricted d) {L : List (Finset (Fin 29))} {c : Fin 29} (k12 : L.toFinset.card = 12) (k2 : ∀ i, 1 ≤ cnt L i ∧ cnt L i ≤ 2)
    (kt : ({1, 5, 6} : Finset (Fin 29)) ∈ L) (k0 : ({0, 1, 2} : Finset (Fin 29)) ∈ L) (ord : ∀ i, cnt L i = 2 ↔ i ∈ ({0, 1, 5, 6, 3, 7, c} : Finset (Fin 29)))
    (kA : ({0, 3, 4} : Finset (Fin 29)) ∈ L) (kD : ({3, 7, 8} : Finset (Fin 29)) ∈ L) (c3 : ({3, 7, c} : Finset (Fin 29)).card = 3)
    (cA : (({0, 3, 4} : Finset (Fin 29)) ∩ {3, 7, c}).card = 1) (cD : (({3, 7, 8} : Finset (Fin 29)) ∩ {3, 7, c}).card = d)
    (h : IsKS x) (h29 : Fintype.card V = 29) : ¬Arranged x 29 L := by
  intro A
  have cov := covered_of h29 A fun i => (k2 i).1
  obtain ⟨e, he⟩ := A
  obtain ⟨me, S, o⟩ := interiors (fun {_} => OrdinaryInteriors.three C.searches C.earlier) h h29 he k12 k2 kt k0 ord
  have tw := critical C.twelve h (by omega) S.twelve cov
  have ht : ({1, 5, 6} : Finset (Fin 29)).map e ∈ bases (orthGraph x) := by rw [he]; exact Finset.mem_map.2 ⟨_, List.mem_toFinset.2 kt, rfl⟩
  have two : ∀ v ∈ ({1, 5, 6} : Finset (Fin 29)).map e, mul (orthGraph x) v = 2 := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hv
    rw [me, ord]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    tauto
  obtain ⟨place, p, l, F, hp⟩ := form_image C.earlier.interiors C.earlier.six tw S.flat ht two
  rw [h29, o, Finset.card_map, c3] at F
  exact R _ place p l F (restricted he k0 kA kD (by rw [me, ord]; simp) hp.symm o cA cD)

theorem count21 : ∀ i, 1 ≤ cnt (line 21) i ∧ cnt (line 21) i ≤ 2 ∧ (cnt (line 21) i = 2 ↔ i ∈ ({0, 1, 5, 6, 3, 7, 8} : Finset (Fin 29))) := by decide +kernel
theorem count22 : ∀ i, 1 ≤ cnt (line 22) i ∧ cnt (line 22) i ≤ 2 ∧ (cnt (line 22) i = 2 ↔ i ∈ ({0, 1, 5, 6, 3, 7, 11} : Finset (Fin 29))) := by decide +kernel

/-- **Line 21 is impossible**, at any number of extra pairs. -/
theorem line21 (C : Cited) (R : Runs) (h : IsKS x) (h29 : Fintype.card V = 29) : ¬Arranged x 29 (line 21) :=
  no_line C R.line21 (c := 8) (by decide +kernel) (fun i => ⟨(count21 i).1, (count21 i).2.1⟩) (by decide +kernel) (by decide +kernel) (fun i => (count21 i).2.2)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) h h29

/-- **Line 22 is impossible**, at any number of extra pairs. -/
theorem line22 (C : Cited) (R : Runs) (h : IsKS x) (h29 : Fintype.card V = 29) : ¬Arranged x 29 (line 22) :=
  no_line C R.line22 (c := 11) (by decide +kernel) (fun i => ⟨(count22 i).1, (count22 i).2.1⟩) (by decide +kernel) (by decide +kernel) (fun i => (count22 i).2.2)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) h h29

/-- The 31 lines that are left. -/
def left31 : List ℕ := remaining.filter fun i => i ≠ 21 ∧ i ≠ 22

theorem left31_length : left31.length = 31 := by decide

/-- The bounds after 066 and 066b. -/
theorem bound26 (C : Cited) : ∀ i ∈ left31, HigherCounts.AtLeast i 26 := by
  have big : ∀ i ∈ left31, i = 5 ∨ i = 8 ∨ i = 17 ∨ ∃ q ∈ table, q.1 = i ∧ 26 ≤ q.2 := by decide
  intro i hi
  rcases big i hi with rfl | rfl | rfl | ⟨q, hq, rfl, k⟩
  · exact C.rings.1
  · exact C.rings.2
  · exact C.seven
  · intro V _ x h h29 A
    have := C.bounds q hq x h h29 A
    omega

/-- **The patterns**: 29 covered rays with exactly twelve bases and no colouring form one of 31 lines, with at least 26 extra pairs and at least 62 right angles. -/
theorem patterns (C : Cited) (R : Runs) (h : IsKS x) (h29 : Fintype.card V = 29) (hT : NineOff.numB x = 12) (cov : ∀ v, ∃ t ∈ bases (orthGraph x), v ∈ t) :
    (∃ i ∈ left31, Arranged x 29 (line i)) ∧ 26 ≤ ThreeLoose.numExtra (orthGraph x) ∧ 62 ≤ (orthGraph x).edgeFinset.card := by
  have tw := critical C.twelve h (by omega) hT cov
  obtain ⟨i, hi, A⟩ := OrdinaryInteriors.one_of_33_critical C.searches C.earlier C.complete C.flat tw h29
  have hi' : i ∈ left31 := by
    refine List.mem_filter.2 ⟨hi, ?_⟩
    have n1 : i ≠ 21 := by rintro rfl; exact line21 C R h h29 A
    have n2 : i ≠ 22 := by rintro rfl; exact line22 C R h h29 A
    simp [n1, n2]
  have b := bound26 C i hi' x h h29 A
  exact ⟨⟨i, hi', A⟩, b⟩

/-- **The theorem of 066f**, in the form in which other libraries assume it. -/
theorem twentySix (C : Cited) (R : Runs) : IntegralTurns.TwentySix := by
  intro V _ x h h29 cov hT
  have bb : ∀ t, t ∈ bases (orthGraph x) ↔ (orthGraph x).IsNClique 3 t := fun t => by rw [bases, SimpleGraph.mem_cliqueFinset_iff]
  refine (patterns C R h h29 ?_ fun v => ?_).2.1
  · rw [← hT]; unfold NineOff.numB IntegralTurns.numBases; congr 1
  · obtain ⟨t, t1, t2⟩ := cov v; exact ⟨t, (bb t).2 t1, t2⟩

end LowLines
