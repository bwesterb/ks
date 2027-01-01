import CommonVertex.Minimal
import CommonVertex.Graphs
import RigidFifteen.Main

/-! # From section 1 to the searches; the theorem -/

open scoped Classical InnerProductSpace
open TriangleRules hiding cross
open BowTies hiding cross
open BalancedCuts OneCopy SmallestTwoFailures

namespace CommonVertex

variable {X H D A B : Finset Ray}

theorem degree_split (h : D ⊆ H) (v : Ray) : degree (H \ D) v + degree D v = degree H v := by
  unfold SmallestTwoFailures.degree
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.sdiff_disjoint), ← Finset.filter_union, Finset.sdiff_union_of_subset h]

theorem extends_ : Extends := fun H D h s => by
  have out : ∀ {i a}, i ∈ H \ D → a ∈ D → i ≠ a := fun hi ha e => (Finset.mem_sdiff.1 hi).2 (e ▸ ha)
  refine ⟨h.proper s, fun i hi => ?_, fun i hi a _ b _ ab h1 h2 c hc ⟨h3, h4⟩ => ?_, fun i _ j _ ij => ?_, fun i hi j hj h1 a ha b hb h2 h3 h4 => ?_, fun i _ j _ ij l hl h1 h2 a ha ⟨h3, h4⟩ => ?_, fun v hv => ?_, fun v hv => h.erase (s.sub hv)⟩
  · rw [degree_split s.sub]; exact h.degree (Finset.mem_sdiff.1 hi).1
  · exact out hi hc (normal_eq ab h1 h2 h3 h4)
  · refine Finset.card_le_one.2 fun a ha b hb => ?_
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 ha
    obtain ⟨-, h3, h4⟩ := Finset.mem_filter.1 hb
    exact normal_eq ij (osymm h1) (osymm h2) (osymm h3) (osymm h4)
  · exact out hi hb (normal_eq (out hj ha) h1 h2 (osymm h3) (osymm h4))
  · exact out hl ha (normal_eq ij h1 h2 (osymm h3) (osymm h4))
  · rw [Finset.card_sdiff_of_subset s.sub]; exact h.cubic s (s.sub hv)

/-! ### Section 3 -/

theorem near_card (v : H) : (near (graph H) v).card = degree H v := by
  refine Finset.card_bij (fun w _ => w.1) (fun w hw => ?_) (fun a _ b _ e => Subtype.ext e) fun w hw => ?_
  · exact Finset.mem_filter.2 ⟨w.2, (mem_near.1 hw).2⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
    exact ⟨⟨w, h1⟩, mem_near.2 ⟨fun e => perp_ne h2 (congrArg Subtype.val e), h2⟩, rfl⟩

/-- A part of the graph of `H` is the graph of a part. -/
theorem induce_iff {s : Set H} (hB : B ⊆ H) (h : ∀ w : H, w ∈ s ↔ w.1 ∈ B) : ((graph H).induce s).Colorable 3 ↔ ¬Failure B := by
  rw [Failure, not_not]
  constructor
  · intro c
    let f : graph B →g (graph H).induce s := ⟨fun w => ⟨⟨w.1, hB w.2⟩, (h _).2 w.2⟩, fun {a b} o => ⟨fun e => perp_ne o.2 (congrArg (fun x : H => x.1) e), o.2⟩⟩
    exact c.of_hom f
  · intro c
    let f : (graph H).induce s →g graph B := ⟨fun w => ⟨w.1.1, (h _).1 w.2⟩, fun {a b} o => ⟨fun e => perp_ne o.2 (Subtype.mk.inj e), o.2⟩⟩
    exact c.of_hom f

theorem nineteen (S : SearchNineteen) (h : Least H) (c : H.card = 20) (s : Smallest D H) (le : 19 ≤ D.card) : False := by
  obtain ⟨h1, h2, h3⟩ := section3 H D h c s le
  have cH : Fintype.card H = 20 := by rw [Fintype.card_coe, c]
  have sq : SevenAndThree.NoSquare (graph H) := RigidFifteen.noSquare (real_part H)
  refine S H (graph H) cH sq (roots H _ cH sq fun v => by rw [near_card]; exact h1 v v.2) (fun v k => ?_) (fun u v uv => ?_) ⟨_, RigidFifteen.cosSystem (real_part H)⟩
  · refine (induce_iff (B := H.erase v) (Finset.erase_subset _ _) fun w => ?_).1 k (h2 v v.2)
    exact ⟨fun h => Finset.mem_erase.2 ⟨fun e => h (Subtype.ext e), w.2⟩, fun h e => (Finset.mem_erase.1 h).1 (congrArg Subtype.val e)⟩
  · refine (induce_iff (B := (H.erase u).erase v) ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) fun w => ?_).2 (h3 u u.2 v v.2 fun e => uv (Subtype.ext e))
    constructor
    · exact fun h => Finset.mem_erase.2 ⟨fun e => h.2 (Subtype.ext e), Finset.mem_erase.2 ⟨fun e => h.1 (Subtype.ext e), w.2⟩⟩
    · intro h
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 h
      exact ⟨fun e => (Finset.mem_erase.1 h2).1 (congrArg Subtype.val e), fun e => h1 (congrArg Subtype.val e)⟩

/-! ### The theorem -/

/-- A minimal failure of at most fifteen rays is one of the two. -/
theorem small_cases (E1 : RigidFifteen.Enumeration) {t : ℝ} (ht : RigidFifteen.IsRoot t) (m : SmallestTwoFailures.Minimal D) (c : D.card ≤ 15) :
    (∃ U, D = copy U) ∨ RigidFifteen.IsCopy (RigidFifteen.part rep D) (RigidFifteen.fifteen t) :=
  (RigidFifteen.classify E1 ht (real_part D) m (by rw [Fintype.card_coe]; exact c)).imp eq_copy id

theorem twenty (I : Inputs) : Twenty := fun X hX => by
  by_contra k
  obtain ⟨H, hH, h⟩ := exists_least k
  obtain ⟨D, s⟩ := exists_smallest h.failure
  obtain ⟨t, ht⟩ := RigidFifteen.exists_root
  have cH := (Finset.card_le_card hH).trans hX
  have cD := Finset.card_lt_card (h.proper s)
  have ext := extends_ H D h s
  have := s.minimal
  by_cases c15 : D.card ≤ 15
  · rcases small_cases I.enumeration ht this c15 with ⟨U, rfl⟩ | e
    · exact absurd (I.small.1 U H ext) (by omega)
    · exact absurd (I.small.2 t ht D H e ext) (by omega)
  · by_cases c18 : D.card ≤ 18
    · exact absurd (I.large D H this (by omega) c18 ext) (by omega)
    · exact nineteen I.nineteen h (by omega) s (by omega)

theorem main_shared (I : Inputs) : TwentyShared := twenty_shared (twenty I)
theorem main_twenty_one (I : Inputs) : TwentyOne := twenty_one (twenty I)

end CommonVertex
