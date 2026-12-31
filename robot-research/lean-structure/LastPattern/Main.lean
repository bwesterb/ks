import LastPattern.Quadrants
import TwoMoreLines.Main
import AngleTables.Main
import AtMost36.Main
import CentreDegrees.Main

/-!
# The theorems of 056j

* `noPathAndPoint (H : EightBound) (L : LastSearch) : NoPathAndPoint`, `noLineFour`: line 4 of `flat11.txt` is impossible;
* `reduction (H : EightBound)`: without the search: such a system has a position of one of the twenty forms with all conditions;
* `four_lines`: with `ContactBound 9 30` (057i) for lines 3 and 5: the lines that remain are 1, 2, 6 and 7;
* `two_lines`: with the finite statement of 026g for line 7 and the bound of 031g for line 6: only lines 1 and 2 remain;
* `triangle_of_centres`: the same in terms of the graph of the centres: some three centres are joined pairwise.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace LastPattern

open EndPrices
open TwoMoreLines
open ThreeLoose (numExtra)

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

/-! ### 1. The names -/

theorem path3_adj (i j : Fin 4) : path3.Adj i j ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
  unfold path3
  rw [SimpleGraph.fromEdgeSet_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff']
  revert i j; decide

/-- The names of line 4. -/
theorem named {c : Fin 4 → V} (L : Labelled x path3 c) : ∃ c' e, Named x (c 0) (c 1) c' (c 2) e (c 3) := by
  have apart : ∀ i j, i ≠ j → ¬path3.Adj i j → ∀ t ∈ bases 𝔾, c i ∈ t → c j ∉ t := fun i j h h' t ht hi hj =>
    h' ((L.joined i j).2 ⟨h, t, ht, hi, hj⟩)
  have adj := path3_adj
  have n02 := apart 0 2 (by decide) (by rw [adj]; decide)
  have n30 := apart 3 0 (by decide) (by rw [adj]; decide)
  have n31 := apart 3 1 (by decide) (by rw [adj]; decide)
  have n32 := apart 3 2 (by decide) (by rw [adj]; decide)
  obtain ⟨-, B, hB, B0, B1⟩ := (L.joined 0 1).1 (by rw [adj]; decide)
  obtain ⟨-, D, hD, D1, D2⟩ := (L.joined 1 2).1 (by rw [adj]; decide)
  have third : ∀ {t : Finset V} {i j : Fin 4}, i ≠ j → t ∈ bases 𝔾 → c i ∈ t → c j ∈ t → ∃ z, t = {c i, c j, z} ∧ z ≠ c i ∧ z ≠ c j := by
    intro t i j hij ht hi hj
    obtain ⟨p, q, ap, aq, pq, rfl⟩ := tri_mem (mem_bases.1 ht) hi
    have hj' : c j = p ∨ c j = q := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      exact hj.resolve_left fun h => hij (L.inj h).symm
    rcases hj' with rfl | rfl
    · exact ⟨q, rfl, aq.ne', pq.ne'⟩
    · exact ⟨p, by rw [Finset.pair_comm], ap.ne', pq.ne⟩
  obtain ⟨c', rfl, c0, c1⟩ := third (by decide) hB B0 B1
  obtain ⟨e, rfl, e1, e2⟩ := third (by decide) hD D1 D2
  have four : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  refine ⟨c', e, hB, hD, fun u => ?_, fun t ht h => n02 t ht h, fun t ht h => ⟨n30 t ht h, n31 t ht h, n32 t ht h⟩, fun h => ?_, fun h => ?_⟩
  · rw [L.shared]
    constructor
    · rintro ⟨i, rfl⟩
      rcases four i with rfl | rfl | rfl | rfl <;> simp
    · rintro (h | h | h | h)
      exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, h.symm⟩, ⟨3, h.symm⟩]
  · obtain ⟨i, rfl⟩ := (L.shared _).1 h
    rcases four i with rfl | rfl | rfl | rfl
    exacts [c0 rfl, c1 rfl, n02 _ hB (by simp) (by simp), n30 _ hB (by simp) (by simp)]
  · obtain ⟨i, rfl⟩ := (L.shared _).1 h
    rcases four i with rfl | rfl | rfl | rfl
    exacts [n02 _ hD (by simp) (by simp), e1 rfl, e2 rfl, n31 _ hD (by simp) (by simp)]

/-! ### 2. The conditions of the program are necessary -/

theorem forms_sides : ∀ F ∈ forms, ∀ i, (sides (fun k => F.2.getD k ∅) i).card ≤ 3 := by decide +kernel

/-- **Every condition of the search holds.** -/
theorem Position.conditions {j : Fin 3} {w : Fin 8 → Finset (Fin 4)} {f : Fin 3 → E} {A : Fin 3 → V} {p q e : V} {n : Fin 8 → V}
    {u : Fin 8 → Fin 4 → V} (P : Position x j w f A p q e n u) (S : Covered11 x) (hm : 2 ≤ mm 𝔾 (n 1))
    (h3 : ∀ i, (sides w i).card ≤ 3) : Conditions x w p q e n u where
  near k h2 h0 := P.near S hm k h2 h0
  near_pair r hr := P.near_pair S r hr
  few i k hk h0 := P.few S i k hk h0
  quadrant i _ _ t c := (P.quadrant_count S i t (h3 i)).1 c
  quadrant_one i _ _ t c c' h h' := (P.quadrant_count S i t (h3 i)).2 c c' h h'
  row i Z h1 _ h2 := P.row S i Z h1 h2

/-- **The reduction, without the search**: sections 1 to 4 of 056j. -/
theorem reduction (H : EightBound) (S : Covered11 x) (φ : centreGraph x ≃g path3) :
    ∃ F ∈ forms, ∃ (f : Fin 3 → E) (a : Fin 3 → V) (p q e : V) (n : Fin 8 → V) (u : Fin 8 → Fin 4 → V),
      Position x F.1 (fun k => F.2.getD k ∅) f a p q e n u ∧ Conditions x (fun k => F.2.getD k ∅) p q e n u := by
  obtain ⟨c', e, N⟩ := named (labelled_of_iso φ)
  obtain ⟨a, c, d, e, N, h1, h2, h3⟩ := N.exists_frame S H
  obtain ⟨F, hF, f, A, p, q, e', n, u, P, hn⟩ := N.exists_position S h1 h3
  exact ⟨F, hF, f, A, p, q, e', n, u, P, P.conditions S (by rw [hn]; exact h2) (forms_sides F hF)⟩

/-! ### 3. The theorem -/

/-- **056j**: the graph of the centres is not a path of three centres and an isolated centre. -/
theorem noPathAndPoint (H : EightBound) (L : LastSearch) : NoPathAndPoint := fun x S => ⟨fun φ => by
  obtain ⟨F, hF, f, a, p, q, e, n, u, P, C⟩ := reduction H S φ
  exact L F hF x f a p q e n u P C⟩

theorem iso_of {H : SimpleGraph (Fin 4)} {c : Fin 4 → V} (L : Labelled x H c) : Nonempty (centreGraph x ≃g H) := by
  have hs : ∀ i, IsShared 𝔾 (c i) := fun i => (L.shared _).2 ⟨i, rfl⟩
  let g : Fin 4 → {v : V // IsShared 𝔾 v} := fun i => ⟨c i, hs i⟩
  have hg : Function.Bijective g := ⟨fun i j h => L.inj (congrArg Subtype.val h), fun ⟨v, hv⟩ => by
    obtain ⟨i, hi⟩ := (L.shared v).1 hv; exact ⟨i, Subtype.ext hi⟩⟩
  refine ⟨RelIso.symm ⟨Equiv.ofBijective g hg, fun {i j} => ?_⟩⟩
  rw [L.joined]
  show (g i ≠ g j ∧ _) ↔ _
  rw [hg.1.ne_iff]; rfl

/-- **Line 4**: its centres `1, 0, 3` form a path, `9` is isolated. -/
theorem labelled_line4 (h : IsKS x) (h29 : Fintype.card V = 29)
    (hc : FlatFits.IsCopyOf (bases 𝔾) 29 (EndpointCaps.lines.getD 3 [])) : Covered11 x ∧ ∃ c, Labelled x path3 c := by
  have key := fun e he => labelled_of_copy (D := FlatFits.triples 29 (EndpointCaps.lines.getD 3 [])) (e := e) (H := path3) h h29
    (by decide +kernel) he ![1, 0, 3, 9] (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun i j => by rw [path3_adj]; revert i j; decide +kernel)
  obtain ⟨_, e, he⟩ := hc
  exact ⟨(key e he).1, _, (key e he).2⟩

/-- **The same for the incidence list of line 4.** -/
theorem noLineFour (H : EightBound) (L : LastSearch) : NoLineFour := fun x h h29 hc => by
  obtain ⟨S, c, hl⟩ := labelled_line4 h h29 hc
  exact (noPathAndPoint H L x S).false (iso_of hl).some

/-! ### 4. What remains of the seven lines -/

/-- **Lines 1, 2, 6, 7 remain** (numbers from 0: `0, 1, 5, 6`): 056h, 056i and 056j together. -/
theorem four_lines (H9 : ContactBound 9 30) (H8 : EightBound) (L : LastSearch) (S : Covered11 x) (h29 : Fintype.card V = 29) :
    ∃ i ∈ ({0, 1, 5, 6} : Finset ℕ), FlatFits.IsCopyOf (bases 𝔾) 29 (EndpointCaps.lines.getD i []) := by
  obtain ⟨i, hi, hc⟩ := five_lines H9 x S h29
  have h4 := noLineFour H8 L x S.ks h29
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  exacts [⟨0, by decide, hc⟩, ⟨1, by decide, hc⟩, absurd hc h4, ⟨5, by decide, hc⟩, ⟨6, by decide, hc⟩]

/-- One edge and two points. -/
def oneEdge : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1)}

theorem oneEdge_adj (i j : Fin 4) : oneEdge.Adj i j ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
  unfold oneEdge
  rw [SimpleGraph.fromEdgeSet_adj]
  simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff']
  revert i j; decide

/-- **Line 6**: its centres `0, 1` are joined, `5` and `10` are isolated. -/
theorem labelled_line6 (h : IsKS x) (h29 : Fintype.card V = 29)
    (hc : FlatFits.IsCopyOf (bases 𝔾) 29 (EndpointCaps.lines.getD 5 [])) : Covered11 x ∧ ∃ c, Labelled x oneEdge c := by
  have key := fun e he => labelled_of_copy (D := FlatFits.triples 29 (EndpointCaps.lines.getD 5 [])) (e := e) (H := oneEdge) h h29
    (by decide +kernel) he ![0, 1, 5, 10] (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun i j => by rw [oneEdge_adj]; revert i j; decide +kernel)
  obtain ⟨_, e, he⟩ := hc
  exact ⟨(key e he).1, _, (key e he).2⟩

/-- **At least 36 extra pairs on line 6** (042c; no hypothesis). -/
theorem line_six_ge (h : IsKS x) (h29 : Fintype.card V = 29)
    (hc : FlatFits.IsCopyOf (bases 𝔾) 29 (EndpointCaps.lines.getD 5 [])) : 36 ≤ numExtra 𝔾 := by
  obtain ⟨S, c, L⟩ := labelled_line6 h h29 hc
  refine AngleTables.line_six x ⟨h, S.flat, S.eleven, fun v hv => ?_, ?_⟩ h29
  · obtain ⟨i, rfl⟩ := (L.shared v).1 hv
    refine Finset.card_le_one.2 fun p hp q hq => ?_
    have key : ∀ p ∈ ({u ∈ mates 𝔾 (c i) | IsShared 𝔾 u} : Finset V), ∃ j, oneEdge.Adj i j ∧ c j = p := fun p hp => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      obtain ⟨j, rfl⟩ := (L.shared p).1 h2
      obtain ⟨ne, t, ht, h3, h4⟩ := Named.mate_base h1
      exact ⟨j, (L.joined i j).2 ⟨fun h => ne (by rw [h]), t, ht, h3, h4⟩, rfl⟩
    obtain ⟨j, h1, rfl⟩ := key p hp
    obtain ⟨k, h2, rfl⟩ := key q hq
    rw [oneEdge_adj] at h1 h2
    have : ∀ i j k : Fin 4, ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) → ((i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 0)) → j = k := by decide
    rw [this i j k h1 h2]
  · obtain ⟨_, e, he⟩ := hc
    rw [EndpointCaps.numWith_copy he, EndpointCaps.count_lines 5 (by norm_num) 2 (by norm_num)]; decide

/-- The system renamed to `0, …, 28`. -/
theorem rename (h : IsKS x) (h29 : Fintype.card V = 29) {i : ℕ} (hc : FlatFits.IsCopyOf (bases 𝔾) 29 (EndpointCaps.lines.getD i [])) :
    ∃ y : Fin 29 → E, IsKS y ∧ bases (orthGraph y) = FlatFits.triples 29 (EndpointCaps.lines.getD i []) ∧ numExtra (orthGraph y) = numExtra 𝔾 := by
  obtain ⟨_, e, he⟩ := hc
  have e29 : Fintype.card (Fin 29) = Fintype.card V := by rw [h29, Fintype.card_fin]
  let e' : Fin 29 ≃ V := Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).2 ⟨e.injective, e29⟩)
  have he' : bases 𝔾 = (FlatFits.triples 29 (EndpointCaps.lines.getD i [])).map (Finset.mapEmbedding e'.toEmbedding).toEmbedding := he
  exact ⟨x ∘ e', AtMost36.isKS_comp h e', AtMost36.bases_comp e' he', AtMost36.numExtra_comp e'⟩

/-- **The bound of 031g for line 6**: at most 35 extra pairs.  Proved there with a search; in this library a hypothesis. -/
def LineSixAtMost35 : Prop :=
  ∀ y : Fin 29 → E, IsKS y → bases (orthGraph y) = FlatFits.triples 29 (EndpointCaps.lines.getD 5 []) → numExtra (orthGraph y) ≤ 35

/-- It follows from the finite checks of `AtMost36` for line 6 at 36, 37, 38.  (031g has at 36 a further restriction of the list, so the
check at 36 is more than its program did.) -/
theorem lineSixAtMost35_of (h36 : AtMost36.FiniteCheck 5 36) (h37 : AtMost36.FiniteCheck 5 37) (h38 : AtMost36.FiniteCheck 5 38) :
    LineSixAtMost35 := fun y h hb => by
  have h11 : (bases (orthGraph y)).card = 11 := by rw [hb]; exact AtMost36.line_card 5 (by norm_num)
  have hf : Flat (orthGraph y) := (labelled_line6 h (by simp) ⟨inferInstance, Function.Embedding.refl _, by
    rw [hb]; ext t; simp [Finset.mapEmbedding_apply]⟩).1.flat
  have h0 := (AtMost36.atMost38 y h (by simp) h11 hf).1
  have a1 := AtMost36.excluded h36 h hf h11 hb
  have a2 := AtMost36.excluded h37 h hf h11 hb
  have a3 := AtMost36.excluded h38 h hf h11 hb
  omega

/-- **Only lines 1 and 2 remain** (056g), under five named hypotheses: two on contacts (057i, 057k), the search of 056j, the bound of 031g for
line 6, the finite statement of 026g for line 7. -/
theorem two_lines (H9 : ContactBound 9 30) (H8 : EightBound) (L : LastSearch) (H6 : LineSixAtMost35)
    (H7 : NoFourTies.FiniteCheckOn CentreDegrees.ProgramRows) (S : Covered11 x) (h29 : Fintype.card V = 29) :
    ∃ i ∈ ({0, 1} : Finset ℕ), FlatFits.IsCopyOf (bases 𝔾) 29 (EndpointCaps.lines.getD i []) := by
  obtain ⟨i, hi, hc⟩ := four_lines H9 H8 L S h29
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact ⟨0, by decide, hc⟩
  · exact ⟨1, by decide, hc⟩
  · obtain ⟨y, hy, hb, hE⟩ := rename S.ks h29 hc
    have := line_six_ge S.ks h29 hc
    have := H6 y hy hb
    omega
  · obtain ⟨y, hy, hb, -⟩ := rename S.ks h29 hc
    obtain ⟨c, h1, h2⟩ := CentreDegrees.alwaysColouring H7 y hy.isRays _ _ (AtMost36.seven_pieces hy.isRays hb)
    exact ((BowTies.isKS_iff.1 hy).2 ⟨c, fun _ _ => trivial, h1, fun T hT _ => h2 T hT⟩).elim

theorem lines_shared : ∀ i, i = 0 ∨ i = 1 → ∀ a : Fin 29, a = 0 ∨ a = 1 ∨ a = 2 → ∃ s ∈ FlatFits.triples 29 (EndpointCaps.lines.getD i []),
    ∃ t ∈ FlatFits.triples 29 (EndpointCaps.lines.getD i []), s ≠ t ∧ a ∈ s ∧ a ∈ t := by
  rintro i (rfl | rfl) <;> decide +kernel

theorem lines_base : ∀ i, i = 0 ∨ i = 1 → ({0, 1, 2} : Finset (Fin 29)) ∈ FlatFits.triples 29 (EndpointCaps.lines.getD i []) := by
  rintro i (rfl | rfl) <;> decide +kernel

theorem three_ne : (0 : Fin 29) ≠ 1 ∧ (0 : Fin 29) ≠ 2 ∧ (1 : Fin 29) ≠ 2 := by decide

/-- **The same for the graph of the centres**: with the five hypotheses some three centres are joined pairwise. -/
theorem triangle_of_centres (H9 : ContactBound 9 30) (H8 : EightBound) (L : LastSearch) (H6 : LineSixAtMost35)
    (H7 : NoFourTies.FiniteCheckOn CentreDegrees.ProgramRows) (S : Covered11 x) (h29 : Fintype.card V = 29) :
    ∃ u v w, (centreGraph x).Adj u v ∧ (centreGraph x).Adj u w ∧ (centreGraph x).Adj v w := by
  obtain ⟨i, hi, _, e, he⟩ := two_lines H9 H8 L H6 H7 S h29
  have hi : i = 0 ∨ i = 1 := by simpa using hi
  -- in both lines the base `0, 1, 2` consists of three centres
  have mem : ∀ t ∈ FlatFits.triples 29 (EndpointCaps.lines.getD i []), t.map e ∈ bases 𝔾 := fun t ht => by
    rw [he]; exact Finset.mem_map.2 ⟨t, ht, rfl⟩
  have sh : ∀ a : Fin 29, a = 0 ∨ a = 1 ∨ a = 2 → IsShared 𝔾 (e a) := fun a ha => by
    obtain ⟨s, hs, t, ht, hst, as, at'⟩ := lines_shared i hi a ha
    exact Finset.one_lt_card.2 ⟨s.map e, mem_basesAt.2 ⟨mem s hs, Finset.mem_map_of_mem e as⟩, t.map e,
      mem_basesAt.2 ⟨mem t ht, Finset.mem_map_of_mem e at'⟩, fun h => hst (Finset.map_injective e h)⟩
  have hB := lines_base i hi
  have adj : ∀ (a b : Fin 29) (ha : a = 0 ∨ a = 1 ∨ a = 2) (hb : b = 0 ∨ b = 1 ∨ b = 2), a ≠ b →
      (centreGraph x).Adj ⟨e a, sh a ha⟩ ⟨e b, sh b hb⟩ := fun a b ha hb hab =>
    ⟨fun h => hab (e.injective (congrArg Subtype.val h)), _, mem _ hB, Finset.mem_map_of_mem e (by simpa using ha), Finset.mem_map_of_mem e (by simpa using hb)⟩
  exact ⟨_, _, _, adj 0 1 (Or.inl rfl) (Or.inr (Or.inl rfl)) three_ne.1, adj 0 2 (Or.inl rfl) (Or.inr (Or.inr rfl)) three_ne.2.1,
    adj 1 2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) three_ne.2.2⟩

end LastPattern
