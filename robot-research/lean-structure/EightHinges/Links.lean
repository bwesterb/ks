import EightHinges.Bridge
import EightHinges.Gadget
import EightHinges.Count

/-! # Section 1 of 079b: a block with two hinges; the traces of the blocks -/

open Matrix Hinges
open scoped InnerProductSpace
open TriangleRules BowTies OneCut SmallCuts

namespace EightHinges

variable {V : Type} [Fintype V] {y : V → E} {L : Subfield ℝ} {x : V → Fin 3 → L} {D : Derivation ℤ L L} {A : Fin 3 → L} {a b : V}

/-- **The three hypotheses of this file**: critical, at most 31 rays, and the two named inputs. -/
structure Setting (y : V → E) (L : Subfield ℝ) (x : V → Fin 3 → L) (D : Derivation ℤ L L) : Prop where
  crit : RayCritical y
  small : Fintype.card V ≤ 31
  h20 : ThreeLoose.ZeroNeeds 20
  h24 : ForcedOne.OneNeeds 24
  pos : Position y L x D

theorem Setting.rays (S : Setting y L x D) : IsRays y := S.crit.ks.isRays
theorem Setting.unit (S : Setting y L x D) : UnitRays x := unitRays S.pos.coord S.pos.unit
theorem Setting.moving (S : Setting y L x D) : Moving x D := EightHinges.moving S.crit S.h20 S.h24 S.small S.pos
theorem Setting.adj (S : Setting y L x D) {u w : V} : (perp x).Adj u w ↔ Orth y u w := perp_adj S.rays S.pos.coord

/-- **A ray of a block that is no hinge has all its neighbours in the block.** -/
theorem nbr_in_block (S : Setting y L x D) {u w : V} (hu : u ∈ Block x D A) (nh : ¬Hinge x D u) (o : Orth y u w) : w ∈ Block x D A := by
  obtain ⟨u', h', e⟩ := hu
  rw [hinge_iff S.unit S.moving.distinct] at nh
  push Not at nh
  have k := S.adj.2 o
  exact ⟨u, k.symm, by rw [← vel_symm S.unit k, nh w u' k h', e]⟩

/-- **Section 1.**  A block with exactly two hinges `a`, `b` is the right angle `a b`, or the gadget of Clifton with marks `a`, `b`, or there are exactly
eight hinges in all. -/
theorem two_block (S : Setting y L x D) (ab : a ≠ b) (tr : ∀ w, w ∈ Block x D A ∧ Hinge x D w ↔ w = a ∨ w = b) :
    Block x D A = {a, b} ∧ Orth y a b ∨ IsClifton y (Block x D A) a b ∨ {v | Hinge x D v}.ncard = 8 := by
  classical
  have hr := S.rays
  have hm := S.moving
  have ha := (tr a).2 (Or.inl rfl)
  have hb := (tr b).2 (Or.inr rfl)
  by_cases k : ∀ w ∈ Block x D A, w = a ∨ w = b
  · left
    have e : Block x D A = {a, b} := Set.ext fun w => ⟨k w, by rintro (rfl | rfl); exacts [ha.1, hb.1]⟩
    refine ⟨e, ?_⟩
    obtain ⟨w, hw, e'⟩ := ha.1
    have : w ∈ Block x D A := ⟨a, hw.symm, by rw [← vel_symm S.unit hw, e']⟩
    rcases k w this with rfl | rfl
    · exact (hw.1 rfl).elim
    · exact S.adj.1 hw
  right
  push Not at k
  obtain ⟨c, hc, ca, cb⟩ := k
  set T : Set V := Block x D A \ {a, b} with hT
  have eT : T ∪ {a, b} = Block x D A := by
    rw [hT, Set.sdiff_union_self]
    exact Set.union_eq_left.2 (by rintro w (rfl | rfl); exacts [ha.1, hb.1])
  have nh : ∀ w ∈ T, ¬Hinge x D w := fun w hw h => hw.2 ((tr w).1 ⟨hw.1, h⟩)
  obtain ⟨g, hg, ga, gb, -⟩ := four_theorem x D hm a b b
  have gA : g ∉ Block x D A := fun h => ((tr g).1 ⟨h, hg⟩).elim ga gb
  have sides : Sides2 y a b (T ∪ {a, b}) Tᶜ := by
    refine sides2_of ab (fun h => h.2 (Or.inl rfl)) (fun h => h.2 (Or.inr rfl)) ⟨c, hc, by rintro (h | h); exacts [ca h, cb h]⟩
      ⟨g, fun h => gA h.1, ga, gb⟩ fun u hu w hw wa wb o => hw ⟨nbr_in_block S hu.1 (nh u hu) o, by rintro (h | h); exacts [wa h, wb h]⟩
  obtain ⟨-, npq, -, -, all⟩ := ForcedOne24.two_vertex_cut S.crit S.h20 S.h24 S.small ab sides.not_connected
  rw [eT] at sides
  rcases all _ _ sides with t | t
  · -- `A` is the large side
    right
    obtain ⟨f, ⟨inj, ran, o⟩, f0, f1⟩ := t.clifton
    have adj : ∀ i j, joined clifton i j → (perp x).Adj (f i) (f j) := fun i j h => S.adj.2 ((o i j).2 h)
    have out : ∀ i, i ≠ 0 → i ≠ 1 → f i ∉ Block x D A := fun i i0 i1 h => by
      have h1 : f i ∈ Tᶜ := ran ▸ ⟨i, rfl⟩
      refine h1 ⟨h, ?_⟩
      rintro (e | e)
      · exact i0 (inj (e.trans f0.symm))
      · exact i1 (inj (e.trans f1.symm))
    have sm : Small x D A (f 0) (f 1) (f 2) (f 7) (f 5) (f 3) (f 6) (f 4) := by
      refine ⟨f0 ▸ ha.1, f1 ▸ hb.1, ?_, adj _ _ (by decide), adj _ _ (by decide), adj _ _ (by decide), adj _ _ (by decide), adj _ _ (by decide),
        adj _ _ (by decide), adj _ _ (by decide), adj _ _ (by decide), adj _ _ (by decide), adj _ _ (by decide), adj _ _ (by decide), ?_⟩
      · rintro s (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact out _ (by decide) (by decide)
      · rw [f0, f1]; exact fun h => npq ((orth_iff S.pos.coord).1 h)
    obtain ⟨h2, h7, h5, h3, h6, h4⟩ := sm.all S.unit hm.distinct
    have : {v | Hinge x D v} = Tᶜ := by
      ext w
      constructor
      · exact fun h h' => nh w h' h
      · intro h
        rw [ran] at h
        obtain ⟨i, rfl⟩ := h
        fin_cases i
        exacts [f0 ▸ ha.2, f1 ▸ hb.2, h2, h3, h4, h5, h6, h7]
    rw [this, t.cardB]
  · exact Or.inl t.clifton

/-- A mark of the gadget of Clifton is in no base of the gadget. -/
theorem clifton_no_base {B : Set V} (h : IsClifton y B a b) {T : Fin 3 → V} (hT : BowTies.IsBase y T) (hB : ∀ i, T i ∈ B) :
    T 0 ≠ a ∧ T 0 ≠ b := by
  obtain ⟨f, ⟨inj, ran, o⟩, rfl, rfl⟩ := h
  rw [ran] at hB
  choose i hi using hB
  have j01 := (o (i 0) (i 1)).1 (by rw [hi, hi]; exact hT 0 1 (by decide))
  have j02 := (o (i 0) (i 2)).1 (by rw [hi, hi]; exact hT 0 2 (by decide))
  have j12 := (o (i 1) (i 2)).1 (by rw [hi, hi]; exact hT 1 2 (by decide))
  have k0 : ∀ j k : Fin 8, joined clifton 0 j → joined clifton 0 k → ¬joined clifton j k := by decide +kernel
  have k1 : ∀ j k : Fin 8, joined clifton 1 j → joined clifton 1 k → ¬joined clifton j k := by decide +kernel
  constructor
  · intro e
    rw [← hi 0] at e
    rw [inj e] at j01 j02
    exact k0 _ _ j01 j02 j12
  · intro e
    rw [← hi 0] at e
    rw [inj e] at j01 j02
    exact k1 _ _ j01 j02 j12

/-! ### The family of the traces -/

open Classical in
/-- The hinges, as a finite set. -/
noncomputable def hinges (x : V → Fin 3 → L) (D : Derivation ℤ L L) : Finset V := Finset.univ.filter (Hinge x D)

open Classical in
/-- The trace of the block of `A` on the hinges. -/
noncomputable def trace (x : V → Fin 3 → L) (D : Derivation ℤ L L) (A : Fin 3 → L) : Finset V :=
  Finset.univ.filter fun v => v ∈ Block x D A ∧ Hinge x D v

open Classical in
/-- The traces of all blocks. -/
noncomputable def traces (x : V → Fin 3 → L) (D : Derivation ℤ L L) : Finset (Finset V) :=
  (Finset.univ.filter fun e : V × V => (perp x).Adj e.1 e.2).image fun e => trace x D (vel x D e.1 e.2)

omit [Fintype V] in
theorem mem_block_iff : (Block x D A).Nonempty ↔ ∃ u w, (perp x).Adj u w ∧ vel x D u w = A := Iff.rfl

theorem mem_hinges {v : V} : v ∈ hinges x D ↔ Hinge x D v := by classical simp [hinges]
theorem mem_trace {v : V} : v ∈ trace x D A ↔ v ∈ Block x D A ∧ Hinge x D v := by classical simp [trace]
theorem mem_traces {s : Finset V} : s ∈ traces x D ↔ ∃ A, (Block x D A).Nonempty ∧ trace x D A = s := by
  classical
  simp only [traces, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨u, w, h, rfl⟩; exact ⟨_, ⟨u, w, h, rfl⟩, rfl⟩
  · rintro ⟨A, ⟨u, w, h, rfl⟩, rfl⟩; exact ⟨u, w, h, rfl⟩

theorem ncard_hinges : {v | Hinge x D v}.ncard = (hinges x D).card := by
  rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [mem_hinges]

theorem two_le_trace (S : Setting y L x D) (hA : (Block x D A).Nonempty) : 2 ≤ (trace x D A).card := by
  obtain ⟨u, hu, w, hw, ne, h1, h2⟩ := two_hinges S.moving hA
  exact Finset.one_lt_card.2 ⟨u, mem_trace.2 ⟨hu, h1⟩, w, mem_trace.2 ⟨hw, h2⟩, ne⟩

/-- **The counting hypotheses of section 2 hold, unless there are exactly eight hinges.** -/
theorem family [DecidableEq V] (S : Setting y L x D) (h8 : {v | Hinge x D v}.ncard ≠ 8) : Family (hinges x D) (traces x D) := by
  have hu := S.unit
  have hd := S.moving.distinct
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs v hv
    obtain ⟨A, -, rfl⟩ := mem_traces.1 hs
    exact mem_hinges.2 (mem_trace.1 hv).2
  · intro s hs
    obtain ⟨A, hA, rfl⟩ := mem_traces.1 hs
    exact two_le_trace S hA
  · intro s hs t ht st u us ut w ws wt
    obtain ⟨A, -, rfl⟩ := mem_traces.1 hs
    obtain ⟨B, -, rfl⟩ := mem_traces.1 ht
    by_contra ne
    exact st (by rw [block_inter hu hd (mem_trace.1 us).1 (mem_trace.1 ut).1 (mem_trace.1 ws).1 (mem_trace.1 wt).1 ne])
  · intro r hr s hs t ht rs st rt u v w ur us vs vt wt wr
    obtain ⟨A, -, rfl⟩ := mem_traces.1 hr
    obtain ⟨B, -, rfl⟩ := mem_traces.1 hs
    obtain ⟨C, -, rfl⟩ := mem_traces.1 ht
    by_contra k
    push Not at k
    exact no_triangle_theorem x D hu hd A B C (fun e => rs (by rw [e])) (fun e => st (by rw [e])) (fun e => rt (by rw [e])) u v w k.1 k.2.1 k.2.2
      ⟨(mem_trace.1 ur).1, (mem_trace.1 us).1⟩ ⟨(mem_trace.1 vs).1, (mem_trace.1 vt).1⟩ ⟨(mem_trace.1 wt).1, (mem_trace.1 wr).1⟩
  · intro u hh s hs
    have hh := mem_hinges.1 hh
    obtain ⟨A, hA, rfl⟩ := mem_traces.1 hs
    obtain ⟨P, Q, PQ, h1, h2⟩ := hinge_blocks hu hd hh
    have pick : ∀ {R}, R ≠ A → u ∈ Block x D R → ∃ t ∈ traces x D, t ≠ trace x D A ∧ u ∈ t := by
      intro R RA hR
      refine ⟨_, mem_traces.2 ⟨R, ⟨u, hR⟩, rfl⟩, fun e => RA ?_, mem_trace.2 ⟨hR, hh⟩⟩
      obtain ⟨p, hp, q, hq, pq⟩ := Finset.one_lt_card.1 (two_le_trace S ⟨u, hR⟩)
      exact block_inter hu hd (mem_trace.1 hp).1 (mem_trace.1 (e ▸ hp)).1 (mem_trace.1 hq).1 (mem_trace.1 (e ▸ hq)).1 pq
    by_cases e : P = A
    · exact pick (fun e' => PQ (e.trans e'.symm)) h2
    · exact pick e h1
  · intro u hh
    have hh := mem_hinges.1 hh
    obtain ⟨T, hT, rfl⟩ := in_base S.crit u
    have hB := base_block (D := D) S.rays hu S.pos.coord hT
    set A := vel x D (T 0) (T 1)
    refine ⟨_, mem_traces.2 ⟨A, ⟨_, hB 0⟩, rfl⟩, ?_, mem_trace.2 ⟨hB 0, hh⟩⟩
    by_contra k
    have two := two_le_trace S ⟨_, hB 0⟩
    obtain ⟨a, b, ab, e⟩ := Finset.card_eq_two.1 (show (trace x D A).card = 2 by omega)
    have tr : ∀ w, w ∈ Block x D A ∧ Hinge x D w ↔ w = a ∨ w = b := fun w => by rw [← mem_trace, e]; simp
    have T0 := (tr _).1 ⟨hB 0, hh⟩
    rcases two_block S ab tr with ⟨eB, -⟩ | c | h
    · have n01 := S.rays.ne_of_orth (hT 0 1 (by decide))
      have n02 := S.rays.ne_of_orth (hT 0 2 (by decide))
      have n12 := S.rays.ne_of_orth (hT 1 2 (by decide))
      rw [eB] at hB
      rcases hB 0 with h0 | h0 <;> rcases hB 1 with h1 | h1 <;> rcases hB 2 with h2 | h2 <;>
        first | exact n01 (h0.trans h1.symm) | exact n02 (h0.trans h2.symm) | exact n12 (h1.trans h2.symm)
    · have := clifton_no_base c hT hB
      exact T0.elim this.1 this.2
    · exact h8 h

end EightHinges
