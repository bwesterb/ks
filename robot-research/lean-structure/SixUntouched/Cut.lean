import SixUntouched.Normalise
import TwoThreefold.Graph

/-! # Leaving out sides at the horizontals without a partner (057zg, section 2)

Only graphs.  `G` has no ring of four edges, every vertex is in a base, `X` cannot be zero, and a single horizontal has at most one anchor
(a neighbour in an untouched base).  Any number of vertices. -/

open TriangleRules hiding cross
open Classical

namespace SixUntouched

open TwoThreefold (bases mul load free NoSquare mem_bases triangle mem_free third close base_eq Together)

section subgraph
variable {V : Type} [Fintype V] {G : SimpleGraph V} {P : V → Prop}

/-- The bases inside the part `P`. -/
noncomputable def inside (G : SimpleGraph V) (P : V → Prop) : Finset (Finset V) := {t ∈ bases G | ∀ v ∈ t, P v}

/-- The graph on the part `P`. -/
abbrev sub (G : SimpleGraph V) (P : V → Prop) : SimpleGraph {v // P v} := G.comap Subtype.val

/-- A set of the part as a set of the whole. -/
abbrev lift (t : Finset {v // P v}) : Finset V := t.map (Function.Embedding.subtype P)

omit [Fintype V] in
theorem mem_lift {t : Finset {v // P v}} {v : V} : v ∈ lift t ↔ ∃ h : P v, (⟨v, h⟩ : {v // P v}) ∈ t := by simp [lift]

omit [Fintype V] in
theorem forall_lift {t : Finset {v // P v}} {Q : V → Prop} : (∀ v ∈ lift t, Q v) ↔ ∀ v ∈ t, Q v.1 := by
  simp only [mem_lift]
  exact ⟨fun h v hv => h v.1 ⟨v.2, hv⟩, fun h v ⟨h1, h2⟩ => h _ h2⟩

theorem lift_bases {t : Finset {v // P v}} : t ∈ bases (sub G P) ↔ lift t ∈ bases G := by
  rw [mem_bases, mem_bases, Finset.card_map]
  refine and_congr_left' ?_
  rw [forall_lift]
  refine forall_congr' fun v => forall_congr' fun _ => ?_
  rw [forall_lift (Q := fun w => v.1 ≠ w → G.Adj v.1 w)]
  exact forall_congr' fun w => forall_congr' fun _ => by simp [Subtype.ext_iff]

omit [Fintype V] in
theorem exists_lift {t : Finset V} (h : ∀ v ∈ t, P v) : ∃ s : Finset {v // P v}, lift s = t :=
  ⟨t.subtype P, Finset.subtype_map_of_mem h⟩

/-- Counting bases of the part. -/
theorem count_lift (Q : Finset V → Prop) [DecidablePred Q] [DecidablePred fun t : Finset {v // P v} => Q (lift t)] : {t ∈ bases (sub G P) | Q (lift t)}.card = {t ∈ inside G P | Q t}.card := by
  rw [← Finset.card_map (Finset.mapEmbedding (Function.Embedding.subtype P)).toEmbedding]
  congr 1
  ext t
  simp only [Finset.mem_map, Finset.mem_filter, inside]
  constructor
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨lift_bases.1 h1, forall_lift.2 fun v _ => v.2⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨s, rfl⟩ := exists_lift h2
    exact ⟨s, ⟨lift_bases.2 h1, h3⟩, rfl⟩

theorem card_inside : (bases (sub G P)).card = (inside G P).card := by
  have := count_lift (G := G) (P := P) fun _ => True
  simpa using this

theorem mul_def {W : Type} [Fintype W] (H : SimpleGraph W) (v : W) [DecidablePred fun t : Finset W => v ∈ t] : mul H v = {t ∈ bases H | v ∈ t}.card := by
  unfold TwoThreefold.mul SixResidual.times; congr

theorem mul_lift (v : {v // P v}) : mul (sub G P) v = {t ∈ inside G P | v.1 ∈ t}.card := by
  rw [← count_lift, mul_def]
  refine congrArg Finset.card (Finset.filter_congr fun t _ => ?_)
  rw [mem_lift]; exact ⟨fun h => ⟨v.2, h⟩, fun ⟨_, h⟩ => h⟩

theorem free_lift (v : {v // P v}) {t : Finset {v // P v}} : t ∈ free (sub G P) v ↔ lift t ∈ free G v := by
  rw [mem_free, mem_free, lift_bases, forall_lift]; rfl

theorem free_card (v : {v // P v}) (h : ∀ t ∈ free G v, ∀ u ∈ t, P u) : (free (sub G P) v).card = (free G v).card := by
  have := count_lift (G := G) (P := P) fun t => ∀ u ∈ t, ¬G.Adj v u
  refine Eq.trans ?_ (this.trans ?_) <;> congr 1 <;> ext t
  · simp only [mem_free, Finset.mem_filter, forall_lift]; rfl
  · simp only [mem_free, Finset.mem_filter, inside]
    exact ⟨fun k => ⟨k.1.1, k.2⟩, fun k => ⟨⟨k.1, h t (mem_free.2 k)⟩, k.2⟩⟩

theorem occ_lift (X u : {v // P v}) (h : ∀ t ∈ free G X, ∀ u ∈ t, P u) : occ (sub G P) X u = occ G X u := by
  have := count_lift (G := G) (P := P) fun t => (∀ v ∈ t, ¬G.Adj X v) ∧ u.1 ∈ t
  unfold occ
  refine Eq.trans ?_ (this.trans ?_) <;> congr 1 <;> ext t
  · simp only [mem_free, Finset.mem_filter, and_assoc]
    refine and_congr_right fun _ => and_congr (forall_lift (Q := fun w => ¬G.Adj X w)).symm ?_
    rw [mem_lift]
    exact ⟨fun h => ⟨u.2, h⟩, fun ⟨_, h⟩ => h⟩
  · simp only [mem_free, Finset.mem_filter, inside]
    exact ⟨fun k => ⟨⟨k.1.1, k.2.1⟩, k.2.2⟩, fun k => ⟨⟨k.1.1, h t (mem_free.2 k.1)⟩, k.1.2, k.2⟩⟩

theorem mul_part_le (v : {v // P v}) : mul (sub G P) v ≤ mul G v := by
  rw [mul_lift, mul_def]
  exact Finset.card_le_card fun t ht => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h1).1, h2⟩

theorem mul_part_eq (v : {v // P v}) (h : ∀ t ∈ bases G, v.1 ∈ t → ∀ u ∈ t, P u) : mul (sub G P) v = mul G v := by
  rw [mul_lift, mul_def]
  congr 1; ext t
  simp only [Finset.mem_filter, inside]
  exact ⟨fun k => ⟨k.1.1, k.2⟩, fun k => ⟨⟨k.1, h t k.1 k.2⟩, k.2⟩⟩

theorem degree_part_le (v : {v // P v}) : (sub G P).degree v ≤ G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map (Function.Embedding.subtype P)]
  refine Finset.card_le_card fun u hu => ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hu
  rw [SimpleGraph.mem_neighborFinset] at hw ⊢
  exact hw

omit [Fintype V] in
theorem square_part [Fintype V] (sq : NoSquare G) : NoSquare (sub G P) := fun a b c d h1 h2 h3 h4 h5 h6 =>
  sq a.1 b.1 c.1 d.1 (fun e => h1 (Subtype.ext e)) (fun e => h2 (Subtype.ext e)) h3 h4 h5 h6

/-- Bases that contain a neighbour. -/
theorem touched_part_le (sq : NoSquare G) (v : {v // P v}) :
    mul (sub G P) v + load (sub G P) v ≤ mul G v + load G v := by
  rw [add_comm, ← TwoThreefold.touched_card (square_part sq), add_comm, ← TwoThreefold.touched_card sq,
    ← Finset.card_map (Finset.mapEmbedding (Function.Embedding.subtype P)).toEmbedding]
  refine Finset.card_le_card fun t ht => ?_
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ht
  obtain ⟨h1, u, h2, h3⟩ := TwoThreefold.mem_touched.1 hs
  exact TwoThreefold.mem_touched.2 ⟨lift_bases.1 h1, u.1, mem_lift.2 ⟨u.2, h2⟩, h3⟩

theorem together_part {u v : {v // P v}} (h : Together (sub G P) u v) : Together G u v := by
  obtain ⟨t, h1, h2, h3⟩ := h
  exact ⟨lift t, lift_bases.1 h1, mem_lift.2 ⟨u.2, h2⟩, mem_lift.2 ⟨v.2, h3⟩⟩

/-- **A vertex that keeps its neighbours, its bases, and all bases of its neighbours in second bases** keeps the property of 046f. -/
theorem extra_part (v : {v // P v}) (A : ∀ w, G.Adj v w → P w) (B : ∀ t ∈ bases G, v.1 ∈ t → ∀ u ∈ t, P u)
    (C : ∀ w, G.Adj v w → ∀ t ∈ bases G, w ∈ t → ∀ u ∈ t, P u)
    (h : 1 ≤ CommonMate.extraDeg G v ∨ 2 ≤ mul G v ∧ 2 ≤ TwoHighStars.sharedMates G v) :
    1 ≤ CommonMate.extraDeg (sub G P) v ∨ 2 ≤ mul (sub G P) v ∧ 2 ≤ TwoHighStars.sharedMates (sub G P) v := by
  refine h.imp (fun h => ?_) fun h => ⟨(mul_part_eq v B).symm ▸ h.1, h.2.trans ?_⟩
  · obtain ⟨w, hw⟩ := Finset.card_pos.1 h
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hw
    exact Finset.card_pos.2 ⟨⟨w, A w h1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, fun k => h2 (together_part k)⟩⟩
  · unfold TwoHighStars.sharedMates
    rw [← Finset.card_map (Function.Embedding.subtype P)]
    refine Finset.card_le_card fun w hw => ?_
    obtain ⟨-, h1, ⟨t, h2, h3, h4⟩, h5⟩ := Finset.mem_filter.1 hw
    refine Finset.mem_map.2 ⟨⟨w, A w h1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, ?_, ?_⟩, rfl⟩
    · obtain ⟨s, rfl⟩ := exists_lift (B t h2 h3)
      exact ⟨s, lift_bases.2 h2, (mem_lift.1 h3).2, (mem_lift.1 h4).2⟩
    · rw [mul_part_eq _ (C w h1)]; exact h5

end subgraph

variable {V : Type} [Fintype V] {G : SimpleGraph V} {X : V}

/-- What the reduction needs. -/
structure Cuttable (G : SimpleGraph V) (X : V) : Prop where
  square : NoSquare G
  covered : ∀ v, ∃ t ∈ bases G, v ∈ t
  one : ∀ h, Single G X h → ∀ z z', G.Adj h z → G.Adj h z' → occ G X z ≠ 0 → occ G X z' ≠ 0 → z = z'
  zero : NoZero G X

/-- A base is kept if every single horizontal in it has an anchor outside the base. -/
noncomputable def kept (G : SimpleGraph V) (X : V) : Finset (Finset V) :=
  {t ∈ bases G | ∀ h ∈ t, Single G X h → ∃ z, G.Adj h z ∧ occ G X z ≠ 0 ∧ z ∉ t}

/-- A vertex is kept if it is in a kept base. -/
def In (G : SimpleGraph V) (X : V) (v : V) : Prop := ∃ t ∈ kept G X, v ∈ t

namespace Cuttable
variable (C : Cuttable G X)
include C

theorem foot {h h' u : V} (h1 : G.Adj X h) (h2 : G.Adj X h') (h3 : G.Adj h u) (h4 : G.Adj h' u) (n : u ≠ X) : h = h' := by
  by_contra k
  exact C.square X h u h' n.symm k h1 h3 h4.symm h2.symm

theorem single_act {h u : V} {t : Finset V} (hs : Single G X h) (ht : t ∈ bases G) (hh : h ∈ t) (hu : u ∈ t) (n : u ≠ h) : Act G X u := by
  have adj := (mem_bases.1 ht).1
  refine ⟨?_, fun k => hs.2 u k (adj h hh u hu n.symm)⟩
  rintro rfl
  obtain ⟨k, hk, n1, n2⟩ := third ht u h
  exact hs.2 k (adj u hu k hk n1.symm) (adj h hh k hk n2.symm)

omit C in
theorem occ_pos {u : V} {t : Finset V} (ht : t ∈ free G X) (hu : u ∈ t) : occ G X u ≠ 0 :=
  Finset.card_ne_zero.2 ⟨t, Finset.mem_filter.2 ⟨ht, hu⟩⟩

omit C in
theorem not_free {t : Finset V} (ht : t ∈ bases G) (n : t ∉ free G X) : ∃ k ∈ t, G.Adj X k := by
  by_contra c
  push Not at c
  exact n (mem_free.2 ⟨ht, c⟩)

/-- A base of an active neighbour of `h` that is no anchor contains `h`. -/
theorem no_anchor {h w : V} {t : Finset V} (hh : G.Adj X h) (aw : Act G X w) (hw : G.Adj h w) (o : occ G X w = 0) (ht : t ∈ bases G) (wt : w ∈ t) : h ∈ t := by
  obtain ⟨k, hk, ak⟩ := not_free ht fun f => occ_pos f wt o
  have n : k ≠ w := by rintro rfl; exact aw.2 ak
  rwa [C.foot hh ak hw ((mem_bases.1 ht).1 k hk w wt n) aw.1]

omit C in
theorem free_kept {t : Finset V} (ht : t ∈ free G X) : t ∈ kept G X :=
  Finset.mem_filter.2 ⟨(mem_free.1 ht).1, fun h hh hs => absurd hs.1 ((mem_free.1 ht).2 h hh)⟩

omit C in
theorem kept_base {t : Finset V} (ht : t ∈ kept G X) : t ∈ bases G := (Finset.mem_filter.1 ht).1

omit C in
theorem no_single_kept {t : Finset V} (ht : t ∈ bases G) (n : ∀ h ∈ t, ¬Single G X h) : t ∈ kept G X :=
  Finset.mem_filter.2 ⟨ht, fun h hh hs => absurd hs (n h hh)⟩

/-- **A base that is left out loses an active vertex**, which is in no other base with a horizontal but this one. -/
theorem lost {t : Finset V} (ht : t ∈ bases G) (n : t ∉ kept G X) : ∃ h w, Single G X h ∧ h ∈ t ∧ w ∈ t ∧ w ≠ h ∧ Act G X w ∧ ¬In G X w := by
  obtain ⟨h, hh, hs, all⟩ : ∃ h ∈ t, Single G X h ∧ ∀ z, G.Adj h z → occ G X z ≠ 0 → z ∈ t := by
    by_contra c
    push Not at c
    exact n (Finset.mem_filter.2 ⟨ht, c⟩)
  have adj := (mem_bases.1 ht).1
  obtain ⟨u, hu, u1, -⟩ := third ht h h
  obtain ⟨v, hv, v1, v2⟩ := third ht h u
  obtain ⟨w, hw, w1, ow⟩ : ∃ w ∈ t, w ≠ h ∧ occ G X w = 0 := by
    by_cases o : occ G X u = 0
    · exact ⟨u, hu, u1, o⟩
    · refine ⟨v, hv, v1, ?_⟩
      by_contra o'
      exact v2 (C.one h hs v u (adj h hh v hv v1.symm) (adj h hh u hu u1.symm) o' o)
  have aw := C.single_act hs ht hh hw w1
  refine ⟨h, w, hs, hh, hw, w1, aw, ?_⟩
  rintro ⟨t', ht', wt'⟩
  have := C.no_anchor hs.1 aw (adj h hh w hw w1.symm) ow (kept_base ht') wt'
  exact n (base_eq C.square ht (kept_base ht') w1 hw hh wt' this ▸ ht')

theorem inside_kept : inside G (In G X) = kept G X := by
  ext t
  constructor
  · intro ht
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    by_contra n
    obtain ⟨h, w, -, -, hw, -, -, k⟩ := C.lost h1 n
    exact k (h2 w hw)
  · exact fun ht => Finset.mem_filter.2 ⟨kept_base ht, fun v hv => ⟨t, ht, hv⟩⟩

/-- **Every side that is left out costs a ray, and one more ray if no single horizontal is kept.** -/
theorem cost : (bases G).card + Fintype.card {v // In G X v} ≤ (kept G X).card + Fintype.card V ∧
    ((∀ h, Single G X h → ¬In G X h) → (kept G X).card ≠ (bases G).card →
      (bases G).card + Fintype.card {v // In G X v} + 1 ≤ (kept G X).card + Fintype.card V) := by
  have sub : kept G X ⊆ bases G := Finset.filter_subset _ _
  have c1 := Finset.card_sdiff_add_card_eq_card sub
  have c2 : (Finset.univ.filter fun v => In G X v).card + (Finset.univ.filter fun v => ¬In G X v).card = Fintype.card V := by
    rw [Finset.card_filter_add_card_filter_not]; rfl
  have c3 : Fintype.card {v // In G X v} = (Finset.univ.filter fun v => In G X v).card := Fintype.card_subtype _
  have ex : ∀ t : Finset V, ∃ w, t ∈ bases G \ kept G X → ∃ h, Single G X h ∧ h ∈ t ∧ w ∈ t ∧ w ≠ h ∧ Act G X w ∧ ¬In G X w := fun t => by
    by_cases ht : t ∈ bases G \ kept G X
    · obtain ⟨h, w, k⟩ := C.lost (Finset.mem_sdiff.1 ht).1 (Finset.mem_sdiff.1 ht).2
      exact ⟨w, fun _ => ⟨h, k⟩⟩
    · exact ⟨X, fun h => absurd h ht⟩
  choose f hf using ex
  have inj : Set.InjOn f (bases G \ kept G X : Finset (Finset V)) := by
    intro t ht s hs e
    obtain ⟨h, h1, h2, h3, h4, h5, -⟩ := hf t ht
    obtain ⟨k, k1, k2, k3, k4, k5, -⟩ := hf s hs
    have ht := (Finset.mem_sdiff.1 (Finset.mem_coe.1 ht)).1
    have hs := (Finset.mem_sdiff.1 (Finset.mem_coe.1 hs)).1
    rw [← e] at k3 k4
    have := C.foot h1.1 k1.1 ((mem_bases.1 ht).1 h h2 _ h3 h4.symm) ((mem_bases.1 hs).1 k k2 _ k3 k4.symm) h5.1
    subst this
    exact base_eq C.square ht hs h4 h3 h2 k3 k2
  constructor
  · have := Finset.card_le_card_of_injOn f (t := Finset.univ.filter fun v => ¬In G X v) (fun t ht => by
      obtain ⟨h, -, -, -, -, -, k⟩ := hf t ht
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, k⟩)) inj
    omega
  · intro hn ne
    obtain ⟨t, ht⟩ : (bases G \ kept G X).Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.card_le_card sub
      omega
    obtain ⟨h, h1, -⟩ := hf t ht
    have := Finset.card_le_card_of_injOn f (t := (Finset.univ.filter fun v => ¬In G X v).erase h) (fun t ht => by
      obtain ⟨k, -, -, -, -, k1, k2⟩ := hf t ht
      exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun e => k1.2 (e ▸ h1.1), Finset.mem_filter.2 ⟨Finset.mem_univ _, k2⟩⟩)) inj
    have m : h ∈ Finset.univ.filter fun v => ¬In G X v := Finset.mem_filter.2 ⟨Finset.mem_univ _, hn h h1⟩
    have := Finset.card_erase_add_one m
    omega

omit C in
/-- All bases of `X`, and all bases with a horizontal that has a partner, are kept. -/
theorem kept_of_paired {h : V} {t : Finset V} (hh : G.Adj X h) (n : ¬Single G X h) (ht : t ∈ bases G) (m : h ∈ t) : t ∈ kept G X :=
  no_single_kept ht fun k hk s => by
    by_cases e : h = k
    · exact n (e ▸ s)
    · exact s.2 h hh ((mem_bases.1 ht).1 k hk h m (Ne.symm e))

omit C in
theorem kept_of_pole {t : Finset V} (ht : t ∈ bases G) (m : X ∈ t) : t ∈ kept G X :=
  no_single_kept ht fun k hk s => by
    have kx : k ≠ X := fun e => G.loopless.irrefl X (e ▸ s.1)
    obtain ⟨j, hj, j1, j2⟩ := third ht X k
    exact s.2 j ((mem_bases.1 ht).1 X m j hj j1.symm) ((mem_bases.1 ht).1 k hk j hj j2.symm)

theorem kept_of_neighbour {h w : V} {t : Finset V} (hh : G.Adj X h) (n : ¬Single G X h) (hw : G.Adj h w) (ht : t ∈ bases G) (m : w ∈ t) : t ∈ kept G X := by
  by_cases e : w = X
  · exact kept_of_pole ht (e ▸ m)
  by_cases a : G.Adj X w
  · exact kept_of_paired a (fun s => s.2 h hh hw.symm) ht m
  refine no_single_kept ht fun k hk s => ?_
  have kw : k ≠ w := by rintro rfl; exact a s.1
  exact n (C.foot hh s.1 hw ((mem_bases.1 ht).1 k hk w m kw) e ▸ s)

/-- The vertices around a horizontal with a partner are kept. -/
theorem in_of_neighbour {h w : V} (hh : G.Adj X h) (n : ¬Single G X h) (hw : G.Adj h w) : In G X w := by
  obtain ⟨t, ht, m⟩ := C.covered w
  exact ⟨t, C.kept_of_neighbour hh n hw ht m, m⟩

/-- **After the reduction `X` still cannot be zero.** -/
theorem zero_kept (hX : In G X X) : NoZero (sub G (In G X)) ⟨X, hX⟩ := by
  intro s hs hXs
  let bad : V → Prop := fun h => Single G X h ∧ ∀ z (hz : In G X z), G.Adj h z → occ G X z ≠ 0 → (⟨z, hz⟩ : {v // In G X v}) ∉ s
  let S : Set V := {v | bad v ∨ (∃ hv : In G X v, (⟨v, hv⟩ : {v // In G X v}) ∈ s) ∧ ∀ h, bad h → ¬G.Adj h v}
  have hXS : X ∉ S := by
    rintro (h | ⟨⟨h, h'⟩, -⟩)
    · exact G.loopless.irrefl X h.1.1
    · exact hXs h'
  obtain ⟨t, ht, miss⟩ := C.zero S (by
    rintro u (hu | ⟨⟨u1, u2⟩, u3⟩) w (hw | ⟨⟨w1, w2⟩, w3⟩) a
    · exact hu.1.2 w hw.1.1 a
    · exact w3 u hu a
    · exact u3 w hw a.symm
    · exact hs _ u2 _ w2 a) hXS
  have adj := (mem_bases.1 ht).1
  -- the base is kept and `s` misses it
  have main : t ∈ kept G X ∧ ∀ v (hv : In G X v), v ∈ t → (⟨v, hv⟩ : {v // In G X v}) ∉ s := by
    by_cases c : ∃ h ∈ t, Single G X h
    · obtain ⟨h, hh, sh⟩ := c
      have nb : ¬bad h := fun b => miss h hh (Or.inl b)
      obtain ⟨z, hz, z1, z2, z3⟩ : ∃ z, ∃ hz : In G X z, G.Adj h z ∧ occ G X z ≠ 0 ∧ (⟨z, hz⟩ : {v // In G X v}) ∈ s := by
        by_contra k
        push Not at k
        exact nb ⟨sh, fun z hz h1 h2 => k z hz h1 h2⟩
      have only : ∀ v ∈ t, ∀ k, bad k → G.Adj k v → False := by
        intro v hv k bk a
        by_cases e : v = h
        · subst e; exact bk.1.2 v sh.1 a
        · have av := C.single_act sh ht hh hv e
          exact nb (C.foot sh.1 bk.1.1 (adj h hh v hv (Ne.symm e)) a av.1 ▸ bk)
      constructor
      · refine Finset.mem_filter.2 ⟨ht, fun k hk sk => ?_⟩
        have : k = h := by
          by_contra e
          exact sh.2 k sk.1 (adj h hh k hk (Ne.symm e))
        subst this
        exact ⟨z, z1, z2, fun zt => miss z zt (Or.inr ⟨⟨hz, z3⟩, fun k bk a => only z zt k bk a⟩)⟩
      · intro v hv vt vs
        exact miss v vt (Or.inr ⟨⟨hv, vs⟩, fun k bk a => only v vt k bk a⟩)
    · push Not at c
      refine ⟨no_single_kept ht c, fun v hv vt vs => miss v vt (Or.inr ⟨⟨hv, vs⟩, fun h bh a => ?_⟩)⟩
      have av : Act G X v := ⟨fun e => by subst e; exact hXs vs, fun k => bh.1.2 v k a⟩
      have o : occ G X v = 0 := by
        by_contra o
        exact bh.2 v hv a o vs
      exact c h (C.no_anchor bh.1.1 av a o ht vt) bh.1
  obtain ⟨u, hu⟩ := exists_lift (P := In G X) (t := t) fun v hv => ⟨t, main.1, hv⟩
  subst hu
  exact ⟨u, lift_bases.2 ht, fun v hv vs => main.2 v.1 v.2 (mem_lift.2 ⟨v.2, hv⟩) vs⟩

end Cuttable

end SixUntouched
