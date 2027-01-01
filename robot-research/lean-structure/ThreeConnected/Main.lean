import ThreeConnected.Frames
import ThreeConnected.Incidence
import CompletedPairs.Rays
import SmallCuts.Main
import OneCut.Main
import TwoHoles.Graph

/-! # Completing all extra pairs gives a 3-connected graph (math-model 108c, sections 2 to 4): real rays -/

open scoped Classical InnerProductSpace
open Finset TriangleRules CompletedPairs
open TwoThreefold (bases)
open OneCut (RayCritical AllOne)
open BowTies (Orth IsColouring IsBase IsRays)
open SmallCuts (Sides2 Table2 IsClifton typ2)

namespace ThreeConnected

variable {V : Type} [Fintype V] {x : V → E}

/-- **What is assumed**: a forced zero needs 20 rays (051e) and a forced one needs 25 (093). -/
structure Given : Prop where
  zero : ThreeLoose.ZeroNeeds 20
  one : ForcedOne.OneNeeds 25

theorem Given.one23 (H : Given) : ForcedOne.OneNeeds 23 := fun Y _ y u h k => le_trans (by norm_num) (H.one Y y u h k)

/-- **The table of 054b with 25 for a forced one**: only the eight-ray side is left, at order 31; the other side has 25 rays and forces both terminals to one. -/
theorem table_31 (H : Given) (hr : IsRays x) {p q : V} {A A' : Set V} (S : Sides2 x p q A A') (hn : Fintype.card V ≤ 31) (t : Table2 x p q A A') :
    Fintype.card V = 31 ∧ A.ncard = 25 ∧ AllOne x A p ∧ AllOne x A q ∧ IsClifton x A' p q := by
  have c := S.card
  have one : ∀ {b : Bool}, typ2 x A p q = {(true, b)} → AllOne x A p := fun {b} e d hd => by
    have : (decide (p ∈ d), decide (q ∈ d)) ∈ typ2 x A p q := ⟨d, hd, by simp, by simp⟩
    rw [e] at this
    simpa using (Prod.mk.inj (Set.mem_singleton_iff.1 this)).1
  rcases t with ⟨t1, -, t3, t4, -⟩ | ⟨t1, -, -, -, -, t6⟩
  · have h1 := one t1
    have h2 : AllOne x A q := fun d hd => by
      have : (decide (p ∈ d), decide (q ∈ d)) ∈ typ2 x A p q := ⟨d, hd, by simp, by simp⟩
      rw [t1] at this
      simpa using (Prod.mk.inj (Set.mem_singleton_iff.1 this)).2
    have := h1.card hr H.one S.pA
    exact ⟨by omega, by omega, h1, h2, t3⟩
  · have := (one t1).card hr H.one S.pA
    omega

theorem two_into {D A A' : Finset V} {r a b : V} (S : Sys (orthGraph x) (bases (orthGraph x))) (ra : (orthGraph x).Adj r a) (rb : (orthGraph x).Adj r b) (ab : ¬(orthGraph x).Adj a b) (n : a ≠ b) (ha : a ∈ A)
    (hb : b ∈ A) : 2 ≤ #(into (orthGraph x) (bases (orthGraph x)) r A) := by
  obtain ⟨-, f, rf, af⟩ := (S.adj_iff _ _).1 ra
  obtain ⟨-, g, rg, bg⟩ := (S.adj_iff _ _).1 rb
  refine one_lt_card.2 ⟨f, mem_filter.2 ⟨mem_star.2 rf, a, af, ha⟩, g, mem_filter.2 ⟨mem_star.2 rg, b, bg, hb⟩, fun e => ab ?_⟩
  subst e; exact S.frame_adj f n af bg

/-- **Two frames on the large side**: otherwise the colourings without `p` extend, and `q` is forced to one on 24 rays. -/
theorem two_large (H : Given) (hx : RayCritical x) (S : Sys (orthGraph x) (bases (orthGraph x))) {p q : V} (pq : p ≠ q) (npq : ¬Orth x p q) {A : Finset V} (pA : p ∉ A)
    (c : ((A : Set V) ∪ {p, q}).ncard = 25) (hq : AllOne x ((A : Set V) ∪ {p, q}) q) : 2 ≤ #(into (orthGraph x) (bases (orthGraph x)) p A) := by
  have hr := hx.ks.isRays
  by_contra two
  have le : #(into (orthGraph x) (bases (orthGraph x)) p A) ≤ 1 := by omega
  set T : Set V := (A : Set V) ∪ {p, q} with hT
  have pT : p ∈ T := by simp [hT]
  have c24 : (T \ {p}).ncard = 24 := by rw [Set.ncard_diff_singleton_of_mem pT, c]
  obtain ⟨d, hd, qd⟩ := SmallCuts.one_zero hr H.one (show (T \ {p}).ncard < 25 by omega) (show q ∈ T \ {p} from ⟨by simp [hT], fun e => pq (Set.mem_singleton_iff.1 e).symm⟩)
  have inA : ∀ z ∈ T, z ≠ p → Orth x p z → z ∈ A := fun z hz zp o => by
    rcases hz with h | h
    · exact h
    · rcases h with h | h
      · exact absurd h zp
      · exact absurd (Set.mem_singleton_iff.1 h ▸ o) npq
  have adj : ∀ {a b}, a ≠ b → Orth x a b → (orthGraph x).Adj a b := fun n o => ⟨n, o⟩
  have ne : ∀ {B : Fin 3 → V}, IsBase x B → ∀ i j, i ≠ j → B i ≠ B j := fun {B} hB i j ij e => hr.ne_zero (B i) (by
    have := hB i j ij
    unfold BowTies.Orth at this
    rw [← e] at this
    exact inner_self_eq_zero.1 this)
  by_cases hit : ∃ z ∈ d, Orth x p z
  · -- `p` gets zero
    obtain ⟨z, zd, pz⟩ := hit
    have zT := hd.subset zd
    have zp : z ≠ p := fun e => zT.2 (Set.mem_singleton_iff.2 e)
    refine qd (hq d ⟨hd.subset.trans Set.diff_subset, hd.not_orth, fun B hB sub => ?_⟩)
    by_cases pB : ∃ i, B i = p
    · obtain ⟨i, rfl⟩ := pB
      obtain ⟨j, ji⟩ := exists_ne i
      obtain ⟨-, f, pf, zf⟩ := (S.adj_iff _ _).1 (adj zp.symm pz)
      have jn := ne hB j i ji
      -- the base as a frame
      obtain ⟨t, ht, t0, t1, t2⟩ := S.all (B 0) (B 1) (B 2) (adj (ne hB 0 1 (by decide)) (hB 0 1 (by decide))) (adj (ne hB 1 2 (by decide)) (hB 1 2 (by decide)))
        (adj (ne hB 0 2 (by decide)) (hB 0 2 (by decide)))
      have tB : ∀ k, B k ∈ t := fun k => by fin_cases k <;> assumption
      have e := card_le_one.1 le f (mem_filter.2 ⟨mem_star.2 pf, z, zf, inA z zT.1 zp pz⟩) ⟨t, mem_union_left _ ht⟩
        (mem_filter.2 ⟨mem_star.2 (tB i), B j, tB j, inA _ (sub j) jn (hB i j ji.symm)⟩)
      have zt : z ∈ t := by rw [e] at zf; exact zf
      -- the base has only its three rays
      have im : univ.image B = t := eq_of_subset_of_card_le (fun w hw => by obtain ⟨k, -, rfl⟩ := mem_image.1 hw; exact tB k) (by
        rw [(S.clique t ht).1, card_image_of_injective _ fun a b h => by by_contra k; exact ne hB a b k h]; simp)
      rw [← im] at zt
      obtain ⟨k, -, rfl⟩ := mem_image.1 zt
      exact ⟨k, zd⟩
    · push Not at pB
      exact hd.meets B hB fun i => ⟨sub i, fun e => pB i (Set.mem_singleton_iff.1 e)⟩
  · -- `p` gets one
    push Not at hit
    have sy : ∀ {a b : V}, Orth x a b → Orth x b a := fun {a b} o => by unfold BowTies.Orth at *; rw [real_inner_comm]; exact o
    have := hq (insert p d) ⟨Set.insert_subset pT (hd.subset.trans Set.diff_subset), ?_, fun B hB sub => ?_⟩
    · rcases this with e | e
      exacts [pq e.symm, qd e]
    · rintro v (rfl | hv) w (rfl | hw) n
      · exact absurd rfl n
      · exact hit w hw
      · exact fun o => hit v hv (sy o)
      · exact hd.not_orth v hv w hw n
    · by_cases pB : ∃ i, B i = p
      · obtain ⟨i, e⟩ := pB; exact ⟨i, Or.inl e⟩
      · push Not at pB
        obtain ⟨i, hi⟩ := hd.meets B hB fun i => ⟨sub i, fun e => pB i (Set.mem_singleton_iff.1 e)⟩
        exact ⟨i, Or.inr hi⟩

/-- **Two frames on the side of the gadget.** -/
theorem two_small (hr : IsRays x) (S : Sys (orthGraph x) (bases (orthGraph x))) {p q : V} {A : Finset V} (h : IsClifton x ((A : Set V) ∪ {p, q}) p q) :
    2 ≤ #(into (orthGraph x) (bases (orthGraph x)) p A) ∧ 2 ≤ #(into (orthGraph x) (bases (orthGraph x)) q A) := by
  obtain ⟨f, ⟨inj, rng, pic⟩, f0, f1⟩ := h
  have inA : ∀ i : Fin 8, i ≠ 0 → i ≠ 1 → f i ∈ A := fun i i0 i1 => by
    have : f i ∈ (A : Set V) ∪ {p, q} := by rw [rng]; exact ⟨i, rfl⟩
    rcases this with h | h | h
    · exact h
    · exact absurd (inj (h.trans f0.symm)) i0
    · exact absurd (inj ((Set.mem_singleton_iff.1 h).trans f1.symm)) i1
  have ad : ∀ i j, SmallCuts.joined SmallCuts.clifton i j → (orthGraph x).Adj (f i) (f j) := fun i j h => ⟨fun e => h.1 (inj e), (pic i j).2 h⟩
  have na : ∀ i j, ¬SmallCuts.joined SmallCuts.clifton i j → ¬(orthGraph x).Adj (f i) (f j) := fun i j h k => h ((pic i j).1 k.2)
  subst f0 f1
  exact ⟨two_into (D := ∅) (A' := ∅) S (ad 0 6 (by decide)) (ad 0 7 (by decide)) (na 6 7 (by decide)) (fun e => absurd (inj e) (by decide)) (inA 6 (by decide) (by decide)) (inA 7 (by decide) (by decide)),
    two_into (D := ∅) (A' := ∅) S (ad 1 4 (by decide)) (ad 1 5 (by decide)) (na 4 5 (by decide)) (fun e => absurd (inj e) (by decide)) (inA 4 (by decide) (by decide)) (inA 5 (by decide) (by decide))⟩

theorem reach_closed {W : Type} {K : SimpleGraph W} {X : W → Prop} (cl : ∀ a b, K.Adj a b → X a → X b) {a b : W} (r : K.Reachable a b) (ha : X a) : X b := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => exact ha
  | cons h _ ih => exact ih (cl _ _ h ha)

/-- The sides with the two terminals restored. -/
theorem sides_of {p q : V} (pq : p ≠ q) {A A' : Finset V} (h : Sep (orthGraph x) {p, q} A A') : Sides2 x p q ((A : Set V) ∪ {p, q}) ((A' : Set V) ∪ {p, q}) := by
  have pqA : ∀ {A}, Disjoint ({p, q} : Finset V) A → ∀ a ∈ A, a ≠ p ∧ a ≠ q := fun d a ha => by
    have := disjoint_right.1 d ha
    simpa only [mem_insert, mem_singleton, not_or] using this
  refine ⟨pq, fun w => ?_, fun w => ⟨?_, fun h => ⟨Or.inr h, Or.inr h⟩⟩, ?_, ?_, fun a ha b hb a1 b1 o => ?_⟩
  · rcases h.cover w with k | k | k
    · simp only [mem_insert, mem_singleton] at k; exact Or.inl (Or.inr k)
    exacts [Or.inl (Or.inl k), Or.inr (Or.inl k)]
  · rintro ⟨k | k, l | l⟩
    exacts [absurd l (disjoint_left.1 h.ab k), l, k, k]
  · obtain ⟨a, ha⟩ := h.na; exact ⟨a, Or.inl ha, pqA h.da a ha⟩
  · obtain ⟨a, ha⟩ := h.nb; exact ⟨a, Or.inl ha, pqA h.db a ha⟩
  · have ha' : a ∈ A := ha.resolve_right fun k => a1 (Or.inr k)
    have hb' : b ∈ A' := hb.resolve_right fun k => b1 (Or.inr k)
    exact h.edge a ha' b hb' ⟨fun e => disjoint_left.1 h.ab ha' (e ▸ hb'), o⟩

/-- **Section 3**: the graph of a ray-critical system with at most 31 rays has no cut by one ray; a cut by two rays needs 31 rays, the two are not at a right angle, one side is the gadget of
Clifton, and each of the two is in at least two frames on each side. -/
theorem section3 (H : Given) (hx : RayCritical x) (hn : Fintype.card V ≤ 31) {D A A' : Finset V} (c : #D ≤ 2) (h : Sep (orthGraph x) D A A') :
    Fintype.card V = 31 ∧ ∃ p q, p ≠ q ∧ D = {p, q} ∧ ¬(orthGraph x).Adj p q ∧
      (∀ r ∈ D, 2 ≤ #(into (orthGraph x) (bases (orthGraph x)) r A) ∧ 2 ≤ #(into (orthGraph x) (bases (orthGraph x)) r A')) ∧
      (IsClifton x ((A : Set V) ∪ {p, q}) p q ∨ IsClifton x ((A' : Set V) ∪ {p, q}) p q) := by
  have hr := hx.ks.isRays
  obtain ⟨S, Cr⟩ := of_rays hx
  have h23 := H.one23
  -- one deleted ray, or none
  have one : ∀ v (A A' : Finset V), Sep (orthGraph x) {v} A A' → False := fun v A A' h => by
    have con := OneCut.connected_41 hx H.zero h23 (by omega) v
    obtain ⟨a, ha⟩ := h.na
    obtain ⟨b, hb⟩ := h.nb
    have av : a ≠ v := fun e => disjoint_right.1 h.da ha (mem_singleton.2 e)
    have bv : b ≠ v := fun e => disjoint_right.1 h.db hb (mem_singleton.2 e)
    refine disjoint_left.1 h.ab (reach_closed (X := fun w : {w // w ≠ v} => w.1 ∈ A) (fun u w k hu => ?_) (con.preconnected ⟨a, av⟩ ⟨b, bv⟩) ha) hb
    rcases h.cover w.1 with q | q | q
    exacts [absurd (mem_singleton.1 q) w.2, q, absurd k (h.edge u.1 hu w.1 q)]
  have D2 : #D = 2 := by
    by_contra n2
    rcases D.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · obtain ⟨a, ha⟩ := h.na
      obtain ⟨b, hb⟩ := card_pos.1 (by have := Cr.d_ge S a; rw [← SimpleGraph.card_neighborFinset_eq_degree] at this; omega : 0 < #((orthGraph x).neighborFinset a))
      have k := (SimpleGraph.mem_neighborFinset _ _ _).1 hb
      have bA : b ∈ A := ((h.cover b).resolve_left (notMem_empty b)).resolve_right fun q => h.edge a ha b q k
      refine one a (A.erase a) A' ⟨fun w => ?_, ?_, ?_, h.ab.mono_left (erase_subset _ _), fun u hu w hw => h.edge u (mem_of_mem_erase hu) w hw, ⟨b, mem_erase.2 ⟨k.ne.symm, bA⟩⟩, h.nb⟩
      · by_cases e : w = a
        · exact Or.inl (mem_singleton.2 e)
        · exact Or.inr (((h.cover w).resolve_left (notMem_empty w)).imp_left fun q => mem_erase.2 ⟨e, q⟩)
      · exact disjoint_singleton_left.2 (notMem_erase a A)
      · exact disjoint_singleton_left.2 (disjoint_left.1 h.ab ha)
    · have : D = {v} := eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw => card_le_one.1 (by omega) w hw v hv⟩
      exact one v A A' (this ▸ h)
  obtain ⟨p, q, pq, rfl⟩ := card_eq_two.1 D2
  have sd := sides_of pq h
  have tab := sd.table hx H.zero h23 hn
  have npq := tab.1
  have sy : ∀ {a b : V}, Orth x a b → Orth x b a := fun {a b} o => by unfold BowTies.Orth at *; rw [real_inner_comm]; exact o
  have pr : ∀ Y : Set V, Y ∪ {q, p} = Y ∪ {p, q} := fun Y => by rw [Set.pair_comm]
  have nin : ∀ {A}, Disjoint ({p, q} : Finset V) A → p ∉ A ∧ q ∉ A := fun d => ⟨disjoint_left.1 d (by simp), disjoint_left.1 d (by simp)⟩
  -- the large side `L`, the gadget `M`
  have key : ∀ {L M : Finset V}, Sep (orthGraph x) {p, q} L M → (Table2 x p q ((L : Set V) ∪ {p, q}) ((M : Set V) ∪ {p, q}) ∨ Table2 x q p ((L : Set V) ∪ {p, q}) ((M : Set V) ∪ {p, q})) →
      Fintype.card V = 31 ∧ (∀ r ∈ ({p, q} : Finset V), 2 ≤ #(into (orthGraph x) (bases (orthGraph x)) r L) ∧ 2 ≤ #(into (orthGraph x) (bases (orthGraph x)) r M)) ∧
        (IsClifton x ((M : Set V) ∪ {p, q}) p q ∨ IsClifton x ((M : Set V) ∪ {p, q}) q p) := by
    intro L M h t
    have sd := sides_of pq h
    obtain ⟨n31, c25, op, oq, cl⟩ : Fintype.card V = 31 ∧ ((L : Set V) ∪ {p, q}).ncard = 25 ∧ AllOne x ((L : Set V) ∪ {p, q}) p ∧ AllOne x ((L : Set V) ∪ {p, q}) q ∧
        (IsClifton x ((M : Set V) ∪ {p, q}) p q ∨ IsClifton x ((M : Set V) ∪ {p, q}) q p) := by
      rcases t with t | t
      · obtain ⟨a, b, c, d, e⟩ := table_31 H hr sd hn t; exact ⟨a, b, c, d, Or.inl e⟩
      · obtain ⟨a, b, c, d, e⟩ := table_31 H hr sd.swap hn t; exact ⟨a, b, d, c, Or.inr e⟩
    have l1 := two_large H hx S pq npq (nin h.da).1 c25 oq
    have l2 := two_large H hx S pq.symm (fun o => npq (sy o)) (nin h.da).2 (by rw [pr]; exact c25) (by rw [pr]; exact op)
    have sm : 2 ≤ #(into (orthGraph x) (bases (orthGraph x)) p M) ∧ 2 ≤ #(into (orthGraph x) (bases (orthGraph x)) q M) := by
      rcases cl with e | e
      · exact two_small hr S e
      · exact (two_small hr S (by rw [pr]; exact e)).symm
    refine ⟨n31, fun r hr => ?_, cl⟩
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    exacts [⟨l1, sm.1⟩, ⟨l2, sm.2⟩]
  have nadj : ¬(orthGraph x).Adj p q := fun k => npq k.2
  have nadj' : ¬(orthGraph x).Adj q p := fun k => nadj k.symm
  have pc : ({p, q} : Finset V) = {q, p} := pair_comm p q
  have fin : ∀ {M : Finset V}, (IsClifton x ((M : Set V) ∪ {p, q}) p q ∨ IsClifton x ((M : Set V) ∪ {p, q}) q p) →
      ∃ p' q', p' ≠ q' ∧ ({p, q} : Finset V) = {p', q'} ∧ ¬(orthGraph x).Adj p' q' ∧ IsClifton x ((M : Set V) ∪ {p', q'}) p' q' := fun {M} cl => by
    rcases cl with e | e
    exacts [⟨p, q, pq, rfl, nadj, e⟩, ⟨q, p, pq.symm, pc, nadj', by rw [pr]; exact e⟩]
  rcases tab.2 with t | t | t | t
  · obtain ⟨n31, two, cl⟩ := key h (Or.inl t)
    obtain ⟨p', q', a1, a2, a3, a4⟩ := fin cl
    exact ⟨n31, p', q', a1, a2, a3, two, Or.inr a4⟩
  · obtain ⟨n31, two, cl⟩ := key h (Or.inr t)
    obtain ⟨p', q', a1, a2, a3, a4⟩ := fin cl
    exact ⟨n31, p', q', a1, a2, a3, two, Or.inr a4⟩
  · obtain ⟨n31, two, cl⟩ := key h.symm (Or.inl t)
    obtain ⟨p', q', a1, a2, a3, a4⟩ := fin cl
    exact ⟨n31, p', q', a1, a2, a3, fun r hr => (two r hr).symm, Or.inl a4⟩
  · obtain ⟨n31, two, cl⟩ := key h.symm (Or.inr t)
    obtain ⟨p', q', a1, a2, a3, a4⟩ := fin cl
    exact ⟨n31, p', q', a1, a2, a3, fun r hr => (two r hr).symm, Or.inl a4⟩

theorem rule (H : Given) (hx : RayCritical x) (hn : Fintype.card V ≤ 31) : CutRule (orthGraph x) (bases (orthGraph x)) := fun D A A' c h => by
  obtain ⟨n31, p, q, a, b, c, d, -⟩ := section3 H hx hn c h; exact ⟨n31, p, q, a, b, c, d⟩

theorem four_bases (hx : RayCritical x) : 4 ≤ #(bases (orthGraph x)) := by
  have hr := hx.ks.isRays
  obtain ⟨u, -⟩ := hx.ks.uncolourable ∅ (by simp)
  exact le_trans (Nat.le_add_left _ _) (TwoHoles.four hx.ks u)

/-- **Result 1 of 108c.**  A ray-critical system with at most 31 rays: `H⁺` with the frames of degree two suppressed is 3-vertex-connected (and simple: `simple_frames`).  In `H⁺` itself a cut
by at most two frames is by two, and cuts off a single added frame with just these two neighbours. -/
theorem result_one (H : Given) (hx : RayCritical x) (hn : Fintype.card V ≤ 31) : Three (Hs (orthGraph x) (bases (orthGraph x))) ∧
    ∀ F P Q, #F ≤ 2 → Sep (Hp (orthGraph x) (bases (orthGraph x))) F P Q → #F = 2 ∧ ∃ f, f.1 ∈ added (orthGraph x) (bases (orthGraph x)) ∧ (P = {f} ∨ Q = {f}) ∧
      ∀ g, (Hp (orthGraph x) (bases (orthGraph x))).Adj f g ↔ g ∈ F := by
  obtain ⟨S, Cr⟩ := of_rays hx
  exact ⟨three_frames S Cr (rule H hx hn) (four_bases hx), fun F P Q c h => cut_frames S Cr (rule H hx hn) c h⟩

/-- **Result 2 of 108c.**  The graph `K` of bases and retained rays (simple: `simple_bases`, `simple_ray`) is 3-vertex-connected through 30 rays; at 31 the only cuts by at most two vertices are
by two rays, not at a right angle, that bound a gadget of Clifton. -/
theorem result_two (H : Given) (hx : RayCritical x) (hn : Fintype.card V ≤ 31) : (Fintype.card V ≤ 30 → Three (KG (orthGraph x) (bases (orthGraph x)))) ∧
    ∀ D P Q, #D ≤ 2 → Sep (KG (orthGraph x) (bases (orthGraph x))) D P Q → Fintype.card V = 31 ∧ ∃ p q, p ≠ q ∧ D = {.inr p, .inr q} ∧ ¬(orthGraph x).Adj p q ∧
      ∃ M : Set V, IsClifton x M p q := by
  obtain ⟨S, Cr⟩ := of_rays hx
  refine ⟨fun h30 => three_incidence S Cr (rule H hx hn) (four_bases hx) (by omega), fun D P Q c h => ?_⟩
  obtain ⟨n31, p, q, pq, eD, npq, A, A', s⟩ := cut_incidence S Cr (rule H hx hn) c h
  obtain ⟨-, p', q', -, e, -, -, cl⟩ := section3 H hx hn card_le_two s
  have cl' : ∃ M : Set V, IsClifton x M p' q' := by rcases cl with k | k <;> exact ⟨_, k⟩
  have mp : p' ∈ ({p.1, q.1} : Finset V) := by rw [e]; simp
  have mq : q' ∈ ({p.1, q.1} : Finset V) := by rw [e]; simp
  have mp2 : p.1 ∈ ({p', q'} : Finset V) := by rw [← e]; simp
  have mq2 : q.1 ∈ ({p', q'} : Finset V) := by rw [← e]; simp
  have pq' : p.1 ≠ q.1 := fun k => pq (Subtype.ext k)
  simp only [mem_insert, mem_singleton] at mp mq mp2 mq2
  rcases mp with h1 | h1
  · have h2 : q' = q.1 := by
      rcases mq with k | k
      · rcases mq2 with l | l
        exacts [absurd (l.trans h1).symm pq', absurd (l.trans k).symm pq']
      · exact k
    exact ⟨n31, p, q, pq, eD, npq, by rw [← h1, ← h2]; exact cl'⟩
  · have h2 : q' = p.1 := by
      rcases mq with k | k
      · exact k
      · rcases mp2 with l | l
        exacts [absurd (l.trans h1) pq', absurd (l.trans k) pq']
    exact ⟨n31, q, p, pq.symm, eD.trans (pair_comm _ _), fun k => npq k.symm, by rw [← h1, ← h2]; exact cl'⟩

end ThreeConnected
