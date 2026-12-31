import IntegralTurns.Statement
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! # Sections 1 and 2, the combinatorics: chains, rings, the forest and inequality (2)

`S` is the equivalence relation "the transition matrix is integral" on all frames.  The only input from the algebra is `Closed`: a chain of turns
that are not integral, with a change of pivot at every frame, never leads to a frame in the class of the first one. -/

open SimpleGraph

namespace IntegralTurns

variable {V Φ : Type} {mem : V → Φ → Prop} {S : Φ → Φ → Prop}

/-- A chain of nonintegral turns from the first frame to the second, with its first and its last pivot; the pivot changes at every frame. -/
inductive Chain (mem : V → Φ → Prop) (S : Φ → Φ → Prop) : V → V → Φ → Φ → Prop
  | one {v F G} : mem v F → mem v G → ¬S F G → Chain mem S v v F G
  | snoc {p q v F G H} : Chain mem S p q F G → v ≠ q → mem v G → mem v H → ¬S G H → Chain mem S p v F H

theorem Chain.cons {p q v : V} {F G H : Φ} (c : Chain mem S p q G H) (hv : v ≠ p) (h1 : mem v F) (h2 : mem v G) (h3 : ¬S F G) :
    Chain mem S v q F H := by
  induction c with
  | one a b d => exact (Chain.one h1 h2 h3).snoc hv.symm a b d
  | snoc _ a b d e ih => exact (ih h2 h3).snoc a b d e

/-- What the frames of a system satisfy. -/
structure Rigid (mem : V → Φ → Prop) (S : Φ → Φ → Prop) : Prop where
  equiv : Equivalence S
  closed : ∀ p q F G, Chain mem S p q F G → ¬S F G
  once : ∀ F G, F ≠ G → ∀ v w, mem v F → mem v G → mem w F → mem w G → v = w

section
variable (hr : Rigid mem S)
include hr

/-- A chain cannot be closed at a further pivot. -/
theorem Rigid.no_pivot {p q v : V} {F G : Φ} (c : Chain mem S p q F G) (hv : v ≠ p) (h1 : mem v F) (h2 : mem v G) : False := by
  have h := hr.closed _ _ _ _ c
  exact hr.closed _ _ _ _ (c.cons hv h2 h1 fun k => h (hr.equiv.symm k)) (hr.equiv.refl _)

/-- A chain cannot be closed by two further turns, integral or not, at one more frame `B`. -/
theorem Rigid.no_frame {p q x y : V} {F G B : Φ} (c : Chain mem S p q F G) (hxy : x ≠ y) (hx : x ≠ p) (hy : y ≠ q) (h1 : mem x F) (h2 : mem y G)
    (h3 : mem x B) (h4 : mem y B) : False := by
  by_cases a : S B F <;> by_cases b : S G B
  · exact hr.closed _ _ _ _ c (hr.equiv.symm (hr.equiv.trans b a))
  · exact hr.closed _ _ _ _ (c.snoc hy h2 h4 b) (hr.equiv.symm a)
  · exact hr.closed _ _ _ _ (c.cons hx h3 h1 a) (hr.equiv.symm b)
  · exact hr.closed _ _ _ _ ((c.cons hx h3 h1 a).snoc hy h2 h4 b) (hr.equiv.refl _)

/-! ### Rings -/

/-- **Section 1: every ring with at least four turns has two integral turns that do not follow each other.** -/
theorem Rigid.two_turns {m : ℕ} {F : ZMod m → Φ} {v : ZMod m → V} (h : IsRing mem m F v) (h4 : 4 ≤ m) :
    ∃ j k, Separated j k ∧ S (F j) (F (j + 1)) ∧ S (F k) (F (k + 1)) := by
  by_contra hno
  push Not at hno
  have ne : ∀ i : ℕ, 0 < i → i < 4 → ((i : ℕ) : ZMod m) ≠ 0 := fun i h0 hi e => by
    have := Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff i m).1 e); omega
  have n1 : (1 : ZMod m) ≠ 0 := by simpa using ne 1 (by omega) (by omega)
  have n2 : (2 : ZMod m) ≠ 0 := by simpa using ne 2 (by omega) (by omega)
  have n3 : (3 : ZMod m) ≠ 0 := by simpa using ne 3 (by omega) (by omega)
  -- all integral turns are at two places in a row
  obtain ⟨o, ho⟩ : ∃ o, ∀ j, S (F j) (F (j + 1)) → j = o ∨ j = o + 1 := by
    by_cases he : ∃ j, S (F j) (F (j + 1))
    · obtain ⟨j, hj⟩ := he
      have near : ∀ i, S (F i) (F (i + 1)) → i = j ∨ i = j + 1 ∨ j = i + 1 := fun i hi => by
        by_contra hne; push Not at hne
        exact hno i j ⟨hne.1, hne.2.1, hne.2.2⟩ hi hj
      by_cases hb : ∃ i, S (F i) (F (i + 1)) ∧ j = i + 1
      · obtain ⟨i, hi, rfl⟩ := hb
        refine ⟨i, fun l hl => ?_⟩
        rcases near l hl with e | e | e
        · exact Or.inr e
        · exfalso
          refine hno i l ⟨fun k => n2 ?_, fun k => n3 ?_, fun k => n1 ?_⟩ hi hl
          · linear_combination -k - e
          · linear_combination -k - e
          · linear_combination k - e
        · exact Or.inl (add_right_cancel e).symm
      · refine ⟨j, fun l hl => ?_⟩
        rcases near l hl with e | e | e
        exacts [Or.inl e, Or.inr e, absurd ⟨l, hl, e⟩ hb]
    · exact ⟨0, fun j hj => absurd ⟨j, hj⟩ he⟩
  have cast : ∀ i : ℕ, i < m → ∀ j : ℕ, j < m → (i : ZMod m) = j → i = j := fun i hi j hj e => by
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at e; exact e
  -- the other turns form a chain
  have ch : ∀ n : ℕ, n + 3 ≤ m → Chain mem S (v (o + 2)) (v (o + 2 + n)) (F (o + 2)) (F (o + 2 + n + 1)) := by
    intro n
    have non : n + 3 ≤ m → ¬S (F (o + 2 + n)) (F (o + 2 + n + 1)) := fun hn hs => by
      rcases ho _ hs with e | e
      · have e' : ((n + 2 : ℕ) : ZMod m) = ((0 : ℕ) : ZMod m) := by push_cast; linear_combination e
        have := cast _ (by omega) _ (by omega) e'; omega
      · have e' : ((n + 1 : ℕ) : ZMod m) = ((0 : ℕ) : ZMod m) := by push_cast; linear_combination e
        have := cast _ (by omega) _ (by omega) e'; omega
    induction n with
    | zero =>
      intro hn
      have := non hn
      simp only [Nat.cast_zero, add_zero] at this ⊢
      exact .one (h.left _) (h.right _) this
    | succ n ih =>
      intro hn
      have c := ih (fun h' hs => by
        rcases ho _ hs with e | e
        · have e' : ((n + 2 : ℕ) : ZMod m) = ((0 : ℕ) : ZMod m) := by push_cast; linear_combination e
          have := cast _ (by omega) _ (by omega) e'; omega
        · have e' : ((n + 1 : ℕ) : ZMod m) = ((0 : ℕ) : ZMod m) := by push_cast; linear_combination e
          have := cast _ (by omega) _ (by omega) e'; omega) (by omega)
      have a : o + 2 + ((n + 1 : ℕ) : ZMod m) = o + 2 + n + 1 := by push_cast; ring
      have := non hn
      rw [a] at this ⊢
      exact c.snoc (fun e => n1 (by linear_combination h.rays e)) (h.left _) (h.right _) this
  have c := ch (m - 3) (by omega)
  have e : o + 2 + ((m - 3 : ℕ) : ZMod m) + 1 = o := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]; push_cast; ring
  have e' : o + 2 + ((m - 3 : ℕ) : ZMod m) = o - 1 := by linear_combination e
  rw [e, e'] at c
  have hb := h.right o
  have hc := h.right (o + 1)
  rw [show o + 1 + 1 = o + 2 by ring] at hc
  exact hr.no_frame c (x := v (o + 1)) (y := v o) (B := F (o + 1)) (fun k => n1 (by linear_combination h.rays k))
    (fun k => n1 (by linear_combination -(h.rays k))) (fun k => n1 (by linear_combination h.rays k)) hc (h.left o) (h.left (o + 1)) hb
end

/-! ### Paths in the graph of kept incidences -/

variable {K : V → Φ → Prop}

/-- At most one kept incidence of each class. -/
structure Thin (mem : V → Φ → Prop) (S : Φ → Φ → Prop) (K : V → Φ → Prop) : Prop where
  sub : ∀ v F, K v F → mem v F
  only : ∀ v F G, K v F → K v G → S F G → F = G

theorem Thin.walk (hK : Thin mem S K) {c d : V ⊕ Φ} (p : (keptGraph K).Walk c d) : p.IsPath → ∀ F, d = .inr F →
    (∀ G, c = .inr G → G = F ∨ ∃ a b, .inl a ∈ p.support ∧ .inl b ∈ p.support ∧ Chain mem S a b G F) ∧
    (∀ z, c = .inl z → ∃ G, K z G ∧ .inr G ∈ p.support ∧
      (G = F ∨ ∃ a b, .inl a ∈ p.support ∧ a ≠ z ∧ .inl b ∈ p.support ∧ Chain mem S a b G F)) := by
  induction p with
  | nil =>
    rintro - F rfl
    exact ⟨fun G h => Or.inl (Sum.inr.inj h).symm, fun z h => by cases h⟩
  | @cons c c' d h p ih =>
    intro hp F hF
    rw [Walk.cons_isPath_iff] at hp
    obtain ⟨ih1, ih2⟩ := ih hp.1 F hF
    have up : ∀ u, u ∈ p.support → u ∈ (Walk.cons h p).support := fun u hu => by
      rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hu
    constructor
    · rintro G rfl
      rcases c' with z | G'
      · obtain ⟨G', k1, k2, k3⟩ := ih2 z rfl
        have k0 : K z G := h
        have ne : ¬S G G' := fun e => hp.2 (hK.only z G G' k0 k1 e ▸ k2)
        have hz := up _ p.start_mem_support
        right
        rcases k3 with rfl | ⟨a, b, a1, a2, a3, a4⟩
        · exact ⟨z, z, hz, hz, .one (hK.sub _ _ k0) (hK.sub _ _ k1) ne⟩
        · exact ⟨z, b, hz, up _ a3, a4.cons a2.symm (hK.sub _ _ k0) (hK.sub _ _ k1) ne⟩
      · exact h.elim
    · rintro z rfl
      rcases c' with z' | G
      · exact h.elim
      · refine ⟨G, h, up _ p.start_mem_support, ?_⟩
        rcases ih1 G rfl with e | ⟨a, b, a1, a2, a3⟩
        · exact Or.inl e
        · exact Or.inr ⟨a, b, up _ a1, fun e => hp.2 (e ▸ a1), up _ a2, a3⟩

section
variable (hr : Rigid mem S) (hK : Thin mem S K)
include hr hK

/-- A frame whose incidence with `v` is left out is not in the tree of `v`. -/
theorem Thin.left_out {v : V} {F : Φ} (h : mem v F) (hn : ¬K v F) : ¬(keptGraph K).Reachable (.inl v) (.inr F) := by
  rintro ⟨p⟩
  classical
  obtain ⟨G, k1, -, k⟩ := (hK.walk p.bypass p.bypass_isPath F rfl).2 v rfl
  rcases k with rfl | ⟨a, b, -, k3, -, k5⟩
  · exact hn k1
  · exact hr.no_pivot k5 k3.symm (hK.sub _ _ k1) h

/-- Two frames whose incidences with `v` are left out are in different trees. -/
theorem Thin.left_out_two {v : V} {F G : Φ} (h : mem v F) (hn : ¬K v F) (h' : mem v G) (hne : F ≠ G) :
    ¬(keptGraph K).Reachable (.inr F) (.inr G) := by
  rintro ⟨p⟩
  classical
  rcases (hK.walk p.bypass p.bypass_isPath G rfl).1 F rfl with e | ⟨a, b, a1, a2, a3⟩
  · exact hne e
  · refine hr.no_pivot a3 (v := v) ?_ h h'
    rintro rfl
    exact hK.left_out hr h hn ⟨(p.bypass.takeUntil _ a1).reverse⟩

omit hr in
/-- **Two different frames in one tree are never in the same class**, whether or not they have a ray in common (used in 080c, section 1). -/
theorem Thin.same_tree (hr : Rigid mem S) {F G : Φ} (h : (keptGraph K).Reachable (.inr F) (.inr G)) (hs : S F G) : F = G := by
  obtain ⟨p⟩ := h
  classical
  rcases (hK.walk p.bypass p.bypass_isPath G rfl).1 F rfl with e | ⟨a, b, -, -, c⟩
  · exact e
  · exact absurd hs (hr.closed _ _ _ _ c)

/-- **The kept incidences form a forest.** -/
theorem Thin.acyclic : (keptGraph K).IsAcyclic := by
  classical
  have key : ∀ v F, K v F → ¬((keptGraph K) \ fromEdgeSet {s(.inl v, .inr F)}).Reachable (.inl v) (.inr F) := by
    intro v F h hreach
    let K' : V → Φ → Prop := fun w G => K w G ∧ ¬(w = v ∧ G = F)
    have hK' : Thin mem S K' := ⟨fun w G k => hK.sub w G k.1, fun w G G' k k' => hK.only w G G' k.1 k'.1⟩
    refine hK'.left_out hr (hK.sub v F h) (fun k => k.2 ⟨rfl, rfl⟩) (hreach.mono ?_)
    rintro (a | a) (b | b) hab
    · exact hab.1.elim
    · refine ⟨hab.1, fun e => hab.2 ?_⟩
      rw [fromEdgeSet_adj]; exact ⟨by rw [e.1, e.2]; rfl, by simp⟩
    · refine ⟨hab.1, fun e => hab.2 ?_⟩
      rw [fromEdgeSet_adj]; exact ⟨by rw [e.1, e.2]; exact Sym2.eq_swap, by simp⟩
    · exact hab.1.elim
  rw [isAcyclic_iff_forall_adj_isBridge]
  rintro (a | a) (b | b) h
  · exact h.elim
  · exact isBridge_iff.2 (key a b h)
  · rw [Sym2.eq_swap]; exact isBridge_iff.2 (key b a h)
  · exact h.elim

/-- **Two rays of a frame `B` have only the tree of `B` in common.** -/
theorem Thin.cross {x y : V} {B : Φ} (hxy : x ≠ y) (h3 : mem x B) (h4 : mem y B) : ∀ (n : ℕ) (F G : Φ) (p : (keptGraph K).Walk (.inr F) (.inr G)),
    p.length = n → mem x F → mem y G → (keptGraph K).Reachable (.inr F) (.inr B) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F G p hn h1 h2
  by_contra hB
  by_cases hx : .inl x ∈ p.support
  · have hl := p.length_dropUntil_le hx
    generalize p.dropUntil _ hx = q at hl
    have hF : (keptGraph K).Reachable (.inr F) (.inl x) := ⟨p.takeUntil _ hx⟩
    cases q with
    | cons h q =>
      rename_i c
      rcases c with c | F'
      · exact h.elim
      · rw [Walk.length_cons] at hl
        exact hB ((hF.trans h.reachable).trans (ih q.length (by omega) F' G q rfl (hK.sub _ _ h) h2))
  by_cases hy : .inl y ∈ p.support
  · have hl := p.length_takeUntil_le hy
    have hl' : (p.takeUntil _ hy).reverse.length = (p.takeUntil _ hy).length := Walk.length_reverse _
    generalize (p.takeUntil _ hy).reverse = q at hl'
    cases q with
    | cons h q =>
      rename_i c
      rcases c with c | G'
      · exact h.elim
      · rw [Walk.length_cons] at hl'
        exact hB (ih q.reverse.length (by rw [Walk.length_reverse]; omega) F G' q.reverse rfl h1 (hK.sub _ _ h))
  rcases (hK.walk p.bypass p.bypass_isPath G rfl).1 F rfl with e | ⟨a, b, a1, a2, a3⟩
  · subst e
    have : F = B := by
      by_contra hne
      exact hxy (hr.once F B hne x y h1 h3 h2 h4)
    subst this; exact hB (Reachable.refl _)
  · refine hr.no_frame a3 hxy ?_ ?_ h1 h2 h3 h4
    · rintro rfl; exact hx (p.support_bypass_subset a1)
    · rintro rfl; exact hy (p.support_bypass_subset a2)

end

/-! ### Counting -/

section Count
open Classical

variable [Fintype Φ] {I : V → Φ → Φ → Prop}

theorem mem_framesAt {v : V} {F : Φ} : F ∈ framesAt mem v ↔ mem v F := by simp [framesAt]

/-- `I` is the relation `S` for the frames at one ray. -/
def Agrees (mem : V → Φ → Prop) (S : Φ → Φ → Prop) (I : V → Φ → Φ → Prop) : Prop := ∀ v F G, mem v F → mem v G → (I v F G ↔ S F G)

omit [Fintype Φ] in
theorem Selection.thin (hI : Agrees mem S I) (hK : Selection mem I K) : Thin mem S K :=
  ⟨hK.sub, fun v F G h h' s => hK.only v F G h h' ((hI v F G (hK.sub _ _ h) (hK.sub _ _ h')).2 s)⟩

/-- `p_v` is the number of kept frames at `v`. -/
theorem classes_card (he : Equivalence S) (hI : Agrees mem S I) (hK : Selection mem I K) (v : V) :
    ((framesAt mem v).image (classAt mem I v)).card = (framesAt K v).card := by
  have cl : ∀ F G, mem v F → mem v G → (classAt mem I v F = classAt mem I v G ↔ S F G) := by
    intro F G hF hG
    constructor
    · intro e
      have : G ∈ classAt mem I v F := by
        rw [e]; exact Finset.mem_filter.2 ⟨mem_framesAt.2 hG, (hI v G G hG hG).2 (he.refl _)⟩
      exact (hI v F G hF hG).1 (Finset.mem_filter.1 this).2
    · intro s
      ext H
      simp only [classAt, Finset.mem_filter, mem_framesAt]
      refine and_congr_right fun hH => ?_
      rw [hI v F H hF hH, hI v G H hG hH]
      exact ⟨fun k => he.trans (he.symm s) k, fun k => he.trans s k⟩
  have : (framesAt mem v).image (classAt mem I v) = (framesAt K v).image (classAt mem I v) := by
    ext c
    simp only [Finset.mem_image, mem_framesAt]
    constructor
    · rintro ⟨F, hF, rfl⟩
      obtain ⟨G, k1, k2⟩ := hK.one v F hF
      have hG := hK.sub _ _ k1
      exact ⟨G, k1, (cl G F hG hF).2 (he.symm ((hI v F G hF hG).1 k2))⟩
    · rintro ⟨F, hF, rfl⟩; exact ⟨F, hK.sub _ _ hF, rfl⟩
  rw [this, Finset.card_image_of_injOn]
  intro F hF G hG e
  have hF := mem_framesAt.1 hF
  have hG := mem_framesAt.1 hG
  exact (hK.thin hI).only v F G hF hG ((cl F G (hK.sub _ _ hF) (hK.sub _ _ hG)).1 e)

/-- `δ_v` is the number of incidences of `v` that are left out. -/
theorem delta_eq (he : Equivalence S) (hI : Agrees mem S I) (hK : Selection mem I K) (v : V) :
    delta mem I v = (framesAt mem v \ framesAt K v).card ∧ delta mem I v + (framesAt K v).card = (framesAt mem v).card := by
  have sub : framesAt K v ⊆ framesAt mem v := fun F hF => mem_framesAt.2 (hK.sub _ _ (mem_framesAt.1 hF))
  have a := Finset.card_sdiff_add_card_eq_card sub
  have b := classes_card he hI hK v
  unfold delta
  rw [b]; omega

variable [Fintype V] (hr : Rigid mem S) (hI : Agrees mem S I) (hK : Selection mem I K)
include hr hI hK

/-- **Inequality (2)**: `1 + ∑_{v in B} δ_v ≤ t` for every frame `B`. -/
theorem frame_bound (B : Φ) : 1 + ∑ v with mem v B, delta mem I v ≤ trees K := by
  have hT := hK.thin hI
  let comp : V ⊕ Φ → (keptGraph K).ConnectedComponent := (keptGraph K).connectedComponentMk
  have ceq : ∀ a b, comp a = comp b ↔ (keptGraph K).Reachable a b := fun a b => ConnectedComponent.eq
  let L : V → Finset (keptGraph K).ConnectedComponent := fun v => (framesAt mem v).image fun F => comp (.inr F)
  have card : ∀ v, mem v B → delta mem I v = ((L v).erase (comp (.inr B))).card := by
    intro v hv
    have h1 : L v = insert (comp (.inl v)) ((framesAt mem v \ framesAt K v).image fun F => comp (.inr F)) := by
      ext c
      simp only [L, Finset.mem_image, Finset.mem_insert, Finset.mem_sdiff, mem_framesAt]
      constructor
      · rintro ⟨F, hF, rfl⟩
        by_cases k : K v F
        · exact Or.inl ((ceq _ _).2 (Adj.reachable (show (keptGraph K).Adj (.inr F) (.inl v) from k)))
        · exact Or.inr ⟨F, ⟨hF, k⟩, rfl⟩
      · rintro (rfl | ⟨F, hF, rfl⟩)
        · obtain ⟨G, k, -⟩ := hK.one v B hv
          exact ⟨G, hK.sub _ _ k, (ceq _ _).2 (Adj.reachable (show (keptGraph K).Adj (.inr G) (.inl v) from k))⟩
        · exact ⟨F, hF.1, rfl⟩
    have h2 : (L v).card = delta mem I v + 1 := by
      rw [h1, Finset.card_insert_of_notMem, Finset.card_image_of_injOn, (delta_eq hr.equiv hI hK v).1]
      · intro F hF G hG e
        by_contra hne
        simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, mem_framesAt] at hF hG
        exact hT.left_out_two hr hF.1 hF.2 hG.1 hne ((ceq _ _).1 e)
      · intro h
        obtain ⟨F, hF, e⟩ := Finset.mem_image.1 h
        simp only [Finset.mem_sdiff, mem_framesAt] at hF
        exact hT.left_out hr hF.1 hF.2 ((ceq _ _).1 e.symm)
    rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem _ (mem_framesAt.2 hv)), h2]; rfl
  have dis : ∀ v ∈ Finset.univ.filter (mem · B), ∀ w ∈ Finset.univ.filter (mem · B), v ≠ w →
      Disjoint ((L v).erase (comp (.inr B))) ((L w).erase (comp (.inr B))) := by
    intro v hv w hw hvw
    rw [Finset.disjoint_left]
    intro c h1 h2
    obtain ⟨a1, a2⟩ := Finset.mem_erase.1 h1
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 a2
    obtain ⟨G, hG, e⟩ := Finset.mem_image.1 (Finset.mem_erase.1 h2).2
    obtain ⟨p⟩ := (ceq _ _).1 e.symm
    exact a1 ((ceq _ _).2 (hT.cross hr hvw (Finset.mem_filter.1 hv).2 (Finset.mem_filter.1 hw).2 _ F G p rfl (mem_framesAt.1 hF)
      (mem_framesAt.1 hG)))
  have : ∑ v with mem v B, delta mem I v = ((Finset.univ.filter (mem · B)).biUnion fun v => (L v).erase (comp (.inr B))).card := by
    rw [Finset.card_biUnion dis]
    exact Finset.sum_congr rfl fun v hv => card v (Finset.mem_filter.1 hv).2
  rw [this, trees, Nat.card_eq_fintype_card, ← Finset.card_univ, add_comm, ← Finset.card_erase_add_one (Finset.mem_univ (comp (.inr B)))]
  refine Nat.add_le_add_right (Finset.card_le_card fun c hc => ?_) 1
  obtain ⟨v, -, h⟩ := Finset.mem_biUnion.1 hc
  exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 h).1, Finset.mem_univ _⟩

end Count

/-- A selection exists. -/
theorem exists_selection {I : V → Φ → Φ → Prop} (he : Equivalence S) (hI : Agrees mem S I) : ∃ K, Selection mem I K := by
  classical
  let s : V → Setoid Φ := fun v => ⟨fun F G => (F = G ∨ mem v F ∧ mem v G ∧ S F G), fun F => Or.inl rfl, by
    rintro F G (rfl | ⟨a, b, c⟩)
    exacts [Or.inl rfl, Or.inr ⟨b, a, he.symm c⟩], by
    rintro F G H (rfl | ⟨a, b, c⟩) (rfl | ⟨a', b', c'⟩)
    exacts [Or.inl rfl, Or.inr ⟨a', b', c'⟩, Or.inr ⟨a, b, c⟩, Or.inr ⟨a, b', he.trans c c'⟩]⟩
  have out : ∀ v F, (s v).r (Quotient.out (Quotient.mk (s v) F)) F := fun v F => Quotient.exact (Quotient.out_eq _)
  refine ⟨fun v F => mem v F ∧ F = Quotient.out (Quotient.mk (s v) F), fun v F h => h.1, fun v F h => ?_, fun v F G h h' i => ?_⟩
  · refine ⟨Quotient.out (Quotient.mk (s v) F), ⟨?_, ?_⟩, ?_⟩
    · rcases out v F with e | ⟨a, -, -⟩
      · rw [e]; exact h
      · exact a
    · congr 1; exact (Quotient.out_eq _).symm
    · rcases out v F with e | ⟨a, -, c⟩
      · rw [e]; exact (hI v F F h h).2 (he.refl _)
      · exact (hI v _ _ h a).2 (he.symm c)
  · rw [h.2, h'.2]
    congr 1
    exact Quotient.sound (Or.inr ⟨h.1, h'.1, (hI v F G h.1 h'.1).1 i⟩)

end IntegralTurns
