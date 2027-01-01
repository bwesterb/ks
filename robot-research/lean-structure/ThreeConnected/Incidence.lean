import ThreeConnected.Transfer

/-! # The suppressed graph `K` of bases and retained rays (math-model 108c, sections 2 and 4) -/

open scoped Classical
open Finset CompletedPairs

namespace ThreeConnected

variable {V : Type} [Fintype V] {G : SimpleGraph V} {B : Finset (Finset V)}

/-- **The vertices of `K`**: the original bases, and the retained rays, those in at least three frames. -/
abbrev KV (G : SimpleGraph V) (B : Finset (Finset V)) := {f : Frame G B // f.1 ∈ B} ⊕ {r : V // 3 ≤ #(star G B r)}

/-- **The five kinds of links** (section 2), in the order of the table.  Two bases: an ordinary ray in both; or a private ray in each, the two at a right angle.  A base and a retained ray: the
ray is in the base; or a private ray of the base is an extra neighbour of it.  Two retained rays: an extra pair. -/
def Link (G : SimpleGraph V) (B : Finset (Finset V)) : KV G B → KV G B → Prop
  | .inl U, .inl W => U ≠ W ∧ ((∃ r, #(star G B r) = 2 ∧ r ∈ U.1.1 ∧ r ∈ W.1.1) ∨
      ∃ u w, #(star G B u) = 2 ∧ #(star G B w) = 2 ∧ u ∈ U.1.1 ∧ w ∈ W.1.1 ∧ Extra G B u w)
  | .inl U, .inr r => r.1 ∈ U.1.1 ∨ ∃ u, #(star G B u) = 2 ∧ u ∈ U.1.1 ∧ Extra G B u r
  | .inr r, .inl U => r.1 ∈ U.1.1 ∨ ∃ u, #(star G B u) = 2 ∧ u ∈ U.1.1 ∧ Extra G B u r
  | .inr r, .inr s => Extra G B r s

/-- **The graph `K`.** -/
def KG (G : SimpleGraph V) (B : Finset (Finset V)) : SimpleGraph (KV G B) where
  Adj := Link G B
  symm := ⟨fun a b h => by
    rcases a with U | r <;> rcases b with W | s
    · obtain ⟨n, ⟨r, h⟩ | ⟨u, w, h1, h2, h3, h4, h5⟩⟩ := h
      exacts [⟨n.symm, Or.inl ⟨r, h.1, h.2.2, h.2.1⟩⟩, ⟨n.symm, Or.inr ⟨w, u, h2, h1, h4, h3, h5.symm⟩⟩]
    · exact h
    · exact h
    · exact Extra.symm h⟩
  loopless := ⟨fun a h => by
    rcases a with U | r
    exacts [h.1 rfl, h.1.ne rfl]⟩

/-! ### `K` is simple: no loops, no double links -/

theorem no_tri (S : Sys G B) {a b c : V} (ab : Extra G B a b) (bc : G.Adj b c) (ac : G.Adj a c) : False := by
  obtain ⟨t, ht, h1, h2, -⟩ := S.all a b c ab.1 bc ac
  exact ab.2 t ht h1 h2

/-- **Two bases have at most one link** (of whatever kind), and a base has no link to itself. -/
theorem simple_bases (S : Sys G B) {U W : Finset V} (hU : U ∈ B) (hW : W ∈ B) :
    (∀ u ∈ U, ∀ w ∈ U, ¬Extra G B u w) ∧ (U ≠ W → (∀ r ∈ U, r ∈ W → ∀ s ∈ U, s ∈ W → r = s) ∧ (∀ r ∈ U, r ∈ W → ∀ u ∈ U, ∀ w ∈ W, ¬Extra G B u w) ∧
      ∀ u ∈ U, ∀ w ∈ W, Extra G B u w → ∀ u' ∈ U, ∀ w' ∈ W, Extra G B u' w' → u = u' ∧ w = w') := by
  refine ⟨fun u hu w hw e => e.2 U hU hu hw, fun n => ⟨fun r h1 h2 s h3 h4 => ?_, fun r h1 h2 u hu w hw e => ?_, fun u hu w hw e u' hu' w' hw' e' => ?_⟩⟩
  · by_contra k; exact n (S.eq hU hW k h1 h3 h2 h4)
  · have ru : u ≠ r := fun q => e.2 W hW (q ▸ h2) hw
    have rw' : w ≠ r := fun q => e.2 U hU hu (q ▸ h1)
    exact no_tri S e ((S.clique W hW).2 w hw r h2 rw') ((S.clique U hU).2 u hu r h1 ru)
  · have a1 : u ≠ w' := fun q => e.2 W hW (q ▸ hw') hw
    have a2 : w ≠ u' := fun q => e.2 U hU hu (q ▸ hu')
    by_cases k : u = u'
    · refine ⟨k, ?_⟩
      by_contra l
      exact no_tri S e ((S.clique W hW).2 w hw w' hw' l) (k ▸ e'.1)
    by_cases l : w = w'
    · exact absurd (l ▸ e'.1.symm : G.Adj w u') fun z => no_tri S e z ((S.clique U hU).2 u hu u' hu' k)
    · exact absurd (S.sq u w w' u' a1 a2 e.1 ((S.clique W hW).2 w hw w' hw' l) e'.1.symm ((S.clique U hU).2 u' hu' u hu (Ne.symm k))) id

/-- **A base and a ray have at most one link.** -/
theorem simple_ray (S : Sys G B) {U : Finset V} (hU : U ∈ B) (r : V) : (r ∈ U → ∀ u ∈ U, ¬Extra G B u r) ∧ ∀ u ∈ U, Extra G B u r → ∀ u' ∈ U, Extra G B u' r → u = u' := by
  refine ⟨fun h u hu e => e.2 U hU hu h, fun u hu e u' hu' e' => ?_⟩
  by_contra k
  exact no_tri S e e'.1.symm ((S.clique U hU).2 u hu u' hu' k)

/-! ### The cuts of `K` -/

/-- A ray in two frames has at most one extra neighbour; with one it is in only one base. -/
theorem one_extra (S : Sys G B) (Cr : Critical G B) {r : V} (k : #(star G B r) = 2) {y : V} (e : Extra G B r y) : (∀ y', Extra G B r y' → y = y') ∧ mul B r = 1 := by
  rw [S.k_eq] at k
  have c := Cr.covered r
  have p : 1 ≤ ext G B r := card_pos.2 ⟨y, mem_filter.2 ⟨mem_univ _, e⟩⟩
  exact ⟨fun y' e' => card_le_one.1 (by omega : ext G B r ≤ 1) y (mem_filter.2 ⟨mem_univ _, e⟩) y' (mem_filter.2 ⟨mem_univ _, e'⟩), by omega⟩

theorem one_base {r : V} (m : mul B r = 1) {U W : Finset V} (hU : U ∈ B) (hW : W ∈ B) (rU : r ∈ U) (rW : r ∈ W) : U = W :=
  card_le_one.1 m.le U (mem_filter.2 ⟨hU, rU⟩) W (mem_filter.2 ⟨hW, rW⟩)

/-- **The anchors of a ray**: the vertices of `K` whose side it follows. -/
def Anc (G : SimpleGraph V) (B : Finset (Finset V)) (r : V) : KV G B → Prop
  | .inl U => r ∈ U.1.1 ∨ ∃ y, #(star G B r) = 2 ∧ #(star G B y) = 2 ∧ y ∈ U.1.1 ∧ Extra G B r y
  | .inr s => s.1 = r ∨ (#(star G B r) = 2 ∧ Extra G B r s)

/-- Anchors of a ray in two frames are linked or equal. -/
theorem anc_link (S : Sys G B) (Cr : Critical G B) {r : V} (k : #(star G B r) = 2) {v w : KV G B} (hv : Anc G B r v) (hw : Anc G B r w) : v = w ∨ (KG G B).Adj v w := by
  rcases v with U | s <;> rcases w with W | t
  · by_cases n : U = W
    · exact Or.inl (by rw [n])
    refine Or.inr ?_
    rcases hv with hv | ⟨y, -, ky, yU, e⟩ <;> rcases hw with hw | ⟨z, -, kz, zW, e'⟩
    · exact ⟨n, Or.inl ⟨r, k, hv, hw⟩⟩
    · exact ⟨n, Or.inr ⟨r, z, k, kz, hv, zW, e'⟩⟩
    · exact ⟨n, Or.inr ⟨y, r, ky, k, yU, hw, e.symm⟩⟩
    · obtain rfl := (one_extra S Cr k e).1 z e'
      exact absurd (Subtype.ext (Subtype.ext (one_base (one_extra S Cr ky e.symm).2 U.2 W.2 yU zW))) n
  · rcases hw with hw | ⟨-, e'⟩
    · have := t.2; rw [hw] at this; omega
    rcases hv with hv | ⟨y, -, ky, yU, e⟩
    · exact Or.inr (Or.inr ⟨r, k, hv, e'⟩)
    · have := (one_extra S Cr k e).1 _ e'
      have q := t.2; rw [← this] at q; omega
  · rcases hv with hv | ⟨-, e'⟩
    · have := s.2; rw [hv] at this; omega
    rcases hw with hw | ⟨y, -, ky, yU, e⟩
    · exact Or.inr (Or.inr ⟨r, k, hw, e'⟩)
    · have := (one_extra S Cr k e).1 _ e'
      have q := s.2; rw [← this] at q; omega
  · rcases hv with hv | ⟨-, e⟩
    · have := s.2; rw [hv] at this; omega
    rcases hw with hw | ⟨-, e'⟩
    · have := t.2; rw [hw] at this; omega
    exact Or.inl (congrArg Sum.inr (Subtype.ext ((one_extra S Cr k e).1 _ e')))

/-- **Result 2 of 108c, in general**: a cut of `K` by at most two vertices occurs only with 31 rays; it is by two retained rays not at a right angle, which are a cut of `G` too. -/
theorem cut_incidence (S : Sys G B) (Cr : Critical G B) (C : CutRule G B) {D P Q : Finset (KV G B)} (c : #D ≤ 2) (h : Sep (KG G B) D P Q) :
    Fintype.card V = 31 ∧ ∃ p q : {r : V // 3 ≤ #(star G B r)}, p ≠ q ∧ D = {.inr p, .inr q} ∧ ¬G.Adj p q ∧ ∃ A A', Sep G {p.1, q.1} A A' := by
  let R0 : Finset V := univ.filter fun r => ∃ k, (Sum.inr ⟨r, k⟩ : KV G B) ∈ D
  let F : Finset (Frame G B) := univ.filter fun f => ∃ k, (Sum.inl ⟨f, k⟩ : KV G B) ∈ D
  have mR : ∀ r, r ∈ R0 ↔ ∃ k, (Sum.inr ⟨r, k⟩ : KV G B) ∈ D := fun r => by simp only [R0, mem_filter, mem_univ, true_and]
  have mF : ∀ f, f ∈ F ↔ ∃ k, (Sum.inl ⟨f, k⟩ : KV G B) ∈ D := fun f => by simp only [F, mem_filter, mem_univ, true_and]
  have cD : #R0 + #F = #D := by
    have inj : Function.Injective (Sum.map Subtype.val Subtype.val : KV G B → Frame G B ⊕ V) := Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩
    have e : F.disjSum R0 = D.image (Sum.map Subtype.val Subtype.val) := by
      ext z
      rcases z with f | r
      · simp only [inl_mem_disjSum, mF, mem_image, Sum.exists, Sum.map_inl, Sum.inl.injEq, Sum.map_inr, reduceCtorEq, and_false, exists_false, or_false, Subtype.exists, exists_and_right, exists_eq_right]
      · simp only [inr_mem_disjSum, mR, mem_image, Sum.exists, Sum.map_inl, Sum.inr.injEq, Sum.map_inr, reduceCtorEq, and_false, exists_false, false_or, Subtype.exists, exists_and_right, exists_eq_right]
    have := congrArg card e
    rw [card_disjSum, card_image_of_injective _ inj] at this
    omega
  -- every ray off `R0` follows one side
  have side : ∀ {P Q : Finset (KV G B)}, Sep (KG G B) D P Q → ∀ r, r ∉ R0 → ∀ v ∈ P, Anc G B r v → ∀ w ∈ Q, ¬Anc G B r w := by
    intro P Q h r hr v hv av w hw aw
    have nvw : v ≠ w := fun e => disjoint_left.1 h.ab hv (e ▸ hw)
    have k2 := Cr.k_ge S r
    by_cases k : #(star G B r) = 2
    · rcases anc_link S Cr k av aw with e | e
      exacts [nvw e, h.edge v hv w hw e]
    · have k3 : 3 ≤ #(star G B r) := by omega
      have link : ∀ v : KV G B, Anc G B r v → v = .inr ⟨r, k3⟩ ∨ (KG G B).Adj v (.inr ⟨r, k3⟩) := fun v av => by
        rcases v with U | s
        · rcases av with av | ⟨_, e, -⟩
          · exact Or.inr (Or.inl av)
          · exact absurd e k
        · rcases av with av | ⟨e, -⟩
          · exact Or.inl (congrArg Sum.inr (Subtype.ext av))
          · exact absurd e k
      rcases h.cover (.inr ⟨r, k3⟩) with q | q | q
      · exact hr ((mR r).2 ⟨k3, q⟩)
      · rcases link w aw with e | e
        · exact disjoint_left.1 h.ab q (e ▸ hw)
        · exact h.edge _ q w hw e.symm
      · rcases link v av with e | e
        · exact disjoint_left.1 h.ab hv (e ▸ q)
        · exact h.edge v hv _ q e
  let A' : Finset V := univ.filter fun r => r ∉ R0 ∧ ∃ v ∈ Q, Anc G B r v
  let A : Finset V := univ.filter fun r => r ∉ R0 ∧ ¬∃ v ∈ Q, Anc G B r v
  have mA' : ∀ r, r ∈ A' ↔ r ∉ R0 ∧ ∃ v ∈ Q, Anc G B r v := fun r => by simp only [A', mem_filter, mem_univ, true_and]
  have mA : ∀ r, r ∈ A ↔ r ∉ R0 ∧ ¬∃ v ∈ Q, Anc G B r v := fun r => by simp only [A, mem_filter, mem_univ, true_and]
  have ab : Disjoint A A' := disjoint_left.2 fun r h1 h2 => ((mA r).1 h1).2 ((mA' r).1 h2).2
  -- a right angle between the groups is in a deleted base
  have cross : ∀ a ∈ A, ∀ b ∈ A', G.Adj a b → ∃ f ∈ F, a ∈ f.1 ∧ b ∈ f.1 := by
    intro a ha b hb k
    obtain ⟨a0, na⟩ := (mA a).1 ha
    obtain ⟨b0, v, hv, bv⟩ := (mA' b).1 hb
    -- an anchor of both, not deleted, would be in `Q`
    have both : ∀ w : KV G B, w ∉ D → Anc G B b w → Anc G B a w → False := fun w w1 w2 w3 => by
      rcases h.cover w with q | q | q
      exacts [w1 q, side h b b0 w q w2 v hv bv, na ⟨w, q, w3⟩]
    obtain ⟨-, f, af, bf⟩ := (S.adj_iff a b).1 k
    rcases mem_union.1 f.2 with fB | fE
    · by_cases q : (Sum.inl ⟨f, fB⟩ : KV G B) ∈ D
      · exact ⟨f, (mF f).2 ⟨fB, q⟩, af, bf⟩
      · exact (both _ q (Or.inl bf) (Or.inl af)).elim
    · exfalso
      have e := (added_pair fE k.ne af bf).1
      have ka := Cr.k_ge S a; have kb := Cr.k_ge S b
      by_cases a3 : 3 ≤ #(star G B a)
      · have aD : (Sum.inr ⟨a, a3⟩ : KV G B) ∉ D := fun q => a0 ((mR a).2 ⟨a3, q⟩)
        by_cases b3 : 3 ≤ #(star G B b)
        · have bD : (Sum.inr ⟨b, b3⟩ : KV G B) ∉ D := fun q => b0 ((mR b).2 ⟨b3, q⟩)
          rcases h.cover (.inr ⟨b, b3⟩) with q | q | q
          · exact bD q
          · exact side h b b0 _ q (Or.inl rfl) v hv bv
          · rcases h.cover (.inr ⟨a, a3⟩) with z | z | z
            · exact aD z
            · exact h.edge _ z _ q e
            · exact na ⟨_, z, Or.inl rfl⟩
        · exact both _ aD (Or.inr ⟨by omega, e.symm⟩) (Or.inl rfl)
      · by_cases b3 : 3 ≤ #(star G B b)
        · exact both (.inr ⟨b, b3⟩) (fun q => b0 ((mR b).2 ⟨b3, q⟩)) (Or.inl rfl) (Or.inr ⟨by omega, e⟩)
        · have ea := one_extra S Cr (by omega : #(star G B a) = 2) e
          have eb := one_extra S Cr (by omega : #(star G B b) = 2) e.symm
          refine na ⟨v, hv, ?_⟩
          rcases v with U | s
          · rcases bv with bU | ⟨y, -, -, yU, e'⟩
            · exact Or.inr ⟨b, by omega, by omega, bU, e⟩
            · exact Or.inl ((eb.1 y e').symm ▸ yU)
          · rcases bv with bs | ⟨-, e'⟩
            · have := s.2; rw [bs] at this; omega
            · have := s.2; rw [← eb.1 _ e'] at this; omega
  -- each group has more rays than bases are deleted
  have big : ∀ {P Q : Finset (KV G B)}, Sep (KG G B) D P Q → ∀ X : Finset V, (∀ r, r ∉ R0 → (∃ v ∈ P, Anc G B r v) → r ∈ X) → #F < #X := by
    intro P Q h X hX
    have stay : ∀ v ∈ P, ∀ w, (KG G B).Adj v w → w ∉ D → w ∈ P := fun v hv w a n => by
      rcases h.cover w with q | q | q
      exacts [absurd q n, q, absurd a (h.edge v hv w q)]
    by_cases hb : ∃ U, (Sum.inl U : KV G B) ∈ P
    · obtain ⟨U, hU⟩ := hb
      have sub : U.1.1 \ R0 ⊆ X := fun r hr => hX r (mem_sdiff.1 hr).2 ⟨_, hU, Or.inl (mem_sdiff.1 hr).1⟩
      have := card_le_card sub
      have := le_card_sdiff R0 U.1.1
      rw [(S.clique _ U.2).1] at this
      omega
    · push Not at hb
      obtain ⟨a | a, ha⟩ := h.na
      · exact absurd ha (hb a)
      have a0 : a.1 ∉ R0 := fun q => by obtain ⟨_, q⟩ := (mR _).1 q; exact disjoint_left.1 h.da q ha
      have aX : a.1 ∈ X := hX _ a0 ⟨_, ha, Or.inl rfl⟩
      have del : ∀ U (hU : U ∈ B), (KG G B).Adj (.inr a) (.inl ⟨⟨U, mem_union_left _ hU⟩, hU⟩) → (⟨U, mem_union_left _ hU⟩ : Frame G B) ∈ F := fun U hU k => by
        by_contra n
        exact hb _ (stay _ ha _ k fun q => n ((mF _).2 ⟨hU, q⟩))
      have basesA : ∀ U (hU : U ∈ B), a.1 ∈ U → (⟨U, mem_union_left _ hU⟩ : Frame G B) ∈ F := fun U hU k => del U hU (Or.inl k)
      -- an extra neighbour belongs to the group, and its bases are deleted
      have ext1 : ∀ y, Extra G B a.1 y → y ∉ R0 → y ∈ X ∧ ∃ W, ∃ hW : W ∈ B, y ∈ W ∧ (⟨W, mem_union_left _ hW⟩ : Frame G B) ∈ F := fun y e y0 => by
        obtain ⟨W, hW⟩ := card_pos.1 (Cr.covered y)
        obtain ⟨WB, yW⟩ := mem_filter.1 hW
        have ky := Cr.k_ge S y
        by_cases y3 : 3 ≤ #(star G B y)
        · have yP : (Sum.inr ⟨y, y3⟩ : KV G B) ∈ P := stay _ ha _ e fun q => y0 ((mR y).2 ⟨y3, q⟩)
          refine ⟨hX y y0 ⟨_, yP, Or.inl rfl⟩, W, WB, yW, ?_⟩
          by_contra n
          exact hb _ (stay _ yP (.inl ⟨⟨W, mem_union_left _ WB⟩, WB⟩) (Or.inl yW) fun q => n ((mF _).2 ⟨WB, q⟩))
        · exact ⟨hX y y0 ⟨_, ha, Or.inr ⟨by omega, e.symm⟩⟩, W, WB, yW, del W WB (Or.inr ⟨y, by omega, yW, e.symm⟩)⟩
      have k3 := a.2
      rw [S.k_eq] at k3
      obtain ⟨U, hU⟩ := card_pos.1 (Cr.covered a.1)
      obtain ⟨UB, aU⟩ := mem_filter.1 hU
      have UF := basesA U UB aU
      have F1 : 1 ≤ #F := card_pos.2 ⟨_, UF⟩
      have mulF : mul B a.1 ≤ #F := by
        refine card_le_card_of_injOn (fun t => if ht : t ∈ B then (⟨t, mem_union_left _ ht⟩ : Frame G B) else ⟨U, mem_union_left _ UB⟩) (fun t ht => ?_) fun t ht s hs q => ?_
        · obtain ⟨t1, t2⟩ := mem_filter.1 ht
          simp only [dif_pos t1]; exact basesA t t1 t2
        · have t1 := (mem_filter.1 ht).1; have s1 := (mem_filter.1 hs).1
          simp only [dif_pos t1, dif_pos s1] at q
          exact congrArg Subtype.val q
      have E : ∀ y, y ∈ univ.filter (fun y => Extra G B a.1 y) ↔ Extra G B a.1 y := fun y => by simp only [mem_filter, mem_univ, true_and]
      by_cases F2 : #F = 1
      · obtain ⟨y, hy⟩ : ((univ.filter fun y => Extra G B a.1 y) \ R0).Nonempty := card_pos.1 (by
          have := le_card_sdiff R0 (univ.filter fun y => Extra G B a.1 y)
          have : 2 ≤ #(univ.filter fun y => Extra G B a.1 y) := by change 2 ≤ ext G B a.1; omega
          omega)
        obtain ⟨y1, y2⟩ := mem_sdiff.1 hy
        have e := (E y).1 y1
        rw [F2]
        exact one_lt_card.2 ⟨a.1, aX, y, (ext1 y e y2).1, e.1.ne⟩
      · exfalso
        have R00 : R0 = ∅ := card_eq_zero.1 (by omega)
        have all0 : ∀ y, y ∉ R0 := fun y => by rw [R00]; exact notMem_empty y
        -- the base of an extra neighbour is the other deleted one
        have other : ∀ y, Extra G B a.1 y → ∃ W, ∃ hW : W ∈ B, y ∈ W ∧ W ≠ U ∧ F = {⟨U, mem_union_left _ UB⟩, ⟨W, mem_union_left _ hW⟩} := fun y e => by
          obtain ⟨-, W, WB, yW, WF⟩ := ext1 y e (all0 y)
          have n : W ≠ U := fun q => e.2 U UB aU (q ▸ yW)
          refine ⟨W, WB, yW, n, (eq_of_subset_of_card_le (insert_subset UF (singleton_subset_iff.2 WF)) ?_).symm⟩
          rw [card_pair fun q => n (congrArg Subtype.val q).symm]; omega
        by_cases m2 : 2 ≤ mul B a.1
        · obtain ⟨y, hy⟩ := card_pos.1 (by change 1 ≤ ext G B a.1; omega : 0 < #(univ.filter fun y => Extra G B a.1 y))
          have e := (E y).1 hy
          obtain ⟨W, WB, yW, -, eF⟩ := other y e
          obtain ⟨U', hU', n'⟩ := exists_mem_ne (by omega : 1 < mul B a.1) U
          obtain ⟨U'B, aU'⟩ := mem_filter.1 hU'
          have q := basesA U' U'B aU'
          rw [eF] at q
          simp only [mem_insert, mem_singleton, Subtype.mk.injEq] at q
          rcases q with q | q
          exacts [n' q, e.2 U' U'B aU' (q ▸ yW)]
        · obtain ⟨y, hy, y', hy', yy'⟩ := one_lt_card.1 (by change 2 ≤ ext G B a.1; omega : 1 < #(univ.filter fun y => Extra G B a.1 y))
          have e := (E y).1 hy; have e' := (E y').1 hy'
          obtain ⟨W, WB, yW, n, eF⟩ := other y e
          obtain ⟨W', W'B, yW', n', eF'⟩ := other y' e'
          have q : (⟨W', mem_union_left _ W'B⟩ : Frame G B) ∈ F := by rw [eF']; simp
          rw [eF] at q
          simp only [mem_insert, mem_singleton, Subtype.mk.injEq] at q
          rcases q with q | q
          · exact n' q
          · exact no_tri S e ((S.clique W WB).2 y yW y' (q ▸ yW') yy') e'.1
  have cA : #F < #A := big h A fun r hr ⟨v, hv, av⟩ => (mA r).2 ⟨hr, fun ⟨w, hw, aw⟩ => side h r hr v hv av w hw aw⟩
  have cA' : #F < #A' := big h.symm A' fun r hr k => (mA' r).2 ⟨hr, k⟩
  have cover : ∀ w, w ∈ R0 ∨ w ∈ A ∨ w ∈ A' := fun w => by
    by_cases w0 : w ∈ R0
    · exact Or.inl w0
    by_cases w1 : ∃ v ∈ Q, Anc G B w v
    exacts [Or.inr (Or.inr ((mA' w).2 ⟨w0, w1⟩)), Or.inr (Or.inl ((mA w).2 ⟨w0, w1⟩))]
  have da : Disjoint R0 A := disjoint_left.2 fun r h1 h2 => ((mA r).1 h2).1 h1
  have db : Disjoint R0 A' := disjoint_left.2 fun r h1 h2 => ((mA' r).1 h2).1 h1
  obtain ⟨n31, F0, p, q, pq, eR, npq⟩ := transfer S C (by omega) cover da db ab cross cA cA'
  obtain ⟨p3, pD⟩ := (mR p).1 (by rw [eR]; simp)
  obtain ⟨q3, qD⟩ := (mR q).1 (by rw [eR]; simp)
  refine ⟨n31, ⟨p, p3⟩, ⟨q, q3⟩, fun e => pq (congrArg Subtype.val e), ?_, npq, A, A', eR ▸ ⟨cover, da, db, ab, fun a ha b hb k => ?_, card_pos.1 (by omega), card_pos.1 (by omega)⟩⟩
  · refine (eq_of_subset_of_card_le (insert_subset pD (singleton_subset_iff.2 qD)) ?_).symm
    rw [card_pair fun e => pq (congrArg Subtype.val (Sum.inr.inj e))]; exact c
  · obtain ⟨f, hf, -⟩ := cross a ha b hb k
    rw [F0] at hf; exact notMem_empty f hf

/-- **Result 2 of 108c**: with a number of rays other than 31, `K` is 3-vertex-connected. -/
theorem three_incidence (S : Sys G B) (Cr : Critical G B) (C : CutRule G B) (h4 : 4 ≤ #B) (n : Fintype.card V ≠ 31) : Three (KG G B) := by
  refine ⟨?_, fun D P Q c h => n (cut_incidence S Cr C c h).1⟩
  rw [← Fintype.card_coe] at h4
  exact h4.trans (Fintype.card_le_of_injective (fun t : B => (Sum.inl ⟨⟨t.1, mem_union_left _ t.2⟩, t.2⟩ : KV G B)) fun s t e =>
    Subtype.ext (congrArg (fun z => z.1.1) (Sum.inl.inj e)))

end ThreeConnected
