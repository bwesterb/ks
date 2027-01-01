import ThreeConnected.Transfer

/-! # The graph `H⁺` and its suppression (math-model 108c, sections 2 and 4) -/

open scoped Classical
open Finset CompletedPairs

namespace ThreeConnected

variable {V : Type} [Fintype V] {G : SimpleGraph V} {B : Finset (Finset V)}

/-- Another frame at every ray. -/
theorem another (S : Sys G B) (Cr : Critical G B) (f : Frame G B) {r : V} (_ : r ∈ f.1) : ∃ g, g ≠ f ∧ r ∈ g.1 := by
  obtain ⟨g, hg, n⟩ := exists_mem_ne (by have := Cr.k_ge S r; omega : 1 < #(star G B r)) f
  exact ⟨g, n, mem_star.1 hg⟩

/-- **Every frame meets at least as many others as it has rays**: at least two, and a base at least three. -/
theorem card_le_degree (S : Sys G B) (Cr : Critical G B) (f : Frame G B) : #f.1 ≤ (Hp G B).degree f := by
  have ex : ∀ r, ∃ g : Frame G B, r ∈ f.1 → g ≠ f ∧ r ∈ g.1 := fun r => by
    by_cases h : r ∈ f.1
    · obtain ⟨g, hg⟩ := another S Cr f h; exact ⟨g, fun _ => hg⟩
    · exact ⟨f, fun k => absurd k h⟩
  choose g hg using ex
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn g (fun r hr => ?_) fun r hr s hs e => ?_
  · have h := hg r hr
    exact mem_coe.2 ((SimpleGraph.mem_neighborFinset _ _ _).2 ⟨h.1.symm, r, hr, h.2⟩)
  · have h := hg r hr; have h' := hg s hs
    rw [← e] at h'
    exact S.once h.1.symm hr h.2 hs h'.2

/-- **The cuts of `H⁺` by at most two frames**, through 31 rays: two frames, and one side is a single added frame, with just these two neighbours. -/
theorem cut_frames (S : Sys G B) (Cr : Critical G B) (C : CutRule G B) {F P Q : Finset (Frame G B)} (c : #F ≤ 2) (h : Sep (Hp G B) F P Q) :
    #F = 2 ∧ ∃ f, f.1 ∈ added G B ∧ (P = {f} ∨ Q = {f}) ∧ ∀ g, (Hp G B).Adj f g ↔ g ∈ F := by
  let A : Finset V := univ.filter fun r => ∃ f ∈ P, r ∈ f.1
  let A' : Finset V := univ.filter fun r => ¬∃ f ∈ P, r ∈ f.1
  have ab : Disjoint A A' := disjoint_filter_filter_not _ _ _
  have PA : ∀ f ∈ P, f.1 ⊆ A := fun f hf r hr => mem_filter.2 ⟨mem_univ _, f, hf, hr⟩
  have QA : ∀ f ∈ Q, f.1 ⊆ A' := fun f hf r hr => mem_filter.2 ⟨mem_univ _, fun ⟨g, hg, rg⟩ =>
    h.edge g hg f hf ⟨fun e => disjoint_left.1 h.ab hg (e ▸ hf), r, rg, hr⟩⟩
  have cross : ∀ a ∈ A, ∀ b ∈ A', G.Adj a b → ∃ f ∈ F, a ∈ f.1 ∧ b ∈ f.1 := fun a ha b hb k => by
    obtain ⟨-, f, af, bf⟩ := (S.adj_iff a b).1 k
    rcases h.cover f with q | q | q
    · exact ⟨f, q, af, bf⟩
    · exact absurd (PA f q bf) (disjoint_right.1 ab hb)
    · exact absurd (QA f q af) (disjoint_left.1 ab ha)
  -- a group with few rays
  have fin : ∀ {P Q : Finset (Frame G B)} {A : Finset V}, Sep (Hp G B) F P Q → (∀ f ∈ P, f.1 ⊆ A) → #A ≤ #F →
      #F = 2 ∧ ∃ f, f.1 ∈ added G B ∧ P = {f} ∧ ∀ g, (Hp G B).Adj f g ↔ g ∈ F := by
    intro P Q A h PA le
    obtain ⟨f, hf⟩ := h.na
    have f2 := (frame_card S f).1
    have sub := card_le_card (PA f hf)
    have all : ∀ g ∈ P, g.1 = A := fun g hg => eq_of_subset_of_card_le (PA g hg) (by have := (frame_card S g).1; omega)
    have one : P = {f} := eq_singleton_iff_unique_mem.2 ⟨hf, fun g hg => Subtype.ext ((all g hg).trans (all f hf).symm)⟩
    have nb : (Hp G B).neighborFinset f ⊆ F := fun g hg => by
      have k := (SimpleGraph.mem_neighborFinset _ _ _).1 hg
      rcases h.cover g with q | q | q
      · exact q
      · rw [one] at q; exact absurd (mem_singleton.1 q).symm k.1
      · exact absurd k (h.edge f hf g q)
    have d := card_le_degree S Cr f
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at d
    have e := eq_of_subset_of_card_le nb (by omega)
    exact ⟨by omega, f, (S.added_iff f).2 (by omega), one, fun g => by rw [← e, SimpleGraph.mem_neighborFinset]⟩
  by_cases k1 : #A ≤ #F
  · obtain ⟨h1, f, h2, h3, h4⟩ := fin h PA k1; exact ⟨h1, f, h2, Or.inl h3, h4⟩
  by_cases k2 : #A' ≤ #F
  · obtain ⟨h1, f, h2, h3, h4⟩ := fin h.symm QA k2; exact ⟨h1, f, h2, Or.inr h3, h4⟩
  obtain ⟨-, -, p, q, -, e, -⟩ := transfer S C (R0 := ∅) (by simpa using c) (fun w => Or.inr (by
    by_cases q : ∃ f ∈ P, w ∈ f.1
    exacts [Or.inl (mem_filter.2 ⟨mem_univ _, q⟩), Or.inr (mem_filter.2 ⟨mem_univ _, q⟩)])) (disjoint_empty_left _) (disjoint_empty_left _) ab cross (not_le.1 k1) (not_le.1 k2)
  exact absurd (e ▸ mem_insert_self p {q}) (notMem_empty p)

/-! ### Suppressing the frames of degree two -/

/-- Two frames of degree two are never neighbours: at the common ray there is a base too. -/
theorem two_apart (S : Sys G B) (Cr : Critical G B) {m m' : Frame G B} (d : (Hp G B).degree m = 2) (d' : (Hp G B).degree m' = 2) : ¬(Hp G B).Adj m m' := by
  rintro ⟨n, x, xm, xm'⟩
  have c := card_le_degree S Cr m; have c' := card_le_degree S Cr m'
  obtain ⟨t, ht⟩ := card_pos.1 (Cr.covered x)
  obtain ⟨tB, xt⟩ := mem_filter.1 ht
  let U : Frame G B := ⟨t, mem_union_left _ tB⟩
  have U3 : #U.1 = 3 := (S.clique t tB).1
  have Um : U ≠ m := fun e => by rw [e] at U3; omega
  have Um' : U ≠ m' := fun e => by rw [e] at U3; omega
  obtain ⟨y, ym, yx⟩ := exists_mem_ne (by have := (frame_card S m).1; omega : 1 < #m.1) x
  obtain ⟨g, gm, yg⟩ := another S Cr m ym
  have g1 : g ≠ U := fun e => yx (S.once gm yg ym (e ▸ xt : x ∈ g.1) xm)
  have g2 : g ≠ m' := fun e => yx (S.once gm yg ym (e ▸ xm' : x ∈ g.1) xm)
  have sub : ({m', U, g} : Finset (Frame G B)) ⊆ (Hp G B).neighborFinset m := by
    intro z hz
    rw [SimpleGraph.mem_neighborFinset]
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [⟨n, x, xm, xm'⟩, ⟨Um.symm, x, xm, xt⟩, ⟨gm.symm, y, ym, yg⟩]
  have := card_le_card sub
  rw [SimpleGraph.card_neighborFinset_eq_degree, d, card_eq_three.2 ⟨m', U, g, Um'.symm, g2.symm, g1.symm, rfl⟩] at this
  omega

/-- **The suppressed graph**: the frames with at least three neighbours, joined if they are neighbours or have a common neighbour of degree two. -/
def Hs (G : SimpleGraph V) (B : Finset (Finset V)) : SimpleGraph {f : Frame G B // 3 ≤ (Hp G B).degree f} where
  Adj f g := f ≠ g ∧ ((Hp G B).Adj f g ∨ ∃ m, (Hp G B).degree m = 2 ∧ (Hp G B).Adj f m ∧ (Hp G B).Adj m g)
  symm := ⟨fun _ _ ⟨n, h⟩ => ⟨n.symm, h.imp (fun k => k.symm) fun ⟨m, d, a, b⟩ => ⟨m, d, b.symm, a.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Suppression gives no double edge**: two frames with a common neighbour of degree two are not neighbours, and have only one such. -/
theorem simple_frames (S : Sys G B) (Cr : Critical G B) {f g m : Frame G B} (fg : f ≠ g) (d : (Hp G B).degree m = 2) (a : (Hp G B).Adj f m) (b : (Hp G B).Adj m g) :
    ¬(Hp G B).Adj f g ∧ ∀ m', (Hp G B).degree m' = 2 → (Hp G B).Adj f m' → (Hp G B).Adj m' g → m' = m := by
  -- the two neighbours are at different rays
  have diff : ∀ {m : Frame G B}, (Hp G B).degree m = 2 → ∀ {f g : Frame G B}, f ≠ g → f ≠ m → m ≠ g → ∀ {x}, x ∈ f.1 → x ∈ m.1 → x ∉ g.1 := by
    intro m d f g fg fm mg x xf xm xg
    obtain ⟨y, ym, yx⟩ := exists_mem_ne (by have := (frame_card S m).1; omega : 1 < #m.1) x
    obtain ⟨k, km, yk⟩ := another S Cr m ym
    have k1 : k ≠ f := fun e => yx (S.once km yk ym (e ▸ xf : x ∈ k.1) xm)
    have k2 : k ≠ g := fun e => yx (S.once km yk ym (e ▸ xg : x ∈ k.1) xm)
    have sub : ({f, g, k} : Finset (Frame G B)) ⊆ (Hp G B).neighborFinset m := by
      intro z hz
      rw [SimpleGraph.mem_neighborFinset]
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      exacts [⟨fm.symm, x, xm, xf⟩, ⟨mg, x, xm, xg⟩, ⟨km.symm, y, ym, yk⟩]
    have := card_le_card sub
    rw [SimpleGraph.card_neighborFinset_eq_degree, d, card_eq_three.2 ⟨f, g, k, fg, k1.symm, k2.symm, rfl⟩] at this
    omega
  obtain ⟨fm, x, xf, xm⟩ := a
  obtain ⟨mg, y, ym, yg⟩ := b
  have xg := diff d fg fm mg xf xm
  have xy : x ≠ y := fun e => xg (e ▸ yg)
  refine ⟨fun ⟨_, z, zf, zg⟩ => xg (S.triangle fm mg fg.symm xf xm ym yg zg zf), fun m' d' ⟨fm', x', x'f, x'm⟩ ⟨m'g, y', y'm, y'g⟩ => ?_⟩
  by_contra n
  have x'g := diff d' fg fm' m'g x'f x'm
  have x'y' : x' ≠ y' := fun e => x'g (e ▸ y'g)
  have far : ∀ z ∈ m.1, z ∉ m'.1 := fun z h1 h2 => two_apart S Cr d d' ⟨fun e => n e.symm, z, h1, h2⟩
  have xx' : x ≠ x' := fun e => far x xm (e ▸ x'm)
  have yy' : y ≠ y' := fun e => far y ym (e ▸ y'm)
  exact S.sq x y y' x' (fun e => xg (e ▸ y'g)) (fun e => x'g (e ▸ yg)) (S.frame_adj m xy xm ym) (S.frame_adj g yy' yg y'g) (S.frame_adj m' x'y'.symm y'm x'm) (S.frame_adj f xx'.symm x'f xf)

/-- **Result 1 of 108c for `H⁺`.** -/
theorem three_frames (S : Sys G B) (Cr : Critical G B) (C : CutRule G B) (h4 : 4 ≤ #B) : Three (Hs G B) := by
  constructor
  · rw [← Fintype.card_coe] at h4
    refine h4.trans (Fintype.card_le_of_injective (fun t : B => (⟨⟨t.1, mem_union_left _ t.2⟩, by
      have := card_le_degree S Cr ⟨t.1, mem_union_left _ t.2⟩; rw [(S.clique t.1 t.2).1] at this; exact this⟩ : {f : Frame G B // 3 ≤ (Hp G B).degree f})) fun s t e => ?_)
    exact Subtype.ext (congrArg (fun z => z.1.1) e)
  · intro D P Q c h
    let F := D.map (Function.Embedding.subtype _)
    let P' : Finset (Frame G B) := univ.filter fun f => (∃ d, (⟨f, d⟩ : {f : Frame G B // 3 ≤ (Hp G B).degree f}) ∈ P) ∨ ((Hp G B).degree f = 2 ∧ ∃ p ∈ P, (Hp G B).Adj f p.1)
    have F1 : ∀ f, f ∈ F ↔ ∃ d, (⟨f, d⟩ : {f : Frame G B // 3 ≤ (Hp G B).degree f}) ∈ D := fun f => by
      simp only [F, mem_map, Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
    have P1 : ∀ f, f ∈ P' ↔ (∃ d, (⟨f, d⟩ : {f : Frame G B // 3 ≤ (Hp G B).degree f}) ∈ P) ∨ ((Hp G B).degree f = 2 ∧ ∃ p ∈ P, (Hp G B).Adj f p.1) := fun f => by
      simp only [P', mem_filter, mem_univ, true_and]
    have deg : ∀ f, (Hp G B).degree f = 2 ∨ 3 ≤ (Hp G B).degree f := fun f => by have := card_le_degree S Cr f; have := (frame_card S f).1; omega
    have dis : ∀ f ∈ F, f ∉ P' := fun f hf k => by
      obtain ⟨d, hd⟩ := (F1 f).1 hf
      rcases (P1 f).1 k with ⟨_, e⟩ | ⟨e, -⟩
      · exact disjoint_left.1 h.da hd e
      · omega
    have Q1 : ∀ f, f ∈ univ \ (F ∪ P') ↔ f ∉ F ∧ f ∉ P' := fun f => by simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or]
    have keptQ : ∀ f, f ∉ F → f ∉ P' → ∀ d, (⟨f, d⟩ : {f : Frame G B // 3 ≤ (Hp G B).degree f}) ∈ Q := fun f f1 f2 d =>
      ((h.cover ⟨f, d⟩).resolve_left fun k => f1 ((F1 f).2 ⟨d, k⟩)).resolve_left fun k => f2 ((P1 f).2 (Or.inl ⟨d, k⟩))
    have sep : Sep (Hp G B) F P' (univ \ (F ∪ P')) := by
      refine ⟨fun w => ?_, disjoint_left.2 dis, disjoint_sdiff.mono_left subset_union_left, disjoint_sdiff.mono_left subset_union_right, fun a ha b hb k => ?_, ?_, ?_⟩
      · by_cases w1 : w ∈ F
        · exact Or.inl w1
        by_cases w2 : w ∈ P'
        · exact Or.inr (Or.inl w2)
        · exact Or.inr (Or.inr ((Q1 w).2 ⟨w1, w2⟩))
      · obtain ⟨b1, b2⟩ := (Q1 b).1 hb
        rcases (P1 a).1 ha with ⟨d, e⟩ | ⟨d, p, hp, ap⟩
        · rcases deg b with db | db
          · exact b2 ((P1 b).2 (Or.inr ⟨db, _, e, k.symm⟩))
          · exact h.edge _ e _ (keptQ b b1 b2 db) ⟨fun q => k.1 (congrArg Subtype.val q), Or.inl k⟩
        · rcases deg b with db | db
          · exact two_apart S Cr d db k
          · have bQ := keptQ b b1 b2 db
            exact h.edge p hp _ bQ ⟨fun q => disjoint_left.1 h.ab hp (q ▸ bQ), Or.inr ⟨a, d, ap.symm, k⟩⟩
      · obtain ⟨p, hp⟩ := h.na
        exact ⟨p.1, (P1 _).2 (Or.inl ⟨p.2, hp⟩)⟩
      · obtain ⟨q, hq⟩ := h.nb
        refine ⟨q.1, (Q1 _).2 ⟨fun k => ?_, fun k => ?_⟩⟩
        · obtain ⟨_, k⟩ := (F1 _).1 k
          exact disjoint_left.1 h.db k hq
        · rcases (P1 _).1 k with ⟨_, e⟩ | ⟨e, -⟩
          · exact disjoint_left.1 h.ab e hq
          · have := q.2; omega
    have c' : #F ≤ 2 := by rw [card_map]; exact c
    obtain ⟨c2, f, -, one, nb⟩ := cut_frames S Cr C c' sep
    have d2 : (Hp G B).degree f = 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← c2]
      congr 1; ext g; rw [SimpleGraph.mem_neighborFinset]; exact nb g
    rcases one with e | e
    · obtain ⟨p, hp⟩ := h.na
      have : p.1 ∈ P' := (P1 _).2 (Or.inl ⟨p.2, hp⟩)
      rw [e] at this
      have q := p.2; rw [mem_singleton.1 this] at q; omega
    · obtain ⟨q, hq⟩ := h.nb
      have : q.1 ∈ univ \ (F ∪ P') := (Q1 _).2 ⟨fun k => by
          obtain ⟨_, k⟩ := (F1 _).1 k
          exact disjoint_left.1 h.db k hq, fun k => by
          rcases (P1 _).1 k with ⟨_, e⟩ | ⟨e, -⟩
          · exact disjoint_left.1 h.ab e hq
          · have := q.2; omega⟩
      rw [e] at this
      have q' := q.2; rw [mem_singleton.1 this] at q'; omega

end ThreeConnected
