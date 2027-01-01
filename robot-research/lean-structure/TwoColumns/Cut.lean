import TwoColumns.Fano
import TwoColumns.Sides
import SelectionCode.FourBits
import EqualPairs.Odd

/-!
# Two sides (057zzbi, section 1)

READ THIS.  `Cut`: the assumptions of the theorem.  `kill`: a set of rays that meets every local boundary in an even number of rays meets every boundary of common rays so.  `odd_col`: 057zzbg for a side.
`lift_col`: colourings of the two configurations as colourings of a side.  `glue`: no two colourings of the sides agree on the common rays.
-/

open scoped InnerProductSpace
open TriangleRules Finset Classical
open SevenAndThree (RealRays NoSquare noSquare third same)
open ParityBlocks
open SelectionCode (Sides SideCol)

namespace TwoColumns

variable {V : Type} [Fintype V] {x : V → E} {A B S : Finset V}

/-- **The assumptions.** -/
structure Cut (x : V → E) (A B : Finset V) : Prop where
  crit : OneCut.RayCritical x
  few : Fintype.card V ≤ 31
  sides : Sides x A B
  left : A.card ≤ 18
  right : B.card ≤ 18

theorem mem_all {t : Finset V} : t ∈ TwoThreefold.bases (orthGraph x) ↔ (orthGraph x).IsNClique 3 t := by rw [TwoThreefold.bases, SimpleGraph.mem_cliqueFinset_iff]

/-- Every ray is in a basis. -/
theorem covered_of (h : OneCut.RayCritical x) (v : V) : ∃ t, (orthGraph x).IsNClique 3 t ∧ v ∈ t := by
  by_contra k; push Not at k
  obtain ⟨d, -, ind, hit⟩ := h.needed v
  obtain ⟨t, ht, n⟩ := TwoThreefold.unc h.ks d ind
  obtain ⟨a, h1, h2⟩ := hit t ht (k t (mem_all.1 ht)); exact n a h1 h2

section
variable (c : Cut x A B)
include c

theorem Cut.covered (v : V) : ∃ t, (orthGraph x).IsNClique 3 t ∧ v ∈ t := covered_of c.crit v

theorem Cut.symm : Cut x B A := ⟨c.crit, c.few, ⟨fun v => (c.sides.cover v).symm, c.sides.properB, c.sides.properA, fun a b h => (c.sides.inside a b h).symm⟩, c.right, c.left⟩
theorem Cut.rays : RealRays x := EqualPairs.ks_rays c.crit.ks
theorem Cut.sq : NoSquare (orthGraph x) := noSquare c.rays.1 c.rays.2

theorem Cut.inner {v w : V} (h : v ∉ B) (a : (orthGraph x).Adj v w) : w ∈ A := ((c.sides.inside v w a).resolve_right fun k => h k.1).2

theorem Cut.base {t : Finset V} (ht : (orthGraph x).IsNClique 3 t) : t ⊆ A ∨ t ⊆ B := by
  by_cases k : ∃ v ∈ t, v ∉ B
  · obtain ⟨v, hv, vB⟩ := k
    refine Or.inl fun w hw => ?_
    by_cases e : w = v
    · subst e; exact (c.sides.cover w).resolve_right vB
    · exact c.inner vB (ht.isClique hv hw (Ne.symm e))
  · push Not at k; exact Or.inr k

/-- Every ray has at least three right angles. -/
theorem Cut.degree (v : V) : ¬∃ a b, ∀ w, (orthGraph x).Adj v w → w = a ∨ w = b := by
  rintro ⟨a, b, h⟩
  obtain ⟨d, vd, ind, hit⟩ := c.crit.needed v
  have two : ∀ t, (orthGraph x).IsNClique 3 t → v ∈ t → a ∈ t ∧ b ∈ t ∧ (orthGraph x).Adj v a ∧ (orthGraph x).Adj v b := fun t ht hv => by
    obtain ⟨p, q, pq, pv, qv, e⟩ := split3 ht.card_eq hv
    have pt : p ∈ t := by rw [e]; simp
    have qt : q ∈ t := by rw [e]; simp
    have h1 := ht.isClique hv pt pv.symm; have h2 := ht.isClique hv qt qv.symm
    rcases h p h1 with rfl | rfl <;> rcases h q h2 with rfl | rfl
    · exact absurd rfl pq
    · exact ⟨pt, qt, h1, h2⟩
    · exact ⟨qt, pt, h2, h1⟩
    · exact absurd rfl pq
  by_cases ab : a ∈ d ∨ b ∈ d
  · obtain ⟨t, ht, n⟩ := TwoThreefold.unc c.crit.ks d ind
    by_cases vt : v ∈ t
    · obtain ⟨h1, h2, -⟩ := two t (mem_all.1 ht) vt; exact ab.elim (n a h1) (n b h2)
    · obtain ⟨a, h1, h2⟩ := hit t ht vt; exact n a h1 h2
  · rw [not_or] at ab
    have far : ∀ w ∈ d, ¬(orthGraph x).Adj v w := fun w hw a => by rcases h w a with rfl | rfl; exacts [ab.1 hw, ab.2 hw]
    obtain ⟨t, ht, n⟩ := TwoThreefold.unc c.crit.ks (insert v d) (by
      rintro p (rfl | hp) q (rfl | hq) a
      exacts [a.ne rfl, far q hq a, far p hp a.symm, ind p hp q hq a])
    have vt : v ∉ t := fun k => n v k (Or.inl rfl)
    obtain ⟨a, h1, h2⟩ := hit t ht vt; exact n a h1 (Or.inr h2)

/-- **The terminals of a rigid side are common rays.** -/
theorem Cut.ends_marked {f : Fin 18 → V} (h : Rigid x A f) : ends f ⊆ A ∩ B := fun v hv => by
  refine mem_inter.2 ⟨h.ends_sub hv, ?_⟩
  by_contra vB
  obtain ⟨a, b, k⟩ := h.ends_low v hv
  exact c.degree v ⟨a, b, fun w hw => k w (c.inner vB hw) hw⟩

/-- **Every boundary of common rays is a sum of two local ones**; so a set `N` that meets these evenly meets it evenly. -/
theorem Cut.split {U : Finset V} (s : U ⊆ A ∩ B) (h : Rel x U) : ∃ U₁ ⊆ A ∩ B, ∃ U₂ ⊆ A ∩ B, Loc x A U₁ ∧ Loc x B U₂ ∧ U = symmDiff U₁ U₂ := by
  obtain ⟨T, hT, rfl⟩ := h
  let T₁ := T.filter fun t => t ⊆ A
  let T₂ := T.filter fun t => ¬t ⊆ A
  have e : T = symmDiff T₁ T₂ := by ext t; simp only [T₁, T₂, mem_symmDiff, mem_filter]; tauto
  have e' : boundary T = symmDiff (boundary T₁) (boundary T₂) := by rw [← boundary_symm, ← e]
  have l1 : ∀ t ∈ T₁, t ⊆ A := fun t ht => (mem_filter.1 ht).2
  have l2 : ∀ t ∈ T₂, t ⊆ B := fun t ht => (c.base (hT t (mem_filter.1 ht).1)).resolve_left (mem_filter.1 ht).2
  have b1 : boundary T₁ ⊆ A := boundary_used.trans (used_inside l1)
  have b2 : boundary T₂ ⊆ B := boundary_used.trans (used_inside l2)
  refine ⟨_, fun v hv => ?_, _, fun v hv => ?_, ⟨T₁, fun t ht => hT t (mem_filter.1 ht).1, l1, rfl⟩, ⟨T₂, fun t ht => hT t (mem_filter.1 ht).1, l2, rfl⟩, e'⟩
  · by_cases k : v ∈ boundary T₂
    · exact mem_inter.2 ⟨b1 hv, b2 k⟩
    · exact s (e' ▸ mem_symmDiff.2 (Or.inl ⟨hv, k⟩))
  · by_cases k : v ∈ boundary T₁
    · exact mem_inter.2 ⟨b1 k, b2 hv⟩
    · exact s (e' ▸ mem_symmDiff.2 (Or.inr ⟨hv, k⟩))

theorem Cut.kill {N U : Finset V} (hA : ∀ U ⊆ A ∩ B, Loc x A U → Even (U ∩ N).card) (hB : ∀ U ⊆ A ∩ B, Loc x B U → Even (U ∩ N).card) (s : U ⊆ A ∩ B) (h : Rel x U) : Even (U ∩ N).card := by
  obtain ⟨U₁, s1, U₂, s2, h1, h2, rfl⟩ := c.split s h
  have e : symmDiff U₁ U₂ ∩ N = symmDiff (U₁ ∩ N) (U₂ ∩ N) := by ext v; simp only [mem_inter, mem_symmDiff]; tauto
  have k := symm_card (U₁ ∩ N) (U₂ ∩ N)
  have a := hA _ s1 h1; have b := hB _ s2 h2
  rw [e]; rw [Nat.even_iff] at *; omega

/-- **No two colourings of the sides agree on the common rays.** -/
theorem Cut.glue {d d' : Set V} (h : SideCol x A d) (h' : SideCol x B d') (e : ∀ v ∈ A ∩ B, v ∈ d ↔ v ∈ d') : False :=
  SelectionCode.no_glue (TwoThreefold.unc c.crit.ks) c.sides (fun t ht => c.base (mem_all.1 ht)) h h' (by convert e)

end

theorem hit_base {d : Set V} (h : SideCol x S d) {t : Finset V} (s : t ⊆ S) (ht : (orthGraph x).IsNClique 3 t) : ∃ v ∈ t, v ∈ d := h.hit t (mem_all.2 ht) s

/-- **057zzbg for a side**: some colouring has the parity of all rays on a given set. -/
theorem odd_col (I : CutInputs) (hx : RealRays x) (n : S.card ≤ 18) {H : Finset V} (s : H ⊆ S) : ∃ d, SideCol x S d ∧ (H.filter (· ∈ d)).card % 2 = H.card % 2 := by
  have one : EqualPairs.EveryRayOne := fun W _ y hy k v => by
    by_contra m; push Not at m
    have := SeventeenActive.zeroNeeds_twenty I.searches.1 I.searches.2.1 W y v ⟨hy.1, hy.2⟩ fun d hd hv => by
      refine m (univ.filter (· ∈ d)) ⟨fun a ha b hb ab => hd.not_orth a (mem_filter.1 ha).2 b (mem_filter.1 hb).2 ab.1 ab.2, fun t ht => ?_⟩ (mem_filter.2 ⟨mem_univ _, hv⟩)
      obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
      obtain ⟨i, hi⟩ := hd.meets ![p, q, r] (by
        intro i j n
        fin_cases i <;> fin_cases j <;> first
          | exact absurd rfl n
          | exact pq.2
          | exact pr.2
          | exact qr.2
          | exact pq.symm.2
          | exact pr.symm.2
          | exact qr.symm.2) fun _ => trivial
      fin_cases i
      exacts [⟨p, by simp, by simpa using hi⟩, ⟨q, by simp, by simpa using hi⟩, ⟨r, by simp, by simpa using hi⟩]
    omega
  let y : {v // v ∈ S} → E := fun v => x v
  have hy : RealRays y := ⟨fun v => hx.1 _, fun v w k => hx.2 _ _ fun e => k (Subtype.ext e)⟩
  obtain ⟨d, hd, p⟩ := (EqualPairs.parity _ (orthGraph y) (EqualPairs.oddThrough18 I.s16 I.s17 I.s18 one _ y hy (by simpa using n))).2.1 (H.subtype (· ∈ S))
  have adj : ∀ v w : {v // v ∈ S}, (orthGraph y).Adj v w ↔ (orthGraph x).Adj v w := fun v w => and_congr (by rw [Ne, Ne, Subtype.ext_iff]) Iff.rfl
  refine ⟨Subtype.val '' (d : Set {v // v ∈ S}), ⟨?_, ?_, fun t ht s => ?_⟩, ?_⟩
  · rintro _ ⟨v, -, rfl⟩; exact v.2
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ k; exact hd.apart v hv w hw ((adj v w).2 k)
  · rw [mem_all] at ht
    have e : (t.subtype (· ∈ S)).map (Function.Embedding.subtype _) = t := by rw [subtype_map, filter_true_of_mem fun v hv => s hv]
    obtain ⟨v, hv, k⟩ := hd.meets (t.subtype (· ∈ S)) ⟨fun a ha b hb ab => (adj a b).2 (ht.isClique (mem_subtype.1 ha) (mem_subtype.1 hb) fun e => ab (Subtype.ext e)), by rw [← card_map (Function.Embedding.subtype _), e]; exact ht.card_eq⟩
    exact ⟨v, mem_subtype.1 hv, v, k, rfl⟩
  · have e : (H.subtype (· ∈ S)).map (Function.Embedding.subtype _) = H := by rw [subtype_map, filter_true_of_mem fun v hv => s hv]
    have e' : (H.subtype (· ∈ S) ∩ d).map (Function.Embedding.subtype _) = H.filter (· ∈ Subtype.val '' (d : Set {v // v ∈ S})) := by
      ext v; simp only [mem_map, mem_inter, mem_subtype, Function.Embedding.subtype_apply, mem_filter, Set.mem_image, mem_coe]
      constructor
      · rintro ⟨w, ⟨a, b⟩, rfl⟩; exact ⟨a, w, b, rfl⟩
      · rintro ⟨a, w, b, rfl⟩; exact ⟨w, ⟨a, b⟩, rfl⟩
    rw [← e', card_map, ← congrArg card e, card_map]; convert p

/-- The colouring with the number `m`, on the rays `f`. -/
def put {n : ℕ} (f : Fin n → V) (m : ℕ) : Set V := {v | ∃ i, f i = v ∧ m.testBit i.1 = true}
omit [Fintype V] in
theorem mem_put {n : ℕ} {f : Fin n → V} (inj : Function.Injective f) {m : ℕ} {i : Fin n} : f i ∈ put f m ↔ m.testBit i.1 = true := ⟨fun ⟨_, e, h⟩ => inj e ▸ h, fun h => ⟨i, rfl, h⟩⟩

theorem lift_col {n : ℕ} {l : List (List (Fin n))} {f : Fin n → V} (s : univ.image f ⊆ S) (all : ∀ t ⊆ S, (orthGraph x).IsNClique 3 t → ∃ r ∈ fam l, t = r.image f) {m : ℕ}
    (h1 : ∀ t ∈ l, ∃ v ∈ t, m.testBit v.1 = true) (h2 : ∀ v w : Fin n, m.testBit v.1 = true → m.testBit w.1 = true → ¬(orthGraph x).Adj (f v) (f w)) : SideCol x S (put f m) := by
  refine ⟨?_, ?_, fun t ht k => ?_⟩
  · rintro _ ⟨i, rfl, -⟩; exact s (mem_image_of_mem f (mem_univ i))
  · rintro _ ⟨i, rfl, hi⟩ _ ⟨j, rfl, hj⟩; exact h2 i j hi hj
  · obtain ⟨r, hr, rfl⟩ := all t k (mem_all.1 ht)
    obtain ⟨r, hr', rfl⟩ := mem_fam.1 hr
    obtain ⟨v, hv, b⟩ := h1 r hr'
    exact ⟨f v, mem_image_of_mem f (List.mem_toFinset.2 hv), v, rfl, b⟩

theorem Rigid.col {f : Fin 18 → V} (h : Rigid x S f) {m : ℕ} (hm : m ∈ cs11) : SideCol x S (put f m) :=
  lift_col h.img.symm.subset (fun _ s ht => h.base s ht) (col11 m hm).1 fun v w a b k => by rw [h.adj, (col11 m hm).2 v w a b] at k; cases k

/-- The case of the prism: is the pair 0, 3 a right angle? -/
noncomputable def spec (x : V → E) (f : Fin 17 → V) : Bool := decide (⟪x (f 0), x (f 3)⟫_ℝ = 0)
omit [Fintype V] in
theorem Prism.adj {f : Fin 17 → V} (h : Prism x S f) (i j : Fin 17) : (orthGraph x).Adj (f i) (f j) ↔ near10 (spec x f) i j = true := by
  have : (orthGraph x).Adj (f i) (f j) ↔ (orthGraph fun i => x (f i)).Adj i j := and_congr h.inj.ne_iff Iff.rfl
  rw [this, placed_iff h.placed]; simp [near10, spec]
theorem Prism.col {f : Fin 17 → V} (h : Prism x S f) {m : ℕ} (hm : m ∈ cs10 (spec x f)) : SideCol x S (put f m) :=
  lift_col h.img (fun _ s ht => h.base s ht) (col10 _ m hm).1 fun v w a b k => by rw [h.adj, (col10 _ m hm).2 v w a b] at k; cases k

omit [Fintype V] in
/-- The four rays do not depend on the numbering. -/
theorem Prism.quad_eq {f f' : Fin 17 → V} (h : Prism x S f) (h' : Prism x S f') : quad f = quad f' := by
  have key : ∀ {f : Fin 17 → V}, Prism x S f → ∃ T, (∀ t, t ∈ T ↔ (orthGraph x).IsNClique 3 t ∧ t ⊆ S) ∧ boundary T = quad f := fun {f} h => by
    obtain ⟨T, hT⟩ : ∃ T, T = (fam ten).image (Finset.image f) := ⟨_, rfl⟩
    refine ⟨T, fun t => ?_, by rw [boundary_copy (l := ten) (f := f) (T := T) ⟨h.inj, hT⟩, boundary_ten, quad]⟩
    rw [hT, mem_image]
    constructor
    · rintro ⟨r, hr, e⟩; rw [← e]; exact h.back hr
    · rintro ⟨a, b⟩; obtain ⟨r, hr, e⟩ := h.base b a; exact ⟨r, hr, e.symm⟩
  obtain ⟨T, k, e⟩ := key h; obtain ⟨T', k', e'⟩ := key h'
  have : T = T' := by ext t; rw [k, k']
  rw [← e, ← e', this]

end TwoColumns
