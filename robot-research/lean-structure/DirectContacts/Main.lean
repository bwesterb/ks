import DirectContacts.Bound

/-!
# How many bases can carry the six paths?  Main theorems (math-model 060j, sections 1 to 3)

No theorem has a hypothesis that is not in the text.  `f` is a frame, no ray considered has a zero coordinate in it, the labels are the octants up to sign.
The only computation is the table of section 3 (`TableCheck.lean`, by the kernel); it is used in the last statement of `supporting_bases` only.
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies hiding cross
open FrameRings SixPaths PathsGenerate

namespace DirectContacts

variable {V : Type} {f : Fin 3 → E} {x : V → E}

/-! ### Section 1 -/

/-- **The coordinate estimate.**  (a) `u ⟂ w` with octants that differ in the coordinate `r`, `s ≠ t` the two others: `|u_r w_r| = |u_s w_s| + |u_t w_t|`, and
(1) `D_r(u) + D_r(w) ≥ 1`.  (b) Three rays `u, w, z` at right angles, all in octants different from `m` (a base with the missing label `m`): (2) the
numbers `d` of two slots have a sum below `-1/2`, and all three a sum of at most `-3`. -/
theorem estimate (hf : IsAxes f) {u w z : E} (hu : Off f u) (hw : Off f w) (hz : Off f z) (o : ⟪u, w⟫_ℝ = 0) :
    (∀ s t, s ≠ slot (octant f u) (octant f w) → t ≠ slot (octant f u) (octant f w) → s ≠ t →
      size f u (slot (octant f u) (octant f w)) * size f w (slot (octant f u) (octant f w)) = size f u s * size f w s + size f u t * size f w t) ∧
    1 ≤ D f (slot (octant f u) (octant f w)) u + D f (slot (octant f u) (octant f w)) w ∧
    (⟪u, z⟫_ℝ = 0 → ⟪w, z⟫_ℝ = 0 → ∀ m, octant f u ≠ m → octant f w ≠ m → octant f z ≠ m →
      d f m u + d f m w < -1 / 2 ∧ d f m u + d f m w + d f m z ≤ -3) :=
  ⟨fun _ _ hs ht hst => opposite hf hu hw o hs ht hst, one_le hf hu hw o, fun o2 o3 _ mu mw mz =>
    ⟨two_slots hf hu hw hz o o2 o3 mu mw mz, three_slots hf hu hw hz o o2 o3 mu mw mz⟩⟩

/-! ### Section 2 -/

/-- **Direct contacts cannot close up**: there is no closed sequence `t 0, t 1, ..., t L = t 0` (`L ≥ 1`) of bases with a direct contact from the ray `u i` of `t i`
to the ray `w (i + 1)` of `t (i + 1)` that leaves every base at another ray than it enters it.  Bases and rays may be repeated. -/
theorem direct_ring (hf : IsAxes f) (h0 : ∀ v, Off f (x v)) {L : ℕ} (hL : 0 < L) (t : ℕ → Finset V) (u w : ℕ → V)
    (h : ∀ i < L, Direct f x (t i) (u i) (t (i + 1)) (w (i + 1))) (ht : t L = t 0) (h1 : ∀ i < L, 0 < i → w i ≠ u i) (h2 : w L ≠ u 0) : False :=
  no_ring hf h0 hL t u w h ht h1 h2

/-- **All direct contacts together, also many for the same pair of labels.**  `m`, `m'` the missing labels of `t`, `t'`.  If some ray `v` of `t` has a number `d`
at least as large as all those of `t'` (that is `M(t') ≤ M(t)`: `t'` is earlier), then every direct contact from `t` to `t'` uses the ray of `t` with the
largest number, which is the only one with it, and this number is at least `1/2`. -/
theorem earlier (hf : IsAxes f) (h0 : ∀ v, Off f (x v)) {t t' : Finset V} {u w : V} (h : Direct f x t u t' w) {m m' : Fin 4} (hm : ∀ v ∈ t, octant f (x v) ≠ m)
    (hm' : ∀ v ∈ t', octant f (x v) ≠ m') (le : ∃ v ∈ t, ∀ v' ∈ t', d f m' (x v') ≤ d f m (x v)) :
    1 / 2 ≤ d f m (x u) ∧ ∀ v ∈ t, v ≠ u → d f m (x v) < d f m (x u) := by
  obtain ⟨v, hv, le⟩ := le
  obtain ⟨v', hv', e⟩ := exists_top (f := f) (x := x) (t := t') ⟨w, h.mem'⟩
  have l1 := le v' hv'
  have l2 := le_top (f := f) (x := x) hv
  have g := h.strict hf h0 (by
    rw [← e]; unfold val at l2 ⊢; rw [missing_eq hf h0 h.base' hm', ← missing_eq hf h0 h.base hm] at *; exact l1.trans l2)
  unfold val at g
  rw [missing_eq hf h0 h.base hm] at g
  exact ⟨by linarith [g.1, g.2.1], g.2.2⟩

/-- **More bases than direct contacts**: any finite family of direct contacts for different pairs of labels, between bases of the finite set `S`, has fewer
members than `S`.  They need not belong to paths of an uncolourable system. -/
theorem fewer_contacts (hf : IsAxes f) (h0 : ∀ v, Off f (x v)) {ι : Type*} [Fintype ι] {S : Finset (Finset V)} (hS : S.Nonempty) {t t' : ι → Finset V}
    {u w : ι → V} (h : ∀ i, Direct f x (t i) (u i) (t' i) (w i))
    (inj : ∀ i j, s(octant f (x (u i)), octant f (x (w i))) = s(octant f (x (u j)), octant f (x (w j))) → i = j) (m : ∀ i, t i ∈ S) (m' : ∀ i, t' i ∈ S) :
    Fintype.card ι < S.card := card_direct hf h0 hS h inj m m'

/-! ### Section 3 -/

variable {T : Set (Finset V)} {k : Pairs 4 → ℕ} {a b : Pairs 4 → ℕ → V} {F : Pairs 4 → ℕ → Finset V}

/-- **The direct paths of a choice form a forest** on the bases. -/
theorem forest (H : Setting f x T k a b F) : (directGraph k F).IsAcyclic := by
  classical
  intro v c hc
  have adj : ∀ q : Finset V × Finset V, (directGraph k F).Adj q.1 q.2 → ∃ (p : Pairs 4) (u w : V), Direct f x q.1 u q.2 w ∧ s(q.1, q.2) = s(F p 0, F p 1) ∧
      s(octant f (x u), octant f (x w)) = s(p.1.1, p.1.2) := by
    rintro ⟨t, t'⟩ h
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with ⟨p, hp, h1, h2⟩ | ⟨p, hp, h1, h2⟩
    · dsimp only at h1 h2; subst h1; subst h2
      exact ⟨p, _, _, H.direct hp, rfl, by rw [H.label_a (H.pos p), H.label_b (H.pos p)]⟩
    · dsimp only at h1 h2; subst h1; subst h2
      exact ⟨p, _, _, (H.direct hp).symm, Sym2.eq_swap, by rw [H.label_a (H.pos p), H.label_b (H.pos p)]; exact Sym2.eq_swap⟩
  let ι := {q : Finset V × Finset V // c.toSubgraph.Adj q.1 q.2}
  have sub : ∀ q : ι, (directGraph k F).Adj q.1.1 q.1.2 := fun q => q.2.adj_sub
  have fin : Finite ι := Set.Finite.to_subtype ((c.support.finite_toSet.prod c.support.finite_toSet).subset fun q hq =>
    ⟨(SimpleGraph.Walk.mem_verts_toSubgraph c).1 (c.toSubgraph.edge_vert hq), (SimpleGraph.Walk.mem_verts_toSubgraph c).1 (c.toSubgraph.edge_vert (c.toSubgraph.symm.symm _ _ hq))⟩)
  have two : ∀ t ∈ c.support, (c.toSubgraph.neighborSet t).ncard = 2 := fun t ht => hc.ncard_neighborSet_toSubgraph_eq_two ht
  have non : Nonempty ι := by
    obtain ⟨t', ht'⟩ := (Set.ncard_pos (Set.finite_of_ncard_ne_zero (by rw [two v c.start_mem_support]; omega))).1 (by rw [two v c.start_mem_support]; omega)
    exact ⟨⟨(v, t'), ht'⟩⟩
  choose p u w h1 h2 h3 using fun q : ι => adj q.1 (sub q)
  refine no_core H.axes H.off h1 (fun q => ?_) fun q => ⟨⟨q.1.swap, c.toSubgraph.symm.symm _ _ q.2⟩, rfl⟩
  obtain ⟨t', ht', ne⟩ := Set.exists_ne_of_one_lt_ncard (by
    rw [two q.1.1 ((SimpleGraph.Walk.mem_verts_toSubgraph c).1 (c.toSubgraph.edge_vert q.2))]; omega) q.1.2
  refine ⟨⟨(q.1.1, t'), ht'⟩, rfl, fun e => ne ?_⟩
  -- the same ray: the same pair of labels, so the same path and the same base
  generalize hq' : (⟨(q.1.1, t'), ht'⟩ : ι) = q' at e
  have e1 : q'.1.1 = q.1.1 := by rw [← hq']
  have e2 : q'.1.2 = t' := by rw [← hq']
  have ew : octant f (x (w q')) = octant f (x (w q)) :=
    missing_unique H.axes H.off (h1 q).base (by rw [← e1]; exact (h1 q').miss) (h1 q).miss
  have ep : p q' = p q := by
    by_contra h
    exact pairs_ne h (by rw [← h3, ← h3, e, ew])
  have := (h2 q').trans ((congrArg (fun p => s(F p 0, F p 1)) ep).trans (h2 q).symm)
  rw [e1, e2] at this
  exact Sym2.congr_right.1 this

/-- **The number of contacts**: the contacts of the six paths are different, so their number is the sum of the lengths. -/
theorem contacts_ncard (H : Setting f x T k a b F) : (contacts k a b).ncard = ∑ p, k p := by
  classical
  let g : (Σ p, Fin (k p)) → Sym2 V := fun q => s(a q.1 q.2, b q.1 q.2)
  have lab : ∀ q : Σ p, Fin (k p), (g q).map (fun v => octant f (x v)) = s(q.1.1.1, q.1.1.2) := fun q => by
    rw [Sym2.map_mk, H.label_a q.2.2, H.label_b q.2.2]
  have inj : Function.Injective g := by
    rintro ⟨p, i⟩ ⟨q, j⟩ e
    obtain rfl : p = q := by
      by_contra ne
      have := lab ⟨p, i⟩
      rw [e, lab ⟨q, j⟩] at this
      exact pairs_ne ne this.symm
    rcases Sym2.eq_iff.1 e with ⟨e1, -⟩ | ⟨e1, -⟩
    · rw [Fin.ext ((H.paths p).a_inj i i.2 j j.2 e1)]
    · have l1 := H.label_a i.2
      rw [show a p i = b p j from e1, H.label_b j.2] at l1
      exact absurd l1.symm p.2.ne
  have e : contacts k a b = Set.range g := by
    ext y; constructor
    · rintro ⟨p, i, hi, rfl⟩; exact ⟨⟨p, ⟨i, hi⟩⟩, rfl⟩
    · rintro ⟨⟨p, i⟩, rfl⟩; exact ⟨p, i, i.2, rfl⟩
  rw [e, Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp

/-- **How many bases carry the six paths.**  For every choice of six paths (`Setting`: different real rays, octants of a generic frame, any list `T` of bases, one
alternating path of `T` for each pair of labels; the paths may share bases and rays):
(a) at least six supporting bases;
(b) more supporting bases than direct paths, so at least seven if all six paths are direct;
(c) with exactly six supporting bases at least eight contacts. -/
theorem supporting_bases (H : Setting f x T k a b F) :
    6 ≤ (supporting k F).ncard ∧ (Finset.univ.filter fun p => k p = 1).card < (supporting k F).ncard ∧ ((∀ p, k p = 1) → 7 ≤ (supporting k F).ncard) ∧
      ((supporting k F).ncard = 6 → 8 ≤ (contacts k a b).ncard) := by
  classical
  rw [contacts_ncard H, Setting.supporting_eq, Set.ncard_coe_finset]
  refine ⟨H.six, H.direct_lt, fun h => ?_, H.eight⟩
  have := H.direct_lt
  rw [Finset.filter_true_of_mem fun p _ => h p] at this
  exact this

/-- **For every Kochen-Specker system and every generic frame** (all bases allowed): choices of the six paths exist, and the bounds hold for each of them. -/
theorem ks_supporting_bases [Finite V] (hx : IsKS x) (hf : IsAxes f) (h0 : ∀ v, Off f (x v)) :
    (∃ k a b F, Choice (orthGraph x) (allBases (orthGraph x)) (coloring hf h0) k a b F) ∧
    ∀ k a b F, Choice (orthGraph x) (allBases (orthGraph x)) (coloring hf h0) k a b F →
      6 ≤ (supporting k F).ncard ∧ ((∀ p, k p = 1) → 7 ≤ (supporting k F).ncard) ∧ ((supporting k F).ncard = 6 → 8 ≤ (contacts k a b).ncard) := by
  refine ⟨(criterion_rays hx.isRays (fun _ ht => ht) (uncolourable_of_isKS hx) (coloring hf h0)).1, fun k a b F H => ?_⟩
  have := supporting_bases (T := allBases (orthGraph x)) ⟨hx.isRays, hf, h0, fun _ ht => ht, H⟩
  exact ⟨this.1, this.2.2⟩

/-- **A sharper first filter for 060i**: for the octants of a generic frame a set of rays without a colouring using at most two labels has at least six bases inside
(060i counts four). -/
theorem six_inside [Finite V] (hx : IsRays x) (hf : IsAxes f) (h0 : ∀ v, Off f (x v)) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) {C : Set V}
    (hC : ¬TwoLabels (orthGraph x) T (coloring hf h0) C) : 6 ≤ (inside T C).ncard := by
  obtain ⟨k, a, b, F, H, hS⟩ := (paths_inside (fun t ht => (hT t ht).isClique) (by norm_num) (fun t ht => by rw [(hT t ht).card_eq]) (coloring hf h0) C).2 hC
  have := (supporting_bases (T := T) ⟨hx, hf, h0, hT, H⟩).1
  refine this.trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
  rintro t ⟨p, i, hi, rfl⟩
  exact ⟨(H p).base i hi, fun u hu => hS ⟨p, i, hi, hu⟩⟩

end DirectContacts
