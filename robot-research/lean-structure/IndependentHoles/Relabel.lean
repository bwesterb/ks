import IndependentHoles.Comb

/-!
# Changing one label (062g section 2)
-/

open Finset
namespace IndependentHoles

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {lab : V → Fin 3}

open scoped Classical

/-- At most three holes, pairwise not at a right angle: the other vertices have a proper labelling. -/
def Ind3 (G : SimpleGraph V) : Prop := ∃ H : Finset V, H.card ≤ 3 ∧ (∀ v ∈ H, ∀ w ∈ H, ¬G.Adj v w) ∧
  ∃ c : V → Fin 3, ∀ v w, v ∉ H → w ∉ H → G.Adj v w → c v ≠ c w

/-- The conflicts, as a graph. -/
def cg (G : SimpleGraph V) (lab : V → Fin 3) : SimpleGraph V where
  Adj v w := Cf G lab v w
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- The set of the conflicts. -/
noncomputable def Cs (G : SimpleGraph V) (lab : V → Fin 3) : Finset (Sym2 V) := (cg G lab).edgeFinset

theorem mem_Cs {v w : V} : s(v, w) ∈ Cs G lab ↔ Cf G lab v w := by
  rw [Cs, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; rfl

/-- The bases through `x`, each given by its two other rays. -/
noncomputable def ba (G : SimpleGraph V) (x : V) : Finset (Sym2 V) := G.edgeFinset.filter fun t => ∀ w ∈ t, G.Adj x w

theorem mem_ba {x v w : V} : s(v, w) ∈ ba G x ↔ G.Adj v w ∧ G.Adj x v ∧ G.Adj x w := by simp [ba]

/-- Two bases through `x` have nothing else in common. -/
theorem ba_disj (N : Nice G lab) {x w : V} {t t' : Sym2 V} (ht : t ∈ ba G x) (ht' : t' ∈ ba G x) (h : w ∈ t) (h' : w ∈ t') : t = t' := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨q, rfl⟩ := h'
  obtain ⟨a1, a2, a3⟩ := mem_ba.1 ht
  obtain ⟨b1, b2, b3⟩ := mem_ba.1 ht'
  rw [N.uniq x w p q a2.ne a3.symm a1.symm b3.symm b1.symm]

theorem ind3_of_pick {a b : Fin 3 → V} {c : V → Fin 3} (h : Pick G a b)
    (hc : ∀ v w, Cf G c v w → ∃ i, (v = a i ∧ w = b i) ∨ (v = b i ∧ w = a i)) : Ind3 G := by
  obtain ⟨d, h1, h2⟩ := h
  refine ⟨univ.image d, card_image_le.trans (by simp), ?_, c, ?_⟩
  · intro v hv w hw
    obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    obtain ⟨k, -, rfl⟩ := mem_image.1 hw
    exact h2 i k
  · intro v w hv hw hvw e
    have m : ∀ i, d i ∈ univ.image d := fun i => mem_image_of_mem d (mem_univ i)
    obtain ⟨i, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := hc v w ⟨hvw, e⟩ <;> rcases h1 i with k | k
    · exact hv (by rw [e1, ← k]; exact m i)
    · exact hw (by rw [e2, ← k]; exact m i)
    · exact hw (by rw [e2, ← k]; exact m i)
    · exact hv (by rw [e1, ← k]; exact m i)

/-- With at most three conflicts there are independent holes, or a bridge. -/
theorem ind3_or_bridge (N : Nice G lab) (h : (Cs G lab).card ≤ 3) : Ind3 G ∨ ∃ x y f g h j, Bridge G lab x y f g h j := by
  rcases (Cs G lab).eq_empty_or_nonempty with e | ⟨s0, hs0⟩
  · left
    refine ⟨∅, by simp, by simp, lab, fun v w _ _ hvw k => ?_⟩
    have := mem_Cs.2 (⟨hvw, k⟩ : Cf G lab v w)
    rw [e] at this; exact absurd this (notMem_empty _)
  obtain ⟨s1, s2, h1, h2, hs⟩ : ∃ s1 s2, s1 ∈ Cs G lab ∧ s2 ∈ Cs G lab ∧ ∀ s ∈ Cs G lab, s = s0 ∨ s = s1 ∨ s = s2 := by
    have c : ((Cs G lab).erase s0).card ≤ 2 := by rw [card_erase_of_mem hs0]; omega
    rcases ((Cs G lab).erase s0).eq_empty_or_nonempty with e | ⟨s1, hs1⟩
    · refine ⟨s0, s0, hs0, hs0, fun s hs => Or.inl ?_⟩
      by_contra k
      have := mem_erase.2 ⟨k, hs⟩; rw [e] at this; exact absurd this (notMem_empty _)
    have c : (((Cs G lab).erase s0).erase s1).card ≤ 1 := by rw [card_erase_of_mem hs1]; omega
    rcases (((Cs G lab).erase s0).erase s1).eq_empty_or_nonempty with e | ⟨s2, hs2⟩
    · refine ⟨s1, s1, (mem_erase.1 hs1).2, (mem_erase.1 hs1).2, fun s hs => ?_⟩
      by_contra k
      push Not at k
      have := mem_erase.2 ⟨k.2.1, mem_erase.2 ⟨k.1, hs⟩⟩; rw [e] at this; exact absurd this (notMem_empty _)
    · refine ⟨s1, s2, (mem_erase.1 hs1).2, (mem_erase.1 (mem_erase.1 hs2).2).2, fun s hs => ?_⟩
      by_contra k
      push Not at k
      exact k.2.2 (card_le_one.1 c s (mem_erase.2 ⟨k.2.1, mem_erase.2 ⟨k.1, hs⟩⟩) s2 hs2)
  let S : Fin 3 → Sym2 V := ![s0, s1, s2]
  have hS : ∀ i, s((S i).out.1, (S i).out.2) = S i := fun i => Quot.out_eq (S i)
  have cf : ∀ i, Cf G lab (S i).out.1 (S i).out.2 := fun i => by
    rw [← mem_Cs, hS]; fin_cases i
    exacts [hs0, h1, h2]
  refine (pick_or_bridge N cf).imp_left fun p => ind3_of_pick (c := lab) p fun v w hvw => ?_
  have hi : ∃ i, s(v, w) = S i := by
    rcases hs _ (mem_Cs.2 hvw) with k | k | k
    exacts [⟨0, k⟩, ⟨1, k⟩, ⟨2, k⟩]
  obtain ⟨i, hi⟩ := hi
  rw [← hS i, Sym2.eq_iff] at hi
  exact ⟨i, hi⟩

variable {x y f g h j : V}

theorem Bridge.symm (B : Bridge G lab x y f g h j) : Bridge G lab y x h j f g := ⟨B.xy.symm, B.hj, B.fg, B.yh, B.yj, B.xf, B.xg⟩

/-- The rays of a bridge are different. -/
theorem Bridge.ne (N : Nice G lab) (B : Bridge G lab x y f g h j) : y ≠ f ∧ y ≠ g ∧ f ≠ h ∧ f ≠ j ∧ g ≠ h ∧ g ≠ j ∧ lab f ≠ lab x := by
  have l1 : lab f ≠ lab x := fun e => N.tri x f g ⟨B.xf, e.symm⟩ B.fg B.xg
  have l2 : lab h ≠ lab y := fun e => N.tri y h j ⟨B.yh, e.symm⟩ B.hj B.yj
  have a1 : y ≠ f := fun e => l1 (by rw [← e]; exact B.xy.2.symm)
  have a2 : y ≠ g := fun e => l1 (B.fg.2.trans (by rw [← e]; exact B.xy.2.symm))
  have key : ∀ f' g' h' , G.Adj x f' → G.Adj x g' → G.Adj f' g' → y ≠ g' → f' ≠ h' ∨ ¬G.Adj y h' := fun f' g' h' k1 k2 k3 ne => by
    by_contra k
    push Not at k
    obtain ⟨rfl, k⟩ := k
    exact ne (N.uniq x f' y g' k1.ne B.xy.1.symm k k2.symm k3.symm)
  exact ⟨a1, a2, (key f g h B.xf B.xg B.fg.1 a2).resolve_right (fun k => k B.yh), (key f g j B.xf B.xg B.fg.1 a2).resolve_right (fun k => k B.yj),
    (key g f h B.xg B.xf B.fg.1.symm a1).resolve_right (fun k => k B.yh), (key g f j B.xg B.xf B.fg.1.symm a1).resolve_right (fun k => k B.yj), l1⟩

/-- In a bridge the three conflicts are different, so they are all when there are at most three. -/
theorem Bridge.all (N : Nice G lab) (B : Bridge G lab x y f g h j) (hc : (Cs G lab).card ≤ 3) :
    Cs G lab = {s(x, y), s(f, g), s(h, j)} := by
  obtain ⟨n1, n2, n3, n4, n5, n6, -⟩ := B.ne N
  obtain ⟨m1, m2, -⟩ := B.symm.ne N
  symm
  refine eq_of_subset_of_card_le (fun s hs => ?_) ?_
  · simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    exacts [mem_Cs.2 B.xy, mem_Cs.2 B.fg, mem_Cs.2 B.hj]
  · have a : s(x, y) ≠ s(f, g) := fun e => by
      rcases Sym2.eq_iff.1 e with k | k
      exacts [n2 k.2, n1 k.2]
    have b : s(x, y) ≠ s(h, j) := fun e => by
      rcases Sym2.eq_iff.1 e with k | k
      exacts [m1 k.1, m2 k.1]
    have c : s(f, g) ≠ s(h, j) := fun e => by
      rcases Sym2.eq_iff.1 e with k | k
      exacts [n3 k.1, n4 k.1]
    rw [card_insert_of_notMem (by simp [a, b]), card_pair c]; exact hc

/-- **The labels near `x`**: `l` is the label that neither `x` nor `f` has.  At most `d - r - 2` neighbours of `x` have it. -/
theorem few_labels (N : Nice G lab) (B : Bridge G lab x y f g h j) (hc : (Cs G lab).card ≤ 3)
    (hz : ∀ z, G.Adj x z → G.Adj y z → lab z = lab f) {l : Fin 3} (hl : l ≠ lab x) (hl' : l ≠ lab f) :
    ((G.neighborFinset x).filter fun w => lab w = l).card + (ba G x).card + 2 ≤ G.degree x := by
  have all := B.all N hc
  obtain ⟨n1, n2, n3, n4, n5, n6, -⟩ := B.ne N
  obtain ⟨m1, m2, -⟩ := B.symm.ne N
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_filter_add_card_filter_not (s := G.neighborFinset x) fun w => lab w = l, add_assoc]
  refine Nat.add_le_add_left ?_ _
  set P := (G.neighborFinset x).filter fun w => ¬lab w = l with hP
  have gP : g ∈ P := by simp [hP, B.xg, ← B.fg.2, hl'.symm]
  have yP : y ∈ P := by simp [hP, B.xy.1, ← B.xy.2, hl.symm]
  have c : ((P.erase g).erase y).card + 2 = P.card := by
    have h1 := card_erase_add_one (mem_erase.2 ⟨n2, yP⟩)
    have h2 := card_erase_add_one gP
    omega
  rw [← c]
  refine Nat.add_le_add_right ?_ 2
  have pick : ∀ t ∈ ba G x, ∃ w ∈ t, w ∈ (P.erase g).erase y := by
    intro t
    refine Sym2.ind (fun p q => ?_) t
    intro ht
    obtain ⟨pq, xp, xq⟩ := mem_ba.1 ht
    have good : ∀ w, G.Adj x w → lab w ≠ l → w ≠ g → w ≠ y → w ∈ (P.erase g).erase y := fun w h1 h2 h3 h4 =>
      mem_erase.2 ⟨h4, mem_erase.2 ⟨h3, mem_filter.2 ⟨by simpa using h1, h2⟩⟩⟩
    -- the base `xfg`
    have fgood := good f B.xf hl'.symm B.fg.1.ne n1.symm
    by_cases g1 : p = g
    · subst g1
      have : q = f := N.uniq x p q f B.xg.ne xq.symm pq.symm B.xf.symm B.fg.1
      subst this; exact ⟨q, by simp, fgood⟩
    by_cases g2 : q = g
    · subst g2
      have : p = f := N.uniq x q p f B.xg.ne xp.symm pq B.xf.symm B.fg.1
      subst this; exact ⟨p, by simp, fgood⟩
    by_cases y1 : p = y
    · subst y1
      exact ⟨q, by simp, good q xq (by rw [hz q xq pq]; exact hl'.symm) g2 pq.ne'⟩
    by_cases y2 : q = y
    · subst y2
      exact ⟨p, by simp, good p xp (by rw [hz p xp pq.symm]; exact hl'.symm) g1 pq.ne⟩
    by_cases lp : lab p = l
    swap
    · exact ⟨p, by simp, good p xp lp g1 y1⟩
    by_cases lq : lab q = l
    swap
    · exact ⟨q, by simp, good q xq lq g2 y2⟩
    exfalso
    have : s(p, q) ∈ Cs G lab := mem_Cs.2 ⟨pq, lp.trans lq.symm⟩
    rw [all] at this
    simp only [mem_insert, mem_singleton, Sym2.eq_iff] at this
    rcases this with (k | k) | (k | k) | (k | k)
    · exact xp.ne k.1.symm
    · exact y1 k.1
    · exact g2 k.2
    · exact g1 k.1
    · -- `h`, `j` have the common neighbour `y` only
      exact B.xy.1.ne (N.uniq h j x y B.hj.1.ne (k.1 ▸ xp) (k.2 ▸ xq) B.yh B.yj)
    · exact B.xy.1.ne (N.uniq h j x y B.hj.1.ne (k.2 ▸ xq) (k.1 ▸ xp) B.yh B.yj)
  have : Nonempty V := ⟨x⟩
  choose! φ h1 h2 using pick
  refine card_le_card_of_injOn φ h2 fun t ht t' ht' e => ?_
  exact ba_disj N ht ht' (h1 t ht) (e ▸ h1 t' ht')

/-- **062g section 2**: if at most three slots at `x` are left, changing one label gives independent holes. -/
theorem relabel (N : Nice G lab) (B : Bridge G lab x y f g h j) (hc : (Cs G lab).card ≤ 3)
    (hz : ∀ z, G.Adj x z → G.Adj y z → lab z = lab f) (hfh : lab f = lab h) (hd : G.degree x ≤ (ba G x).card + 3) : Ind3 G := by
  have all := B.all N hc
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := B.ne N
  obtain ⟨m1, m2, -⟩ := B.symm.ne N
  obtain ⟨l, hl, hl'⟩ : ∃ l : Fin 3, l ≠ lab x ∧ l ≠ lab f := by
    generalize lab x = p; generalize lab f = q; revert p q; decide
  have few := few_labels N B hc hz hl hl'
  have one : ((G.neighborFinset x).filter fun w => lab w = l).card ≤ 1 := by omega
  -- a ray `z` that is the only possible new conflict
  obtain ⟨z, zl, hzz⟩ : ∃ z, (z = x ∨ (G.Adj x z ∧ lab z = l)) ∧ ∀ w, G.Adj x w → lab w = l → w = z := by
    rcases ((G.neighborFinset x).filter fun w => lab w = l).eq_empty_or_nonempty with e | ⟨z, hz⟩
    · refine ⟨x, Or.inl rfl, fun w h1 h2 => ?_⟩
      have : w ∈ (G.neighborFinset x).filter fun w => lab w = l := mem_filter.2 ⟨by simpa using h1, h2⟩
      rw [e] at this; exact absurd this (notMem_empty _)
    · have hz' := mem_filter.1 hz
      exact ⟨z, Or.inr ⟨by simpa using hz'.1, hz'.2⟩, fun w h1 h2 => card_le_one.1 one w (mem_filter.2 ⟨by simpa using h1, h2⟩) z hz⟩
  -- the other ends
  have A : ∀ w, (w = h ∨ w = j) → ∃ u, (u = f ∨ u = g) ∧ ¬G.Adj u w := fun w hw => by
    by_contra k
    push Not at k
    have : x = w := N.uniq f g x w B.fg.1.ne B.xf B.xg (k f (Or.inl rfl)).symm (k g (Or.inr rfl)).symm
    rcases hw with e | e
    exacts [m1 (this.trans e), m2 (this.trans e)]
  have lg : lab g = lab f := B.fg.2.symm
  have lj : lab j = lab f := B.hj.2.symm.trans hfh.symm
  rcases zl with rfl | ⟨xz, zl⟩
  · -- no new conflict: two holes
    obtain ⟨u, hu, uh⟩ := A h (Or.inl rfl)
    refine ⟨{u, h}, card_le_two.trans (by norm_num), ?_, Function.update lab z l, ?_⟩
    · intro v hv w hw
      simp only [mem_insert, mem_singleton] at hv hw
      rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
      exacts [G.irrefl, uh, fun k => uh k.symm, G.irrefl]
    · intro v w hv hw hvw e
      simp only [mem_insert, mem_singleton, not_or] at hv hw
      by_cases e1 : v = z
      · subst e1
        rw [Function.update_self, Function.update_of_ne hvw.ne'] at e
        exact hvw.ne' (hzz w hvw e.symm)
      by_cases e2 : w = z
      · subst e2
        rw [Function.update_self, Function.update_of_ne hvw.ne] at e
        exact hvw.ne (hzz v hvw.symm e)
      rw [Function.update_of_ne e1, Function.update_of_ne e2] at e
      have : s(v, w) ∈ Cs G lab := mem_Cs.2 ⟨hvw, e⟩
      rw [all] at this
      simp only [mem_insert, mem_singleton, Sym2.eq_iff] at this
      rcases this with (k | k) | (k | k) | (k | k)
      · exact e1 k.1
      · exact e2 k.2
      · rcases hu with rfl | rfl
        exacts [hv.1 k.1, hw.1 k.2]
      · rcases hu with rfl | rfl
        exacts [hw.1 k.2, hv.1 k.1]
      · exact hv.2 k.1
      · exact hw.2 k.2
  · have zf : z ≠ f := fun e => hl' (by rw [← zl, e])
    have zg : z ≠ g := fun e => hl' (by rw [← zl, e, lg])
    have zy : z ≠ y := fun e => hl (by rw [← zl, e, ← B.xy.2])
    have nf : ¬G.Adj z f := fun k => zg (N.uniq x f z g B.xf.ne xz.symm k B.xg.symm B.fg.1.symm)
    have ng : ¬G.Adj z g := fun k => zf (N.uniq x g z f B.xg.ne xz.symm k B.xf.symm B.fg.1)
    obtain ⟨w, hw, zw⟩ : ∃ w, (w = h ∨ w = j) ∧ ¬G.Adj z w := by
      by_contra k
      push Not at k
      exact zy (N.uniq h j z y B.hj.1.ne (k h (Or.inl rfl)) (k j (Or.inr rfl)) B.yh B.yj)
    obtain ⟨u, hu, uw⟩ := A w hw
    have zu : ¬G.Adj z u := by rcases hu with rfl | rfl <;> assumption
    refine ⟨{z, u, w}, card_le_three, ?_, Function.update lab x l, ?_⟩
    · intro v hv v' hv'
      simp only [mem_insert, mem_singleton] at hv hv'
      rcases hv with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl
      exacts [G.irrefl, zu, zw, fun k => zu k.symm, G.irrefl, uw, fun k => zw k.symm, fun k => uw k.symm, G.irrefl]
    · intro v v' hv hv' hvw e
      simp only [mem_insert, mem_singleton, not_or] at hv hv'
      by_cases e1 : v = x
      · subst e1
        rw [Function.update_self, Function.update_of_ne hvw.ne'] at e
        exact hv'.1 (hzz v' hvw e.symm)
      by_cases e2 : v' = x
      · subst e2
        rw [Function.update_self, Function.update_of_ne hvw.ne] at e
        exact hv.1 (hzz v hvw.symm e)
      rw [Function.update_of_ne e1, Function.update_of_ne e2] at e
      have : s(v, v') ∈ Cs G lab := mem_Cs.2 ⟨hvw, e⟩
      rw [all] at this
      simp only [mem_insert, mem_singleton, Sym2.eq_iff] at this
      rcases this with (k | k) | (k | k) | (k | k)
      · exact e1 k.1
      · exact e2 k.2
      · rcases hu with rfl | rfl
        exacts [hv.2.1 k.1, hv'.2.1 k.2]
      · rcases hu with rfl | rfl
        exacts [hv'.2.1 k.2, hv.2.1 k.1]
      · rcases hw with rfl | rfl
        exacts [hv.2.2 k.1, hv'.2.2 k.2]
      · rcases hw with rfl | rfl
        exacts [hv'.2.2 k.2, hv.2.2 k.1]

end IndependentHoles
