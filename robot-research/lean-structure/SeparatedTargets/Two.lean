import SeparatedTargets.One

/-! # Section 2 of 055e: sources in different bases -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts Classical

namespace SeparatedTargets

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {A B D t : Finset V} {a b u v w f g : V} {c : Set V}

/-- Two adjacent sources in different bases point to each other. -/
theorem adjacent_mutual (s : Source x F A a v) (s' : Source x F D b w) (hAD : A ≠ D) (hab : (orthGraph x).Adj a b) : b = v ∧ a = w :=
  ⟨(s.near b hab).resolve_left fun k => hAD (s'.only A s.base k), (s'.near a hab.symm).resolve_left fun k => hAD (s.only D s'.base k).symm⟩

theorem base_ne (h : Listed x F) (s : Source x F A a v) (s' : Source x F D b w) (hab : a ≠ b) (hn : ¬(orthGraph x).Adj a b) : A ≠ D := by
  rintro rfl; exact hn (mates_adj h s.base s.mem s'.mem hab)

/-! ### Families of sources: the targets are never all 0 -/

/-- **Three pairwise nonadjacent sources (eleven bases); in general `T - 8`: the targets are not in a common plane.**  For `T` bases and
`k` pairwise nonadjacent sources whose targets are at a right angle to `n`: `k + 9 ≤ T`. -/
theorem plane_general (h : Listed x F) {S : Finset V} {A : V → Finset V} {τ : V → V} (hs : ∀ a ∈ S, Source x F (A a) a (τ a))
    (hn : ∀ a ∈ S, ∀ b ∈ S, ¬(orthGraph x).Adj a b) {n : E} (h0 : n ≠ 0) (hp : ∀ a ∈ S, ⟪n, x (τ a)⟫_ℝ = 0) : S.card + 9 ≤ F.card := by
  have := (forbid_zeros (F := F \ S.image A) (S := τ '' ↑S) h.rays (fun t ht => h.base t (Finset.mem_sdiff.1 ht).1) h0
    (by rintro _ ⟨a, ha, rfl⟩; exact hp a ha) fun c hc => by
      obtain ⟨a, ha, k⟩ := restore h hs hn hc; exact ⟨_, ⟨a, ha, rfl⟩, k⟩).2
  have := card_dropped h hs hn
  omega

/-- **The quantitative form**: if any `m` bases leave the margin `d` (027e), then for `T - m` or more pairwise nonadjacent sources every
direction `p` has a target with squared cosine larger than `d`. -/
theorem margin_general {m : ℕ} {d : ℝ} (hm : SevenApart.Margin m d) (h : Listed x F) {S : Finset V} {A : V → Finset V} {τ : V → V}
    (hs : ∀ a ∈ S, Source x F (A a) a (τ a)) (hn : ∀ a ∈ S, ∀ b ∈ S, ¬(orthGraph x).Adj a b) (hk : F.card ≤ m + S.card) {p : E} (h0 : p ≠ 0) :
    ∃ a ∈ S, d < ThreeSquares.cosSq p (x (τ a)) := by
  obtain ⟨c, h1, h2, h3⟩ := hm V x p (F \ S.image A) h.rays h0 (fun t ht => h.base t (Finset.mem_sdiff.1 ht).1)
    (by have := card_dropped h hs hn; omega)
  obtain ⟨a, ha, k⟩ := restore h hs hn (colours_iff.2 ⟨h1, h2⟩)
  exact ⟨a, ha, h3 _ k⟩

/-! ### Two sources -/

/-- **The targets of two nonadjacent sources are never both 0** when both source bases are deleted.  Any number of bases. -/
theorem not_both_zero (h : Listed x F) (s : Source x F A a v) (s' : Source x F D b w) (hab : a ≠ b) (hn : ¬(orthGraph x).Adj a b)
    (hc : Colours (orthGraph x) ((F.erase A).erase D) c) : v ∈ c ∨ w ∈ c := by
  have irr := (orthGraph x).loopless.irrefl
  obtain ⟨z, hz, k⟩ := restore h (S := {a, b}) (A := fun z => if z = a then A else D) (τ := fun z => if z = a then v else w) (c := c)
    (by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · simpa using s
      · rw [Finset.mem_singleton.1 hz]; simpa [Ne.symm hab] using s')
    (by
      intro p hp q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      exacts [irr _, hn, fun k => hn k.symm, irr _])
    (by
      convert hc using 1
      ext t
      simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, ite_true,
        Ne.symm hab, ite_false, Finset.mem_erase, not_or]
      tauto)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact Or.inl (by simpa using k)
  · exact Or.inr (by simpa [Ne.symm hab] using k)

theorem card_dd (s : Source x F A a v) (s' : Source x F D b w) (hAD : A ≠ D) : ((F.erase A).erase D).card + 2 = F.card := by
  have h1 := Finset.card_erase_add_one (Finset.mem_erase.2 ⟨hAD.symm, s'.base⟩)
  have h2 := Finset.card_erase_add_one s.base
  omega

/-- **Either target can be 1 while the other is 0, and they are never both 0.** -/
theorem two_targets (h : Listed x F) (hT : F.card ≤ 11) (s : Source x F A a v) (s' : Source x F D b w) (hab : a ≠ b)
    (hn : ¬(orthGraph x).Adj a b) : ¬Occurs (orthGraph x) ((F.erase A).erase D) v w false false ∧
      Occurs (orthGraph x) ((F.erase A).erase D) v w true false ∧ Occurs (orthGraph x) ((F.erase A).erase D) v w false true := by
  have hc := card_dd s s' (base_ne h s s' hab hn)
  have hb := base_two (A := A) (B := D) h
  refine ⟨fun ⟨c, hc, h1, h2⟩ => ?_, ?_, ?_⟩
  · rcases not_both_zero h s s' hab hn hc with k | k
    · simpa using h1.1 k
    · simpa using h2.1 k
  · obtain ⟨c, k, hw⟩ := zero_possible h.rays hb (by omega) w
    exact ⟨c, k, by simpa using (not_both_zero h s s' hab hn k).resolve_right hw, by simpa using hw⟩
  · obtain ⟨c, k, hv⟩ := zero_possible h.rays hb (by omega) v
    exact ⟨c, k, by simpa using hv, by simpa using (not_both_zero h s s' hab hn k).resolve_left hv⟩

/-- **Both targets still lie in one of the nine bases that are left.** -/
theorem still_in_base (h : Listed x F) (hT : F.card ≤ 11) (s : Source x F A a v) (s' : Source x F D b w) (hab : a ≠ b)
    (hn : ¬(orthGraph x).Adj a b) : ∃ t ∈ (F.erase A).erase D, v ∈ t := by
  by_contra hno
  push Not at hno
  obtain ⟨c, k, hw⟩ := zero_possible h.rays (base_two (A := A) (B := D) h) (by have := card_dd s s' (base_ne h s s' hab hn); omega) w
  rcases not_both_zero h s s' hab hn (c := c \ {v}) ⟨fun p hp q hq => k.indep p hp.1 q hq.1, fun t ht => by
    obtain ⟨z, hz, hzc⟩ := k.meets t ht
    exact ⟨z, hz, hzc, fun e => hno t ht (e ▸ hz)⟩⟩ with m | m
  exacts [m.2 rfl, hw m.1]

/-- **A common neighbour of two targets of nonadjacent sources is in none of the nine bases.** -/
theorem common_outside (h : Listed x F) (hT : F.card ≤ 11) (s : Source x F A a v) (s' : Source x F D b w) (hab : a ≠ b)
    (hn : ¬(orthGraph x).Adj a b) (hv : (orthGraph x).Adj v u) (hw : (orthGraph x).Adj w u) : mult ((F.erase A).erase D) u = 0 := by
  have := never (u := u) h.rays (base_two (A := A) (B := D) h) fun c hc hu =>
    (not_both_zero h s s' hab hn hc).elim (fun k => hc.indep v k u hu hv) fun k => hc.indep w k u hu hw
  have := card_dd s s' (base_ne h s s' hab hn)
  omega

theorem mutual_no_common (h : Listed x F) (s : Source x F A a v) (s' : Source x F D b w) (hAD : A ≠ D) (hab : (orthGraph x).Adj a b)
    (hv : (orthGraph x).Adj v u) (hw : (orthGraph x).Adj w u) : False := by
  obtain ⟨rfl, rfl⟩ := adjacent_mutual s s' hAD hab
  rcases s.near u hw with k | rfl
  · exact s.out (in_base h s.base s.mem k hw.1 hab hv.symm)
  · exact hv.1 rfl

/-- **Section 2, common neighbours, as far as the argument goes.**  Sources in different bases, eleven bases: a common neighbour of the two
targets is one of the two sources, a mate of the other target, and that other target is a centre. -/
theorem common_neighbour (h : Listed x F) (hC : Covered F) (hT : F.card ≤ 11) (s : Source x F A a v) (s' : Source x F D b w) (hAD : A ≠ D)
    (hv : (orthGraph x).Adj v u) (hw : (orthGraph x).Adj w u) : (u = a ∧ w ∈ A ∧ mult F w = 2) ∨ (u = b ∧ v ∈ D ∧ mult F v = 2) := by
  by_cases hab : (orthGraph x).Adj a b
  · exact (mutual_no_common h s s' hAD hab hv hw).elim
  have hne : a ≠ b := by rintro rfl; exact hAD (s.base_unique s')
  have key : ∀ {A D : Finset V} {a b v w : V}, Source x F A a v → Source x F D b w → (orthGraph x).Adj v u → (orthGraph x).Adj w u → a ≠ b →
      u ∈ A → u = a ∧ w ∈ A ∧ mult F w = 2 := by
    intro A D a b v w s s' hv hw hne hu
    obtain rfl := s.unique_in h hu hv
    have hwA : w ∈ A := (s.near w hw.symm).resolve_right fun k => hne (targets_distinct h hT s (k ▸ s'))
    refine ⟨rfl, hwA, ?_⟩
    have hpos := (mult_pos (v := w)).2 ⟨A, s.base, hwA⟩
    by_contra h2
    have h1 : mult F w = 1 := by have := h.mult_le w; omega
    obtain ⟨g, k1, k2, k3⟩ := mate_two_extra h hT s' s.base hwA s.mem hw.1.symm h1 v
    exact (s.near g k1).elim k2 k3
  obtain ⟨t, ht, hut⟩ := hC u
  have h0 := common_outside h hT s s' hne hab hv hw
  by_cases hA : t = A
  · exact Or.inl (key s s' hv hw hne (hA ▸ hut))
  by_cases hD : t = D
  · exact Or.inr (key s' s hw hv hne.symm (hD ▸ hut))
  · have := (mult_pos (F := (F.erase A).erase D) (v := u)).2 ⟨t, Finset.mem_erase.2 ⟨hD, Finset.mem_erase.2 ⟨hA, ht⟩⟩, hut⟩
    omega

/-- **Targets of sources in different bases have disjoint neighbourhoods**, if both are private (not needed for the text's claim, but for
its proof). -/
theorem disjoint_of_private (h : Listed x F) (hC : Covered F) (hT : F.card ≤ 11) (s : Source x F A a v) (s' : Source x F D b w) (hAD : A ≠ D)
    (hv1 : mult F v ≠ 2) (hw1 : mult F w ≠ 2) : Disjoint {u | (orthGraph x).Adj v u} {u | (orthGraph x).Adj w u} :=
  Set.disjoint_left.2 fun _ k1 k2 => (common_neighbour h hC hT s s' hAD k1 k2).elim (fun k => hw1 k.2.2) fun k => hv1 k.2.2

/-- The common neighbours are never targets, whatever the two targets are. -/
theorem common_not_target (h : Listed x F) (hC : Covered F) (hT : F.card ≤ 11) (s : Source x F A a v) (s' : Source x F D b w) (hAD : A ≠ D)
    (hv : (orthGraph x).Adj v u) (hw : (orthGraph x).Adj w u) (r : Source x F B g u) : False := by
  have p1 := target_private h hT r hv.symm
  have p2 := target_private h hT r hw.symm
  rcases common_neighbour h hC hT s s' hAD hv hw with k | k <;> omega

/-- Two sources in one base: their targets are not adjacent. -/
theorem same_base_not_adj (h : Listed x F) (hT : F.card ≤ 11) (s : Source x F A a v) (s' : Source x F A b w) : ¬(orthGraph x).Adj v w := fun k => by
  obtain ⟨⟨c, hc⟩, h1⟩ := forcesOne h hT s
  exact hc.indep v (h1 c hc) w (forced h s' hc) k

/-- **No two targets lie in the same base.** -/
theorem no_common_base (h : Listed x F) (hC : Covered F) (hT : F.card ≤ 11) (s : Source x F A a v) (s' : Source x F D b w) (hab : a ≠ b)
    (ht : t ∈ F) (hv : v ∈ t) (hw : w ∈ t) : False := by
  have hvw : v ≠ w := by rintro rfl; exact hab (targets_distinct h hT s s')
  by_cases hAD : A = D
  · subst hAD; exact same_base_not_adj h hT s s' (mates_adj h ht hv hw hvw)
  obtain ⟨p, q, h1, h2, h3, hm⟩ := triple_at (h.base t ht) hv
  obtain ⟨u, hu, huv, huw⟩ : ∃ u ∈ t, u ≠ v ∧ u ≠ w := by
    rcases (hm w).1 hw with rfl | rfl | rfl
    · exact absurd rfl hvw
    · exact ⟨q, (hm q).2 (by simp), h2.symm, h3.symm⟩
    · exact ⟨p, (hm p).2 (by simp), h1.symm, h3⟩
  rcases common_neighbour h hC hT s s' hAD (mates_adj h ht hv hu huv.symm) (mates_adj h ht hw hu huw.symm) with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact s.out (s.only t ht hu ▸ hv)
  · exact s'.out (s'.only t ht hu ▸ hw)

/-- **A target that is a mate of another target's source**: only in the exceptional position. -/
theorem exceptional_of (h : Listed x F) (hT : F.card ≤ 11) (s : Source x F A a v) (r : Source x F D b w) (hw : w ∈ A) (hwa : w ≠ a) :
    Exceptional x F a := by
  refine ⟨A, v, w, s, hw, ⟨D, b, r⟩, ?_⟩
  rcases mate_cases h hT r s.base hw s.mem hwa.symm with k | ⟨k, -⟩
  · obtain ⟨g, k1, k2, k3⟩ := k v
    exact ((s.near g k1).elim k2 k3).elim
  · exact (centre_isolated h hT r k).1

end SeparatedTargets
