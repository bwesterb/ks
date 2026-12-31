import SeparatedTargets.Main
import AtMost36.Rules
import EndpointCaps.Lines

/-! # Section 4 of 055e: the path of four centres (line 3 of `flat11.txt`)

The numbers `k = z + m + q` and Rules 1', 2 and V are those of `EndPrices` and `AtMost36` (math-model 031, 031c), where they are proved. -/

open TriangleRules Exchange Cutting TypeCosts Classical

namespace SeparatedTargets

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {A B D t : Finset V} {a b u v w f g y : V}

/-- Every centre has a mate that is a centre. -/
def CentresLinked (F : Finset (Finset V)) : Prop := ∀ v, mult F v = 2 → ∃ t ∈ F, ∃ w ∈ t, v ∈ t ∧ w ≠ v ∧ mult F w = 2

/-- **If every centre has a centre mate, no centre is a target.** -/
theorem no_centre_target (h : Listed x F) (hC : Covered F) (hT : F.card ≤ 11) (hl : CentresLinked F) (hv : IsTarget x F v) : mult F v = 1 := by
  refine (one_or_two h hC hT v).resolve_right fun h2 => ?_
  obtain ⟨A, a, s⟩ := hv
  obtain ⟨t, ht, w, hw, hvt, hwv, hw2⟩ := hl v h2
  have := target_private h hT s (mates_adj h ht hvt hw hwv.symm)
  omega

/-- **Then a source sends its extra pair to a private ray in a loose base, all neighbours of which are private, and both mates of which have at
least four neighbours.** -/
theorem loose_target [Finite V] (h : Listed x F) (hC : Covered F) (hT : F.card ≤ 11) (hl : CentresLinked F) (s : Source x F A a v) :
    mult F v = 1 ∧ (∀ w, (orthGraph x).Adj v w → mult F w = 1) ∧
      ∀ B ∈ F, v ∈ B → (∀ w ∈ B, mult F w = 1) ∧ ∀ w ∈ B, w ≠ v → 4 ≤ deg x w := by
  have h1 := no_centre_target h hC hT hl ⟨A, a, s⟩
  have h2 : ∀ w, (orthGraph x).Adj v w → mult F w = 1 := fun w hw => by
    have := target_private h hT s hw; have := one_or_two h hC hT w; omega
  refine ⟨h1, h2, fun B hB hv => ⟨fun w hw => ?_, fun w hw hwv => mate_deg h hT s h1 hB hv hw hwv⟩⟩
  by_cases k : w = v
  · rw [k, h1]
  · exact h2 w (mates_adj h hB hv hw (Ne.symm k))

/-- `c₁, c₂, c₃, c₄` are all the centres, and in this order they form a path under sharing a base. -/
structure CentrePath (F : Finset (Finset V)) (c₁ c₂ c₃ c₄ : V) : Prop where
  centre : ∀ v, mult F v = 2 ↔ v = c₁ ∨ v = c₂ ∨ v = c₃ ∨ v = c₄
  ne : c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₁ ≠ c₄ ∧ c₂ ≠ c₃ ∧ c₂ ≠ c₄ ∧ c₃ ≠ c₄
  b₁₂ : ∃ t ∈ F, c₁ ∈ t ∧ c₂ ∈ t
  b₂₃ : ∃ t ∈ F, c₂ ∈ t ∧ c₃ ∈ t
  b₃₄ : ∃ t ∈ F, c₃ ∈ t ∧ c₄ ∈ t
  n₁₃ : ∀ t ∈ F, ¬(c₁ ∈ t ∧ c₃ ∈ t)
  n₂₄ : ∀ t ∈ F, ¬(c₂ ∈ t ∧ c₄ ∈ t)
  n₁₄ : ∀ t ∈ F, ¬(c₁ ∈ t ∧ c₄ ∈ t)

section path
variable {c₁ c₂ c₃ c₄ : V}

theorem CentrePath.symm (p : CentrePath F c₁ c₂ c₃ c₄) : CentrePath F c₄ c₃ c₂ c₁ := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := p.ne
  exact ⟨fun v => by rw [p.centre]; tauto, ⟨n6.symm, n5.symm, n3.symm, n4.symm, n2.symm, n1.symm⟩,
    p.b₃₄.imp fun _ k => ⟨k.1, k.2.symm⟩, p.b₂₃.imp fun _ k => ⟨k.1, k.2.symm⟩, p.b₁₂.imp fun _ k => ⟨k.1, k.2.symm⟩,
    fun t ht k => p.n₂₄ t ht k.symm, fun t ht k => p.n₁₃ t ht k.symm, fun t ht k => p.n₁₄ t ht k.symm⟩

theorem CentrePath.linked (p : CentrePath F c₁ c₂ c₃ c₄) : CentresLinked F := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := p.ne
  obtain ⟨t, ht, k1, k2⟩ := p.b₁₂
  obtain ⟨s, hs, k3, k4⟩ := p.b₃₄
  intro v hv
  rcases (p.centre v).1 hv with rfl | rfl | rfl | rfl
  exacts [⟨t, ht, c₂, k2, k1, n1.symm, (p.centre _).2 (by simp)⟩, ⟨t, ht, c₁, k1, k2, n1, (p.centre _).2 (by simp)⟩,
    ⟨s, hs, c₄, k4, k3, n6.symm, (p.centre _).2 (by simp)⟩, ⟨s, hs, c₃, k3, k4, n6, (p.centre _).2 (by simp)⟩]

/-- **No extra pair joins two centres**: a triangle on an extra pair, or a square. -/
theorem CentrePath.no_extra (h : Listed x F) (p : CentrePath F c₁ c₂ c₃ c₄) (hv : mult F v = 2) (hw : mult F w = 2)
    (k : (orthGraph x).Adj v w) : ∃ t ∈ F, v ∈ t ∧ w ∈ t := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := p.ne
  obtain ⟨r, hr, r1, r2⟩ := p.b₁₂
  obtain ⟨s, hs, s2, s3⟩ := p.b₂₃
  obtain ⟨t, ht, t3, t4⟩ := p.b₃₄
  have e12 := mates_adj h hr r1 r2 n1
  have e23 := mates_adj h hs s2 s3 n4
  have e34 := mates_adj h ht t3 t4 n6
  have x13 : ¬(orthGraph x).Adj c₁ c₃ := fun k => p.n₁₃ r hr ⟨r1, in_base h hr r1 r2 n1 k e23⟩
  have x24 : ¬(orthGraph x).Adj c₂ c₄ := fun k => p.n₂₄ s hs ⟨s2, in_base h hs s2 s3 n4 k e34⟩
  have x14 : ¬(orthGraph x).Adj c₁ c₄ := fun k => n5 (common h n2 e12 e23.symm k e34)
  rcases (p.centre v).1 hv with rfl | rfl | rfl | rfl <;> rcases (p.centre w).1 hw with rfl | rfl | rfl | rfl
  exacts [(k.1 rfl).elim, ⟨r, hr, r1, r2⟩, (x13 k).elim, (x14 k).elim, ⟨r, hr, r2, r1⟩, (k.1 rfl).elim, ⟨s, hs, s2, s3⟩, (x24 k).elim,
    (x13 k.symm).elim, ⟨s, hs, s3, s2⟩, (k.1 rfl).elim, ⟨t, ht, t3, t4⟩, (x14 k.symm).elim, (x24 k.symm).elim, ⟨t, ht, t4, t3⟩, (k.1 rfl).elim]

end path

/-! ### The numbers `k` -/

section numbers
variable [Fintype V] {c₁ c₂ c₃ c₄ : V}
open EndPrices (IsShared kk zz mm qq mates partners partner_iff)

theorem bases_same (x : V → E) : EndPrices.bases (orthGraph x) = bases x := by
  ext t; rw [EndPrices.mem_bases, mem_bases]; rfl

theorem numBases_same (v : V) : EndPrices.numBases (orthGraph x) v = mult (bases x) v := by
  unfold EndPrices.numBases SharedWinner.basesAt mult; rw [bases_same]

theorem shared_same (h : Eleven x) (v : V) : IsShared (orthGraph x) v ↔ mult (bases x) v = 2 := by
  have h1 : IsShared (orthGraph x) v ↔ 2 ≤ mult (bases x) v := by rw [← numBases_same]; exact Iff.rfl
  have := h.private_or_centre v
  rw [h1]; omega

theorem rules (h : Eleven x) : AtMost36.Rules (orthGraph x) :=
  AtMost36.rulesTheorem x h.ks (fun v => by rw [numBases_same]; exact h.private_or_centre v) (by rw [bases_same]; exact h.card)

/-- **An extra pair from a centre with `k = 4` goes to a ray with `k ≤ 3`.** -/
theorem extra_low (h : Eleven x) (h4 : kk (orthGraph x) v = 4) (hy : Partner (orthGraph x) v y) : kk (orthGraph x) y ≤ 3 := by
  have := (rules h).pair v y hy; omega

/-- **A private ray with a centre mate and an extra pair to a centre has `k ≥ 4`**, if no centre is a target. -/
theorem contact_high (h : Eleven x) (hl : CentresLinked (bases x)) {c e : V} (hc : mult (bases x) c = 2) (he : mult (bases x) e = 2)
    (hy1 : mult (bases x) y = 1) (ht : t ∈ bases x) (hyt : y ∈ t) (het : e ∈ t) (hy : Partner (orthGraph x) c y) : 4 ≤ kk (orthGraph x) y := by
  have hL := h.listed
  obtain ⟨k1, k2⟩ := partner_iff.1 hy
  rw [bases_same] at k2
  have hye : y ≠ e := by rintro rfl; omega
  have hz : 1 ≤ zz (orthGraph x) y := Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
    mates_adj hL ht hyt het hye, fun p => (partner_iff.1 p).2 ⟨t, by rwa [bases_same], hyt, het⟩⟩, (shared_same h e).2 he⟩⟩
  have hcp : Partner (orthGraph x) y c := partner_iff.2 ⟨k1.symm, by rw [bases_same]; rintro ⟨r, hr, m1, m2⟩; exact k2 ⟨r, hr, m2, m1⟩⟩
  have hcp' : c ∈ partners (orthGraph x) y := Finset.mem_filter.2 ⟨Finset.mem_univ _, hcp⟩
  have hq : 1 ≤ qq (orthGraph x) y := Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨hcp', (shared_same h c).2 hc⟩⟩
  have hm : 2 ≤ mm (orthGraph x) y := by
    by_contra hlt
    have h1 : (partners (orthGraph x) y).card ≤ 1 := by unfold mm at hlt; omega
    -- otherwise `y` is a source with the centre `c` as target
    have s : Source x (bases x) t y c := ⟨ht, hyt, fun r hr hyr => only_of_le hy1.le ht hyt hr hyr, k1.symm, fun hct => k2 ⟨t, ht, hct, hyt⟩,
      fun w hw => by
        by_cases k : Partner (orthGraph x) y w
        · exact Or.inr (Finset.card_le_one.1 h1 w (Finset.mem_filter.2 ⟨Finset.mem_univ _, k⟩) c hcp')
        · rw [partner_iff, not_and, not_not, bases_same] at k
          obtain ⟨r, hr, m1, m2⟩ := k hw
          exact Or.inl (only_of_le hy1.le ht hyt hr m1 ▸ m2)⟩
    have := no_centre_target hL h.covered h.card.le hl ⟨t, y, s⟩
    omega
  unfold kk; omega

/-- **The two end centres of the path do not both have `k = 4`.** -/
theorem ends_not_both (h : Eleven x) (p : CentrePath (bases x) c₁ c₂ c₃ c₄) :
    ¬(kk (orthGraph x) c₁ = 4 ∧ kk (orthGraph x) c₄ = 4) := by
  rintro ⟨h1, h4⟩
  have hL := h.listed
  have m1 : mult (bases x) c₁ = 2 := (p.centre _).2 (by simp)
  have m4 : mult (bases x) c₄ = 2 := (p.centre _).2 (by simp)
  -- one side: an extra pair from `c` to a mate `y` of `e`
  have key : ∀ {c d d' e : V}, CentrePath (bases x) c d d' e → kk (orthGraph x) c = 4 → ∀ y ∈ mates (orthGraph x) e,
      (orthGraph x).Adj c y → False := by
    intro c d d' e p hc4 y hy hcy
    have mc : mult (bases x) c = 2 := (p.centre _).2 (by simp)
    have me : mult (bases x) e = 2 := (p.centre _).2 (by simp)
    obtain ⟨k1, k2⟩ := (Finset.mem_filter.1 hy).2
    rw [partner_iff, not_and, not_not, bases_same] at k2
    obtain ⟨t, ht, het, hyt⟩ := k2 k1
    rcases h.private_or_centre y with hy1 | hy2
    · have hP : Partner (orthGraph x) c y := partner_iff.2 ⟨hcy, by
        rw [bases_same]; rintro ⟨r, hr, m1, m2⟩
        exact p.n₁₄ t ht ⟨only_of_le hy1.le ht hyt hr m2 ▸ m1, het⟩⟩
      have := extra_low h hc4 hP
      have := contact_high h p.linked mc me hy1 ht hyt het hP
      omega
    · -- a centre joined to both ends
      obtain ⟨r, hr, r1, r2⟩ := p.no_extra hL mc hy2 hcy
      rcases (p.centre y).1 hy2 with rfl | rfl | rfl | rfl
      exacts [hcy.1 rfl, p.n₂₄ t ht ⟨hyt, het⟩, p.n₁₃ r hr ⟨r1, r2⟩, k1.1 rfl]
  have hs := (shared_same h c₁).2 m1
  rcases (rules h).ruleV c₁ c₄ ((shared_same h c₄).2 m4) p.ne.2.2.1 (by simp only [ite_eq_left hs, h1]) with k | ⟨y, hy, k⟩ | ⟨y, hy, k⟩
  · obtain ⟨t, ht, k1, k2⟩ := p.no_extra hL m1 m4 k
    exact p.n₁₄ t ht ⟨k1, k2⟩
  · exact key p h1 y hy k
  · exact key p.symm h4 y hy k

/-! ### Line 3 -/

/-- Counting in line 3 (kernel): the rays in two listed bases, and the pairs of them in a common base. -/
theorem line_three_count : (∀ i, (((FlatFits.triples 29 (EndpointCaps.lines.getD 2 [])).filter fun s => i ∈ s).card = 2 ↔
      i = 3 ∨ i = 0 ∨ i = 1 ∨ i = 5)) ∧
    ∀ p ∈ ([(3, 0, 1), (0, 1, 1), (1, 5, 1), (3, 1, 0), (0, 5, 0), (3, 5, 0)] : List (Fin 29 × Fin 29 × ℕ)),
      ((FlatFits.triples 29 (EndpointCaps.lines.getD 2 [])).filter fun s => p.1 ∈ s ∧ p.2.1 ∈ s).card = p.2.2 := by decide +kernel

theorem line_three_aux (e : Fin 29 ↪ V)
    (he : bases x = (FlatFits.triples 29 (EndpointCaps.lines.getD 2 [])).map (Finset.mapEmbedding e).toEmbedding) :
    ∃ c₁ c₂ c₃ c₄, CentrePath (bases x) c₁ c₂ c₃ c₄ := by
  let L : Finset (Finset (Fin 29)) := FlatFits.triples 29 (EndpointCaps.lines.getD 2 [])
  have hb : ∀ t, t ∈ bases x ↔ ∃ s ∈ L, s.map e = t := fun t => by rw [he]; simp [L]
  have hm : ∀ i, mult (bases x) (e i) = (L.filter fun s => i ∈ s).card := by
    intro i
    unfold mult
    rw [show ((bases x).filter fun t => e i ∈ t) = (L.filter fun s => i ∈ s).map (Finset.mapEmbedding e).toEmbedding by
      ext t; simp only [Finset.mem_filter, hb, Finset.mem_map]
      constructor
      · rintro ⟨⟨s, hs, rfl⟩, k⟩; exact ⟨s, ⟨hs, by simpa using k⟩, rfl⟩
      · rintro ⟨s, ⟨hs, k⟩, rfl⟩; exact ⟨⟨s, hs, rfl⟩, by simpa using k⟩, Finset.card_map]
  have none : ∀ i j, (i, j, 0) ∈ ([(3, 0, 1), (0, 1, 1), (1, 5, 1), (3, 1, 0), (0, 5, 0), (3, 5, 0)] : List (Fin 29 × Fin 29 × ℕ)) →
      ∀ t ∈ bases x, ¬(e i ∈ t ∧ e j ∈ t) := by
    rintro i j k t ht ⟨k1, k2⟩
    obtain ⟨s, hs, rfl⟩ := (hb t).1 ht
    have k3 := Finset.card_eq_zero.1 (line_three_count.2 _ k)
    rw [Finset.filter_eq_empty_iff] at k3
    exact k3 hs ⟨by simpa using k1, by simpa using k2⟩
  have some : ∀ i j, (i, j, 1) ∈ ([(3, 0, 1), (0, 1, 1), (1, 5, 1), (3, 1, 0), (0, 5, 0), (3, 5, 0)] : List (Fin 29 × Fin 29 × ℕ)) →
      ∃ t ∈ bases x, e i ∈ t ∧ e j ∈ t := by
    intro i j k
    obtain ⟨s, hs⟩ := Finset.card_pos.1 (by rw [line_three_count.2 _ k]; norm_num)
    obtain ⟨hs, k1, k2⟩ := Finset.mem_filter.1 hs
    exact ⟨s.map e, (hb _).2 ⟨s, hs, rfl⟩, by simpa using k1, by simpa using k2⟩
  have cnt : ∀ i, ((L.filter fun s => i ∈ s).card = 2 ↔ i = 3 ∨ i = 0 ∨ i = 1 ∨ i = 5) := by
    intro i; convert line_three_count.1 i
  have ne := fun i j (k : i ≠ j) => e.injective.ne k
  refine ⟨e 3, e 0, e 1, e 5, ⟨fun v => ?_, ⟨ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide),
    ne _ _ (by decide)⟩, some _ _ (by simp), some _ _ (by simp), some _ _ (by simp), none _ _ (by simp),
    none _ _ (by simp), none _ _ (by simp)⟩⟩
  constructor
  · intro hv
    obtain ⟨t, ht, hvt⟩ := mult_pos.1 (by omega : 0 < mult (bases x) v)
    obtain ⟨s, hs, rfl⟩ := (hb t).1 ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hvt
    rw [hm, cnt] at hv
    simpa [e.injective.eq_iff] using hv
  · intro hv
    have : ∃ i, v = e i ∧ (i = 3 ∨ i = 0 ∨ i = 1 ∨ i = 5) := by
      rcases hv with rfl | rfl | rfl | rfl
      exacts [⟨3, rfl, by simp⟩, ⟨0, rfl, by simp⟩, ⟨1, rfl, by simp⟩, ⟨5, rfl, by simp⟩]
    obtain ⟨i, rfl, hi⟩ := this
    rw [hm, cnt]; exact hi

/-- **Line 3 is a path of four centres**: `3, 0, 1, 5` in the numbers of `flat11.txt`. -/
theorem line_three (hC : FlatFits.IsCopyOf (bases x) 29 (EndpointCaps.lines.getD 2 [])) : ∃ c₁ c₂ c₃ c₄, CentrePath (bases x) c₁ c₂ c₃ c₄ := by
  obtain ⟨_, e, he⟩ := hC
  exact line_three_aux e he

/-- **Section 4 for line 3 of `flat11.txt`**: no extra pair joins two centres; every target is a private ray in a loose base, with only private
neighbours and with mates of at least four neighbours; and the four centres are a path whose ends do not both have `k = 4`. -/
theorem section_four (h : Eleven x) (hC : FlatFits.IsCopyOf (bases x) 29 (EndpointCaps.lines.getD 2 [])) :
    (∀ v w, mult (bases x) v = 2 → mult (bases x) w = 2 → ¬Partner (orthGraph x) v w) ∧
    (∀ A a v, Source x (bases x) A a v → mult (bases x) v = 1 ∧ (∀ w, (orthGraph x).Adj v w → mult (bases x) w = 1) ∧
      ∀ B ∈ bases x, v ∈ B → (∀ w ∈ B, mult (bases x) w = 1) ∧ ∀ w ∈ B, w ≠ v → 4 ≤ deg x w) ∧
    ∃ c₁ c₂ c₃ c₄, CentrePath (bases x) c₁ c₂ c₃ c₄ ∧ ¬(kk (orthGraph x) c₁ = 4 ∧ kk (orthGraph x) c₄ = 4) := by
  obtain ⟨c₁, c₂, c₃, c₄, p⟩ := line_three hC
  refine ⟨fun v w hv hw k => ?_, fun A a v s => loose_target h.listed h.covered h.card.le p.linked s, c₁, c₂, c₃, c₄, p, ends_not_both h p⟩
  obtain ⟨k1, k2⟩ := partner_iff.1 k
  rw [bases_same] at k2
  exact k2 (p.no_extra h.listed hv hw k1)

end numbers

end SeparatedTargets
