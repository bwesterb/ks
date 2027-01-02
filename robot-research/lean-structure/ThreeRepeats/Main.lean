import ThreeRepeats.Statement

/-! # Three repeated rays and two isolated pairs (math-model 107z): main theorems

READ THIS.  `theorem107z` from 090d and the runs; `zetaLe` from 094b and 094h; `zetaFive` also from 094e. -/

open Classical Finset TriangleRules
open TwoThreefold (bases mul mem_bases)
open FewMarksPair (Compatible marks)
open FewMarksThirty (times Repair)
open FourMarksNine NineInPaths FiveRepeats
open LooseFull (Flat Bas bg)

namespace ThreeRepeats

variable {V : Type} [Fintype V] {x : V → E} {B : Finset (Finset V)} {M : Set V}

/-- **The theorem of 107z.** -/
theorem theorem107z (H : EightBases) (R : Runs) : Theorem107z := by
  intro V _ x hx B M N m5 tw r3 C
  by_contra h
  have t := total_twice N tw
  have I : Input x B M := ⟨hx, N, h, m5, fun t ht => by
    by_contra q; exact h (repair_of_empty hx N m5.le ht (by omega)), tw, fun v hv => many_of_fail H hx N h m5.le hv, fun v vM v1 t ht vt _ => outside_of_fail H hx N h m5.le vM v1 ht vt⟩
  by_cases s : ∃ t, Centre B M t
  · exact R.star V x B M I (by omega) r3 C s
  · exact R.paths V x B M I (by omega) r3 C s

/-! ### Ordinary rays in a flat family -/

theorem other (fl : Flat x) {w : V} (w2 : mul (orthGraph x) w = 2) {t : Finset V} (ht : t ∈ bases (orthGraph x)) (wt : w ∈ t) :
    ∃ s ∈ bases (orthGraph x), s ≠ t ∧ w ∈ s ∧ ∀ r ∈ bases (orthGraph x), w ∈ r → r = t ∨ r = s := by
  rw [LooseFull.mul_eq] at w2
  obtain ⟨a, b, ab, e⟩ := card_eq_two.1 w2
  have m : ∀ r, r ∈ bases (orthGraph x) ∧ w ∈ r ↔ r = a ∨ r = b := fun r => by rw [← mem_filter (s := bases (orthGraph x)) (p := fun r => w ∈ r)]; rw [e]; simp
  rcases (m t).1 ⟨ht, wt⟩ with k | k
  · have := (m b).2 (Or.inr rfl); exact ⟨b, this.1, fun q => ab (k.symm.trans q.symm), this.2, fun r h1 h2 => by rw [k]; exact (m r).1 ⟨h1, h2⟩⟩
  · have := (m a).2 (Or.inl rfl); exact ⟨a, this.1, fun q => ab (q.trans k), this.2, fun r h1 h2 => by rw [k]; exact ((m r).1 ⟨h1, h2⟩).symm⟩

/-- **094e in terms of rays.** -/
theorem pendants (T : SlidingBasis.TwoPendants) (fl : Flat x) {t : Finset V} (ht : t ∈ bases (orthGraph x)) (full : ∀ v ∈ t, mul (orthGraph x) v = 2) :
    ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ (∃ C ∈ bases (orthGraph x), C ≠ t ∧ a ∈ C ∧ ∀ w ∈ C, mul (orthGraph x) w = 2 → w = a) ∧ ∃ D ∈ bases (orthGraph x), D ≠ t ∧ b ∈ D ∧ ∀ w ∈ D, mul (orthGraph x) w = 2 → w = b := by
  obtain ⟨C, hC, D, hD, CD⟩ := one_lt_card.1 (T V x fl ⟨t, ht⟩ full)
  have key : ∀ C ∈ (univ.filter fun B => (bg (orthGraph x)).Adj ⟨t, ht⟩ B ∧ (bg (orthGraph x)).degree B = 1), ∃ a ∈ t, C.1 ≠ t ∧ a ∈ C.1 ∧ ∀ w ∈ C.1, mul (orthGraph x) w = 2 → w = a := fun C hC => by
    obtain ⟨⟨n, a, at', aC⟩, d⟩ := (mem_filter.1 hC).2
    refine ⟨a, at', fun k => n (Subtype.ext k.symm), aC, fun w wC w2 => ?_⟩
    rw [fl.degree] at d
    exact card_le_one.1 d.le w (mem_filter.2 ⟨wC, w2⟩) a (mem_filter.2 ⟨aC, full a at'⟩)
  obtain ⟨a, h1, h2, h3, h4⟩ := key C hC; obtain ⟨b, k1, k2, k3, k4⟩ := key D hD
  refine ⟨a, h1, b, k1, fun e => ?_, ⟨C.1, C.2, h2, h3, h4⟩, D.1, D.2, k2, k3, k4⟩
  subst e
  obtain ⟨s, -, -, -, only⟩ := other fl (full a h1) ht h1
  exact CD (Subtype.ext (((only _ C.2 h3).resolve_left h2).trans ((only _ D.2 k3).resolve_left k2).symm))

/-- The ordinary neighbours of `y`. -/
noncomputable def nb (x : V → E) (y : V) : Finset V := {w | mul (orthGraph x) w = 2 ∧ (orthGraph x).Adj y w}

theorem mem_nb {y w : V} : w ∈ nb x y ↔ mul (orthGraph x) w = 2 ∧ (orthGraph x).Adj y w := by simp [nb]

/-- **The shape at an ordinary ray `y` with three ordinary mates**: a full base `{y, p, q}`, pendant bases `C`, `D` at `p`, `q`, and one further ordinary mate `c`. -/
structure Three (x : V → E) (y p q c : V) (A C D : Finset V) : Prop where
  base : A ∈ bases (orthGraph x) ∧ C ∈ bases (orthGraph x) ∧ D ∈ bases (orthGraph x)
  inA : y ∈ A ∧ p ∈ A ∧ q ∈ A
  ne : y ≠ p ∧ y ≠ q ∧ p ≠ q
  atC : C ≠ A ∧ p ∈ C ∧ ∀ w ∈ C, mul (orthGraph x) w = 2 → w = p
  atD : D ≠ A ∧ q ∈ D ∧ ∀ w ∈ D, mul (orthGraph x) w = 2 → w = q
  two : mul (orthGraph x) p = 2 ∧ mul (orthGraph x) q = 2
  nbs : ∀ w, mul (orthGraph x) w = 2 → (orthGraph x).Adj y w → w = p ∨ w = q ∨ w = c

theorem three (T : SlidingBasis.TwoPendants) (FD : LooseFull.FullDisjoint) (N : SharedPerpendiculars.NoExtra) (fl : Flat x) {y : V} (y2 : mul (orthGraph x) y = 2) :
    #(nb x y) ≤ 3 ∧ (#(nb x y) = 3 → ∃ p q c A C D, Three x y p q c A C D) := by
  obtain ⟨t, ht⟩ := card_pos.1 (show 0 < #{t ∈ bases (orthGraph x) | y ∈ t} by rw [← LooseFull.mul_eq]; omega)
  obtain ⟨tb, yt⟩ := mem_filter.1 ht
  obtain ⟨s, sb, st, ys, only⟩ := other fl y2 tb yt
  let O : Finset V → Finset V := fun t => {w ∈ t | mul (orthGraph x) w = 2 ∧ w ≠ y}
  have sub : nb x y ⊆ O t ∪ O s := fun w hw => by
    obtain ⟨w2, a⟩ := mem_nb.1 hw
    obtain ⟨-, r, rb, yr, wr⟩ := (N V x fl y w y2 w2).1 a
    rcases only r rb yr with k | k
    · exact mem_union_left _ (mem_filter.2 ⟨k ▸ wr, w2, a.ne'⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨k ▸ wr, w2, a.ne'⟩)
  have sub' : ∀ r ∈ bases (orthGraph x), y ∈ r → O r ⊆ r.erase y := fun r _ _ w hw => by obtain ⟨a, -, b⟩ := mem_filter.1 hw; exact mem_erase.2 ⟨b, a⟩
  have le2 : ∀ r ∈ bases (orthGraph x), y ∈ r → #(O r) ≤ 2 := fun r rb yr => (card_le_card (sub' r rb yr)).trans (by rw [card_erase_of_mem yr, (mem_bases.1 rb).2])
  have full : ∀ r ∈ bases (orthGraph x), y ∈ r → #(O r) = 2 → ∀ w ∈ r, mul (orthGraph x) w = 2 := fun r rb yr h w wr => by
    by_cases e : w = y
    · exact e ▸ y2
    have := eq_of_subset_of_card_le (sub' r rb yr) (by rw [card_erase_of_mem yr, (mem_bases.1 rb).2, h])
    exact (mem_filter.1 (this ▸ mem_erase.2 ⟨e, wr⟩ : w ∈ O r)).2.1
  have cu := (card_le_card sub).trans (card_union_le _ _)
  have one : ¬(#(O t) = 2 ∧ #(O s) = 2) := fun ⟨a, b⟩ => disjoint_left.1 (FD V x fl t s tb sb st.symm (full t tb yt a) (full s sb ys b)) yt ys
  have lt := le2 t tb yt; have ls := le2 s sb ys
  refine ⟨by omega, fun h3 => ?_⟩
  -- `A` is the full one, `A'` the other
  obtain ⟨A, A', Ab, A'b, AA, yA, yA', only', a2, a1, su⟩ : ∃ A A', A ∈ bases (orthGraph x) ∧ A' ∈ bases (orthGraph x) ∧ A' ≠ A ∧ y ∈ A ∧ y ∈ A' ∧ (∀ r ∈ bases (orthGraph x), y ∈ r → r = A ∨ r = A') ∧ #(O A) = 2 ∧ #(O A') = 1 ∧ nb x y ⊆ O A ∪ O A' := by
    by_cases k : #(O t) = 2
    · exact ⟨t, s, tb, sb, st, yt, ys, only, k, by omega, sub⟩
    · exact ⟨s, t, sb, tb, st.symm, ys, yt, fun r h1 h2 => (only r h1 h2).symm, by omega, by omega, by rw [union_comm]; exact sub⟩
  have fA := full A Ab yA a2
  obtain ⟨c, hc⟩ := card_eq_one.1 a1
  have cm := mem_filter.1 (hc ▸ mem_singleton_self c : c ∈ O A')
  obtain ⟨p, pA, q, qA, pq, ⟨C, Cb, CA, pC, oC⟩, D, Db, DA, qD, oD⟩ := pendants T fl Ab fA
  have ny : ∀ p, ∀ C ∈ bases (orthGraph x), C ≠ A → p ∈ C → (∀ w ∈ C, mul (orthGraph x) w = 2 → w = p) → y ≠ p := fun p C Cb CA pC oC e => by
    have : C = A' := (only' C Cb (e ▸ pC)).resolve_left CA
    exact cm.2.2 ((oC c (this ▸ cm.1) cm.2.1).trans e.symm)
  have yp := ny p C Cb CA pC oC; have yq := ny q D Db DA qD oD
  refine ⟨p, q, c, A, C, D, ⟨Ab, Cb, Db⟩, ⟨yA, pA, qA⟩, ⟨yp, yq, pq⟩, ⟨CA, pC, oC⟩, ⟨DA, qD, oD⟩, ⟨fA p pA, fA q qA⟩, fun w w2 a => ?_⟩
  have e2 : ({p, q} : Finset V) = O A := eq_of_subset_of_card_le (fun z hz => by
    rcases mem_insert.1 hz with k | k
    · rw [k]; exact mem_filter.2 ⟨pA, fA p pA, yp.symm⟩
    · rw [mem_singleton.1 k]; exact mem_filter.2 ⟨qA, fA q qA, yq.symm⟩) (by rw [a2, card_pair pq])
  rcases mem_union.1 (su (mem_nb.2 ⟨w2, a⟩)) with k | k
  · rw [← e2] at k; rcases mem_insert.1 k with k | k; exacts [Or.inl k, Or.inr (Or.inl (mem_singleton.1 k))]
  · rw [hc] at k; exact Or.inr (Or.inr (mem_singleton.1 k))

/-! ### The marks of the pair -/

theorem missed_mem {u v : V} {t : Finset V} : t ∈ missed (orthGraph x) u v ↔ t ∈ bases (orthGraph x) ∧ u ∉ t ∧ v ∉ t := by simp [missed]

theorem missed_comm (u v : V) : missed (orthGraph x) u v = missed (orthGraph x) v u := by ext t; rw [missed_mem, missed_mem]; tauto

/-- A common ordinary mate is in no missed base. -/
theorem common_hit (N : SharedPerpendiculars.NoExtra) (fl : Flat x) {u v w : V} (c : Compatible (orthGraph x) u v) (w2 : mul (orthGraph x) w = 2) (a : (orthGraph x).Adj u w) (b : (orthGraph x).Adj v w) :
    ∀ t ∈ missed (orthGraph x) u v, w ∉ t := fun t ht wt => by
  obtain ⟨tb, ut, vt⟩ := missed_mem.1 ht
  obtain ⟨-, r, rb, ur, wr⟩ := (N V x fl u w c.2.1 w2).1 a
  obtain ⟨-, s, sb, vs, ws⟩ := (N V x fl v w c.2.2.1 w2).1 b
  obtain ⟨_, -, -, -, only⟩ := other fl w2 tb wt
  have h1 := (only r rb wr).resolve_left fun k => ut (k ▸ ur)
  have h2 := (only s sb ws).resolve_left fun k => vt (k ▸ vs)
  exact c.2.2.2 (LooseFull.base_adj rb ur (h1.trans h2.symm ▸ vs) c.1)

/-- Any other ordinary mate of a choice is in a missed base. -/
theorem mate_missed (N : SharedPerpendiculars.NoExtra) (fl : Flat x) {u v w : V} (c : Compatible (orthGraph x) u v) (w2 : mul (orthGraph x) w = 2) (a : (orthGraph x).Adj u w) (b : ¬(orthGraph x).Adj v w) :
    1 ≤ times (missed (orthGraph x) u v) w := by
  have hx : BowTies.IsRays x := ⟨fl.ks.ne_zero, fl.ks.not_parallel⟩
  obtain ⟨-, r, rb, ur, wr⟩ := (N V x fl u w c.2.1 w2).1 a
  obtain ⟨s, sb, sr, ws, -⟩ := other fl w2 rb wr
  refine card_pos.2 ⟨s, mem_filter.2 ⟨missed_mem.2 ⟨sb, fun k => sr (uniq hx sb rb a.ne k ws ur wr), fun k => b (LooseFull.base_adj sb k ws fun e => ?_)⟩, ws⟩⟩
  exact c.2.2.2 (e ▸ a)

/-- The numbers: `z(u) + z(v) = ζ + b`, `b ≤ 1`; the ordinary marks and the private marks. -/
theorem numbers (N : SharedPerpendiculars.NoExtra) (fl : Flat x) {u v : V} (c : Compatible (orthGraph x) u v) (hM : ∀ w, (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w → w ∈ M) :
    #(nb x u) + #(nb x v) = FewMarksFlat.zeta (orthGraph x) u v + #(nb x u ∩ nb x v) ∧ #(nb x u ∩ nb x v) ≤ 1 ∧
      FewMarksFlat.zeta (orthGraph x) u v + #{w | w ∈ M ∧ mul (orthGraph x) w = 1 ∧ 1 ≤ times (missed (orthGraph x) u v) w} ≤ nm (missed (orthGraph x) u v) M + #(nb x u ∩ nb x v) := by
  have z : FewMarksFlat.zeta (orthGraph x) u v = #(nb x u ∪ nb x v) := by
    unfold FewMarksFlat.zeta; congr 1; ext w
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_nb]
    constructor
    · rintro ⟨a, -, -, b | b⟩; exacts [Or.inl ⟨a, b⟩, Or.inr ⟨a, b⟩]
    · rintro (⟨a, b⟩ | ⟨a, b⟩)
      · exact ⟨a, b.ne', fun k => c.2.2.2 (k ▸ b), Or.inl b⟩
      · exact ⟨a, fun k => c.2.2.2 (k ▸ b).symm, b.ne', Or.inr b⟩
  have ui := card_union_add_card_inter (nb x u) (nb x v)
  refine ⟨by omega, card_le_one.2 fun a ha b hb => ?_, ?_⟩
  · obtain ⟨a1, a2⟩ := mem_inter.1 ha; obtain ⟨b1, b2⟩ := mem_inter.1 hb
    exact FewMarksPair.unique_of_rays fl.ks.ne_zero fl.ks.not_parallel u v a b c.1 (mem_nb.1 a1).2 (mem_nb.1 a2).2 (mem_nb.1 b1).2 (mem_nb.1 b2).2
  · set P : Finset V := {w | w ∈ M ∧ mul (orthGraph x) w = 1 ∧ 1 ≤ times (missed (orthGraph x) u v) w} with hP
    set Z := (nb x u ∪ nb x v) \ (nb x u ∩ nb x v) with hZ
    have cZ : #Z + #(nb x u ∩ nb x v) = #(nb x u ∪ nb x v) := card_sdiff_add_card_eq_card (inter_subset_left.trans subset_union_left)
    have di : Disjoint Z P := disjoint_left.2 fun w a b => by
      have h1 := (mem_filter.1 b).2.2.1
      rcases mem_union.1 (mem_sdiff.1 a).1 with k | k <;> have := (mem_nb.1 k).1 <;> omega
    have tZ : ∀ w ∈ Z, 1 ≤ times (missed (orthGraph x) u v) w := fun w hw => by
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hw
      rw [mem_inter, not_and_or] at h2
      by_cases k : w ∈ nb x u
      · have k' := mem_nb.1 k
        exact mate_missed N fl c k'.1 k'.2 fun q => (h2.resolve_left fun n => n k) (mem_nb.2 ⟨k'.1, q⟩)
      · have k' := mem_nb.1 ((mem_union.1 h1).resolve_left k)
        rw [missed_comm]
        exact mate_missed N fl ⟨c.1.symm, c.2.2.1, c.2.1, fun q => c.2.2.2 q.symm⟩ k'.1 k'.2 fun q => k (mem_nb.2 ⟨k'.1, q⟩)
    have le : ∑ w ∈ Z ∪ P, 1 ≤ ∑ w with w ∈ M, times (missed (orthGraph x) u v) w := by
      refine (sum_le_sum fun w hw => ?_).trans (sum_le_sum_of_subset (f := fun w => times (missed (orthGraph x) u v) w) fun w hw => ?_)
      · rcases mem_union.1 hw with k | k; exacts [tZ w k, (mem_filter.1 k).2.2.2]
      · refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rcases mem_union.1 hw with k | k
        · rcases mem_union.1 (mem_sdiff.1 k).1 with k | k; exacts [hM w (Or.inl (mem_nb.1 k).2), hM w (Or.inr (mem_nb.1 k).2)]
        · exact (mem_filter.1 k).2.1
    have st : ∑ w with w ∈ M, times (missed (orthGraph x) u v) w = nm (missed (orthGraph x) u v) M := by
      unfold nm; convert sum_times (B := missed (orthGraph x) u v) fun w => w ∈ M
    rw [st, ← card_eq_sum_ones, card_union_of_disjoint di] at le
    omega

theorem zetaLe (T : SlidingBasis.TwoPendants) (FD : LooseFull.FullDisjoint) (N : SharedPerpendiculars.NoExtra) : ZetaLe := by
  intro V _ x fl u v c m5
  obtain ⟨M, hM⟩ : ∃ M : Set V, ∀ w, w ∈ M ↔ (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w := ⟨{w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w}, fun _ => Iff.rfl⟩
  obtain ⟨n1, n2, n3⟩ := numbers N fl c (M := M) fun w => (hM w).2
  have := (pair_lists fl c hM).1
  have a := (three T FD N fl c.2.1).1; have b := (three T FD N fl c.2.2.1).1
  omega

/-! ### The three conditions -/

theorem rep_ord {u v w : V} (fl : Flat x) (h : w ∈ rep (missed (orthGraph x) u v) M) : mul (orthGraph x) w = 2 ∧ ∀ t ∈ bases (orthGraph x), w ∈ t → t ∈ missed (orthGraph x) u v := by
  obtain ⟨-, -, h2⟩ := mem_filter.1 h
  have sub : ({t ∈ missed (orthGraph x) u v | w ∈ t} : Finset _) ⊆ ({t ∈ bases (orthGraph x) | w ∈ t} : Finset _) := filter_subset_filter _ (filter_subset _ _)
  have c := card_le_card sub
  have m := LooseFull.mul_eq (G := orthGraph x) w
  have w2 : mul (orthGraph x) w = 2 := by unfold times at h2; rcases fl.once_or_twice w with k | k <;> omega
  refine ⟨w2, fun t ht wt => ?_⟩
  have e := eq_of_subset_of_card_le sub (by unfold times at h2; omega)
  exact (mem_filter.1 (e ▸ mem_filter.2 ⟨ht, wt⟩ : t ∈ ({t ∈ missed (orthGraph x) u v | w ∈ t} : Finset _))).1

theorem near {u v y : V} (co : ¬(orthGraph x).Adj u v) (hy : y = u ∨ y = v) (w : V) (a : (orthGraph x).Adj y w) : w ≠ u ∧ w ≠ v := by
  rcases hy with k | k <;> rw [k] at a
  · exact ⟨a.ne', fun e => co (e ▸ a)⟩
  · exact ⟨fun e => co (e ▸ a).symm, a.ne'⟩

/-- The two pendant bases are missed. -/
theorem pend_missed {u v y p q c : V} {A C D : Finset V} (co : Compatible (orthGraph x) u v) (hy : y = u ∨ y = v) (S : Three x y p q c A C D) : C ∈ missed (orthGraph x) u v ∧ D ∈ missed (orthGraph x) u v := by
  have n1 := near co.2.2.2 hy p (LooseFull.base_adj S.base.1 S.inA.1 S.inA.2.1 S.ne.1)
  have n2 := near co.2.2.2 hy q (LooseFull.base_adj S.base.1 S.inA.1 S.inA.2.2 S.ne.2.1)
  exact ⟨missed_mem.2 ⟨S.base.2.1, fun k => n1.1 (S.atC.2.2 u k co.2.1).symm, fun k => n1.2 (S.atC.2.2 v k co.2.2.1).symm⟩,
    missed_mem.2 ⟨S.base.2.2, fun k => n2.1 (S.atD.2.2 u k co.2.1).symm, fun k => n2.2 (S.atD.2.2 v k co.2.2.1).symm⟩⟩

/-- **Condition 3**: the lists of the two pendant bases at a choice `y` with three ordinary mates, if they have no private mark. -/
theorem cond_pairs (fl : Flat x) {u v y p q c : V} {A C D : Finset V} (co : Compatible (orthGraph x) u v) (hy : y = u ∨ y = v) (S : Three x y p q c A C D) (hM : ∀ w, (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w → w ∈ M)
    (clean : ∀ w, w ∈ C ∨ w ∈ D → mul (orthGraph x) w = 1 → w ∉ M) :
    ∃ s ∈ missed (orthGraph x) u v, ∃ t ∈ missed (orthGraph x) u v, s ≠ t ∧ sz M s = 2 ∧ sz M t = 2 ∧ (∀ v' ∈ s, v' ∉ rep (missed (orthGraph x) u v) M) ∧ (∀ v' ∈ t, v' ∉ rep (missed (orthGraph x) u v) M) ∧
      ∀ a ∈ s, ∀ b ∈ t, a ∉ M → b ∉ M → ¬(orthGraph x).Adj a b := by
  obtain ⟨Ab, Cb, Db⟩ := S.base
  obtain ⟨yA, pA, qA⟩ := S.inA
  obtain ⟨yp, yq, pq⟩ := S.ne
  have ap := LooseFull.base_adj Ab yA pA yp; have aq := LooseFull.base_adj Ab yA qA yq
  have mk : ∀ w, (orthGraph x).Adj y w → w ∈ M := fun w a => hM w (by rcases hy with k | k <;> rw [k] at a; exacts [Or.inl a, Or.inr a])
  have gen : ∀ p C, C ∈ bases (orthGraph x) → p ∈ C → (∀ w ∈ C, mul (orthGraph x) w = 2 → w = p) → (orthGraph x).Adj y p → (∀ w ∈ C, mul (orthGraph x) w = 1 → w ∉ M) →
      sz M C = 2 ∧ ∀ v' ∈ C, v' ∉ rep (missed (orthGraph x) u v) M := fun p C Cb pC oC a cl => by
    refine ⟨?_, fun v' hv k => ?_⟩
    · have : ({w ∈ C | w ∉ M} : Finset V) = C.erase p := by
        ext w; rw [mem_filter, mem_erase]
        refine ⟨fun h => ⟨fun e => h.2 (e ▸ mk p a), h.1⟩, fun h => ⟨h.2, cl w h.2 ?_⟩⟩
        exact (fl.once_or_twice w).resolve_right fun k => h.1 (oC w h.2 k)
      unfold sz; rw [this, card_erase_of_mem pC, (mem_bases.1 Cb).2]
    · exact (mem_filter.1 k).2.1 (oC v' hv (rep_ord fl k).1 ▸ mk p a)
  obtain ⟨c1, d1⟩ := pend_missed co hy S
  obtain ⟨c2, c3⟩ := gen p C Cb S.atC.2.1 S.atC.2.2 ap fun w hw => clean w (Or.inl hw)
  obtain ⟨d2, d3⟩ := gen q D Db S.atD.2.1 S.atD.2.2 aq fun w hw => clean w (Or.inr hw)
  refine ⟨C, c1, D, d1, fun e => pq (S.atD.2.2 p (e ▸ S.atC.2.1) S.two.1), c2, d2, c3, d3, fun a ha b hb aM bM k => ?_⟩
  have apm : a ≠ p := fun e => aM (e ▸ mk p ap)
  have bqm : b ≠ q := fun e => bM (e ▸ mk q aq)
  have h1 := LooseFull.base_adj Cb S.atC.2.1 ha apm.symm
  have h2 := LooseFull.base_adj Db hb S.atD.2.1 bqm
  have h3 := LooseFull.base_adj Ab qA pA pq.symm
  have pb : p ≠ b := fun e => pq (S.atD.2.2 p (e ▸ hb) S.two.1)
  have aq' := FewMarksPair.unique_of_rays fl.ks.ne_zero fl.ks.not_parallel p b a q pb h1 k.symm h3.symm h2
  exact pq (S.atC.2.2 q (aq' ▸ ha) S.two.2).symm

/-- If both choices have three ordinary mates and one is common, a marked ordinary ray is the only ordinary ray of its missed base. -/
theorem ord_mark (N : SharedPerpendiculars.NoExtra) (fl : Flat x) {u v y p q c k : V} {A C D : Finset V} (co : Compatible (orthGraph x) u v) (hy : y = u ∨ y = v) (S : Three x y p q c A C D)
    (hk : mul (orthGraph x) k = 2 ∧ (orthGraph x).Adj u k ∧ (orthGraph x).Adj v k) {a : V} (a2 : mul (orthGraph x) a = 2) (ya : (orthGraph x).Adj y a) {t : Finset V} (ht : t ∈ missed (orthGraph x) u v) (at' : a ∈ t) :
    ∀ w ∈ t, mul (orthGraph x) w = 2 → w = a := by
  obtain ⟨tb, ut, vt⟩ := missed_mem.1 ht
  have yt : y ∉ t := by rcases hy with e | e <;> rw [e] <;> assumption
  have hit := common_hit N fl co hk.1 hk.2.1 hk.2.2
  obtain ⟨Cm, Dm⟩ := pend_missed co hy S
  have yk : (orthGraph x).Adj y k := by rcases hy with e | e <;> rw [e]; exacts [hk.2.1, hk.2.2]
  have kc : k = c := by
    rcases S.nbs k hk.1 yk with e | e | e
    · exact absurd (e ▸ S.atC.2.1) (hit C Cm)
    · exact absurd (e ▸ S.atD.2.1) (hit D Dm)
    · exact e
  have gen : ∀ p C, C ∈ bases (orthGraph x) → C ≠ A → p ∈ A → p ∈ C → (∀ w ∈ C, mul (orthGraph x) w = 2 → w = p) → a = p → ∀ w ∈ t, mul (orthGraph x) w = 2 → w = a := fun p C Cb CA pA pC oC e w wt w2 => by
    subst e
    obtain ⟨s, -, -, -, only⟩ := other fl a2 S.base.1 pA
    have h1 := (only t tb at').resolve_left fun q => yt (q ▸ S.inA.1)
    have h2 := (only C Cb pC).resolve_left CA
    exact oC w (h2.trans h1.symm ▸ wt) w2
  rcases S.nbs a a2 ya with e | e | e
  · exact gen p C S.base.2.1 S.atC.1 S.inA.2.1 S.atC.2.1 S.atC.2.2 e
  · exact gen q D S.base.2.2 S.atD.1 S.inA.2.2 S.atD.2.1 S.atD.2.2 e
  · exact absurd at' (e.trans kc.symm ▸ hit t ht)

/-- **Section 1: the three conditions hold at `ζ = 5`**, with five marks after private marks are added. -/
theorem conditions (T : SlidingBasis.TwoPendants) (FD : LooseFull.FullDisjoint) (N : SharedPerpendiculars.NoExtra) (fl : Flat x) {u v : V} (co : Compatible (orthGraph x) u v) (hM : ∀ w, (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w → w ∈ M)
    (pv : ∀ w ∈ M, mul (orthGraph x) w = 2 → (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w) (m5 : nm (missed (orthGraph x) u v) M = 5) (z5 : FewMarksFlat.zeta (orthGraph x) u v = 5) : Conditions x (missed (orthGraph x) u v) M := by
  have hx : BowTies.IsRays x := ⟨fl.ks.ne_zero, fl.ks.not_parallel⟩
  obtain ⟨n1, n2, n3⟩ := numbers N fl co hM
  have Tu := three T FD N fl co.2.1; have Tv := three T FD N fl co.2.2.1
  have l1 := Tu.1; have l2 := Tv.1
  set P : Finset V := {w | w ∈ M ∧ mul (orthGraph x) w = 1 ∧ 1 ≤ times (missed (orthGraph x) u v) w} with hP
  have inP : ∀ t ∈ missed (orthGraph x) u v, ∀ w ∈ t, w ∈ M → mul (orthGraph x) w = 1 → w ∈ P := fun t ht w wt wM w1 => mem_filter.2 ⟨mem_univ _, wM, w1, card_pos.2 ⟨t, mem_filter.2 ⟨ht, wt⟩⟩⟩
  have P1 : #P ≤ 1 := by omega
  -- the two cases
  have dich : (P = ∅ ∧ ∃ y, (y = u ∨ y = v) ∧ ∃ p q c A C D, Three x y p q c A C D) ∨ (∃ k, mul (orthGraph x) k = 2 ∧ (orthGraph x).Adj u k ∧ (orthGraph x).Adj v k) ∧ (∃ p q c A C D, Three x u p q c A C D) ∧ ∃ p q c A C D, Three x v p q c A C D := by
    by_cases b : #(nb x u ∩ nb x v) = 0
    · refine Or.inl ⟨card_eq_zero.1 (by omega), ?_⟩
      by_cases h : #(nb x u) = 3
      · exact ⟨u, Or.inl rfl, Tu.2 h⟩
      · exact ⟨v, Or.inr rfl, Tv.2 (by omega)⟩
    · obtain ⟨k, hk⟩ := card_pos.1 (Nat.pos_of_ne_zero b)
      obtain ⟨k1, k2⟩ := mem_inter.1 hk
      exact Or.inr ⟨⟨k, (mem_nb.1 k1).1, (mem_nb.1 k1).2, (mem_nb.1 k2).2⟩, Tu.2 (by omega), Tv.2 (by omega)⟩
  have om : (∃ k, mul (orthGraph x) k = 2 ∧ (orthGraph x).Adj u k ∧ (orthGraph x).Adj v k) ∧ (∃ p q c A C D, Three x u p q c A C D) ∧ (∃ p q c A C D, Three x v p q c A C D) →
      ∀ t ∈ missed (orthGraph x) u v, ∀ a ∈ t, a ∈ M → mul (orthGraph x) a = 2 → ∀ w ∈ t, mul (orthGraph x) w = 2 → w = a := fun ⟨⟨k, hk⟩, ⟨_, _, _, _, _, _, S⟩, _, _, _, _, _, _, S'⟩ t ht a at' aM a2 => by
    rcases pv a aM a2 with q | q
    · exact ord_mark N fl co (Or.inl rfl) S hk a2 q ht at'
    · exact ord_mark N fl co (Or.inr rfl) S' hk a2 q ht at'
  refine ⟨fun t ht s1 r rt rr => ?_, fun t ht => ?_, ?_⟩
  · obtain ⟨r2, -⟩ := rep_ord fl rr
    have rM := (mem_filter.1 rr).2.1
    obtain ⟨tb, ut, vt⟩ := missed_mem.1 ht
    have mk : ∀ w ∈ t, w ≠ r → w ∈ M := fun w wt n => by
      by_contra k
      exact n (card_le_one.1 s1.le w (mem_filter.2 ⟨wt, k⟩) r (mem_filter.2 ⟨rt, rM⟩))
    rcases dich with ⟨P0, -⟩ | h
    · have full : ∀ w ∈ t, mul (orthGraph x) w = 2 := fun w wt => by
        by_cases e : w = r
        · exact e ▸ r2
        · exact (fl.once_or_twice w).resolve_left fun k => by have := inP t ht w wt (mk w wt e) k; rw [P0] at this; exact absurd this (notMem_empty _)
      have bad : ∀ e ∈ t, e ≠ r → ∀ C ∈ bases (orthGraph x), C ≠ t → e ∈ C → (∀ w ∈ C, mul (orthGraph x) w = 2 → w = e) → False := fun e et er C Cb Ct eC oC => by
        have go : ∀ y, mul (orthGraph x) y = 2 → y ∉ t → (orthGraph x).Adj y e → False := fun y y2 yt a => by
          obtain ⟨-, s, sb, ys, es⟩ := (N V x fl y e y2 (full e et)).1 a
          obtain ⟨_, -, -, -, only⟩ := other fl (full e et) tb et
          have h1 := (only s sb es).resolve_left fun q => yt (q ▸ ys)
          have h2 := (only C Cb eC).resolve_left Ct
          exact a.ne (oC y (h2.trans h1.symm ▸ ys) y2)
        rcases pv e (mk e et er) (full e et) with q | q
        exacts [go u co.2.1 ut q, go v co.2.2.1 vt q]
      obtain ⟨a, ha, b, hb, ab, ⟨C, c1, c2, c3, c4⟩, D, d1, d2, d3, d4⟩ := pendants T fl tb full
      by_cases e : a = r
      · exact bad b hb (fun q => ab (e.trans q.symm)) D d1 d2 d3 d4
      · exact bad a ha e C c1 c2 c3 c4
    · have pr : ∀ w ∈ t.erase r, w ∈ P := fun w hw => by
        obtain ⟨n, wt⟩ := mem_erase.1 hw
        exact inP t ht w wt (mk w wt n) ((fl.once_or_twice w).resolve_right fun k => n (om h t ht w wt (mk w wt n) k r rt r2).symm)
      have := card_le_card pr
      rw [card_erase_of_mem rt, (mem_bases.1 tb).2] at this; omega
  · obtain ⟨tm, all⟩ := ht
    obtain ⟨tb, -, -⟩ := missed_mem.1 tm
    have c3 := (mem_bases.1 tb).2
    have three' : ∀ s ∈ bases (orthGraph x), (∀ w ∈ s, w ∉ M) → sz M s = 3 := fun s hs h => by unfold sz; rw [filter_true_of_mem h]; exact (mem_bases.1 hs).2
    rcases dich with ⟨P0, -⟩ | h
    · obtain ⟨a, ha, b, hb, ab, ⟨C, c1, c2, c3, c4⟩, D, d1, d2, d3, d4⟩ := pendants T fl tb fun w hw => (rep_ord fl (all w hw)).1
      have gen : ∀ a ∈ t, ∀ C ∈ bases (orthGraph x), a ∈ C → (∀ w ∈ C, mul (orthGraph x) w = 2 → w = a) → C ∈ missed (orthGraph x) u v ∧ sz M C = 3 := fun a ha C Cb aC oC => by
        have Cm := (rep_ord fl (all a ha)).2 C Cb aC
        refine ⟨Cm, three' C Cb fun w wC wM => ?_⟩
        rcases fl.once_or_twice w with k | k
        · have := inP C Cm w wC wM k; rw [P0] at this; exact absurd this (notMem_empty _)
        · exact (mem_filter.1 (all a ha)).2.1 (oC w wC k ▸ wM)
      obtain ⟨g1, g2⟩ := gen a ha C c1 c3 c4; obtain ⟨g3, g4⟩ := gen b hb D d1 d3 d4
      exact ⟨a, ha, b, hb, ab, ⟨C, g1, c2, c3, g2⟩, D, g3, d2, d3, g4⟩
    · have ex : ∀ r ∈ t, ∃ s ∈ bases (orthGraph x), s ≠ t ∧ r ∈ s := fun r hr => by
        obtain ⟨s, h1, h2, h3, -⟩ := other fl (rep_ord fl (all r hr)).1 tb hr; exact ⟨s, h1, h2, h3⟩
      choose! f f1 f2 f3 using ex
      have fm : ∀ r ∈ t, f r ∈ missed (orthGraph x) u v := fun r hr => (rep_ord fl (all r hr)).2 _ (f1 r hr) (f3 r hr)
      have bad : ∀ r ∈ t, sz M (f r) ≠ 3 → ∃ w ∈ f r, w ∈ P := fun r hr n => by
        by_contra k; push Not at k
        refine n (three' _ (f1 r hr) fun w wf wM => ?_)
        rcases fl.once_or_twice w with q | q
        · exact k w wf (inP _ (fm r hr) w wf wM q)
        · have := om h _ (fm r hr) w wf wM q r (f3 r hr) (rep_ord fl (all r hr)).1
          exact (mem_filter.1 (all r hr)).2.1 (this ▸ wM)
      have b1 : #{r ∈ t | sz M (f r) ≠ 3} ≤ 1 := card_le_one.2 fun a ha b hb => by
        obtain ⟨a1, a2⟩ := mem_filter.1 ha; obtain ⟨b1, b2⟩ := mem_filter.1 hb
        obtain ⟨w, w1, w2⟩ := bad a a1 a2; obtain ⟨w', w1', w2'⟩ := bad b b1 b2
        have e := card_le_one.1 P1 w w2 w' w2'
        subst e
        have q := SevenChoices.unique (mem_filter.1 w2).2.2.1 (f1 a a1) (f1 b b1) w1 w1'
        by_contra n
        exact f2 a a1 (uniq hx (f1 a a1) tb n (f3 a a1) (q ▸ f3 b b1) a1 b1)
      have cc := card_filter_add_card_filter_not (s := t) fun r => sz M (f r) = 3
      have b1' : #{r ∈ t | ¬sz M (f r) = 3} ≤ 1 := b1
      obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.1 (show 1 < #{r ∈ t | sz M (f r) = 3} by omega)
      obtain ⟨a1, a2⟩ := mem_filter.1 ha; obtain ⟨b1, b2⟩ := mem_filter.1 hb
      exact ⟨a, a1, b, b1, ab, ⟨_, fm a a1, f2 a a1, f3 a a1, a2⟩, _, fm b b1, f2 b b1, f3 b b1, b2⟩
  · rcases dich with ⟨P0, y, hy, p, q, c, A, C, D, S⟩ | ⟨⟨k, k2, uk, vk⟩, ⟨p, q, c, A, C, D, S⟩, p', q', c', A', C', D', S'⟩
    · obtain ⟨Cm, Dm⟩ := pend_missed co hy S
      refine cond_pairs fl co hy S hM fun w hw w1 wM => ?_
      have : w ∈ P := by rcases hw with h | h; exacts [inP C Cm w h wM w1, inP D Dm w h wM w1]
      rw [P0] at this; exact absurd this (notMem_empty _)
    · obtain ⟨Cm, Dm⟩ := pend_missed co (Or.inl rfl) S; obtain ⟨Cm', Dm'⟩ := pend_missed co (Or.inr rfl) S'
      by_cases cl : ∀ w, w ∈ C ∨ w ∈ D → mul (orthGraph x) w = 1 → w ∉ M
      · exact cond_pairs fl co (Or.inl rfl) S hM cl
      push Not at cl
      obtain ⟨w, hw, w1, wM⟩ := cl
      refine cond_pairs fl co (Or.inr rfl) S' hM fun w' hw' w1' wM' => ?_
      have iP : w ∈ P := by rcases hw with h | h; exacts [inP C Cm w h wM w1, inP D Dm w h wM w1]
      have iP' : w' ∈ P := by rcases hw' with h | h; exacts [inP C' Cm' w' h wM' w1', inP D' Dm' w' h wM' w1']
      have e := card_le_one.1 P1 w iP w' iP'
      subst e
      have ap := LooseFull.base_adj S.base.1 S.inA.1 S.inA.2.1 S.ne.1; have aq := LooseFull.base_adj S.base.1 S.inA.1 S.inA.2.2 S.ne.2.1
      have ap' := LooseFull.base_adj S'.base.1 S'.inA.1 S'.inA.2.1 S'.ne.1; have aq' := LooseFull.base_adj S'.base.1 S'.inA.1 S'.inA.2.2 S'.ne.2.1
      -- a pendant base of `u` and one of `v` would be the same
      have gen : ∀ p p' : V, ∀ C C' : Finset V, C ∈ missed (orthGraph x) u v → C' ∈ bases (orthGraph x) → p ∈ C → p' ∈ C' → (∀ w ∈ C, mul (orthGraph x) w = 2 → w = p) → (orthGraph x).Adj u p → (orthGraph x).Adj v p' → mul (orthGraph x) p' = 2 → w ∈ C → w ∈ C' → False :=
        fun p p' C C' Cm Cb' pC pC' oC a a' p2' wC wC' => by
          have q := SevenChoices.unique w1 (missed_mem.1 Cm).1 Cb' wC wC'
          have e := oC p' (q ▸ pC') p2'
          subst e
          exact common_hit N fl co p2' a a' C Cm pC
      rcases hw with h | h <;> rcases hw' with h' | h'
      · exact gen p p' C C' Cm S'.base.2.1 S.atC.2.1 S'.atC.2.1 S.atC.2.2 ap ap' S'.two.1 h h'
      · exact gen p q' C D' Cm S'.base.2.2 S.atC.2.1 S'.atD.2.1 S.atC.2.2 ap aq' S'.two.2 h h'
      · exact gen q p' D C' Dm S'.base.2.1 S.atD.2.1 S'.atC.2.1 S.atD.2.2 aq ap' S'.two.1 h h'
      · exact gen q q' D D' Dm S'.base.2.2 S.atD.2.1 S'.atD.2.1 S.atD.2.2 aq aq' S'.two.2 h h'

/-- **Section 1.** -/
theorem zetaFive (Th : Theorem107z) (T : SlidingBasis.TwoPendants) (FD : LooseFull.FullDisjoint) (N : SharedPerpendiculars.NoExtra) : ZetaFive := by
  intro V _ x fl u v c m5 z5
  have F := FewMarksFlat.family fl
  have hx : BowTies.IsRays x := ⟨fl.ks.ne_zero, fl.ks.not_parallel⟩
  have N9 := nine_missed F c
  obtain ⟨M, hM⟩ : ∃ M : Set V, ∀ w, w ∈ M ↔ (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w := ⟨{w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w}, fun _ => Iff.rfl⟩
  obtain ⟨em, tw, r⟩ := pair_lists fl c hM
  refine extend F c hM ?_
  obtain ⟨n1, n2, n3⟩ := numbers N fl c (M := M) fun w => (hM w).2
  have t := total_twice N9 tw
  by_cases e : nm (missed (orthGraph x) u v) M = 5
  · exact Th V x hx _ M N9 e tw (by omega) (conditions T FD N fl c (fun w => (hM w).2) (fun w hw _ => (hM w).1 hw) e z5)
  · obtain ⟨w, hw⟩ := card_pos.1 (show 0 < #(once (missed (orthGraph x) u v) M) by omega)
    have w1 := (mem_filter.1 hw).2
    have wp : mul (orthGraph x) w = 1 := (fl.once_or_twice w).resolve_right fun w2 => by
      obtain ⟨s, sm, ws, only⟩ := once_list hw
      obtain ⟨sb, us, vs⟩ := missed_mem.1 sm
      obtain ⟨s', sb', n, ws', -⟩ := other fl w2 sb ws
      have : s' ∉ missed (orthGraph x) u v := fun q => n (only s' q ws')
      rw [missed_mem] at this
      refine w1.1 ((hM w).2 ?_)
      by_cases q : u ∈ s'
      · exact Or.inl (LooseFull.base_adj sb' q ws' fun e => us (e ▸ ws))
      · by_cases q' : v ∈ s'
        · exact Or.inr (LooseFull.base_adj sb' q' ws' fun e => vs (e ▸ ws))
        · exact absurd ⟨sb', q, q'⟩ this
    have a := mark_mk hw; have r' := rep_mark hw
    obtain ⟨M', hM'⟩ : ∃ M', M' = insert w M := ⟨_, rfl⟩
    rw [← hM'] at a r'
    have iff' : ∀ z, z ∈ M' ↔ z = w ∨ z ∈ M := fun z => by rw [hM', Set.mem_insert_iff]
    have e5 : nm (missed (orthGraph x) u v) M' = 5 := by omega
    obtain ⟨I, h1, h2, h3⟩ := Th V x hx _ M' N9 e5 (fun z hz => tw z fun q => hz ((iff' z).2 (Or.inr q))) (by rw [r']; omega)
      (conditions T FD N fl c (fun z hz => (iff' z).2 (Or.inr ((hM z).2 hz))) (fun z hz z2 => by
        rcases (iff' z).1 hz with q | q
        · rw [q] at z2; omega
        · exact (hM z).1 q) e5 z5)
    exact ⟨I, fun z hz q => h1 z hz ((iff' z).2 (Or.inr q)), h2, h3⟩

end ThreeRepeats
