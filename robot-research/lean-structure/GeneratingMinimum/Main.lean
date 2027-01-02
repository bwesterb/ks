import GeneratingMinimum.Two

/-! # Smallest sets that generate all twenty-nine rays (math-model 097k): main theorem

READ THIS.  `theorem097k` from 087g, 093, 091m part 1, 094h, 097j, 107i and the six rows. -/

open Classical Finset TriangleRules
open scoped InnerProductSpace
open TwoThreefold (bases mul mem_bases)
open FewMarksPair (fulls)
open FewMarksFlat (Nu)
open NoSharedExtra (IsMatching)
open LooseFull (Flat)
open OneCut (RayCritical)
open OptimalMiss (Best vac met_eq)
open SevenPairs (reached)

namespace GeneratingMinimum

variable {V : Type} [Fintype V] {x : V → E} {n : ℕ} {M P : Finset V}

/-- A best set misses exactly one base. -/
theorem misses (fl : Flat x) (B : Best x n M P) : ∃ t₀ ∈ bases (orthGraph x), (∀ w ∈ t₀, w ∉ M ∪ P) ∧ ∀ t ∈ bases (orthGraph x), t ≠ t₀ → ∃ w ∈ t, w ∈ M ∪ P := by
  have a := card_filter_add_card_filter_not (s := bases (orthGraph x)) fun t => ∃ w ∈ t, w ∈ M ∪ P
  have b := B.miss.twelve
  rw [fl.thirteen] at a
  have c : #{t ∈ bases (orthGraph x) | ¬∃ w ∈ t, w ∈ M ∪ P} ≤ 1 := by omega
  by_contra k
  by_cases e : ∀ t ∈ bases (orthGraph x), ∃ w ∈ t, w ∈ M ∪ P
  · exact no_ks fl.ks (c := (↑(M ∪ P) : Set V)) (fun a ha b hb => B.miss.indep a (mem_coe.1 ha) b (mem_coe.1 hb)) fun t ht => (e t ht).imp fun _ h => ⟨h.1, mem_coe.2 h.2⟩
  · push Not at e
    obtain ⟨t₀, ht, no⟩ := e
    refine k ⟨t₀, ht, no, fun t tb n => ?_⟩
    by_contra q
    exact n (card_le_one.1 c t (mem_filter.2 ⟨tb, q⟩) t₀ (mem_filter.2 ⟨ht, fun ⟨w, h1, h2⟩ => no w h1 h2⟩))

/-- **107i for a best set.** -/
theorem exc_of (H : LooseFull.ThirteenBases) (T : Theorem107i) (fl : Flat x) (B : Best x n M P) (bad : reached x (↑(M ∪ P) : Set V) ≠ Set.univ) :
    ∃ F u, Exc x F u ∧ (∀ i, u i ∈ M ∪ P) ∧ (∀ w ∈ rg F, w ∉ M ∪ P) ∧ ∀ t ∈ bases (orthGraph x), t ≠ rg F → ∃ w ∈ t, w ∈ M ∪ P := by
  obtain ⟨t₀, ht, no, yes⟩ := misses fl B
  obtain ⟨d, c3⟩ := mem_bases.1 ht
  obtain ⟨a, b, c, ab, ac, bc, e⟩ := card_eq_three.1 c3
  have ha : a ∈ t₀ := by rw [e]; simp
  have hb : b ∈ t₀ := by rw [e]; simp
  have hc : c ∈ t₀ := by rw [e]; simp
  have rF : rg ![a, b, c] = t₀ := by rw [e]; ext w; simp [rg, Fin.exists_fin_succ, eq_comm]
  have O : OneFailure.IsOneFailure (orthGraph x) (↑(M ∪ P) : Set V) ![a, b, c] := by
    refine ⟨fun i j ij => ?_, fun v hv w hw => B.miss.indep v (mem_coe.1 hv) w (mem_coe.1 hw), fun i k => ?_, fun p q r hb => ?_⟩
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | exact d _ ha _ hb ab | exact d _ ha _ hc ac | exact d _ hb _ hc bc | exact (d _ ha _ hb ab).symm | exact (d _ ha _ hc ac).symm | exact (d _ hb _ hc bc).symm
    · exact no (![a, b, c] i) (rF ▸ mem_rg _ i) (mem_coe.1 k)
    · have tb : ({p, q, r} : Finset V) ∈ bases (orthGraph x) := SimpleGraph.mem_cliqueFinset_iff.2 (SimpleGraph.is3Clique_triple_iff.2 hb)
      by_cases k : ({p, q, r} : Finset V) = t₀
      · refine Or.inr (Or.inr (Or.inr fun i => ?_))
        have := mem_rg ![a, b, c] i
        rw [rF, ← k] at this; simpa using this
      · obtain ⟨w, hw, wS⟩ := yes _ tb k
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        exacts [Or.inl (mem_coe.2 wS), Or.inr (Or.inl (mem_coe.2 wS)), Or.inr (Or.inr (Or.inl (mem_coe.2 wS)))]
  have cb : #(Cutting.bases x) ≤ 14 := by
    have : Cutting.bases x = bases (orthGraph x) := by ext t; rw [SixUntouched.mem_clique, Cutting.bases, mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    rw [this, fl.thirteen]; omega
  obtain ⟨-, m1, -, u, ui, hu⟩ := (T V x _ _ (fl.critical H) (by rw [fl.order]; omega) cb O).resolve_left bad
  refine ⟨![a, b, c], u, ⟨O.base, fun i => ?_, fun i w => ?_, ui⟩, fun i => mem_coe.1 (hu i).1, by rw [rF]; exact no, by rw [rF]; exact yes⟩
  · refine Eq.trans ?_ (m1 i); rw [LooseFull.mul_eq, OneFailure.mult, ← Set.ncard_coe_finset]; congr 1; ext t
    simp only [coe_filter, Set.mem_setOf_eq]; exact and_congr_left fun _ => SixUntouched.mem_clique
  · have := (hu i).2.1
    exact (Set.ext_iff.1 this w)

/-- **All contacts of a best miss are shared**, if every best set fails. -/
theorem shared_of (H : LooseFull.ThirteenBases) (Z : ForcedOne.OneNeeds 25) (T : Theorem107i) (fl : Flat x) (bad : ∀ M P, Best x n M P → reached x (↑(M ∪ P) : Set V) ≠ Set.univ)
    (B : Best x n M P) {F u : Fin 3 → V} (h : Exc x F u) (uS : ∀ i, u i ∈ M ∪ P) (no : ∀ w ∈ rg F, w ∉ M ∪ P) (i : Fin 3) : mul (orthGraph x) (u i) = 2 := by
  refine (fl.once_or_twice (u i)).resolve_left fun u1 => ?_
  have uM : u i ∉ M := fun k => by have := B.matching.1 _ k; omega
  have uP : u i ∈ P := (mem_union.1 (uS i)).resolve_left uM
  have FS := no _ (mem_rg F i)
  have FM : F i ∉ M := fun k => FS (mem_union_left _ k)
  have FP : F i ∉ P := fun k => FS (mem_union_right _ k)
  have uF : u i ∉ rg F := fun k => no _ k (uS i)
  have sub : ∀ w ∈ M ∪ P.erase (u i), w ∈ M ∪ P ∧ w ≠ u i := fun w hw => by
    rcases mem_union.1 hw with k | k
    · exact ⟨mem_union_left _ k, fun e => uM (e ▸ k)⟩
    · exact ⟨mem_union_right _ (mem_of_mem_erase k), (mem_erase.1 k).1⟩
  have e : M ∪ insert (F i) (P.erase (u i)) = insert (F i) (M ∪ P.erase (u i)) := by rw [union_insert]
  have nF : ∀ w ∈ M ∪ P.erase (u i), ¬(orthGraph x).Adj (F i) w := fun w hw k => by
    obtain ⟨a, b⟩ := sub w hw
    rcases (h.nbr i w).1 k with q | ⟨j, -, rfl⟩
    exacts [b q, no _ (mem_rg F j) a]
  have ind : ∀ a ∈ M ∪ insert (F i) (P.erase (u i)), ∀ b ∈ M ∪ insert (F i) (P.erase (u i)), ¬(orthGraph x).Adj a b := by
    rw [e]; intro a ha b hb k
    rcases mem_insert.1 ha with e1 | ha' <;> rcases mem_insert.1 hb with e2 | hb'
    · rw [e1, e2] at k; exact k.ne rfl
    · rw [e1] at k; exact nF b hb' k
    · rw [e2] at k; exact nF a ha' k.symm
    · exact B.miss.indep a (sub a ha').1 b (sub b hb').1 k
  have p1 : ∀ p ∈ insert (F i) (P.erase (u i)), mul (orthGraph x) p = 1 := fun p hp => by
    rcases mem_insert.1 hp with q | q; exacts [q ▸ h.priv i, B.privates p (mem_of_mem_erase q)]
  have cP : #(insert (F i) (P.erase (u i))) = #P := by rw [card_insert_of_notMem fun k => FP (mem_of_mem_erase k), card_erase_add_one uP]
  have dis : ∀ Q : Finset V, (∀ p ∈ Q, mul (orthGraph x) p = 1) → Disjoint M Q := fun Q hQ => disjoint_left.2 fun v a b => by have := B.matching.1 v a; have := hQ v b; omega
  have tot := B.total
  rw [card_union_of_disjoint (dis P B.privates)] at tot
  have tw := B.miss.twelve
  have B' : Best x n M (insert (F i) (P.erase (u i))) := ⟨B.matching, B.size, p1, cP.trans B.number, by rw [card_union_of_disjoint (dis _ p1), cP]; exact tot, ind, by
    rw [met_eq B.miss.indep, sum_union (dis P B.privates), sum_congr (s₁ := P) rfl B.privates, sum_const] at tw
    rw [met_eq ind, sum_union (dis _ p1), sum_congr (s₁ := insert _ _) rfl p1, sum_const, cP]; exact tw⟩
  obtain ⟨G, v, g, -, -, yes⟩ := exc_of H T fl B' (bad _ _ B')
  -- the base of the contact is the one now missed
  obtain ⟨t, ht⟩ := card_pos.1 (show 0 < #{t ∈ bases (orthGraph x) | u i ∈ t} by rw [← LooseFull.mul_eq]; omega)
  obtain ⟨tb, ut⟩ := mem_filter.1 ht
  have tG : t = rg G := by
    by_contra n
    obtain ⟨w, wt, wS⟩ := yes t tb n
    rw [e] at wS
    rcases mem_insert.1 wS with q | q
    · exact uF (h.only tb wt (q ▸ mem_rg F i) ▸ ut)
    · obtain ⟨a, b⟩ := sub w q
      exact B.miss.indep w a _ (uS i) (LooseFull.base_adj tb wt ut b)
  rw [tG] at ut
  obtain ⟨b, -, hb⟩ := mem_image.1 ut
  exact noContact Z V x fl F u G v h g (fun k => uF (k ▸ ut)) i b ((h.nbr i _).2 (Or.inl hb))

/-- The best set of a matching and a choice without a clash, and the base it misses. -/
theorem best_mk (fl : Flat x) (nu : Nu x n) (n6 : n ≤ 6) (hM : IsMatching x M) (c : #M = n) {F' : Finset V} (hF : F' ∈ vac x M) {p : Finset V → V} (hp : ∀ t ∈ vac x M, t ≠ F' → p t ∈ t ∧ mul (orthGraph x) (p t) = 1)
    (i : ∀ a ∈ M ∪ ((vac x M).erase F').image p, ∀ b ∈ M ∪ ((vac x M).erase F').image p, ¬(orthGraph x).Adj a b) : Best x n M (((vac x M).erase F').image p) ∧ ∀ w ∈ F', w ∉ M ∪ ((vac x M).erase F').image p := by
  have mp : ∀ t ∈ (vac x M).erase F', t ∈ bases (orthGraph x) ∧ p t ∈ t ∧ mul (orthGraph x) (p t) = 1 := fun t ht => by
    obtain ⟨a, b⟩ := mem_erase.1 ht
    exact ⟨(mem_filter.1 b).1, hp t b a⟩
  have inj : Set.InjOn p ((vac x M).erase F' : Finset (Finset V)) := fun s hs t ht e => by
    obtain ⟨a1, a2, a3⟩ := mp s hs; obtain ⟨b1, b2, -⟩ := mp t ht
    exact SevenChoices.unique a3 a1 b1 a2 (e ▸ b2)
  have pP : ∀ q ∈ ((vac x M).erase F').image p, mul (orthGraph x) q = 1 := fun q hq => by obtain ⟨t, ht, rfl⟩ := mem_image.1 hq; exact (mp t ht).2.2
  have cP : #(((vac x M).erase F').image p) = 12 - 2 * n := by rw [card_image_of_injOn inj, card_erase_of_mem hF, OptimalMiss.vac_card fl nu hM c]; omega
  have di : Disjoint M (((vac x M).erase F').image p) := by rw [disjoint_left]; intro v a b; have := hM.1 v a; have := pP v b; omega
  refine ⟨⟨hM, c, pP, cP, by rw [card_union_of_disjoint di, c, cP]; omega, i, ?_⟩, fun w hw k => ?_⟩
  · rw [met_eq i, sum_union di, sum_congr rfl hM.1, sum_congr (s₁ := image _ _) rfl pP, sum_const, sum_const, c, cP]
    simp only [smul_eq_mul]; omega
  · obtain ⟨fb, fM⟩ := mem_filter.1 hF
    rcases mem_union.1 k with q | q
    · exact fM w q hw
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 q
      obtain ⟨a1, a2, a3⟩ := mp t ht
      exact (mem_erase.1 ht).1 (SevenChoices.unique a3 a1 fb a2 hw)

/-- **The theorem of 097k.** -/
theorem theorem097k (H : LooseFull.ThirteenBases) (Z : ForcedOne.OneNeeds 25) (N1 : GeneratingClasses.NinetyOne) (N : SharedPerpendiculars.NoExtra) (K : FewMarksFlat.Kinds) (J : OptimalMiss.Theorem097j)
    (T : Theorem107i) (R : Runs) : Theorem097k := by
  intro V _ x fl
  obtain ⟨n, nu, n45, f0, low, M₀, P₀, B₀⟩ := J V x fl
  refine ⟨n, nu, n45, f0, low, ?_⟩
  by_contra no
  have bad : ∀ M P, Best x n M P → reached x (↑(M ∪ P) : Set V) ≠ Set.univ := fun M P B k => no ⟨M, P, B, k⟩
  obtain ⟨F, u, h, uS, nF, -⟩ := exc_of H T fl B₀ (bad _ _ B₀)
  have su := shared_of H Z T fl bad B₀ h uS nF
  have iu : ∀ i j, ¬(orthGraph x).Adj (u i) (u j) := fun i j => B₀.miss.indep _ (uS i) _ (uS j)
  have I : ∀ f, fulls (orthGraph x) = f → Input x f n F u := fun f e => ⟨fl.critical H, fl, e, nu, fun u v hu hv a => ((N V x fl u v hu hv).1 a).2, h, su, iu, fun M hM c F' hF' n' p hp => by
    by_contra q; push Not at q
    obtain ⟨B, mi⟩ := best_mk fl nu (by omega) hM c hF' hp q
    obtain ⟨G, v, g, vS, nG, yes⟩ := exc_of H T fl B (bad _ _ B)
    have e1 := oneException Z N1 V x fl F u G v h g su (shared_of H Z T fl bad B g vS nG) iu fun i j => B.miss.indep _ (vS i) _ (vS j)
    have e2 : F' = rg G := by
      by_contra k
      obtain ⟨w, a, b⟩ := yes F' (mem_filter.1 hF').1 k
      exact mi w a b
    exact n' (e2.trans e1.symm)⟩
  obtain ⟨n', nu', k⟩ := K V x fl
  have nn : n' = n := by
    obtain ⟨⟨M1, a1, b1⟩, c1⟩ := nu; obtain ⟨⟨M2, a2, b2⟩, c2⟩ := nu'
    have := c1 M2 a2; have := c2 M1 a1; omega
  subst nn
  simp only [mem_insert, mem_singleton, Prod.mk.injEq] at k
  rcases k with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
  exacts [R.r05 V x F u (I _ a), R.r14 V x F u (I _ a), R.r15 V x F u (I _ a), R.r24 V x F u (I _ a), R.r25 V x F u (I _ a), R.r34 V x F u (I _ a)]

end GeneratingMinimum
