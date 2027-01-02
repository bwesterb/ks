import NoFullBases.Statement
import NoFullBases.Table
import NoSharedExtra.Main
import NoSharedExtra.Odd

/-!
# No full base at thirteen bases in the flat case on 29 rays (math-model 094i): proofs

READ THIS.  `noFullBase`, `threeOdd`, `fifteen`; `sum_k0`: on a full base the sum of `k₀` is six plus the digits of the profile.
-/

open Classical Finset TriangleRules
open TwoThreefold (bases mul Together)
open OneCut (RayCritical)
open LooseFull
open PendantPairs (Pair Rest2 rest2 Shape2 code)
open PathsAndCycle (IsPathPart)
open NoSharedExtra (IsMatching)

namespace NoFullBases

/-- **Section 1**: for a full base the sum of `k₀` is `6 +` the sum of the profile. -/
theorem sum_k0 {V : Type} [Fintype V] {x : V → E} (fl : Flat x) (F : Bas (orthGraph x)) (d : (bg (orthGraph x)).degree F = 3) : ∑ a ∈ F.1, k0 (orthGraph x) a = 6 + (prof (bg (orthGraph x)) F).sum := by
  have full := (fl.full_iff F).1 d
  have c3 := base_card F.2
  have oth : ∀ a, ∃ B : Bas (orthGraph x), a ∈ F.1 → a ∈ B.1 ∧ B ≠ F ∧ ∀ u ∈ bases (orthGraph x), a ∈ u → u = F.1 ∨ u = B.1 := fun a => by
    by_cases h : a ∈ F.1
    · obtain ⟨s, hs, as, n, o⟩ := other (full a h) F.2 h
      exact ⟨⟨s, hs⟩, fun _ => ⟨as, fun e => n (congrArg Subtype.val e), o⟩⟩
    · exact ⟨F, fun k => absurd k h⟩
  choose B hB using oth
  have one : ∀ a ∈ F.1, k0 (orthGraph x) a = 2 + ((bg (orthGraph x)).degree (B a) - 1) := fun a ha => by
    obtain ⟨aB, n, o⟩ := hB a ha
    have n' : F.1 ≠ (B a).1 := fun e => n (Subtype.ext e).symm
    have e : ({y | (orthGraph x).Adj a y ∧ Together (orthGraph x) a y} : Finset V) = F.1.erase a ∪ (B a).1.erase a := by
      ext y; simp only [mem_filter, mem_univ, true_and, mem_union, mem_erase]
      constructor
      · rintro ⟨h, t, ht, at', yt⟩
        rcases o t ht at' with e | e
        · exact Or.inl ⟨h.ne', e ▸ yt⟩
        · exact Or.inr ⟨h.ne', e ▸ yt⟩
      · rintro (⟨h, k⟩ | ⟨h, k⟩)
        · exact ⟨base_adj F.2 ha k h.symm, F.1, F.2, ha, k⟩
        · exact ⟨base_adj (B a).2 aB k h.symm, _, (B a).2, aB, k⟩
    rw [k0, e, sum_union (disjoint_left.2 fun y h k => n' (base_eq fl.thin F.2 (B a).2 (ne_of_mem_erase h).symm ha (mem_of_mem_erase h) aB (mem_of_mem_erase k)))]
    congr 1
    · rw [sum_congr rfl fun y hy => by rw [full y (mem_of_mem_erase hy)], sum_const, card_erase_of_mem ha, c3]; rfl
    · have e2 : ∀ y ∈ (B a).1.erase a, mul (orthGraph x) y - 1 = if mul (orthGraph x) y = 2 then 1 else 0 := fun y _ => by rcases fl.once_or_twice y with h | h <;> simp [h]
      rw [sum_congr rfl e2, ← card_filter, filter_erase, card_erase_of_mem (mem_filter.2 ⟨aB, full a ha⟩), fl.degree]
  have two : (prof (bg (orthGraph x)) F).sum = ∑ a ∈ F.1, ((bg (orthGraph x)).degree (B a) - 1) := by
    rw [← Multiset.sum_coe, prof_coe]
    change ∑ w ∈ (bg (orthGraph x)).neighborFinset F, ((bg (orthGraph x)).degree w - 1) = _
    refine (sum_nbij B (fun a ha => ?_) (fun a ha b hb e => ?_) (fun w hw => ?_) fun _ _ => rfl).symm
    · rw [SimpleGraph.mem_neighborFinset]
      exact ⟨(hB a ha).2.1.symm, a, ha, (hB a ha).1⟩
    · by_contra n
      have b' := (hB b hb).1; rw [← show B a = B b from e] at b'
      exact (hB a ha).2.1 (Subtype.ext (base_eq fl.thin F.2 (B a).2 n ha hb (hB a ha).1 b').symm)
    · obtain ⟨n, v, vF, vw⟩ := (SimpleGraph.mem_neighborFinset _ _ _).1 (mem_coe.1 hw)
      exact ⟨v, vF, Subtype.ext (((hB v vF).2.2 w.1 w.2 vw).resolve_left fun e => n (Subtype.ext e).symm).symm⟩
  rw [sum_congr rfl one, sum_add_distrib, ← two, sum_const, c3]; rfl

section graph
variable {W : Type} [Fintype W] {Γ : SimpleGraph W}

/-- **The remaining profiles** if each full base has two pendant neighbours and no full neighbour. -/
theorem two_profiles (h3 : ∀ v, Γ.degree v ≤ 3) (hI : ∀ v w, Γ.degree v = 3 → Γ.degree w = 3 → ¬Γ.Adj v w) {v : W} (hv : Γ.degree v = 3) (hp : 2 ≤ #{w | Γ.Adj v w ∧ Γ.degree w = 1}) :
    prof Γ v = [0,0,0] ∨ prof Γ v = [0,0,1] := by
  have le1 : ∀ n ∈ prof Γ v, n ≤ 1 := by
    intro n hn
    rw [← Multiset.mem_coe, prof_coe, Multiset.mem_map] at hn
    obtain ⟨w, hw, rfl⟩ := hn
    have hw := (SimpleGraph.mem_neighborFinset _ _ _).1 hw
    have := h3 w; have : Γ.degree w ≠ 3 := fun h => hI v w hv h hw
    omega
  have c : (prof Γ v).countP (fun n => 1 ≤ n) ≤ 1 := by
    rw [prof_count]
    have e := card_filter_add_card_filter_not (s := Γ.neighborFinset v) fun w => 1 ≤ Γ.degree w - 1
    rw [SimpleGraph.card_neighborFinset_eq_degree, hv] at e
    have : #{w | Γ.Adj v w ∧ Γ.degree w = 1} ≤ ((Γ.neighborFinset v).filter fun w => ¬1 ≤ Γ.degree w - 1).card := by
      refine card_le_card fun w hw => ?_
      obtain ⟨-, a, b⟩ := mem_filter.1 hw
      exact mem_filter.2 ⟨(SimpleGraph.mem_neighborFinset _ _ _).2 a, by omega⟩
    omega
  exact (by decide : ∀ p ∈ profiles, (∀ n ∈ p, n ≤ 1) → p.countP (fun n => 1 ≤ n) ≤ 1 → p = [0,0,0] ∨ p = [0,0,1]) _ (prof_mem h3 hv) le1 c
end graph

/-- **The theorem of 094i**, from 087g, 094, 094b, 094e, 093 and the two runs. -/
theorem noFullBase (H : ThirteenBases) (L : AtMostTwoLoose) (D : FullDisjoint) (T : SlidingBasis.TwoPendants) (Z : ForcedOne.OneNeeds 25) (R : Runs) : FlatThirteen.NoFullBase := fun V _ x fl t ht hf => by
  have apart : ∀ s t : Bas (orthGraph x), (bg (orthGraph x)).degree s = 3 → (bg (orthGraph x)).degree t = 3 → ¬(bg (orthGraph x)).Adj s t := fun s t hs ht' ⟨n, v, a, b⟩ =>
    disjoint_left.1 (D V x fl s.1 t.1 s.2 t.2 (fun e => n (Subtype.ext e)) ((fl.full_iff s).1 hs) ((fl.full_iff t).1 ht')) a b
  obtain ⟨F0, m0⟩ := exists_max ((fl.full_iff ⟨t, ht⟩).2 hf)
  obtain ⟨F, hF, top⟩ := exists_max_image (univ.filter fun F' : Bas (orthGraph x) => (bg (orthGraph x)).degree F' = 3 ∧ prof (bg (orthGraph x)) F' = prof (bg (orthGraph x)) F0) (fun F' => FlatThirteen.ks x F'.1) ⟨F0, by simp [m0.1]⟩
  obtain ⟨-, d, e⟩ := mem_filter.1 hF
  have root : Root x F (prof (bg (orthGraph x)) F) :=
    { crit := fl.critical H, flat := fl, highest := ⟨d, fun w hw => by rw [e]; exact m0.2 w hw⟩, profile := rfl
      ties := fun F' h1 h2 => top F' (mem_filter.2 ⟨mem_univ _, h1, h2.trans e⟩)
      loose := by rw [fl.numLoose]; exact L V x fl
      extras := fun v v2 z => NoSharedExtra.two_extras Z fl v2 z }
  rcases two_profiles fl.le_three apart d (T V x fl F ((fl.full_iff F).1 d)) with k | k <;> rw [k] at root
  exacts [R.r000 V x F root, R.r001 V x F root]

/-- **The first consequence**: every matching has at most five rays, five occurs, and there are exactly three components of odd order; now without the assumption that there is no full base. -/
theorem threeOdd (I : FlatThirteen.NoFullBase) (N : NoSharedExtra.NoExtra) (S : FiveIndependent.SixHavePair) (P : PathsAndCycle.ThreePathsOneCycle) (V : Type) [Fintype V] (x : V → E) (fl : Flat x) :
    Nat.card {c : (bg (orthGraph x)).ConnectedComponent // Nat.card c.supp % 2 = 1} = 3 ∧ (∀ M : Finset V, IsMatching x M → M.card ≤ 5) ∧ ∃ M : Finset V, IsMatching x M ∧ M.card = 5 :=
  NoSharedExtra.threeOdd N S P V x fl (I V x fl)

/-- **Section 3**: one of the fifteen diagrams. -/
theorem fifteen (I : FlatThirteen.NoFullBase) (N : NoSharedExtra.NoExtra) (S : FiveIndependent.SixHavePair) (P : PathsAndCycle.ThreePathsOneCycle) (Q : PendantPairs.Shapes) : Fifteen := fun V _ x fl => by
  obtain ⟨⟨g, g', hg⟩, sh⟩ := Q V x fl
  have sh := sh g g' hg
  obtain ⟨-, le5, -⟩ := threeOdd I N S P V x fl
  have nf := I V x fl
  have d3 : ∀ v, (bg (orthGraph x)).degree v ≠ 3 := fun v k => nf v.1 v.2 ((fl.full_iff v).1 k)
  have all : ∀ t, t ∈ Rest2 (bg (orthGraph x)) g g' := fun t ⟨v, hv, _⟩ => d3 v hv
  refine ⟨g, g', hg, all, sh, ?_⟩
  set Δ := rest2 (bg (orthGraph x)) g g' with hΔ
  have d2 : ∀ v, Δ.degree v ≤ 2 := fun v => by
    have a := hg.degree v; have b := fl.le_three v.1; have c := d3 v.1
    rw [if_neg c] at a
    have a' : Δ.degree v = (bg (orthGraph x)).degree v.1 := by convert a
    have : (bg (orthGraph x)).degree v.1 ≤ 2 := by omega
    convert a'.le.trans this
  obtain ⟨M, hM, dM, cM⟩ := NoSharedExtra.many_edges d2
  let φ : (Rest2 (bg (orthGraph x)) g g' × Rest2 (bg (orthGraph x)) g g') ↪ (Bas (orthGraph x) × Bas (orthGraph x)) := ⟨fun e => (e.1.1, e.2.1), fun a b h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)⟩
  obtain ⟨K, hK, cK⟩ := NoSharedExtra.matching_of fl (P := M.map φ) (fun e he => by obtain ⟨f, hf, rfl⟩ := mem_map.1 he; exact hM f hf) (fun e1 he1 f1 hf1 w h1 h2 => by
    obtain ⟨e, he, rfl⟩ := mem_map.1 he1; obtain ⟨f, hf, rfl⟩ := mem_map.1 hf1
    exact congrArg φ (dM e he f hf ⟨w, all w⟩ (h1.imp (fun h => Subtype.ext h) fun h => Subtype.ext h) (h2.imp (fun h => Subtype.ext h) fun h => Subtype.ext h)))
  have k5 := le5 K hK
  rw [cK, card_map] at k5
  have c13 : Fintype.card (Rest2 (bg (orthGraph x)) g g') = 13 := by rw [← fl.card_bas]; exact Fintype.card_congr (Equiv.subtypeUnivEquiv all)
  rw [c13] at cM
  have odd : Nat.card {c : Δ.ConnectedComponent // Nat.card c.supp % 2 = 1} = ∑ c : Δ.ConnectedComponent, Fintype.card c % 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
    refine sum_congr rfl fun c _ => ?_
    have : Nat.card c.supp = Fintype.card c := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_congr (Equiv.refl _)
    rw [this]; split_ifs <;> omega
  rw [← sum_filter_add_sum_filter_not univ fun c : Δ.ConnectedComponent => IsPathPart c] at odd
  have cyc : ∑ c ∈ univ.filter (fun c : Δ.ConnectedComponent => ¬IsPathPart c), Fintype.card c % 2 = (∑ c ∈ univ.filter (fun c : Δ.ConnectedComponent => ¬IsPathPart c), Fintype.card c) % 2 := by
    have c1 : #(univ.filter fun c : Δ.ConnectedComponent => ¬IsPathPart c) ≤ 1 := card_le_one.2 fun a ha b hb => sh.one_cycle a b (mem_filter.1 ha).2 (mem_filter.1 hb).2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 c1 with h | h
    · rw [card_eq_zero.1 h]; rfl
    · obtain ⟨c, e⟩ := card_eq_one.1 h; rw [e, sum_singleton, sum_singleton]
  set T := ∑ c ∈ univ.filter (fun c : Δ.ConnectedComponent => ¬IsPathPart c), Fintype.card c with hT
  set A := (univ.filter fun c : Δ.ConnectedComponent => IsPathPart c).val with hA
  have c0 : ∀ c : Δ.ConnectedComponent, code c = (Fintype.card c, 0) := fun c => by
    unfold code; rw [filter_false_of_mem fun v _ => d3 v.1.1]; rfl
  have paths : ∑ c ∈ univ.filter (fun c : Δ.ConnectedComponent => IsPathPart c), Fintype.card c % 2 = ((A.map fun c : Δ.ConnectedComponent => Fintype.card c).map (· % 2)).sum := by rw [Multiset.map_map]; rfl
  have e : A.map code = (A.map fun c : Δ.ConnectedComponent => Fintype.card c).map fun n => (n, 0) := by rw [Multiset.map_map]; exact Multiset.map_congr rfl fun c _ => c0 c
  have cd : PendantPairs.Code (A.map code) T := by convert sh.code
  rw [e] at cd
  rw [paths, cyc] at odd
  generalize hO : A.map (fun c : Δ.ConnectedComponent => Fintype.card c) = O at cd ⊢
  have same : (A.map fun c : Δ.ConnectedComponent => Fintype.card c % 2).sum = (O.map (· % 2)).sum := by
    rw [← hO, Multiset.map_map]; exact congrArg Multiset.sum (Multiset.map_congr rfl fun c _ => by simp only [Function.comp])
  rw [Multiset.map_map] at odd
  replace odd := odd.trans (congrArg (· + T % 2) same)
  beta_reduce at odd
  obtain ⟨a, b, c, rfl⟩ := Multiset.card_eq_three.1 (by simpa using cd.three)
  have t := cd.total; have cy := cd.cycle; have s1 := cd.singles; have po := cd.pairs
  have q3 : (({a, b, c} : Multiset ℕ).map (· % 2)).sum = a % 2 + b % 2 + c % 2 := by simp [add_assoc]
  rw [q3] at odd
  rw [odd] at cM
  simp at t s1 po
  have ns : ¬(a = 1 ∧ b = 1 ∧ c = 1) := by rintro ⟨rfl, rfl, rfl⟩; simp at s1
  exact numbers a (by omega) b (by omega) c (by omega) T (by omega) ⟨⟨by omega, by omega, by omega, by omega⟩, ns, by omega, by omega⟩
end NoFullBases
