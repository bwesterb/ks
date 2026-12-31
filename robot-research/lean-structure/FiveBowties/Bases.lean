import FiveBowties.Main
import TypeCosts.Costs

/-! # Section 4: a set of at most 25 rays that forces four rays to one has at least eleven bases -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts LinkedWings

namespace FiveBowties

variable {V : Type} [Fintype V] {x : V → E}

/-- A base has three members, pairwise at a right angle. -/
theorem base_split [DecidableEq V] {t : Finset V} (ht : IsBase x t) {a : V} (ha : a ∈ t) : ∃ b c, t = {a, b, c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ⟪x a, x b⟫_ℝ = 0 ∧ ⟪x a, x c⟫_ℝ = 0 ∧ ⟪x b, x c⟫_ℝ = 0 := by
  have h : (t.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, ht.card_eq]
  obtain ⟨b, c, hbc, e⟩ := Finset.card_eq_two.1 h
  have e' : t = {a, b, c} := by rw [← Finset.insert_erase ha, e]
  have mb : b ∈ t := by rw [e']; simp
  have mc : c ∈ t := by rw [e']; simp
  have ab : a ≠ b := fun k => (Finset.notMem_erase a t) (by rw [e, k]; simp)
  have ac : a ≠ c := fun k => (Finset.notMem_erase a t) (by rw [e, k]; simp)
  exact ⟨b, c, e', ab, ac, hbc, (ht.isClique ha mb ab).2, (ht.isClique ha mc ac).2, (ht.isClique mb mc hbc).2⟩

/-- Two bases with two common rays are the same. -/
theorem base_eq (hx : IsRays x) {s t : Finset V} (hs : IsBase x s) (ht : IsBase x t) {a b : V} (hab : a ≠ b) (as : a ∈ s) (bs : b ∈ s) (at' : a ∈ t) (bt : b ∈ t) :
    s = t := by
  classical
  refine Finset.eq_of_subset_of_card_le (fun c hc => ?_) (by rw [hs.card_eq, ht.card_eq])
  by_cases ca : c = a
  · rwa [ca]
  by_cases cb : c = b
  · rwa [cb]
  obtain ⟨b', d, e, -, -, -, o1, o2, o3⟩ := base_split ht at'
  have key : ∀ d, ⟪x a, x d⟫_ℝ = 0 → ⟪x b, x d⟫_ℝ = 0 → c = d := fun d h1 h2 =>
    parallel_eq hx (hx.ne_zero a) (differ hx hab) (hs.isClique hc as ca).2 (hs.isClique hc bs cb).2 (sw h1) (sw h2)
  have hb : b = b' ∨ b = d := by rw [e] at bt; simpa [hab.symm] using bt
  rcases hb with rfl | rfl
  · rw [key d o2 o3, e]; simp
  · rw [key b' o1 (sw o3), e]; simp

/-- **A forced one is not in exactly one base** (needs 056bz). -/
theorem not_once [DecidableEq V] (h56 : NineOnTwentyTwo) (hx : IsRays x) (h10 : (bases x).card = 10) (h25 : ((bases x).biUnion id).card ≤ 25) {u : V}
    (hu : ForcesOne (orthGraph x) (bases x) u) (hn : ∀ w, (orthGraph x).Adj u w → ((bases x).filter fun t => w ∈ t).card ≤ 1) {t : Finset V}
    (ht : t ∈ bases x) (hut : u ∈ t) (one : ∀ s ∈ bases x, u ∈ s → s = t) : False := by
  classical
  obtain ⟨a, b, e, ua, ub, ab, o1, o2, o3⟩ := base_split (mem_bases.1 ht) hut
  have at' : a ∈ t := by rw [e]; simp
  have pr : ∀ {w}, (orthGraph x).Adj u w → w ∈ t → ∀ s ∈ bases x, w ∈ s → s = t := fun {w} hw hwt s hs hws =>
    Finset.card_le_one.1 (hn w hw) s (Finset.mem_filter.2 ⟨hs, hws⟩) t (Finset.mem_filter.2 ⟨ht, hwt⟩)
  have h9 : ((bases x).erase t).card = 9 := by rw [Finset.card_erase_of_mem ht, h10]
  have all : AllBases x ((bases x).erase t) := ⟨fun s hs => mem_bases.1 (Finset.mem_of_mem_erase hs), fun s hs hc =>
    Finset.mem_erase.2 ⟨by
      rintro rfl
      obtain ⟨r, hr, hur⟩ := hc u hut
      exact (Finset.mem_erase.1 hr).1 (one r (Finset.mem_of_mem_erase hr) hur), mem_bases.2 hs⟩⟩
  have small : (((bases x).erase t).biUnion id).card ≤ 22 := by
    have dj : Disjoint (((bases x).erase t).biUnion id) t := by
      rw [Finset.disjoint_left]
      intro w hw hwt
      obtain ⟨s, hs, hws⟩ := Finset.mem_biUnion.1 hw
      obtain ⟨hst, hs⟩ := Finset.mem_erase.1 hs
      by_cases h : w = u
      · subst h; exact hst (one s hs hws)
      · exact hst (pr ((mem_bases.1 ht).isClique hut hwt (Ne.symm h)) hwt s hs hws)
    have sub : ((bases x).erase t).biUnion id ∪ t ⊆ (bases x).biUnion id := by
      refine Finset.union_subset (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset _ _)) fun w hw => Finset.mem_biUnion.2 ⟨t, ht, hw⟩
    have := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dj, (mem_bases.1 ht).card_eq] at this
    omega
  have k : ¬∀ c, Colours (orthGraph x) ((bases x).erase t) c → a ∉ c := fun h => by
    have k1 := h56 V x _ a hx all h9 h
    have k2 : 23 ≤ (((bases x).erase t).biUnion id).card := by convert k1
    omega
  push Not at k
  obtain ⟨c, hc, hac⟩ := k
  refine hc.indep u (hu.2 c ⟨hc.indep, fun s hs => ?_⟩) a hac ⟨ua, o1⟩
  by_cases h : s = t
  · exact ⟨a, by rwa [h], hac⟩
  · exact hc.meets s (Finset.mem_erase.2 ⟨h, hs⟩)

/-- **Section 4.**  Assuming the two computer searches 056bz and 056bp5: if the bases of a finite set of rays cover at most 25 rays and force four rays to one, there
are at least eleven bases. -/
theorem eleven_bases (h56 : NineOnTwentyTwo) (h2 : TwoWingsAtMost) (hx : IsRays x) (h25 : ∀ C : Finset V, (∀ a ∈ C, ∃ t, IsBase x t ∧ a ∈ t) → C.card ≤ 25)
    {S : Finset V} (h4 : 4 ≤ S.card) (hS : ∀ u ∈ S, ForcesOne (orthGraph x) (bases x) u) : 11 ≤ (bases x).card := by
  classical
  have h25 : ((bases x).biUnion id).card ≤ 25 := h25 _ fun a ha => by
    obtain ⟨t, ht, h⟩ := Finset.mem_biUnion.1 ha
    exact ⟨t, mem_bases.1 ht, h⟩
  by_contra hlt
  obtain ⟨S', hS', c4⟩ := Finset.exists_subset_card_eq h4
  let f := S'.equivFinOfCardEq c4
  obtain ⟨q, qi, qf⟩ : ∃ q : Fin 4 → V, Function.Injective q ∧ ∀ i, ForcesOne (orthGraph x) (bases x) (q i) :=
    ⟨fun i => (f.symm i : V), fun i j h => f.symm.injective (Subtype.ext h), fun i => hS _ (hS' (f.symm i).2)⟩
  have cost := fun i => one_ten hx (fun t ht => mem_bases.1 ht) (qf i)
  have h10 : (bases x).card = 10 := by have := (cost 0).2.2.1; omega
  have hn : ∀ i w, (orthGraph x).Adj (q i) w → ((bases x).filter fun t => w ∈ t).card ≤ 1 := fun i w hw => by
    have := (cost i).2.2.2 h10 w hw; convert this
  -- each of the four is in exactly two bases
  have two : ∀ i, ((bases x).filter fun t => q i ∈ t).card = 2 := fun i => by
    have a1 := h2 V x (q i) hx h10 (qf i)
    have a1 : ((bases x).filter fun t => q i ∈ t).card ≤ 2 := by convert a1
    obtain ⟨t, ht, hut⟩ := (cost i).1
    have a2 : 0 < ((bases x).filter fun t => q i ∈ t).card := Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hut⟩⟩
    have a3 : ((bases x).filter fun t => q i ∈ t).card ≠ 1 := fun h => by
      refine not_once h56 hx h10 h25 (qf i) (hn i) ht hut fun s hs hus => ?_
      exact Finset.card_le_one.1 h.le s (Finset.mem_filter.2 ⟨hs, hus⟩) t (Finset.mem_filter.2 ⟨ht, hut⟩)
    omega
  have na : ∀ i j, ¬(orthGraph x).Adj (q i) (q j) := fun i j => by
    obtain ⟨c, hc⟩ := (qf 0).1
    exact hc.indep _ ((qf i).2 c hc) _ ((qf j).2 c hc)
  have apart4 : ∀ {i j t}, t ∈ bases x → q i ∈ t → q j ∈ t → i = j := fun {i j t} ht h1 h2 => by
    by_contra hij
    exact na i j ((mem_bases.1 ht).isClique h1 h2 (qi.ne hij))
  -- a mate of one of the four is in one base only
  have pr : ∀ {i w s t}, s ∈ bases x → t ∈ bases x → q i ∈ t → w ∈ t → w ≠ q i → w ∈ s → s = t := fun {i w s t} hs ht hq hw hne hws =>
    Finset.card_le_one.1 (hn i w ((mem_bases.1 ht).isClique hq hw hne.symm)) s (Finset.mem_filter.2 ⟨hs, hws⟩) t (Finset.mem_filter.2 ⟨ht, hw⟩)
  -- the two other bases
  let R := (bases x).filter fun t => ∀ i, q i ∉ t
  have cR : R.card = 2 := by
    have e : (Finset.univ.biUnion fun i => (bases x).filter fun t => q i ∈ t) ∪ R = bases x := by
      ext t
      simp only [R, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨i, h, -⟩ | ⟨h, -⟩) <;> exact h
      · intro h
        by_cases k : ∃ i, q i ∈ t
        · obtain ⟨i, k⟩ := k; exact Or.inl ⟨i, h, k⟩
        · exact Or.inr ⟨h, fun i hi => k ⟨i, hi⟩⟩
    have dj : Disjoint (Finset.univ.biUnion fun i => (bases x).filter fun t => q i ∈ t) R := by
      rw [Finset.disjoint_left]
      intro t h1 h2
      obtain ⟨i, -, h1⟩ := Finset.mem_biUnion.1 h1
      exact (Finset.mem_filter.1 h2).2 i (Finset.mem_filter.1 h1).2
    have k := congrArg Finset.card e
    rw [Finset.card_union_of_disjoint dj, Finset.card_biUnion (fun i _ j _ hij => by
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t h1 h2
      exact hij (apart4 (Finset.mem_filter.1 h1).1 (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2)), h10] at k
    simp only [two, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at k
    omega
  obtain ⟨X, Y, hXY, eR⟩ := Finset.card_eq_two.1 cR
  have hX := Finset.mem_filter.1 (show X ∈ R by rw [eR]; simp)
  have hY := Finset.mem_filter.1 (show Y ∈ R by rw [eR]; simp)
  -- they are disjoint from the bases through the four
  have off : ∀ {Z t w i}, Z ∈ bases x → (∀ i, q i ∉ Z) → t ∈ bases x → q i ∈ t → w ∈ t → w ∉ Z := fun {Z t w i} hZ hZ' ht hi hw hwZ => by
    by_cases h : w = q i
    · subst h; exact hZ' i hwZ
    · have := pr hZ ht hi hw h hwZ
      subst this; exact hZ' i hi
  choose t₀ t₁ ht₀₁ et using fun i => Finset.card_eq_two.1 (two i)
  have m0 : ∀ i, t₀ i ∈ bases x ∧ q i ∈ t₀ i := fun i => Finset.mem_filter.1 (show t₀ i ∈ (bases x).filter fun t => q i ∈ t by rw [et i]; simp)
  have m1 : ∀ i, t₁ i ∈ bases x ∧ q i ∈ t₁ i := fun i => Finset.mem_filter.1 (show t₁ i ∈ (bases x).filter fun t => q i ∈ t by rw [et i]; simp)
  -- the fifth centre
  obtain ⟨r, hrX, hrY⟩ : ∃ r, r ∈ X ∧ r ∈ Y := by
    by_contra hno; push Not at hno
    have d1 : Disjoint X Y := Finset.disjoint_left.2 hno
    have five : ∀ i, (t₀ i ∪ t₁ i).card = 5 := fun i => by
      have e : t₀ i ∩ t₁ i = {q i} := by
        ext w; rw [Finset.mem_inter, Finset.mem_singleton]
        refine ⟨fun h => ?_, fun h => by rw [h]; exact ⟨(m0 i).2, (m1 i).2⟩⟩
        by_contra hw
        exact ht₀₁ i (pr (m0 i).1 (m1 i).1 (m1 i).2 h.2 hw h.1)
      have := Finset.card_union_add_card_inter (t₀ i) (t₁ i)
      rw [e, (mem_bases.1 (m0 i).1).card_eq, (mem_bases.1 (m1 i).1).card_eq, Finset.card_singleton] at this
      omega
    have star : ∀ {i w}, w ∈ t₀ i ∪ t₁ i → ∃ t ∈ bases x, q i ∈ t ∧ w ∈ t := fun {i w} h => by
      rcases Finset.mem_union.1 h with h | h
      · exact ⟨_, (m0 i).1, (m0 i).2, h⟩
      · exact ⟨_, (m1 i).1, (m1 i).2, h⟩
    have big : (Finset.univ.biUnion fun i => t₀ i ∪ t₁ i).card = 20 := by
      rw [Finset.card_biUnion (fun i _ j _ hij => by
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w h1 h2
        obtain ⟨s, hs, his, hws⟩ := star h1
        obtain ⟨t, ht, hjt, hwt⟩ := star h2
        by_cases hw : w = q j
        · subst hw; exact hij (apart4 hs his hws)
        · have := pr hs ht hjt hwt hw hws
          subst this; exact hij (apart4 hs his hjt))]
      simp [five]
    have dj : Disjoint (Finset.univ.biUnion fun i => t₀ i ∪ t₁ i) (X ∪ Y) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      obtain ⟨i, -, h1⟩ := Finset.mem_biUnion.1 h1
      obtain ⟨t, ht, hit, hwt⟩ := star h1
      rcases Finset.mem_union.1 h2 with h | h
      · exact off hX.1 hX.2 ht hit hwt h
      · exact off hY.1 hY.2 ht hit hwt h
    have sub : (Finset.univ.biUnion fun i => t₀ i ∪ t₁ i) ∪ (X ∪ Y) ⊆ (bases x).biUnion id := by
      intro w hw
      rcases Finset.mem_union.1 hw with h | h
      · obtain ⟨i, -, h1⟩ := Finset.mem_biUnion.1 h
        obtain ⟨t, ht, -, hwt⟩ := star h1
        exact Finset.mem_biUnion.2 ⟨t, ht, hwt⟩
      · rcases Finset.mem_union.1 h with h | h
        · exact Finset.mem_biUnion.2 ⟨X, hX.1, h⟩
        · exact Finset.mem_biUnion.2 ⟨Y, hY.1, h⟩
    have k := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dj, big, Finset.card_union_of_disjoint d1, (mem_bases.1 hX.1).card_eq, (mem_bases.1 hY.1).card_eq] at k
    omega
  -- five bow-ties
  obtain ⟨p, pc, pl⟩ : ∃ p : Fin 5 → V, (∀ i : Fin 4, p i.castSucc = q i) ∧ p (Fin.last 4) = r :=
    ⟨Fin.snoc (α := fun _ => V) q r, fun i => Fin.snoc_castSucc (α := fun _ => V) .., Fin.snoc_last (α := fun _ => V) ..⟩
  obtain ⟨T, Tc, Tl⟩ : ∃ T : Fin 5 → Bool → Finset V, (∀ (i : Fin 4) b, T i.castSucc b = bif b then t₁ i else t₀ i) ∧
      ∀ b, T (Fin.last 4) b = bif b then Y else X :=
    ⟨Fin.snoc (α := fun _ => Bool → Finset V) (fun i b => bif b then t₁ i else t₀ i) (fun b => bif b then Y else X),
      fun i b => congrFun (Fin.snoc_castSucc (α := fun _ => Bool → Finset V) ..) b, fun b => congrFun (Fin.snoc_last (α := fun _ => Bool → Finset V) ..) b⟩
  have TB : ∀ i b, T i b ∈ bases x := by
    intro i b
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Tl]; cases b; exacts [hX.1, hY.1]
    · rw [Tc]; cases b; exacts [(m0 i).1, (m1 i).1]
  have pT : ∀ i b, p i ∈ T i b := by
    intro i b
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Tl, pl]; cases b; exacts [hrX, hrY]
    · rw [Tc, pc]; cases b; exacts [(m0 i).2, (m1 i).2]
  have qT : ∀ i b, q i ∈ T i.castSucc b := fun i b => by rw [← pc]; exact pT _ _
  have offT : ∀ i b, q i ∉ T (Fin.last 4) b := fun i b => by rw [Tl]; cases b; exacts [hX.2 i, hY.2 i]
  have Tne : ∀ i, T i false ≠ T i true := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Tl, Tl]; exact hXY
    · rw [Tc, Tc]; exact ht₀₁ i
  have Tinj : ∀ i b j b', T i b = T j b' → i = j ∧ b = b' := by
    intro i b j b' h
    have hij : i = j := by
      revert h
      refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
      · intro _; rfl
      · intro h; exact absurd (h ▸ qT j b') (offT j b)
      · intro h; exact absurd (h ▸ qT i b) (offT i b')
      · intro h
        rw [apart4 (TB _ _) (qT i b) (h ▸ qT j b')]
    subst hij
    refine ⟨rfl, ?_⟩
    cases b <;> cases b'
    · rfl
    · exact absurd h (Tne i)
    · exact absurd h.symm (Tne i)
    · rfl
  -- every ray but the centre is in one of these ten bases only
  have only : ∀ i b w, w ∈ T i b → w ≠ p i → ∀ j b', w ∈ T j b' → i = j ∧ b = b' := by
    intro i b w hw hne j b' hw'
    revert hw hne hw'
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · intro hw hne hw'
        exact Tinj _ _ _ _ (base_eq hx (mem_bases.1 (TB _ _)) (mem_bases.1 (TB _ _)) hne hw (pT _ _) hw' (pT _ _))
      · intro hw hne hw'
        exact absurd hw (off (TB _ _) (fun i => offT i b) (TB _ _) (qT j b') hw')
    · intro hw hne hw'
      obtain ⟨h1, h2⟩ := Tinj _ _ _ _ (pr (TB _ _) (TB _ _) (qT i b) hw (by rw [← pc]; exact hne) hw')
      exact ⟨h1.symm, h2.symm⟩
  have mates := fun i b => base_split (mem_bases.1 (TB i b)) (pT i b)
  choose y z eT py pz yz o1 o2 o3 using mates
  let m : ∀ i : Fin 5, Bool → Bool → V := fun i b s => bif s then z i b else y i b
  have mT : ∀ i b s, m i b s ∈ T i b := fun i b s => by rw [eT]; cases s <;> simp [m]
  have mp : ∀ i b s, m i b s ≠ p i := fun i b s => by cases s; exacts [(py i b).symm, (pz i b).symm]
  have rq : ∀ i, q i ≠ r := fun i e => hX.2 i (e ▸ hrX)
  have centres : Function.Injective p := by
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · intro _; rfl
    · intro h; rw [pl, pc] at h; exact absurd h.symm (rq j)
    · intro h; rw [pl, pc] at h; exact absurd h (rq i)
    · intro h; rw [pc, pc] at h; rw [qi h]
  have qr : ∀ i, ⟪x (q i), x r⟫_ℝ ≠ 0 := fun i h =>
    hXY (Finset.card_le_one.1 (hn i r ⟨rq i, h⟩) X (Finset.mem_filter.2 ⟨hX.1, hrX⟩) Y (Finset.mem_filter.2 ⟨hY.1, hrY⟩))
  have H : Bowties x p m := by
    refine ⟨hx, centres, ?_, fun _ => ⟨false⟩, ?_, o3, ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
      · intro h; exact absurd rfl h
      · intro _; rw [pl, pc]; exact fun k => qr j (sw k)
      · intro _; rw [pl, pc]; exact qr i
      · intro h; rw [pc, pc]; exact fun k => na i j ⟨qi.ne fun e => h (by rw [e]), k⟩
    · intro i b s; cases s; exacts [o1 i b, o2 i b]
    · rintro ⟨i, b, s⟩ ⟨j, b', s'⟩ h
      dsimp only at h
      obtain ⟨rfl, rfl⟩ := only i b _ (mT i b s) (mp i b s) j b' (by rw [h]; exact mT _ _ _)
      have : s = s' := by
        cases s <;> cases s'
        · rfl
        · exact absurd h (yz i b)
        · exact absurd h.symm (yz i b)
        · rfl
      rw [this]
    · intro i j b s h
      obtain ⟨rfl, -⟩ := only j b _ (mT j b s) (mp j b s) i false (by rw [← h]; exact pT _ _)
      exact mp _ _ _ h.symm
  -- every selection is a colouring of all bases
  have sel : ∀ c, Selection x p m c → Colours (orthGraph x) (bases x) c := fun c hc => by
    refine ⟨indep_iff.2 hc.noRightAngle, fun t ht => ?_⟩
    obtain ⟨i, b, rfl⟩ : ∃ i b, t = T i b := by
      by_cases h : ∃ i, q i ∈ t
      · obtain ⟨i, h⟩ := h
        have : t ∈ ({t₀ i, t₁ i} : Finset _) := by rw [← et i]; exact Finset.mem_filter.2 ⟨ht, h⟩
        rcases Finset.mem_insert.1 this with h | h
        · exact ⟨i.castSucc, false, by rw [Tc]; exact h⟩
        · exact ⟨i.castSucc, true, by rw [Tc]; exact Finset.mem_singleton.1 h⟩
      · have : t ∈ ({X, Y} : Finset _) := by rw [← eR]; exact Finset.mem_filter.2 ⟨ht, fun i hi => h ⟨i, hi⟩⟩
        rcases Finset.mem_insert.1 this with h | h
        · exact ⟨Fin.last 4, false, by rw [Tl]; exact h⟩
        · exact ⟨Fin.last 4, true, by rw [Tl]; exact Finset.mem_singleton.1 h⟩
    rcases hc.meets i b with h | ⟨s, h⟩
    · exact ⟨_, pT i b, h⟩
    · exact ⟨_, mT i b s, h⟩
  have := five_forced H (Finset.univ.map Fin.castSuccEmb) (fun i hi c hc => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hi
    change p i.castSucc ∈ c
    rw [pc]; exact (qf i).2 c (sel c hc))
  simp at this

end FiveBowties
