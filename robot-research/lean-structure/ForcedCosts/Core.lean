import ForcedCosts.Statement
import CubicArrows.Main

/-! # Tools: the rays of a list on their own; one more ray in a colouring; counting -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts SeparatedTargets CubicArrows Classical
open ClosedNeighbourhood (OneDegree degIn)

namespace ForcedCosts

variable {V : Type} {x : V → E} {F P : Finset (Finset V)} {A B t : Finset V} {S c : Set V} {a b p q u v w z : V}

theorem ns (hx : Cutting.IsRays x) : SevenApart.NoSquare (orthGraph x) := SevenApart.noSquare hx

theorem bow (hx : Cutting.IsRays x) : BowTies.IsRays x := ⟨hx.ne_zero, hx.not_parallel⟩

/-! ### Bases -/

theorem adj_in (ht : IsBase x t) (ha : a ∈ t) (hb : b ∈ t) (hab : a ≠ b) : (orthGraph x).Adj a b := ht.isClique ha hb hab

/-- A ray joined to two rays of a base is in the base. -/
theorem third_in (hx : Cutting.IsRays x) (ht : IsBase x t) (ha : a ∈ t) (hb : b ∈ t) (hab : a ≠ b) (h1 : (orthGraph x).Adj a w)
    (h2 : (orthGraph x).Adj b w) : w ∈ t := by
  obtain ⟨p, q, hp, hq, hpq, hm⟩ := triple_at ht ha
  rcases (hm b).1 hb with rfl | rfl | rfl
  · exact absurd rfl hab
  · have hz : q ∈ t := (hm q).2 (by simp)
    rwa [common_unique (ns hx) hab h1 h2 (adj_in ht ha hz hq) (adj_in ht hb hz hpq)]
  · have hz : p ∈ t := (hm p).2 (by simp)
    rwa [common_unique (ns hx) hab h1 h2 (adj_in ht ha hz hp) (adj_in ht hb hz hpq.symm)]

theorem cover_eq : cover F = ↑(F.biUnion id) := by ext v; simp [cover]

theorem cover_finite : (cover F).Finite := by rw [cover_eq]; exact Finset.finite_toSet _

/-- The rays of `F`, as a finite set. -/
noncomputable def rayset (F : Finset (Finset V)) : Finset V := F.biUnion id

theorem mem_rayset : v ∈ rayset F ↔ v ∈ cover F := by unfold rayset; rw [cover_eq, Finset.mem_coe]

theorem mem_cover : v ∈ cover F ↔ 0 < mult F v := mult_pos.symm

theorem not_cover : v ∉ cover F ↔ mult F v = 0 := by rw [mem_cover]; omega

/-- Counting rays of a set with multiplicity is counting them base by base. -/
theorem sum_mult (Z : Finset V) : ∑ z ∈ Z, mult F z = ∑ t ∈ F, (t ∩ Z).card := by
  unfold mult
  have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Z) (t := F) (fun z t => z ∈ t)
  unfold Finset.bipartiteAbove Finset.bipartiteBelow at this
  rw [this]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1; ext z; simp [and_comm]

theorem mult_lift {A : Type} {φ : A → V} (hφ : Function.Injective φ) {G : Finset (Finset A)} (v : A) : mult (lift φ G) (φ v) = mult G v := by
  symm
  unfold mult
  refine Finset.card_bij (fun s _ => s.map ⟨φ, hφ⟩) ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter] at hs ⊢
    exact ⟨mem_lift.2 ⟨s, hs.1, fun w => by simp⟩, Finset.mem_map.2 ⟨v, hs.2, rfl⟩⟩
  · intro s _ s' _ e; exact Finset.map_injective _ e
  · intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨s, hs, h⟩ := mem_lift.1 ht.1
    have e : s.map ⟨φ, hφ⟩ = t := by ext w; rw [h w]; simp
    refine ⟨s, Finset.mem_filter.2 ⟨hs, ?_⟩, e⟩
    obtain ⟨a, ha, e'⟩ := (h _).1 ht.2
    rwa [← hφ e']

/-! ### Colourings -/

theorem never_mult (hx : Cutting.IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h : Never x F u) : 9 + mult F u ≤ F.card := never hx hF h

/-- **One more ray**: a colouring that gives 0 to all neighbours of `u` in the bases can be changed so that `u` is 1. -/
theorem add_ray (hc : Colours (orthGraph x) F c) (h : ∀ z ∈ cover F, (orthGraph x).Adj u z → z ∉ c) :
    Colours (orthGraph x) F (insert u (c ∩ cover F)) := by
  refine ⟨?_, fun t ht => ?_⟩
  · rintro p (rfl | hp) q (rfl | hq) k
    exacts [(orthGraph x).loopless.irrefl _ k, h q hq.2 k hq.1, h p hp.2 k.symm hp.1, hc.indep p hp.1 q hq.1 k]
  · obtain ⟨w, h1, h2⟩ := hc.meets t ht
    exact ⟨w, h1, Or.inr ⟨h2, t, ht, h1⟩⟩

/-- If `u` is never 1, every colouring gives 1 to a neighbour of `u` in the bases. -/
theorem Never.hit (h : Never x F u) (hc : Colours (orthGraph x) F c) : ∃ z ∈ c, z ∈ cover F ∧ (orthGraph x).Adj u z := by
  by_contra hno
  push Not at hno
  exact h _ (add_ray hc fun z h1 h2 h3 => hno z h3 h1 h2) (Or.inl rfl)

/-- A ray that is 1 in all colourings of a list is 1 in all colourings of any set of rays that contains the bases. -/
theorem allOne_of (hF : ∀ t ∈ F, IsBase x t) (hS : cover F ⊆ S) (h : ∀ c, Colours (orthGraph x) F c → u ∈ c) : OneCut.AllOne x S u :=
  fun _ hc => h _ (colours_of_col hF hS hc)

/-- 037b for a finite set of rays. -/
theorem one_card {N : ℕ} (h23 : ForcedOne.OneNeeds N) (hx : Cutting.IsRays x) (hS : S.Finite) (h : OneCut.AllOne x S u) (hu : u ∈ S) : N ≤ S.ncard := by
  have := hS.fintype
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact h23 S _ ⟨u, hu⟩ (OneCut.isRays_sub (bow hx)) (ClosedNeighbourhood.alwaysOne_sub h hu)

/-- 037 for a finite set of rays: a neighbour `w` of a forced one. -/
theorem one_deg {m : ℕ} (h19 : OneDegree m) (hx : Cutting.IsRays x) (hS : S.Finite) (h : OneCut.AllOne x S u) (hu : u ∈ S) (hw : w ∈ S)
    (k : (orthGraph x).Adj u w) : degIn x S w + m ≤ S.ncard := by
  have := hS.fintype
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ClosedNeighbourhood.degIn_eq S hw]
  exact h19 S _ ⟨u, hu⟩ ⟨w, hw⟩ (OneCut.isRays_sub (bow hx)) (ClosedNeighbourhood.alwaysOne_sub h hu) k.2

/-- Some neighbours of `w` in `S`, as a lower bound of its degree. -/
theorem le_degIn (hS : S.Finite) {Z : Finset V} (h : ∀ z ∈ Z, z ∈ S ∧ (orthGraph x).Adj w z) : Z.card ≤ degIn x S w := by
  unfold degIn
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun z hz => ⟨(h z hz).1, (h z hz).2.2⟩) (hS.subset fun z hz => hz.1)

/-! ### The rays of a list on their own -/

section sub
variable (hG : Geometric x F)
include hG

noncomputable instance : Fintype (cover F) := cover_finite.fintype

/-- The rays of `F` on their own have exactly the bases of `F`. -/
theorem lift_bases : lift (Subtype.val : cover F → V) (bases fun v : cover F => x v) = F := by
  ext t
  rw [mem_lift]
  have ad := fun a b => adj_lift (φ := (Subtype.val : cover F → V)) (x := fun v : cover F => x v) (x' := x) Subtype.val_injective (fun _ => rfl)
    (a := a) (b := b)
  constructor
  · rintro ⟨s, hs, h⟩
    refine hG.full t (base_lift (F := {s}) Subtype.val_injective (x := fun v : cover F => x v) (fun _ => rfl) (by simpa using Cutting.mem_bases.1 hs) t
      (mem_lift.2 ⟨s, by simp, h⟩)) fun a ha => ?_
    obtain ⟨b, -, rfl⟩ := (h a).1 ha; exact b.2
  · intro ht
    refine ⟨Finset.univ.filter fun a => a.1 ∈ t, Cutting.mem_bases.2 ?_, fun w => ?_⟩
    · have hb := hG.base t ht
      have e : (Finset.univ.filter fun a : cover F => a.1 ∈ t).map ⟨Subtype.val, Subtype.val_injective⟩ = t := by
        ext w
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
        exact ⟨by rintro ⟨a, h, rfl⟩; exact h, fun h => ⟨⟨w, t, ht, h⟩, h, rfl⟩⟩
      refine ⟨fun a ha b hb' hab => (ad a b).1 (hb.isClique ?_ ?_ fun e => hab (Subtype.ext e)), ?_⟩
      · simpa using ha
      · simpa using hb'
      · rw [← hb.card_eq, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, e]
    · constructor
      · exact fun h => ⟨⟨w, t, ht, h⟩, by simpa using h, rfl⟩
      · rintro ⟨a, ha, rfl⟩; simpa using ha

theorem card_sub : (bases fun v : cover F => x v).card = F.card := by
  conv_rhs => rw [← lift_bases hG]
  rw [card_lift Subtype.val_injective]

theorem mult_sub (v : cover F) : mult (bases fun v : cover F => x v) v = mult F v := by
  refine Eq.trans ?_ (congrArg (fun G => mult G (v : V)) (lift_bases hG))
  exact (mult_lift Subtype.val_injective v).symm

theorem sub_rays : Cutting.IsRays fun v : cover F => x v :=
  ⟨fun _ => hG.rays.ne_zero _, fun _ _ h => hG.rays.not_parallel _ _ fun e => h (Subtype.ext e)⟩

theorem sub_covered : Covered (bases fun v : cover F => x v) := fun v => mult_pos.1 (by rw [mult_sub hG]; exact mult_pos.2 v.2)

theorem sub_colours {c : Set (cover F)} (hc : Colours (orthGraph fun v : cover F => x v) (bases fun v : cover F => x v) c) :
    Colours (orthGraph x) F (Subtype.val '' c) := by
  have := colours_up (x' := x) (φ := (Subtype.val : cover F → V)) Subtype.val_injective (fun _ => rfl) hc
  rwa [lift_bases hG] at this

omit hG in
theorem sub_card : Fintype.card (cover F) = (cover F).ncard := by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

/-! ### 056bj and 056bi section 3 for a list -/

/-- **Two rays on nine geometric bases with at most 21 rays**, together in at most `k` bases: both can be 0. -/
theorem two_zeros_upTo {k : ℕ} (hk : NineBasesUpTo k) (h9 : F.card = 9) (h21 : (cover F).ncard ≤ 21) (hpq : p ≠ q) (hm : mult F p + mult F q ≤ k)
    (hp : p ∈ cover F) (hq : q ∈ cover F) : ∃ c, Colours (orthGraph x) F c ∧ p ∉ c ∧ q ∉ c := by
  obtain ⟨c, hc, h1, h2⟩ := hk (cover F) (fun v => x v) ⟨p, hp⟩ ⟨q, hq⟩ (sub_rays hG) (by rw [sub_card]; exact h21) (by rw [card_sub hG, h9])
    (fun e => hpq (congrArg Subtype.val e)) (by rwa [mult_sub hG, mult_sub hG])
  exact ⟨_, sub_colours hG hc, by simpa [hp] using h1, by simpa [hq] using h2⟩

/-- **At most two rays with total multiplicity at most `k`** are never forbidden to be all 0, on nine geometric bases with at most 21 rays.  The rays of
`Z` may lie outside the bases. -/
theorem small_free {k : ℕ} (hk : NineBasesUpTo k) (h9 : F.card = 9) (h21 : (cover F).ncard ≤ 21) {Z : Finset V} (h2 : Z.card ≤ 2)
    (hm : ∑ z ∈ Z, mult F z ≤ k) : ∃ c, Colours (orthGraph x) F c ∧ ∀ z ∈ Z, z ∉ c := by
  -- rays outside the bases are switched off
  have trim : ∀ {c}, Colours (orthGraph x) F c → (∀ z ∈ Z, z ∈ cover F → z ∉ c) → ∃ c, Colours (orthGraph x) F c ∧ ∀ z ∈ Z, z ∉ c :=
    fun {c} hc h => ⟨_, colours_trim hc, fun z hz k => h z hz k.2 k.1⟩
  by_cases hs : ∃ p ∈ Z, ∃ q ∈ Z, p ≠ q ∧ p ∈ cover F ∧ q ∈ cover F
  · obtain ⟨p, hp, q, hq, hpq, h1, h3⟩ := hs
    have e : ({p, q} : Finset V) = Z := Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hp, hq]) (by rwa [Finset.card_pair hpq])
    rw [← e, Finset.sum_pair hpq] at hm
    obtain ⟨c, hc, k1, k2⟩ := two_zeros_upTo hG hk h9 h21 hpq hm h1 h3
    exact ⟨c, hc, by rw [← e]; simp [k1, k2]⟩
  · push Not at hs
    by_cases hp : ∃ p ∈ Z, p ∈ cover F
    · obtain ⟨p, hp, h1⟩ := hp
      obtain ⟨c, hc, k⟩ := zero_possible hG.rays hG.base h9.le p
      exact trim hc fun z hz hzc => by
        by_cases e : p = z
        · exact e ▸ k
        · exact absurd hzc (hs p hp z hz e h1)
    · push Not at hp
      obtain ⟨c, hc⟩ := exists_colouring hG.rays hG.base (by omega)
      exact trim hc fun z hz hzc => absurd hzc (hp z hz)

/-- **Three neighbours of a ray `v`** on nine geometric bases with exactly 21 rays, never all 0: total multiplicity at least five. -/
theorem three_five (h3 : CoplanarFive) (h9 : F.card = 9) (h21 : (cover F).ncard = 21) {Z : Finset V} (hZ : Z.card = 3)
    (hc : ∀ z ∈ Z, z ∈ cover F) (hv : ∀ z ∈ Z, (orthGraph x).Adj v z) (h : ∀ c, Colours (orthGraph x) F c → ∃ z ∈ Z, z ∈ c) :
    5 ≤ ∑ z ∈ Z, mult F z := by
  obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.1 hZ
  have ha := hc a (by simp)
  have hb := hc b (by simp)
  have hd := hc d (by simp)
  have := h3 (cover F) (fun v => x v) ⟨a, ha⟩ ⟨b, hb⟩ ⟨d, hd⟩ (x v) (sub_rays hG) (by rw [sub_card, h21]) (by rw [card_sub hG, h9])
    (sub_covered hG) (fun e => hab (congrArg Subtype.val e)) (fun e => had (congrArg Subtype.val e)) (fun e => hbd (congrArg Subtype.val e))
    (hG.rays.ne_zero v) (hv a (by simp)).2 (hv b (by simp)).2 (hv d (by simp)).2 fun c hc => by
      obtain ⟨z, hz, k⟩ := h _ (sub_colours hG hc)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · left; simpa [ha] using k
      · right; left; simpa [hb] using k
      · right; right; simpa [hd] using k
  simp only [mult_sub hG] at this
  rw [Finset.sum_insert (by simp [hab, had]), Finset.sum_pair hbd]
  omega

end sub

theorem nineBases_iff : NineBases ↔ NineBasesUpTo 9 := by
  constructor
  · intro h Y _ y a b hy hc h9 _ _; exact h Y y a b hy hc h9
  · intro h Y _ y a b hy hc h9
    have hF : ∀ t ∈ bases y, IsBase y t := fun t ht => Cutting.mem_bases.1 ht
    by_cases hab : a = b
    · subst hab
      obtain ⟨c, hc, k⟩ := zero_possible hy hF h9.le a
      exact ⟨c, hc, k, k⟩
    by_contra hno
    push Not at hno
    -- the common normal can be selected on the bases through `a` or `b`
    by_cases hm : mult (bases y) a + mult (bases y) b ≤ 9
    · obtain ⟨c, hc, k1, k2⟩ := h Y y a b hy hc h9 hab hm; exact k2 (hno c hc k1)
    · -- some base contains both
      have := sum_mult (F := bases y) {a, b}
      rw [Finset.sum_pair hab] at this
      have hex : ∃ t ∈ bases y, a ∈ t ∧ b ∈ t := by
        by_contra hn
        push Not at hn
        have : ∑ t ∈ bases y, (t ∩ {a, b}).card ≤ ∑ t ∈ bases y, 1 := Finset.sum_le_sum fun t ht => by
          rw [Finset.card_le_one]
          intro p hp q hq
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with ⟨h1, rfl | rfl⟩ <;> rcases hq with ⟨h2, rfl | rfl⟩
          exacts [rfl, absurd h2 (hn t ht h1), absurd h1 (hn t ht h2), rfl]
        simp at this; omega
      obtain ⟨t, ht, h1, h2⟩ := hex
      obtain ⟨w, hw, h3⟩ : ∃ w ∈ t, w ≠ a ∧ w ≠ b := by
        obtain ⟨p, q, hp, hq, hpq, hm⟩ := triple_at (hF t ht) h1
        rcases (hm b).1 h2 with rfl | rfl | rfl
        exacts [absurd rfl hab, ⟨q, (hm q).2 (by simp), hq.symm, hpq.symm⟩, ⟨p, (hm p).2 (by simp), hp.symm, hpq⟩]
      have := never_mult (u := w) hy hF fun c hc hwc => by
        have k1 := hc.indep w hwc a
        have k2 := hc.indep w hwc b
        by_cases ha : a ∈ c
        · exact k1 ha (adj_in (hF t ht) hw h1 h3.1)
        · exact k2 (hno c hc ha) (adj_in (hF t ht) hw h2 h3.2)
      have : 0 < mult (bases y) w := mult_pos.2 ⟨t, ht, hw⟩
      omega

/-- The text of 056bl has eleven bases; section 3 needs only ten. -/
theorem ZeroBases.mono {n m k : ℕ} (h : ZeroBases n m) (hk : k ≤ m) : ZeroBases n k :=
  fun Y _ y v F hy hc hF hv => hk.trans (h Y y v F hy hc hF hv)

theorem NineBases.upTo (h : NineBases) (k : ℕ) : NineBasesUpTo k := fun Y _ y a b hy hc h9 _ _ => h Y y a b hy hc h9

theorem NineBasesUpTo.mono {k l : ℕ} (h : NineBasesUpTo k) (hl : l ≤ k) : NineBasesUpTo l :=
  fun Y _ y a b hy hc h9 hab hm => h Y y a b hy hc h9 hab (hm.trans hl)

end ForcedCosts
