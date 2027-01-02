import TwoInteriors.Statement
import InteriorChoice.Main
import TwoRings.Lift

/-! # Section 1: no interiors; the counts for any order -/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul triangle)
open OneCut (RayCritical)
open LooseFull (base_adj base_card base_eq mem_of_two Thin)
open InteriorChoice

namespace TwoInteriors

variable {V : Type} [Fintype V] {x : V → E} {S F : Finset V}

theorem covered (hc : RayCritical x) (le2 : ∀ v, mul (orthGraph x) v ≤ 2) (v : V) : mul (orthGraph x) v = 1 ∨ mul (orthGraph x) v = 2 := by
  obtain ⟨t, ht, vt⟩ := SixUntouched.covered_of hc v
  have : 0 < mul (orthGraph x) v := by rw [LooseFull.mul_eq]; exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, vt⟩⟩
  have := le2 v; omega

/-- The sum of the multiplicities of `S`. -/
theorem sum_mul (c : Choice x S F) : ∑ v ∈ S, mul (orthGraph x) v = (bases (orthGraph x)).card - 1 := by
  have e : ((bases (orthGraph x)).erase F) = S.biUnion fun v => (bases (orthGraph x)).filter fun t => v ∈ t := by
    ext t; simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨n, ht⟩
      obtain ⟨v, vS, vt⟩ := c.meets t ht n
      exact ⟨v, vS, ht, vt⟩
    · rintro ⟨v, vS, ht, vt⟩
      exact ⟨fun k => c.misses v vS (k ▸ vt), ht⟩
  rw [← Finset.card_erase_of_mem c.base, e, Finset.card_biUnion fun u hu v hv n => ?_]
  · rfl
  · exact Finset.disjoint_left.2 fun t h1 h2 => n (c.one (Finset.mem_filter.1 h1).1 hu hv (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2)

/-- `∑ mul = 3 T`. -/
theorem sum_all : ∑ v, mul (orthGraph x) v = 3 * (bases (orthGraph x)).card := by
  have : ∀ v, mul (orthGraph x) v = ∑ t ∈ bases (orthGraph x), if v ∈ t then 1 else 0 := fun v => by rw [LooseFull.mul_eq, Finset.card_filter]
  simp only [this]
  rw [Finset.sum_comm, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, base_card ht]

theorem ones_twos (hc : RayCritical x) (le2 : ∀ v, mul (orthGraph x) v ≤ 2) (A : Finset V) : ∑ v ∈ A, mul (orthGraph x) v = A.card + (A.filter fun v => mul (orthGraph x) v = 2).card := by
  rw [Finset.card_eq_sum_ones, Finset.card_filter, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by rcases covered hc le2 v with k | k <;> simp [k]

/-- A plane ray that is no axis and no blocker is in old pairs only, and in one base. -/
theorem mate_rule (hc : RayCritical x) (le2 : ∀ v, mul (orthGraph x) v ≤ 2) (c : Choice x S F) (bl : ∀ s ∈ S, ∃ a ∈ F, (orthGraph x).Adj a s) {m : V} (hm : m ∈ matesOf x S F) :
    (∀ t ∈ bases (orthGraph x), m ∈ t → t ∈ old x F) ∧ mul (orthGraph x) m = 1 := by
  have hK := hc.ks
  obtain ⟨-, mF, mS, a, aF, am⟩ := Finset.mem_filter.1 hm
  have H : ∀ t ∈ bases (orthGraph x), m ∈ t → t ∈ old x F := fun t ht mt => by
    have nF : t ≠ F := fun k => mF (k ▸ mt)
    refine Finset.mem_filter.2 ⟨ht, nF, fun d => ?_⟩
    obtain ⟨s, sS, st⟩ := c.meets t ht nF
    obtain ⟨b, bF, bs⟩ := bl s sS
    exact (Finset.mem_filter.1 (side_rule hK c.base ht d bF st mt (fun k => mS (k ▸ sS)) bs)).2 a aF am.2
  refine ⟨H, (covered hc le2 m).resolve_right fun m2 => ?_⟩
  have ax : ∀ t ∈ bases (orthGraph x), m ∈ t → a ∈ t := fun t ht mt => by
    obtain ⟨-, -, d⟩ := Finset.mem_filter.1 (H t ht mt)
    rw [Finset.not_disjoint_iff] at d
    obtain ⟨b, bt, bF⟩ := d
    exact one_axis hK c.base aF bF mF am (base_adj ht bt mt fun k => mF (k ▸ bF)) ▸ bt
  rw [LooseFull.mul_eq] at m2
  obtain ⟨A, B, AB, e⟩ := Finset.card_eq_two.1 m2
  have mA := Finset.mem_filter.1 (e ▸ Finset.mem_insert_self A {B})
  have mB := Finset.mem_filter.1 (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B))
  exact AB (base_eq (thin hK) mA.1 mB.1 am.ne (ax A mA.1 mA.2) mA.2 (ax B mB.1 mB.2) mB.2)

/-- An old pair: an axis, a blocker and its mate. -/
theorem old_rule (hc : RayCritical x) (le2 : ∀ v, mul (orthGraph x) v ≤ 2) (c : Choice x S F) (bl : ∀ s ∈ S, ∃ a ∈ F, (orthGraph x).Adj a s) {t : Finset V} (ht : t ∈ old x F) :
    ∃ a ∈ F, ∃ s ∈ S, ∃ m ∈ matesOf x S F, t = {a, s, m} ∧ (orthGraph x).Adj a s ∧ mul (orthGraph x) m = 1 := by
  have hK := hc.ks
  obtain ⟨hB, tF, nd⟩ := Finset.mem_filter.1 ht
  rw [Finset.not_disjoint_iff] at nd
  obtain ⟨a, at', aF⟩ := nd
  obtain ⟨s, sS, st⟩ := c.meets t hB tF
  have as' : a ≠ s := fun k => c.misses s sS (k ▸ aF)
  obtain ⟨m, hm, ma, ms⟩ := third hB as'
  have am := base_adj hB at' hm ma.symm
  have mM : m ∈ matesOf x S F := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun k => tF (base_eq (thin hK) hB c.base ma.symm at' hm aF k), fun k => ms (c.one hB k sS hm st), a, aF, am⟩
  exact ⟨a, aF, s, sS, m, mM, eq_triple hB as' ma.symm ms.symm at' st hm, base_adj hB at' st as', (mate_rule hc le2 c bl mM).2⟩

/-- The numbers of old pairs and of mates. -/
theorem counts (hc : RayCritical x) (le2 : ∀ v, mul (orthGraph x) v ≤ 2) (c : Choice x S F) (bl : ∀ s ∈ S, ∃ a ∈ F, (orthGraph x).Adj a s) :
    (old x F).card = (F.filter fun a => mul (orthGraph x) a = 2).card ∧ (matesOf x S F).card = (old x F).card := by
  have hK := hc.ks
  constructor
  · have e : old x F = (F.filter fun a => mul (orthGraph x) a = 2).biUnion fun a => ((bases (orthGraph x)).filter fun t => a ∈ t).erase F := by
      ext t; simp only [old, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_erase, Finset.not_disjoint_iff]
      constructor
      · rintro ⟨hB, n, a, at', aF⟩
        refine ⟨a, ⟨aF, le_antisymm (le2 a) ?_⟩, n, hB, at'⟩
        rw [LooseFull.mul_eq]
        exact Finset.one_lt_card.2 ⟨t, Finset.mem_filter.2 ⟨hB, at'⟩, F, Finset.mem_filter.2 ⟨c.base, aF⟩, n⟩
      · rintro ⟨a, ⟨aF, -⟩, n, hB, at'⟩
        exact ⟨hB, n, a, at', aF⟩
    rw [e, Finset.card_biUnion fun a ha b hb n => ?_]
    · rw [Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun a ha => ?_
      obtain ⟨aF, a2⟩ := Finset.mem_filter.1 ha
      rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨c.base, aF⟩), ← LooseFull.mul_eq, a2]
    · refine Finset.disjoint_left.2 fun t h1 h2 => ?_
      obtain ⟨n1, h1⟩ := Finset.mem_erase.1 h1
      obtain ⟨-, h2⟩ := Finset.mem_erase.1 h2
      obtain ⟨hB, a1⟩ := Finset.mem_filter.1 h1
      exact n1 (base_eq (thin hK) hB c.base n a1 (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 hb).1)
  · have ex : ∀ m ∈ matesOf x S F, ∃ t ∈ old x F, m ∈ t := fun m hm => by
      obtain ⟨t, ht, mt⟩ := SixUntouched.covered_of hc m
      exact ⟨t, (mate_rule hc le2 c bl hm).1 t ht mt, mt⟩
    choose! T hT using ex
    refine Finset.card_bij (fun m _ => T m) (fun m hm => (hT m hm).1) (fun m hm m' hm' k => ?_) fun t ht => ?_
    · obtain ⟨a, aF, s, sS, n, -, e, -⟩ := old_rule hc le2 c bl (hT m hm).1
      have q : ∀ p, p ∈ matesOf x S F → p ∈ T m → p = n := fun p hp pt => by
        rw [e] at pt
        simp only [Finset.mem_insert, Finset.mem_singleton] at pt
        obtain ⟨-, pF, pS, -⟩ := Finset.mem_filter.1 hp
        rcases pt with rfl | rfl | rfl
        exacts [absurd aF pF, absurd sS pS, rfl]
      exact (q m hm (hT m hm).2).trans (q m' hm' (by have := (hT m' hm').2; rwa [← k] at this)).symm
    · obtain ⟨a, aF, s, sS, m, hm, e, -, m1⟩ := old_rule hc le2 c bl ht
      refine ⟨m, hm, ?_⟩
      have mt : m ∈ t := e ▸ by simp
      rw [LooseFull.mul_eq] at m1
      exact Finset.card_le_one.1 m1.le _ (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (hT m hm).1).1, (hT m hm).2⟩) _ (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ht).1, mt⟩)

/-- **Section 1**: if all seven are blockers, everything in `InputZero` holds. -/
theorem inputZero (C : CitedZero) (hc : RayCritical x) (n : Fintype.card V ≤ 30) (le2 : ∀ v, mul (orthGraph x) v ≤ 2) (c : Choice x S F) (bl : ∀ s ∈ S, ∃ a ∈ F, (orthGraph x).Adj a s) :
    InputZero x (bases (orthGraph x)).card S F := by
  have hK := hc.ks
  obtain ⟨c1, c2⟩ := counts hc le2 c bl
  have k1 := kinds hK c bl fun _ => True
  have k2 := kinds hK c bl fun v => mul (orthGraph x) v = 2
  simp only [Finset.filter_true] at k1
  rw [Finset.card_univ, base_card c.base, c.seven] at k1
  have m0 : (matesOf x S F).filter (fun v => mul (orthGraph x) v = 2) = ∅ := Finset.filter_eq_empty_iff.2 fun v hv => by have := (mate_rule hc le2 c bl hv).2; omega
  have a1 := ones_twos hc le2 Finset.univ
  have a2 := ones_twos hc le2 S
  rw [sum_all, Finset.card_univ] at a1
  rw [sum_mul c, c.seven] at a2
  have k2 : (Finset.univ.filter fun v => mul (orthGraph x) v = 2).card = (F.filter fun v => mul (orthGraph x) v = 2).card + (S.filter fun v => mul (orthGraph x) v = 2).card + ((matesOf x S F).filter fun v => mul (orthGraph x) v = 2).card + ((interiors x F).filter fun v => mul (orthGraph x) v = 2).card := by convert k2
  rw [m0, Finset.card_empty] at k2
  have T12 := C.twelve V x hK n
  have le : (old x F).card ≤ 3 := by rw [c1, ← base_card c.base]; exact Finset.card_filter_le _ _
  refine ⟨hc, ⟨C.least V x hK, n⟩, rfl, covered hc le2, c, bl, sum_mul c, fun t ht => old_rule hc le2 c bl ht, fun t ht => ?_, fun e f g hF ef eg fg r hr => signs hK c bl hF ef eg fg hr, le, by omega, by omega, by omega,
    fun t u v h1 h2 => C.ordinary V x hK n t u v h1.ge h2.ge⟩
  obtain ⟨hB, d⟩ := Finset.mem_filter.1 ht
  have nF : t ≠ F := fun k => by
    rw [k, Finset.disjoint_self_iff_empty] at d
    have := base_card c.base; rw [d] at this; simp at this
  obtain ⟨s, sS, st⟩ := c.meets t hB nF
  obtain ⟨a, aF, as⟩ := bl s sS
  obtain ⟨y, yt, ys⟩ := Finset.exists_mem_ne (by rw [base_card hB]; norm_num : 1 < t.card) s
  obtain ⟨z, zt, zs, zy⟩ := third hB ys.symm
  exact ⟨s, sS, y, side_rule hK c.base hB d aF st yt ys.symm as, z, side_rule hK c.base hB d aF st zt zs.symm as, eq_triple hB ys.symm zs.symm zy.symm st yt zt, ys.symm, zs.symm, zy.symm⟩

/-- The first statement for ray-critical families. -/
theorem oneCritical (C : CitedZero) (R : Runs) (hc : RayCritical x) (n : Fintype.card V ≤ 30) (le2 : ∀ v, mul (orthGraph x) v ≤ 2) (c : Choice x S F) : ∃ s ∈ S, s ∈ interiors x F := by
  by_contra no
  push Not at no
  have I := inputZero C hc n le2 c fun s sS => by
    have := no s sS
    simp only [interiors, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at this
    obtain ⟨a, aF, k⟩ := this
    exact ⟨a, aF, fun q => c.misses s sS (q ▸ aF), k⟩
  have t1 := C.twelve V x hc.ks n
  have t2 : (bases (orthGraph x)).card ≤ 15 := by
    have a := ones_twos hc le2 S
    have b := Finset.card_filter_le S fun v => mul (orthGraph x) v = 2
    rw [sum_mul c, c.seven] at a; rw [c.seven] at b; omega
  generalize (bases (orthGraph x)).card = T at I t1 t2
  interval_cases T
  exacts [R.r12 x S F I, R.r13 x S F I, R.r14 x S F I, R.r15 x S F I]

/-- **064zzh**: of independent rays that meet all bases but `F`, at least six are needed, also in a part without a colouring. -/
theorem six_stay (Z : SharedRays.FiveMissTwo) (h : IsKS x) {W : Finset V} (hW : IsKS fun v : W => x v) (c : Choice x S F) : 6 ≤ (S ∩ W).card := by
  by_contra k
  obtain ⟨P, h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq (Finset.inter_subset_left : S ∩ W ⊆ S) (show (S ∩ W).card ≤ 5 by omega) (by rw [c.seven]; norm_num)
  have ad : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0 := fun a ha b hb n o => c.indep a ha b hb ⟨n, o⟩
  have sys : SharedRays.System x ((bases (orthGraph x)).filter fun t => t ⊆ W) := by
    refine ⟨⟨h.ne_zero, h.not_parallel⟩, fun t ht => SimpleGraph.mem_cliqueFinset_iff.1 (Finset.mem_filter.1 ht).1, ?_⟩
    intro c hc
    obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, n1, n2, n3⟩ := hW.uncolourable {a | a.1 ∈ c} fun a ha b hb n o => hc a.1 ha b.1 hb (fun k => n (Subtype.ext k)) o
    refine ⟨{u.1, v.1, w.1}, Finset.mem_filter.2 ⟨triangle ⟨fun k => uv (Subtype.ext k), o1⟩ ⟨fun k => uw (Subtype.ext k), o2⟩ ⟨fun k => vw (Subtype.ext k), o3⟩, fun a ha => ?_⟩, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> exact Subtype.property _
    · intro a ha ac
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      exacts [n1 ac, n2 ac, n3 ac]
  have := Z V x _ sys P (fun a ha b hb n o => ad a (h2 ha) b (h2 hb) n o) h3
  have le : (SharedRays.missed ((bases (orthGraph x)).filter fun t => t ⊆ W) P).card ≤ ({F} : Finset (Finset V)).card := Finset.card_le_card fun t ht => by
    simp only [SharedRays.missed, Finset.mem_filter] at ht
    obtain ⟨⟨hB, tW⟩, m⟩ := ht
    rw [Finset.mem_singleton]; by_contra n
    obtain ⟨s, sS, st⟩ := c.meets t hB n
    exact m s st (h1 (Finset.mem_inter.2 ⟨sS, tW st⟩))
  rw [Finset.card_singleton] at le; omega

/-- The step to a ray-critical part `i : U ↪ V`. -/
theorem of_part (C : CitedZero) (R : Runs) (n : Fintype.card V ≤ 30) (le2 : ∀ v, mul (orthGraph x) v ≤ 2) (c : Choice x S F) {U : Type} [Fintype U] (i : U ↪ V) (hW : RayCritical fun u => x (i u))
    (s6 : 6 ≤ (S.filter fun s => ∃ u, i u = s).card) : ∃ s ∈ S, s ∈ interiors x F := by
  have adj : ∀ {a b : U}, (orthGraph fun u => x (i u)).Adj a b ↔ (orthGraph x).Adj (i a) (i b) := fun {a b} => ⟨fun k => ⟨fun e => k.1 (i.injective e), k.2⟩, fun k => ⟨fun e => k.1 (congrArg i e), k.2⟩⟩
  have lift : ∀ {t : Finset U}, t ∈ bases (orthGraph fun u => x (i u)) → t.map i ∈ bases (orthGraph x) := fun {t} ht => by
    refine SimpleGraph.mem_cliqueFinset_iff.2 ⟨fun a ha b hb ab => ?_, by rw [Finset.card_map, base_card ht]⟩
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha); obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb)
    exact adj.1 (base_adj ht ha' hb' fun k => ab (k ▸ rfl))
  have down : ∀ {t : Finset V}, t ∈ bases (orthGraph x) → (∀ a ∈ t, ∃ u, i u = a) → (Finset.univ.filter fun a : U => i a ∈ t) ∈ bases (orthGraph fun u => x (i u)) := fun {t} ht tW => by
    refine SimpleGraph.mem_cliqueFinset_iff.2 ⟨fun a ha b hb ab => adj.2 (base_adj ht (by simpa using ha) (by simpa using hb) fun k => ab (i.injective k)), ?_⟩
    rw [← base_card ht]
    refine Finset.card_bij (fun a _ => i a) (fun a ha => by simpa using ha) (fun a _ b _ k => i.injective k) fun b hb => ?_
    obtain ⟨u, rfl⟩ := tW b hb
    exact ⟨u, by simpa using hb, rfl⟩
  let S' : Finset U := Finset.univ.filter fun a => i a ∈ S
  let F' : Finset U := Finset.univ.filter fun a => i a ∈ F
  have mS : ∀ a, a ∈ S' ↔ i a ∈ S := fun a => by simp [S']
  have mF : ∀ a, a ∈ F' ↔ i a ∈ F := fun a => by simp [F']
  have cS : S'.card = (S.filter fun s => ∃ u, i u = s).card := Finset.card_bij (fun a _ => i a) (fun a ha => Finset.mem_filter.2 ⟨(mS a).1 ha, a, rfl⟩) (fun a _ b _ k => i.injective k)
    fun b hb => by obtain ⟨h, u, rfl⟩ := Finset.mem_filter.1 hb; exact ⟨u, (mS _).2 h, rfl⟩
  have i' : ∀ v ∈ S', ∀ w ∈ S', ¬(orthGraph fun u => x (i u)).Adj v w := fun v hv w hw k => c.indep _ ((mS v).1 hv) _ ((mS w).1 hw) (adj.1 k)
  -- the base that is missed in the part is `F`
  have FW : ∀ a ∈ F, ∃ u, i u = a := by
    obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, n1, n2, n3⟩ := hW.ks.uncolourable (S' : Set U) fun a ha b hb n o => i' a ha b hb ⟨n, o⟩
    have hB := lift (triangle (G := orthGraph fun u => x (i u)) ⟨uv, o1⟩ ⟨uw, o2⟩ ⟨vw, o3⟩)
    have e : (({u, v, w} : Finset U).map i) = F := by
      by_contra n'
      obtain ⟨s, sS, st⟩ := c.meets _ hB n'
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 st
      have := (mS a).2 sS
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      exacts [n1 this, n2 this, n3 this]
    intro a ha
    rw [← e] at ha
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 ha
    exact ⟨b, rfl⟩
  have b' := down c.base FW
  have meets' : ∀ t ∈ bases (orthGraph fun u => x (i u)), t ≠ F' → ∃ v ∈ S', v ∈ t := fun t ht n' => by
    obtain ⟨s, sS, st⟩ := c.meets _ (lift ht) fun k => n' (by
      ext a; rw [mF, ← k]; exact ⟨fun h => Finset.mem_map.2 ⟨a, h, rfl⟩, fun h => by obtain ⟨b, hb, e⟩ := Finset.mem_map.1 h; exact i.injective e ▸ hb⟩)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 st
    exact ⟨a, (mS a).2 sS, ha⟩
  have misses' : ∀ v ∈ S', v ∉ F' := fun v hv k => c.misses _ ((mS v).1 hv) ((mF v).1 k)
  have n' : Fintype.card U ≤ 30 := (Fintype.card_le_of_embedding i).trans n
  have le2' : ∀ v, mul (orthGraph fun u => x (i u)) v ≤ 2 := fun v => by
    refine le_trans ?_ (le2 (i v))
    rw [LooseFull.mul_eq, LooseFull.mul_eq]
    refine Finset.card_le_card_of_injOn (fun t => t.map i) (fun t ht => ?_) fun t _ t' _ k => Finset.map_injective i k
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    exact Finset.mem_filter.2 ⟨lift h1, Finset.mem_map.2 ⟨v, h2, rfl⟩⟩
  have s7 : S'.card ≤ 7 := by rw [cS, ← c.seven]; exact Finset.card_filter_le _ _
  have fin : (∃ s ∈ S', ∀ a ∈ F', ⟪x (i a), x (i s)⟫_ℝ ≠ 0) → ∃ s ∈ S, s ∈ interiors x F := fun ⟨s, sS, k⟩ =>
    ⟨i s, (mS s).1 sS, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a aF => by obtain ⟨u, rfl⟩ := FW a aF; exact k u ((mF _).2 aF)⟩⟩
  rcases (show S'.card = 6 ∨ S'.card = 7 by omega) with k | k
  · obtain ⟨s, sS, h'⟩ := C.six U _ hW.ks n' S' F' ⟨k, b', i', meets', misses'⟩
    exact fin ⟨s, sS, fun a aF o => h' a aF ⟨fun q => misses' s sS (q ▸ aF), o⟩⟩
  · obtain ⟨s, sS, h'⟩ := oneCritical C R hW n' le2' (S := S') (F := F') ⟨k, b', i', meets', misses'⟩
    exact fin ⟨s, sS, (Finset.mem_filter.1 h').2⟩

/-- **The first statement of 107m.** -/
theorem oneInterior (C : CitedZero) (R : Runs) : OneInterior := by
  intro V _ x h n le2 S F c
  obtain ⟨W, hW⟩ := TwoRings.exists_critical_sub h
  refine of_part C R n le2 c (Function.Embedding.subtype fun v => v ∈ W) hW ?_
  refine (six_stay C.five h hW.ks c).trans (Finset.card_le_card fun s hs => ?_)
  obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hs
  exact Finset.mem_filter.2 ⟨h1, ⟨s, h2⟩, rfl⟩

end TwoInteriors
