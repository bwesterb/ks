import SevenStarts.Listed
import LooseFull.Family
import DenseStarts.Rows

/-!
# The consequence for Kochen-Specker systems (034g §6)
-/

open Classical Finset TriangleRules SeventyTwo
open scoped InnerProductSpace
open SevenStarts (Built Closed cl mem_cl closed_cl Rich one_start)
open SixStarts NoFourfold
open TwoThreefold (bases mul)
namespace DenseStarts

variable {V : Type} [Fintype V] {x : V → E}

theorem critical_of (h : OneCut.RayCritical x) : Critical (orthGraph x) := by
  refine ⟨fun c hc => ?_, h.needed⟩
  obtain ⟨u, v, w, uv, uw, vw, h1, h2, h3, a, b, d⟩ := h.ks.uncolourable c fun v hv w hw hne e => hc v hv w hw ⟨hne, e⟩
  refine ⟨{u, v, w}, SimpleGraph.mem_cliqueFinset_iff.2 (SimpleGraph.is3Clique_iff.2
    ⟨u, v, w, ⟨uv, h1⟩, ⟨uw, h2⟩, ⟨vw, h3⟩, rfl⟩), fun z hz => ?_⟩
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> assumption

theorem rich_of [Nonempty V] (h : OneCut.RayCritical x) : Rich (orthGraph x) :=
  (SevenStarts.listed_of_critical (critical_of h)).rich

theorem rays_of (h : OneCut.RayCritical x) : Rays x := ⟨h.ks.ne_zero, h.ks.not_parallel⟩

theorem three_of (h : OneCut.RayCritical x) (v : V) : 3 ≤ deg x v := by
  have R := @rich_of V _ x ⟨v⟩ h
  obtain ⟨a, va, -, -⟩ := R.three v v v
  obtain ⟨b, vb, ba, -⟩ := R.three v a a
  obtain ⟨c, vc, ca, cb⟩ := R.three v a b
  unfold deg
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_eq_three.2 ⟨a, b, c, ba.symm, ca.symm, cb.symm, rfl⟩]
  refine card_le_card fun w hw => ?_
  simp only [mem_insert, mem_singleton] at hw
  rw [SimpleGraph.mem_neighborFinset]
  rcases hw with rfl | rfl | rfl <;> assumption

/-- Interior, for the graph. -/
theorem interior_iff {B : Finset V} (hB : B ∈ bases (orthGraph x)) {v : V} :
    Interior x B v ↔ v ∉ B ∧ ∀ b ∈ B, ¬(orthGraph x).Adj v b := by
  constructor
  · intro h
    have nB : v ∉ B := fun hv => by
      obtain ⟨b, hb, hne⟩ := exists_mem_ne (by rw [LooseFull.base_card hB]; norm_num : 1 < B.card) v
      exact h b hb (LooseFull.base_adj hB hv hb hne.symm).2
    exact ⟨nB, fun b hb a => h b hb a.2⟩
  · rintro ⟨h1, h2⟩ b hb e
    exact h2 b hb ⟨fun e' => h1 (e' ▸ hb), e⟩

theorem dense_ks (M : Values104f) (h : DenseKS x) : ∃ n m, RowOK Udense n m 7 14 ∧ Dense (orthGraph x) Udense n m := by
  have H := rays_of h.critical
  have h3 := three_of h.critical
  rcases h.dense with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨_, _, dense1, dense H (dense_bound M H) h1 h3 h2⟩
  · exact ⟨_, _, dense2, dense H (dense_bound M H) h1 h3 h2⟩

theorem fills_of {A : Finset V} (h : cl (orthGraph x) (A : Set V) = univ) : Fills x A := fun v => mem_cl.1 (h ▸ mem_univ v)

theorem cl_insert_cl {G : SimpleGraph V} (A : Finset V) (v : V) :
    cl G (insert v (cl G (A : Set V)) : Set V) ⊆ cl G ((insert v A : Finset V) : Set V) := by
  refine cl_sub (closed_cl _) (mem_cl.2 (.known (by simp))) fun w hw => mem_cl.2 ?_
  exact Built.mono (fun z hz => .known (by rw [coe_insert]; exact Or.inr hz)) (mem_cl.1 hw)

/-- **From seven rays that contain a base**: one further ray, interior to the base. -/
theorem last_interior (M : Values104f) (I : Fifteen047f) (h : DenseKS x) {B A : Finset V}
    (hB : B ∈ bases (orthGraph x)) (hBA : B ⊆ A) (h7 : 7 ≤ (cl (orthGraph x) (A : Set V)).card) :
    ∃ v, Interior x B v ∧ Fills x (insert v A) := by
  obtain ⟨n, m, R, D⟩ := dense_ks M h
  have up : B ⊆ cl (orthGraph x) (A : Set V) := fun v hv => mem_cl.2 (.known (hBA hv))
  have c30 : Fintype.card V ≤ 30 := by rcases h.dense with h | h <;> omega
  have I' := I V x h.critical.ks c30 B hB
  have key : ∀ v, cl (orthGraph x) (insert v (cl (orthGraph x) (A : Set V)) : Set V) = univ → Fills x (insert v A) :=
    fun v hv => fills_of (eq_univ_of_forall fun w => cl_insert_cl A v (hv ▸ mem_univ w))
  rcases start D R (closed_cl (A : Set V)) h7 with ⟨v, hv, e⟩ | hall
  · have := mem_far.1 hv
    exact ⟨v, (interior_iff hB).2 ⟨fun h => this.1 (up h), fun b hb => this.2 b (up hb)⟩, key v e⟩
  · by_cases hp : cl (orthGraph x) (A : Set V) = univ
    · obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < (univ.filter fun v => Interior x B v).card)
      refine ⟨v, (mem_filter.1 hv).2, key v (eq_univ_of_forall fun w => sub_cl v (hp ▸ mem_univ w))⟩
    · have := closed_le D R (closed_cl (A : Set V)) h7 hp
      obtain ⟨v, hv, hn⟩ := exists_mem_notMem_of_card_lt_card
        (by omega : (cl (orthGraph x) (A : Set V)).card < (univ.filter fun v => Interior x B v).card)
      exact ⟨v, (mem_filter.1 hv).2, key v (hall v hn)⟩

/-- **034g: any end base of a path.** -/
theorem anyEndBase (M : Values104f) (I : Fifteen047f) : AnyEndBase := by
  intro V _ x h B hB F hF H hH BF FH z w zw zB zF wF wH g gH gw
  have hT : LooseFull.Thin (orthGraph x) := fun _ _ _ _ huv a b c d => LooseFull.one_normal h.critical.ks huv a b c d
  have adj := fun {t : Finset V} (ht : t ∈ bases (orthGraph x)) {a b : V} (ha : a ∈ t) (hb : b ∈ t) (hne : a ≠ b) =>
    LooseFull.base_adj ht ha hb hne
  have eq := fun {s t : Finset V} (hs : s ∈ bases (orthGraph x)) (ht : t ∈ bases (orthGraph x)) {a b : V} (hab : a ≠ b)
    (h1 : a ∈ s) (h2 : b ∈ s) (h3 : a ∈ t) (h4 : b ∈ t) => LooseFull.base_eq hT hs ht hab h1 h2 h3 h4
  have wB : w ∉ B := fun h => BF (eq hB hF zw zB h zF wF)
  have zH : z ∉ H := fun h => FH (eq hF hH zw zF wF h wH)
  have gz : g ≠ z := fun e => zH (e ▸ gH)
  have gF : g ∉ F := fun h => FH (eq hF hH gw h wF gH wH)
  have gzn : ¬(orthGraph x).Adj g z := fun a => gF (LooseFull.mem_of_two hT hF zF wF zw a.symm (adj hH wH gH gw.symm))
  have gB : g ∉ B := fun hg => gzn (adj hB hg zB gz)
  have gi : ∀ b ∈ B, ¬(orthGraph x).Adj g b := by
    intro b hb a
    by_cases bz : b = z
    · exact gzn (bz ▸ a)
    · have : z = g := hT b w z g (fun e => wB (e ▸ hb)) (adj hB hb zB bz) a.symm (adj hF wF zF zw.symm) (adj hH wH gH gw.symm)
      exact gz this.symm
  refine ⟨(interior_iff hB).2 ⟨gB, gi⟩, ?_⟩
  set A := insert g B with hA
  refine last_interior M I h hB (subset_insert g B) ?_
  set T := cl (orthGraph x) (A : Set V) with hTd
  have cT : Closed (orthGraph x) T := closed_cl _
  have up : ∀ v ∈ A, v ∈ T := fun v hv => mem_cl.2 (.known hv)
  have gT : g ∈ T := up g (mem_insert_self _ _)
  have BT : ∀ b ∈ B, b ∈ T := fun b hb => up b (mem_insert_of_mem hb)
  have wT : w ∈ T := two_mem cT gz gT (BT z zB) (adj hH wH gH gw.symm) (adj hF wF zF zw.symm)
  have third : ∀ {t : Finset V} {a b : V}, t ∈ bases (orthGraph x) → a ∈ t → b ∈ t → a ≠ b →
      ∃ c ∈ t, c ≠ a ∧ c ≠ b := by
    intro t a b ht ha hb hab
    obtain ⟨c, hc, hn⟩ := exists_mem_notMem_of_card_lt_card (s := {a, b}) (t := t)
      (by rw [card_pair hab, LooseFull.base_card ht]; norm_num)
    simp only [mem_insert, mem_singleton, not_or] at hn
    exact ⟨c, hc, hn⟩
  obtain ⟨f, fF, fz, fw⟩ := third hF zF wF zw
  obtain ⟨k, kH, kg, kw⟩ := third hH gH wH gw
  have fT : f ∈ T := two_mem cT zw (BT z zB) wT (adj hF fF zF fz) (adj hF fF wF fw)
  have kT : k ∈ T := two_mem cT gw gT wT (adj hH kH gH kg) (adj hH kH wH kw)
  have fB : f ∉ B := fun h => BF (eq hB hF fz h zB fF zF)
  have fg : f ≠ g := fun e => gF (e ▸ fF)
  have fH : f ∉ H := fun h => FH (eq hF hH fw fF wF h wH)
  have kB : k ∉ B := by
    intro h
    by_cases kz : k = z
    · exact zH (kz ▸ kH)
    · have : w ∈ B := LooseFull.mem_of_two hT hB h zB kz (adj hH kH wH kw) (adj hF zF wF zw)
      exact wB this
  have sub : insert k (insert f (insert w (insert g B))) ⊆ T := by
    intro u hu
    simp only [mem_insert] at hu
    rcases hu with rfl | rfl | rfl | rfl | hu
    · exact kT
    · exact fT
    · exact wT
    · exact gT
    · exact BT u hu
  refine le_trans ?_ (card_le_card sub)
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem gB, LooseFull.base_card hB]
  · rw [mem_insert, not_or]; exact ⟨gw.symm, wB⟩
  · simp only [mem_insert, not_or]; exact ⟨fw, fg, fB⟩
  · simp only [mem_insert, not_or]; exact ⟨fun e => fH (e ▸ kH), kw, kg, kB⟩

/-- **§6: some base contains two different rays that are each in two bases.** -/
theorem path_exists (T12 : Twelve056x) (T10 : Ten056ay) (O : Ordinary066k) (h : OneCut.RayCritical x)
    (hn : Fintype.card V = 29 ∨ Fintype.card V = 30) :
    ∃ F ∈ bases (orthGraph x), ∃ z ∈ F, ∃ w ∈ F, z ≠ w ∧ 2 ≤ mul (orthGraph x) z ∧ 2 ≤ mul (orthGraph x) w := by
  by_contra hno
  push Not at hno
  have h12 := T12 V x h.ks (by omega)
  have h10 := T10 V x h.ks (by omega)
  have m1 : ∀ v, 1 ≤ mul (orthGraph x) v := fun v => by
    have := @rich_of V _ x ⟨v⟩ h
    obtain ⟨a, b, h1, h2, h3⟩ := this.in_triangle v
    rw [LooseFull.mul_eq]
    exact card_pos.2 ⟨{v, a, b}, mem_filter.2 ⟨SimpleGraph.mem_cliqueFinset_iff.2
      (SimpleGraph.is3Clique_iff.2 ⟨v, a, b, h1, h2, h3, rfl⟩), mem_insert_self _ _⟩⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (bases (orthGraph x)).card := ⟨_, rfl⟩
  have e1 := LooseFull.sum_mul (G := orthGraph x) fun _ => 1
  simp only [mul_one] at e1
  rw [sum_congr rfl fun t ht => (card_eq_sum_ones t).symm.trans (LooseFull.base_card ht), sum_const, smul_eq_mul, ← hT] at e1
  have e2 := LooseFull.sum_mul (G := orthGraph x) fun v => if 2 ≤ mul (orthGraph x) v then 1 else 0
  have s1 : ∀ t ∈ bases (orthGraph x), (∑ v ∈ t, if 2 ≤ mul (orthGraph x) v then 1 else 0) ≤ 1 := by
    intro t ht
    rw [← card_filter, card_le_one]
    intro a ha b hb
    rw [mem_filter] at ha hb
    by_contra hne
    exact absurd hb.2 (not_le.2 (hno t ht a ha.1 b hb.1 hne ha.2))
  have e3 := sum_le_sum s1
  rw [← e2, sum_const, smul_eq_mul, mul_one, ← hT] at e3
  let q := (univ.filter fun v => 2 ≤ mul (orthGraph x) v).card
  have e4 : ∑ v, mul (orthGraph x) v + q = ∑ v, mul (orthGraph x) v * (if 2 ≤ mul (orthGraph x) v then 1 else 0) +
      Fintype.card V := by
    have : ∀ v, mul (orthGraph x) v + (if 2 ≤ mul (orthGraph x) v then 1 else 0) =
        mul (orthGraph x) v * (if 2 ≤ mul (orthGraph x) v then 1 else 0) + 1 := fun v => by
      have := m1 v; split_ifs <;> omega
    have := sum_congr rfl fun v (_ : v ∈ univ) => this v
    rw [sum_add_distrib, sum_add_distrib, ← card_filter, ← card_eq_sum_ones, card_univ] at this
    exact this
  have e5 : ∑ v, mul (orthGraph x) v * (if 2 ≤ mul (orthGraph x) v then 1 else 0) ≤ q * (T - 10) := by
    rw [← smul_eq_mul, ← sum_const, sum_filter]
    refine sum_le_sum fun v _ => ?_
    have := h10 v
    split_ifs <;> omega
  rw [← hT] at h12
  have hT15 : T ≤ 15 := by omega
  have : T = 12 ∧ Fintype.card V = 30 ∧ T ≤ ∑ v, mul (orthGraph x) v * (if 2 ≤ mul (orthGraph x) v then 1 else 0) := by
    clear_value q; clear e2 s1 h10
    interval_cases T <;> omega
  obtain ⟨t12, hn30, eq⟩ := this
  -- every base has a ray that is in two bases: a colouring
  have one : ∀ t ∈ bases (orthGraph x), ∃ v ∈ t, 2 ≤ mul (orthGraph x) v := by
    intro t ht
    by_contra hc
    push Not at hc
    have : ∑ t ∈ bases (orthGraph x), (∑ v ∈ t, if 2 ≤ mul (orthGraph x) v then 1 else 0) <
        ∑ t ∈ bases (orthGraph x), 1 := sum_lt_sum s1 ⟨t, ht, by
      rw [sum_eq_zero fun v hv => if_neg (not_le.2 (hc v hv))]; norm_num⟩
    rw [← e2, sum_const, smul_eq_mul, mul_one, ← hT] at this
    omega
  obtain ⟨t, ht, hc⟩ := (critical_of h).uncol {v | 2 ≤ mul (orthGraph x) v} fun v hv w hw a => by
    have v2 := h10 v; have w2 := h10 w
    rw [← hT, t12] at v2 w2
    rw [Set.mem_ofPred_eq] at hv hw
    obtain ⟨s, hs, vs, ws⟩ := O V x h.ks (by omega) (by omega) v w (by omega) (by omega) a
    exact absurd hw (not_le.2 (hno s hs v vs w ws a.ne hv))
  obtain ⟨v, hv, h2⟩ := one t ht
  exact hc v hv h2

/-- **034g, the KS consequence**: a base and two more rays. -/
theorem twoMoreRays (M : Values104f) (T12 : Twelve056x) (T10 : Ten056ay) (O : Ordinary066k) (I : Fifteen047f) :
    TwoMoreRays := by
  intro V _ x h
  obtain ⟨F, hF, z, zF, w, wF, zw, hz, hw⟩ := path_exists T12 T10 O h.critical (h.dense.imp And.left And.left)
  have other : ∀ v ∈ F, 2 ≤ mul (orthGraph x) v → ∃ B ∈ bases (orthGraph x), v ∈ B ∧ B ≠ F := by
    intro v _ h2
    rw [LooseFull.mul_eq] at h2
    obtain ⟨B, hB, hne⟩ := exists_mem_ne (by omega : 1 < ((bases (orthGraph x)).filter fun t => v ∈ t).card) F
    exact ⟨B, (mem_filter.1 hB).1, (mem_filter.1 hB).2, hne⟩
  obtain ⟨B, hB, zB, BF⟩ := other z zF hz
  obtain ⟨H, hH, wH, HF⟩ := other w wF hw
  obtain ⟨g, gH, gw⟩ := exists_mem_ne (by rw [LooseFull.base_card hH]; norm_num : 1 < H.card) w
  obtain ⟨g1, v, v1, v2⟩ := anyEndBase M I V x h B hB F hF H hH BF HF.symm z w zw zB zF wF wH g gH gw
  exact ⟨B, hB, g, v, g1, v1, v2⟩

/-- One more ray adds at least three, unless everything is known. -/
theorem more (h : OneCut.RayCritical x) (A : Finset V) (hA : A.Nonempty) :
    ∃ v, Fills x (insert v A) ∨
      (cl (orthGraph x) (A : Set V)).card + 3 ≤ (cl (orthGraph x) ((insert v A : Finset V) : Set V)).card := by
  obtain ⟨a, ha⟩ := hA
  by_cases hp : cl (orthGraph x) (A : Set V) = univ
  · exact ⟨a, Or.inl (by rw [insert_eq_of_mem ha]; exact fills_of hp)⟩
  · obtain ⟨v, -, hv⟩ := one_start (@rich_of V _ x ⟨a⟩ h) (closed_cl (A : Set V)) ⟨a, mem_cl.2 (.known ha)⟩ hp
    exact ⟨v, Or.inr (hv.trans (card_le_card (cl_insert_cl A v)))⟩

theorem fills_more {A : Finset V} (h : Fills x A) (v : V) : Fills x (insert v A) := fun w =>
  Built.mono (fun z hz => .known (by rw [coe_insert]; exact Or.inr hz)) (h w)

theorem last_any {U : ℕ → ℕ} {n m s0 h : ℕ} (D : Dense (orthGraph x) U n m) (R : RowOK U n m s0 h) (A : Finset V)
    (h0 : s0 ≤ (cl (orthGraph x) (A : Set V)).card) (hA : A.Nonempty) : ∃ v, Fills x (insert v A) := by
  obtain ⟨a, ha⟩ := hA
  have key : ∀ v, cl (orthGraph x) (insert v (cl (orthGraph x) (A : Set V)) : Set V) = univ → Fills x (insert v A) :=
    fun v hv => fills_of (eq_univ_of_forall fun w => cl_insert_cl A v (hv ▸ mem_univ w))
  rcases start D R (closed_cl (A : Set V)) h0 with ⟨v, -, hv⟩ | hall
  · exact ⟨v, key v hv⟩
  · by_cases hp : cl (orthGraph x) (A : Set V) = univ
    · exact ⟨a, by rw [insert_eq_of_mem ha]; exact fills_of hp⟩
    · obtain ⟨v, hv⟩ : ∃ v, v ∉ cl (orthGraph x) (A : Set V) := by
        by_contra hc; push Not at hc; exact hp (eq_univ_of_forall hc)
      exact ⟨v, key v (hall v hv)⟩

theorem base_cl {B : Finset V} (hB : B ∈ bases (orthGraph x)) : 3 ≤ (cl (orthGraph x) (B : Set V)).card ∧ B.Nonempty := by
  have h3 := LooseFull.base_card hB
  exact ⟨h3 ▸ card_le_card fun v hv => mem_cl.2 (.known hv), card_pos.1 (by omega)⟩

/-- **034g: three more rays for every base**; only the values of 104f are used. -/
theorem threeMoreRays (M : Values104f) : ThreeMoreRays := by
  intro V _ x h B hB
  obtain ⟨n, m, R, D⟩ := dense_ks M h
  obtain ⟨b3, ne⟩ := base_cl hB
  obtain ⟨a, ha | ha⟩ := more h.critical B ne
  · exact ⟨a, a, a, fills_more (fills_more ha a) a⟩
  obtain ⟨b, hb | hb⟩ := more h.critical (insert a B) (insert_nonempty _ _)
  · exact ⟨a, b, b, fills_more hb b⟩
  obtain ⟨c, hc⟩ := last_any D R (insert b (insert a B)) (by omega) (insert_nonempty _ _)
  exact ⟨a, b, c, hc⟩

/-- **034g: two more rays for every base at 75 right angles on 30 rays**; only the values of 104f are used. -/
theorem twoFromEvery (M : Values104f) : TwoFromEvery := by
  intro V _ x h hn hm B hB
  have D := dense (rays_of h) (dense_bound M (rays_of h)) hn (three_of h) hm
  obtain ⟨b3, ne⟩ := base_cl hB
  obtain ⟨a, ha | ha⟩ := more h B ne
  · exact ⟨a, a, fills_more ha a⟩
  obtain ⟨b, hb⟩ := last_any D dense3 (insert a B) (by omega) (insert_nonempty _ _)
  exact ⟨a, b, hb⟩

end DenseStarts
