import HoleLimits.Cost
import SeventyTwo.Main

/-!
# Two holes: the averages, and what they say about Kochen-Specker systems
-/

open MeasureTheory Finset TriangleRules FrameCover SeventyTwo
open scoped InnerProductSpace ENNReal
open Classical
namespace HoleLimits

variable {U : ℝ → ℝ}

theorem meas_Er {V : Type} [Fintype V] (x : V → E) (v : V) : MeasurableSet (Er x v) := by
  have : Er x v = ⋃ w, ⋃ (_ : (orthGraph x).Adj v w), {e | Beats (coo e (x w)) (coo e (x v))} := by
    ext e; simp [Er]
  rw [this]
  refine MeasurableSet.iUnion fun w => MeasurableSet.iUnion fun _ => ?_
  have hm : Measurable fun e : Fin 3 → E => (coo e (x w), coo e (x v)) := by
    unfold coo; fun_prop
  exact hm meas_beats

/-- **The surviving labelling is proper**, in every frame (ties included). -/
theorem proper {V : Type} [Fintype V] (x : V → E) (e : Fin 3 → E) :
    Holes x (univ.filter fun v => e ∈ Er x v) := by
  choose lab hlab using fun v => ex_mx (coo e (x v))
  refine ⟨lab, fun v w hv hw hvw he => ?_⟩
  have hv' : ¬e ∈ Er x v := fun h => hv (mem_filter.2 ⟨mem_univ _, h⟩)
  have hw' : ¬e ∈ Er x w := fun h => hw (mem_filter.2 ⟨mem_univ _, h⟩)
  have h1 := (hlab v).symm
  have h2 := (hlab w).symm
  rw [← he] at h2
  rcases le_total (nn (coo e (x w)) * mx (coo e (x v))) (nn (coo e (x v)) * mx (coo e (x w))) with h | h
  · exact hv' ⟨w, hvw, ⟨_, h1, h2⟩, h⟩
  · exact hw' ⟨v, hvw.symm, ⟨_, h2, h1⟩, h⟩

/-- Number of rays of degree five outside the bases. -/
noncomputable def exc {V : Type} [Fintype V] (x : V → E) : ℕ :=
  (univ.filter fun v => deg x v = 5 ∧ ¬Covered x v).card

/-- **062e (1)**, times `10¹²`: the bound for the mean number of holes, for `n` rays, `m` right
angles and `u` rays of degree five outside the bases. -/
noncomputable def meanBound (n m u : ℕ) : ℝ :=
  2 * n * ka + (2 * m - 4 * n) * (kb - ka) + u * (kc - ka - kb)

theorem mean_le {V : Type} [Fintype V] {x : V → E} (T : LossTable U) (hx : Rays x)
    {μ : Measure (Fin 3 → E)} (hμ : Uniform μ) : ∑ v, μ (Er x v) ≤
      ENNReal.ofReal (meanBound (Fintype.card V) (angles x) (exc x)) := by
  have hc : ∀ v, 0 ≤ cost (deg x v) (deg x v = 5 ∧ ¬Covered x v) := by
    intro v
    unfold cost
    have h0 : (0 : ℝ) ≤ deg x v := by positivity
    unfold ka kb kc
    split_ifs <;> linarith
  refine (sum_le_sum fun v _ => cost_le hμ T hx v).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun v _ => hc v]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have hs : (∑ v, (deg x v : ℝ)) = 2 * angles x := by exact_mod_cast sum_deg
  have he : ∑ v, (if deg x v = 5 ∧ ¬Covered x v then kc - ka - kb else 0) = exc x * (kc - ka - kb) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, exc]
  have h1 : ∑ v, cost (deg x v) (deg x v = 5 ∧ ¬Covered x v) =
      (kb - ka) * ∑ v, (deg x v : ℝ) + Fintype.card V * (6 * ka - 4 * kb) +
        ∑ v, (if deg x v = 5 ∧ ¬Covered x v then kc - ka - kb else 0) := by
    rw [mul_sum, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    unfold cost; ring
  rw [h1, hs, he, meanBound]; ring

/-- **A mean below three gives a labelling with at most two holes.** -/
theorem of_mean {V : Type} [Fintype V] {x : V → E} (T : LossTable U) (hx : Rays x)
    (h : meanBound (Fintype.card V) (angles x) (exc x) < 3) : HolesSuffice x 2 := by
  obtain ⟨μ, hμ⟩ := exists_uniform
  have := hμ.prob
  have hm := mean_le T hx hμ
  by_contra hno
  have hall : ∀ e : Fin 3 → E, 3 ≤ (univ.filter fun v => e ∈ Er x v).card := by
    intro e; by_contra hlt
    exact hno ⟨_, by omega, proper x e⟩
  have h3 : (3 : ℝ≥0∞) ≤ ∑ v, μ (Er x v) := by
    have e1 : ∑ v, μ (Er x v) = ∫⁻ e, ∑ v, (Er x v).indicator 1 e ∂μ := by
      rw [lintegral_finsetSum _ fun v _ => measurable_one.indicator (meas_Er x v)]
      exact sum_congr rfl fun v _ => (lintegral_indicator_one (meas_Er x v)).symm
    rw [e1]
    have e2 : (3 : ℝ≥0∞) = ∫⁻ _, 3 ∂μ := by simp
    rw [e2]
    refine lintegral_mono fun e => ?_
    have : ∑ v, (Er x v).indicator (1 : (Fin 3 → E) → ℝ≥0∞) e =
        ((univ.filter fun v => e ∈ Er x v).card : ℝ≥0∞) := by
      rw [card_filter]; push_cast
      exact sum_congr rfl fun v _ => by simp [Set.indicator]
    have h3 : ((3 : ℕ) : ℝ≥0∞) ≤ ((univ.filter fun v => e ∈ Er x v).card : ℝ≥0∞) := Nat.cast_le.2 (hall e)
    rw [this]; simpa using h3
  have h4 : ENNReal.ofReal (meanBound (Fintype.card V) (angles x) (exc x)) < ENNReal.ofReal 3 :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 h
  have h5 : ENNReal.ofReal 3 = 3 := by norm_num
  rw [h5] at h4
  exact absurd (h3.trans hm) (not_le.2 h4)

theorem part1 (T : LossTable U) : Part1 := by
  intro V _ x hx hn hc
  refine of_mean T hx ?_
  have hm : angles x ≤ 72 := table.2.2.2.1 V x hx hn
  have hu : exc x ≤ 9 := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset V)) (Covered x)
    have h2 : exc x ≤ (univ.filter fun v => ¬Covered x v).card :=
      card_le_card fun v => by simp only [mem_filter, mem_univ, true_and]; exact And.right
    rw [card_univ, hn] at h1; omega
  rw [hn]; unfold meanBound ka kb kc
  have hm' : (angles x : ℝ) ≤ 72 := by exact_mod_cast hm
  have hu' : (exc x : ℝ) ≤ 9 := by exact_mod_cast hu
  push_cast; linarith

/-- **The table of 062e §2**: with `m` right angles on 29 rays two holes suffice if at most so many
rays outside the bases have degree five (the text counts only the exceptional ones among them). -/
theorem table29 (T : LossTable U) {V : Type} [Fintype V] {x : V → E} (hx : Rays x)
    (hn : Fintype.card V = 29) (h : exc x ≤ 9 ∨ angles x ≤ 71 ∧ exc x ≤ 15 ∨
      angles x ≤ 70 ∧ exc x ≤ 21 ∨ angles x ≤ 69) : HolesSuffice x 2 := by
  refine of_mean T hx ?_
  have hm : angles x ≤ 72 := table.2.2.2.1 V x hx hn
  have hu : exc x ≤ 29 := hn ▸ card_le_univ _
  have hd : 5 * exc x ≤ 2 * angles x := by
    rw [← sum_deg, exc, mul_comm, ← smul_eq_mul, ← sum_const]
    calc _ = ∑ v ∈ univ.filter (fun v => deg x v = 5 ∧ ¬Covered x v), deg x v :=
          sum_congr rfl fun v hv => (mem_filter.1 hv).2.1.symm
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have key : (angles x ≤ 72 ∧ exc x ≤ 9) ∨ (angles x ≤ 71 ∧ exc x ≤ 15) ∨
      (angles x ≤ 70 ∧ exc x ≤ 21) ∨ (angles x ≤ 69 ∧ exc x ≤ 27) ∨
      (angles x ≤ 68 ∧ exc x ≤ 29) := by omega
  rw [hn]; unfold meanBound ka kb kc
  rcases key with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
    (have a' := (Nat.cast_le (α := ℝ)).2 a
     have b' := (Nat.cast_le (α := ℝ)).2 b
     push_cast at a' b' ⊢; linarith)

/-- The mean itself when all 29 rays are in bases. -/
theorem mean_29 : meanBound 29 72 0 ≤ 2.977022 := by unfold meanBound ka kb kc; norm_num

theorem through28 (T : LossTable U) : Through28 := by
  intro V _ x hx hn
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
  · have := Fintype.card_eq_zero_iff.1 h0
    exact ⟨∅, by simp, fun _ => 0, fun v => isEmptyElim v⟩
  refine of_mean T hx ?_
  have hb := bound_pos V x hx h0
  have hu : exc x ≤ Fintype.card V := card_le_univ _
  generalize Fintype.card V = n at *
  have hb' : (328 * angles x : ℝ) ≤ 11 * (n : ℝ) ^ 2 + 513 * n - 210 := by exact_mod_cast hb
  have hu' : (exc x : ℝ) ≤ n := by exact_mod_cast hu
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
  have h2 : (n : ℝ) ≤ 28 := by exact_mod_cast hn
  unfold meanBound ka kb kc
  nlinarith

theorem part3 (T : LossTable U) : Part3 := by
  intro V _ x hx hn hc hm
  refine of_mean T hx ?_
  have hu : exc x = 0 := by
    rw [exc, card_eq_zero, filter_eq_empty_iff]; exact fun v _ h => h.2 (hc v)
  rw [hn, hu]; unfold meanBound ka kb kc
  have hm' : (angles x : ℝ) ≤ 68 := by exact_mod_cast hm
  push_cast; linarith

/-- Leaving out `z` takes away exactly its right angles. -/
theorem angles_drop {V : Type} [Fintype V] (x : V → E) (z : V) :
    angles (fun w : ({z}ᶜ : Set V) => x w) + deg x z = angles x := by
  have h1 := (orthGraph x).card_edgeFinset_induce_compl_singleton z
  rw [SimpleGraph.card_edgeFinset_deleteIncidenceSet] at h1
  have h2 : orthGraph (fun w : ({z}ᶜ : Set V) => x w) = (orthGraph x).induce {z}ᶜ := by
    ext a b; simp [orthGraph, Subtype.ext_iff]
  have h3 : angles (fun w : ({z}ᶜ : Set V) => x w) = ((orthGraph x).induce {z}ᶜ).edgeFinset.card := by
    unfold angles; congr!
  have h4 : ((orthGraph x).induce {z}ᶜ).edgeFinset.card =
      (orthGraph x).edgeFinset.card - (orthGraph x).degree z := by convert h1
  have h5 : (orthGraph x).degree z ≤ (orthGraph x).edgeFinset.card := by
    rw [← SimpleGraph.card_incidenceFinset_eq_degree]
    exact card_le_card (SimpleGraph.incidenceFinset_subset _ _)
  rw [h3, h4, deg, angles]; omega

theorem part2 (T : LossTable U) : Part2 := by
  intro V _ x hx hn hc z
  let y : ({z}ᶜ : Set V) → E := fun w => x w
  have hy : Rays y := ⟨fun w => hx.ne_zero w, fun a b hab => hx.not_parallel a b fun e => hab (Subtype.ext e)⟩
  have hny : Fintype.card ({z}ᶜ : Set V) = 29 := by rw [Fintype.card_compl_set, hn]; simp
  have h1 : angles y ≤ 72 := table.2.2.2.1 _ y hy hny
  have h2 : angles x ≤ 76 := table.2.2.2.2.1 V x hx hn
  have h3 : angles y + deg x z = angles x := angles_drop x z
  have h4 : exc y ≤ deg x z := by
    rw [exc, deg, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_le_card_of_injOn (fun v => (v : V)) ?_ Subtype.val_injective.injOn
    intro v hv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv
    rw [mem_coe, SimpleGraph.mem_neighborFinset]
    by_contra hno
    obtain ⟨w, u, vw, vu, wu⟩ := hc v
    have hw : w ≠ z := by rintro rfl; exact hno vw.symm
    have hu : u ≠ z := by rintro rfl; exact hno vu.symm
    refine hv.2 ⟨⟨w, hw⟩, ⟨u, hu⟩, ⟨fun e => vw.1 (congrArg Subtype.val e), vw.2⟩,
      ⟨fun e => vu.1 (congrArg Subtype.val e), vu.2⟩, ⟨fun e => wu.1 (congrArg Subtype.val e), wu.2⟩⟩
  have key : HolesSuffice y 2 := by
    refine of_mean T hy ?_
    have a1 : (angles y : ℝ) ≤ 72 := by exact_mod_cast h1
    have a2 : (angles y : ℝ) + deg x z ≤ 76 := by exact_mod_cast h3.le.trans h2
    have a3 : (exc y : ℝ) ≤ deg x z := by exact_mod_cast h4
    rw [hny]; unfold meanBound ka kb kc
    push_cast; linarith
  exact key

/-- Fewer rays need no more holes. -/
theorem HolesSuffice.comp {V W : Type} {x : V → E} {k : ℕ} (h : HolesSuffice x k) (j : W → V)
    (hj : Function.Injective j) : HolesSuffice (fun w => x (j w)) k := by
  obtain ⟨H, h1, c, hc⟩ := h
  refine ⟨H.preimage j hj.injOn, (card_le_card_of_injOn j (fun w hw => by simpa using hw)
    hj.injOn).trans h1, fun w => c (j w), fun v w hv hw hvw => ?_⟩
  exact hc _ _ (by simpa using hv) (by simpa using hw) ⟨fun e => hvw.1 (hj e), hvw.2⟩

/-- **062e, part 2, second wording**: every proper subset of 30 covered rays needs at most two
holes. -/
theorem proper_subsets (T : LossTable U) {V : Type} [Fintype V] {x : V → E} (hx : Rays x)
    (hn : Fintype.card V = 30) (hc : ∀ v, Covered x v) (S : Set V) (hS : S ≠ Set.univ) :
    HolesSuffice (fun v : S => x v) 2 := by
  obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem S).1 hS
  exact (part2 T V x hx hn hc z).comp (fun v : S => (⟨v, fun e => hz (e ▸ v.2)⟩ : {v : V // v ≠ z}))
    fun a b h => Subtype.ext (congrArg (fun v : {v : V // v ≠ z} => (v : V)) h)

/-! ### Kochen-Specker systems -/

/-- The number of bases through `v`. -/
noncomputable def mult {V : Type} [Fintype V] (x : V → E) (v : V) : ℕ :=
  (((orthGraph x).cliqueFinset 3).filter fun t => v ∈ t).card

/-- **Every label class misses a base**: in a system without colouring the numbers of bases
through the holes sum to at least three. -/
theorem weight_three {V : Type} [Fintype V] {x : V → E} (hK : IsKS x) {H : Finset V}
    (hH : Holes x H) : 3 ≤ ∑ v ∈ H, mult x v := by
  obtain ⟨c, hc⟩ := hH
  set 𝓣 := (orthGraph x).cliqueFinset 3 with h𝓣
  have h1 : ∀ i : Fin 3, ∃ t ∈ 𝓣, ∀ v ∈ t, v ∉ H → c v ≠ i := by
    intro i
    obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, a, b, d⟩ := hK.uncolourable {v | v ∉ H ∧ c v = i}
      (fun v hv w hw hne h0 => hc v w hv.1 hw.1 ⟨hne, h0⟩ (hv.2.trans hw.2.symm))
    refine ⟨{u, v, w}, ?_, ?_⟩
    · rw [h𝓣, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
      exact ⟨⟨uv, o1⟩, ⟨uw, o2⟩, ⟨vw, o3⟩⟩
    · intro y hy hyH he
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact a ⟨hyH, he⟩
      · exact b ⟨hyH, he⟩
      · exact d ⟨hyH, he⟩
  have h2 : ∀ t ∈ 𝓣, ((univ : Finset (Fin 3)).filter fun i => ∀ v ∈ t, v ∉ H → c v ≠ i).card ≤
      (H.filter fun v => v ∈ t).card := by
    intro t ht
    rw [h𝓣, SimpleGraph.mem_cliqueFinset_iff] at ht
    have inj : Set.InjOn c (t.filter fun v => v ∉ H) := by
      intro v hv w hw he
      rw [mem_coe, mem_filter] at hv hw
      by_contra hne
      exact hc v w hv.2 hw.2 (ht.1 hv.1 hw.1 hne) he
    have e1 : ((univ : Finset (Fin 3)).filter fun i => ∀ v ∈ t, v ∉ H → c v ≠ i) ⊆
        univ \ (t.filter fun v => v ∉ H).image c := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      simp only [mem_sdiff, mem_univ, true_and, mem_image, mem_filter, not_exists, not_and]
      exact fun v hv => hi v hv.1 hv.2
    have e2 := card_le_card e1
    rw [card_sdiff_of_subset (subset_univ _), card_image_of_injOn inj, card_univ, Fintype.card_fin] at e2
    have e3 := card_filter_add_card_filter_not (s := t) fun v => v ∈ H
    have e4 : (t.filter fun v => v ∈ H) = H.filter fun v => v ∈ t := by ext; simp [and_comm]
    rw [ht.2, e4] at e3; omega
  have h3 : 3 ≤ ∑ t ∈ 𝓣, ((univ : Finset (Fin 3)).filter fun i => ∀ v ∈ t, v ∉ H → c v ≠ i).card := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := 𝓣) (t := (univ : Finset (Fin 3)))
      (fun t i => ∀ v ∈ t, v ∉ H → c v ≠ i)
    unfold bipartiteAbove bipartiteBelow at this
    rw [this]
    have : ∑ _i : Fin 3, 1 ≤ ∑ i : Fin 3, (𝓣.filter fun t => ∀ v ∈ t, v ∉ H → c v ≠ i).card := by
      refine sum_le_sum fun i _ => ?_
      obtain ⟨t, ht, h⟩ := h1 i
      exact card_pos.2 ⟨t, mem_filter.2 ⟨ht, h⟩⟩
    simpa using this
  refine h3.trans ((sum_le_sum h2).trans (le_of_eq ?_))
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := H) (t := 𝓣) (fun v t => v ∈ t)
  exact this.symm

/-- **062d, the consequence for KS systems**: at most 29 rays, each in a base. -/
theorem ks (T : LossTable U) {V : Type} [Fintype V] {x : V → E} (hK : IsKS x)
    (hn : Fintype.card V ≤ 29) (hc : ∀ v, Covered x v) :
    ∃ H : Finset V, H.card ≤ 2 ∧ Holes x H ∧ 3 ≤ ∑ v ∈ H, mult x v := by
  have hx : Rays x := ⟨hK.ne_zero, hK.not_parallel⟩
  have : HolesSuffice x 2 := by
    rcases Nat.lt_or_ge (Fintype.card V) 29 with h | h
    · exact through28 T V x hx (by omega)
    · refine part1 T V x hx (by omega) ?_
      rw [filter_true_of_mem fun v _ => hc v, card_univ]; omega
  obtain ⟨H, h1, h2⟩ := this
  exact ⟨H, h1, h2, weight_three hK h2⟩

/-- **The flat case**: if no ray is in three bases there are exactly two holes, and at least one
of them is in two bases. -/
theorem ks_flat (T : LossTable U) {V : Type} [Fintype V] {x : V → E} (hK : IsKS x)
    (hn : Fintype.card V ≤ 29) (hc : ∀ v, Covered x v) (hr : ∀ v, mult x v ≤ 2) :
    ∃ a b : V, a ≠ b ∧ mult x a = 2 ∧ Holes x {a, b} := by
  obtain ⟨H, h1, h2, h3⟩ := ks T hK hn hc
  have h4 : H.card = 2 := by
    have : ∑ v ∈ H, mult x v ≤ ∑ _v ∈ H, 2 := sum_le_sum fun v _ => hr v
    rw [sum_const, smul_eq_mul] at this; omega
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h4
  rw [sum_pair hab] at h3
  have ha := hr a; have hb := hr b
  rcases (by omega : mult x a = 2 ∨ mult x b = 2) with h | h
  · exact ⟨a, b, hab, h, h2⟩
  · exact ⟨b, a, hab.symm, h, by rw [pair_comm]; exact h2⟩

/-! ### Restoring (062d §3) -/

/-- **All restorations work at the same time.**  `conf`: in conflict (perpendicular, same
tentative label); `s`: the score.  `x` is erased if a conflict has a smaller score; it is restored
if it has just one conflict `y` and `y` is erased.  No two rays that are kept or restored are in
conflict, and the one conflict of a restored ray is not restored. -/
theorem restore {V : Type*} (conf : V → V → Prop) (hs : ∀ x y, conf x y → conf y x) (s : V → ℝ)
    (er res : V → Prop) (her : ∀ x, er x ↔ ∃ y, conf x y ∧ s y < s x)
    (hres : ∀ x, res x ↔ er x ∧ ∃ y, (∀ z, conf x z ↔ z = y) ∧ er y)
    (tie : ∀ x y, conf x y → s x ≠ s y) :
    (∀ x y, res x → conf x y → er y ∧ ¬res y) ∧
    ∀ x y, (¬er x ∨ res x) → (¬er y ∨ res y) → ¬conf x y := by
  have h1 : ∀ x y, res x → conf x y → er y ∧ ¬res y := by
    intro x y hx hxy
    obtain ⟨ex, y', hy', ey⟩ := (hres x).1 hx
    obtain rfl := (hy' y).1 hxy
    refine ⟨ey, fun hy => ?_⟩
    obtain ⟨-, x', hx', -⟩ := (hres y).1 hy
    obtain ⟨z, hz, lz⟩ := (her x).1 ex
    obtain rfl := (hy' z).1 hz
    obtain ⟨z', hz', lz'⟩ := (her z).1 ey
    have e1 := (hx' z').1 hz'
    have e2 := (hx' x).1 (hs _ _ hxy)
    rw [e1, ← e2] at lz'; linarith
  refine ⟨h1, fun x y hx hy hxy => ?_⟩
  rcases hx with hx | hx
  · rcases hy with hy | hy
    · rcases lt_or_gt_of_ne (tie x y hxy) with h | h
      · exact hy ((her y).2 ⟨x, hs _ _ hxy, h⟩)
      · exact hx ((her x).2 ⟨y, hxy, h⟩)
    · exact hx (h1 y x hy (hs _ _ hxy)).1
  · have := h1 x y hx hxy
    rcases hy with hy | hy
    · exact hy this.1
    · exact this.2 hy

end HoleLimits
