import VirtualContact.Bounds

/-!
# Two forced rays: the total of the losses, and the price of a terminal

`Lo G T x v` (from `FlatBudget`): `v` wins a listed base and loses to a blocker.  `forced_mass`: if every colouring of the list `T` contains `a`
and `b`, then the losses of all rays and, at `a` and `b`, the directions of winning without a loss while being farther than the other one,
have total measure at least `10⁷`.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace VirtualContact

open Classical TriangleRules
open PatternRule TakeOver FlatBudget
open NoFourfold (Covered Shared through)
open StarBases (un norm_un inner_un)
open Polygon (Frame)
open ReflectedRepairs (mass mass_mono mass_union mass_nonneg vv ex)
open HighMultiplicity (mult zz most)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

/-- `v` wins a listed base. -/
def Wn (T : Finset (Finset V)) (x : V → E) (v : V) : Set E := {p | ∃ t ∈ through T v, WinsAt x p t v}

/-- `v` wins a base, does not lose, and is not nearer than `w`. -/
def Fr (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (v w : V) : Set E := Rest (un (x v)) (un (x w)) (Wn T x v) (Lo G T x v)

lemma share_refl {a w : E} (ha : a ≠ 0) (hw : w = a ∨ ⟪a, w⟫_ℝ = 0) (p : E) : share (StarBases.refl (un a) p) w = share p w := by
  have hn := norm_un ha
  unfold share
  rcases hw with rfl | hw
  · have e : ∀ q : E, ⟪q, w⟫_ℝ = ‖w‖ * ⟪q, un w⟫_ℝ := fun q => by
      unfold un; rw [inner_smul_right]; have := norm_ne_zero_iff.2 ha; field_simp
    rw [e, e p, refl_a hn]; ring
  · rw [refl_b (by unfold un; rw [real_inner_smul_left, hw, mul_zero])]

omit [Fintype V] in
/-- The rays of a base through `v`. -/
lemma base_frame (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) {v : V} {t : Finset V} (ht : t ∈ through T v) :
    ∃ q r, G.Adj v q ∧ G.Adj v r ∧ Frame (un (x v)) (un (x q)) (un (x r)) ∧ (∀ p, WinsAt x p t v ↔ share p (x q) < share p (x v) ∧ share p (x r) < share p (x v)) ∧
      ∀ p, WinsAt x p t v ↔ p ∈ NoFourfold.Win (un (x v)) (un (x q)) (un (x r)) := by
  obtain ⟨h1, h2⟩ := cl hT t ht
  obtain ⟨q, r, a1, a2, a3, e⟩ := TakeOver.others h1 h2
  have k : ∀ p, WinsAt x p t v ↔ share p (x q) < share p (x v) ∧ share p (x r) < share p (x v) := fun p => by
    unfold WinsAt; rw [e]
    constructor
    · intro h; exact ⟨h q (by simp) a1.ne', h r (by simp) a2.ne'⟩
    · rintro ⟨h, h'⟩ w hw hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact h
      · exact h'
  refine ⟨q, r, a1, a2, ⟨norm_un (hx.ne_zero _), norm_un (hx.ne_zero _), norm_un (hx.ne_zero _), inner_un (hx.orth _ _ a1), inner_un (hx.orth _ _ a2),
    inner_un (hx.orth _ _ a3)⟩, k, fun p => ?_⟩
  rw [k, Polygon.share_un, Polygon.share_un, Polygon.share_un]; rfl

lemma measurable_WinsAt (t : Finset V) (v : V) : MeasurableSet {p | WinsAt x p t v} := by
  unfold WinsAt
  refine measurableSet_setOfPred.2 (Measurable.forall fun w => Measurable.forall fun _ => Measurable.forall fun _ => ReflectedRepairs.m_lt _ _)

/-- The events of a ray have the symmetries. -/
theorem ev (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (v : V) : Ev (un (x v)) (Wn T x v) (Lo G T x v) := by
  have hv := hx.ne_zero v
  have adj : ∀ {t}, t ∈ through T v → ∀ w ∈ t, w = v ∨ G.Adj v w := fun {t} ht w hw => by
    by_cases h : w = v
    · exact Or.inl h
    · exact Or.inr ((cl hT t ht).1.isClique (cl hT t ht).2 hw (Ne.symm h))
  have wr : ∀ {t}, t ∈ through T v → ∀ p, WinsAt x (StarBases.refl (un (x v)) p) t v ↔ WinsAt x p t v := fun {t} ht p => by
    unfold WinsAt
    refine forall_congr' fun w => forall_congr' fun hw => forall_congr' fun hne => ?_
    rw [share_refl hv (Or.inl rfl), share_refl hv (Or.inr (hx.orth _ _ ((adj ht w hw).resolve_left hne)))]
  refine ⟨fun p ⟨t, ht, h, _⟩ => ⟨t, ht, h⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : Wn T x v = ⋃ t ∈ through T v, {p | WinsAt x p t v} := by ext p; simp [Wn]
    rw [this]; exact Finset.measurableSet_biUnion _ fun t _ => measurable_WinsAt t v
  · have : Lo G T x v = ⋃ t ∈ through T v, ({p | WinsAt x p t v} ∩ ⋃ u ∈ Finset.univ.filter (Counts G T t v), {p | share p (x v) < share p (x u)}) := by
      ext p; simp only [Lo, mem_ofPred_eq, mem_iUnion, mem_inter_iff, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun t _ => (measurable_WinsAt t v).inter
      (Finset.measurableSet_biUnion _ fun u _ => measurableSet_setOfPred.2 (ReflectedRepairs.m_lt _ _))
  · rintro p ⟨t, ht, h⟩
    obtain ⟨q, r, -, -, fr, -, k⟩ := base_frame hx hT ht
    exact win_third fr ((k p).1 h)
  · rintro p ⟨t, ht, h, u, hu, hb⟩
    have := ReflectedRepairs.share_two_le hv (hx.ne_zero u) (hx.orth _ _ hu.1) p
    rw [← Polygon.share_un]; linarith
  · intro p; exact ⟨fun ⟨t, ht, h⟩ => ⟨t, ht, (wr ht p).1 h⟩, fun ⟨t, ht, h⟩ => ⟨t, ht, (wr ht p).2 h⟩⟩
  · intro p
    have ur : ∀ {t u}, Counts G T t v u → (share (StarBases.refl (un (x v)) p) (x v) < share (StarBases.refl (un (x v)) p) (x u) ↔
        share p (x v) < share p (x u)) := fun hu => by rw [share_refl hv (Or.inl rfl), share_refl hv (Or.inr (hx.orth _ _ hu.1))]
    exact ⟨fun ⟨t, ht, h, u, hu, hb⟩ => ⟨t, ht, (wr ht p).1 h, u, hu, (ur hu).1 hb⟩, fun ⟨t, ht, h, u, hu, hb⟩ => ⟨t, ht, (wr ht p).2 h, u, hu, (ur hu).2 hb⟩⟩
  · intro R Ra Rw p
    refine exists_congr fun t => and_congr_right fun ht => ?_
    obtain ⟨q, r, a1, a2, fr, -, k⟩ := base_frame hx hT ht
    rw [k, k]
    have sq : ∀ {b c : E}, Frame (un (x v)) b c → ⟪R p, c⟫_ℝ ^ 2 = ⟪p, b⟫_ℝ ^ 2 := fun {b c} f => by
      obtain ⟨w1, w2⟩ := Rw b f.ab
      have n1 := f.norm_sq (R p)
      have n2 := (Frame.norm_sq (a := un (x v)) (b := b) (c := R b) ⟨f.na, f.nb, by rw [LinearIsometryEquiv.norm_map]; exact f.nb, f.ab, w1, w2⟩ (R p))
      rw [R.inner_map_map] at n2; linarith
    have s1 := sq fr
    have s2 := sq (b := un (x r)) (c := un (x q)) ⟨fr.na, fr.nc, fr.nb, fr.ac, fr.ab, by rw [real_inner_comm]; exact fr.bc⟩
    have s3 : ⟪R p, un (x v)⟫_ℝ = ⟪p, un (x v)⟫_ℝ := by have := R.inner_map_map p (un (x v)); rwa [Ra] at this
    unfold NoFourfold.Win
    rw [mem_ofPred_eq, mem_ofPred_eq, s1, s2, s3]; exact and_comm

/-- **The total for two forced rays.** -/
theorem forced_mass (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) (hc : ∀ v, Covered T v) {a b : V}
    (hF : ThreeForced.ForcedSet G T {a, b}) :
    10 ^ 7 ≤ ∑ v, mass (Lo G T x v) + mass (Fr G T x a b) + mass (Fr G T x b a) := by
  have tie : ∀ᵐ p ∂dir, ∀ v u, G.Adj v u → share p (x v) ≠ share p (x u) := ReflectedRepairs.ties_ae hx
  have h : ∀ᵐ p ∂dir, p ∈ (⋃ v ∈ (Finset.univ : Finset V), Lo G T x v) ∪ Fr G T x a b ∪ Fr G T x b a := by
    filter_upwards [tie] with p hp
    by_cases hl : ∃ v, p ∈ Lo G T x v
    · obtain ⟨v, hv⟩ := hl
      exact Or.inl (Or.inl (by simpa using ⟨v, hv⟩))
    push Not at hl
    have := ThreeForced.selection_point_z (Q := {c | ({a, b} : Set V) ⊆ c}) ThreeForced.isUpper_sub (fun _ _ => 1) (ThreeForced.must_iff.2 hF)
      (fun t ht => ⟨Finset.card_pos.1 (by rw [(hT t ht).card_eq]; norm_num), (hT t ht).isClique⟩) hp (by simpa using hp)
    have win : ({a, b} : Set V) ⊆ {z | ∃ t ∈ T, SharedWinner.Wins x p t z} := by
      refine this.resolve_right ?_
      rintro ⟨v, ⟨t, ht, hvt, hw⟩, u, ⟨hadj, hb⟩, hlt⟩
      simp only [one_pow, one_mul] at hlt
      refine hl v ⟨t, mem_through.2 ⟨ht, hvt⟩, hw, u, ⟨hadj, fun hut => ?_, fun hpr => ?_⟩, hlt⟩
      · exact lt_asymm hlt (hw u hut hadj.ne')
      · rcases hb with hb | ⟨hv2, hu2⟩
        · obtain ⟨s, hs, hus⟩ := hc u
          exact hb ⟨s, hs, hpr s hs hus, hus⟩
        · obtain ⟨s, s', hs, hs', hne⟩ := Finset.one_lt_card_iff.1 hu2
          obtain ⟨hs, us⟩ := Finset.mem_filter.1 hs
          obtain ⟨hs', us'⟩ := Finset.mem_filter.1 hs'
          exact hne (hL.eq hs hs' hadj.ne' us (hpr s hs us) us' (hpr s' hs' us'))
    have wa : p ∈ Wn T x a := by
      obtain ⟨t, ht, h1, h2⟩ := win (Or.inl rfl); exact ⟨t, mem_through.2 ⟨ht, h1⟩, h2⟩
    have wb : p ∈ Wn T x b := by
      obtain ⟨t, ht, h1, h2⟩ := win (Or.inr rfl); exact ⟨t, mem_through.2 ⟨ht, h1⟩, h2⟩
    rcases le_total (⟪p, un (x a)⟫_ℝ ^ 2) (⟪p, un (x b)⟫_ℝ ^ 2) with h | h
    · exact Or.inl (Or.inr ⟨⟨wa, h⟩, hl a⟩)
    · exact Or.inr ⟨⟨wb, h⟩, hl b⟩
  have e : mass ((⋃ v ∈ (Finset.univ : Finset V), Lo G T x v) ∪ Fr G T x a b ∪ Fr G T x b a) = 10 ^ 7 := by
    unfold mass; rw [show dir.real ((⋃ v ∈ (Finset.univ : Finset V), Lo G T x v) ∪ Fr G T x a b ∪ Fr G T x b a) = 1 from
      (measureReal_congr (Filter.eventuallyEqSet_univ.2 h)).trans probReal_univ, mul_one]
  rw [← e]
  have u : mass (⋃ v ∈ (Finset.univ : Finset V), Lo G T x v) ≤ ∑ v, mass (Lo G T x v) := by
    unfold mass; rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le _ _) (by norm_num)
  have m1 := mass_union ((⋃ v ∈ (Finset.univ : Finset V), Lo G T x v) ∪ Fr G T x a b) (Fr G T x b a)
  have m2 := mass_union (⋃ v ∈ (Finset.univ : Finset V), Lo G T x v) (Fr G T x a b)
  linarith

variable {a b : V}

lemma cos_un (hx : TakeOver.Position G x) (h : TwoTerminals.absCos (x a) (x b) ≤ 1 / 3) : |⟪un (x a), un (x b)⟫_ℝ| ≤ 1 / 3 := by
  have e : |⟪un (x a), un (x b)⟫_ℝ| = TwoTerminals.absCos (x a) (x b) := by
    unfold TwoTerminals.absCos
    rw [← Real.sqrt_sq_eq_abs]
    congr 1
    unfold un ThreeSquares.cosSq
    rw [real_inner_smul_left, inner_smul_right]
    have := norm_ne_zero_iff.2 (hx.ne_zero a)
    have := norm_ne_zero_iff.2 (hx.ne_zero b)
    field_simp
  rw [e]; exact h

/-- **The price of a terminal in one base.** -/
theorem terminal_one (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) (h : TwoTerminals.absCos (x a) (x b) ≤ 1 / 3)
    (h1 : mult T a = 1) : mass (Lo G T x a) + mass (Fr G T x a b) ≤ 496650 + 26240 * ex G T a := by
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 h1
  have tv : t ∈ through T a := by rw [ht]; simp
  obtain ⟨q, r, -, -, fr, -, k⟩ := base_frame hx hT tv
  have e : Wn T x a = NoFourfold.Win (un (x a)) (un (x q)) (un (x r)) := by
    ext p; unfold Wn; rw [ht]; simp only [Finset.mem_singleton, exists_eq_left]; exact k p
  refine (charge_one (ev hx hT a) (norm_un (hx.ne_zero b)) (norm_un (hx.ne_zero a)) (cos_un hx h) (by rw [e]; exact low_one fr)
    (ReflectedRepairs.lo_private hx hT hL h1)).trans ?_
  change max ((vv (ex G T a) : ℝ) / 2 + 393601) 495002 ≤ _
  have m0 : (0:ℝ) ≤ ex G T a := Nat.cast_nonneg _
  refine max_le ?_ (by linarith)
  rcases Nat.lt_or_ge (ex G T a) 2 with h | h
  · interval_cases (ex G T a) <;> norm_num [vv]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
    rw [hm]; unfold vv; rw [min_eq_right (by omega), Nat.add_sub_cancel_left]; push_cast
    have : (0:ℝ) ≤ m := Nat.cast_nonneg _
    linarith

/-- **The price of a terminal in two bases without shared mates.** -/
theorem terminal_two (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) (h : TwoTerminals.absCos (x a) (x b) ≤ 1 / 3)
    (h1 : mult T a = 2) (hz : zz T a = 0) : mass (Lo G T x a) + mass (Fr G T x a b) ≤ 626650 + 78720 * ex G T a := by
  obtain ⟨s, t, hst, hr⟩ := Finset.card_eq_two.1 h1
  obtain ⟨q, r, -, -, fr, -, k⟩ := base_frame hx hT (show s ∈ through T a by rw [hr]; simp)
  obtain ⟨q', r', -, -, fr', -, k'⟩ := base_frame hx hT (show t ∈ through T a by rw [hr]; simp)
  have e : Wn T x a = NoFourfold.Win (un (x a)) (un (x q)) (un (x r)) ∪ NoFourfold.Win (un (x a)) (un (x q')) (un (x r')) := by
    ext p; unfold Wn; rw [hr]; simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
    exact or_congr (k p) (k' p)
  have mo : most T a = 0 := by
    unfold most; exact (Finset.sup_eq_bot_iff _ _).2 fun t ht => (Finset.sum_eq_zero_iff.1 hz) t ht
  have c := HighMultiplicity.lo_two hx hT hL h1
  rw [mo, hz] at c
  refine (charge_two (ev hx hT a) (norm_un (hx.ne_zero b)) (norm_un (hx.ne_zero a)) (cos_un hx h) (by rw [e]; exact low_two fr fr') c).trans ?_
  have m0 : (0:ℝ) ≤ ex G T a := Nat.cast_nonneg _
  unfold HighMultiplicity.costTwo
  rw [ite_eq_right (by norm_num)]
  simp only [add_zero, Nat.sub_zero, Nat.cast_zero]
  rcases Nat.lt_or_ge (ex G T a) 4 with h | h
  · rw [ite_eq_left h]
    interval_cases (ex G T a) <;> norm_num [ReflectedRepairs.uu]
  · rw [ite_eq_right (by omega)]
    have h4 : (4:ℝ) ≤ ex G T a := by exact_mod_cast h
    have := min_le_left (((ex G T a : ℕ) : ℝ) * 155524) (HighMultiplicity.circ 2 (ex G T a))
    refine max_le (by linarith) ((min_le_left _ _).trans (by linarith))

end VirtualContact
