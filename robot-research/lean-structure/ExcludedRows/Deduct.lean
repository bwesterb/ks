import BlockedCandidates.Second

/-!
# Cheaper centres (056t, section 1, "Raw winner deductions")

`q T v`: the number of bases of `v` with a private ray that has only one extra neighbour (a *deficit*).  `Deduct`: `D v` is at most `1 - q/2` times the difference between the price of `v`
and its raw cost.  `costs_deduct`: then all `D v` are saved besides the savings of the bases.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace ExcludedRows

open Classical TriangleRules ReflectedRepairs SinksCandidates BlockedCandidates
open NoFourfold (Covered Shared through)
open TakeOver PatternRule FlatBudget

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

/-- The number of bases of `v` with a deficit. -/
noncomputable def qq (G : SimpleGraph V) (T : Finset (Finset V)) (v : V) : ℕ := {t ∈ through T v | ones G T t ≠ 0}.card

def Deduct (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (a b : V → ℕ) (D : V → ℝ) : Prop :=
  ∀ v, Shared T v → D v ≤ (1 - qq G T v / 2) * (price (a v) (b v) (ex G T v) - mass (Lo G T x v))

/-- As `centre_ok`: what is left of the difference `U - P` between price and raw cost. -/
lemma centre_left (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) {b : Bool} {a : V} {s t : Finset V} (hst : s ≠ t) (h : through T a = {s, t})
    (hm : cm T s a + cm T t a ≤ 1 → 1 ≤ ex G T a) {r r' : ℝ} (h1 : Rew b G T x a s r) (h2 : Rew b G T x a t r')
    (z1 : ones G T s = 0 → r = 0) (z2 : ones G T t = 0 → r' = 0) :
    mass (StarS G T x a) + r + r' + (1 - qq G T a / 2) * (price (max (cm T s a) (cm T t a)) (min (cm T s a) (cm T t a)) (ex G T a) - mass (Lo G T x a)) ≤
      price (max (cm T s a) (cm T t a)) (min (cm T s a) (cm T t a)) (ex G T a) := by
  have hP := pos_of hx
  have hL := linear_of_embedding hx hT
  have key : ∀ {s t : Finset V} {r : ℝ}, s ≠ t → through T a = {s, t} → (cm T s a + cm T t a ≤ 1 → 1 ≤ ex G T a) → Rew b G T x a t r →
      mass (Lo G T x a) ≤ price (max (cm T s a) (cm T t a)) (min (cm T s a) (cm T t a)) (ex G T a) →
      r ≤ SixCycles.savS G T x a t + (price (max (cm T s a) (cm T t a)) (min (cm T s a) (cm T t a)) (ex G T a) - mass (Lo G T x a)) / 2 := by
    intro s t r hst h hm hr hU
    have hs : s ∈ through T a := by rw [h]; simp
    have ht : t ∈ through T a := by rw [h]; simp
    have sh : Shared T a := shared_iff.2 (by rw [h, Finset.card_pair hst])
    have S0 := SixCycles.savS_nonneg (G := G) (T := T) (x := x) a t
    rcases hr with rfl | ⟨J, q, ⟨o1, o2⟩, rfl⟩
    · linarith
    have cj : cm T t a + 1 = (sharedIn T t).card := by
      have := card_mt ht sh
      have p : 0 < (sharedIn T t).card := Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨(mem_through.1 ht).2, sh⟩⟩
      show (mt T t a).card + 1 = _; omega
    have bc : (blk G T a ((through T a).erase t)).card = ex G T a + cm T s a := by
      rw [card_blk hL (Finset.erase_subset _ _), h, Finset.pair_comm, Finset.erase_insert (by simpa using hst.symm), Finset.sum_singleton]; rfl
    rw [bc] at o2
    unfold kd
    rw [far_eq hT hst h, ← cj]
    exact centre_num (HighMultiplicity.cm_le_two hT sh hs) (by omega) hm (on_ge hP hT hL hst h) o1 o2 S0 hU
  have U : mass (Lo G T x a) ≤ price (max (cm T s a) (cm T t a)) (min (cm T s a) (cm T t a)) (ex G T a) := by
    rcases le_total (cm T t a) (cm T s a) with g | g
    · rw [max_eq_left g, min_eq_right g]; exact lo_price hP hT hL ⟨s, t, hst, h, rfl, rfl⟩ g
    · rw [max_eq_right g, min_eq_left g]; exact lo_price hP hT hL ⟨t, s, hst.symm, h.trans (Finset.pair_comm _ _), rfl, rfl⟩ g
  have k2 := key hst h hm h2 U
  have k1 := key hst.symm (h.trans (Finset.pair_comm _ _)) (by rwa [add_comm]) h1 (by rwa [max_comm, min_comm])
  rw [max_comm, min_comm] at k1
  have st := SixCycles.star_savS hT hL (G := G) (x := x) hst (show s ∈ through T a by rw [h]; simp)
  have s1 := SixCycles.savS_nonneg (G := G) (T := T) (x := x) a s
  have s2 := SixCycles.savS_nonneg (G := G) (T := T) (x := x) a t
  have hq : (qq G T a : ℝ) = (if ones G T s ≠ 0 then 1 else 0) + if ones G T t ≠ 0 then 1 else 0 := by
    unfold qq; rw [h, Finset.filter_insert, Finset.filter_singleton]
    split_ifs <;> simp [Finset.card_pair hst] <;> norm_num
  rw [hq]
  generalize (price (max (cm T s a) (cm T t a)) (min (cm T s a) (cm T t a)) (ex G T a) : ℝ) = P at *
  by_cases o1 : ones G T s = 0 <;> by_cases o2 : ones G T t = 0 <;> simp only [o1, o2, ne_eq, not_true_eq_false, not_false_eq_true, if_true, if_false]
  · rw [z1 o1, z2 o2]; linarith
  · rw [z1 o1]; linarith
  · rw [z2 o2]; linarith
  · linarith

section
variable (hS : SavingsTable) (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) {a b : V → ℕ}
  (hab : ∀ v, Shared T v → OfType T v (a v) (b v) ∧ b v ≤ a v) (hm : ∀ v ∈ priv T, 1 ≤ ex G T v)
  (hm' : ∀ v, Shared T v → a v + b v ≤ 1 → 1 ≤ ex G T v) {D : V → ℝ} (hD : Deduct G T x a b D)
include hS hx hT hF hab hm hm' hD

/-- **All costs, all savings and all deductions.** -/
theorem costs_deduct (c : Bool) : ∑ v ∈ priv T, BlockedCandidates.cost c G T x v + ∑ v with Shared T v, mass (StarS G T x v) + ∑ t ∈ T, (saving c G T t : ℝ) +
    ∑ v with Shared T v, D v ≤ ∑ v ∈ priv T, pr c (ex G T v) + ∑ v with Shared T v, (price (a v) (b v) (ex G T v) : ℝ) := by
  have ch : ∀ t : Finset V, ∃ h : V → ℝ, t ∈ T → (∀ a ∈ t, Ok c G T x a t (h a)) ∧ (saving c G T t : ℝ) ≤ ∑ a ∈ t, h a ∧ (ones G T t = 0 → ∀ v, h v = 0) := fun t => by
    by_cases ht : t ∈ T
    · by_cases o : ones G T t = 0
      · refine ⟨fun _ => 0, fun _ => ⟨fun a ha => ok_zero hx hT c ht ha, ?_, fun _ _ => rfl⟩⟩
        unfold saving; rw [o]; simp [tab]
      · obtain ⟨h, h1, h2⟩ := base_save hS hT hF hx c ht hm; exact ⟨h, fun _ => ⟨h1, h2, fun e => absurd e o⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h ht⟩
  choose h hh using ch
  have s1 := Finset.sum_le_sum fun t ht => (hh t ht).2.1
  rw [sum_flat hF fun v t => h t v] at s1
  have s2 : ∑ v ∈ priv T, BlockedCandidates.cost c G T x v + ∑ t ∈ T, ∑ v ∈ t with (through T v).card = 1, h t v ≤ ∑ v ∈ priv T, pr c (ex G T v) := by
    rw [sum_priv, sum_priv, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v hv => ((hh t ht).1 v (Finset.mem_filter.1 hv).1).1 (Finset.mem_filter.1 hv).2
  have s3 : ∑ v with Shared T v, mass (StarS G T x v) + ∑ v with Shared T v, ∑ s ∈ through T v, h s v + ∑ v with Shared T v, D v ≤
      ∑ v with Shared T v, (price (a v) (b v) (ex G T v) : ℝ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    have sh := (Finset.mem_filter.1 hv).2
    have d := hD v sh
    obtain ⟨⟨s, t, hst, e, e1, e2⟩, le⟩ := hab v sh
    have hs := mem_through.1 (show s ∈ through T v by rw [e]; simp)
    have ht := mem_through.1 (show t ∈ through T v by rw [e]; simp)
    have := centre_left hx hT hst e (b := c) (by rw [e1, e2]; exact hm' v sh) (((hh s hs.1).1 v hs.2).2 sh) (((hh t ht.1).1 v ht.2).2 sh)
      (fun o => (hh s hs.1).2.2 o v) (fun o => (hh t ht.1).2.2 o v)
    rw [e1, e2, max_eq_left le, min_eq_right le] at this
    rw [e, Finset.sum_pair hst]
    linarith
  linarith

/-- **Inequality (1) with deductions.** -/
theorem first_deduct (unc : GraphUncolourable G T) : 10 ^ 7 + 129284 * (surplus G T : ℝ) + ∑ t ∈ T, (saving false G T t : ℝ) + ∑ v with Shared T v, D v ≤
    155524 * ∑ v ∈ priv T, (ex G T v : ℝ) + ∑ v with Shared T v, (price (a v) (b v) (ex G T v) : ℝ) := by
  have h := costs_deduct hS hx hT hF hab hm hm' hD false
  have c := cover_sink (pos_of hx) hT unc
  have c1 : (10 : ℝ) ^ 7 ≤ ∑ v with Covered T v, mass (StarS G T x v) := by
    unfold mass; rw [← Finset.mul_sum]; linarith
  rw [sum_split] at c1
  have s1 : ∑ v ∈ priv T, (vv (ex G T v) : ℝ) = 155524 * ∑ v ∈ priv T, (ex G T v : ℝ) - 129284 * surplus G T := by
    rw [Finset.sum_congr rfl fun v _ => vv_lin _, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    unfold surplus; push_cast; rfl
  simp only [BlockedCandidates.cost, pr, Bool.false_eq_true, if_false, add_zero] at h
  rw [s1] at h
  linarith
end

/-! ### The raw costs with the turn -/

section
variable (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t)
include hx hT

/-- The centre mates in the other base. -/
lemma lf_mt' {v : V} {s t : Finset V} (c2 : (through T v).card = 2) (hs : s ∈ through T v) (ht : t ∈ through T v) (st : s ≠ t) :
    mass (LF x v {t} (mt T s v)) ≤ cm T s v * (155524 - 60000 * gF (SixCycles.turn T x v)) :=
  SixCycles.lf_sum v {t} _ fun _ hu => blocker_turn' (pos_of hx) hT c2 hs ht st (mem_mt.1 hu).2.1 (mem_mt.1 hu).1

/-- **Code `2 j`**: `s` a base with three centres. -/
lemma raw_two' {v : V} {s t : Finset V} (st : s ≠ t) (h : through T v = {s, t}) (c : cm T s v = 2) :
    mass (Lo G T x v) ≤ 2 * (155524 - 60000 * gF (SixCycles.turn T x v)) +
      min (155524 * (ex G T v : ℝ) + cm T t v * (155524 - 60000 * gF (SixCycles.turn T x v))) (vv (ex G T v + cm T t v)) := by
  have hL := linear_of_embedding hx hT
  have hP := pos_of hx
  have hs : s ∈ through T v := by rw [h]; simp
  have ht : t ∈ through T v := by rw [h]; simp
  have c2 : (through T v).card = 2 := by rw [h, Finset.card_pair st]
  obtain ⟨sT, vs⟩ := mem_through.1 hs
  change (mt T s v).card = 2 at c
  have all : mt T s v = s.erase v := Finset.eq_of_subset_of_card_le (fun u hu => Finset.mem_erase.2 ⟨(mem_mt.1 hu).1, (mem_mt.1 hu).2.1⟩)
    (by rw [Finset.card_erase_of_mem vs, (hT s sT).card_eq, c])
  have sub : ∀ᵐ p ∂dir, p ∈ Lo G T x v → p ∈ LF x v {t} (mt T s v) ∪ LF x v {s} (blk G T v {t}) := by
    filter_upwards [ties_ae hP] with p tie hp
    obtain ⟨r, hr, w, u, hu, hb⟩ := hp
    have hr' := hr
    rw [h, Finset.mem_insert, Finset.mem_singleton] at hr'
    rcases hr' with rfl | rfl
    · exact Or.inr (SixCycles.beaten hT hL st h w hu hb)
    · by_cases ex : ∃ y ∈ mt T s v, share p (x v) < share p (x y)
      · obtain ⟨y, hy, hb'⟩ := ex; exact Or.inl ⟨⟨r, by simp, w⟩, y, hy, hb'⟩
      push Not at ex
      right
      have ws : WinsAt x p s v := fun y hy hyv =>
        (ex y (by rw [all]; exact Finset.mem_erase.2 ⟨hyv, hy⟩)).lt_of_ne (tie y v ((hT s sT).isClique hy vs hyv))
      have hu' := (counts_mem hT hL hr).1 hu
      rw [h, Finset.pair_comm, Finset.erase_insert (by simpa using st.symm)] at hu'
      rcases Finset.mem_union.1 hu' with g | g
      · exact ⟨⟨s, by simp, ws⟩, u, Finset.mem_union_left _ g, hb⟩
      · rw [Finset.singleton_biUnion] at g
        exact absurd hb (not_lt.2 (ex u g))
  have m : mass (Lo G T x v) ≤ mass (LF x v {t} (mt T s v) ∪ LF x v {s} (blk G T v {t})) := by
    unfold mass
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
  have a := lf_mt' hx hT c2 hs ht st
  have b1 : mass (LF x v {s} (blk G T v {t})) ≤ 155524 * (ex G T v : ℝ) + cm T t v * (155524 - 60000 * gF (SixCycles.turn T x v)) := by
    unfold blk; rw [Finset.singleton_biUnion]
    exact (SixCycles.lf_union v {s} _ _).trans (add_le_add (SixCycles.lf_ext hP hT hs) (lf_mt' hx hT c2 ht hs st.symm))
  have b2 : mass (LF x v {s} (blk G T v {t})) ≤ vv (ex G T v + cm T t v) := by
    have k := lf_vv hP (hT s sT) vs (U := blk G T v {t}) fun u hu => by
      unfold blk at hu; rw [Finset.singleton_biUnion] at hu
      rcases Finset.mem_union.1 hu with g | g
      · exact (mem_ext.1 g).1.1
      · obtain ⟨g1, g2, -⟩ := mem_mt.1 g
        exact (hT t (mem_through.1 ht).1).isClique (mem_through.1 ht).2 g2 g1.symm
    have e : (blk G T v {t}).card = ex G T v + cm T t v := by
      rw [card_blk hL (Finset.singleton_subset_iff.2 ht), Finset.sum_singleton]; rfl
    rw [e] at k; unfold mass; linarith
  have := m.trans (mass_union _ _)
  have cc : (cm T s v : ℝ) = 2 := by exact_mod_cast c
  rw [cc] at a
  have := le_min b1 b2
  linarith

/-- **Code `11`** without extra neighbours. -/
lemma raw_one0 {v : V} {s t : Finset V} (st : s ≠ t) (h : through T v = {s, t})
    (c : cm T s v = 1) (c' : cm T t v = 1) (hm : ex G T v = 0) : mass (Lo G T x v) ≤ 2 * (155524 - 60000 * gF (SixCycles.turn T x v)) := by
  have hL := linear_of_embedding hx hT
  have hs : s ∈ through T v := by rw [h]; simp
  have ht : t ∈ through T v := by rw [h]; simp
  have c2 : (through T v).card = 2 := by rw [h, Finset.card_pair st]
  have e0 : ext G T v = ∅ := Finset.card_eq_zero.1 hm
  have sub : Lo G T x v ⊆ LF x v {t} (mt T s v) ∪ LF x v {s} (mt T t v) := by
    rintro p ⟨r, hr, w, u, hu, hb⟩
    have hu' := (counts_mem hT hL hr).1 hu
    have hr' := hr
    unfold blk at hu'
    rw [e0, Finset.empty_union] at hu'
    rw [h, Finset.mem_insert, Finset.mem_singleton] at hr'
    rcases hr' with rfl | rfl
    · rw [h, Finset.erase_insert (by simpa using st), Finset.singleton_biUnion] at hu'
      exact Or.inr ⟨⟨r, by simp, w⟩, u, hu', hb⟩
    · rw [h, Finset.pair_comm, Finset.erase_insert (by simpa using st.symm), Finset.singleton_biUnion] at hu'
      exact Or.inl ⟨⟨r, by simp, w⟩, u, hu', hb⟩
  have a := lf_mt' hx hT c2 hs ht st
  have b := lf_mt' hx hT c2 ht hs st.symm
  rw [c] at a; rw [c'] at b
  have := (mass_mono sub).trans (mass_union _ _)
  push_cast at a b; linarith

/-- At a centre of code `11`: at most twice `404402`, and twice `V(m + 1)`. -/
def cap2 (m : ℕ) : ℕ := min 808804 (2 * vv (m + 1))

/-- **Any number of extra neighbours**: a winner that is beaten is at most `45°` from the ray, and each of the two bases gives at most `404402`, and `V(m + 1)`. -/
lemma raw_all {v : V} {s t : Finset V} (st : s ≠ t) (h : through T v = {s, t}) (c1 : cm T s v = 1) (c2 : cm T t v = 1) : mass (Lo G T x v) ≤ cap2 (ex G T v) := by
  have hL := linear_of_embedding hx hT
  have hP := pos_of hx
  have hs : s ∈ through T v := by rw [h]; simp
  have ht : t ∈ through T v := by rw [h]; simp
  have sub : Lo G T x v ⊆ LF x v {s} (blk G T v {t}) ∪ LF x v {t} (blk G T v {s}) := by
    rintro p ⟨r, hr, w, u, hu, hb⟩
    have hr' := hr
    rw [h, Finset.mem_insert, Finset.mem_singleton] at hr'
    rcases hr' with rfl | rfl
    · exact Or.inl (SixCycles.beaten hT hL st h w hu hb)
    · exact Or.inr (SixCycles.beaten hT hL st.symm (h.trans (Finset.pair_comm _ _)) w hu hb)
  have key : ∀ {s t : Finset V}, s ∈ through T v → t ∈ through T v → cm T t v = 1 → mass (LF x v {s} (blk G T v {t})) ≤ min 404402 (vv (ex G T v + 1)) := fun {s t} hs ht ct => by
    have k := HighMultiplicity.lf_capped hP (hT s (mem_through.1 hs).1) (mem_through.1 hs).2 (U := blk G T v {t}) fun u hu => by
      unfold blk at hu; rw [Finset.singleton_biUnion] at hu
      rcases Finset.mem_union.1 hu with g | g
      · exact (mem_ext.1 g).1.1
      · obtain ⟨g1, g2, -⟩ := mem_mt.1 g
        exact (hT t (mem_through.1 ht).1).isClique (mem_through.1 ht).2 g2 g1.symm
    have cc : (blk G T v {t}).card = ex G T v + 1 := by
      rw [card_blk hL (Finset.singleton_subset_iff.2 ht), Finset.sum_singleton, ← ct]; rfl
    rw [cc] at k; unfold HighMultiplicity.capped at k; exact_mod_cast k
  have := (mass_mono sub).trans (mass_union _ _)
  have a := key hs ht c2; have b := key ht hs c1
  unfold cap2; push_cast at a b ⊢
  have l1 := min_le_left (404402:ℝ) (vv (ex G T v + 1)); have l2 := min_le_right (404402:ℝ) (vv (ex G T v + 1))
  exact le_min (by linarith) (by linarith)
end

/-- **The table in section 1 of 056t**, without the factor `1 - q/2`; `g` the number `G` of the centre. -/
noncomputable def dd (a b m : ℕ) (g : ℝ) : ℝ :=
  if a = 2 then (if b + m ≤ 2 then 60000 * (2 + b) * g else 120000 * g)
  else if a = 1 ∧ b = 1 then (if m = 0 then 120000 * g else if m = 1 then max 0 (120000 * g - 10986) else ((price 1 1 m - cap2 m : ℕ) : ℝ)) else 0

/-- **`W`**: the deductions of the table are allowed at every centre. -/
theorem deduct_turn (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) {a b : V → ℕ}
    (hab : ∀ v, Shared T v → OfType T v (a v) (b v) ∧ b v ≤ a v) :
    Deduct G T x a b fun v => (1 - qq G T v / 2) * dd (a v) (b v) (ex G T v) (gF (SixCycles.turn T x v)) := by
  intro v sh
  have hL := linear_of_embedding hx hT
  have hP := pos_of hx
  obtain ⟨⟨s, t, hst, e, e1, e2⟩, le⟩ := hab v sh
  have lo := lo_price (x := x) (G := G) hP hT hL ⟨s, t, hst, e, e1, e2⟩ le
  have q2 : (qq G T v : ℝ) ≤ 2 := by
    have : qq G T v ≤ 2 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [e, Finset.card_pair hst])
    exact_mod_cast this
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  unfold dd
  split_ifs with h1 h2 h3 h4 h5
  · have r := raw_two' hx hT hst e (e1.trans h1)
    rw [e2] at r
    have r := r.trans (add_le_add le_rfl (min_le_left _ _))
    unfold price; rw [if_pos h1]
    have : (vv (ex G T v + b v) : ℝ) = 155524 * (ex G T v + b v) := by
      unfold vv; rw [min_eq_left (by omega), Nat.sub_eq_zero_of_le (by omega)]; push_cast; ring
    push_cast; rw [this]; linarith
  · have r := raw_two' hx hT hst e (e1.trans h1)
    rw [e2] at r
    have r := r.trans (add_le_add le_rfl (min_le_right _ _))
    unfold price; rw [if_pos h1]
    push_cast; linarith
  · have r := raw_one0 hx hT hst e (e1.trans h3.1) (e2.trans h3.2) h4
    rw [h3.1, h3.2, h4]
    have : price 1 1 0 = 311048 := by decide
    rw [this]; push_cast; linarith
  · have r := raw_one' hP hT hL hst e (e1.trans h3.1) (e2.trans h3.2) h5
    refine max_le (by linarith) ?_
    rw [h3.1, h3.2, h5]
    have : price 1 1 1 = 535000 := by decide
    rw [this]; push_cast; linarith
  · have r := raw_all hx hT hst e (e1.trans h3.1) (e2.trans h3.2)
    rw [h3.1, h3.2] at lo ⊢
    rcases le_total (price 1 1 (ex G T v)) (cap2 (ex G T v)) with h | h
    · rw [Nat.sub_eq_zero_of_le h]; push_cast; linarith
    · rw [Nat.cast_sub h]; push_cast; linarith
  · linarith

end ExcludedRows
