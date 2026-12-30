import ReflectedRepairs.Table

/-!
# The sums (math-model 046: (2), (1), (3))
-/

open MeasureTheory
open scoped InnerProductSpace

namespace ReflectedRepairs

open Classical TriangleRules
open NoFourfold (Covered Shared through Extra)
open FlatBudget TakeOver PatternRule
open EndpointCaps (imbalance dv)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

lemma mem_priv {v : V} : v ∈ priv T ↔ (through T v).card = 1 := by
  simp only [priv, Finset.mem_filter, Finset.mem_univ, true_and, covered_iff, shared_iff]; omega

lemma priv_eq : priv T = Finset.univ.filter fun v => (through T v).card = 1 := by ext v; simp [mem_priv]

lemma sum_split (f : V → ℝ) :
    ∑ v with Covered T v, f v = ∑ v ∈ priv T, f v + ∑ v with Shared T v, f v := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (Covered T)) (Shared T), add_comm]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v; simp [priv]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hs => covered_iff.2 (by have := shared_iff.1 hs; omega)

/-- Private rays, base by base. -/
lemma sum_priv (f : V → ℝ) : ∑ v ∈ priv T, f v = ∑ t ∈ T, ∑ v ∈ t with (through T v).card = 1, f v := by
  have h := sum_swap (T := T) (fun v => (through T v).card = 1) fun v _ => f v
  have e : ∑ v ∈ priv T, f v = ∑ v ∈ priv T, ∑ _s ∈ through T v, f v := Finset.sum_congr rfl fun v hv => by
    rw [Finset.sum_const, mem_priv.1 hv, one_smul]
  rw [e, priv_eq]
  convert h using 1
  · congr!
  · refine Finset.sum_congr rfl fun t _ => ?_
    congr!

omit [Fintype V] in
lemma of_type {v : V} {i j : ℕ} (h : OfType T v i j) : ∃ s t, s ≠ t ∧ through T v = {s, t} ∧
    (mt T s v).card = i ∧ (mt T t v).card = j := h

omit [Fintype V] in
/-- The type of a centre, in the order `a ≥ b`, is unique. -/
lemma type_eq {v : V} {a b i j : ℕ} (h : OfType T v a b) (hab : b ≤ a) (h' : OfType T v i j) (hij : j ≤ i) :
    a = i ∧ b = j := by
  obtain ⟨s, t, hst, e, rfl, rfl⟩ := h
  obtain ⟨s', t', hst', e', rfl, rfl⟩ := h'
  rw [e] at e'
  have m1 : s ∈ ({s', t'} : Finset (Finset V)) := by rw [← e']; simp
  have m2 : t ∈ ({s', t'} : Finset (Finset V)) := by rw [← e']; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
  rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl
  · exact absurd rfl hst
  · exact ⟨rfl, rfl⟩
  · omega
  · exact absurd rfl hst

omit [Fintype V] in
lemma type_le (hT : ∀ t ∈ T, G.IsNClique 3 t) {v : V} {a b : ℕ} (h : OfType T v a b) : a ≤ 2 ∧ b ≤ 2 := by
  obtain ⟨s, t, hst, e, rfl, rfl⟩ := h
  have sh : Shared T v := shared_iff.2 (by rw [e, Finset.card_pair hst])
  have c2 : ∀ r ∈ through T v, cm T r v ≤ 2 := fun r hr => by
    have := card_mt hr sh; have := card_sharedIn_le hT (mem_through.1 hr).1
    show (mt T r v).card ≤ 2; omega
  exact ⟨c2 s (by rw [e]; simp), c2 t (by rw [e]; simp)⟩

omit [Fintype V] in
/-- Every centre has a type. -/
lemma exists_type (hF : Flat T) {v : V} (hv : Shared T v) : ∃ a b, OfType T v a b ∧ b ≤ a := by
  obtain ⟨s, t, hst, h⟩ := Finset.card_eq_two.1 (le_antisymm (hF v) (shared_iff.1 hv))
  rcases le_total (cm T s v) (cm T t v) with g | g
  · exact ⟨_, _, ⟨t, s, hst.symm, h.trans (Finset.pair_comm _ _), rfl, rfl⟩, g⟩
  · exact ⟨_, _, ⟨s, t, hst, h, rfl, rfl⟩, g⟩

/-- A base with a missing amount has two centres, each paying half of it. -/
lemma need_two (hT : ∀ t ∈ T, G.IsNClique 3 t) {t : Finset V} (ht : t ∈ T) :
    need G T x t ≤ ∑ _v ∈ t with Shared T _v, need G T x t / 2 := by
  rw [Finset.sum_const, nsmul_eq_mul]
  by_cases hl : lone G T t = ∅
  · have : need G T x t = 0 := by simp [need, hl]
    rw [this]; simp
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hl
  obtain ⟨vt, pv, ev, uv'⟩ := Finset.mem_filter.1 hv
  have e : t.filter (Shared T) = t.erase v := by
    ext u; simp only [Finset.mem_filter, Finset.mem_erase, shared_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by rintro rfl; omega, h1⟩
    · rintro ⟨h1, h2⟩
      have := uv' u h2 h1
      have : 1 ≤ (through T u).card := covered_iff.1 ⟨t, ht, h2⟩
      exact ⟨h2, by omega⟩
  rw [e, Finset.card_erase_of_mem vt, (hT t ht).card_eq]
  push_cast; linarith

/-- **(2)**, over the reals. -/
theorem local_real (hC : CentreBounds) (hR : ReflectionBounds) (hx : TakeOver.Position G x)
    (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) (hG : GraphUncolourable G T) (a b : V → ℕ)
    (hab : ∀ v, Shared T v → OfType T v (a v) (b v) ∧ b v ≤ a v) :
    (10 : ℝ) ^ 7 ≤ ∑ v ∈ priv T, pay (ex G T v) + ∑ v with Shared T v, (uplus (a v) (b v) (ex G T v) : ℝ) := by
  have h := cover_star hx hT hG
  have h1 : (10 : ℝ) ^ 7 ≤ ∑ v with Covered T v, mass (Star G T x v) := by
    unfold mass; rw [← Finset.mul_sum]; linarith
  rw [sum_split] at h1
  have p1 : ∑ v ∈ priv T, mass (Star G T x v) ≤ ∑ v ∈ priv T, pay (ex G T v) + ∑ t ∈ T, need G T x t := by
    rw [sum_priv, sum_priv, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t ht => base_pay hR hx hT hL ht
  have p2 : ∑ v with Shared T v, mass (Star G T x v) + ∑ v with Shared T v, ∑ s ∈ through T v, need G T x s / 2 ≤
      ∑ v with Shared T v, (uplus (a v) (b v) (ex G T v) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    obtain ⟨ty, hle⟩ := hab v (Finset.mem_filter.1 hv).2
    obtain ⟨s, t, hst, e, e1, e2⟩ := of_type ty
    have := centre_pay hR hx hT hL hst e (table hC hx hT hL hst e)
    rw [e1, e2] at this
    unfold ups at this
    rw [max_eq_left hle, min_eq_right hle] at this
    rw [e, Finset.sum_pair hst]
    show _ ≤ (uplus (a v) (b v) (ext G T v).card : ℝ)
    linarith
  have p3 : ∑ t ∈ T, need G T x t ≤ ∑ v with Shared T v, ∑ s ∈ through T v, need G T x s / 2 := by
    rw [sum_swap (T := T) (Shared T) fun _ s => need G T x s / 2]
    exact Finset.sum_le_sum fun t ht => need_two hT ht
  linarith

lemma sum_pay : ∑ v ∈ priv T, pay (ex G T v) = ∑ v ∈ priv T, (vv (ex G T v) : ℝ) - 71000 * pOne G T := by
  unfold pay pOne
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring

theorem local_of (hC : CentreBounds) (hR : ReflectionBounds) : LocalTheorem := by
  intro V _ x G T hx hT hL _ hG a b hab
  have := local_real hC hR hx hT hL hG a b hab
  rw [sum_pay] at this
  have : (10 : ℝ) ^ 7 + 71000 * pOne G T ≤
    ∑ v ∈ priv T, (vv (ex G T v) : ℝ) + ∑ v with Shared T v, (uplus (a v) (b v) (ex G T v) : ℝ) := by linarith
  exact_mod_cast this

/-! ### (1) -/

lemma vv_lin (m : ℕ) : (vv m : ℝ) = 155524 * m - 129284 * (m - 2 : ℕ) := by
  have : vv m + 129284 * (m - 2) = 155524 * m := by
    unfold vv; rcases le_total m 2 with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; omega
  have : (vv m : ℝ) + 129284 * (m - 2 : ℕ) = 155524 * m := by exact_mod_cast this
  linarith

/-- The slack `13`, `7`, `10992`, `0`, `0`, `0`. -/
def slack : ℕ → ℕ → ℕ
  | 0, 0 => 13
  | 1, 0 => 7
  | 1, 1 => 10992
  | _, _ => 0

lemma small_or (m : ℕ) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ 4 ≤ m := by omega

lemma uplus_big {a b m : ℕ} (h : 4 ≤ m) : uplus a b m = (m + a + b) * 155524 := by
  unfold uplus; rw [uu_big (by omega), ite_eq_right (by omega), add_zero]

lemma centre_one {a b m : ℕ} (ha : a ≤ 2) (hb : b ≤ a) :
    (uplus a b m : ℝ) + slack a b + 39710 * (a - b) ≤ 155524 * m + 155524 * (a + b) + 39710 * (4 - (a + b)) := by
  rcases small_or m with rfl | rfl | rfl | rfl | h
  all_goals
    try rw [uplus_big h]
    interval_cases a <;> interval_cases b <;> norm_num [uplus, uu, slack] <;> try linarith

omit [Fintype V] in
lemma dv_eq {v : V} {a b : ℕ} (h : OfType T v a b) (hab : b ≤ a) : (dv T v : ℝ) = 2 * (a - b) := by
  obtain ⟨t, s, hst, h, rfl, rfl⟩ := h
  have sh : Shared T v := shared_iff.2 (by rw [h, Finset.card_pair hst])
  have hs : s ∈ through T v := by rw [h]; simp
  have ht : t ∈ through T v := by rw [h]; simp
  have p1 : 0 < (sharedIn T s).card := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨(mem_through.1 hs).2, sh⟩⟩
  have p2 : 0 < (sharedIn T t).card := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨(mem_through.1 ht).2, sh⟩⟩
  change (mt T s v).card ≤ (mt T t v).card at hab
  have e2 : dv T v + 2 * cm T s v = 2 * cm T t v := by
    show dv T v + 2 * (mt T s v).card = 2 * (mt T t v).card
    unfold dv
    rw [h, Finset.sum_pair hst, Finset.sum_pair hst, Finset.sum_pair hst]
    simp only [ne_eq, not_true_eq_false, ite_false, hst, hst.symm, not_false_eq_true, ite_true]
    rw [card_mt hs sh, card_mt ht sh] at *
    unfold Nat.dist
    omega
  have : (dv T v : ℝ) + 2 * cm T s v = 2 * cm T t v := by exact_mod_cast e2
  linarith

omit [Fintype V] in
lemma Z_eq {v : V} {a b : ℕ} (h : OfType T v a b) : Z T v = a + b := by
  obtain ⟨s, t, hst, h, rfl, rfl⟩ := h
  unfold Z; rw [h, Finset.sum_pair hst]; rfl

/-- `c_ij` as a sum over the centres. -/
lemma cen_sum (a b : V → ℕ) (hab : ∀ v, Shared T v → OfType T v (a v) (b v) ∧ b v ≤ a v) {i j : ℕ} (hij : j ≤ i) :
    (cen T i j : ℝ) = ∑ v with Shared T v, if a v = i ∧ b v = j then (1:ℝ) else 0 := by
  unfold cen
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_filter]
  congr 2; ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have sh : Shared T v := by
      obtain ⟨s, t, hst, e, -, -⟩ := h
      exact shared_iff.2 (by rw [e, Finset.card_pair hst])
    exact ⟨sh, type_eq (hab v sh).1 (hab v sh).2 h hij⟩
  · rintro ⟨sh, rfl, rfl⟩; exact (hab v sh).1

lemma sum_ex : ∑ v ∈ priv T, (ex G T v : ℝ) + ∑ v with Shared T v, (ex G T v : ℝ) = 2 * numExtra G T := by
  rw [← sum_split]; exact_mod_cast sum_ext (G := G) (T := T)

theorem main_of (hC : CentreBounds) (hR : ReflectionBounds) : MainTheorem := by
  intro V _ x G T hx hT hL hF hG
  have ty : ∀ v, ∃ p : ℕ × ℕ, Shared T v → OfType T v p.1 p.2 ∧ p.2 ≤ p.1 := fun v => by
    by_cases h : Shared T v
    · obtain ⟨a, b, h⟩ := exists_type hF h; exact ⟨(a, b), fun _ => h⟩
    · exact ⟨(0, 0), fun h' => absurd h' h⟩
  choose p hp using ty
  have h := local_real hC hR hx hT hL hG (fun v => (p v).1) (fun v => (p v).2) hp
  have s1 : ∑ v ∈ priv T, (vv (ex G T v) : ℝ) = 155524 * ∑ v ∈ priv T, (ex G T v : ℝ) - 129284 * surplus G T := by
    rw [Finset.sum_congr rfl fun v _ => vv_lin _, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    unfold surplus; push_cast; rfl
  have s2 := Finset.sum_le_sum fun v (hv : v ∈ Finset.univ.filter (Shared T)) =>
    centre_one (m := ex G T v) (type_le hT (hp v (Finset.mem_filter.1 hv).2).1).1 (hp v (Finset.mem_filter.1 hv).2).2
  have z : (∑ v with Shared T v, (((p v).1 : ℝ) + (p v).2)) = 2 * numPairs T := by
    have : (∑ v with Shared T v, (Z T v : ℝ)) = 2 * numPairs T := by exact_mod_cast sum_Z (T := T)
    rw [← this]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Z_eq (hp v (Finset.mem_filter.1 hv).2).1]; push_cast; rfl
  have d : (imbalance T : ℝ) ≤ ∑ v with Shared T v, (((p v).1 : ℝ) - (p v).2) := by
    have : (2 * imbalance T : ℝ) ≤ ∑ v with Shared T v, (dv T v : ℝ) := by exact_mod_cast EndpointCaps.sum_dv (T := T)
    rw [Finset.sum_congr rfl fun v hv => dv_eq (hp v (Finset.mem_filter.1 hv).2).1 (hp v (Finset.mem_filter.1 hv).2).2,
      ← Finset.mul_sum] at this
    linarith
  have c : ∑ v with Shared T v, (slack (p v).1 (p v).2 : ℝ) =
      13 * cen T 0 0 + 7 * cen T 1 0 + 10992 * cen T 1 1 := by
    rw [cen_sum _ _ hp le_rfl, cen_sum _ _ hp zero_le_one, cen_sum _ _ hp le_rfl, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rcases p v with ⟨a, b⟩
    show (slack a b : ℝ) = _
    unfold slack; split <;> (try split_ifs) <;> simp_all
  have e := sum_ex (G := G) (T := T)
  have w : ∑ v with Shared T v, (4 - (((p v).1 : ℝ) + (p v).2)) = 4 * numShared T - 2 * numPairs T := by
    rw [Finset.sum_sub_distrib, z, Finset.sum_const, nsmul_eq_mul]; unfold numShared; ring
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at s2 w
  simp only [Finset.sum_add_distrib] at z
  rw [c, w] at s2
  rw [sum_pay, s1] at h
  have : (10 : ℝ) ^ 7 + 71000 * pOne G T + 129284 * surplus G T + 13 * cen T 0 0 + 7 * cen T 1 0 + 10992 * cen T 1 1 +
      39710 * imbalance T ≤ 311048 * numExtra G T + 231628 * numPairs T + 158840 * numShared T := by linarith
  exact_mod_cast this

/-! ### (3) -/

/-- In a ray-critical system without a colouring every private ray has an extra neighbour. -/
theorem private_pos (hG : GraphUncolourable G T) (hc : RayCritical G T) {v : V}
    (pv : (through T v).card = 1) : 1 ≤ ex G T v := by
  by_contra h0
  have e0 : ext G T v = ∅ := Finset.card_eq_zero.1 (show (ext G T v).card = 0 by have := ex_eq (G := G) (T := T) v; omega)
  obtain ⟨t, th⟩ := Finset.card_eq_one.1 pv
  obtain ⟨tT, vt⟩ := mem_through.1 (show t ∈ through T v by rw [th]; simp)
  obtain ⟨c, c1, c2⟩ := hc v ⟨t, tT, vt⟩
  have only : ∀ s ∈ T, v ∈ s → s = t := fun s hs hv => by
    have : s ∈ through T v := mem_through.2 ⟨hs, hv⟩
    rwa [th, Finset.mem_singleton] at this
  by_cases h : ∃ y ∈ t, y ∈ c ∧ y ≠ v
  · obtain ⟨y, yt, yc, yv⟩ := h
    obtain ⟨s, hs, hm⟩ := hG {a | a ∈ c ∧ a ≠ v} fun a ha b hb => c1 a ha.1 b hb.1 ha.2 hb.2
    by_cases vs : v ∈ s
    · obtain rfl := only s hs vs; exact hm y yt ⟨yc, yv⟩
    · obtain ⟨a, as, ac⟩ := c2 s hs vs
      exact hm a as ⟨ac, fun e => vs (e ▸ as)⟩
  · push Not at h
    have nv : ∀ a, a ∈ c → a ≠ v → Covered T a → ¬G.Adj v a := fun a ac av ca hva => by
      have : a ∈ ext G T v := mem_ext.2 ⟨⟨hva, fun s hs hv ha => av (h a (only s hs hv ▸ ha) ac)⟩, ⟨t, tT, vt⟩, ca⟩
      rw [e0] at this; simp at this
    obtain ⟨s, hs, hm⟩ := hG {a | a = v ∨ (a ∈ c ∧ a ≠ v ∧ Covered T a)} (by
      rintro a (rfl | ⟨a1, a2, a3⟩) b (rfl | ⟨b1, b2, b3⟩)
      · exact G.irrefl
      · exact nv b b1 b2 b3
      · exact fun h => nv a a1 a2 a3 h.symm
      · exact c1 a a1 b b1 a2 b2)
    by_cases vs : v ∈ s
    · exact hm v vs (Or.inl rfl)
    · obtain ⟨a, as, ac⟩ := c2 s hs vs
      exact hm a as (Or.inr ⟨ac, fun e => vs (e ▸ as), s, hs, as⟩)

/-- In a ray-critical system without a colouring a centre with one centre mate has an extra neighbour. -/
theorem centre_pos (hT : ∀ t ∈ T, G.IsNClique 3 t) (hG : GraphUncolourable G T) (hc : RayCritical G T) {a : V}
    (ty : OfType T a 1 0) : 1 ≤ ex G T a := by
  by_contra h0
  have e0 : ext G T a = ∅ := Finset.card_eq_zero.1 (show (ext G T a).card = 0 by have := ex_eq (G := G) (T := T) a; omega)
  obtain ⟨s, t, hst, h, e1, e2⟩ := of_type ty
  obtain ⟨sT, as⟩ := mem_through.1 (show s ∈ through T a by rw [h]; simp)
  obtain ⟨tT, at'⟩ := mem_through.1 (show t ∈ through T a by rw [h]; simp)
  obtain ⟨y, hy⟩ := Finset.card_eq_one.1 e1
  obtain ⟨y1, y2, y3⟩ := mem_mt.1 (show y ∈ mt T s a by rw [hy]; simp)
  obtain ⟨v, v1, v2, es⟩ := TakeOver.third (hT s sT) as y2 y1.symm
  have vs : v ∈ s := by rw [es]; simp
  -- a ray in no second base
  have single : ∀ r ∈ T, ∀ u ∈ r, ¬Shared T u → ∀ q ∈ T, u ∈ q → q = r := fun r hr u hu hn q hq hq' => by
    by_contra h; exact hn ⟨q, hq, r, hr, h, hq', hu⟩
  have pt : ∀ u ∈ t, u ≠ a → ¬Shared T u := fun u hu hua hs => by
    have : u ∈ mt T t a := mem_mt.2 ⟨hua, hu, hs⟩
    rw [Finset.card_eq_zero.1 e2] at this; simp at this
  have pv : ¬Shared T v := fun hs => by
    have : v ∈ mt T s a := mem_mt.2 ⟨v1.ne', vs, hs⟩
    rw [hy, Finset.mem_singleton] at this; exact v2.ne' this
  obtain ⟨c, c1, c2⟩ := hc v ⟨s, sT, vs⟩
  have only := single s sT v vs pv
  by_cases hh : ∃ u ∈ s, u ∈ c ∧ u ≠ v
  · obtain ⟨u, us, uc, uv⟩ := hh
    obtain ⟨r, hr, hm⟩ := hG {a | a ∈ c ∧ a ≠ v} fun a ha b hb => c1 a ha.1 b hb.1 ha.2 hb.2
    by_cases vr : v ∈ r
    · obtain rfl := only r hr vr; exact hm u us ⟨uc, uv⟩
    · obtain ⟨b, br, bc⟩ := c2 r hr vr
      exact hm b br ⟨bc, fun e => vr (e ▸ br)⟩
  · push Not at hh
    have na : ∀ b, b ∈ c → b ≠ v → b ∉ t → Covered T b → ¬G.Adj a b := fun b bc bv bt cb hab => by
      have : b ∈ ext G T a := mem_ext.2 ⟨⟨hab, fun r hr hv hb => by
        have : r ∈ through T a := mem_through.2 ⟨hr, hv⟩
        rw [h, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact bv (hh b hb bc)
        · exact bt hb⟩, ⟨s, sT, as⟩, cb⟩
      rw [e0] at this; simp at this
    obtain ⟨r, hr, hm⟩ := hG {b | b = a ∨ (b ∈ c ∧ b ≠ v ∧ b ∉ t ∧ Covered T b)} (by
      rintro b (rfl | ⟨a1, a2, a3, a4⟩) b' (rfl | ⟨b1, b2, b3, b4⟩)
      · exact G.irrefl
      · exact na _ b1 b2 b3 b4
      · exact fun h => na _ a1 a2 a3 a4 h.symm
      · exact c1 _ a1 _ b1 a2 b2)
    by_cases ar : a ∈ r
    · exact hm a ar (Or.inl rfl)
    · have vr : v ∉ r := fun vr => ar (only r hr vr ▸ as)
      obtain ⟨b, br, bc⟩ := c2 r hr vr
      refine hm b br (Or.inr ⟨bc, fun e => vr (e ▸ br), fun bt => ?_, r, hr, br⟩)
      have ba : b ≠ a := fun e => ar (e ▸ br)
      exact ar (single t tT b bt (pt b bt ba) r hr br ▸ at')

lemma pay_crit {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 71000) {m : ℕ} (hm : 1 ≤ m) : pay m ≤ (155524 + r) * m - 2 * r := by
  unfold pay
  rcases Nat.lt_or_ge m 2 with h | h
  · obtain rfl : m = 1 := by omega
    norm_num [vv]; linarith
  · rw [ite_eq_right (by omega), vv_lin]
    have : (2:ℝ) ≤ m := by exact_mod_cast h
    have : (0:ℝ) ≤ (m - 2 : ℕ) := Nat.cast_nonneg _
    nlinarith

lemma centre_crit {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 71000) {a b m : ℕ} (ha : a ≤ 2) (hb : b ≤ a)
    (hm : a = 1 ∧ b = 0 → 1 ≤ m) : (uplus a b m : ℝ) ≤ (155524 + r) * m + kk r a b := by
  have k0 : kk r 0 0 = 469875 - 2 * (155524 + r) := rfl
  have k1 : 382500 - (155524 + r) ≤ kk r 1 0 := le_max_left _ _
  have k2 : 545985 - 2 * (155524 + r) ≤ kk r 1 0 := le_max_right _ _
  have k3 : 311048 ≤ kk r 1 1 := le_max_left _ _
  have k4 : 535000 - (155524 + r) ≤ kk r 1 1 := le_max_right _ _
  have k5 : kk r 2 0 = 311048 := by norm_num [kk]
  have k6 : kk r 2 1 = 466572 := by norm_num [kk]
  have k7 : kk r 2 2 = 622096 := by norm_num [kk]
  by_cases h : 4 ≤ m
  · rw [uplus_big h]
    have : (4:ℝ) ≤ m := by exact_mod_cast h
    have : 0 ≤ r * (m - 4) := mul_nonneg h0 (by linarith)
    push_cast
    interval_cases a <;> interval_cases b <;> push_cast <;> linarith
  · have h : m < 4 := by omega
    interval_cases m <;> interval_cases a <;> interval_cases b <;>
      first
      | (exfalso; omega)
      | (norm_num [uplus, uu]; linarith)

theorem critical_of (hC : CentreBounds) (hR : ReflectionBounds) : CriticalTheorem := by
  intro V _ x G T hx hT hL hF hG hc r r0 r1
  have ty : ∀ v, ∃ p : ℕ × ℕ, Shared T v → OfType T v p.1 p.2 ∧ p.2 ≤ p.1 := fun v => by
    by_cases h : Shared T v
    · obtain ⟨a, b, h⟩ := exists_type hF h; exact ⟨(a, b), fun _ => h⟩
    · exact ⟨(0, 0), fun h' => absurd h' h⟩
  choose p hp using ty
  have h := local_real hC hR hx hT hL hG (fun v => (p v).1) (fun v => (p v).2) hp
  have s1 := Finset.sum_le_sum fun v (hv : v ∈ priv T) => pay_crit r0 r1 (private_pos hG hc (mem_priv.1 hv))
  have s2 := Finset.sum_le_sum fun v (hv : v ∈ Finset.univ.filter (Shared T)) =>
    centre_crit r0 r1 (m := ex G T v) (type_le hT (hp v (Finset.mem_filter.1 hv).2).1).1
      (hp v (Finset.mem_filter.1 hv).2).2 fun e => centre_pos hT hG hc
        (by have := (hp v (Finset.mem_filter.1 hv).2).1; rwa [e.1, e.2] at this)
  have c : ∑ v with Shared T v, kk r (p v).1 (p v).2 = kk r 0 0 * cen T 0 0 + kk r 1 0 * cen T 1 0 +
      kk r 1 1 * cen T 1 1 + kk r 2 0 * cen T 2 0 + kk r 2 1 * cen T 2 1 + kk r 2 2 * cen T 2 2 := by
    rw [cen_sum _ _ hp le_rfl, cen_sum _ _ hp zero_le_one, cen_sum _ _ hp le_rfl, cen_sum _ _ hp (Nat.zero_le 2),
      cen_sum _ _ hp one_le_two, cen_sum _ _ hp le_rfl]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨t1, t2⟩ := hp v (Finset.mem_filter.1 hv).2
    have t3 := (type_le hT t1).1
    generalize (p v).1 = a at *
    generalize (p v).2 = b at *
    interval_cases a <;> interval_cases b <;> simp
  have e := sum_ex (G := G) (T := T)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at s1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, c] at s2
  have : (155524 + r) * (∑ v ∈ priv T, (ex G T v : ℝ) + ∑ v with Shared T v, (ex G T v : ℝ)) =
    (155524 + r) * (2 * numExtra G T) := by rw [e]
  linarith

end ReflectedRepairs
