import OrdinaryStars.Range
import OrdinaryStars.Band

/-!
# The cost of a centre in any number of bases, with a centre among the mates

`cost_any` is the part of `MarkedComparisons.cost_centre` and `ThreeStars.centre_angles` that does not depend on the number of bases and
on the kinds of the blockers.  From it: `cost_high` (a ray in three bases, `h` possibly a mate or an extra neighbour) and `cost_two`
(the ray `h` itself).
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace OrdinaryStars

open TurnsHarmonic hiding cost cost_private cost_centre CentreBound PrivateBound capC capP LocalEstimates total_raw bound matching_of
  blocker_eligible covered CentreTable PrivateTable
open MarkedComparisons (pen rew cost pD rw' pD_le_pen rw_eq pD_nonneg)
open Turns hiding mates
open SharedWinner (basesAt Shared Wins)
open WeightedWinners EndPrices Polygon Mates
open ThreeStars (matching_img wloss_mono)

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

/-- All bases through `v`, listed by `t`, with a mate `e i` in each. -/
structure Listed (x : V → E) (v : V) {n : ℕ} (t : Fin n → Finset V) (e : Fin n → V) : Prop where
  base : ∀ i, t i ∈ bases (orthGraph x)
  self : ∀ i, v ∈ t i
  all : ∀ s ∈ bases (orthGraph x), v ∈ s → ∃ i, t i = s
  inj : Function.Injective t
  mate : ∀ i, e i ∈ t i
  ne : ∀ i, e i ≠ v

theorem pair_powerset {α : Type} [DecidableEq α] {A B : α} (h : A ≠ B) : ({A, B} : Finset α).powersetCard 2 = {{A, B}} := by
  rw [← Finset.card_pair h, Finset.powersetCard_self]

theorem pen_le_one (θ : ℝ) : pen θ ≤ 1 := by
  unfold pen MarkedComparisons.pn
  exact max_le zero_le_one (sub_le_self _ (Real.sqrt_nonneg _))

theorem pen_zero : pen 0 = 1 := by norm_num [pen, MarkedComparisons.pn]

theorem jc_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : jc t ≤ 21 / 8 := by unfold jc; nlinarith

theorem F2_mem (θ : ℝ) : 0 ≤ F2 θ ∧ F2 θ ≤ 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  rw [F2, sq_le_one_iff_abs_le_one]; exact Real.abs_cos_le_one _

theorem jcF_le (θ : ℝ) : jc (F2 θ) ≤ 21 / 8 := jc_le (F2_mem θ).1 (F2_mem θ).2

variable (hx : BowTies.IsRays x) (hc : ∀ v, ∃ t ∈ bases (orthGraph x), v ∈ t)
include hx

omit [Fintype V] hx in
theorem orth_of_adj {v u : V} (h : (𝔾).Adj v u) : ⟪x v, x u⟫_ℝ = 0 := h.2

/-- The penalty at a base without the blocker. -/
theorem pD_base {v u e : V} {t : Finset V} {a b c : E} {ang : V → ℝ} (A : Azi x v a b c ang) (ht : t ∈ bases 𝔾) (hv : v ∈ t)
    (hu : u ∉ t) (he : e ∈ t) (hev : e ≠ v) (ho : ⟪x v, x u⟫_ℝ = 0) : pD x (bases 𝔾) v u ≤ pen (ang u - ang e) := by
  refine pD_le_pen ?_
  have := D_le (x := x) ht hv hu he hev
  rwa [A.cosTwoSq_eq hx.ne_zero ho (adj_of ht hv he hev.symm).2] at this

include hc

/-- **The cost of a centre `v`**, blockers listed by `G`, `P` any bounds for the penalties. -/
theorem cost_any {v : V} (hs : IsShared 𝔾 v) (hz : zz 𝔾 v ≤ 1) {n : ℕ} {t : Fin n → Finset V} {e : Fin n → V} (T : Listed x v t e)
    {a b c : E} {ang : V → ℝ} (A : Azi x v a b c ang) {κ : Type} [Fintype κ] {G : κ → V} (Ginj : Function.Injective G)
    (GN : ∀ k, G k ∈ Nb x v) (Gsurj : ∀ u ∈ Nb x v, ∃ k, G k = u) {P : κ → ℝ} (hP : ∀ k, pD x (bases 𝔾) v (G k) ≤ P k)
    {ω r : V → V → ℝ} (hω : ∀ a b, 0 < ω a b) (hres : ∀ u, r v u = 0) {M : Finset (κ × κ)} (hM : Pairing M) :
    ∃ M', GoodM x v M' ∧ cost x ω r v M' ≤
      10 ^ 7 * PatternRule.dir.real (WLoss a b c (fun i => ang (e i)) (fun k => ang (G k)) fun k => ω (G k) v / ω v (G k))
        + ∑ k, (18000 * P k + 3000 * ∑ j, (free x (t j) (G k) : ℝ) * jc (F2 (ang (G k) - ang (e j))))
        + 3000 * sh x (bases 𝔾) v - 18000 * ∑ p ∈ M, rew (ang (G p.1)) (ang (G p.2)) := by
  have h0 := hx.ne_zero
  have orth : ∀ k, ⟪x v, x (G k)⟫_ℝ = 0 := fun k => (mem_Nb.1 (GN k)).1.2
  have hNb : Nb x v = Finset.univ.map ⟨G, Ginj⟩ := by
    ext u
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    exact ⟨fun hu => Gsurj u hu, fun ⟨k, hk⟩ => hk ▸ GN k⟩
  have sumG : ∀ f : V → ℝ, ∑ y ∈ Nb x v, f y = ∑ k, f (G k) := by
    intro f; rw [hNb, Finset.sum_map]; rfl
  obtain ⟨M', hM', hgain⟩ := matching_img hx hc (fun _ => hz) G Ginj GN hM
  refine ⟨M', hM', ?_⟩
  have h1 : PatternRule.dir.real (BeatB 𝔾 (bases 𝔾) x ω v) ≤
      PatternRule.dir.real (WLoss a b c (fun i => ang (e i)) (fun k => ang (G k)) fun k => ω (G k) v / ω v (G k)) := by
    refine measureReal_mono (A.beat_sub h0 bases_ok hω _ ?_ G fun u hu => Gsurj u (mem_Nb.2 hu))
    intro s hs hvs
    obtain ⟨i, rfl⟩ := T.all s hs hvs
    exact ⟨i, e i, T.mate i, T.ne i, rfl⟩
  have h2 : ∑ y ∈ Nb x v, max 0 (18000 * pD x (bases 𝔾) v y - r v y) ≤ ∑ k, 18000 * P k := by
    rw [sumG]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hres, sub_zero, max_eq_right (mul_nonneg (by norm_num) (pD_nonneg _ _))]
    exact mul_le_mul_of_nonneg_left (hP k) (by norm_num)
  have h3 : con x (bases 𝔾) v = ∑ k, ∑ j, (free x (t j) (G k) : ℝ) * jc (F2 (ang (G k) - ang (e j))) := by
    have hB : basesAt (bases 𝔾) v = Finset.univ.map ⟨t, T.inj⟩ := by
      ext s
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, mem_basesAt]
      exact ⟨fun ⟨a, b⟩ => T.all s a b, fun ⟨i, hi⟩ => hi ▸ ⟨T.base i, T.self i⟩⟩
    rw [con, conG_eq h0, hB, Finset.sum_map, Finset.sum_comm (s := (Finset.univ : Finset κ))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.Embedding.coeFn_mk]
    have sub : Nb x v ⊆ Finset.univ.filter fun u => (𝔾).Adj v u := fun u hu =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_Nb.1 hu).1⟩
    rw [← Finset.sum_subset sub, sumG]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fend_eq h0 (mem_bases.1 (T.base j)) (T.self j) (T.mate j) (T.ne j) (orth k),
        A.cosTwoSq_eq h0 (orth k) (adj_of (T.base j) (T.self j) (T.mate j) (T.ne j).symm).2]
    · intro u hu hn
      have hu := (Finset.mem_filter.1 hu).2
      have hnp : ¬Partner 𝔾 v u := fun h => hn (mem_Nb.2 (blocks_iff.2 (Or.inl h)))
      have hns : ¬IsShared 𝔾 u := fun h => hn (mem_Nb.2 (blocks_iff.2 (Or.inr ⟨hu, hs, h⟩)))
      have hum : u ∈ mates 𝔾 v := by
        simp only [mates, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hu, hnp⟩
      obtain ⟨huv, s, hs1, hvs, hus⟩ := mate_base hum
      have : free x (t j) u = 0 := by
        by_cases h : s = t j
        · exact free_self (h ▸ hus)
        · have h1 := free_mate hx hs1 (T.base j) hvs (T.self j) h hus huv
          have : numBases 𝔾 u < 2 := not_le.1 hns
          omega
      rw [this]; simp
  have h6 : ∑ p ∈ M', max 0 (18000 * rw' x p.1 p.2 - r v p.1 - r v p.2) =
      18000 * ∑ p ∈ M, rew (ang (G p.1)) (ang (G p.2)) := by
    rw [hgain, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hres, hres, sub_zero, sub_zero, rw_eq hx A (orth _) (orth _),
      max_eq_right (mul_nonneg (by norm_num) (show (0 : ℝ) ≤ rew _ _ from le_max_left _ _))]
  have h7 : ∑ k, 3000 * ∑ j, (free x (t j) (G k) : ℝ) * jc (F2 (ang (G k) - ang (e j))) = 3000 * con x (bases 𝔾) v := by
    rw [h3, Finset.mul_sum]
  unfold MarkedComparisons.cost
  rw [h6, Finset.sum_add_distrib, h7]
  linarith

/-- The number of free bases for a mate of `v`. -/
theorem free_mate_eq {v u : V} {n : ℕ} {t : Fin n → Finset V} {e : Fin n → V} (T : Listed x v t e) {i j : Fin n} (hij : i ≠ j)
    (hu : u ∈ t i) (huv : u ≠ v) : (free x (t j) u : ℝ) = (numBases 𝔾 u : ℝ) - 1 := by
  have := free_mate hx (T.base i) (T.base j) (T.self i) (T.self j) (T.inj.ne hij) hu huv
  rw [← this]; push_cast; ring

omit hc in
theorem Jp_listed {v : V} {n : ℕ} {t : Fin n → Finset V} {e : Fin n → V} (T : Listed x v t e) {a b c : E} {ang : V → ℝ}
    (A : Azi x v a b c ang) (i j : Fin n) : Jp x (t i) (t j) = js (F2 (ang (e j) - ang (e i))) := by
  have o : ∀ i, ⟪x v, x (e i)⟫_ℝ = 0 := fun i => (adj_of (T.base i) (T.self i) (T.mate i) (T.ne i).symm).2
  rw [Jp_shared hx.ne_zero (mem_bases.1 (T.base i)) (mem_bases.1 (T.base j)) (T.self i) (T.self j) (T.mate i) (T.mate j) (T.ne i) (T.ne j),
    A.cosTwoSq_eq hx.ne_zero (o i) (o j), F2, F2, show 2 * (ang (e i) - ang (e j)) = -(2 * (ang (e j) - ang (e i))) by ring,
    Real.cos_neg]

omit hc in
theorem sh_two {v : V} {t : Fin 2 → Finset V} {e : Fin 2 → V} (T : Listed x v t e) {a b c : E} {ang : V → ℝ}
    (A : Azi x v a b c ang) : sh x (bases 𝔾) v = js (F2 (ang (e 1) - ang (e 0))) := by
  have n01 : t 0 ≠ t 1 := T.inj.ne (by decide)
  have h5 : {B ∈ bases 𝔾 | v ∈ B} = {t 0, t 1} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨i, rfl⟩ := T.all s h1 h2
      fin_cases i <;> simp
    · rintro (rfl | rfl) <;> exact ⟨T.base _, T.self _⟩
  rw [sh, h5, pair_powerset n01, Finset.sum_singleton, JS_pair n01, Jp_listed hx T A]

omit hc in
theorem sh_three {v : V} {t : Fin 3 → Finset V} {e : Fin 3 → V} (T : Listed x v t e) {a b c : E} {ang : V → ℝ}
    (A : Azi x v a b c ang) : sh x (bases 𝔾) v =
      js (F2 (ang (e 1) - ang (e 0))) + js (F2 (ang (e 2) - ang (e 0))) + js (F2 (ang (e 2) - ang (e 1))) := by
  have n01 : t 0 ≠ t 1 := T.inj.ne (by decide)
  have n02 : t 0 ≠ t 2 := T.inj.ne (by decide)
  have n12 : t 1 ≠ t 2 := T.inj.ne (by decide)
  have h5 : {B ∈ bases 𝔾 | v ∈ B} = {t 0, t 1, t 2} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨i, rfl⟩ := T.all s h1 h2
      fin_cases i <;> simp
    · rintro (rfl | rfl | rfl) <;> exact ⟨T.base _, T.self _⟩
  have m1 : (t 0) ∉ ({t 1, t 2} : Finset (Finset V)) := by simp [n01, n02]
  have m2 : (t 1) ∉ ({t 2} : Finset (Finset V)) := by simp [n12]
  have h6 : ({t 0, t 1, t 2} : Finset (Finset V)).powersetCard 2 = {{t 1, t 2}, {t 0, t 1}, {t 0, t 2}} := by
    rw [Finset.powersetCard_succ_insert m1, show Nat.succ 1 = 2 from rfl, pair_powerset n12]
    ext s
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_powersetCard, Finset.mem_insert]
    constructor
    · rintro (h | ⟨u, ⟨h1, h2⟩, rfl⟩)
      · exact Or.inl h
      · obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 h2
        have := h1 (Finset.mem_singleton_self w)
        rw [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
    · rintro (h | rfl | rfl)
      · exact Or.inl h
      · exact Or.inr ⟨{t 1}, ⟨by simp, by simp⟩, rfl⟩
      · exact Or.inr ⟨{t 2}, ⟨by simp, by simp⟩, rfl⟩
  have d1 : ({t 0, t 1} : Finset (Finset V)) ≠ {t 0, t 2} := fun h => by
    have : t 1 ∈ ({t 0, t 2} : Finset (Finset V)) := h ▸ by simp
    simp [n01.symm, n12] at this
  have d2 : ({t 1, t 2} : Finset (Finset V)) ≠ {t 0, t 1} := fun h => m1 (h ▸ by simp)
  have d3 : ({t 1, t 2} : Finset (Finset V)) ≠ {t 0, t 2} := fun h => m1 (h ▸ by simp)
  rw [sh, h5, h6, Finset.sum_insert (by simp [d2, d3]), Finset.sum_insert (by simp [d1]), Finset.sum_singleton, JS_pair n01, JS_pair n02,
    JS_pair n12, Jp_listed hx T A, Jp_listed hx T A, Jp_listed hx T A]
  ring

omit hx in
/-- A list of the bases through `v`, `y` in the first one if it is a mate. -/
theorem exists_listed {v : V} {n : ℕ} (hn : numBases 𝔾 v = n + 1) (y : V) :
    ∃ (t : Fin (n + 1) → Finset V) (e : Fin (n + 1) → V), Listed x v t e ∧ (y ∈ mates 𝔾 v → e 0 = y) := by
  have hcard : (basesAt (bases 𝔾) v).card = n + 1 := hn
  obtain ⟨s, hs, hy⟩ : ∃ s ∈ basesAt (bases 𝔾) v, y ∈ mates 𝔾 v → y ∈ s := by
    by_cases h : y ∈ mates 𝔾 v
    · obtain ⟨-, s, h1, h2, h3⟩ := mate_base h
      exact ⟨s, mem_basesAt.2 ⟨h1, h2⟩, fun _ => h3⟩
    · obtain ⟨s, hs⟩ := Finset.card_pos.1 (show 0 < (basesAt (bases 𝔾) v).card by omega)
      exact ⟨s, hs, fun h' => absurd h' h⟩
  let f : Fin (n + 1) ≃ {s // s ∈ basesAt (bases 𝔾) v} := (Finset.equivFinOfCardEq hcard).symm
  let σ := Equiv.swap 0 (f.symm ⟨s, hs⟩)
  let t : Fin (n + 1) → Finset V := fun i => (f (σ i)).1
  have t0 : t 0 = s := by simp [t, σ]
  have tm : ∀ i, t i ∈ bases 𝔾 ∧ v ∈ t i := fun i => mem_basesAt.1 (f (σ i)).2
  have ex : ∀ i, ∃ e ∈ t i, e ≠ v ∧ (i = 0 → y ∈ mates 𝔾 v → e = y) := fun i => by
    by_cases h : i = 0 ∧ y ∈ mates 𝔾 v
    · obtain ⟨rfl, h⟩ := h
      exact ⟨y, t0 ▸ hy h, (mate_base h).1, fun _ _ => rfl⟩
    · obtain ⟨e, h1, h2⟩ := Finset.exists_mem_ne (by rw [(mem_bases.1 (tm i).1).card_eq]; norm_num) v
      exact ⟨e, h1, h2, fun a b => absurd ⟨a, b⟩ h⟩
  choose e e1 e2 e3 using ex
  refine ⟨t, e, ⟨fun i => (tm i).1, fun i => (tm i).2, fun r r1 r2 => ?_, ?_, e1, e2⟩, e3 0 rfl⟩
  · exact ⟨σ.symm (f.symm ⟨r, mem_basesAt.2 ⟨r1, r2⟩⟩), by simp [t]⟩
  · intro i j h; exact σ.injective (f.injective (Subtype.ext h))

end OrdinaryStars
