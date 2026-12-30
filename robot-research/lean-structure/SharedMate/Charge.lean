import SharedMate.Pattern
import JoinedStars.Charge
import SharedWinner.Main

/-!
# The shares of all rays: the charge

`sh1 x T u` (from `JoinedStars`): the share of the directions at which `u` wins one of its bases and is beaten.  The
shares sum to at least 1.  `private_le`, `centre0_le`, `centre_le`: the constants of the finite count are right.
-/

open scoped InnerProductSpace

namespace SharedMate

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

open Classical TriangleRules MeasureTheory NoFourfold StarBases PatternRule
open TakeOver (share)
open Polygon (Frame)
open JoinedStars (sh1 sh1_nonneg WinBeat winBeat_le single_two single_three single_num lossBeater_nonneg nbr mem_nbr)

/-! ### Two more numbers -/

section
open TwoStars SharedWinner

lemma arc_s : (27378112022886 / 10 ^ 14 : ℝ) < Real.arctan (3937/14019) ∧ Real.arctan (3937/14019) < 27378112022893 / 10 ^ 14 :=
  atan_bounds (l := 28083315500392 / 10 ^ 14) (r := 28083315500393 / 10 ^ 14) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [atanSum, Finset.sum_range_succ]) (by norm_num [atanSum, Finset.sum_range_succ])
lemma arc_y : (39304254649120 / 10 ^ 14 : ℝ) < Real.arctan (5577/13451) ∧ Real.arctan (5577/13451) < 39304254649127 / 10 ^ 14 :=
  atan_bounds (l := 41461601367928 / 10 ^ 14) (r := 41461601367929 / 10 ^ 14) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [atanSum, Finset.sum_range_succ]) (by norm_num [atanSum, Finset.sum_range_succ])

/-- One base, one beater. -/
lemma single_one : ∃ w, 0 < w ∧ w < Real.pi / 2 ∧ (1:ℕ) * (lossBase w / 2) + lossBeater w ≤ 0.0155524 := by
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  refine single_num 1 (z := 9514/14019) (by norm_num) (by norm_num) (by norm_num) (by norm_num) arc_s arc_y ?_
  norm_num at p1 p2 ⊢
  linarith

/-- Two bases, four beaters. -/
lemma two_4 : ∃ w, 0 < w ∧ w < Real.pi / 2 ∧ 2 * lossBase w + (4:ℕ) * lossBeater w ≤ 0.0622096 := by
  obtain ⟨w, w0, w1, h⟩ := single_one
  refine ⟨w, w0, w1, ?_⟩
  push_cast at h ⊢; linarith
end

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {z : ℕ → V}

section
variable [Fintype V]

/-- **Two bases, at most three rays that may beat**: the joint bound of `SharedWinner`. -/
lemma joint_three {G : SimpleGraph V} (hx : TakeOver.Position G x) (hc : ∀ t ∈ T, G.IsNClique 3 t) {v : V}
    (h2 : (through T v).card = 2) (h3 : beaters G T v ≤ 3) : dir.real (Event G T x v) ≤ 0.05559416 := by
  obtain ⟨t₀, ht₀⟩ := Finset.card_pos.1 (show 0 < (through T v).card by omega)
  obtain ⟨hT₀, hv₀⟩ := mem_through.1 ht₀
  obtain ⟨q, r, hq, hr, hqr, -⟩ := TakeOver.others (hc t₀ hT₀) hv₀
  have n := hx.ne_zero
  have fr : Frame (un (x v)) (un (x q)) (un (x r)) :=
    ⟨norm_un (n _), norm_un (n _), norm_un (n _), inner_un (hx.orth _ _ hq),
      inner_un (hx.orth _ _ hr), inner_un (hx.orth _ _ hqr)⟩
  have pole : ∀ w, G.Adj v w → ⟪un (x v), x w⟫_ℝ = 0 := by
    intro w hw
    rw [un, real_inner_smul_left, hx.orth _ _ hw, mul_zero]
  have base : ∀ t : {t // t ∈ through T v}, ∃ φ : ℝ, ∀ p, (∀ w ∈ t.1, w ≠ v → share p (x w) < share p (x v)) →
      ⟪p, Mates.at' (un (x q)) (un (x r)) φ⟫_ℝ ^ 2 < share p (x v) ∧
      ⟪p, Mates.at' (un (x q)) (un (x r)) (φ + Real.pi / 2)⟫_ℝ ^ 2 < share p (x v) := by
    rintro ⟨t, ht⟩
    obtain ⟨hT, hv⟩ := mem_through.1 ht
    obtain ⟨e, f, he, hf, hef, rfl⟩ := TakeOver.others (hc t hT) hv
    obtain ⟨φ, h1, h2⟩ := SharedWinner.azimuth_two fr (n e) (n f) (pole e he) (pole f hf) (hx.orth _ _ hef)
    refine ⟨φ, fun p hp => ?_⟩
    rw [← h1, ← h2]
    exact ⟨hp e (by simp) he.ne', hp f (by simp) hf.ne'⟩
  choose φ hφ using base
  have nb : ∀ u : {u // MayBeat G T v u}, ∃ θ : ℝ, ∀ p,
      share p (x u.1) = ⟪p, Mates.at' (un (x q)) (un (x r)) θ⟫_ℝ ^ 2 :=
    fun u => SharedWinner.azimuth fr (n _) (pole _ u.2.1)
  choose θ hθ using nb
  let eB : Fin 2 ≃ {t // t ∈ through T v} := ((through T v).equivFin.trans (finCongr h2)).symm
  obtain ⟨g⟩ : Nonempty ({u // MayBeat G T v u} ↪ Fin 3) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, Fintype.card_subtype]; exact h3)
  refine (measureReal_mono ?_).trans (SharedWinner.loss_three fr (fun i => φ (eB i)) (Function.extend g θ 0))
  rintro p ⟨⟨t, ht, vt, hw⟩, u, hu, hb⟩
  have h1 := hφ ⟨t, mem_through.2 ⟨ht, vt⟩⟩ p hw
  have sv := SharedWinner.share_un p (n v)
  have h1 := And.intro (h1.1.trans_eq sv) (h1.2.trans_eq sv)
  change share p (x v) < share p (x u) at hb
  rw [sv] at hb
  refine ⟨⟨eB.symm ⟨t, mem_through.2 ⟨ht, vt⟩⟩, by simpa using h1⟩, g ⟨u, hu⟩, ?_⟩
  show _ < ⟪p, Mates.at' _ _ (Function.extend g θ 0 (g ⟨u, hu⟩))⟫_ℝ ^ 2
  rw [g.injective.extend_apply, ← hθ]; exact hb
end

/-! ### Selection -/

/-- **Selection** at one direction: the proof of `NoFourfold.selection`, whose winner has the further property. -/
theorem selection_kept {G : SimpleGraph V} {f : V → ℝ} (hT : ∀ t ∈ T, t.Nonempty ∧ ∀ v ∈ t, ∀ w ∈ t, v ≠ w → G.Adj v w)
    (hf : ∀ v w, G.Adj v w → f v ≠ f w) (hG : GraphUncolourable G T) :
    ∃ v, Beaten G T f v ∧ (Shared T v ∨ ∀ t ∈ T, v ∈ t → ∀ z ∈ t, Shared T z → ¬Wins T f z) := by
  let D : Set V := {v | Wins T f v ∧
    (Shared T v ∨ ∀ t ∈ T, v ∈ t → ∀ z ∈ t, Shared T z → ¬Wins T f z)}
  have cov : ∀ {v}, Wins T f v → Covered T v := fun ⟨t, ht, hv, _⟩ => ⟨t, ht, hv⟩
  have hit : ∀ t ∈ T, ∃ v ∈ t, v ∈ D := by
    intro t ht
    obtain ⟨hne, hc⟩ := hT t ht
    by_cases hz : ∃ z ∈ t, Shared T z ∧ Wins T f z
    · obtain ⟨z, hzt, hs, hw⟩ := hz
      exact ⟨z, hzt, hw, Or.inl hs⟩
    · obtain ⟨v, hv, hm⟩ := t.exists_max_image f hne
      have hw : Wins T f v := ⟨t, ht, hv, fun w hw hwv =>
        lt_of_le_of_ne (hm w hw) (hf _ _ (hc w hw v hv hwv))⟩
      have hs : ¬Shared T v := fun hs => hz ⟨v, hv, hs, hw⟩
      refine ⟨v, hv, hw, Or.inr fun t' ht' hv' z hz' zs zw => ?_⟩
      rw [not_shared hs ht' ht hv' hv] at hz'
      exact hz ⟨z, hz', zs, zw⟩
  have key : ∀ v u, v ∈ D → u ∈ D → G.Adj v u → f v < f u →
      ∃ v, Beaten G T f v ∧ (Shared T v ∨ ∀ t ∈ T, v ∈ t → ∀ z ∈ t, Shared T z → ¬Wins T f z) := by
    intro v u hv hu hvu hlt
    refine ⟨v, ⟨hv.1, u, ⟨hvu, cov hu.1, ?_⟩, hlt⟩, hv.2⟩
    by_contra hno
    push Not at hno
    obtain ⟨⟨t, ht, hvt, hut⟩, hsh⟩ := hno
    by_cases vs : Shared T v
    · exact (hu.2.resolve_left (hsh vs)) t ht hut v hvt vs hv.1
    · by_cases us : Shared T u
      · exact (hv.2.resolve_left vs) t ht hvt u hut us hu.1
      · obtain ⟨s, hs, hvs, hw⟩ := hv.1
        rw [not_shared vs hs ht hvs hvt] at hw
        exact lt_asymm hlt (hw u hut hvu.ne')
  by_contra hno
  obtain ⟨t, ht, hm⟩ := hG D fun v hv w hw hvw => by
    rcases lt_or_gt_of_ne (hf v w hvw) with h | h
    · exact hno (key v w hv hw hvw h)
    · exact hno (key w v hw hv hvw.symm h)
  obtain ⟨v, hv, hD⟩ := hit t ht
  exact hm v hv hD

/-- **The sum of the shares** is at least `1`. -/
theorem kept_ge_one [Fintype V] (hx : TakeOver.Position (orthGraph x) x)
    (hT : ∀ t ∈ T, t.Nonempty ∧ ∀ v ∈ t, ∀ w ∈ t, v ≠ w → (orthGraph x).Adj v w) (hG : GraphUncolourable (orthGraph x) T) :
    1 ≤ ∑ v with Covered T v, dir.real (Kept x T v) := by
  have h0 : ∀ᵐ p ∂(volume : Measure E), ∀ v u, (orthGraph x).Adj v u → share p (x v) ≠ share p (x u) := by
    rw [ae_all_iff]; intro v
    rw [ae_all_iff]; intro u
    by_cases hvu : (orthGraph x).Adj v u
    · have := TakeOver.ties_null (hx.ne_zero v) (hx.ne_zero u) (hx.orth v u hvu)
      rw [ae_iff]
      simpa [hvu] using this
    · simp [hvu]
  have h : ∀ᵐ p ∂dir, p ∈ ⋃ v ∈ Finset.univ.filter (Covered T), Kept x T v := by
    filter_upwards [TakeOver.dir_ac.ae_le h0] with p hp
    obtain ⟨v, hv, hk⟩ := selection_kept (f := fun w => share p (x w)) hT hp hG
    obtain ⟨t, ht, hvt, -⟩ := hv.1
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ v, t, ht, hvt⟩)) ⟨hv, hk⟩
  have h1 : dir.real (⋃ v ∈ Finset.univ.filter (Covered T), Kept x T v) = 1 :=
    (measureReal_congr (Filter.eventuallyEqSet_univ.2 h)).trans probReal_univ
  exact h1.symm.le.trans (measureReal_biUnion_finset_le _ _)

namespace Conf
variable (H : Conf x T z)
include H

lemma pos : TakeOver.Position (orthGraph x) x := position H.rays

/-- All covered rays. -/
lemma cover_eq : T.biUnion id = P T z ∪ {z 0, z 1, z 2} := by
  ext u
  rw [mem_union_iff]
  simp only [Finset.mem_union, mem_P, Finset.mem_insert, Finset.mem_singleton]
  have c : ∀ a < 3, Covered T (z a) := fun a ha => by
    have : 0 < (through T (z a)).card := by rw [H.mult ha]; unfold mul; split_ifs <;> norm_num
    obtain ⟨t, ht⟩ := Finset.card_pos.1 this
    exact ⟨t, mem_through.1 ht⟩
  constructor
  · intro h; by_cases k : u = z 0 ∨ u = z 1 ∨ u = z 2
    · exact Or.inr k
    · push Not at k; exact Or.inl ⟨h, k⟩
  · rintro (h | rfl | rfl | rfl)
    exacts [h.1, c 0 (by norm_num), c 1 (by norm_num), c 2 (by norm_num)]

lemma centres_disj : Disjoint (P T z) {z 0, z 1, z 2} := by
  refine Finset.disjoint_left.2 fun u h1 h2 => ?_
  obtain ⟨-, k⟩ := mem_P.1 h1
  simp only [Finset.mem_insert, Finset.mem_singleton] at h2; tauto

/-- The number of extra neighbours. -/
lemma nbr_card (w : V) : (nbr x T w).card = dd x T z w + ((if Extra (orthGraph x) T w (z 0) then 1 else 0) +
    (if Extra (orthGraph x) T w (z 1) then 1 else 0) + if Extra (orthGraph x) T w (z 2) then 1 else 0) := by
  unfold nbr dd
  rw [H.cover_eq, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter H.centres_disj)]
  congr 1
  rw [Finset.card_filter, Finset.sum_insert (by simp [H.ne01, H.ne02]), Finset.sum_pair H.ne12, add_assoc]

lemma nbr_private (p : V) : (nbr x T p).card = dd x T z p + size (uu x T z p) := by
  rw [H.nbr_card, uu, size_code]

lemma nbr_centre {c : ℕ} (hc : c < 3) : (nbr x T (z c)).card = (dat x T z).nc c := by
  rw [H.nbr_card, Dat.nc, m_eq hc]
  have : ∀ a < 3, ((dat x T z).ex c a).toNat = if Extra (orthGraph x) T (z c) (z a) then 1 else 0 := fun a ha => by
    have := H.ex_iff (a := c) (b := a) hc ha
    by_cases h : Extra (orthGraph x) T (z c) (z a)
    · rw [ite_eq_left h, this.2 h]; rfl
    · rw [ite_eq_right h, Bool.eq_false_iff.2 fun k => h (this.1 k)]; rfl
  rw [this 0 (by norm_num), this 1 (by norm_num), this 2 (by norm_num)]

/-- A ray that may beat a centre: an extra neighbour, or the other one of `x`, `y` if they share a base. -/
lemma mayBeat {c : ℕ} (hc : c < 3) {u : V} (h : MayBeat (orthGraph x) T (z c) u) :
    u ∈ nbr x T (z c) ∨ (dat x T z).j = true ∧ ((c = 1 ∧ u = z 2) ∨ (c = 2 ∧ u = z 1)) := by
  obtain ⟨h1, h2, h3⟩ := h
  by_cases k : ∀ t ∈ T, z c ∈ t → u ∉ t
  · exact Or.inl (mem_nbr.2 ⟨h2, h1, k⟩)
  · right
    have su := shared_iff.1 (h3.resolve_left k).2
    push Not at k
    obtain ⟨t, ht, ct, ut⟩ := k
    have ce : u = z 0 ∨ u = z 1 ∨ u = z 2 := by
      by_contra n; push Not at n
      have := H.one u n.1 n.2.1 n.2.2; omega
    have j : z 1 ∈ t → z 2 ∈ t → (dat x T z).j = true := fun a b => decide_eq_true ⟨t, ht, a, b⟩
    have a1 := H.apart1 t ht
    have a2 := H.apart2 t ht
    interval_cases c <;> rcases ce with e | e | e <;> subst e <;> first
      | exact absurd rfl h1.ne
      | exact absurd ut (a1 ct)
      | exact absurd ut (a2 ct)
      | exact absurd ct (a1 ut)
      | exact absurd ct (a2 ut)
      | exact ⟨j ct ut, Or.inl ⟨rfl, rfl⟩⟩
      | exact ⟨j ut ct, Or.inr ⟨rfl, rfl⟩⟩

variable [Fintype V]

lemma beaters_le {c : ℕ} (hc : c < 3) : beaters (orthGraph x) T (z c) ≤ (dat x T z).nc c + if (dat x T z).j && c != 0 then 1 else 0 := by
  rw [← H.nbr_centre hc]
  unfold beaters
  split_ifs with h
  · refine (Finset.card_le_card (t := insert (z (3 - c)) (nbr x T (z c))) fun u hu => ?_).trans (Finset.card_insert_le _ _)
    rcases H.mayBeat hc (Finset.mem_filter.1 hu).2 with k | ⟨-, ⟨rfl, k⟩ | ⟨rfl, k⟩⟩
    · exact Finset.mem_insert_of_mem k
    · rw [k]; exact Finset.mem_insert_self _ _
    · rw [k]; exact Finset.mem_insert_self _ _
  · refine Finset.card_le_card fun u hu => ?_
    rcases H.mayBeat hc (Finset.mem_filter.1 hu).2 with k | ⟨j, ⟨rfl, k⟩ | ⟨rfl, k⟩⟩
    · exact k
    · rw [j] at h; exact absurd rfl h
    · rw [j] at h; exact absurd rfl h

lemma cov {c : ℕ} (hc : c < 3) : Covered T (z c) := by
  have : 0 < (through T (z c)).card := by rw [H.mult hc]; unfold mul; split_ifs <;> norm_num
  obtain ⟨t, ht⟩ := Finset.card_pos.1 this
  exact ⟨t, mem_through.1 ht⟩

/-- **A private ray.** -/
lemma private_le {p : V} (hp : p ∈ P T z) : sh1 x T p ≤ (J (dd x T z p + size (uu x T z p)) : ℝ) / 10 ^ 8 := by
  obtain ⟨hu, h0, h1, h2⟩ := mem_P.1 hp
  have ns : ¬Shared T p := fun hs => by have := shared_iff.1 hs; have := H.one p h0 h1 h2; omega
  have b := ((bounds x (orthGraph x) T H.pos H.base p hu).2.2 ns).trans (TwoStars.private_bound _)
  have c : beaters (orthGraph x) T p ≤ (nbr x T p).card := Finset.card_le_card fun u hu => by
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hu
    exact mem_nbr.2 ⟨h2, h1, h3.resolve_right fun h' => ns h'.1⟩
  rw [H.nbr_private] at c
  have c : (beaters (orthGraph x) T p : ℝ) ≤ (dd x T z p + size (uu x T z p) : ℕ) := by exact_mod_cast c
  unfold TwoStars.allow at b
  have b1 := b.trans (min_le_left _ _)
  have b2 := b.trans (min_le_right _ _)
  unfold sh1 J
  generalize dd x T z p + size (uu x T z p) = n at *
  split_ifs <;> push_cast <;> linarith

/-- Losses are nonnegative. -/
lemma loss_nonneg {c : ℕ} (hc : c < 3) {w : ℝ} (w0 : 0 < w) (w1 : w < Real.pi / 2) : 0 ≤ lossBase w ∧ 0 ≤ lossBeater w := by
  obtain ⟨t, ht, ct⟩ := H.cov hc
  have fr := (mates_all (T := T) H.pos H.base (z c)).choose_spec _ (mem_through.2 ⟨ht, ct⟩)
  exact ⟨(sh_nonneg _).trans (base_le fr.2.2.2 w0 w1), lossBeater_nonneg w0 w1 fr.2.2.2.na fr.2.2.2.nb fr.2.2.2.ab⟩

/-- The joint bound at a parameter. -/
lemma joint {c : ℕ} (hc : c < 3) {k r : ℕ} {s : ℝ} (hk : beaters (orthGraph x) T (z c) ≤ k) (hr : mul c = r)
    (h : ∃ w, 0 < w ∧ w < Real.pi / 2 ∧ (r:ℕ) * lossBase w + k * lossBeater w ≤ s) : sh1 x T (z c) ≤ s := by
  obtain ⟨w, w0, w1, hw⟩ := h
  have b := (bounds x (orthGraph x) T H.pos H.base (z c) (H.cov hc)).2.1 w w0 w1
  obtain ⟨b0, b1⟩ := H.loss_nonneg hc w0 w1
  rw [H.mult hc, hr] at b
  have := mul_le_mul_of_nonneg_right (show (beaters (orthGraph x) T (z c) : ℝ) ≤ k by exact_mod_cast hk) b1
  unfold sh1; linarith

/-- The sum bound: one beater at a time. -/
lemma each {c : ℕ} (hc : c < 3) {r : ℕ} {s : ℝ} (hr : mul c = r)
    (h : ∃ w, 0 < w ∧ w < Real.pi / 2 ∧ (r:ℕ) * (lossBase w / 2) + lossBeater w ≤ s) :
    sh1 x T (z c) ≤ (dat x T z).nc c * s + if (dat x T z).j && c != 0 then 0.0155524 else 0 := by
  obtain ⟨w, w0, w1, hw⟩ := h
  have k2 : dir.real (⋃ u ∈ nbr x T (z c), WinBeat x (through T (z c)) (z c) u) ≤ (dat x T z).nc c * s := by
    rw [← H.nbr_centre hc, ← nsmul_eq_mul, ← Finset.sum_const]
    refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun u hu => ?_)
    have a := winBeat_le (G := orthGraph x) H.pos (S := through T (z c)) (v := z c) (u := u) (fun t ht => by
      obtain ⟨h1, h2⟩ := mem_through.1 ht
      exact ⟨H.base t h1, h2⟩) (mem_nbr.1 hu).2.1 w0 w1
    rw [H.mult hc, hr] at a
    exact a.trans hw
  unfold sh1
  by_cases hj : ((dat x T z).j && c != 0) = true
  · rw [ite_eq_left hj]
    obtain ⟨j, c0⟩ := Bool.and_eq_true_iff.1 hj
    obtain ⟨t, ht, t1, t2⟩ := of_decide_eq_true j
    have c0 : c ≠ 0 := by simpa using c0
    have ct : z c ∈ t ∧ z (3 - c) ∈ t := by interval_cases c <;> first | exact absurd rfl c0 | exact ⟨t1, t2⟩ | exact ⟨t2, t1⟩
    have ne : z c ≠ z (3 - c) := H.ne hc (by omega) (by omega)
    set S := (through T (z c)).erase t with hS
    have c1 : S.card = 1 := by
      rw [hS, Finset.card_erase_of_mem (mem_through.2 ⟨ht, ct.1⟩), H.mult hc]; unfold mul; rw [ite_eq_right c0]
    have sub : Event (orthGraph x) T x (z c) ⊆
        (⋃ u ∈ nbr x T (z c), WinBeat x (through T (z c)) (z c) u) ∪ WinBeat x S (z c) (z (3 - c)) := by
      rintro p ⟨⟨s, hs, vs, hw⟩, u, hu, hlt⟩
      have hs' := mem_through.2 ⟨hs, vs⟩
      rcases H.mayBeat hc hu with k | ⟨-, k⟩
      · exact Or.inl (Set.mem_biUnion (Finset.mem_coe.2 k) ⟨⟨s, hs', hw⟩, hlt⟩)
      · have e : u = z (3 - c) := by rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
        subst e
        refine Or.inr ⟨⟨s, Finset.mem_erase.2 ⟨?_, hs'⟩, hw⟩, hlt⟩
        rintro rfl
        exact lt_asymm hlt (hw _ ct.2 ne.symm)
    refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans (add_le_add k2 ?_))
    obtain ⟨w', w0', w1', hw'⟩ := single_one
    have a := winBeat_le (G := orthGraph x) H.pos (S := S) (v := z c) (u := z (3 - c)) (fun s hs => by
      obtain ⟨h1, h2⟩ := mem_through.1 (Finset.mem_of_mem_erase hs)
      exact ⟨H.base s h1, h2⟩) (H.adj_of ht ct.1 ct.2 ne) w0' w1'
    rw [c1] at a
    exact a.trans hw'
  · rw [ite_eq_right hj, add_zero]
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans k2
    rintro p ⟨⟨s, hs, vs, hw⟩, u, hu, hlt⟩
    rcases H.mayBeat hc hu with k | ⟨j, k⟩
    · exact Set.mem_biUnion (Finset.mem_coe.2 k) ⟨⟨s, mem_through.2 ⟨hs, vs⟩, hw⟩, hlt⟩
    · refine absurd ?_ hj
      rw [j]; rcases k with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl

/-- **The share of `v`.** -/
lemma centre0_le (h4 : (dat x T z).nc 0 ≤ 4) : sh1 x T (z 0) ≤ (three ((dat x T z).nc 0) : ℝ) / 10 ^ 8 := by
  have b := H.beaters_le (c := 0) (by norm_num)
  have e := H.each (c := 0) (r := 3) (by norm_num) rfl single_three
  have f : ((dat x T z).j && (0:ℕ) != 0) = false := by simp
  rw [f] at b e
  simp only [Bool.false_eq_true, ite_false, add_zero] at b e
  have t2 := TwoStars.three_2; have t3 := TwoStars.three_3; have t4 := TwoStars.three_4
  generalize (dat x T z).nc 0 = n at *
  interval_cases n
  · simpa [three] using e
  · refine e.trans ?_; norm_num [three]
  · exact H.joint (c := 0) (by norm_num) b rfl (by push_cast; norm_num [three] at t2 ⊢; exact t2)
  · exact H.joint (c := 0) (by norm_num) b rfl (by push_cast; norm_num [three] at t3 ⊢; exact t3)
  · exact H.joint (c := 0) (by norm_num) b rfl (by push_cast; norm_num [three] at t4 ⊢; exact t4)

/-- **The share of `x` or `y`.** -/
lemma centre_le {c : ℕ} (hc : c < 3) (c0 : c ≠ 0) (h4 : (dat x T z).nc c + (if (dat x T z).j then 1 else 0) ≤ 4) :
    sh1 x T (z c) ≤ ((if (dat x T z).j then twoJ ((dat x T z).nc c) else two ((dat x T z).nc c) : ℤ) : ℝ) / 10 ^ 8 := by
  have b := H.beaters_le hc
  have m2 : mul c = 2 := by unfold mul; rw [ite_eq_right c0]
  have e := H.each hc (r := 2) m2 single_two
  have f : (c != 0) = true := by simpa using c0
  have J3 : beaters (orthGraph x) T (z c) ≤ 3 → sh1 x T (z c) ≤ 0.05559416 := fun h =>
    joint_three H.pos H.base (by rw [H.mult hc, m2]) h
  have J4 : beaters (orthGraph x) T (z c) ≤ 4 → sh1 x T (z c) ≤ 0.0622096 := fun h => H.joint hc h m2 two_4
  rw [f, Bool.and_true] at b e
  generalize (dat x T z).nc c = n at *
  generalize (dat x T z).j = j at *
  cases j
  · simp only [Bool.false_eq_true, ite_false, add_zero] at *
    interval_cases n
    · simpa [two] using e
    · refine e.trans ?_; norm_num [two]
    · refine e.trans ?_; norm_num [two]
    · refine (J3 b).trans ?_; norm_num [two]
    · refine (J4 b).trans ?_; norm_num [two]
  · simp only [ite_true] at *
    have : n ≤ 3 := by omega
    interval_cases n
    · refine e.trans ?_; norm_num [twoJ]
    · refine e.trans ?_; norm_num [twoJ]
    · refine (J3 b).trans ?_; norm_num [twoJ]
    · refine (J4 b).trans ?_; norm_num [twoJ]

/-- **The shares sum to at least `1`**, also with the smaller events. -/
lemma one_le (hG : GraphUncolourable (orthGraph x) T) :
    1 ≤ dir.real (Kept x T (z 0)) + dir.real (Kept x T (z 1)) + dir.real (Kept x T (z 2)) + ∑ p ∈ P T z, dir.real (Kept x T p) := by
  have h1 := kept_ge_one H.pos (T := T) (fun t ht =>
    ⟨Finset.card_pos.1 (by rw [(H.base t ht).card_eq]; norm_num), fun v hv w hw hvw =>
      (H.base t ht).isClique hv hw hvw⟩) hG
  have e : Finset.univ.filter (Covered T) = P T z ∪ {z 0, z 1, z 2} := by
    rw [← H.cover_eq]; ext u; rw [mem_union_iff]; simp
  rw [e, Finset.sum_union H.centres_disj, Finset.sum_insert (by simp [H.ne01, H.ne02]), Finset.sum_pair H.ne12] at h1
  linarith

lemma kept_le (u : V) : dir.real (Kept x T u) ≤ sh1 x T u := measureReal_mono fun _ h => h.1

lemma deg_private (p : V) : deg x T p = dd x T z p + size (uu x T z p) := H.nbr_private p

/-- **The contradiction**, given the angular estimate where it is used. -/
theorem absurd_of (hG : GraphUncolourable (orthGraph x) T)
    (W : (dat x T z).wing = true → dir.real (Kept x T (z 0)) +
      ∑ u ∈ ((through T (z 0)).biUnion id).erase (z 0), dir.real (Kept x T u) ≤
      0.0561595 - 0.0055 + ∑ u ∈ ((through T (z 0)).biUnion id).erase (z 0),
        (TwoStars.allow (deg x T u) + 0.0017 * ((2 - deg x T u : ℕ) : ℝ))) : False := by
  have t := H.total hG
  have v := H.valid hG
  have one := H.one_le hG
  simp only [Dat.valid, Bool.and_eq_true] at v
  have k0 := (Nat.le_of_ble_eq_true v.1.1.1.1.1.1.1)
  have k1 := Nat.le_of_ble_eq_true v.1.1.1.1.1.1.2
  have k2 := Nat.le_of_ble_eq_true v.1.1.1.1.1.2
  have nk : ∀ c < 3, (dat x T z).nc c + (if (dat x T z).j && c != 0 then 1 else 0) ≤ (dat x T z).kc c := by
    intro c hc
    unfold Dat.nc Dat.kc
    cases (dat x T z).ex c 0 <;> cases (dat x T z).ex c 1 <;> cases (dat x T z).ex c 2 <;> simp <;> omega
  have c1 := (H.kept_le (z 1)).trans (H.centre_le (c := 1) (by norm_num) (by norm_num) (by simpa using (nk 1 (by norm_num)).trans k1))
  have c2 := (H.kept_le (z 2)).trans (H.centre_le (c := 2) (by norm_num) (by norm_num) (by simpa using (nk 2 (by norm_num)).trans k2))
  have t := (Int.cast_lt (R := ℝ)).2 t
  have cj : (((if (dat x T z).j then twoJ ((dat x T z).nc 1) + twoJ ((dat x T z).nc 2) else two ((dat x T z).nc 1) + two ((dat x T z).nc 2) : ℤ)) : ℝ) =
      ((if (dat x T z).j then twoJ ((dat x T z).nc 1) else two ((dat x T z).nc 1) : ℤ) : ℝ) +
      ((if (dat x T z).j then twoJ ((dat x T z).nc 2) else two ((dat x T z).nc 2) : ℤ) : ℝ) := by
    split_ifs <;> push_cast <;> rfl
  unfold Dat.const at t
  push_cast [-Int.cast_ite] at t
  rw [cj] at t
  have k0 := (nk 0 (by norm_num)).trans k0
  clear cj nk v
  generalize ((if (dat x T z).j then twoJ ((dat x T z).nc 1) else two ((dat x T z).nc 1) : ℤ) : ℝ) = C1 at c1 t
  generalize ((if (dat x T z).j then twoJ ((dat x T z).nc 2) else two ((dat x T z).nc 2) : ℤ) : ℝ) = C2 at c2 t
  have pr : ∀ p ∈ P T z, dir.real (Kept x T p) ≤ (J (dd x T z p + size (uu x T z p)) : ℝ) / 10 ^ 8 := fun p hp =>
    (H.kept_le p).trans (H.private_le hp)
  cases hw : (dat x T z).wing
  · have c0 := (H.kept_le (z 0)).trans (H.centre0_le (by simpa using k0))
    have s := Finset.sum_le_sum pr
    rw [← Finset.sum_div] at s
    have e : ∀ p, (((dat x T z).cost (hh T z p) (uu x T z p) (dd x T z p) : ℤ) : ℝ) = J (dd x T z p + size (uu x T z p)) := fun p => by
      unfold Dat.cost; rw [hw]; simp
    simp only [hw, e] at t
    norm_num at t
    linarith
  · have w := W hw
    have nc2 : (dat x T z).nc 0 = 2 := by
      unfold Dat.wing at hw
      simpa using (Bool.and_eq_true_iff.1 hw).2
    have m : ((through T (z 0)).biUnion id).erase (z 0) = (P T z).filter fun p => hh T z p = 1 := by
      ext u
      simp only [Finset.mem_erase, Finset.mem_biUnion, id, Finset.mem_filter]
      constructor
      · rintro ⟨h0, t, ht, ut⟩
        obtain ⟨ht, zt⟩ := mem_through.1 ht
        have hu : u ∈ P T z := mem_P.2 ⟨⟨t, ht, ut⟩, h0, fun h => H.apart1 t ht zt (h ▸ ut), fun h => H.apart2 t ht zt (h ▸ ut)⟩
        refine ⟨hu, ?_⟩
        rw [H.hh_eq hu ht ut]
        rcases H.gb_cases ht with h | h | h | h | h
        exacts [absurd zt h.2.1, h.1, absurd zt h.2.1, absurd zt h.2.1, absurd zt h.2.1]
      · rintro ⟨hu, h⟩
        obtain ⟨t, ht, ut, zt⟩ := (bit_h (T := T) (z := z) (p := u) (show 0 < 3 by norm_num)).1 (by rw [h]; decide)
        exact ⟨P_ne hu (by norm_num), t, mem_through.2 ⟨ht, zt⟩, ut⟩
    rw [m] at w
    have al : ∀ n : ℕ, TwoStars.allow n ≤ (J n : ℝ) / 10 ^ 8 := fun n => by
      unfold TwoStars.allow J
      split_ifs
      · refine (min_le_left _ _).trans (le_of_eq ?_); push_cast; ring
      · refine (min_le_right _ _).trans (le_of_eq ?_); push_cast; ring
    have e : ∀ p, (((dat x T z).cost (hh T z p) (uu x T z p) (dd x T z p) : ℤ) : ℝ) = J (deg x T p) +
        if hh T z p = 1 then 170000 * ((2 - deg x T p : ℕ) : ℝ) else 0 := fun p => by
      unfold Dat.cost; rw [hw, ← H.deg_private]
      by_cases h : hh T z p = 1 <;> simp [h]
    simp only [hw, e, nc2] at t
    rw [Finset.sum_add_distrib, ← Finset.sum_filter] at t
    have s2 := Finset.sum_le_sum (s := (P T z).filter fun p => ¬hh T z p = 1) fun p hp => pr p (Finset.mem_filter.1 hp).1
    simp only [← H.deg_private] at s2
    rw [← Finset.sum_filter_add_sum_filter_not (P T z) (fun p => hh T z p = 1)] at one t
    rw [Finset.sum_add_distrib] at w
    have s1 := Finset.sum_le_sum (s := (P T z).filter fun p => hh T z p = 1) fun p _ => al (deg x T p)
    rw [← Finset.sum_div] at s1 s2
    rw [← Finset.mul_sum] at t w
    norm_num [three] at t
    linarith

end Conf
end SharedMate
