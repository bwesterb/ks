import ReflectedRepairs.Reflect

/-!
# Paying for the private rays (math-model 046, section 3)

`pay m = V(m) - R [m = 1]`: what a private ray with `m` extra neighbours pays in (2).  `need t`: what is missing in the
base `t`, if it has only one private ray, this has one extra neighbour, and its raw loss `d` is below `R`.
`base_pay`: the private rays of a base.  `centre_pay`: a centre pays half of `need` for each of its bases.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace ReflectedRepairs

open Classical TriangleRules
open NoFourfold (Covered Shared through Extra)
open FlatBudget TakeOver PatternRule
open TwoWinners (Winner)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

/-- What a private ray pays in (2). -/
noncomputable def pay (m : ℕ) : ℝ := vv m - if m = 1 then 71000 else 0

lemma mass_star_le (v : V) : mass (Star G T x v) ≤ mass (Lo G T x v) := mass_mono fun _ h => h.1

lemma blk_empty (v : V) : blk G T v ∅ = ext G T v := by simp [blk]

lemma lo_private (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) {v : V}
    (pv : (through T v).card = 1) : mass (Lo G T x v) ≤ vv (ext G T v).card := by
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 pv
  have tv : t ∈ through T v := by rw [ht]; simp
  have sub : Lo G T x v ⊆ LF x v {t} (ext G T v) := by
    rintro p ⟨s, hs, hw, u, hu, hb⟩
    have := (counts_mem hT hL hs).1 hu
    rw [ht, Finset.mem_singleton] at hs; subst hs
    rw [ht, Finset.erase_singleton, blk_empty] at this
    exact ⟨⟨s, by simp, hw⟩, u, this, hb⟩
  have b := lf_vv hx (cl hT t tv).1 (cl hT t tv).2 (U := ext G T v) fun u hu => (mem_ext.1 hu).1.1
  have := mass_mono sub
  unfold mass at *
  linarith

lemma dl_nonneg (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) {v : V}
    (pv : (through T v).card = 1) (h1 : (ext G T v).card = 1) : 0 ≤ dl G T x v := by
  have := lo_private hx hT hL pv
  rw [h1] at this; norm_num [vv] at this
  unfold dl; linarith

/-- (7): the private ray `a` with the private mate `v`, which has one extra neighbour. -/
lemma save_private (hR : ReflectionBounds) (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T)
    {a v : V} {t : Finset V} (ht : t ∈ through T a) (hv : v ∈ t) (hva : v ≠ a) (pa : (through T a).card = 1)
    (pv : (through T v).card = 1) (hz : (ext G T v).card = 1) :
    2 * mass (Star G T x a) ≤ mass (Lo G T x a) + (ext G T a).card * (dl G T x v + 25000) ∧
    (dl G T x v < 71000 →
      2 * mass (Star G T x a) ≤ mass (Lo G T x a) + (ext G T a).card * (dl G T x v + 400) ∧
      2 * mass (Star G T x a) ≤ mass (Lo G T x a) + (2 * dl G T x v + 160000)) := by
  obtain ⟨z, hz⟩ := Finset.card_eq_one.1 hz
  have s := step hx hT ht hv hva pv hz
  have b := bad_part hR hx hT hL ht hv hva pv hz
  rw [on_private ht pa] at s b
  rw [through_one pa ht, Finset.erase_singleton, blk_empty] at b
  rw [Set.inter_eq_left.2 (fun p h => h.1)] at s
  refine ⟨by linarith [b.1], fun h => ⟨by linarith [(b.2 h).1], by linarith [(b.2 h).2]⟩⟩

lemma vv_ge {m : ℕ} (h : 2 ≤ m) : (311048 : ℝ) ≤ vv m := by
  have := vv_mono h; have : 311048 ≤ vv m := by simpa [vv] using this
  exact_mod_cast this

/-- Two private rays of a base are within their payment. -/
theorem pair_pay (hR : ReflectionBounds) (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T)
    {a v : V} {t : Finset V} (ha : t ∈ through T a) (hv : t ∈ through T v) (hva : v ≠ a) (pa : (through T a).card = 1)
    (pv : (through T v).card = 1) :
    mass (Star G T x a) + mass (Star G T x v) ≤ pay (ext G T a).card + pay (ext G T v).card := by
  have one : ∀ a v : V, t ∈ through T a → t ∈ through T v → v ≠ a → (through T a).card = 1 → (through T v).card = 1 →
      (ext G T v).card = 1 → (ext G T a).card ≠ 1 →
      mass (Star G T x a) + mass (Star G T x v) ≤ pay (ext G T a).card + pay (ext G T v).card := by
    intro a v ha hv hva pa pv hz h1
    have f := save_private hR hx hT hL ha (mem_through.1 hv).2 hva pa pv hz
    have la := lo_private hx hT hL pa
    have sa := mass_star_le (G := G) (T := T) (x := x) a
    have sv := mass_star_le (G := G) (T := T) (x := x) v
    have ld : mass (Lo G T x v) = 155524 - dl G T x v := by unfold dl; ring
    have e : pay (ext G T v).card = 84524 := by rw [hz]; norm_num [pay, vv]
    have e' : pay (ext G T a).card = vv (ext G T a).card := by simp [pay, h1]
    rw [e, e']
    rcases le_or_gt 71000 (dl G T x v) with hd | hd
    · linarith
    · rcases Nat.lt_or_ge (ext G T a).card 1 with h0 | h0
      · have := always (x := x) (G := G) hv (mem_through.1 ha).2 hva.symm pv pa (Finset.card_eq_zero.1 (by omega))
        rw [this]
        have : mass (∅ : Set E) = 0 := by simp [mass]
        linarith
      · have := vv_ge (show 2 ≤ (ext G T a).card by omega)
        linarith [(f.2 hd).2]
  by_cases h1 : (ext G T a).card = 1 <;> by_cases h2 : (ext G T v).card = 1
  · have f := save_private hR hx hT hL ha (mem_through.1 hv).2 hva pa pv h2
    have g := save_private hR hx hT hL hv (mem_through.1 ha).2 hva.symm pv pa h1
    have sa := mass_star_le (G := G) (T := T) (x := x) a
    have sv := mass_star_le (G := G) (T := T) (x := x) v
    have l1 : mass (Lo G T x v) = 155524 - dl G T x v := by unfold dl; ring
    have l2 : mass (Lo G T x a) = 155524 - dl G T x a := by unfold dl; ring
    rw [h1] at f
    rw [h2] at g
    rw [h1, h2]
    have e : pay 1 = 84524 := by norm_num [pay, vv]
    rw [e]
    push_cast at f g
    rcases le_or_gt 71000 (dl G T x v) with hd | hd
    · rcases le_or_gt 71000 (dl G T x a) with hd' | hd'
      · linarith
      · linarith [f.1, (g.2 hd').1]
    · linarith [g.1, (f.2 hd).1]
  · linarith [one v a hv ha hva.symm pv pa h1 h2]
  · exact one a v ha hv hva pa pv h2 h1
  · have la := lo_private hx hT hL pa
    have lv := lo_private hx hT hL pv
    have sa := mass_star_le (G := G) (T := T) (x := x) a
    have sv := mass_star_le (G := G) (T := T) (x := x) v
    simp only [pay, h1, h2, ite_false, sub_zero]
    linarith

/-- The only private ray of the base `t`, if it has one extra neighbour. -/
noncomputable def lone (G : SimpleGraph V) (T : Finset (Finset V)) (t : Finset V) : Finset V :=
  t.filter fun v => (through T v).card = 1 ∧ (ext G T v).card = 1 ∧ ∀ u ∈ t, u ≠ v → (through T u).card ≠ 1

/-- What is missing in the base `t`. -/
noncomputable def need (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (t : Finset V) : ℝ :=
  ∑ v ∈ lone G T t, max (71000 - dl G T x v) 0

lemma need_nonneg (t : Finset V) : 0 ≤ need G T x t := Finset.sum_nonneg fun _ _ => le_max_right _ _

/-- **The private rays of one base.** -/
theorem base_pay (hR : ReflectionBounds) (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T)
    {t : Finset V} (ht : t ∈ T) :
    ∑ v ∈ t with (through T v).card = 1, mass (Star G T x v) ≤
      ∑ v ∈ t with (through T v).card = 1, pay (ext G T v).card + need G T x t := by
  set S := t.filter fun v => (through T v).card = 1 with hS
  have mS : ∀ v, v ∈ S ↔ v ∈ t ∧ (through T v).card = 1 := fun v => by rw [hS, Finset.mem_filter]
  have thr : ∀ v ∈ S, t ∈ through T v := fun v hv => mem_through.2 ⟨ht, ((mS v).1 hv).1⟩
  have pair : ∀ a ∈ S, ∀ v ∈ S, v ≠ a →
      mass (Star G T x a) + mass (Star G T x v) ≤ pay (ext G T a).card + pay (ext G T v).card := fun a ha v hv hva =>
    pair_pay hR hx hT hL (thr a ha) (thr v hv) hva ((mS a).1 ha).2 ((mS v).1 hv).2
  have n0 := need_nonneg (G := G) (T := T) (x := x) t
  have c3 : S.card ≤ 3 := by rw [← (hT t ht).card_eq]; exact Finset.card_filter_le _ _
  have : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases this with h | h | h | h
  · rw [Finset.card_eq_zero.1 h]; simpa using n0
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h
    have vS : v ∈ S := by rw [hv]; simp
    obtain ⟨vt, pv⟩ := (mS v).1 vS
    rw [hv, Finset.sum_singleton, Finset.sum_singleton]
    have s := mass_star_le (G := G) (T := T) (x := x) v
    by_cases h1 : (ext G T v).card = 1
    · have : v ∈ lone G T t := by
        refine Finset.mem_filter.2 ⟨vt, pv, h1, fun u hu huv hpu => huv ?_⟩
        have := (mS u).2 ⟨hu, hpu⟩
        rwa [hv, Finset.mem_singleton] at this
      have := Finset.single_le_sum (f := fun v => max (71000 - dl G T x v) 0) (fun _ _ => le_max_right _ _) this
      have g : 71000 - dl G T x v ≤ need G T x t := (le_max_left _ _).trans this
      rw [h1]
      have e : pay 1 = 84524 := by norm_num [pay, vv]
      rw [e]; unfold dl at g; linarith
    · have := lo_private hx hT hL pv
      simp only [pay, h1, ite_false, sub_zero]; linarith
  · obtain ⟨a, b, hab, e⟩ := Finset.card_eq_two.1 h
    have := pair a (by rw [e]; simp) b (by rw [e]; simp) hab.symm
    rw [e, Finset.sum_pair hab, Finset.sum_pair hab]; linarith
  · obtain ⟨a, b, c, hab, hac, hbc, e⟩ := Finset.card_eq_three.1 h
    have h1 := pair a (by rw [e]; simp) b (by rw [e]; simp) hab.symm
    have h2 := pair a (by rw [e]; simp) c (by rw [e]; simp) hac.symm
    have h3 := pair b (by rw [e]; simp) c (by rw [e]; simp) hbc.symm
    have s : ∀ f : V → ℝ, ∑ v ∈ ({a, b, c} : Finset V), f v = f a + (f b + f c) := fun f => by
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
    rw [e, s, s]; linarith

/-! ### Centres -/

/-- The saving at the centre `a` from replacing it when it wins only `t`. -/
noncomputable def sav (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (a : V) (t : Finset V) : ℝ :=
  mass (On G T x a t) - mass (Star G T x a ∩ On G T x a t)

lemma sav_nonneg (a : V) (t : Finset V) : 0 ≤ sav G T x a t := sub_nonneg.2 (mass_mono Set.inter_subset_right)

lemma star_sav {a : V} {s t : Finset V} (hst : s ≠ t) (hs : s ∈ through T a) :
    mass (Star G T x a) + sav G T x a s + sav G T x a t ≤ mass (Lo G T x a) := by
  have e : ∀ t, mass (On G T x a t \ Star G T x a) = sav G T x a t := by
    intro t
    have := measureReal_sdiff_add_inter (μ := dir) (s := On G T x a t) (m_star (G := G) (T := T) (x := x) a)
    unfold sav mass; rw [Set.inter_comm (Star G T x a)]; linarith
  have d1 : Disjoint (On G T x a s \ Star G T x a) (On G T x a t \ Star G T x a) := Set.disjoint_left.2
    fun p h h' => hst (h'.1.2.2 s hs h.1.2.1)
  have d2 : Disjoint (Star G T x a) (On G T x a s \ Star G T x a ∪ On G T x a t \ Star G T x a) := Set.disjoint_left.2
    fun p h h' => h'.elim (fun h' => h'.2 h) fun h' => h'.2 h
  have m1 := (m_on (G := G) (T := T) (x := x) a s).diff (m_star (G := G) (T := T) (x := x) a)
  have m2 := (m_on (G := G) (T := T) (x := x) a t).diff (m_star (G := G) (T := T) (x := x) a)
  have := mass_mono (S := Star G T x a ∪ (On G T x a s \ Star G T x a ∪ On G T x a t \ Star G T x a))
    (S' := Lo G T x a) (by rintro p (h | h | h); exacts [h.1, h.1.1, h.1.1])
  rw [← e s, ← e t]
  refine le_trans (le_of_eq ?_) this
  unfold mass; rw [measureReal_union d2 (m1.union m2), measureReal_union d1 m2]; ring

/-- (8): the base `t` of the centre `a` has only one private ray. -/
theorem request (hR : ReflectionBounds) (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T)
    {a : V} {s t : Finset V} (hst : s ≠ t) (h : through T a = {s, t}) :
    need G T x t = 0 ∨ ∃ d, 0 ≤ d ∧ d ≤ 71000 ∧ need G T x t = 71000 - d ∧ (mt T t a).card = 1 ∧
      mass (Lo G T x a) - vv ((ext G T a).card + 1) - ((ext G T a).card + (mt T s a).card) * (d + 400) ≤
        2 * sav G T x a t := by
  have hs : s ∈ through T a := by rw [h]; simp
  have ht : t ∈ through T a := by rw [h]; simp
  have ca : (through T a).card = 2 := by rw [h, Finset.card_pair hst]
  obtain ⟨tT, hat⟩ := mem_through.1 ht
  by_cases hl : lone G T t = ∅
  · left; simp [need, hl]
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hl
  obtain ⟨vt, pv, ev, uv'⟩ := Finset.mem_filter.1 hv
  have hva : v ≠ a := by rintro rfl; omega
  have e : lone G T t = {v} := Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun u hu => by
    by_contra huv
    exact uv' u (Finset.mem_filter.1 hu).1 huv (Finset.mem_filter.1 hu).2.1⟩
  have en : need G T x t = max (71000 - dl G T x v) 0 := by simp [need, e]
  rcases le_or_gt 71000 (dl G T x v) with hd | hd
  · left; rw [en]; exact max_eq_right (by linarith)
  right
  obtain ⟨w, h1, h2, et⟩ := TakeOver.third (hT t tT) hat vt hva.symm
  have wt : w ∈ t := by rw [et]; simp
  have sw : Shared T w := by
    have := uv' w wt h2.ne'
    have c : 1 ≤ (through T w).card := covered_iff.1 ⟨t, tT, wt⟩
    exact shared_iff.2 (by omega)
  have mt1 : mt T t a = {w} := by
    ext u; rw [mem_mt, Finset.mem_singleton]
    constructor
    · rintro ⟨g1, g2, g3⟩
      rw [et] at g2; simp only [Finset.mem_insert, Finset.mem_singleton] at g2
      rcases g2 with rfl | rfl | rfl
      · exact absurd rfl g1
      · have := shared_iff.1 g3; omega
      · rfl
    · rintro rfl; exact ⟨h1.ne', wt, sw⟩
  obtain ⟨z, hz⟩ := Finset.card_eq_one.1 ev
  have st := step hx hT ht vt hva pv hz
  have bp := (bad_part hR hx hT hL ht vt hva pv hz).2 hd
  have et' : (through T a).erase t = {s} := by
    rw [h, Finset.pair_comm, Finset.erase_insert (by simpa using hst.symm)]
  have cb : (blk G T a ((through T a).erase t)).card = (ext G T a).card + (mt T s a).card := by
    rw [card_blk hL (Finset.erase_subset _ _), et', Finset.sum_singleton]
  rw [cb] at bp
  refine ⟨dl G T x v, dl_nonneg hx hT hL pv ev, hd.le, by rw [en]; exact max_eq_left (by linarith), by rw [mt1]; simp, ?_⟩
  -- winning the other base
  have sub : Lo G T x a ⊆ On G T x a t ∪ LF x a {s} (blk G T a {t}) := by
    rintro p ⟨r, hr, hw, u, hu, hb⟩
    by_cases ws : WinsAt x p s a
    · refine Or.inr ⟨⟨s, by simp, ws⟩, u, ?_, hb⟩
      have hr' := hr
      have hu' := (counts_mem hT hL hr).1 hu
      rw [h, Finset.mem_insert, Finset.mem_singleton] at hr'
      rcases hr' with rfl | rfl
      · rwa [h, Finset.erase_insert (by simpa using hst)] at hu'
      · -- a mate in `s` does not beat a winner of `s`
        rw [et'] at hu'
        rcases Finset.mem_union.1 hu' with g | g
        · exact Finset.mem_union_left _ g
        · rw [Finset.singleton_biUnion] at g
          obtain ⟨g1, g2, -⟩ := mem_mt.1 g
          exact absurd hb (ws u g2 g1).le.not_gt
    · left
      have hr' := hr
      rw [h, Finset.mem_insert, Finset.mem_singleton] at hr'
      have : r = t := hr'.resolve_left fun e => ws (e ▸ hw)
      subst this
      refine ⟨⟨r, hr, hw, u, hu, hb⟩, hw, fun q hq hqw => ?_⟩
      rw [h, Finset.mem_insert, Finset.mem_singleton] at hq
      exact hq.resolve_left fun e => ws (e ▸ hqw)
  have cc : (blk G T a {t}).card = (ext G T a).card + 1 := by
    rw [card_blk hL (Finset.singleton_subset_iff.2 ht), Finset.sum_singleton, mt1, Finset.card_singleton]
  have lv := lf_vv hx (cl hT s hs).1 (cl hT s hs).2 (U := blk G T a {t})
    fun u hu => adj_blk hT (Finset.singleton_subset_iff.2 ht) hu
  rw [cc] at lv
  have m1 := (mass_mono sub).trans (mass_union _ _)
  have m2 : mass (LF x a {s} (blk G T a {t})) ≤ vv ((ext G T a).card + 1) := by unfold mass; linarith
  have := bp.1
  push_cast at this
  unfold sav; linarith

/-- `U` for two numbers of centre mates in any order. -/
def us (i j m : ℕ) : ℕ := uu (max i j) (min i j) m
/-- `U⁺` for two numbers of centre mates in any order. -/
def ups (i j m : ℕ) : ℕ := uplus (max i j) (min i j) m

lemma us_comm (i j m : ℕ) : us i j m = us j i m := by unfold us; rw [max_comm, min_comm]
lemma ups_comm (i j m : ℕ) : ups i j m = ups j i m := by unfold ups; rw [max_comm, min_comm]
lemma ups_ge (i j m : ℕ) : us i j m ≤ ups i j m := Nat.le_add_right _ _

lemma uu_big {a b m : ℕ} (h : 4 ≤ m + a + b) : uu a b m = (m + a + b) * 155524 := by
  unfold uu; split <;> first | omega | rfl

/-- The numerical part of (9), at `d = R`. -/
lemma nine {m z : ℕ} (hz : z ≤ 2) (h : m + z ≠ 0) : vv (m + 1) + (m + z) * 71400 ≤ us 1 z m := by
  by_cases h4 : 4 ≤ m + 1 + z
  · have : us 1 z m = (m + 1 + z) * 155524 := by
      unfold us
      rcases Nat.le_total 1 z with h | h
      · rw [max_eq_right h, min_eq_left h, uu_big (by omega)]; ring
      · rw [max_eq_left h, min_eq_right h, uu_big (by omega)]
    rw [this]; unfold vv
    rcases Nat.lt_or_ge m 1 with h1 | h1
    · omega
    · rw [min_eq_right (by omega)]; omega
  · have : m ≤ 2 := by omega
    interval_cases z <;> interval_cases m <;> first | omega | decide

/-- **(9)**, and its use: a centre pays half of what is missing in each of its bases. -/
theorem centre_pay (hR : ReflectionBounds) (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T)
    {a : V} {s t : Finset V} (hst : s ≠ t) (h : through T a = {s, t})
    (hU : mass (Lo G T x a) ≤ us (mt T s a).card (mt T t a).card (ext G T a).card) :
    mass (Star G T x a) + need G T x s / 2 + need G T x t / 2 ≤
      ups (mt T s a).card (mt T t a).card (ext G T a).card := by
  have hs : s ∈ through T a := by rw [h]; simp
  have ht : t ∈ through T a := by rw [h]; simp
  have sh : Shared T a := shared_iff.2 (by rw [h, Finset.card_pair hst])
  have c2 : ∀ r ∈ through T a, (mt T r a).card ≤ 2 := fun r hr => by
    rw [card_mt hr sh]; have := card_sharedIn_le hT (mem_through.1 hr).1; omega
  have q1 := request hR hx hT hL hst h
  have q2 := request hR hx hT hL hst.symm (h.trans (Finset.pair_comm _ _))
  have sv := star_sav (G := G) (x := x) hst hs
  have s1 := sav_nonneg (G := G) (T := T) (x := x) a s
  have s2 := sav_nonneg (G := G) (T := T) (x := x) a t
  have i2 := c2 s hs
  have j2 := c2 t ht
  have up : (us (mt T s a).card (mt T t a).card (ext G T a).card : ℝ) ≤
    ups (mt T s a).card (mt T t a).card (ext G T a).card := by exact_mod_cast ups_ge _ _ _
  generalize (mt T s a).card = i at *
  generalize (mt T t a).card = j at *
  generalize (ext G T a).card = m at *
  generalize mass (Lo G T x a) = P at *
  -- the two forms of a request
  have key : ∀ i j : ℕ, i ≤ 2 → ∀ n S : ℝ, (n = 0 ∨ ∃ d, 0 ≤ d ∧ d ≤ 71000 ∧ n = 71000 - d ∧ j = 1 ∧
      P - vv (m + 1) - ((m:ℝ) + i) * (d + 400) ≤ 2 * S) → 0 ≤ S →
      n = 0 ∨ (n ≤ 71000 ∧ j = 1 ∧ (m + i = 0 ∨ P + n - us i j m ≤ 2 * S)) := by
    rintro i j hi n S (h | ⟨d, d0, d1, rfl, rfl, h⟩) hS
    · exact Or.inl h
    · refine Or.inr ⟨by linarith, rfl, ?_⟩
      by_cases h0 : m + i = 0
      · exact Or.inl h0
      right
      have := nine hi h0
      rw [us_comm 1 i] at this
      have n9 : (vv (m + 1) : ℝ) + (m + i) * 71400 ≤ us i 1 m := by exact_mod_cast this
      have k : (1:ℝ) ≤ m + i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      nlinarith [mul_nonneg (sub_nonneg.2 k) (sub_nonneg.2 d1)]
  have k1 := key i j i2 _ _ q1 s2
  have k2 := key j i j2 _ _ q2 s1
  rw [us_comm j i] at k2
  have special : m = 0 → i + j = 1 → (us i j m : ℝ) + 35500 ≤ ups i j m := by
    rintro rfl hij
    have : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [us, ups, uplus, uu]
  rcases k1 with k1 | ⟨n1, rfl, k1 | k1⟩ <;> rcases k2 with k2 | ⟨n2, rfl, k2 | k2⟩
  · linarith
  · have := special (by omega) (by omega); linarith
  · linarith
  · have := special (by omega) (by omega); linarith
  · omega
  · omega
  · linarith
  · omega
  · linarith

end ReflectedRepairs
