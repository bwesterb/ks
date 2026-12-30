import ReflectedRepairs.Replace
import EndpointCaps.Unequal
import TwoStars.Numbers
import TakeOver.General

/-!
# From replacements to shares of the sphere (math-model 046, sections 1 and 2)

`Avail G T x p v`: `v` is available at the direction `p`; `Star G T x v`: the directions at which `v` is a beaten
winner and not replaced.  `cover_star`: inequality (5).  `half`: the effect of the reflection.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace ReflectedRepairs

open Classical TriangleRules
open NoFourfold (Covered Shared through Extra)
open FlatBudget TakeOver PatternRule
open TwoWinners (Winner)
open Polygon (Frame)
open StarBases (refl un)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

lemma ex_eq (v : V) : ex G T v = (ext G T v).card := rfl

/-- The strength at the direction `p`. -/
noncomputable def str (x : V → E) (p : E) (v : V) : ℝ := share p (x v)

/-- `v` is available at `p`: private, with no extra neighbour, or with one that does not stand in the way. -/
def Avail (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (p : E) (v : V) : Prop :=
  (through T v).card = 1 ∧ ∀ z ∈ ext G T v, Clear (x v) (x z) p

/-- The directions at which `v` is a beaten winner that is not replaced. -/
def Star (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (v : V) : Set E :=
  {p | p ∈ Lo G T x v ∧ ¬Replaced T (str x p) (Avail G T x p) v}

omit [Fintype V] in
/-- A winner has more than a third of the direction. -/
lemma third (hx : TakeOver.Position G x) {t : Finset V} (ht : G.IsNClique 3 t) {v : V} (hv : v ∈ t) {p : E}
    (hw : WinsAt x p t v) : ‖p‖ ^ 2 < 3 * share p (x v) := by
  obtain ⟨q, r, h1, h2, h3, h4⟩ := TakeOver.others ht hv
  have fr : Frame (un (x v)) (un (x q)) (un (x r)) := ⟨StarBases.norm_un (hx.ne_zero _), StarBases.norm_un (hx.ne_zero _),
    StarBases.norm_un (hx.ne_zero _), StarBases.inner_un (hx.orth _ _ h1), StarBases.inner_un (hx.orth _ _ h2),
    StarBases.inner_un (hx.orth _ _ h3)⟩
  have s := fr.norm_sq p
  rw [← Polygon.share_un, ← Polygon.share_un, ← Polygon.share_un] at s
  have a := hw q (by rw [h4]; simp) h1.ne'
  have b := hw r (by rw [h4]; simp) h2.ne'
  linarith

omit [Fintype V] in
lemma ties_ae (hx : TakeOver.Position G x) [Finite V] :
    ∀ᵐ p ∂dir, ∀ v u, G.Adj v u → str x p v ≠ str x p u := by
  suffices h : ∀ᵐ p ∂(volume : Measure E), ∀ v u, G.Adj v u → str x p v ≠ str x p u from dir_ac.ae_le h
  rw [ae_all_iff]; intro v
  rw [ae_all_iff]; intro u
  by_cases hvu : G.Adj v u
  · have := ties_null (hx.ne_zero v) (hx.ne_zero u) (hx.orth v u hvu)
    rw [ae_iff]
    simpa [hvu, str] using this
  · simp [hvu]

/-- **Inequality (5)**: the beaten winners that are not replaced cover the sphere. -/
theorem cover_star (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hG : GraphUncolourable G T) :
    1 ≤ ∑ v with Covered T v, dir.real (Star G T x v) := by
  have h : ∀ᵐ p ∂dir, p ∈ ⋃ v ∈ Finset.univ.filter (Covered T), Star G T x v := by
    filter_upwards [ties_ae hx] with p tie
    obtain ⟨A, hA, B, hB, a, b, wa, wb, hab, n1, n2, -, hr⟩ := replacement G T (str x p) (Avail G T x p)
      (fun t ht => ⟨Finset.card_pos.1 (by rw [(hT t ht).card_eq]; norm_num), (hT t ht).isClique⟩) tie hG
      (fun v hv s hs t ht vs vt => by
        obtain ⟨r, hr⟩ := Finset.card_eq_one.1 hv.1
        have e1 : s ∈ through T v := mem_through.2 ⟨hs, vs⟩
        have e2 : t ∈ through T v := mem_through.2 ⟨ht, vt⟩
        rw [hr, Finset.mem_singleton] at e1 e2
        rw [e1, e2])
      (fun v z hv hvz hn => by
        by_cases cz : Covered T z
        · have cv : Covered T v := covered_iff.2 hv.1.ge
          have hz : z ∈ ext G T v := mem_ext.2 ⟨⟨hvz, hn⟩, cv, cz⟩
          obtain ⟨c1, c2⟩ := hv.2 z hz
          refine ⟨fun hz' => ?_, fun t ht w => ?_⟩
          · have : v ∈ ext G T z := mem_ext.2 ⟨⟨hvz.symm, fun t ht zt vt => hn t ht vt zt⟩, cz, cv⟩
            exact lt_asymm c2 (hz'.2 v this).2
          · exact lt_asymm c1 (third hx (hT t ht) w.1 w.2)
        · exact ⟨fun hz => cz (covered_iff.2 hz.1.ge), fun t ht w => cz ⟨t, ht, w.1⟩⟩)
    have main : ∀ A ∈ T, ∀ B ∈ T, ∀ a b, Winner (str x p) A a → b ∈ B → G.Adj a b → a ∉ B → b ∉ A →
        str x p a < str x p b → p ∈ Lo G T x a := fun A hA B hB a b wa bB hab n1 n2 hlt =>
      ⟨A, mem_through.2 ⟨hA, wa.1⟩, wa.2, b, ⟨hab, n2, fun h => n1 (h B hB bB)⟩, hlt⟩
    rcases lt_or_gt_of_ne (tie a b hab) with hlt | hlt
    · exact Set.mem_biUnion (x := a) (by simpa using ⟨A, hA, wa.1⟩)
        ⟨main A hA B hB a b wa wb.1 hab n1 n2 hlt, hr a (Or.inl rfl)⟩
    · exact Set.mem_biUnion (x := b) (by simpa using ⟨B, hB, wb.1⟩)
        ⟨main B hB A hA b a wb wa.1 hab.symm n2 n1 hlt, hr b (Or.inr rfl)⟩
  have h1 : dir.real (⋃ v ∈ Finset.univ.filter (Covered T), Star G T x v) = 1 :=
    (measureReal_congr (Filter.eventuallyEqSet_univ.2 h)).trans probReal_univ
  exact h1.symm.le.trans (measureReal_biUnion_finset_le _ _)

/-! ### Measurability -/

omit [Fintype V] in
lemma m_lt (u w : E) : Measurable fun p : E => share p u < share p w :=
  measurableSet_setOfPred.1 (measurableSet_lt (continuous_share _).measurable (continuous_share _).measurable)

omit [Fintype V] in
lemma m_wins (x : V → E) (t : Finset V) (v : V) : Measurable fun p => WinsAt x p t v := by
  classical
  unfold WinsAt
  have : (fun p => ∀ w ∈ t, w ≠ v → share p (x w) < share p (x v)) =
      fun p => ∀ w : t, (w : V) ≠ v → share p (x w) < share p (x v) := by
    funext p; simp only [Subtype.forall]
  rw [this]
  exact Measurable.forall fun w => Measurable.imp measurable_const (m_lt _ _)

omit [Fintype V] in
lemma m_clear (v z : E) : Measurable (Clear v z) := by
  unfold Clear
  refine Measurable.and (measurableSet_setOfPred.1 (measurableSet_lt ?_ (by fun_prop))) (m_lt _ _)
  exact ((continuous_share _).measurable).const_mul _

lemma m_avail (v : V) : Measurable fun p => Avail G T x p v := by
  unfold Avail
  exact measurable_const.and (Measurable.forall fun z => measurable_const.imp (m_clear _ _))

lemma m_replaced (v : V) : Measurable fun p => Replaced T (str x p) (Avail G T x p) v := by
  unfold Replaced Winner
  have w : ∀ t, Measurable fun p => v ∈ t ∧ ∀ w ∈ t, w ≠ v → str x p w < str x p v := fun t =>
    measurable_const.and (m_wins x t v)
  exact Measurable.exists fun t => measurable_const.and ((w t).and ((Measurable.forall fun s =>
    measurable_const.imp ((w s).imp measurable_const)).and (Measurable.exists fun y =>
      measurable_const.and (measurable_const.and (m_avail y)))))

lemma m_lo (v : V) : MeasurableSet (Lo G T x v) := by
  unfold Lo
  refine measurableSet_setOfPred.2 (Measurable.exists fun t => measurable_const.and ((m_wins x t v).and
    (Measurable.exists fun u => measurable_const.and (m_lt _ _))))

lemma m_star (v : V) : MeasurableSet (Star G T x v) :=
  (m_lo v).inter (measurableSet_setOfPred.2 (m_replaced v).not)

omit [Fintype V] in
lemma m_bad (a v z : E) : MeasurableSet (BadDir a v z) :=
  measurableSet_setOfPred.2 ((m_clear v z).not.and (((m_clear v z).comp (refl a).continuous.measurable).not))

/-! ### The reflection -/

omit [Fintype V] in
lemma share_unit (p v : E) : share p (un v) = share p v := by
  rw [Polygon.share_un, Polygon.share_un]
  by_cases h : v = 0
  · simp [h, un]
  · have e : un (un v) = un v := by
      have := StarBases.norm_un h
      rw [show un (un v) = ‖un v‖⁻¹ • un v from rfl, this, inv_one, one_smul]
    rw [e]

omit [Fintype V] in
lemma share_refl_orth {a v : E} (h : ⟪a, v⟫_ℝ = 0) (p : E) : share (refl (un a) p) v = share p v := by
  unfold share
  rw [StarBases.inner_refl, StarBases.refl_orth (by unfold un; rw [real_inner_smul_left, h, mul_zero])]

omit [Fintype V] in
lemma share_refl_self (a p : E) : share (refl (un a) p) a = share p a := by
  rw [← share_unit, ← share_unit p]
  unfold share
  rw [StarBases.inner_refl, StarBases.refl_self, inner_neg_right, neg_sq]

omit [Fintype V] in
/-- **Half of the good part is saved.**  `L` is invariant under the reflection, and `S ⊆ L` contains at most one of
two mirror images outside `B`. -/
lemma half {a : E} {S L B : Set E} (mS : MeasurableSet S) (hS : S ⊆ L) (iL : ∀ p, p ∈ L → refl a p ∈ L)
    (h : ∀ p ∈ L, p ∉ B → p ∈ S → refl a p ∉ S) : 2 * dir.real S ≤ dir.real L + dir.real (L ∩ B) := by
  have mS' : MeasurableSet (refl a ⁻¹' S) := (refl a).continuous.measurable mS
  have e : dir.real (refl a ⁻¹' S) = dir.real S := by
    unfold Measure.real; rw [(dir_preserving (refl a)).measure_preimage mS.nullMeasurableSet]
  have u := measureReal_union_add_inter (μ := dir) (s := S) mS'
  have h1 : dir.real (S ∪ refl a ⁻¹' S) ≤ dir.real L := measureReal_mono (by
    rintro p (hp | hp)
    · exact hS hp
    · have := iL _ (hS hp); rwa [StarBases.refl_refl] at this)
  have h2 : dir.real (S ∩ refl a ⁻¹' S) ≤ dir.real (L ∩ B) := measureReal_mono (by
    rintro p ⟨hp, hp'⟩
    refine ⟨hS hp, ?_⟩
    by_contra hB
    exact h p (hS hp) hB hp hp')
  linarith

/-! ### Shares for one base -/

/-- `V(m)` in units of 1. -/
lemma vv_eq (m : ℕ) : (vv m : ℝ) = if m ≤ 2 then 155524 * (m : ℝ) else 258568 + 26240 * m := by
  unfold vv
  split_ifs with h
  · rw [min_eq_left h, Nat.sub_eq_zero_of_le h]; push_cast; ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m by omega)
    rw [min_eq_right (by omega), Nat.add_sub_cancel_left]; push_cast; ring

lemma vv_mono {m n : ℕ} (h : m ≤ n) : vv m ≤ vv n := by
  unfold vv; gcongr

omit [Fintype V] in
/-- **`V(m)` bounds one base and `m` blockers** (011). -/
theorem lf_vv (hx : TakeOver.Position G x) {v : V} {s : Finset V} (hs : G.IsNClique 3 s) (vs : v ∈ s) {U : Finset V}
    (hU : ∀ u ∈ U, G.Adj v u) : dir.real (LF x v {s} U) ≤ vv U.card / 10 ^ 7 := by
  obtain ⟨q, r, h1, h2, h3, h4⟩ := TakeOver.others hs vs
  have fr : Frame (un (x v)) (un (x q)) (un (x r)) := ⟨StarBases.norm_un (hx.ne_zero _), StarBases.norm_un (hx.ne_zero _),
    StarBases.norm_un (hx.ne_zero _), StarBases.inner_un (hx.orth _ _ h1), StarBases.inner_un (hx.orth _ _ h2),
    StarBases.inner_un (hx.orth _ _ h3)⟩
  have ml := Mates.mates_le (ι := U) fr (u := fun j => un (x j.1)) (fun j => StarBases.norm_un (hx.ne_zero _))
    (fun j => StarBases.inner_un (hx.orth _ _ (hU _ j.2)))
  rw [Fintype.card_coe] at ml
  set a := un (x v)
  set b := un (x q)
  set c := un (x r)
  set S := {p : E | (⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) ∧
    ∀ j : U, ⟪p, un (x j.1)⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2} with hS
  have mS : MeasurableSet S := by
    rw [hS, Set.ofPred_and]
    refine (NoFourfold.measurable_Win a b c).inter ?_
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt (by fun_prop) (by fun_prop)
  have sub : LF x v {s} U ∪ S ⊆ NoFourfold.Win a b c := by
    rintro p (⟨⟨t, ht, hw⟩, -⟩ | hp)
    · rw [Finset.mem_singleton] at ht; subst ht
      have a1 := hw q (by rw [h4]; simp) h1.ne'
      have a2 := hw r (by rw [h4]; simp) h2.ne'
      rw [Polygon.share_un, Polygon.share_un] at a1 a2
      exact ⟨a1, a2⟩
    · exact hp.1
  have dis : Disjoint (LF x v {s} U) S := Set.disjoint_left.2 fun p hp hp' => by
    obtain ⟨-, u, hu, hlt⟩ := hp
    rw [Polygon.share_un, Polygon.share_un] at hlt
    exact lt_asymm hlt (hp'.2 ⟨u, hu⟩)
  have m := measureReal_mono sub (μ := dir)
  rw [measureReal_union dis mS, dir_real, dir_real, dir_real, NoFourfold.sh_Win fr] at m
  have pb := TwoStars.private_bound U.card
  unfold NoFourfold.P TwoStars.allow at pb
  rw [dir_real]
  have : StarBases.sh (LF x v {s} U) ≤ min (0.0155524 * (U.card : ℝ)) (0.0258568 + 0.002624 * U.card) := by linarith
  refine this.trans ?_
  rw [vv_eq]
  split_ifs
  · refine (min_le_left _ _).trans (le_of_eq (by ring))
  · refine (min_le_right _ _).trans (le_of_eq (by ring))

end ReflectedRepairs
