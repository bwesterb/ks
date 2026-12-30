import JoinedStars.Count
import JoinedStars.Leaf

/-!
# The shares of all rays (math-model 023b): the charge

`sh1 u`: the share of the directions at which `u` is a winner that is beaten.  The shares sum to at least 1.
`centre_le`: a centre with `d` extra neighbours; `private_le`: a ray in one base; `leaf_pair_save`: the saving at
a pair of leaves with known blockers.
-/

open scoped InnerProductSpace

namespace JoinedStars

open Classical TriangleRules MeasureTheory
open NoFourfold StarBases
open TakeOver (share)
open PatternRule

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)}

/-- The share of the event of `u`. -/
noncomputable def sh1 (x : V → E) (T : Finset (Finset V)) (u : V) : ℝ :=
  dir.real (Event (orthGraph x) T x u)

omit [Fintype V] in
lemma sh1_nonneg (u : V) : 0 ≤ sh1 x T u := measureReal_nonneg

lemma lossBeater_nonneg {w : ℝ} (w0 : 0 < w) (w1 : w < Real.pi / 2) {a u : E} (na : ‖a‖ = 1) (nu : ‖u‖ = 1)
    (au : ⟪a, u⟫_ℝ = 0) : 0 ≤ lossBeater w := (sh_nonneg _).trans (beater_le na nu au w0 w1)

/-- The covered extra neighbours. -/
noncomputable def nbr (x : V → E) (T : Finset (Finset V)) (a : V) : Finset V :=
  (T.biUnion id).filter (Extra (orthGraph x) T a)

omit [Fintype V] in
lemma nbr_card (a : V) : (nbr x T a).card = ed x T a (T.biUnion id) := by
  unfold nbr ed e; rw [Finset.sum_singleton, ← Finset.card_filter]

omit [Fintype V] in
lemma mem_nbr {a u : V} : u ∈ nbr x T a ↔ Covered T u ∧ Extra (orthGraph x) T a u := by
  unfold nbr; rw [Finset.mem_filter, mem_union_iff]

namespace Conf
variable {v w y : V} {l l' m m' : Fin 3 → V} (h : Conf x T v w y l l' m m')
include h

/-- **A centre**: each extra neighbour is a single beater in three bases, the other centre in two. -/
lemma centre_single : sh1 x T v ≤ 0.02349371 + 0.02807979 * (ed x T v (T.biUnion id) : ℝ) := by
  have h3 : (through T v).card ≤ 3 := by
    have : through T v ⊆ Finset.univ.image fun i : Fin 3 => ({v, l i, l' i} : Finset V) := fun t ht => by
      obtain ⟨h1, h2⟩ := mem_through.1 ht
      obtain ⟨i, rfl⟩ := h.sv.all t h1 h2
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact (Finset.card_le_card this).trans (Finset.card_image_le.trans (by simp))
  set S := (through T v).erase {v, w, y} with hS
  have m0 : ({v, w, y} : Finset V) ∈ through T v := mem_through.2 ⟨h.common, by simp⟩
  have c2 : S.card ≤ 2 := by rw [hS, Finset.card_erase_of_mem m0]; omega
  have sub : Event (orthGraph x) T x v ⊆
      WinBeat x S v w ∪ ⋃ u ∈ nbr x T v, WinBeat x (through T v) v u := by
    rintro p ⟨⟨t, ht, vt, hw⟩, u, ⟨hu, cu, hc⟩, hlt⟩
    have ht' := mem_through.2 ⟨ht, vt⟩
    by_cases hx : ∀ t ∈ T, v ∈ t → u ∉ t
    · exact Or.inr (Set.mem_biUnion (Finset.mem_coe.2 (mem_nbr.2 ⟨cu, hu, hx⟩)) ⟨⟨t, ht', hw⟩, hlt⟩)
    · have uw : u = w := (h.only u (hc.resolve_left hx).2).resolve_left hu.ne'
      subst uw
      refine Or.inl ⟨⟨t, Finset.mem_erase.2 ⟨?_, ht'⟩, hw⟩, hlt⟩
      rintro rfl
      exact lt_asymm hlt (hw u (by simp) hu.ne')
  have k1 : dir.real (WinBeat x S v w) ≤ 0.02349371 := by
    obtain ⟨z, z0, z1, hz⟩ := single_two
    have a := winBeat_le (G := orthGraph x) h.pos (S := S) (v := v) (u := w) (fun t ht => by
      obtain ⟨h1, h2⟩ := mem_through.1 (Finset.mem_of_mem_erase ht)
      exact ⟨h.base t h1, h2⟩) (by have := h.adj₁ 0; rwa [h.l0] at this) z0 z1
    have b0 : 0 ≤ lossBase z := by
      have fr := (mates_all (T := T) h.pos h.base v).choose_spec _ m0
      exact (sh_nonneg _).trans (base_le fr.2.2.2 z0 z1)
    have : (S.card : ℝ) * (lossBase z / 2) ≤ (2:ℕ) * (lossBase z / 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast c2) (by linarith)
    linarith
  have k2 : ∀ u ∈ nbr x T v, dir.real (WinBeat x (through T v) v u) ≤ 0.02807979 := by
    intro u hu
    obtain ⟨z, z0, z1, hz⟩ := single_three
    have a := winBeat_le (G := orthGraph x) h.pos (S := through T v) (v := v) (u := u) (fun t ht => by
      obtain ⟨h1, h2⟩ := mem_through.1 ht
      exact ⟨h.base t h1, h2⟩) (mem_nbr.1 hu).2.1 z0 z1
    have b0 : 0 ≤ lossBase z := by
      have fr := (mates_all (T := T) h.pos h.base v).choose_spec _ m0
      exact (sh_nonneg _).trans (base_le fr.2.2.2 z0 z1)
    have : ((through T v).card : ℝ) * (lossBase z / 2) ≤ (3:ℕ) * (lossBase z / 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h3) (by linarith)
    linarith
  unfold sh1
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans (add_le_add k1 ?_))
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum k2).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, nbr_card, mul_comm]

/-- The joint bound `F(3, d+1)`, with the affine bounds of `TwoStars.three_1`, … -/
lemma centre_joint {k : ℕ} {r : ℝ} (hk : ed x T v (T.biUnion id) + 1 ≤ k)
    (hr : ∃ z, 0 < z ∧ z < Real.pi / 2 ∧ 3 * lossBase z + k * lossBeater z ≤ r) : sh1 x T v ≤ r := by
  obtain ⟨z, z0, z1, hz⟩ := hr
  have b := (bounds x (orthGraph x) T h.pos h.base v h.cov).2.1 z z0 z1
  have h3 : (through T v).card ≤ 3 := by
    have : through T v ⊆ Finset.univ.image fun i : Fin 3 => ({v, l i, l' i} : Finset V) := fun t ht => by
      obtain ⟨h1, h2⟩ := mem_through.1 ht
      obtain ⟨i, rfl⟩ := h.sv.all t h1 h2
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact (Finset.card_le_card this).trans (Finset.card_image_le.trans (by simp))
  have m0 : ({v, w, y} : Finset V) ∈ through T v := mem_through.2 ⟨h.common, by simp⟩
  have fr := (mates_all (T := T) h.pos h.base v).choose_spec _ m0
  have b0 : 0 ≤ lossBase z := (sh_nonneg _).trans (base_le fr.2.2.2 z0 z1)
  have b1 : 0 ≤ lossBeater z := lossBeater_nonneg z0 z1 fr.2.2.2.na fr.2.2.2.nb fr.2.2.2.ab
  have c1 := beaters_shared (G := orthGraph x) h.only
  have c2 : beaters (orthGraph x) T v ≤ k := by
    refine c1.trans (le_trans (Nat.add_le_add_left ?_ _) hk)
    split_ifs <;> norm_num
  have d1 := mul_le_mul_of_nonneg_right (show ((through T v).card : ℝ) ≤ 3 by exact_mod_cast h3) b0
  have d2 := mul_le_mul_of_nonneg_right (show (beaters (orthGraph x) T v : ℝ) ≤ k by exact_mod_cast c2) b1
  unfold sh1; linarith

/-- **A ray in one base.** -/
lemma private_le {u : V} (hu : Covered T u) (uv : u ≠ v) (uw : u ≠ w) :
    sh1 x T u ≤ 0.0155524 * (ed x T u (T.biUnion id) : ℝ) ∧
    sh1 x T u ≤ 0.0258568 + 0.002624 * (ed x T u (T.biUnion id) : ℝ) := by
  have ns : ¬Shared T u := fun hs => (h.only u hs).elim uv uw
  have b := ((bounds x (orthGraph x) T h.pos h.base u hu).2.2 ns).trans (TwoStars.private_bound _)
  have c : (beaters (orthGraph x) T u : ℝ) ≤ ed x T u (T.biUnion id) := by
    exact_mod_cast beaters_private ns
  unfold TwoStars.allow at b
  have b1 := b.trans (min_le_left _ _)
  have b2 := b.trans (min_le_right _ _)
  unfold sh1
  constructor <;> linarith

/-- **The total.** -/
lemma total (hG : GraphUncolourable (orthGraph x) T) :
    1 ≤ sh1 x T v + sh1 x T w + sh1 x T y +
      (sh1 x T (l 1) + sh1 x T (l' 1) + (sh1 x T (l 2) + sh1 x T (l' 2))) +
      (sh1 x T (m 1) + sh1 x T (m' 1) + (sh1 x T (m 2) + sh1 x T (m' 2))) +
      ∑ o ∈ loose T v w, ∑ u ∈ o, sh1 x T u := by
  have h1 := shares_ge_one dir TakeOver.dir_ac h.pos (T := T) (fun t ht =>
    ⟨Finset.card_pos.1 (by rw [(h.base t ht).card_eq]; norm_num), fun v hv w hw hvw =>
      (h.base t ht).isClique hv hw hvw⟩) hG
  have h2 : Finset.univ.filter (Covered T) ⊆ starRays v w l l' m m' ∪ (loose T v w).biUnion id :=
    fun u hu => h.cover (mem_union_iff.2 (Finset.mem_filter.1 hu).2)
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg h2 (f := fun u => sh1 x T u) fun _ _ _ => sh1_nonneg _
  have h4 := Finset.sum_union_inter (s₁ := starRays v w l l' m m') (s₂ := (loose T v w).biUnion id)
    (f := fun u => sh1 x T u)
  have h5 : 0 ≤ ∑ u ∈ starRays v w l l' m m' ∩ (loose T v w).biUnion id, sh1 x T u :=
    Finset.sum_nonneg fun _ _ => sh1_nonneg _
  have h6 := sum_star (l := l) (l' := l') (m := m) (m' := m') (g := fun u => sh1 x T u)
    (fun _ => sh1_nonneg _) h.l0 h.l0' h.m0 h.m0'
  have h7 : ∑ u ∈ (loose T v w).biUnion id, sh1 x T u = ∑ o ∈ loose T v w, ∑ u ∈ o, sh1 x T u :=
    Finset.sum_biUnion fun o ho o' ho' hne => h.loose_ne ho ho' hne
  have h1' : (1:ℝ) ≤ ∑ u with Covered T u, sh1 x T u := h1
  linarith

/-! ### A leaf with exactly two extra neighbours -/

omit [Fintype V] in
/-- **A leaf `a` of `v`, with the other leaf `b` of its base, and exactly two extra neighbours**: every
neighbour at squared height at most `κ` over `v` saves `s`. -/
lemma leaf_save {a b : V} (hab : ({v, a, b} : Finset V) ∈ T) (va : v ≠ a) (vb : v ≠ b) (ab : a ≠ b)
    (aw : a ≠ w) (h2 : (nbr x T a).card = 2) {κ s : ℝ} (hs : Save κ s) (s0 : 0 ≤ s) (s1 : s ≤ 0.0064) :
    sh1 x T a + s * ((nbr x T a).filter fun u => ⟪un (x v), un (x u)⟫_ℝ ^ 2 ≤ κ).card ≤ 2 * 0.0155524 := by
  obtain ⟨u₁, u₂, hne, e⟩ := Finset.card_eq_two.1 h2
  have m1 : u₁ ∈ nbr x T a := by rw [e]; simp
  have m2 : u₂ ∈ nbr x T a := by rw [e]; simp
  have hc := h.base _ hab
  have av : (orthGraph x).Adj a v := hc.isClique (by simp) (by simp) va.symm
  have ab' : (orthGraph x).Adj a b := hc.isClique (by simp) (by simp) ab
  have vb' : (orthGraph x).Adj v b := hc.isClique (by simp) (by simp) vb
  have nz := h.rays.ne_zero
  have fr : Polygon.Frame (un (x a)) (un (x v)) (un (x b)) :=
    ⟨norm_un (nz _), norm_un (nz _), norm_un (nz _), inner_un av.2, inner_un ab'.2, inner_un vb'.2⟩
  have un0 : ∀ p q : V, ⟪un (x p), un (x q)⟫_ℝ = 0 → ⟪x p, x q⟫_ℝ = 0 := fun p q hpq => by
    unfold un at hpq
    rw [inner_smul_left, inner_smul_right] at hpq
    have a1 : ‖x p‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (nz p))
    have a2 : ‖x q‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (nz q))
    simpa [a1, a2, nz p, nz q] using hpq
  have facts : ∀ u ∈ nbr x T a, ⟪un (x v), un (x u)⟫_ℝ ≠ 0 ∧ ⟪un (x b), un (x u)⟫_ℝ ≠ 0 := by
    intro u hu
    obtain ⟨-, hau, hno⟩ := mem_nbr.1 hu
    have nu := hno _ hab (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at nu
    constructor
    · intro h0
      rcases h.ns u a b v hau.symm ab' vb'.symm ⟨Ne.symm nu.1, un0 _ _ h0⟩ with k | k
      exacts [nu.2.2 k, av.ne k]
    · intro h0
      rcases h.ns u a v b hau.symm av vb' ⟨Ne.symm nu.2.2, un0 _ _ h0⟩ with k | k
      exacts [nu.1 k, ab k]
  have a1 := (mem_nbr.1 m1).2.1
  have a2 := (mem_nbr.1 m2).2.1
  have par : ∀ r : ℝ, un (x u₁) ≠ r • un (x u₂) := fun r hr => by
    unfold un at hr
    refine h.rays.not_parallel u₂ u₁ hne.symm (‖x u₁‖ * (r * ‖x u₂‖⁻¹)) ?_
    have := congrArg (fun z => ‖x u₁‖ • z) hr
    simp only [smul_smul] at this
    rwa [mul_inv_cancel₀ (norm_ne_zero_iff.2 (nz _)), one_smul] at this
  have key := leaf_two fr (norm_un (nz u₁)) (norm_un (nz u₂)) (inner_un a1.2) (inner_un a2.2)
    (facts _ m1).1 (facts _ m2).1 (facts _ m1).2 (facts _ m2).2 par hs s0 s1
  have ns : ¬Shared T a := fun hh => (h.only a hh).elim va.symm aw
  set Q := {p : E | (⟪p, un (x v)⟫_ℝ ^ 2 < ⟪p, un (x a)⟫_ℝ ^ 2 ∧ ⟪p, un (x b)⟫_ℝ ^ 2 < ⟪p, un (x a)⟫_ℝ ^ 2) ∧
        ⟪p, un (x u₁)⟫_ℝ ^ 2 < ⟪p, un (x a)⟫_ℝ ^ 2 ∧ ⟪p, un (x u₂)⟫_ℝ ^ 2 < ⟪p, un (x a)⟫_ℝ ^ 2} with hQ
  have mQ : MeasurableSet Q := by
    rw [hQ, Set.ofPred_and, Set.ofPred_and, Set.ofPred_and]
    exact ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) (by fun_prop))).inter
      ((measurableSet_lt (by fun_prop) (by fun_prop)).inter (measurableSet_lt (by fun_prop) (by fun_prop)))
  have mo := sh_mono (A := Event (orthGraph x) T x a ∪ Q) (B := Win (un (x a)) (un (x v)) (un (x b))) (by
    rintro p (⟨⟨t, ht, hat, hw⟩, -⟩ | hp)
    · have : t = {v, a, b} := not_shared ns ht hab hat (by simp)
      subst this
      exact ⟨by simpa only [Polygon.share_un] using hw v (by simp) va,
        by simpa only [Polygon.share_un] using hw b (by simp) ab.symm⟩
    · exact hp.1)
  rw [sh_union (Set.disjoint_left.2 fun p hp hp' => by
    obtain ⟨-, u, ⟨hu, cu, hc'⟩, hlt⟩ := hp
    have hu' : u ∈ nbr x T a := mem_nbr.2 ⟨cu, hu, hc'.resolve_right fun k => ns k.1⟩
    change share p (x a) < share p (x u) at hlt
    rw [Polygon.share_un, Polygon.share_un] at hlt
    rw [e] at hu'
    rcases Finset.mem_insert.1 hu' with rfl | hu'
    · exact lt_asymm hlt hp'.2.1
    · rw [Finset.mem_singleton.1 hu'] at hlt; exact lt_asymm hlt hp'.2.2) mQ, sh_Win fr, ← dir_real] at mo
  have ce : s * ((nbr x T a).filter fun u => ⟪un (x v), un (x u)⟫_ℝ ^ 2 ≤ κ).card =
      (if ⟪un (x v), un (x u₁)⟫_ℝ ^ 2 ≤ κ then s else 0) + if ⟪un (x v), un (x u₂)⟫_ℝ ^ 2 ≤ κ then s else 0 := by
    rw [e, Finset.card_filter, Finset.sum_pair hne]
    push_cast; rw [mul_add, mul_ite, mul_ite, mul_one, mul_zero]
  rw [ce]
  unfold sh1
  linarith

end Conf

end JoinedStars
