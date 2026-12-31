import TwoThreefold.System

/-!
# No two perpendicular rays of multiplicity three at twelve bases (math-model 056n)

Hypotheses that are not proved in Lean: `FourteenInterior` (047c), `SevenSearch` (the search of 056e, only for the reduction to
a base of multiplicities `(3,3,1)`), `HighSearch` (the search of 056n).
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual hiding mult FourteenInterior
open TwelveInterior hiding pos
open SevenApart30

namespace TwoThreefold

open Place

variable {V : Type} [Fintype V] {x : V → E}

namespace Twelve
variable (h : Twelve x)
include h

lemma one_le (v : V) : 1 ≤ mul (orthGraph x) v := by
  have C : Critical (orthGraph x) := ⟨bases_clique (G := orthGraph x) ▸ unc h.ks, h.critical⟩
  obtain ⟨a, b, h1, h2, h3⟩ := C.in_triangle v
  exact Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨triangle h1 h2 h3, by simp⟩⟩

lemma le_three (v : V) : mul (orthGraph x) v ≤ 3 := by
  have := ray_bound (ks_system h.ks).1 (ks_rays h.ks) (ks_system h.ks).2 v
  have h12 : (SixResidual.allBases x).card = 12 := h.twelve
  unfold mul; rw [bases_eq]; omega

/-- **Sections 1 to 4**: a base `p 0, p 1, p 2` of multiplicities `(3,3,1)` gives a form. -/
theorem form_of (H : FourteenInterior) {e : Fin 3 → E} {p : Fin 3 → V} (he : Orthonormal ℝ e) (hp : ∀ i, OnLine x (e i) (p i))
    (hb : Finset.univ.image p ∈ bases (orthGraph x)) (m0 : mul (orthGraph x) (p 0) = 3) (m1 : mul (orthGraph x) (p 1) = 3)
    (m2 : mul (orthGraph x) (p 2) = 1) : Form (orthGraph x) (placeOf x e) p (logOf x e) := by
  have hx := ks_rays h.ks
  have hT := (ks_system h.ks).1
  have P := placed_of hx he hp
  have mb : ∀ i, p i ∈ Finset.univ.image p := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have h7 : (residual x (SixResidual.allBases x) e).card = 7 := by
    have rc := residual_card hT hx he
    have mt : ∀ i, SixResidual.mult x (SixResidual.allBases x) (e i) = mul (orthGraph x) (p i) := fun i => by
      unfold SixResidual.mult mul times
      congr 1; ext t
      simp only [Finset.mem_filter]
      exact and_congr_right' ⟨fun ⟨v, hv, h'⟩ => onLine_unique hx (hp i) h' ▸ hv, fun h' => ⟨_, h', hp i⟩⟩
    have h12 : (SixResidual.allBases x).card = 12 := h.twelve
    rw [if_pos ⟨_, hb, fun i => ⟨p i, mb i, hp i⟩⟩, Fin.sum_univ_three, mt, mt, mt, m0, m1, m2, h12] at rc
    omega
  have f5 := fun i => five_free h.ks h.order (p i)
  refine ⟨P, unc h.ks, h.order, h.twelve, ⟨m0, m1⟩, m2, fun v => ⟨h.one_le v, h.le_three v⟩, fun i => ⟨?_, ?_⟩, ?_,
    fun i => groups_of hx he hp h.ks i (f5 i), fun v => private_extra h.critical h.ks, fun i v hv hm => ?_, fun v => ?_, fun v w hvw hn => ?_⟩
  · -- `1 ≤ sᵢ`: the base is essential, because it has a private ray (056d)
    obtain ⟨t, ht, v, hv, o⟩ := EssentialBases.contact_of_essential hx hT (ks_system h.ks).2 he
      (essential_of_private h.critical m2 hb (mb 2)) mb hp i
    obtain ⟨h1, h2⟩ := (mem_residual_iff hx hp).1 ht
    refine Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨h1, h2, v, hv, ?_⟩⟩
    rcases (P.axis_adj i v).1 ((adj_axis hx hp i v).2 o) with ⟨j, -, rfl⟩ | hs
    exacts [absurd hv (h2 j), hs]
  · have := sides_add_free hx he hp hT i
    have := f5 i
    omega
  · refine (H x h.ks h.order e he).trans (Finset.card_le_card fun v hv => ?_)
    obtain ⟨q, hq⟩ := exists_oct (Finset.mem_filter.1 hv).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, q, place_of_oct hq⟩
  · obtain ⟨a, hai, ha⟩ : ∃ a : Fin 3, a ≠ i ∧ mul (orthGraph x) (p a) = 3 := by
      by_cases hi : i = 0
      · exact ⟨1, by rw [hi]; decide, m1⟩
      · exact ⟨0, Ne.symm hi, m0⟩
    exact normal_extra h.ks he hp (a := a) (by rw [h.twelve, ha]) hai hv (h.one_le v) hm
  · have := load_bound h.ks h.order v
    rw [h.twelve] at this; omega
  · have := pair_load_bound h.ks hvw hn
    rw [h.twelve] at this; omega

/-- **No base has multiplicities `(3,3,1)`.**  Only 047c and the search of 056n are used. -/
theorem no_base_331 (H : FourteenInterior) (S : HighSearch) {u v w : V} (uv : (orthGraph x).Adj u v) (uw : (orthGraph x).Adj u w)
    (vw : (orthGraph x).Adj v w) : ¬(mul (orthGraph x) u = 3 ∧ mul (orthGraph x) v = 3 ∧ mul (orthGraph x) w = 1) := by
  rintro ⟨m0, m1, m2⟩
  have hx := ks_rays h.ks
  let p : Fin 3 → V := ![u, v, w]
  have h0 : ∀ i, x (p i) ≠ 0 := fun i => hx.ne_zero _
  have ho : ∀ i j, i ≠ j → ⟪x (p i), x (p j)⟫_ℝ = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact uv.2
      | exact uw.2
      | exact vw.2
      | exact uv.symm.2
      | exact uw.symm.2
      | exact vw.symm.2
  refine S _ _ p _ (h.form_of H (unit_orthonormal h0 ho) (fun i => (unit_onLine h0).2 ⟨1, (one_smul _ _).symm⟩) ?_ m0 m1 m2)
  have : Finset.univ.image p = {u, v, w} := by
    ext z; simp [p, Fin.exists_fin_succ, eq_comm]
  rw [this]; exact triangle uv uw vw

/-- **The theorem of 056n**: the rays in three bases are pairwise nonorthogonal. -/
theorem threefold_apart (H : FourteenInterior) (S₇ : SevenSearch) (S : HighSearch) {v w : V} (hv : mul (orthGraph x) v = 3)
    (hw : mul (orthGraph x) w = 3) : ⟪x v, x w⟫_ℝ ≠ 0 := by
  intro o
  have hx := ks_rays h.ks
  obtain ⟨t, ht, vt, wt, hu⟩ := twelve_bullet H S₇ hx (ks_system h.ks).1 (ks_system h.ks).2 h.order h.twelve o hv hw
  have ht : t ∈ bases (orthGraph x) := ht
  obtain ⟨u, ut, uv, uw⟩ := third ht v w
  have vw : v ≠ w := by rintro rfl; exact hx.ne_zero v (inner_self_eq_zero.1 o)
  have adj := (mem_bases.1 ht).1
  exact h.no_base_331 H S (adj v vt w wt vw) (adj v vt u ut uv.symm) (adj w wt u ut uw.symm) ⟨hv, hw, hu u ut uv uw⟩

/-- **A base of total multiplicity seven has multiplicities `(3,2,2)`** in some order. -/
theorem seven_is_322 (H : FourteenInterior) (S : HighSearch) {t : Finset V} (ht : t ∈ bases (orthGraph x))
    (h7 : ∑ v ∈ t, mul (orthGraph x) v = 7) :
    ∃ u v w, t = {u, v, w} ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ mul (orthGraph x) u = 3 ∧ mul (orthGraph x) v = 2 ∧ mul (orthGraph x) w = 2 := by
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := Finset.card_eq_three.1 (mem_bases.1 ht).2
  have adj := (mem_bases.1 ht).1
  have e1 := adj a (by simp) b (by simp) ab
  have e2 := adj a (by simp) c (by simp) ac
  have e3 := adj b (by simp) c (by simp) bc
  rw [Finset.sum_insert (by simp [ab, ac]), Finset.sum_insert (by simp [bc]), Finset.sum_singleton] at h7
  have n1 := h.no_base_331 H S e1 e2 e3
  have n2 := h.no_base_331 H S e2 e1 e3.symm
  have n3 := h.no_base_331 H S e3 e1.symm e2.symm
  have a1 := h.one_le a; have a2 := h.one_le b; have a3 := h.one_le c
  have b1 := h.le_three a; have b2 := h.le_three b; have b3 := h.le_three c
  have cases : mul (orthGraph x) a = 3 ∧ mul (orthGraph x) b = 2 ∧ mul (orthGraph x) c = 2 ∨
      mul (orthGraph x) b = 3 ∧ mul (orthGraph x) a = 2 ∧ mul (orthGraph x) c = 2 ∨
      mul (orthGraph x) c = 3 ∧ mul (orthGraph x) a = 2 ∧ mul (orthGraph x) b = 2 := by
    clear adj e1 e2 e3 ht h
    generalize mul (orthGraph x) a = A at *
    generalize mul (orthGraph x) b = B at *
    generalize mul (orthGraph x) c = C at *
    clear * - h7 n1 n2 n3 a1 a2 a3 b1 b2 b3
    interval_cases A <;> interval_cases B <;> omega
  rcases cases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨a, b, c, rfl, ab, ac, bc, h1, h2, h3⟩
  · exact ⟨b, a, c, Finset.insert_comm _ _ _, ab.symm, bc, ac, h1, h2, h3⟩
  · exact ⟨c, a, b, by rw [Finset.insert_comm c a, Finset.pair_comm c b], ac.symm, bc.symm, ab, h1, h2, h3⟩

/-- Every base has total multiplicity at most seven (056e), and at most one ray in three bases. -/
theorem base_total (H : FourteenInterior) (S₇ : SevenSearch) (S : HighSearch) {t : Finset V} (ht : t ∈ bases (orthGraph x)) :
    ∑ v ∈ t, mul (orthGraph x) v ≤ 7 ∧ (t.filter fun v => mul (orthGraph x) v = 3).card ≤ 1 := by
  constructor
  · have h12 : (SixResidual.allBases x).card = 12 := h.twelve
    have ht' : t ∈ SixResidual.allBases x := ht
    have := (seven_multiplicities H S₇ (ks_rays h.ks) (ks_system h.ks).1 (ks_system h.ks).2 h.order).1 t ht'
    rw [h12] at this
    exact Nat.le_of_add_le_add_right (b := 5) this
  · refine Finset.card_le_one.2 fun v hv w hw => ?_
    obtain ⟨v1, v2⟩ := Finset.mem_filter.1 hv
    obtain ⟨w1, w2⟩ := Finset.mem_filter.1 hw
    by_contra hvw
    exact h.threefold_apart H S₇ S v2 w2 ((mem_bases.1 ht).1 v v1 w w1 hvw).2

end Twelve
end TwoThreefold
