import MovingHole.Real
import MovingHole.Maximum

/-! # The theorem with the repairs of 107e (107f, section 3) -/

open MeasureTheory Finset TriangleRules FrameCover SeventyTwo HoleLimits RestoredHoles
open scoped InnerProductSpace ENNReal
open scoped Classical

namespace MovingHole

/-! ### The numbers of the slots -/

/-- Of `d` gaps the first `κ` are in one half, the others in the other half.  A gap is long if its half has one or two gaps. -/
def Lg (d κ g : ℕ) : Prop := if g < κ then κ ≤ 2 else d ≤ κ + 2
instance (d κ g : ℕ) : Decidable (Lg d κ g) := by unfold Lg; infer_instance
/-- **The number of the slot `j`**: how many of the two gaps next to it are long (the gaps `j` and `j - 1`, in the circular order). -/
def sl (d κ j : ℕ) : ℕ := (if Lg d κ j then 1 else 0) + if Lg d κ (if j = 0 then d - 1 else j - 1) then 1 else 0

theorem sl_le (d κ j : ℕ) : sl d κ j ≤ 2 := by unfold sl; split_ifs <;> omega
theorem sl_five {κ : ℕ} (h : 0 < κ ∧ κ < 5) : #{j ∈ range 5 | sl 5 κ j = 2} ≤ 1 := by obtain ⟨a, b⟩ := h; interval_cases κ <;> decide
theorem sl_low {d κ : ℕ} (h : 0 < κ ∧ κ < d) (d4 : d ≤ 4) (o : ¬(κ = 1 ∨ d = κ + 1)) : ∀ j < d, sl d κ j = 2 := by
  obtain ⟨rfl, rfl⟩ : d = 4 ∧ κ = 2 := by omega
  decide
theorem sl_flat {d κ j : ℕ} (hd : 6 ≤ d) (m : κ ≤ 2 ↔ d ≤ κ + 2) : sl d κ j = 0 := by
  have h1 : ¬κ ≤ 2 := by omega
  have h2 : ¬d ≤ κ + 2 := by omega
  have : ∀ g, ¬Lg d κ g := fun g => by unfold Lg; split_ifs <;> assumption
  unfold sl; rw [if_neg (this _), if_neg (this _)]
theorem sl_few {d κ : ℕ} (h : 0 < κ ∧ κ < d) (hd : 6 ≤ d) (m : ¬(κ ≤ 2 ↔ d ≤ κ + 2)) :
    #{j ∈ range d | sl d κ j ≠ 0} ≤ 3 ∧ #{j ∈ range d | sl d κ j = 2} ≤ 1 := by
  by_cases k : κ ≤ 2
  · have k' : ¬d ≤ κ + 2 := by tauto
    have L : ∀ g, Lg d κ g ↔ g < κ := fun g => by unfold Lg; split_ifs <;> tauto
    constructor
    · refine (card_le_card (t := {0, 1, 2}) fun j hj => ?_).trans card_le_three
      obtain ⟨h1, h2⟩ := mem_filter.1 hj; rw [mem_range] at h1
      unfold sl at h2; simp only [L] at h2; simp only [mem_insert, mem_singleton]
      split_ifs at h2 <;> omega
    · refine (card_le_card (t := {1}) fun j hj => ?_).trans (card_singleton _).le
      obtain ⟨h1, h2⟩ := mem_filter.1 hj; rw [mem_range] at h1
      unfold sl at h2; simp only [L] at h2; simp only [mem_singleton]
      split_ifs at h2 <;> omega
  · have k' : d ≤ κ + 2 := by tauto
    have L : ∀ g, Lg d κ g ↔ κ ≤ g := fun g => by unfold Lg; split_ifs <;> [exact iff_of_false k (by omega); exact iff_of_true k' (by omega)]
    constructor
    · refine (card_le_card (t := {0, κ, κ + 1}) fun j hj => ?_).trans card_le_three
      obtain ⟨h1, h2⟩ := mem_filter.1 hj; rw [mem_range] at h1
      unfold sl at h2; simp only [L] at h2; simp only [mem_insert, mem_singleton]
      split_ifs at h2 <;> omega
    · refine (card_le_card (t := {κ + 1}) fun j hj => ?_).trans (card_singleton _).le
      obtain ⟨h1, h2⟩ := mem_filter.1 hj; rw [mem_range] at h1
      unfold sl at h2; simp only [L] at h2; simp only [mem_singleton]
      split_ifs at h2 <;> omega

variable {V : Type} [Fintype V] {x : V → E}

/-- **The numbers of 107e**: at every ray a base is chosen; its two mates cut the circle of neighbours into halves. -/
structure Numbered (x : V → E) (i : V → V → ℕ) (one mix : V → Prop) : Prop where
  at_ray : ∀ v, ∃ (d κ : ℕ) (nb : ℕ → V) (τ : ℕ → ℝ) (f g h : E), Seq x v d κ nb τ f g h ∧ (∀ j < d, i v (nb j) = sl d κ j) ∧
    (one v ↔ κ = 1 ∨ d = κ + 1) ∧ (mix v ↔ ¬(κ ≤ 2 ↔ d ≤ κ + 2))
  off : ∀ v w, ¬(orthGraph x).Adj v w → i v w = 0

theorem Numbered.slots {i : V → V → ℕ} {one mix : V → Prop} (n : Numbered x i one mix) : Slots (orthGraph x) i one mix := by
  have cnt : ∀ {v d κ nb τ f g h}, Seq x v d κ nb τ f g h → (∀ j < d, i v (nb j) = sl d κ j) → ∀ (r : ℕ → Prop) [DecidablePred r],
      #{w ∈ (orthGraph x).neighborFinset v | r (i v w)} ≤ #{j ∈ range d | r (sl d κ j)} := fun {v d κ nb τ f g h} S hj r _ => by
    rw [← S.image, filter_image]
    refine card_image_le.trans (card_le_card fun j hh => ?_)
    obtain ⟨h1, h2⟩ := mem_filter.1 hh
    rw [hj j (mem_range.1 h1)] at h2; exact mem_filter.2 ⟨h1, h2⟩
  refine ⟨fun v w => ?_, fun v h5 => ?_, fun v h6 m w a => ?_, fun v h6 m => ?_, fun v h4 o w a => ?_⟩
  · obtain ⟨d, κ, nb, τ, f, g, h, S, hj, -⟩ := n.at_ray v
    by_cases a : (orthGraph x).Adj v w
    · obtain ⟨j, jd, rfl⟩ := S.surj w a; rw [hj j jd]; exact sl_le _ _ _
    · rw [n.off v w a]; omega
  · obtain ⟨d, κ, nb, τ, f, g, h, S, hj, -⟩ := n.at_ray v
    have c : d = 5 := S.card.symm.trans h5
    subst c
    exact (cnt S hj fun k => k = 2).trans (sl_five S.pos)
  · obtain ⟨d, κ, nb, τ, f, g, h, S, hj, -, m'⟩ := n.at_ray v
    have c : 6 ≤ d := S.card ▸ h6
    obtain ⟨j, jd, rfl⟩ := S.surj w a
    rw [hj j jd]; exact sl_flat c (by by_contra q; exact m (m'.2 q))
  · obtain ⟨d, κ, nb, τ, f, g, h, S, hj, -, m'⟩ := n.at_ray v
    have c : 6 ≤ d := S.card ▸ h6
    have f := sl_few S.pos c (m'.1 m)
    exact ⟨(cnt S hj fun k => k ≠ 0).trans f.1, (cnt S hj fun k => k = 2).trans f.2⟩
  · obtain ⟨d, κ, nb, τ, f, g, h, S, hj, o', -⟩ := n.at_ray v
    have c : d ≤ 4 := S.card ▸ h4
    obtain ⟨j, jd, rfl⟩ := S.surj w a
    rw [hj j jd]; exact sl_low S.pos c (fun q => o (o'.2 q)) j jd

/-- Two rays have at most one common neighbour. -/
theorem square (hx : Rays x) : ∀ a b, a ≠ b → ∀ y z, (orthGraph x).Adj a y → (orthGraph x).Adj b y → (orthGraph x).Adj a z → (orthGraph x).Adj b z → y = z := by
  intro a b ab y z ay by' az bz
  have o : ∀ {v w}, (orthGraph x).Adj v w → D (co x w) (co x v) = 0 := fun {v w} h => by rw [D_co, real_inner_comm]; exact h.2
  obtain ⟨c, hc⟩ := par_of_two (co_X hx ab) (co_ne hx y) (o ay.symm) (o by'.symm) (o az.symm) (o bz.symm)
  exact (co_par hx hc).symm

/-- **The hypothesis, from 107e**: the local estimate of its section 1, with 6000 in place of 2000 as in 107f section 3.  In almost every frame the three operations give a repaired
labelling; its mean number of holes is at most the sum of the allowances `a + (t - 2)(b - a)` of the halves less the savings in the table.  (`save` is in tenths of a millionth.) -/
def Repairs : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → ∀ μ : Measure (Fin 3 → E), Uniform μ →
  ∃ (i : V → V → ℕ) (one mix : V → Prop), Numbered x i one mix ∧ ∃ Ho : (Fin 3 → E) → Finset V,
    (∀ᵐ e ∂μ, ∃ lab c, Lab x e lab ∧ Repaired (orthGraph x) lab (er x e) (Ho e) c) ∧
    ∫⁻ e, (#(Ho e) : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (∑ v, (2 * ka + ((deg x v : ℝ) - 4) * (kb - ka) - (save (orthGraph x) i one mix v : ℝ) / 10000000))

/-- **The theorem of 107f.** -/
def Moving : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → (Fintype.card V = 29 ∧ angles x ≤ 65 ∨ Fintype.card V = 30 ∧ angles x ≤ 64) →
  ∃ (Ho : Finset V) (c : V → Fin 3), #Ho = 2 ∧ Proper (orthGraph x) Ho c ∧ ∃ a b, Move (orthGraph x) Ho c a b

/-! ### The erasures at rays with few neighbours -/

/-- A half with one gap saves `0.016155`. -/
theorem few_le {U : ℝ → ℝ} (T : MoreLoss U) (F : Flat x) {μ : Measure (Fin 3 → E)} (hμ : Uniform μ) {v : V} (hd : deg x v ≤ 4) :
    μ (Er x v) ≤ ENNReal.ofReal (2 * ka + ((deg x v : ℝ) - 4) * (kb - ka) - 0.01615 * (4 - deg x v)) := by
  obtain ⟨d, κ, nb, τ, f, g, h, S⟩ := exists_seq F.rays (F.covered v)
  refine (S.erase T.toLossTable hμ).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [S.card] at hd ⊢
  obtain ⟨k0, kd⟩ := S.pos
  obtain ⟨m, rfl⟩ : ∃ m, d = κ + m := ⟨d - κ, by omega⟩
  have one : U (Real.pi / 2) ≤ 0.025087824399 := T.at90
  have h1 : ∑ i ∈ range κ, (τ (i + 1) - τ i) = Real.pi / 2 := by rw [sum_range_sub, S.t0, S.tk, sub_zero]
  have h2 : ∑ i ∈ range m, (τ (κ + i + 1) - τ (κ + i)) = Real.pi / 2 := by
    have := sum_range_sub (fun i => τ (κ + i)) m
    simp only [← add_assoc] at this; rw [this, S.td, add_zero, S.tk]; ring
  have a1 := half_le T.toLossTable k0 (u := fun i => τ (i + 1) - τ i) (fun i hi => sub_pos.2 (S.step i (by omega))) h1
  have a2 := half_le T.toLossTable (k := m) (by omega) (u := fun i => τ (κ + i + 1) - τ (κ + i)) (fun i hi => sub_pos.2 (S.step (κ + i) (by omega))) h2
  have b1 : κ = 1 → ∑ i ∈ range κ, U (τ (i + 1) - τ i) ≤ 0.025087824399 := fun e => by
    subst e; rw [sum_range_one] at h1 ⊢; rw [h1]; exact one
  have b2 : m = 1 → ∑ i ∈ range m, U (τ (κ + i + 1) - τ (κ + i)) ≤ 0.025087824399 := fun e => by
    subst e; rw [sum_range_one] at h2 ⊢; rw [h2]; exact one
  rw [sum_range_add]
  unfold allow at a1 a2
  have cases' : κ = 1 ∧ (m = 1 ∨ m = 2 ∨ m = 3) ∨ m = 1 ∧ (κ = 2 ∨ κ = 3) ∨ κ = 2 ∧ m = 2 := by omega
  unfold ka kb at *
  rcases cases' with ⟨e, e' | e' | e'⟩ | ⟨e, e' | e'⟩ | ⟨e, e'⟩
  · have := b1 e; have := b2 e'; subst e; subst e'; push_cast; linarith
  · have := b1 e; subst e; subst e'; push_cast at *; linarith
  · subst e; subst e'; push_cast at *; linarith
  · have := b2 e; subst e; subst e'; push_cast at *; linarith
  · subst e; subst e'; push_cast at *; linarith
  · subst e; subst e'; push_cast at *; linarith

/-- **The theorem of 107f** from the local estimate of 107e and the computed integral of one gap. -/
theorem moving {U : ℝ → ℝ} (T : MoreLoss U) (R : Repairs) : Moving := by
  intro V _ x F hn
  by_contra no
  obtain ⟨μ, hμ⟩ := exists_uniform
  have := hμ.prob
  obtain ⟨i, one, mix, N, Ho, hr, hm⟩ := R V x F μ hμ
  have h6 := mean_six F hμ Ho <| by
    filter_upwards [hr] with e he
    obtain ⟨lab, c, hl, r⟩ := he
    exact ⟨lab, c, hl, r, fun ⟨h2, m⟩ => no ⟨Ho e, c, h2, r.proper, m⟩⟩
  set Y : ℝ := ∑ v, (2 * ka + ((deg x v : ℝ) - 4) * (kb - ka) - (save (orthGraph x) i one mix v : ℝ) / 10000000) with hY
  have Y0 : 0 ≤ Y := by
    have two : (2 : ℝ≥0∞) ≤ ∫⁻ e, (#(Ho e) : ℝ≥0∞) ∂μ := by
      calc (2 : ℝ≥0∞) = ∫⁻ _, 2 ∂μ := by rw [lintegral_const, measure_univ, mul_one]
        _ ≤ _ := lintegral_mono_ae (by
          filter_upwards [hr] with e he
          obtain ⟨lab, c, hl, r⟩ := he
          exact_mod_cast F.two_holes _ _ r.proper)
    by_contra n
    have := two.trans hm
    rw [ENNReal.ofReal_of_nonpos (not_le.1 n).le] at this; simp at this
  have dg : ∀ v, 2 ≤ deg x v := fun v => deg_two (F.covered v)
  let z : V → ℝ := fun v => if v ∈ Hi x then deg x v * qq else 2 * ka + ((deg x v : ℝ) - 4) * (kb - ka) - if deg x v ≤ 4 then 0.01615 * (4 - (deg x v : ℝ)) else 0
  have z0 : ∀ v, 0 ≤ z v := fun v => by
    have : (2 : ℝ) ≤ deg x v := by exact_mod_cast dg v
    have h4 : deg x v ≤ 4 → (deg x v : ℝ) ≤ 4 := fun h => by exact_mod_cast h
    simp only [z]; split_ifs with h1 h2
    · unfold qq; linarith
    · have := h4 h2; unfold ka kb; linarith
    · unfold ka kb; linarith
  have rest : ∑ v ∈ univ.filter (fun v => v ∉ Hi x), μ (Er x v) + ∑ v ∈ Hi x, ∑ w ∈ (orthGraph x).neighborFinset v, μ (By x v w) ≤ ENNReal.ofReal (∑ v, z v) := by
    rw [sum_split, ENNReal.ofReal_sum_of_nonneg fun v _ => z0 v]
    refine sum_le_sum fun v _ => ?_
    simp only [z]
    split_ifs with h h4
    · exact er_le T F.rays hμ v
    · exact few_le T F hμ h4
    · have := cost_le hμ T.toLossTable F.rays v
      unfold cost at this; rw [if_neg fun k => k.2 (F.covered v), add_zero] at this
      refine this.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)); ring
  have h7 := h6.trans (add_le_add hm rest)
  rw [← ENNReal.ofReal_add Y0 (sum_nonneg fun v _ => z0 v), show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by simp, ENNReal.ofReal_le_ofReal_iff (add_nonneg Y0 (sum_nonneg fun v _ => z0 v))] at h7
  -- the counts
  let A : Finset V := {v | 6 ≤ (orthGraph x).degree v}
  let P : Finset V := {v | (orthGraph x).degree v = 5}
  let L : Finset V := {v | (orthGraph x).degree v ≤ 4}
  let X : ℤ := ∑ v ∈ A, (((orthGraph x).degree v : ℤ) - 6)
  let d₀ : ℤ := ∑ v ∈ L, (4 - ((orthGraph x).degree v : ℤ))
  have sv := total (square F.rays) N.slots (h := #A) (p := #P) rfl rfl (X := X) rfl (d₀ := d₀) rfl
  have X0 : 0 ≤ X := sum_nonneg fun v hv => by have := (mem_filter.1 hv).2; omega
  have d00 : 0 ≤ d₀ := sum_nonneg fun v hv => by have := (mem_filter.1 hv).2; omega
  have splt : ∀ φ : V → ℝ, ∑ v, φ v = ∑ v ∈ A, φ v + ∑ v ∈ P, φ v + ∑ v ∈ L, φ v := fun φ => by
    have d1 : Disjoint A P := disjoint_left.2 fun v h h' => by have := (mem_filter.1 h).2; have := (mem_filter.1 h').2; omega
    have d2 : Disjoint (A ∪ P) L := disjoint_left.2 fun v h h' => by
      have := (mem_filter.1 h').2
      rcases mem_union.1 h with h | h <;> (have := (mem_filter.1 h).2; omega)
    rw [← sum_union d1, ← sum_union d2]
    refine sum_congr (Eq.symm ?_) fun _ _ => rfl
    rw [eq_univ_iff_forall]; intro v; simp only [mem_union, A, P, L, mem_filter, mem_univ, true_and]; omega
  have cN : (#A : ℝ) + #P + #L = Fintype.card V := by
    have := splt fun _ => 1; simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at this; exact this.symm
  have rX : ∑ v ∈ A, (deg x v : ℝ) = 6 * #A + X := by
    have : (X : ℝ) = ∑ v ∈ A, ((deg x v : ℝ) - 6) := by simp only [X]; push_cast; rfl
    rw [this, sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
  have rP : ∑ v ∈ P, (deg x v : ℝ) = 5 * #P := by
    rw [sum_congr rfl fun v hv => show (deg x v : ℝ) = 5 by exact_mod_cast (mem_filter.1 hv).2, sum_const, nsmul_eq_mul]; ring
  have rL : ∑ v ∈ L, (deg x v : ℝ) = 4 * #L - d₀ := by
    have : (d₀ : ℝ) = ∑ v ∈ L, (4 - (deg x v : ℝ)) := by simp only [d₀]; push_cast; rfl
    rw [this, sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
  have hs : (∑ v, (deg x v : ℝ)) = 2 * angles x := by exact_mod_cast sum_deg
  have eq : (#P : ℝ) + 2 * #A + X - d₀ = 2 * angles x - 4 * Fintype.card V := by rw [← hs, splt, rX, rP, rL, ← cN]; ring
  have eqZ : (#P : ℤ) + 2 * #A + X - d₀ = 2 * angles x - 4 * Fintype.card V := by exact_mod_cast eq
  have lt := tot_lt (n := Fintype.card V) (m := angles x) (h := #A) (p := #P) (d₀ := d₀) (X := X) hn (by
    have : (0 : ℝ) ≤ #L := by positivity
    have : (#A : ℝ) + #P ≤ Fintype.card V := by linarith
    exact_mod_cast this) d00 X0 eqZ
  have Yv : Y = 2 * Fintype.card V * ka + (2 * angles x - 4 * Fintype.card V) * (kb - ka) - (∑ v, save (orthGraph x) i one mix v : ℤ) / 10000000 := by
    rw [hY, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul, sum_sub_distrib, hs, sum_const, card_univ, nsmul_eq_mul, ← sum_div]; push_cast; ring
  have Zv : ∑ v, z v = (6 * #A + X) * qq + (#P * (ka + kb)) + (2 * #L * ka - d₀ * (kb - ka) - 0.01615 * d₀) := by
    rw [splt]
    congr 1
    · congr 1
      · rw [← rX, sum_mul]; refine sum_congr rfl fun v hv => ?_
        have hv' : v ∈ Hi x := mem_filter.2 ⟨mem_univ v, (mem_filter.1 hv).2⟩
        simp only [z]; rw [if_pos hv']
      · rw [← nsmul_eq_mul, ← sum_const]; refine sum_congr rfl fun v hv => ?_
        have h5 : deg x v = 5 := (mem_filter.1 hv).2
        simp only [z]; rw [if_neg fun k => by have := (mem_filter.1 k).2; omega, h5, if_neg (by norm_num)]; push_cast; ring
    · have : ∑ v ∈ L, z v = ∑ v ∈ L, (2 * ka + ((deg x v : ℝ) - 4) * (kb - ka + 0.01615)) := sum_congr rfl fun v hv => by
        have h4 : deg x v ≤ 4 := (mem_filter.1 hv).2
        simp only [z]; rw [if_neg fun k => by have := (mem_filter.1 k).2; omega, if_pos h4]; ring
      rw [this, sum_add_distrib, ← sum_mul (s := L) (f := fun v => (deg x v : ℝ) - 4), sum_sub_distrib, rL, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
  have sv' := (Int.cast_le (R := ℝ)).2 sv
  have lt' := (Int.cast_lt (R := ℝ)).2 lt
  unfold tot at lt'
  rw [Yv, Zv] at h7
  unfold ka kb qq at h7
  push_cast at sv' lt' h7
  have cl : (#L : ℝ) = Fintype.card V - #A - #P := by linarith
  rw [cl] at h7
  linarith

end MovingHole
