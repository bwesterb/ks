import SelectedAfterDeletion.Exchange
import SelectedAfterDeletion.Prices

/-!
# A failure that costs twice (068b, section 1) and its average (section 2)

`F = avoid G u`.  A random set of active rays (027b): row `i` of a table with weight `p i`, then a point of a circle; a ray is in the set if the point is on its arc.
-/

open MeasureTheory Metric Set
open scoped InnerProductSpace
open TriangleRules
open ThreeSquares (cosSq)
open NineRequired (Contact ov ovt U ovl D arc arc_meas arc_vol arc_inter three_sets cosSq_pos_iff cosSq_add_le D_comm D_le_one separate exists_dir)
open TwoThreefold (bases)

namespace SelectedAfterDeletion

open Classical

variable {V : Type} [Fintype V] {x : V → E} {u : V}

/-- The contacts, as ordered pairs: active rays at a right angle, on two disjoint bases that avoid `u`. -/
noncomputable def con (x : V → E) (u : V) : Finset (V × V) := {q | ∃ A ∈ avoid (orthGraph x) u, ∃ B ∈ avoid (orthGraph x) u, Contact x u A B q.1 q.2}

lemma mem_con {a b : V} : (a, b) ∈ con x u ↔ ∃ A ∈ avoid (orthGraph x) u, ∃ B ∈ avoid (orthGraph x) u, Contact x u A B a b := by simp [con]

lemma con_symm {a b : V} (h : (a, b) ∈ con x u) : (b, a) ∈ con x u := by
  obtain ⟨A, hA, B, hB, h⟩ := mem_con.1 h
  exact mem_con.2 ⟨B, hB, A, hA, h.disj.symm, h.memB, h.memA, h.actB, h.actA, by rw [real_inner_comm]; exact h.orth⟩

lemma con_ne {a b : V} (h : (a, b) ∈ con x u) : a ≠ b := by
  obtain ⟨A, -, B, -, h⟩ := mem_con.1 h
  rintro rfl; exact Finset.disjoint_left.1 h.disj h.memA h.memB

lemma base_of {t : Finset V} (ht : t ∈ avoid (orthGraph x) u) : Exchange.IsBase x t ∧ u ∉ t := ⟨mem_bases.1 (mem_avoid.1 ht).1, (mem_avoid.1 ht).2⟩

/-- **One deletion that meets all recorded sets lets `u` be 1.** -/
theorem repair (hx : Cutting.IsRays x) {Sel : Set V} (act : ∀ a ∈ Sel, ⟪x u, x a⟫_ℝ ≠ 0) {w : V} (wu : w ≠ u) (h1 : ∀ B ∈ avoid (orthGraph x) u, (∀ a ∈ B, a ∉ Sel) → w ∈ B)
    (h2 : ∀ a b, (a, b) ∈ con x u → a ∈ Sel → b ∈ Sel → w = a ∨ w = b) : w ∈ H (orthGraph x) u := by
  let F' := (avoid (orthGraph x) u).filter fun B => w ∉ B
  have hF : ∀ t ∈ F', Exchange.IsBase x t ∧ u ∉ t := fun t ht => base_of (Finset.mem_filter.1 ht).1
  have nf : ¬Cutting.Forces x F' u := by
    intro hf
    obtain ⟨A, hA, B, hB, a, b, h, ha, hb⟩ := NineRequired.select hx hF hf Sel fun t ht => by
      obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
      by_contra n
      push Not at n
      exact t2 (h1 t t1 fun a ha hs => act a hs (n a ha hs))
    obtain ⟨A1, A2⟩ := Finset.mem_filter.1 hA
    obtain ⟨B1, B2⟩ := Finset.mem_filter.1 hB
    rcases h2 a b (mem_con.2 ⟨A, A1, B, B1, h⟩) ha hb with rfl | rfl
    exacts [A2 h.memA, B2 h.memB]
  unfold Cutting.Forces at nf
  push Not at nf
  obtain ⟨c, c1, c2, c3⟩ := nf
  refine mem_H.2 ⟨c \ {w}, ⟨fun h => h.2 rfl, fun a ha b hb ab => c1 a ha.1 b hb.1 ab.1 ab.2, fun t ht wt => ?_⟩, c2, fun e => wu e.symm⟩
  by_cases ut : u ∈ t
  · exact ⟨u, ut, c2, fun e => wu e.symm⟩
  · obtain ⟨a, h1, h2⟩ := c3 t (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_avoid.2 ⟨ht, ut⟩, wt⟩))
    exact ⟨a, h1, h2, fun e => wt (e ▸ h1)⟩

/-- Without any recorded set there would be a colouring. -/
theorem some_event (ks : IsKS x) {Sel : Set V} (act : ∀ a ∈ Sel, ⟪x u, x a⟫_ℝ ≠ 0) (h1 : ∀ B ∈ avoid (orthGraph x) u, ∃ a ∈ B, a ∈ Sel) (h2 : ∀ a b, (a, b) ∈ con x u → a ∈ Sel → b ∉ Sel) : False := by
  have nf : ¬Cutting.Forces x (avoid (orthGraph x) u) u := fun hf => by
    obtain ⟨A, hA, B, hB, a, b, h, ha, hb⟩ := NineRequired.select ⟨ks.ne_zero, ks.not_parallel⟩ (fun t ht => base_of ht) hf Sel fun t ht => by
      obtain ⟨a, h1, h2⟩ := h1 t ht; exact ⟨a, h1, h2, act a h2⟩
    exact h2 a b (mem_con.2 ⟨A, hA, B, hB, h⟩) ha hb
  unfold Cutting.Forces at nf
  push Not at nf
  obtain ⟨c, c1, c2, c3⟩ := nf
  obtain ⟨t, ht, n⟩ := TwoThreefold.unc ks c fun a ha b hb ab => c1 a ha b hb ab.1 ab.2
  by_cases ut : u ∈ t
  · exact n u ut c2
  · obtain ⟨a, h1, h2⟩ := c3 t (Finset.mem_coe.2 (mem_avoid.2 ⟨ht, ut⟩)); exact n a h1 h2

/-- The weight of a recorded base: 1, and 1 more if it is inside `H(u)`. -/
noncomputable def hB (x : V → E) (u : V) (B : Finset V) : ℝ := 1 + if B ⊆ H (orthGraph x) u then 1 else 0
/-- The weight of a contact (half of it is counted for each order). -/
noncomputable def hC (x : V → E) (u : V) (q : V × V) : ℝ := 1 + if q.1 ∈ H (orthGraph x) u ∧ q.2 ∈ H (orthGraph x) u then 1 else 0

lemma hB_ge (B : Finset V) : 1 ≤ hB x u B := by unfold hB; split_ifs <;> norm_num
lemma hC_ge (q : V × V) : 1 ≤ hC x u q := by unfold hC; split_ifs <;> norm_num

/-- **`Z + Z' ≥ 2`**, for every set of active rays. -/
theorem twice (ks : IsKS x) {Sel : Set V} (act : ∀ a ∈ Sel, ⟪x u, x a⟫_ℝ ≠ 0) :
    2 ≤ ∑ B ∈ avoid (orthGraph x) u with ∀ a ∈ B, a ∉ Sel, hB x u B + (∑ q ∈ con x u with q.1 ∈ Sel ∧ q.2 ∈ Sel, hC x u q) / 2 := by
  have hx : Cutting.IsRays x := ⟨ks.ne_zero, ks.not_parallel⟩
  set M : Finset (Finset V) := {B ∈ avoid (orthGraph x) u | ∀ a ∈ B, a ∉ Sel} with hM
  set K : Finset (V × V) := {q ∈ con x u | q.1 ∈ Sel ∧ q.2 ∈ Sel} with hK
  have inM : ∀ B ∈ avoid (orthGraph x) u, (∀ a ∈ B, a ∉ Sel) → B ∈ M := fun B h1 h2 => Finset.mem_filter.2 ⟨h1, h2⟩
  have inK : ∀ a b, (a, b) ∈ con x u → a ∈ Sel → b ∈ Sel → (a, b) ∈ K := fun a b h1 h2 h3 => Finset.mem_filter.2 ⟨h1, h2, h3⟩
  have m1 : (M.card : ℝ) ≤ ∑ B ∈ M, hB x u B := by rw [Finset.card_eq_sum_ones]; push_cast; exact Finset.sum_le_sum fun B _ => hB_ge B
  have k1 : (K.card : ℝ) ≤ ∑ q ∈ K, hC x u q := by rw [Finset.card_eq_sum_ones]; push_cast; exact Finset.sum_le_sum fun q _ => hC_ge q
  have sy : ∀ a b, (a, b) ∈ K → (b, a) ∈ K ∧ (b, a) ≠ (a, b) := fun a b h => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 h
    exact ⟨Finset.mem_filter.2 ⟨con_symm h1, h3, h2⟩, fun e => con_ne h1 (Prod.mk.inj e).2⟩
  have two : ∀ a b, (a, b) ∈ K → ({(a, b), (b, a)} : Finset (V × V)) ⊆ K ∧ ({(a, b), (b, a)} : Finset (V × V)).card = 2 := fun a b h => by
    obtain ⟨h1, h2⟩ := sy a b h
    refine ⟨fun q hq => ?_, Finset.card_pair h2.symm⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    exacts [h, Finset.mem_singleton.1 hq ▸ h1]
  have M0 : (0 : ℝ) ≤ M.card := Nat.cast_nonneg _
  have K0 : (0 : ℝ) ≤ K.card := Nat.cast_nonneg _
  have mu : ∀ B ∈ M, ∀ w ∈ B, w ≠ u := fun B hB w hw e => (mem_avoid.1 (Finset.mem_filter.1 hB).1).2 (e ▸ hw)
  by_cases hK0 : K = ∅
  · -- no contact
    have none : ∀ a b, (a, b) ∈ con x u → a ∈ Sel → b ∉ Sel := fun a b h ha hb => by
      have := hK0 ▸ inK a b h ha hb
      exact absurd this (Finset.notMem_empty _)
    rcases Nat.lt_trichotomy M.card 1 with c | c | c
    · exfalso
      have c := Finset.card_eq_zero.1 (by omega : M.card = 0)
      refine some_event ks act (fun B hB => ?_) none
      by_contra n; push Not at n
      exact absurd (c ▸ inM B hB n) (Finset.notMem_empty _)
    · obtain ⟨B, hB'⟩ := Finset.card_eq_one.1 c
      have sub : B ⊆ H (orthGraph x) u := fun w hw => repair hx act (mu B (hB' ▸ Finset.mem_singleton_self B) w hw)
        (fun B' h1 h2 => by have := hB' ▸ inM B' h1 h2; exact Finset.mem_singleton.1 this ▸ hw) fun a b h ha hb => (none a b h ha hb).elim
      rw [hK0, hB', Finset.sum_singleton, Finset.sum_empty, hB, ite_eq_left sub]; norm_num
    · have : (2 : ℝ) ≤ M.card := by exact_mod_cast c
      linarith
  · obtain ⟨⟨a, b⟩, hab⟩ := Finset.nonempty_iff_ne_empty.2 hK0
    obtain ⟨s1, s2⟩ := two a b hab
    have K2 : (2 : ℝ) ≤ K.card := by exact_mod_cast s2 ▸ Finset.card_le_card s1
    by_cases hM0 : M = ∅
    · by_cases all : K ⊆ {(a, b), (b, a)}
      · obtain ⟨c1, c2, c3⟩ := Finset.mem_filter.1 hab
        have hit : ∀ w, w = a ∨ w = b → w ∈ H (orthGraph x) u := fun w hw => by
          refine repair hx act ?_ (fun B h1 h2 => absurd (hM0 ▸ inM B h1 h2) (Finset.notMem_empty _)) fun a' b' h ha hb => ?_
          · obtain ⟨A, hA, B, hB, k⟩ := mem_con.1 c1
            rcases hw with rfl | rfl
            exacts [fun e => (mem_avoid.1 hA).2 (e ▸ k.memA), fun e => (mem_avoid.1 hB).2 (e ▸ k.memB)]
          · have := all (Finset.mem_filter.2 ⟨h, ha, hb⟩)
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at this
            rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [hw, hw.symm]
        have ha := hit a (Or.inl rfl)
        have hb := hit b (Or.inr rfl)
        rw [hM0, Finset.sum_empty, Finset.Subset.antisymm all s1, Finset.sum_pair (sy a b hab).2.symm]
        unfold hC; rw [ite_eq_left ⟨ha, hb⟩, ite_eq_left ⟨hb, ha⟩]; norm_num
      · obtain ⟨⟨c, d⟩, hcd, n⟩ := Finset.not_subset.1 all
        obtain ⟨t1, t2⟩ := two c d hcd
        have dj : Disjoint ({(a, b), (b, a)} : Finset (V × V)) {(c, d), (d, c)} := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Prod.mk.injEq, not_and] at n
          simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
          refine ⟨⟨fun e e' => n.1 e.symm e'.symm, fun e e' => n.2 e'.symm e.symm⟩, fun e e' => n.2 e.symm e'.symm, fun e e' => n.1 e'.symm e.symm⟩
        have : 4 ≤ K.card := by
          have := Finset.card_le_card (Finset.union_subset s1 t1)
          rw [Finset.card_union_of_disjoint dj, s2, t2] at this; exact this
        have : (4 : ℝ) ≤ K.card := by exact_mod_cast this
        rw [hM0, Finset.sum_empty]; linarith
    · have : 1 ≤ M.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hM0)
      have : (1 : ℝ) ≤ M.card := by exact_mod_cast this
      linarith

/-! ### The average -/

section
variable {ι : Type} [Fintype ι] (p : ι → ℝ) (w : ι → ℝ → ℝ) (dir : E → UnitAddCircle)

/-- The weighted chance that no ray of `B` is selected. -/
noncomputable def mis (x : V → E) (u : V) (B : Finset V) : ℝ := ∑ i, p i * volume.real (⋃ a ∈ B, arc x u dir (p i) (w i) a)ᶜ
/-- The weighted chance that both rays are selected. -/
noncomputable def bot (x : V → E) (u : V) (q : V × V) : ℝ := ∑ i, p i * volume.real (arc x u dir (p i) (w i) q.1 ∩ arc x u dir (p i) (w i) q.2)

omit [Fintype V] in
lemma arc_active {r : ℝ} {f : ℝ → ℝ} (hx : Cutting.IsRays x) {a : V} {y : UnitAddCircle} (h : y ∈ arc x u dir r f a) : ⟪x u, x a⟫_ℝ ≠ 0 := by
  unfold arc at h
  split_ifs at h with k
  · exact (cosSq_pos_iff hx a).1 k.1
  · exact absurd h (notMem_empty _)

variable {p w} in
/-- **The average of `Z + Z' ≥ 2`.** -/
theorem average (ks : IsKS x) (hp : ∀ i, 0 ≤ p i) : 2 * ∑ i, p i ≤ ∑ B ∈ avoid (orthGraph x) u, mis p w dir x u B * hB x u B + (∑ q ∈ con x u, bot p w dir x u q * hC x u q) / 2 := by
  have hx : Cutting.IsRays x := ⟨ks.ne_zero, ks.not_parallel⟩
  have row : ∀ i, 2 ≤ ∑ B ∈ avoid (orthGraph x) u, volume.real (⋃ a ∈ B, arc x u dir (p i) (w i) a)ᶜ * hB x u B +
      (∑ q ∈ con x u, volume.real (arc x u dir (p i) (w i) q.1 ∩ arc x u dir (p i) (w i) q.2) * hC x u q) / 2 := by
    intro i
    have ms : ∀ B : Finset V, MeasurableSet (⋃ a ∈ B, arc x u dir (p i) (w i) a)ᶜ := fun B => (Finset.measurableSet_biUnion _ fun a _ => arc_meas dir (p i) (w i) a).compl
    have mt : ∀ q : V × V, MeasurableSet (arc x u dir (p i) (w i) q.1 ∩ arc x u dir (p i) (w i) q.2) := fun q => (arc_meas dir (p i) (w i) q.1).inter (arc_meas dir (p i) (w i) q.2)
    have i1 : ∀ B ∈ avoid (orthGraph x) u, Integrable ((⋃ a ∈ B, arc x u dir (p i) (w i) a)ᶜ.indicator fun _ => hB x u B) (volume : Measure UnitAddCircle) := fun B _ => (integrable_const _).indicator (ms B)
    have i2 : ∀ q ∈ con x u, Integrable ((arc x u dir (p i) (w i) q.1 ∩ arc x u dir (p i) (w i) q.2).indicator fun _ => hC x u q) (volume : Measure UnitAddCircle) := fun q _ => (integrable_const _).indicator (mt q)
    have e : ∫ y : UnitAddCircle, (∑ B ∈ avoid (orthGraph x) u, (⋃ a ∈ B, arc x u dir (p i) (w i) a)ᶜ.indicator (fun _ => hB x u B) y +
        (∑ q ∈ con x u, (arc x u dir (p i) (w i) q.1 ∩ arc x u dir (p i) (w i) q.2).indicator (fun _ => hC x u q) y) / 2) =
        ∑ B ∈ avoid (orthGraph x) u, volume.real (⋃ a ∈ B, arc x u dir (p i) (w i) a)ᶜ * hB x u B +
          (∑ q ∈ con x u, volume.real (arc x u dir (p i) (w i) q.1 ∩ arc x u dir (p i) (w i) q.2) * hC x u q) / 2 := by
      rw [integral_add (integrable_finset_sum _ i1) ((integrable_finset_sum _ i2).div_const 2), integral_div, integral_finset_sum _ i1, integral_finset_sum _ i2]
      congr 1
      · exact Finset.sum_congr rfl fun B _ => by rw [integral_indicator_const _ (ms B), smul_eq_mul]
      · congr 1; exact Finset.sum_congr rfl fun q _ => by rw [integral_indicator_const _ (mt q), smul_eq_mul]
    rw [← e]
    have c : ∫ _ : UnitAddCircle, (2 : ℝ) = 2 := by
      rw [integral_const, measureReal_def, AddCircle.measure_univ, ENNReal.toReal_ofReal zero_le_one, one_smul]
    refine c.symm.le.trans ?_
    refine integral_mono (integrable_const _) ((integrable_finset_sum _ i1).add ((integrable_finset_sum _ i2).div_const 2)) fun y => ?_
    have := twice (u := u) ks (Sel := {a | y ∈ arc x u dir (p i) (w i) a}) fun a ha => arc_active dir hx ha
    rw [Finset.sum_filter, Finset.sum_filter] at this
    refine this.trans (le_of_eq ?_)
    congr 1
    · refine Finset.sum_congr rfl fun B _ => ?_
      rw [indicator_apply]
      refine if_congr ?_ rfl rfl
      simp
    · congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [indicator_apply]
      exact if_congr (by simp) rfl rfl
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_left (row i) (hp i)
  rw [← Finset.sum_mul, mul_comm] at this
  refine this.trans (le_of_eq ?_)
  unfold mis bot
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  rw [Finset.sum_comm (s := Finset.univ) (t := avoid (orthGraph x) u), Finset.sum_comm (s := Finset.univ) (t := con x u)]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-! ### The chances -/

lemma ov_comm (c d : ℝ) : ov p w c d = ov p w d c := by
  unfold ov
  exact Finset.sum_congr rfl fun t _ => by rw [D_comm c d, add_comm (w t c)]; exact if_congr and_comm rfl rfl

lemma bot_nonneg {q : V × V} (hp : ∀ i, 0 ≤ p i) : 0 ≤ bot p w dir x u q := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) measureReal_nonneg

variable {p w dir}

/-- What `exists_dir` gives. -/
def IsDir (x : V → E) (u : V) (dir : E → UnitAddCircle) : Prop := ∀ a b : E, a ≠ 0 → b ≠ 0 → ⟪a, b⟫_ℝ = 0 → 0 < cosSq (x u) a → 0 < cosSq (x u) b → cosSq (x u) a + cosSq (x u) b ≤ 1 →
  ‖dir b - dir a‖ = D (cosSq (x u) a) (cosSq (x u) b) / 2

omit [Fintype V] in
lemma zero_row (hp : ∀ i, 0 ≤ p i) (w0 : ∀ i c, 0 ≤ w i c) (w1 : ∀ i c, w i c ≤ p i) {i : ι} (h : ¬0 < p i) : p i = 0 ∧ ∀ c, w i c = 0 := by
  have e := le_antisymm (not_lt.1 h) (hp i)
  exact ⟨e, fun c => le_antisymm (e ▸ w1 i c) (w0 i c)⟩

omit [Fintype V] in
/-- Two active rays at a right angle. -/
theorem bot_le (hx : Cutting.IsRays x) (hd : IsDir x u dir) (hp : ∀ i, 0 ≤ p i) (w0 : ∀ i c, 0 ≤ w i c) (w1 : ∀ i c, w i c ≤ p i) {a b : V} (ha : 0 < cosSq (x u) (x a)) (hb : 0 < cosSq (x u) (x b))
    (ab : ⟪x a, x b⟫_ℝ = 0) : ∑ i, p i * volume.real (arc x u dir (p i) (w i) a ∩ arc x u dir (p i) (w i) b) ≤ ov p w (cosSq (x u) (x a)) (cosSq (x u) (x b)) := by
  have e : ov p w (cosSq (x u) (x a)) (cosSq (x u) (x b)) = ∑ i, ovt (p i) (w i) (cosSq (x u) (x a)) (cosSq (x u) (x b)) := rfl
  rw [e]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : 0 < p i
  · have := arc_inter hd hx h (w1 i) ab (cosSq_add_le (hx.ne_zero a) (hx.ne_zero b) (hx.ne_zero u) ab)
    rwa [ite_eq_left ⟨ha, hb⟩] at this
  · obtain ⟨h1, h2⟩ := zero_row hp w0 w1 h
    rw [h1, zero_mul]; unfold ovt; split_ifs <;> first | exact le_max_left _ _ | exact le_rfl

omit [Fintype V] in
lemma vol_active (hx : Cutting.IsRays x) (hp : ∀ i, 0 ≤ p i) (w0 : ∀ i c, 0 ≤ w i c) (w1 : ∀ i c, w i c ≤ p i) {a : V} (ha : 0 < cosSq (x u) (x a)) :
    ∑ i, p i * volume.real (arc x u dir (p i) (w i) a) = U w (cosSq (x u) (x a)) := by
  unfold U
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : 0 < p i
  · rw [arc_vol dir h (w0 i) (w1 i), ite_eq_left ha]
  · obtain ⟨h1, h2⟩ := zero_row hp w0 w1 h
    rw [h1, h2, zero_mul]

/-- **A base with three active rays is missed.** -/
theorem mis_full (hx : Cutting.IsRays x) (hd : IsDir x u dir) (hp : ∀ i, 0 ≤ p i) (w0 : ∀ i c, 0 ≤ w i c) (w1 : ∀ i c, w i c ≤ p i) {a b c : V} (ha : 0 < cosSq (x u) (x a)) (hb : 0 < cosSq (x u) (x b))
    (hc : 0 < cosSq (x u) (x c)) (ab : ⟪x a, x b⟫_ℝ = 0) (ac : ⟪x a, x c⟫_ℝ = 0) (bc : ⟪x b, x c⟫_ℝ = 0) :
    mis p w dir x u {a, b, c} ≤ ∑ i, p i - (U w (cosSq (x u) (x a)) + U w (cosSq (x u) (x b)) + U w (cosSq (x u) (x c))) +
      (ov p w (cosSq (x u) (x a)) (cosSq (x u) (x b)) + ov p w (cosSq (x u) (x a)) (cosSq (x u) (x c)) + ov p w (cosSq (x u) (x b)) (cosSq (x u) (x c))) := by
  have q1 := bot_le hx hd hp w0 w1 ha hb ab
  have q2 := bot_le hx hd hp w0 w1 ha hc ac
  have q3 := bot_le hx hd hp w0 w1 hb hc bc
  rw [← vol_active (dir := dir) hx hp w0 w1 ha, ← vol_active (dir := dir) hx hp w0 w1 hb, ← vol_active (dir := dir) hx hp w0 w1 hc]
  have : mis p w dir x u {a, b, c} ≤ ∑ i, (p i - (p i * volume.real (arc x u dir (p i) (w i) a) + p i * volume.real (arc x u dir (p i) (w i) b) + p i * volume.real (arc x u dir (p i) (w i) c)) +
      (p i * volume.real (arc x u dir (p i) (w i) a ∩ arc x u dir (p i) (w i) b) + p i * volume.real (arc x u dir (p i) (w i) a ∩ arc x u dir (p i) (w i) c) +
        p i * volume.real (arc x u dir (p i) (w i) b ∩ arc x u dir (p i) (w i) c))) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have em : (⋃ y ∈ ({a, b, c} : Finset V), arc x u dir (p i) (w i) y)ᶜ = (arc x u dir (p i) (w i) a ∪ (arc x u dir (p i) (w i) b ∪ arc x u dir (p i) (w i) c))ᶜ := by simp
    rw [em]
    have := mul_le_mul_of_nonneg_left (three_sets _ _ _ (arc_meas (x := x) (v := u) dir (p i) (w i) a) (arc_meas (x := x) (v := u) dir (p i) (w i) b) (arc_meas (x := x) (v := u) dir (p i) (w i) c)) (hp i)
    linarith
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at this
  linarith

/-- **A base with two active rays is missed**; `y` is the ray at a right angle to `u`. -/
theorem mis_pair (hx : Cutting.IsRays x) (hd : IsDir x u dir) (hp : ∀ i, 0 ≤ p i) (w0 : ∀ i c, 0 ≤ w i c) (w1 : ∀ i c, w i c ≤ p i) {y a b : V} (hy : ¬0 < cosSq (x u) (x y)) (ha : 0 < cosSq (x u) (x a))
    (hb : 0 < cosSq (x u) (x b)) (ab : ⟪x a, x b⟫_ℝ = 0) :
    mis p w dir x u {y, a, b} ≤ ∑ i, p i - (U w (cosSq (x u) (x a)) + U w (cosSq (x u) (x b))) + ov p w (cosSq (x u) (x a)) (cosSq (x u) (x b)) := by
  have q3 := bot_le hx hd hp w0 w1 ha hb ab
  rw [← vol_active (dir := dir) hx hp w0 w1 ha, ← vol_active (dir := dir) hx hp w0 w1 hb]
  have : mis p w dir x u {y, a, b} ≤ ∑ i, (p i - (p i * volume.real (arc x u dir (p i) (w i) a) + p i * volume.real (arc x u dir (p i) (w i) b)) +
      p i * volume.real (arc x u dir (p i) (w i) a ∩ arc x u dir (p i) (w i) b)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have ey : arc x u dir (p i) (w i) y = ∅ := by unfold arc; rw [ite_eq_right fun h => hy h.1]
    have em : (⋃ z ∈ ({y, a, b} : Finset V), arc x u dir (p i) (w i) z)ᶜ = (∅ ∪ (arc x u dir (p i) (w i) a ∪ arc x u dir (p i) (w i) b))ᶜ := by simp [ey]
    rw [em]
    have := mul_le_mul_of_nonneg_left (three_sets _ _ _ MeasurableSet.empty (arc_meas (x := x) (v := u) dir (p i) (w i) a) (arc_meas (x := x) (v := u) dir (p i) (w i) b)) (hp i)
    simp only [empty_inter, measureReal_empty] at this
    linarith
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at this
  linarith
end

end SelectedAfterDeletion
