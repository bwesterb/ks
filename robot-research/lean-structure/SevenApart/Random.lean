import SevenApart.Forced
import NineRequired.Average

/-!
# The winner argument for available rays (027e, section 3; from 027b, 027d and 044)

`A` is a set of available rays, all at a positive height over `v`; the other rays are never selected and rank last.  A random set
of available rays (arcs of a circle, a row of the table chosen at random) misses some base or has a right angle between two
disjoint bases, unless an independent set of available rays meets all bases.
The estimates for arcs are those of `NineRequired` (M72).
-/

open MeasureTheory Metric Set
open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)
open NineRequired (D ovl ov ovt U overlap real_ball D_le_one three_sets exists_dir exists_greedy)

namespace SevenApart

variable {V : Type} {x : V → E} {v : E}

/-- A right angle between available rays of two disjoint bases. -/
structure Contact (x : V → E) (A : Set V) (S T : Finset V) (a b : V) : Prop where
  disj : Disjoint S T
  memS : a ∈ S
  memT : b ∈ T
  avS : a ∈ A
  avT : b ∈ A
  orth : ⟪x a, x b⟫_ℝ = 0

theorem Contact.unique (hx : IsRays x) {A : Set V} {S T : Finset V} (hS : IsBase x S) (hT : IsBase x T) {a b a' b' : V}
    (h : Contact x A S T a b) (h' : Contact x A S T a' b') : a = a' ∧ b = b' := by
  have dj := Finset.disjoint_left.1 h.disj
  have ne : ∀ {a b}, a ∈ S → b ∈ T → a ≠ b := fun ha hb e => dj ha (e ▸ hb)
  by_cases h1 : a = a'
  · subst h1
    exact ⟨rfl, separate hx hT (dj h.memS) h.memT h'.memT h.orth h'.orth⟩
  by_cases h2 : b = b'
  · subst h2
    exact ⟨separate hx hS (fun hb => dj hb h.memT) h.memS h'.memS (by rw [real_inner_comm]; exact h.orth)
      (by rw [real_inner_comm]; exact h'.orth), rfl⟩
  · exact (noSquare hx a b b' a' (ne h.memS h'.memT) (ne h'.memS h.memT).symm ⟨ne h.memS h.memT, h.orth⟩
      (hT.isClique h.memT h'.memT h2) (SimpleGraph.Adj.symm ⟨ne h'.memS h'.memT, h'.orth⟩) (hS.isClique h'.memS h.memS (Ne.symm h1))).elim

/-- **The order lemma** (044): if no independent set of available rays meets all bases, and the set `S` has an available ray in
every base, then two disjoint bases have available rays in `S` at a right angle. -/
theorem select {F : Finset (Finset V)} (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (A : Set V)
    (hno : ∀ c : Set V, c ⊆ A → NoRightAngle x c → ∃ t ∈ F, ∀ a ∈ t, a ∉ c) (S : Set V) (hS : ∀ t ∈ F, ∃ a ∈ t, a ∈ S ∧ a ∈ A) :
    ∃ T₁ ∈ F, ∃ T₂ ∈ F, ∃ a b, Contact x A T₁ T₂ a b ∧ a ∈ S ∧ b ∈ S := by
  classical
  let Un : Finset V := F.biUnion id
  have hU : ∀ t ∈ F, ∀ a ∈ t, a ∈ Un := fun t ht a ha => Finset.mem_biUnion.2 ⟨t, ht, ha⟩
  let e := Un.equivFin
  let f : V → ℕ := fun a => if h : a ∈ Un then (e ⟨a, h⟩ : ℕ) else 0
  have fi : ∀ a ∈ Un, ∀ b ∈ Un, f a = f b → a = b := by
    intro a ha b hb h
    simp only [f, dite_eq_left ha, dite_eq_left hb] at h
    exact congrArg Subtype.val (e.injective (Fin.ext h))
  -- the winner of a base: the strongest selected available ray
  let Win : Finset V → V → Prop := fun t a => a ∈ t ∧ (a ∈ S ∧ a ∈ A) ∧ ∀ w ∈ t, w ∈ S ∧ w ∈ A → w ≠ a → f w < f a
  have hw : ∀ t ∈ F, ∃ a, Win t a := by
    intro t ht
    obtain ⟨s, hs, hsS⟩ := hS t ht
    obtain ⟨a, ha, hm⟩ := Finset.exists_max_image (t.filter fun a => a ∈ S ∧ a ∈ A) f ⟨s, Finset.mem_filter.2 ⟨hs, hsS⟩⟩
    rw [Finset.mem_filter] at ha
    exact ⟨a, ha.1, ha.2, fun w hw h hwa => (hm w (Finset.mem_filter.2 ⟨hw, h⟩)).lt_of_ne fun h =>
      hwa (fi w (hU t ht w hw) a (hU t ht a ha.1) h)⟩
  have wf : WellFounded fun a b : V => ⟪x a, x b⟫_ℝ = 0 ∧ f a < f b :=
    (InvImage.wf f Nat.lt_wfRel.wf).mono fun _ _ h => h.2
  obtain ⟨D, hD⟩ := exists_greedy _ wf fun a => ∃ t ∈ F, Win t a
  obtain ⟨B, hB, hm⟩ := hno D (fun a ha => by obtain ⟨⟨t, -, wa⟩, -⟩ := (hD a).1 ha; exact wa.2.1.2) (by
    intro a ha b hb hab h
    obtain ⟨⟨ta, hta, wa⟩, ma⟩ := (hD a).1 ha
    obtain ⟨⟨tb, htb, wb⟩, mb⟩ := (hD b).1 hb
    rcases lt_or_gt_of_ne (fun h => hab (fi a (hU ta hta a wa.1) b (hU tb htb b wb.1) h)) with h' | h'
    · exact mb a ⟨h, h'⟩ ha
    · exact ma b ⟨by rw [real_inner_comm]; exact h, h'⟩ hb)
  obtain ⟨b, hb⟩ := hw B hB
  have := mt (hD b).2 (hm b hb.1)
  push Not at this
  obtain ⟨a, ⟨hab, hlt⟩, ha⟩ := this ⟨B, hB, hb⟩
  obtain ⟨A', hA', wa⟩ := ((hD a).1 ha).1
  have haB : a ∉ B := fun h => hm a h ha
  have hbA : b ∉ A' := fun h => lt_asymm hlt (wa.2.2 b h hb.2.1 (by rintro rfl; exact lt_irrefl _ hlt))
  refine ⟨A', hA', B, hB, a, b, ⟨?_, wa.1, hb.1, wa.2.1.2, hb.2.1.2, hab⟩, wa.2.1.1, hb.2.1.1⟩
  rw [Finset.disjoint_left]
  intro z zA zB
  have hbz : b ≠ z := fun h => hbA (h ▸ zA)
  have h2 : ⟪x b, x z⟫_ℝ = 0 := ((hF B hB).isClique hb.1 zB hbz).2
  exact haB (separate hx (hF A' hA') hbA wa.1 zA (by rw [real_inner_comm]; exact hab) h2 ▸ zB)

/-- Half of the ordered pairs suffice. -/
theorem exists_pairs {α : Type*} (F : Finset α) : ∃ K : Finset (α × α), K.card ≤ F.card.choose 2 ∧ (∀ k ∈ K, k.1 ∈ F ∧ k.2 ∈ F) ∧
    ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a, b) ∈ K ∨ (b, a) ∈ K := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | insert a F ha ih =>
    obtain ⟨K, h1, h2, h3⟩ := ih
    refine ⟨K ∪ {a} ×ˢ F, ?_, ?_, ?_⟩
    · refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_product, Finset.card_singleton, one_mul, Finset.card_insert_of_notMem ha, Nat.choose_succ_succ' _ 1, Nat.choose_one_right]
      change K.card + F.card ≤ F.card + F.card.choose 2
      omega
    · intro k hk
      rw [Finset.mem_union, Finset.mem_product, Finset.mem_singleton] at hk
      rcases hk with hk | ⟨hk, hk'⟩
      · exact ⟨Finset.mem_insert_of_mem (h2 k hk).1, Finset.mem_insert_of_mem (h2 k hk).2⟩
      · exact ⟨hk ▸ Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hk'⟩
    · intro b hb c hc hbc
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton]
      rcases Finset.mem_insert.1 hb with e | hb <;> rcases Finset.mem_insert.1 hc with e' | hc
      · exact absurd (e.trans e'.symm) hbc
      · exact Or.inl (Or.inr ⟨e, hc⟩)
      · exact Or.inr (Or.inr ⟨e', hb⟩)
      · exact (h3 b hb c hc hbc).imp Or.inl Or.inl

variable {ι : Type} [Fintype ι] {p : ι → ℝ} {w : ι → ℝ → ℝ} {C : ℝ}

open Classical in
/-- The arc of the available ray `a` in the row of weight `p` and width function `w`. -/
noncomputable def arc (x : V → E) (v : E) (A : Set V) (dir : E → UnitAddCircle) (p : ℝ) (w : ℝ → ℝ) (a : V) : Set UnitAddCircle :=
  if a ∈ A ∧ 0 < w (cosSq v (x a)) then closedBall (dir (x a)) (w (cosSq v (x a)) / (2 * p)) else ∅

variable {A : Set V}

theorem arc_meas (dir : E → UnitAddCircle) (p : ℝ) (w : ℝ → ℝ) (a : V) : MeasurableSet (arc x v A dir p w a) := by
  unfold arc; split_ifs
  · exact measurableSet_closedBall
  · exact MeasurableSet.empty

theorem arc_vol (dir : E → UnitAddCircle) {p : ℝ} (hp : 0 < p) {w : ℝ → ℝ} (h0 : ∀ c, 0 ≤ w c) (h1 : ∀ c, w c ≤ p) {a : V} (ha : a ∈ A) :
    p * volume.real (arc x v A dir p w a) = w (cosSq v (x a)) := by
  unfold arc
  by_cases h' : 0 < w (cosSq v (x a))
  · rw [ite_eq_left ⟨ha, h'⟩, real_ball _ (div_nonneg (h0 _) (by linarith)) (by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith [h1 (cosSq v (x a))])]
    field_simp
  · rw [ite_eq_right (fun q => h' q.2), measureReal_empty, mul_zero]
    exact le_antisymm (h0 _) (not_lt.1 h')

theorem ovt_nonneg (p : ℝ) (w : ℝ → ℝ) (c d : ℝ) : 0 ≤ ovt p w c d := by
  unfold ovt; split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem arc_inter {dir : E → UnitAddCircle} (hv : v ≠ 0) (hdir : ∀ a b : E, a ≠ 0 → b ≠ 0 → ⟪a, b⟫_ℝ = 0 →
    0 < cosSq v a → 0 < cosSq v b → cosSq v a + cosSq v b ≤ 1 → ‖dir b - dir a‖ = D (cosSq v a) (cosSq v b) / 2) (hx : IsRays x)
    (hA : ∀ a ∈ A, 0 < cosSq v (x a)) {p : ℝ} (hp : 0 < p) {w : ℝ → ℝ} (h1 : ∀ c, w c ≤ p) {a b : V} (hab : ⟪x a, x b⟫_ℝ = 0) :
    p * volume.real (arc x v A dir p w a ∩ arc x v A dir p w b) ≤ ovt p w (cosSq v (x a)) (cosSq v (x b)) := by
  unfold arc
  by_cases ha : a ∈ A ∧ 0 < w (cosSq v (x a))
  swap
  · rw [ite_eq_right ha, empty_inter, measureReal_empty, mul_zero]; exact ovt_nonneg _ _ _ _
  by_cases hb : b ∈ A ∧ 0 < w (cosSq v (x b))
  swap
  · rw [ite_eq_right hb, inter_empty, measureReal_empty, mul_zero]; exact ovt_nonneg _ _ _ _
  rw [ite_eq_left ha, ite_eq_left hb]
  unfold ovt
  rw [ite_eq_left ⟨ha.2, hb.2⟩]
  have hh : ∀ c, w c / (2 * p) ≤ 1 / 2 := fun c => by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith [h1 c]
  have := overlap (dir (x a)) (dir (x b)) (hh (cosSq v (x a))) (hh (cosSq v (x b)))
  rw [hdir _ _ (hx.ne_zero a) (hx.ne_zero b) hab (hA a ha.1) (hA b hb.1) (height_two hv (hx.ne_zero a) (hx.ne_zero b) hab)] at this
  refine (mul_le_mul_of_nonneg_left this hp.le).trans ?_
  have dl := D_le_one (cosSq v (x a)) (cosSq v (x b))
  set δ := D (cosSq v (x a)) (cosSq v (x b))
  have e1 : p * (w (cosSq v (x a)) / (2 * p) + w (cosSq v (x b)) / (2 * p) - δ / 2) =
      (w (cosSq v (x a)) + w (cosSq v (x b)) - p * δ) / 2 := by field_simp
  have e2 : p * (w (cosSq v (x a)) / (2 * p) + w (cosSq v (x b)) / (2 * p) - (1 - δ / 2)) =
      (w (cosSq v (x a)) + w (cosSq v (x b)) - p) - (w (cosSq v (x a)) + w (cosSq v (x b)) - p * δ) / 2 := by
    field_simp; ring
  rw [mul_add, mul_max_of_nonneg _ _ hp.le, mul_max_of_nonneg _ _ hp.le, mul_zero, e1, e2]
  unfold ovl
  generalize w (cosSq v (x a)) + w (cosSq v (x b)) = s
  have pd : p * δ ≤ p := by nlinarith
  have m0 := le_max_left (0 : ℝ) (max ((s - p * δ) / 2) (s - p))
  have m1 := (le_max_left ((s - p * δ) / 2) (s - p)).trans (le_max_right 0 _)
  have m2 := (le_max_right ((s - p * δ) / 2) (s - p)).trans (le_max_right 0 _)
  rcases le_total 0 ((s - p * δ) / 2) with h | h
  · rw [max_eq_right h]
    rcases le_total 0 (s - p - (s - p * δ) / 2) with h' | h'
    · rw [max_eq_right h']; linarith
    · rw [max_eq_left h']; linarith
  · rw [max_eq_left h, max_eq_left (by linarith)]; linarith

/-- `g` is a lower bound for the chance (times `∑ p`) that a base is hit: from three available rays or from two. -/
def Hit (x : V → E) (v : E) (A : Set V) (p : ι → ℝ) (w : ι → ℝ → ℝ) (T : Finset V) (g : ℝ) : Prop :=
  (∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∈ A ∧ b ∈ A ∧ c ∈ A ∧
    g ≤ U w (cosSq v (x a)) + U w (cosSq v (x b)) + U w (cosSq v (x c)) - ov p w (cosSq v (x a)) (cosSq v (x b)) -
      ov p w (cosSq v (x a)) (cosSq v (x c)) - ov p w (cosSq v (x b)) (cosSq v (x c))) ∨
  ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ a ∈ A ∧ b ∈ A ∧
    g ≤ U w (cosSq v (x a)) + U w (cosSq v (x b)) - ov p w (cosSq v (x a)) (cosSq v (x b))

theorem two_sets (X Y : Set UnitAddCircle) (hX : MeasurableSet X) (hY : MeasurableSet Y) :
    volume.real (X ∪ Y)ᶜ ≤ 1 - (volume.real X + volume.real Y) + volume.real (X ∩ Y) := by
  have := three_sets X Y ∅ hX hY MeasurableSet.empty
  simpa using this

/-- **The winner inequality**: without an independent set of available rays that meets all bases, the chances to miss a base and
to have a right angle add up to at least 1 (times `∑ p`). -/
theorem winners {F : Finset (Finset V)} (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (hA : ∀ a ∈ A, 0 < cosSq v (x a))
    (hno : ∀ c : Set V, c ⊆ A → NoRightAngle x c → ∃ t ∈ F, ∀ a ∈ t, a ∉ c)
    (p0 : ∀ i, 0 ≤ p i) (w0 : ∀ i c, 0 ≤ w i c) (w1 : ∀ i c, w i c ≤ p i) (hC : 0 ≤ C)
    (hct : ∀ c d, 0 < c → 0 < d → c + d ≤ 1 → ov p w c d ≤ C) (g : Finset V → ℝ) (hg : ∀ T ∈ F, Hit x v A p w T (g T)) :
    ∑ i, p i ≤ ∑ T ∈ F, (∑ i, p i - g T) + F.card.choose 2 * C := by
  classical
  obtain ⟨dir, hdir⟩ := exists_dir hv
  obtain ⟨K, k1, k2, k3⟩ := exists_pairs F
  have fin : ∀ s : Set UnitAddCircle, volume s ≠ ⊤ := fun s => measure_ne_top _ s
  let miss : ι → Finset V → Set UnitAddCircle := fun i t => (⋃ a ∈ t, arc x v A dir (p i) (w i) a)ᶜ
  let both : ι → Finset V × Finset V → Set UnitAddCircle := fun i k =>
    ⋃ (a : V) (b : V) (_ : Contact x A k.1 k.2 a b), arc x v A dir (p i) (w i) a ∩ arc x v A dir (p i) (w i) b
  have row : ∀ i, p i ≤ ∑ t ∈ F, p i * volume.real (miss i t) + ∑ k ∈ K, p i * volume.real (both i k) := by
    intro i
    rcases (p0 i).eq_or_lt with h | hp
    · rw [← h]; simp
    have cov : (univ : Set UnitAddCircle) ⊆ (⋃ t ∈ F, miss i t) ∪ ⋃ k ∈ K, both i k := by
      intro y _
      by_contra hcon
      simp only [mem_union, mem_iUnion, not_or, not_exists, exists_prop, not_and] at hcon
      obtain ⟨h1, h2⟩ := hcon
      obtain ⟨T₁, hT₁, T₂, hT₂, a, b, hc, ha, hb⟩ := select hx hF A hno {a | y ∈ arc x v A dir (p i) (w i) a} (fun t ht => by
        have := h1 t ht
        simp only [miss, mem_compl_iff, not_not, mem_iUnion, exists_prop] at this
        obtain ⟨a, ha, hy⟩ := this
        refine ⟨a, ha, hy, ?_⟩
        unfold arc at hy
        split_ifs at hy with h
        · exact h.1
        · exact absurd hy (notMem_empty _))
      rcases k3 T₁ hT₁ T₂ hT₂ (by rintro rfl; exact Finset.disjoint_left.1 hc.disj hc.memS hc.memS) with h | h
      · exact h2 _ h (mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨b, mem_iUnion.2 ⟨hc, ha, hb⟩⟩⟩)
      · exact h2 _ h (mem_iUnion.2 ⟨b, mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨⟨hc.disj.symm, hc.memT, hc.memS, hc.avT, hc.avS,
          by rw [real_inner_comm]; exact hc.orth⟩, hb, ha⟩⟩⟩)
    have u1 : volume.real (univ : Set UnitAddCircle) = 1 := by
      rw [measureReal_def, AddCircle.measure_univ, ENNReal.toReal_ofReal zero_le_one]
    have := (measureReal_mono (μ := volume) cov (fin _)).trans (measureReal_union_le _ _)
    rw [u1] at this
    have := this.trans (add_le_add (measureReal_biUnion_finset_le _ _) (measureReal_biUnion_finset_le _ _))
    have := mul_le_mul_of_nonneg_left this hp.le
    rwa [mul_one, mul_add, Finset.mul_sum, Finset.mul_sum] at this
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => row i
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := F), Finset.sum_comm (s := Finset.univ) (t := K)] at hsum
  have zero : ∀ i, p i = 0 → ∀ c, w i c = 0 := fun i h c => le_antisymm (h ▸ w1 i c) (w0 i c)
  refine hsum.trans (add_le_add (Finset.sum_le_sum fun T hT => ?_) ?_)
  · -- a base is hit
    have orth : ∀ {a b}, a ∈ T → b ∈ T → a ≠ b → ⟪x a, x b⟫_ℝ = 0 := fun ha hb hab => ((hF T hT).isClique ha hb hab).2
    rcases hg T hT with ⟨a, aT, b, bT, c, cT, n1, n2, n3, ha, hb, hc, hG⟩ | ⟨a, aT, b, bT, hab, ha, hb, hG⟩
    · have o1 := orth aT bT n1
      have o2 := orth aT cT n2
      have o3 := orth bT cT n3
      have hb' : ∀ i, p i * volume.real (miss i T) ≤ p i - (w i (cosSq v (x a)) + w i (cosSq v (x b)) + w i (cosSq v (x c))) +
          (ovt (p i) (w i) (cosSq v (x a)) (cosSq v (x b)) + ovt (p i) (w i) (cosSq v (x a)) (cosSq v (x c)) +
            ovt (p i) (w i) (cosSq v (x b)) (cosSq v (x c))) := by
        intro i
        rcases (p0 i).eq_or_lt with h | hp
        · rw [← h]; simp [zero i h.symm, ovt]
        have em : miss i T ⊆ (arc x v A dir (p i) (w i) a ∪ (arc x v A dir (p i) (w i) b ∪ arc x v A dir (p i) (w i) c))ᶜ := by
          refine compl_subset_compl.2 (union_subset ?_ (union_subset ?_ ?_))
          · exact subset_biUnion_of_mem (u := fun a => arc x v A dir (p i) (w i) a) aT
          · exact subset_biUnion_of_mem (u := fun a => arc x v A dir (p i) (w i) a) bT
          · exact subset_biUnion_of_mem (u := fun a => arc x v A dir (p i) (w i) a) cT
        have h3 := (measureReal_mono (μ := volume) em (fin _)).trans <| three_sets _ _ _ (arc_meas (x := x) (v := v) (A := A) dir (p i) (w i) a) (arc_meas (x := x) (v := v) (A := A) dir (p i) (w i) b)
          (arc_meas (x := x) (v := v) (A := A) dir (p i) (w i) c)
        have q1 := arc_inter hv hdir hx hA hp (w1 i) o1
        have q2 := arc_inter hv hdir hx hA hp (w1 i) o2
        have q3 := arc_inter hv hdir hx hA hp (w1 i) o3
        rw [← arc_vol (x := x) (v := v) dir hp (w0 i) (w1 i) ha, ← arc_vol (x := x) (v := v) dir hp (w0 i) (w1 i) hb,
          ← arc_vol (x := x) (v := v) dir hp (w0 i) (w1 i) hc]
        refine (mul_le_mul_of_nonneg_left h3 hp.le).trans ?_
        linarith
      refine (Finset.sum_le_sum fun i _ => hb' i).trans ?_
      have ov' : ∀ c d, ov p w c d = ∑ i, ovt (p i) (w i) c d := fun _ _ => rfl
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← ov']
      simp only [U] at hG
      linarith
    · have hb' : ∀ i, p i * volume.real (miss i T) ≤ p i - (w i (cosSq v (x a)) + w i (cosSq v (x b))) +
          ovt (p i) (w i) (cosSq v (x a)) (cosSq v (x b)) := by
        intro i
        rcases (p0 i).eq_or_lt with h | hp
        · rw [← h]; simp [zero i h.symm, ovt]
        have em : miss i T ⊆ (arc x v A dir (p i) (w i) a ∪ arc x v A dir (p i) (w i) b)ᶜ := by
          refine compl_subset_compl.2 (union_subset ?_ ?_)
          · exact subset_biUnion_of_mem (u := fun a => arc x v A dir (p i) (w i) a) aT
          · exact subset_biUnion_of_mem (u := fun a => arc x v A dir (p i) (w i) a) bT
        have h3 := (measureReal_mono (μ := volume) em (fin _)).trans (two_sets _ _ (arc_meas (x := x) (v := v) (A := A) dir (p i) (w i) a)
          (arc_meas (x := x) (v := v) (A := A) dir (p i) (w i) b))
        have q1 := arc_inter hv hdir hx hA hp (w1 i) (orth aT bT hab)
        rw [← arc_vol (x := x) (v := v) dir hp (w0 i) (w1 i) ha, ← arc_vol (x := x) (v := v) dir hp (w0 i) (w1 i) hb]
        refine (mul_le_mul_of_nonneg_left h3 hp.le).trans ?_
        linarith
      refine (Finset.sum_le_sum fun i _ => hb' i).trans ?_
      have ov' : ∀ c d, ov p w c d = ∑ i, ovt (p i) (w i) c d := fun _ _ => rfl
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← ov']
      simp only [U] at hG
      linarith
  · -- right angles between the bases
    have : ∑ k ∈ K, ∑ i, p i * volume.real (both i k) ≤ K.card • C := by
      refine Finset.sum_le_card_nsmul _ _ _ fun k hk => ?_
      by_cases h : ∃ a b, Contact x A k.1 k.2 a b
      · obtain ⟨a, b, hc⟩ := h
        refine le_trans ?_ (hct _ _ (hA a hc.avS) (hA b hc.avT) (height_two hv (hx.ne_zero a) (hx.ne_zero b) hc.orth))
        refine Finset.sum_le_sum fun i _ => ?_
        have eb : both i k ⊆ arc x v A dir (p i) (w i) a ∩ arc x v A dir (p i) (w i) b := by
          intro y hy
          simp only [both, mem_iUnion, exists_prop] at hy
          obtain ⟨a', b', hc', hy⟩ := hy
          obtain ⟨rfl, rfl⟩ := hc.unique hx (hF _ (k2 k hk).1) (hF _ (k2 k hk).2) hc'
          exact hy
        rcases (p0 i).eq_or_lt with h | hp
        · rw [← h]; simp [zero i h.symm]
        exact (mul_le_mul_of_nonneg_left (measureReal_mono eb (fin _)) hp.le).trans (arc_inter hv hdir hx hA hp (w1 i) hc.orth)
      · have eb : ∀ i, both i k = ∅ := fun i => by
          rw [eq_empty_iff_forall_notMem]
          intro y hy
          simp only [both, mem_iUnion, exists_prop] at hy
          obtain ⟨a', b', hc', hy⟩ := hy
          exact h ⟨a', b', hc'⟩
        simp only [eb, measureReal_empty, mul_zero, Finset.sum_const_zero]
        exact hC
    refine this.trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast k1) hC

end SevenApart
