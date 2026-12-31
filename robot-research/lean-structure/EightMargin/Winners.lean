import SevenApart.Random

/-!
# The winner inequality with contacts counted by their ends (027d, inequality (1))

`SevenApart.winners` counts pairs of bases in contact.  Here `K` is a set of unordered pairs of rays that holds the two ends of
every contact: two contacts with the same ends count once.
-/

open MeasureTheory Metric Set
open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)
open NineRequired (D ov ovt U exists_dir three_sets)
open SevenApart

namespace EightMargin

variable {V : Type} {x : V → E} {v : E} {A : Set V} {ι : Type} [Fintype ι] {p : ι → ℝ} {w : ι → ℝ → ℝ} {C : ℝ}

theorem winners {F : Finset (Finset V)} (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (hA : ∀ a ∈ A, 0 < cosSq v (x a))
    (hno : ∀ c : Set V, c ⊆ A → NoRightAngle x c → ∃ t ∈ F, ∀ a ∈ t, a ∉ c)
    (p0 : ∀ i, 0 ≤ p i) (w0 : ∀ i c, 0 ≤ w i c) (w1 : ∀ i c, w i c ≤ p i)
    (hct : ∀ c d, 0 < c → 0 < d → c + d ≤ 1 → ov p w c d ≤ C) (g : Finset V → ℝ) (hg : ∀ T ∈ F, Hit x v A p w T (g T))
    (K : Finset (Sym2 V)) (hK : ∀ k ∈ K, ∃ a b, k = s(a, b) ∧ a ∈ A ∧ b ∈ A ∧ ⟪x a, x b⟫_ℝ = 0)
    (cov : ∀ S ∈ F, ∀ T ∈ F, ∀ a b, Contact x A S T a b → s(a, b) ∈ K) :
    ∑ i, p i ≤ ∑ T ∈ F, (∑ i, p i - g T) + K.card * C := by
  classical
  obtain ⟨dir, hdir⟩ := exists_dir hv
  have fin : ∀ s : Set UnitAddCircle, volume s ≠ ⊤ := fun s => measure_ne_top _ s
  let miss : ι → Finset V → Set UnitAddCircle := fun i t => (⋃ a ∈ t, arc x v A dir (p i) (w i) a)ᶜ
  let both : ι → Sym2 V → Set UnitAddCircle := fun i k => {q | ∀ a ∈ k, q ∈ arc x v A dir (p i) (w i) a}
  have both_eq : ∀ i a b, both i s(a, b) = arc x v A dir (p i) (w i) a ∩ arc x v A dir (p i) (w i) b := fun i a b => by
    ext q; simp only [both, mem_ofPred_eq, Sym2.mem_iff, forall_eq_or_imp, forall_eq, mem_inter_iff]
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
      exact h2 _ (cov T₁ hT₁ T₂ hT₂ a b hc) (by rw [both_eq]; exact ⟨ha, hb⟩)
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
  · -- the contacts
    have : ∑ k ∈ K, ∑ i, p i * volume.real (both i k) ≤ K.card • C := by
      refine Finset.sum_le_card_nsmul _ _ _ fun k hk => ?_
      obtain ⟨a, b, rfl, ha, hb, h0⟩ := hK k hk
      refine le_trans ?_ (hct _ _ (hA a ha) (hA b hb) (height_two hv (hx.ne_zero a) (hx.ne_zero b) h0))
      refine Finset.sum_le_sum fun i _ => ?_
      rcases (p0 i).eq_or_lt with h | hp
      · rw [← h]; simp [zero i h.symm]
      rw [both_eq]
      exact arc_inter hv hdir hx hA hp (w1 i) h0
    rwa [nsmul_eq_mul] at this

end EightMargin
