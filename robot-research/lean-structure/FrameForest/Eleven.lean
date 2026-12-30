import FrameForest.Few

/-!
# Eleven bases (math-model 033b), and the theorem

Shorter than the text: the savings at private rays are not needed.
-/

open scoped InnerProductSpace
open Classical TriangleRules
open NoFourfold (through Shared)
open FlatBudget (sharedIn numShared numPairs Z)

namespace FrameForest

variable {V : Type} [Fintype V] {x : V → E}

namespace Sys
variable (h : Sys x)
include h

/-- `z` of a shared ray, from the numbers of shared rays of its two bases. -/
lemma Z_ge {v : V} (hv : Shared (bases (orthGraph x)) v) {s t : Bs x} (hst : s ≠ t) (vs : v ∈ s.1)
    (vt : v ∈ t.1) : ((H x).degree s - 1) + ((H x).degree t - 1) ≤ Z (bases (orthGraph x)) v := by
  have ms : s.1 ∈ through (bases (orthGraph x)) v := Finset.mem_filter.2 ⟨s.2, vs⟩
  have mt : t.1 ∈ through (bases (orthGraph x)) v := Finset.mem_filter.2 ⟨t.2, vt⟩
  rw [degree_H h.rays h.flat, degree_H h.rays h.flat, ← FlatBudget.card_mt ms hv, ← FlatBudget.card_mt mt hv, Z,
    ← Finset.sum_pair (f := fun s => (FlatBudget.mt (bases (orthGraph x)) s v).card)
      (fun e => hst (Subtype.ext e))]
  exact Finset.sum_le_sum_of_subset fun a ha => by
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact ms
    · rw [Finset.mem_singleton.1 ha]; exact mt

/-- The number of extra neighbours, summed over all rays, is even. -/
lemma even_m : ∃ E, ∑ v, m (orthGraph x) v = 2 * E := by
  refine ⟨_, Eq.trans ?_ (FlatBudget.sum_ext (G := orthGraph x) (T := bases (orthGraph x)))⟩
  rw [Finset.filter_true_of_mem (p := NoFourfold.Covered (bases (orthGraph x))) fun v _ => h.cov v]
  exact Finset.sum_congr rfl fun v _ => (ext_card h.cov v).symm

/-- **Eleven bases.** -/
theorem eleven (hT : Fintype.card (Bs x) = 11)
    (hw : (H x).edgeFinset.card = 3 ∨ (H x).edgeFinset.card = 4) :
    ∃ b, IsFrame (orthGraph x) b ∧ Good20 x b := by
  by_contra hc
  have h1 : ∀ t : Bs x, (D (orthGraph x) t.1 : ℤ) ≤ 6 := by
    intro t
    by_contra hD
    obtain ⟨b, hb, e⟩ := frame t
    exact hc ⟨b, hb, h.finish hb (h.not_stuck (by omega) hb) (by rw [e, hT]; omega)⟩
  have h2 := h.sixty_five
  have h3 := sum_le_const h1
  have hI := h.ineq
  rw [hT] at h3
  obtain ⟨n₁, n₂, n₃, d1, d2, d3, c1, c2, c3, c4⟩ := degree_counts h.deg3
  have h4 := h.excess (by omega) ({v | 2 ≤ (H x).degree v} : Finset (Bs x))
  have h5 := e_le (H := H x) ({v | 2 ≤ (H x).degree v} : Finset (Bs x))
  rw [c2] at h4
  rw [c4] at h2 hI
  push_cast at h3
  have n3 : n₃ = 1 := by omega
  have n1 : n₁ = 3 := by omega
  have n2 : n₂ + 3 = (H x).edgeFinset.card := by omega
  subst n3 n1
  -- the base `C` with three shared rays
  obtain ⟨C, hC⟩ := Finset.card_eq_one.1 d3.symm
  have dC : (H x).degree C = 3 := by
    have : C ∈ ({v | (H x).degree v = 3} : Finset (Bs x)) := by rw [hC]; simp
    exact (Finset.mem_filter.1 this).2
  have uC : ∀ t, (H x).degree t = 3 → t = C := fun t ht =>
    Finset.mem_singleton.1 (by rw [← hC]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩)
  have allS : ∀ v ∈ C.1, Shared (bases (orthGraph x)) v := by
    have e := degree_H h.rays h.flat C
    rw [dC, sharedIn, ← (isBase C.2).card_eq] at e
    exact Finset.filter_card_eq e.symm
  have other : ∀ v ∈ C.1, ∃ t : Bs x, t ≠ C ∧ v ∈ t.1 ∧ 1 ≤ (H x).degree t := by
    intro v hv
    obtain ⟨a, ha, c, hc, hac, va, vc⟩ := allS v hv
    have : ∃ s : Bs x, s ≠ C ∧ v ∈ s.1 := by
      by_cases h : a = C.1
      · exact ⟨⟨c, hc⟩, fun e => hac (h.trans (congrArg Subtype.val e).symm), vc⟩
      · exact ⟨⟨a, ha⟩, fun e => h (congrArg Subtype.val e), va⟩
    obtain ⟨s, hs, hvs⟩ := this
    refine ⟨s, hs, hvs, ?_⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.2 ⟨C, by rw [SimpleGraph.mem_neighborFinset]; exact ⟨hs, v, hvs, hv⟩⟩
  have Z2 : ∀ v ∈ C.1, 2 ≤ Z (bases (orthGraph x)) v := fun v hv => by
    obtain ⟨t, ht, hvt, -⟩ := other v hv
    have := h.Z_ge (allS v hv) ht.symm hv hvt
    omega
  have sv : ∀ v ∈ C.1, (m (orthGraph x) v = 1 → 66154 ≤ save x v) ∧
      (2 ≤ m (orthGraph x) v → 311048 ≤ save x v) ∧
      (m (orthGraph x) v = 1 → 3 ≤ Z (bases (orthGraph x)) v → 155524 ≤ save x v) := fun v hv => by
    unfold save
    rw [ite_eq_left ⟨allS v hv, Z2 v hv⟩]
    refine ⟨fun q => ?_, fun q => ?_, fun q q' => ?_⟩ <;> split_ifs <;> omega
  have kC : ∀ v ∈ C.1, k (orthGraph x) v = 2 := fun v hv =>
    le_antisymm (h.flat v) (FlatBudget.shared_iff.1 (allS v hv))
  have DC : D (orthGraph x) C.1 = ∑ v ∈ C.1, m (orthGraph x) v + 3 := by
    have : ∑ v ∈ C.1, (k (orthGraph x) v - 1) = ∑ _v ∈ C.1, 1 :=
      Finset.sum_congr rfl fun v hv => by rw [kC v hv]
    rw [D, Finset.sum_add_distrib, this, Finset.sum_const, (isBase C.2).card_eq]
    rfl
  have hsum : (∑ t : Bs x, (D (orthGraph x) t.1 : ℤ)) ≤ 60 + D (orthGraph x) C.1 := by
    have : ∀ t : Bs x, (D (orthGraph x) t.1 : ℤ) ≤ 6 + if t = C then (D (orthGraph x) C.1 : ℤ) - 6 else 0 := by
      intro t
      split_ifs with q
      · rw [q]; omega
      · have := h1 t; omega
    refine (Finset.sum_le_sum fun t _ => this t).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ C, ite_eq_left (Finset.mem_univ C),
      Finset.sum_const, Finset.card_univ, hT]
    norm_num; linarith
  have hsave : ∑ v ∈ C.1, (save x v : ℤ) ≤ ∑ v, (save x v : ℤ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Int.natCast_nonneg _
  -- the parity for three shared rays
  have par : (H x).edgeFinset.card = 3 → ∑ v ∈ C.1, m (orthGraph x) v = 3 →
      (∑ t : Bs x, (D (orthGraph x) t.1 : ℤ)) ≠ 66 := by
    intro w3 m3 h66
    have e1 : ∑ t ∈ bases (orthGraph x), D (orthGraph x) t = 66 := by
      rw [← sum_basesN]; exact_mod_cast h66
    rw [sum_D h.flat] at e1
    have e2 := edges_H h.rays h.flat
    have e3 : Finset.univ.filter (Shared (bases (orthGraph x))) = C.1 := by
      symm
      refine Finset.eq_of_subset_of_card_le (fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, allS v hv⟩) ?_
      rw [(isBase C.2).card_eq, ← w3, e2]; rfl
    have e4 : ∑ v, k (orthGraph x) v * m (orthGraph x) v =
        ∑ v, m (orthGraph x) v + ∑ v ∈ C.1, m (orthGraph x) v := by
      rw [← e3, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      have a1 := h.flat v
      have a2 : 1 ≤ k (orthGraph x) v := by obtain ⟨t, ht, hv⟩ := h.cov v; exact one_le_k ht hv
      have a3 : Shared (bases (orthGraph x)) v ↔ 2 ≤ k (orthGraph x) v := FlatBudget.shared_iff
      simp only [a3]
      split_ifs with a4
      · rw [le_antisymm a1 a4]; ring
      · rw [show k (orthGraph x) v = 1 by omega]; ring
    obtain ⟨E, hE⟩ := h.even_m
    omega
  -- a neighbour with two shared rays for four shared rays
  have four : (H x).edgeFinset.card = 4 → ∃ v ∈ C.1, 3 ≤ Z (bases (orthGraph x)) v := by
    intro w4
    obtain ⟨t', ht'⟩ := Finset.card_eq_one.1 (show ({v | (H x).degree v = 2} : Finset (Bs x)).card = 1 by omega)
    have dt : (H x).degree t' = 2 := by
      have : t' ∈ ({v | (H x).degree v = 2} : Finset (Bs x)) := by rw [ht']; simp
      exact (Finset.mem_filter.1 this).2
    have ut : ∀ t, (H x).degree t = 2 → t = t' := fun t ht =>
      Finset.mem_singleton.1 (by rw [← ht']; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩)
    have tC : t' ≠ C := by rintro rfl; omega
    by_cases hadj : (H x).Adj C t'
    · obtain ⟨-, v, vC, vt⟩ := hadj
      exact ⟨v, vC, by have := h.Z_ge (allS v vC) tC.symm vC vt; omega⟩
    exfalso
    have pos : ∀ {a c}, (H x).Adj a c → 1 ≤ (H x).degree c := fun {a c} hac => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.2 ⟨a, by rw [SimpleGraph.mem_neighborFinset]; exact hac.symm⟩
    have one : ∀ {a c}, (H x).Adj a c → c ≠ C → c ≠ t' → (H x).degree c = 1 := fun {a c} hac h1 h2 => by
      have a1 := pos hac; have a2 := h.deg3 c
      have a3 : (H x).degree c ≠ 3 := fun q => h1 (uC c q)
      have a4 : (H x).degree c ≠ 2 := fun q => h2 (ut c q)
      omega
    have e1 : (H x).neighborFinset C = ({v | (H x).degree v = 1} : Finset (Bs x)) := by
      refine Finset.eq_of_subset_of_card_le (fun c hc => ?_) (by
        rw [SimpleGraph.card_neighborFinset_eq_degree, dC, ← d1])
      rw [SimpleGraph.mem_neighborFinset] at hc
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, one hc hc.ne' (by rintro rfl; exact hadj hc)⟩
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < ((H x).neighborFinset t').card by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; omega)
    rw [SimpleGraph.mem_neighborFinset] at ha
    have da := one ha (by rintro rfl; exact hadj ha.symm) ha.ne'
    have aC : (H x).Adj C a := by
      rw [← SimpleGraph.mem_neighborFinset, e1]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, da⟩
    have := Finset.card_le_card (show {C, t'} ⊆ (H x).neighborFinset a by
      intro c hc
      rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact aC.symm
      · rw [Finset.mem_singleton.1 hc]; exact ha.symm)
    rw [Finset.card_pair tC.symm, SimpleGraph.card_neighborFinset_eq_degree] at this
    omega
  obtain ⟨r₁, r₂, r₃, h12, h13, h23, hr⟩ := Finset.card_eq_three.1 (isBase C.2).card_eq
  have s3 : ∀ f : V → ℕ, ∑ v ∈ C.1, f v = f r₁ + f r₂ + f r₃ := fun f => by
    rw [hr, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, add_assoc]
  have s3' : ∑ v ∈ C.1, (save x v : ℤ) = save x r₁ + save x r₂ + save x r₃ := by exact_mod_cast s3 (save x)
  rw [s3'] at hsave
  rw [s3] at DC par
  obtain ⟨p1, p2, p3⟩ := sv r₁ (by rw [hr]; simp)
  obtain ⟨q1, q2, q3⟩ := sv r₂ (by rw [hr]; simp)
  obtain ⟨o1, o2, o3⟩ := sv r₃ (by rw [hr]; simp)
  have hDC := h1 C
  rcases hw with w3 | w4
  · have := par w3
    omega
  · obtain ⟨v, hv, hz⟩ := four w4
    rw [hr] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> omega

end Sys

/-- **At most `n - 20` starting rays (math-model 033b)**, in the graph form: `x` a system of different
rays whose graph of right angles is vertex-critical, every ray in at most two bases, `n = 29` or `30`
rays, 11, 12 or 13 bases.  Some base `b` and at most `n - 20` further rays, none of them in a coordinate
plane of `b`, generate everything by common perpendiculars. -/
theorem few_frame (hx : BowTies.IsRays x) (hc : Critical (orthGraph x)) (hF : ∀ v, k (orthGraph x) v ≤ 2)
    (hn : Fintype.card V = 29 ∨ Fintype.card V = 30)
    (hT : (bases (orthGraph x)).card = 11 ∨ (bases (orthGraph x)).card = 12 ∨ (bases (orthGraph x)).card = 13) :
    ∃ b, IsFrame (orthGraph x) b ∧ Good20 x b := by
  have h : Sys x := ⟨hx, hc, hF⟩
  have c := h.count
  rw [← Fintype.card_coe (bases (orthGraph x))] at hT
  rcases hT with hT | hT | hT
  · refine h.eleven hT ?_; rw [hT] at c; omega
  · refine h.twelve hT ?_; rw [hT] at c; omega
  · refine h.thirteen hT ?_; rw [hT] at c; omega

end FrameForest
