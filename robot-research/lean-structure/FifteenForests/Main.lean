import FifteenForests.Forest

/-! # Fifteen interiors force a base of interiors (math-model 095e: the corollary and section 1) -/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mem_bases)
open TwoHighStars (Interiors)
open OneCut (RayCritical)
open FrameForest (Interior Side Flip sideGraph)

namespace FifteenForests

variable {V : Type} [Fintype V] {x : V → E} {e : Fin 3 → E}

/-- **The interiors** of the frame `e`: the rays off all three coordinate planes. -/
noncomputable def interiors (x : V → E) (e : Fin 3 → E) : Finset V := Finset.univ.filter fun v => Interior ℝ e (x v)

/-- A base of interiors. -/
def InnerBase (x : V → E) (e : Fin 3 → E) : Prop := ∃ t ∈ bases (orthGraph x), ∀ v ∈ t, Interior ℝ e (x v)

/-- **The sides**: two interiors at a right angle whose span contains an axis.  (`FrameForest.sideGraph`, between interiors.) -/
noncomputable def sides (x : V → E) (e : Fin 3 → E) : SimpleGraph (interiors x e) := (sideGraph ℝ e x).comap Subtype.val

/-- **The classification of 095e**, in numbers: a ray-critical system, of any order, with exactly fifteen interiors and no base of interiors has the rays, right angles and bases of one of the
four systems of the table. -/
def Classification : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), RayCritical x → ∀ e : Fin 3 → E, Orthonormal ℝ e → (interiors x e).card = 15 → ¬InnerBase x e →
    (Fintype.card V, (orthGraph x).edgeFinset.card, (bases (orthGraph x)).card) ∈ ({(33, 76, 18), (35, 82, 19), (35, 80, 20), (37, 85, 21)} : Finset (ℕ × ℕ × ℕ))

/-! ### The corollary -/

theorem fifteen_le (C : Interiors 15) (h : IsKS x) (h30 : Fintype.card V ≤ 30) (he : Orthonormal ℝ e) : 15 ≤ (interiors x e).card := by
  refine (C x h h30 e he).trans (Finset.card_le_card fun v hv => ?_)
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).2⟩

/-- **The corollary of 095e**: in an uncolourable family of at most 30 rays every frame, axes present or not, has at least sixteen interiors, or exactly fifteen and a base among them. -/
theorem sixteen_or_base (C : Interiors 15) (K : Classification) (h : IsKS x) (h30 : Fintype.card V ≤ 30) (he : Orthonormal ℝ e) :
    16 ≤ (interiors x e).card ∨ (interiors x e).card = 15 ∧ InnerBase x e := by
  have h15 := fifteen_le C h h30 he
  by_cases n : 16 ≤ (interiors x e).card
  · exact Or.inl n
  refine Or.inr ⟨by omega, ?_⟩
  obtain ⟨S, hS⟩ := TwoRings.exists_critical_sub h
  have cS : Fintype.card S ≤ 30 := by rw [Fintype.card_coe]; exact (Finset.card_le_univ S).trans h30
  have a := fifteen_le C hS.ks cS he
  have b : (interiors (fun v : S => x v) e).card ≤ (interiors x e).card := by
    refine Finset.card_le_card_of_injOn (fun v => v.1) (fun v hv => ?_) fun v _ w _ q => Subtype.ext q
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).2⟩
  by_contra no
  have q := K _ hS e he (by omega) fun ⟨t, ht, all⟩ => no ⟨t.map (Function.Embedding.subtype _), ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at q
    omega
  · obtain ⟨t1, t2⟩ := mem_bases.1 ht
    refine mem_bases.2 ⟨fun u hu v hv n => ?_, by rw [Finset.card_map, t2]⟩
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.1 hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 hv
    exact orthGraph_adj.2 ⟨n, (orthGraph_adj.1 (t1 u' hu' v' hv' fun q => n (by rw [q]))).2⟩
  · intro v hv
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 hv
    exact all v' hv'

/-- **In particular**: at a base attaining `d(x) + d(y) + d(z) = N - 12` there is a base each of whose rays is at a right angle to none of the three, and equal to none. -/
theorem base_off (C : Interiors 15) (K : Classification) (h : IsKS x) (h30 : Fintype.card V ≤ 30) {F : Finset V} (hF : F ∈ bases (orthGraph x))
    (d : ∑ v ∈ F, (orthGraph x).degree v + 12 = Fintype.card V) : ∃ t ∈ bases (orthGraph x), ∀ a ∈ t, ∀ v ∈ F, ⟪x v, x a⟫_ℝ ≠ 0 := by
  have hx : BowTies.IsRays x := ⟨h.ne_zero, h.not_parallel⟩
  obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := Finset.card_eq_three.1 (mem_bases.1 hF).2
  have adj := (mem_bases.1 hF).1
  have o1 := adj p (by simp) q (by simp) pq
  have o2 := adj p (by simp) r (by simp) pr
  have o3 := adj q (by simp) r (by simp) qr
  let b : Fin 3 → V := ![p, q, r]
  have hb : FrameForest.IsFrame (orthGraph x) b := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact o1
      | exact o2
      | exact o3
      | exact o1.symm
      | exact o2.symm
      | exact o3.symm
  have he := FrameForest.axes_orthonormal hx hb
  have ax : ∀ i v, ⟪FrameForest.axes x b i, x v⟫_ℝ ≠ 0 ↔ ⟪x (b i), x v⟫_ℝ ≠ 0 := fun i v => by
    rw [FrameForest.axes, real_inner_smul_left]
    simp [h.ne_zero (b i)]
  have c : (FrameForest.inner (orthGraph x) b).card + ∑ i, (orthGraph x).degree (b i) = Fintype.card V + 3 := by
    convert FrameForest.card_inner hb (FrameForest.noSquare hx)
  have eq : interiors x (FrameForest.axes x b) = FrameForest.inner (orthGraph x) b := by
    ext v
    unfold FrameForest.inner interiors
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [FrameForest.inner_iff hb]
    exact forall_congr' fun i => ax i v
  have sum : ∑ v ∈ ({p, q, r} : Finset V), (orthGraph x).degree v = ∑ i, (orthGraph x).degree (b i) := by
    rw [Finset.sum_insert (by simp [pq, pr]), Finset.sum_insert (by simp [qr]), Finset.sum_singleton, Fin.sum_univ_three, add_assoc]; rfl
  rw [← eq] at c
  rcases sixteen_or_base C K h h30 he with k | ⟨-, t, ht, all⟩
  · omega
  · refine ⟨t, ht, fun a ha v hv => ?_⟩
    have i := fun j => (ax j a).1 (all a ha j)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [i 0, i 1, i 2]

/-! ### Section 1 -/

/-- In a base with an interior `u` and a ray `c` at a right angle to the axis `i`, the third ray is interior too. -/
theorem third_interior (he : Orthonormal ℝ e) {u b c : E} (b0 : b ≠ 0) (c0 : c ≠ 0) (ub : ⟪u, b⟫_ℝ = 0) (uc : ⟪u, c⟫_ℝ = 0) (bc : ⟪b, c⟫_ℝ = 0) (hu : Interior ℝ e u) {i : Fin 3}
    (ci : ⟪e i, c⟫_ℝ = 0) : Interior ℝ e b := by
  intro j bj
  have u0 : u ≠ 0 := by rintro rfl; exact hu i (inner_zero_right _)
  have nn : ∀ {w : E}, w ≠ 0 → ‖‖w‖⁻¹ • w‖ = 1 := fun {w} h => by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
  have fr : TriangleRules.IsFrame (‖u‖⁻¹ • u) (‖b‖⁻¹ • b) (‖c‖⁻¹ • c) :=
    ⟨nn u0, nn b0, nn c0, by simp [real_inner_smul_left, real_inner_smul_right, ub], by simp [real_inner_smul_left, real_inner_smul_right, uc], by simp [real_inner_smul_left, real_inner_smul_right, bc]⟩
  have key : ∀ k, k ≠ i → (k = j ∨ i = j) → False := fun k ki or' => by
    have z := fr.inner (e k) (e i)
    rw [he.2 ki] at z
    simp only [real_inner_smul_left, real_inner_smul_right] at z
    have bz : ⟪e k, b⟫_ℝ = 0 ∨ ⟪e i, b⟫_ℝ = 0 := by rcases or' with rfl | rfl; exacts [Or.inl bj, Or.inr bj]
    have n0 := inv_ne_zero (norm_ne_zero_iff.2 u0)
    have ui := hu i; have uk := hu k
    have e0 : (‖b‖⁻¹ * ⟪e k, b⟫_ℝ) * (‖b‖⁻¹ * ⟪e i, b⟫_ℝ) = 0 := by rcases bz with q | q <;> rw [q] <;> ring
    have p0 := mul_ne_zero (mul_ne_zero n0 uk) (mul_ne_zero n0 ui)
    apply p0
    rw [ci] at z
    linear_combination -z - e0
  by_cases q : j = i
  · obtain ⟨k, hk⟩ := exists_ne i
    exact key k hk (Or.inr q.symm)
  · exact key j q (Or.inl rfl)

/-- **Every interior has a side**, if the system is critical and no base consists of interiors. -/
theorem side_mate (hc : RayCritical x) (he : Orthonormal ℝ e) (no : ¬InnerBase x e) {v : V} (hv : Interior ℝ e (x v)) : ∃ w, Interior ℝ e (x w) ∧ (sideGraph ℝ e x).Adj v w := by
  obtain ⟨t, ht, vt⟩ := SixUntouched.covered_of hc v
  have h := hc.ks
  obtain ⟨c, ct, hcn⟩ : ∃ c ∈ t, ¬Interior ℝ e (x c) := by
    by_contra k; push Not at k; exact no ⟨t, ht, k⟩
  have cv : c ≠ v := by rintro rfl; exact hcn hv
  obtain ⟨b, bt, bv, bc⟩ := TwoThreefold.third ht v c
  have adj := (mem_bases.1 ht).1
  have vb := (orthGraph_adj.1 (adj v vt b bt bv.symm)).2
  have vc := (orthGraph_adj.1 (adj v vt c ct cv.symm)).2
  have b_c := (orthGraph_adj.1 (adj b bt c ct bc)).2
  unfold FrameForest.Interior at hcn
  push Not at hcn
  obtain ⟨i, ci⟩ := hcn
  have hb := third_interior he (h.ne_zero b) (h.ne_zero c) vb vc b_c hv ci
  refine ⟨b, hb, bv.symm, Or.inl ⟨i, (FrameForest.side_iff_flip (by simp) he).1 ⟨hv, hb, vb, x c, h.ne_zero c, ?_, ?_, ?_⟩⟩⟩
  · rw [real_inner_comm]; exact vc
  · rw [real_inner_comm]; exact b_c
  · rw [real_inner_comm]; exact ci

/-- **At most three sides at an interior**, one for each axis. -/
theorem sides_le (h : IsKS x) (v : interiors x e) : (sides x e).degree v ≤ 3 := by
  have lab : ∀ w : interiors x e, (sides x e).Adj v w → ∃ i, Flip ℝ e i (x v) (x w) := by
    rintro w ⟨-, ⟨i, hi⟩ | ⟨i, hi⟩⟩
    exacts [⟨i, hi⟩, ⟨i, hi.symm⟩]
  have : ∀ w ∈ (sides x e).neighborFinset v, ∃ i : Fin 3, Flip ℝ e i (x v) (x w) := fun w hw => lab w ((SimpleGraph.mem_neighborFinset _ _ _).1 hw)
  choose! f hf using this
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (Finset.card_le_card_of_injOn (t := Finset.univ) f (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) fun w hw w' hw' q => ?_).trans (by simp)
  by_contra n
  have a := hf w hw
  rw [q] at a
  obtain ⟨r, hr⟩ := a.unique (hf w' hw')
  exact h.not_parallel _ _ (fun z => n (Subtype.ext z)) r hr

/-- **Section 1 of 095e.**  A ray-critical system of any order with exactly fifteen interiors and no base of interiors: the sides form a forest without isolated vertices, with at least eight
edges.  With eight or nine edges it is one of the six forests (`forests`; the numbers in brackets count the vertices of degree one, two and three of a component). -/
theorem six_forests (hc : RayCritical x) (he : Orthonormal ℝ e) (h15 : (interiors x e).card = 15) (no : ¬InnerBase x e) :
    (sides x e).IsAcyclic ∧ (∀ v, 1 ≤ (sides x e).degree v ∧ (sides x e).degree v ≤ 3) ∧ 8 ≤ (sides x e).edgeFinset.card ∧
    ((sides x e).edgeFinset.card = 8 → count (sides x e) (2, 0, 0) = 6 ∧ count (sides x e) (2, 1, 0) = 1) ∧
    ((sides x e).edgeFinset.card = 9 →
      (count (sides x e) (2, 0, 0) = 5 ∧ count (sides x e) (3, 1, 1) = 1) ∨
      (count (sides x e) (2, 0, 0) = 4 ∧ count (sides x e) (3, 0, 1) = 1 ∧ count (sides x e) (2, 1, 0) = 1) ∨
      (count (sides x e) (2, 0, 0) = 5 ∧ count (sides x e) (2, 3, 0) = 1) ∨
      (count (sides x e) (2, 0, 0) = 4 ∧ count (sides x e) (2, 1, 0) = 1 ∧ count (sides x e) (2, 2, 0) = 1) ∨
      (count (sides x e) (2, 0, 0) = 3 ∧ count (sides x e) (2, 1, 0) = 3)) := by
  have ac : (sides x e).IsAcyclic := (FrameForest.forest he (by simp) x hc.ks.not_parallel).comap ⟨Subtype.val, fun h => h⟩ Subtype.val_injective
  have d1 : ∀ v, 1 ≤ (sides x e).degree v := fun v => by
    obtain ⟨w, hw, a⟩ := side_mate hc he no (Finset.mem_filter.1 v.2).2
    exact Finset.card_pos.2 ⟨⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩⟩, (SimpleGraph.mem_neighborFinset _ _ _).2 a⟩
  have d3 := sides_le (e := e) hc.ks
  have f := forests ac (by rw [Fintype.card_coe]; exact h15) d1 d3
  exact ⟨ac, fun v => ⟨d1 v, d3 v⟩, f.2⟩

end FifteenForests
