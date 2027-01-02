import FifteenForests.Main
import LooseFull.Family

/-!
# Fifteen interiors: six to eight sides and two bases of interiors (math-model 095g, 095h)
-/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mem_bases mul)
open TwoHighStars (Interiors)
open OneCut (RayCritical)
open FrameForest (Interior Side Flip sideGraph)
open FifteenForests (interiors InnerBase sides)

namespace SixToEight

variable {V : Type} [Fintype V] {x : V → E} {e : Fin 3 → E}

/-- The bases that consist of interiors. -/
noncomputable def innerBases (x : V → E) (e : Fin 3 → E) : Finset (Finset V) := (bases (orthGraph x)).filter fun t => ∀ v ∈ t, Interior ℝ e (x v)
theorem mem_inner {t : Finset V} : t ∈ innerBases x e ↔ t ∈ bases (orthGraph x) ∧ ∀ v ∈ t, Interior ℝ e (x v) := by simp [innerBases]
/-- The number of sides. -/
noncomputable def nsides (x : V → E) (e : Fin 3 → E) : ℕ := (sides x e).edgeFinset.card

/-! ### The classifications, as numbers, for ray-critical systems of any order with exactly fifteen interiors -/

/-- **095f**: one base of interiors. Rays, sides and bases are as in one of the eight rows. -/
def OneBase : Prop := ∀ {V : Type} [Fintype V] (x : V → E), RayCritical x → ∀ e : Fin 3 → E, Orthonormal ℝ e → (interiors x e).card = 15 → (innerBases x e).card = 1 →
  (Fintype.card V, nsides x e, (bases (orthGraph x)).card) ∈ ({(34, 8, 18), (34, 9, 19), (35, 9, 19), (36, 8, 19)} : Finset (ℕ × ℕ × ℕ))

/-- **095g**: nine sides. One base of interiors, and 34 or 35 rays. -/
def NineSides : Prop := ∀ {V : Type} [Fintype V] (x : V → E), RayCritical x → ∀ e : Fin 3 → E, Orthonormal ℝ e → (interiors x e).card = 15 → nsides x e = 9 → (innerBases x e).card = 1 ∧ (Fintype.card V = 34 ∨ Fintype.card V = 35)

/-- **095b to 095d**: no system with ten or more sides through 32 rays. -/
def MoreSides : Prop := ∀ {V : Type} [Fintype V] (x : V → E), RayCritical x → ∀ e : Fin 3 → E, Orthonormal ℝ e → (interiors x e).card = 15 → 10 ≤ nsides x e → 33 ≤ Fintype.card V

/-- **095h**: at most five sides. 39 rays, three sides, three bases of interiors. -/
def FewSides : Prop := ∀ {V : Type} [Fintype V] (x : V → E), RayCritical x → ∀ e : Fin 3 → E, Orthonormal ℝ e → (interiors x e).card = 15 → nsides x e ≤ 5 → Fintype.card V = 39 ∧ nsides x e = 3 ∧ (innerBases x e).card = 3

/-! ### Sides and components -/

theorem components {W : Type} [Fintype W] {G : SimpleGraph W} (ac : G.IsAcyclic) : G.edgeFinset.card + Fintype.card G.ConnectedComponent = Fintype.card W := by
  have s := G.sum_degrees_eq_twice_card_edges
  have p : ∑ c : G.ConnectedComponent, (∑ v ∈ FifteenForests.vertsOf c, G.degree v + 2) = ∑ c : G.ConnectedComponent, 2 * (FifteenForests.vertsOf c).card := Finset.sum_congr rfl fun c _ => FifteenForests.part_sum ac c
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at p
  have a : ∑ c : G.ConnectedComponent, ∑ v ∈ FifteenForests.vertsOf c, G.degree v = ∑ v, G.degree v := Finset.sum_fiberwise_of_maps_to (fun v _ => Finset.mem_univ _) _
  have b : ∑ c : G.ConnectedComponent, (FifteenForests.vertsOf c).card = Fintype.card W := (Finset.card_eq_sum_card_fiberwise (f := G.connectedComponentMk) (t := Finset.univ) fun v _ => Finset.mem_coe.2 (Finset.mem_univ _)).symm
  rw [a, b, s, Finset.sum_const, Finset.card_univ, smul_eq_mul] at p
  omega

theorem acyclic (h : IsKS x) (he : Orthonormal ℝ e) : (sides x e).IsAcyclic := (FrameForest.forest he (by simp) x h.not_parallel).comap ⟨Subtype.val, fun h => h⟩ Subtype.val_injective

/-- **Ray-critical systems through 32 rays** (095g): at most eight sides, at least seven components. -/
theorem critical_eight (N : NineSides) (M : MoreSides) (hc : RayCritical x) (h32 : Fintype.card V ≤ 32) (he : Orthonormal ℝ e) (h15 : (interiors x e).card = 15) :
    nsides x e ≤ 8 ∧ 7 ≤ Fintype.card (sides x e).ConnectedComponent := by
  have a : nsides x e ≤ 8 := by
    by_contra k
    by_cases n : nsides x e = 9
    · have := (N x hc e he h15 n).2; omega
    · have := M x hc e he h15 (by omega); omega
  have c := components (acyclic (e := e) hc.ks he)
  rw [Fintype.card_coe, h15] at c
  have c' : nsides x e + Fintype.card (sides x e).ConnectedComponent = 15 := by rw [← c]; unfold nsides; congr!
  exact ⟨a, by omega⟩

/-- **All fifteen interiors stay** in a critical subset, with their sides. -/
theorem retained (C : Interiors 15) (h : IsKS x) (h30 : Fintype.card V ≤ 30) (he : Orthonormal ℝ e) (h15 : (interiors x e).card = 15) :
    ∃ S : Finset V, RayCritical (fun v : S => x v) ∧ Fintype.card S ≤ 30 ∧ (interiors (fun v : S => x v) e).card = 15 ∧ nsides (fun v : S => x v) e = nsides x e ∧ (innerBases (fun v : S => x v) e).card ≤ (innerBases x e).card := by
  obtain ⟨S, hS⟩ := TwoRings.exists_critical_sub h
  have cS : Fintype.card S ≤ 30 := by rw [Fintype.card_coe]; exact (Finset.card_le_univ S).trans h30
  have a := FifteenForests.fifteen_le C hS.ks cS he
  have b : (interiors (fun v : S => x v) e).card ≤ (interiors x e).card := by
    refine Finset.card_le_card_of_injOn (fun v => v.1) (fun v hv => ?_) fun v _ w _ q => Subtype.ext q
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).2⟩
  have c : (interiors (fun v : S => x v) e).card = 15 := by omega
  refine ⟨S, hS, cS, c, ?_, ?_⟩
  · let φ : interiors (fun v : S => x v) e → interiors x e := fun v => ⟨v.1.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 v.2).2⟩⟩
    have inj : Function.Injective φ := fun v w q => Subtype.ext (Subtype.ext (congrArg (fun z => z.1) q))
    have bij : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).2 ⟨inj, by rw [Fintype.card_coe, Fintype.card_coe, c, h15]⟩
    have iso : sides (fun v : S => x v) e ≃g sides x e := ⟨Equiv.ofBijective φ bij, fun {v w} => by
      change (φ v).1 ≠ (φ w).1 ∧ _ ↔ v.1 ≠ w.1 ∧ _
      refine and_congr (not_congr ⟨fun q => Subtype.ext q, fun q => congrArg (fun z : S => z.1) q⟩) Iff.rfl⟩
    exact iso.card_edgeFinset_eq
  · refine Finset.card_le_card_of_injOn (fun t => t.map (Function.Embedding.subtype _)) (fun t ht => ?_) fun t _ t' _ q => Finset.map_injective _ q
    have ht := Finset.mem_coe.1 ht
    obtain ⟨ht, all⟩ := mem_inner.1 ht
    obtain ⟨t1, t2⟩ := mem_bases.1 ht
    refine Finset.mem_filter.2 ⟨mem_bases.2 ⟨fun u hu v hv n => ?_, by rw [Finset.card_map, t2]⟩, fun v hv => ?_⟩
    · obtain ⟨u', hu', rfl⟩ := Finset.mem_map.1 hu
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 hv
      exact orthGraph_adj.2 ⟨n, (orthGraph_adj.1 (t1 u' hu' v' hv' fun q => n (by rw [q]))).2⟩
    · obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 hv
      exact all v' hv'

/-- **The consequence of 095g and 095h**: in every uncolourable family through 30 rays, critical or not, a frame with exactly fifteen interiors has six to eight sides, seven to nine components,
and at least two bases of interiors. -/
theorem six_to_eight (C : Interiors 15) (Z : FifteenForests.Classification) (O : OneBase) (N : NineSides) (M : MoreSides) (F : FewSides) (h : IsKS x) (h30 : Fintype.card V ≤ 30) (he : Orthonormal ℝ e) (h15 : (interiors x e).card = 15) :
    6 ≤ nsides x e ∧ nsides x e ≤ 8 ∧ 7 ≤ Fintype.card (sides x e).ConnectedComponent ∧ Fintype.card (sides x e).ConnectedComponent ≤ 9 ∧ 2 ≤ (innerBases x e).card := by
  obtain ⟨S, hS, cS, c15, cs, cb⟩ := retained C h h30 he h15
  have up := (critical_eight N M hS (by omega) he c15).1
  have lo : 6 ≤ nsides (fun v : S => x v) e := by
    by_contra k
    have := (F _ hS e he c15 (by omega)).1; omega
  have two : 2 ≤ (innerBases (fun v : S => x v) e).card := by
    by_contra k
    have : (innerBases (fun v : S => x v) e).card = 0 ∨ (innerBases (fun v : S => x v) e).card = 1 := by omega
    rcases this with z | z
    · have q := Z _ hS e he c15 fun ⟨t, ht, all⟩ => by
        have m : t ∈ innerBases (fun v : S => x v) e := mem_inner.2 ⟨ht, all⟩
        have := Finset.card_pos.2 ⟨t, m⟩; omega
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at q; omega
    · have q := O _ hS e he c15 z
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at q; omega
  have c := components (acyclic (e := e) h he)
  rw [Fintype.card_coe, h15] at c
  rw [cs] at up lo
  have c' : nsides x e + Fintype.card (sides x e).ConnectedComponent = 15 := by rw [← c]; unfold nsides; congr!
  exact ⟨lo, up, by omega, by omega, two.trans cb⟩

/-! ### Right angles among the interiors -/

/-- Two different rays of a base and a vector at a right angle to both: the third ray lies on every plane that contains the vector. -/
theorem normal (h : IsKS x) {p q c : V} (pq : ⟪x p, x q⟫_ℝ = 0) (pc : ⟪x p, x c⟫_ℝ = 0) (qc : ⟪x q, x c⟫_ℝ = 0) {n a : E} (n0 : n ≠ 0) (np : ⟪n, x p⟫_ℝ = 0) (nq : ⟪n, x q⟫_ℝ = 0) (na : ⟪n, a⟫_ℝ = 0) : ⟪a, x c⟫_ℝ = 0 := by
  have nn : ∀ {w : E}, w ≠ 0 → ‖‖w‖⁻¹ • w‖ = 1 := fun {w} h => by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
  have fr : TriangleRules.IsFrame (‖x p‖⁻¹ • x p) (‖x q‖⁻¹ • x q) (‖x c‖⁻¹ • x c) :=
    ⟨nn (h.ne_zero _), nn (h.ne_zero _), nn (h.ne_zero _), by simp [real_inner_smul_left, real_inner_smul_right, pq], by simp [real_inner_smul_left, real_inner_smul_right, pc], by simp [real_inner_smul_left, real_inner_smul_right, qc]⟩
  have c0 := inv_ne_zero (norm_ne_zero_iff.2 (h.ne_zero c))
  have z1 := fr.inner n a
  have z2 := fr.inner n n
  simp only [real_inner_smul_left, real_inner_smul_right, np, nq, na] at z1 z2
  have n2 : ⟪n, n⟫_ℝ ≠ 0 := by rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 n0)
  have nc : ⟪n, x c⟫_ℝ ≠ 0 := fun k => n2 (by rw [z2, k]; ring)
  have : (‖x c‖⁻¹ * ⟪n, x c⟫_ℝ) * (‖x c‖⁻¹ * ⟪a, x c⟫_ℝ) = 0 := by linear_combination -z1
  rcases mul_eq_zero.1 this with k | k
  exacts [absurd k (mul_ne_zero c0 nc), (mul_eq_zero.1 k).resolve_left c0]

theorem thin (h : IsKS x) : LooseFull.Thin (orthGraph x) := fun u v a b uv ua ub va vb => by
  by_contra n; exact FrameForest.noSquare ⟨h.ne_zero, h.not_parallel⟩ u v a b uv n ua ub va vb

/-- A side between two rays of a base: the third ray is on a coordinate plane. -/
theorem side_third (h : IsKS x) (he : Orthonormal ℝ e) {v w c : V} (s : (sideGraph ℝ e x).Adj v w) (vc : ⟪x v, x c⟫_ℝ = 0) (wc : ⟪x w, x c⟫_ℝ = 0) : ∃ i, ⟪e i, x c⟫_ℝ = 0 := by
  obtain ⟨-, ⟨i, hi⟩ | ⟨i, hi⟩⟩ := s
  · obtain ⟨-, -, o, n, n0, nv, nw, ni⟩ := (FrameForest.side_iff_flip (by simp) he).2 hi
    exact ⟨i, normal h o vc wc n0 nv nw ni⟩
  · obtain ⟨-, -, o, n, n0, nw, nv, ni⟩ := (FrameForest.side_iff_flip (by simp) he).2 hi
    exact ⟨i, normal h o wc vc n0 nw nv ni⟩

theorem side_orth {v w : V} (s : (sideGraph ℝ e x).Adj v w) : ⟪x v, x w⟫_ℝ = 0 := by
  obtain ⟨-, ⟨i, hi⟩ | ⟨i, hi⟩⟩ := s
  exacts [hi.2.2.1, by rw [real_inner_comm]; exact hi.2.2.1]

/-- The right angles among the interiors. -/
noncomputable def inn (x : V → E) (e : Fin 3 → E) : SimpleGraph (interiors x e) := (orthGraph x).comap Subtype.val

/-- **Twelve perpendicular pairs**: sides and the edges of two bases of interiors are different pairs. -/
theorem pairs (h : IsKS x) (he : Orthonormal ℝ e) (two : 2 ≤ (innerBases x e).card) : nsides x e + 6 ≤ (inn x e).edgeFinset.card := by
  obtain ⟨t, ht, t', ht', tt⟩ := Finset.one_lt_card.1 two
  let Ed : Finset V → Finset (Sym2 (interiors x e)) := fun t => (inn x e).edgeFinset.filter fun z => ∀ v ∈ z, v.1 ∈ t
  have three : ∀ t ∈ innerBases x e, 3 ≤ (Ed t).card := fun t ht => by
    obtain ⟨hb, all⟩ := Finset.mem_filter.1 ht
    obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := Finset.card_eq_three.1 (mem_bases.1 hb).2
    have adj := (mem_bases.1 hb).1
    have hi : ∀ v ∈ ({p, q, r} : Finset V), v ∈ interiors x e := fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, all v hv⟩
    let p' : interiors x e := ⟨p, hi p (by simp)⟩; let q' : interiors x e := ⟨q, hi q (by simp)⟩; let r' : interiors x e := ⟨r, hi r (by simp)⟩
    have n1 : p' ≠ q' := fun k => pq (congrArg Subtype.val k)
    have n2 : p' ≠ r' := fun k => pr (congrArg Subtype.val k)
    have n3 : q' ≠ r' := fun k => qr (congrArg Subtype.val k)
    have sub : ({s(p', q'), s(p', r'), s(q', r')} : Finset (Sym2 (interiors x e))) ⊆ Ed {p, q, r} := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      refine Finset.mem_filter.2 ?_
      rcases hz with rfl | rfl | rfl
      · exact ⟨SimpleGraph.mem_edgeFinset.2 (adj p (by simp) q (by simp) pq), fun v hv => by rcases Sym2.mem_iff.1 hv with rfl | rfl <;> simp [p', q']⟩
      · exact ⟨SimpleGraph.mem_edgeFinset.2 (adj p (by simp) r (by simp) pr), fun v hv => by rcases Sym2.mem_iff.1 hv with rfl | rfl <;> simp [p', r']⟩
      · exact ⟨SimpleGraph.mem_edgeFinset.2 (adj q (by simp) r (by simp) qr), fun v hv => by rcases Sym2.mem_iff.1 hv with rfl | rfl <;> simp [q', r']⟩
    refine le_trans (le_of_eq ?_) (Finset.card_le_card sub)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Sym2.eq_iff, n1, n2, n3, n1.symm, n2.symm, n3.symm]
    · simp [Sym2.eq_iff, n1, n2, n3, n1.symm, n2.symm, n3.symm]
  have d1 : Disjoint (Ed t) (Ed t') := Finset.disjoint_left.2 fun z hz hz' => by
    obtain ⟨z1, z2⟩ := Finset.mem_filter.1 hz; obtain ⟨-, z3⟩ := Finset.mem_filter.1 hz'
    induction z with
    | _ v w =>
      have a : (inn x e).Adj v w := SimpleGraph.mem_edgeFinset.1 z1
      exact tt (LooseFull.base_eq (thin h) (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht').1 (fun k => a.ne (Subtype.ext k)) (z2 v (by simp)) (z2 w (by simp)) (z3 v (by simp)) (z3 w (by simp)))
  have d2 : ∀ t ∈ innerBases x e, Disjoint (sides x e).edgeFinset (Ed t) := fun t ht => Finset.disjoint_left.2 fun z hz hz' => by
    obtain ⟨z1, z2⟩ := Finset.mem_filter.1 hz'
    obtain ⟨hb, all⟩ := Finset.mem_filter.1 ht
    induction z with
    | _ v w =>
      have a : (sideGraph ℝ e x).Adj v.1 w.1 := SimpleGraph.mem_edgeFinset.1 hz
      obtain ⟨c, ct, cv, cw⟩ := TwoThreefold.third hb v.1 w.1
      have adj := (mem_bases.1 hb).1
      obtain ⟨i, hi⟩ := side_third h he a (orthGraph_adj.1 (adj _ (z2 v (by simp)) c ct cv.symm)).2 (orthGraph_adj.1 (adj _ (z2 w (by simp)) c ct cw.symm)).2
      exact all c ct i hi
  have sub : (sides x e).edgeFinset ∪ (Ed t ∪ Ed t') ⊆ (inn x e).edgeFinset := by
    refine Finset.union_subset (fun z hz => ?_) (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    induction z with
    | _ v w =>
      have a : (sideGraph ℝ e x).Adj v.1 w.1 := SimpleGraph.mem_edgeFinset.1 hz
      exact SimpleGraph.mem_edgeFinset.2 (orthGraph_adj.2 ⟨a.ne, side_orth a⟩)
  have c := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.2 ⟨d2 t ht, d2 t' ht'⟩), Finset.card_union_of_disjoint d1] at c
  have a := three t ht; have b := three t' ht'
  unfold nsides; omega

/-! ### A base with `d(x) + d(y) + d(z) = N - 12` as frame -/

/-- The three rays of a base as axes: the frame, its interiors, their number. -/
theorem frame_of (h : IsKS x) {F : Finset V} (hF : F ∈ bases (orthGraph x)) (d : ∑ v ∈ F, (orthGraph x).degree v + 12 = Fintype.card V) :
    ∃ e : Fin 3 → E, ∃ b : Fin 3 → V, Orthonormal ℝ e ∧ (∀ i v, ⟪e i, x v⟫_ℝ = 0 ↔ ⟪x (b i), x v⟫_ℝ = 0) ∧ (∀ v, v ∈ F ↔ ∃ i, v = b i) ∧ (interiors x e).card = 15 := by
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
  have ax : ∀ i v, ⟪FrameForest.axes x b i, x v⟫_ℝ = 0 ↔ ⟪x (b i), x v⟫_ℝ = 0 := fun i v => by
    rw [FrameForest.axes, real_inner_smul_left]
    simp [h.ne_zero (b i)]
  have c : (FrameForest.inner (orthGraph x) b).card + ∑ i, (orthGraph x).degree (b i) = Fintype.card V + 3 := by
    convert FrameForest.card_inner hb (FrameForest.noSquare hx)
  have eq : interiors x (FrameForest.axes x b) = FrameForest.inner (orthGraph x) b := by
    ext v
    unfold FrameForest.inner interiors
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [FrameForest.inner_iff hb]
    exact forall_congr' fun i => not_congr (ax i v)
  have sum : ∑ v ∈ ({p, q, r} : Finset V), (orthGraph x).degree v = ∑ i, (orthGraph x).degree (b i) := by
    rw [Finset.sum_insert (by simp [pq, pr]), Finset.sum_insert (by simp [qr]), Finset.sum_singleton, Fin.sum_univ_three, add_assoc]; rfl
  refine ⟨_, b, he, ax, fun v => ?_, by rw [eq]; omega⟩
  rw [Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_succ]
  simp [b]

/-- **A base without an axis, with a ray on a coordinate plane, uses a side**: its two other rays. -/
theorem planar (h : IsKS x) {F : Finset V} {b : Fin 3 → V} (he : Orthonormal ℝ e) (ax : ∀ i v, ⟪e i, x v⟫_ℝ = 0 ↔ ⟪x (b i), x v⟫_ℝ = 0) (hb : ∀ v, v ∈ F ↔ ∃ i, v = b i) {t : Finset V} (ht : t ∈ bases (orthGraph x)) (off : Disjoint t F)
    (ni : ¬∀ v ∈ t, Interior ℝ e (x v)) : ∃ p ∈ t, ∃ q ∈ t, (sideGraph ℝ e x).Adj p q := by
  push Not at ni
  obtain ⟨c, ct, hc⟩ := ni
  unfold FrameForest.Interior at hc; push Not at hc
  obtain ⟨i, ci⟩ := hc
  obtain ⟨p, pt, pc, -⟩ := TwoThreefold.third ht c c
  obtain ⟨q, qt, qc, qp⟩ := TwoThreefold.third ht c p
  have adj := (mem_bases.1 ht).1
  have nb : ∀ v ∈ t, ∀ i, v ≠ b i := fun v hv i k => Finset.disjoint_left.1 off hv ((hb v).2 ⟨i, k⟩)
  have sq := FrameForest.noSquare (x := x) ⟨h.ne_zero, h.not_parallel⟩
  have mk : ∀ {i v}, v ∈ t → ⟪e i, x v⟫_ℝ = 0 → (orthGraph x).Adj (b i) v := fun {i v} hv z => orthGraph_adj.2 ⟨(nb v hv i).symm, (ax i v).1 z⟩
  -- an axis at a right angle to two rays of the base would be the third
  have no2 : ∀ {u v w : V}, u ∈ t → v ∈ t → w ∈ t → u ≠ v → u ≠ w → v ≠ w → ∀ j, ⟪e j, x u⟫_ℝ = 0 → ⟪e j, x v⟫_ℝ = 0 → False := fun {u v w} hu hv hw uv uw vw j ju jv =>
    sq (b j) w u v (nb w hw j).symm uv (mk hu ju) (mk hv jv) (adj w hw u hu uw.symm) (adj w hw v hv vw.symm)
  have o_pq := (orthGraph_adj.1 (adj p pt q qt qp.symm)).2
  have o_pc := (orthGraph_adj.1 (adj p pt c ct pc)).2
  have o_qc := (orthGraph_adj.1 (adj q qt c ct qc)).2
  have nn : ∀ {w : E}, w ≠ 0 → ‖‖w‖⁻¹ • w‖ = 1 := fun {w} h => by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
  have fr : TriangleRules.IsFrame (‖x p‖⁻¹ • x p) (‖x q‖⁻¹ • x q) (‖x c‖⁻¹ • x c) :=
    ⟨nn (h.ne_zero _), nn (h.ne_zero _), nn (h.ne_zero _), by simp [real_inner_smul_left, real_inner_smul_right, o_pq], by simp [real_inner_smul_left, real_inner_smul_right, o_pc], by simp [real_inner_smul_left, real_inner_smul_right, o_qc]⟩
  have pin := inv_ne_zero (norm_ne_zero_iff.2 (h.ne_zero p)); have qin := inv_ne_zero (norm_ne_zero_iff.2 (h.ne_zero q))
  have pi : ⟪e i, x p⟫_ℝ ≠ 0 := fun z => no2 pt ct qt pc qp.symm qc.symm i z ci
  have qi : ⟪e i, x q⟫_ℝ ≠ 0 := fun z => no2 qt ct pt qc qp pc.symm i z ci
  have tie : ∀ j, j ≠ i → (⟪e j, x p⟫_ℝ = 0 ↔ ⟪e j, x q⟫_ℝ = 0) := fun j ji => by
    have z := fr.inner (e j) (e i)
    rw [he.2 ji] at z
    simp only [real_inner_smul_left, real_inner_smul_right, ci] at z
    constructor
    · intro k; rw [k] at z
      have : (‖x q‖⁻¹ * ⟪e j, x q⟫_ℝ) * (‖x q‖⁻¹ * ⟪e i, x q⟫_ℝ) = 0 := by linear_combination -z
      exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (mul_ne_zero qin qi))).resolve_left qin
    · intro k; rw [k] at z
      have : (‖x p‖⁻¹ * ⟪e j, x p⟫_ℝ) * (‖x p‖⁻¹ * ⟪e i, x p⟫_ℝ) = 0 := by linear_combination -z
      exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (mul_ne_zero pin pi))).resolve_left pin
  have hp : Interior ℝ e (x p) := fun j z => by
    by_cases ji : j = i
    · exact pi (ji ▸ z)
    · exact no2 pt qt ct qp.symm pc qc j z ((tie j ji).1 z)
  have hq : Interior ℝ e (x q) := fun j z => by
    by_cases ji : j = i
    · exact qi (ji ▸ z)
    · exact no2 pt qt ct qp.symm pc qc j ((tie j ji).2 z) z
  exact ⟨p, pt, q, qt, qp.symm, Or.inl ⟨i, (FrameForest.side_iff_flip (by simp) he).1 ⟨hp, hq, o_pq, x c, h.ne_zero c, by rw [real_inner_comm]; exact o_pc, by rw [real_inner_comm]; exact o_qc, by rw [real_inner_comm]; exact ci⟩⟩⟩

/-- **At a base with `d(x) + d(y) + d(z) = N - 12`** through 30 rays: the number `g` of bases all of whose rays are at a right angle to none of the three is at least two and at least `T - 6 - r(x) - r(y) - r(z)`. -/
theorem at_base (C : Interiors 15) (Z : FifteenForests.Classification) (O : OneBase) (N : NineSides) (M : MoreSides) (Fe : FewSides) (h : IsKS x) (h30 : Fintype.card V ≤ 30) {F : Finset V} (hF : F ∈ bases (orthGraph x))
    (d : ∑ v ∈ F, (orthGraph x).degree v + 12 = Fintype.card V) :
    2 ≤ ((bases (orthGraph x)).filter fun t => ∀ a ∈ t, ∀ v ∈ F, ⟪x v, x a⟫_ℝ ≠ 0).card ∧
    (bases (orthGraph x)).card ≤ ((bases (orthGraph x)).filter fun t => ∀ a ∈ t, ∀ v ∈ F, ⟪x v, x a⟫_ℝ ≠ 0).card + 6 + ∑ v ∈ F, mul (orthGraph x) v := by
  obtain ⟨e, b, he, ax, hb, h15⟩ := frame_of h hF d
  obtain ⟨-, s8, -, -, two⟩ := six_to_eight C Z O N M Fe h h30 he h15
  have eq : ((bases (orthGraph x)).filter fun t => ∀ a ∈ t, ∀ v ∈ F, ⟪x v, x a⟫_ℝ ≠ 0) = innerBases x e := by
    ext t
    simp only [innerBases, Finset.mem_filter]
    refine and_congr_right fun _ => ⟨fun k v hv i z => k v hv (b i) ((hb _).2 ⟨i, rfl⟩) ((ax i v).1 z), fun k a ha v hv z => ?_⟩
    obtain ⟨i, rfl⟩ := (hb v).1 hv
    exact k a ha i ((ax i a).2 z)
  rw [eq]
  refine ⟨two, ?_⟩
  -- split the bases
  set B := bases (orthGraph x) with hB
  let Me := B.filter fun t => ¬Disjoint t F
  let Pl := (B.filter fun t => Disjoint t F).filter fun t => ¬∀ v ∈ t, Interior ℝ e (x v)
  have cover : B ⊆ Me ∪ (Pl ∪ innerBases x e) := fun t ht => by
    by_cases k : Disjoint t F
    · by_cases j : ∀ v ∈ t, Interior ℝ e (x v)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ht, j⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨ht, k⟩, j⟩))
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ht, k⟩)
  have c := (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have cM : Me.card + 2 ≤ ∑ v ∈ F, mul (orthGraph x) v := by
    have e1 : ∑ v ∈ F, mul (orthGraph x) v = ∑ t ∈ B, (t ∩ F).card := by
      have : ∀ v, mul (orthGraph x) v = ∑ t ∈ B, if v ∈ t then 1 else 0 := fun v => by
        rw [← Finset.card_filter]; rfl
      simp_rw [this]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.card_filter]; congr 1; ext v; simp [and_comm]
    have FB : F ∈ Me := Finset.mem_filter.2 ⟨hF, fun k => by
      have := (mem_bases.1 hF).2; rw [disjoint_self] at k; change F = ∅ at k; rw [k] at this; simp at this⟩
    have e2 : ∑ t ∈ Me, (t ∩ F).card ≤ ∑ t ∈ B, (t ∩ F).card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have e3 : (Me.erase F).card ≤ ∑ t ∈ Me.erase F, (t ∩ F).card := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun t ht => Finset.card_pos.2 ?_
      have := (Finset.mem_filter.1 (Finset.mem_of_mem_erase ht)).2
      exact Finset.not_disjoint_iff_nonempty_inter.1 this
    rw [← Finset.add_sum_erase _ _ FB, Finset.inter_self, (mem_bases.1 hF).2] at e2
    rw [Finset.card_erase_of_mem FB] at e3
    have := Finset.card_pos.2 ⟨F, FB⟩
    omega
  have cP : Pl.card ≤ nsides x e := by
    have ex : ∀ t : Finset V, ∃ z : Sym2 (interiors x e), t ∈ Pl → z ∈ (sides x e).edgeFinset ∧ ∀ v ∈ z, v.1 ∈ t := fun t => by
      by_cases ht : t ∈ Pl
      swap
      · obtain ⟨v0, hv0⟩ := Finset.card_pos.1 (by rw [h15]; norm_num : 0 < (interiors x e).card)
        exact ⟨s(⟨v0, hv0⟩, ⟨v0, hv0⟩), fun k => absurd k ht⟩
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
      obtain ⟨h1, h3⟩ := Finset.mem_filter.1 h1
      obtain ⟨p, pt, q, qt, a⟩ := planar h he ax hb h1 h3 h2
      have ip : p ∈ interiors x e ∧ q ∈ interiors x e := by
        obtain ⟨-, ⟨i, k⟩ | ⟨i, k⟩⟩ := a
        exacts [⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, k.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, k.2.1⟩⟩, ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, k.2.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, k.1⟩⟩]
      refine ⟨s(⟨p, ip.1⟩, ⟨q, ip.2⟩), fun _ => ⟨SimpleGraph.mem_edgeFinset.2 a, fun v hv => ?_⟩⟩
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      exacts [pt, qt]
    choose z hzz using ex
    have hz := fun t ht => (hzz t ht).1
    have hz' := fun t ht => (hzz t ht).2
    refine Finset.card_le_card_of_injOn z (fun t ht => hz t ht) fun t ht t' ht' k => ?_
    have a := hz' t ht; have a' := hz' t' ht'; rw [← k] at a'
    have m := hz t ht
    generalize z t = s at a a' m
    induction s with
    | _ v w =>
      have ad : (sideGraph ℝ e x).Adj v.1 w.1 := SimpleGraph.mem_edgeFinset.1 m
      exact LooseFull.base_eq (thin h) (Finset.mem_filter.1 (Finset.mem_filter.1 ht).1).1 (Finset.mem_filter.1 (Finset.mem_filter.1 ht').1).1 ad.ne (a v (by simp)) (a w (by simp)) (a' v (by simp)) (a' w (by simp))
  omega
end SixToEight
