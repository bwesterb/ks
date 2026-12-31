import RaySign.Wings
import OneOffPlanes.Main

/-! # The nine rays as labels of a system (consequences of 072f)

* `nine_algebraic`: in every placement of a smallest system in which the six outside neighbours are rays over `K`, the nine rays are algebraic over `K`;
* `nine_known`: over a field that contains all real numbers algebraic over it, they are rays over the field;
* `nine_stationary`: **in a motion that keeps the six outside neighbours the nine rays do not move.** -/

open TriangleRules LinearRelations OneOffPlanes
open scoped InnerProductSpace

namespace RaySign

variable {V : Type} {K : Subfield ℝ} {B : OrthonormalBasis (Fin 3) ℝ E} {x y : V → E} {p u v a b : E}

/-- In one wing: when one of its three rays is a ray over `K`, all are. -/
theorem wing_all (p0 : p ≠ 0) (u0 : u ≠ 0) (v0 : v ≠ 0) (pu : ⟪p, u⟫_ℝ = 0) (pv : ⟪p, v⟫_ℝ = 0) (uv : ⟪u, v⟫_ℝ = 0) (ua : ⟪u, a⟫_ℝ = 0) (vb : ⟪v, b⟫_ℝ = 0)
    (ka : IsKRay K B.toBasis a) (kb : IsKRay K B.toBasis b) (ap : Apart a p) (bp : Apart b p) (bu : Apart b u) (av : Apart a v)
    (h : IsKRay K B.toBasis p ∨ IsKRay K B.toBasis u ∨ IsKRay K B.toBasis v) :
    IsKRay K B.toBasis p ∧ IsKRay K B.toBasis u ∧ IsKRay K B.toBasis v := by
  have hG := gramIn_orthonormal K B
  have up : ⟪u, p⟫_ℝ = 0 := by rw [real_inner_comm]; exact pu
  have vp : ⟪v, p⟫_ℝ = 0 := by rw [real_inner_comm]; exact pv
  have vu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact uv
  have ne : Apart u v := fun r hr => v0 (by
    rw [hr, real_inner_smul_right] at uv
    have : r = 0 := (mul_eq_zero.1 uv).resolve_right (inner_self_ne_zero.2 u0)
    rw [hr, this, zero_smul])
  rcases h with h | h | h
  · exact ⟨h, kray_of_two hG u0 ka h ap ua up, kray_of_two hG v0 kb h bp vb vp⟩
  · have hv := kray_of_two hG v0 kb h bu vb vu
    exact ⟨kray_of_two hG p0 h hv ne pu pv, h, hv⟩
  · have hu := kray_of_two hG u0 ka h av ua uv
    exact ⟨kray_of_two hG p0 hu h ne pu pv, hu, h⟩

section Labels
variable {a : Fin 3 → V} {l c : Fin 3 → Fin 2 → V}

/-- Over a field that contains all real numbers algebraic over it. -/
theorem nine_known (nc : NoCollision x) (hy : RealEmbeddings.Assignment x y) (h : NineLabels x a l c) (hK : ∀ t : ℝ, IsAlgebraic K t → t ∈ K)
    (hc : ∀ i j, IsKRay K B.toBasis (y (c i j))) : (∀ i, IsKRay K B.toBasis (y (a i))) ∧ ∀ i j, IsKRay K B.toBasis (y (l i j)) := by
  have o : ∀ {v w}, (orthGraph x).Adj v w → ⟪y v, y w⟫_ℝ = 0 := fun h => hy.orth _ _ h.1 h.2
  have ap : ∀ {v w}, v ≠ w → Apart (y v) (y w) := fun h => nc y hy _ _ h
  have n := hy.ne_zero
  have all : ∀ i, (IsKRay K B.toBasis (y (a i)) ∨ IsKRay K B.toBasis (y (l i 0)) ∨ IsKRay K B.toBasis (y (l i 1))) →
      IsKRay K B.toBasis (y (a i)) ∧ IsKRay K B.toBasis (y (l i 0)) ∧ IsKRay K B.toBasis (y (l i 1)) := fun i =>
    wing_all (n _) (n _) (n _) (o (h.leaves i 0)) (o (h.leaves i 1)) (o (h.pair i)) (o (h.fixed i 0)) (o (h.fixed i 1)) (hc i 0) (hc i 1)
      (ap (h.ac i i 0).symm) (ap (h.ac i i 1).symm) (ap (h.lc i 0 i 1).symm) (ap (h.lc i 1 i 0).symm)
  have wing : ∀ i, ¬IsKRay K B.toBasis (y (a i)) → Wing K B (y (a i)) (y (l i 0)) (y (l i 1)) (y (c i 0)) (y (c i 1)) := fun i hi =>
    ⟨n _, n _, n _, o (h.leaves i 0), o (h.leaves i 1), o (h.pair i), o (h.fixed i 0), o (h.fixed i 1), hc i 0, hc i 1, hi,
      fun k => hi (all i (Or.inr (Or.inl k))).1, fun k => hi (all i (Or.inr (Or.inr k))).1, ap (h.cc i 0 i 1 (by simp))⟩
  have down : ∀ {q}, AlgRay K B q → IsKRay K B.toBasis q := kray_mono fun t ht => hK t (mem_algField.1 ht)
  suffices H : ∀ i, IsKRay K B.toBasis (y (a i)) from ⟨H, fun i j => by
    have := (all i (Or.inl (H i))).2
    fin_cases j
    exacts [this.1, this.2]⟩
  by_cases ex : ∃ i, IsKRay K B.toBasis (y (a i))
  · obtain ⟨i, hi⟩ := ex
    intro j
    by_contra hj
    have ij : i ≠ j := by rintro rfl; exact hj hi
    exact hj (down ((wing j hj).next (kray_mono (le_algField K) hi) (ap (h.ac i j 0).symm) (o (h.axes i j ij))))
  · push Not at ex
    exact (no_three_wings (r := ![y (c 0 0), y (c 0 1), y (c 1 0), y (c 1 1), y (c 2 0), y (c 2 1)]) hK
      ⟨o (h.axes 0 1 (by decide)), o (h.axes 0 2 (by decide)), o (h.axes 1 2 (by decide)), wing 0 (ex 0), wing 1 (ex 1), wing 2 (ex 2)⟩ (fun i hi => by
        fin_cases i
        · exact absurd hi (by decide)
        · exact absurd hi (by decide)
        · exact ap (h.cc 0 0 1 0 (by decide))
        · exact ap (h.cc 0 0 1 1 (by decide))
        · exact ap (h.cc 0 0 2 0 (by decide))
        · exact ap (h.cc 0 0 2 1 (by decide)))).elim

/-- In every placement: algebraic over the field of the six outside neighbours. -/
theorem nine_algebraic (nc : NoCollision x) (hy : RealEmbeddings.Assignment x y) (h : NineLabels x a l c)
    (hc : ∀ i j, IsKRay K B.toBasis (y (c i j))) : (∀ i, AlgRay K B (y (a i))) ∧ ∀ i j, AlgRay K B (y (l i j)) :=
  nine_known (K := algField K) nc hy h (fun _ ht => algField_closed ht) fun i j => kray_mono (le_algField K) (hc i j)

/-- **The nine rays do not move** in a motion that keeps their six outside neighbours. -/
theorem nine_stationary [Fintype V] (hx : IsSmallestKS x) {J : Set ℝ} (hJ : IsPreconnected J) {y : ℝ → V → E} (hy : Motion x J y) (h : NineLabels x a l c)
    (hc : ∀ i j, c i j ∈ stationary y J) : (∀ i, a i ∈ stationary y J) ∧ ∀ i j, l i j ∈ stationary y J := by
  have nc := noCollision_of_smallest hx
  rcases J.eq_empty_or_nonempty with e | ⟨t₀, ht₀⟩
  · subst e; exact ⟨fun i s hs => absurd hs (Set.notMem_empty s), fun i j s hs => absurd hs (Set.notMem_empty s)⟩
  let B : OrthonormalBasis (Fin 3) ℝ E := EuclideanSpace.basisFun (Fin 3) ℝ
  obtain ⟨K, sK, cK, clK⟩ := exists_closed_field (s := Set.range fun q : (Fin 3 × Fin 2) × Fin 3 => B.toBasis.repr (y t₀ (c q.1.1 q.1.2)) q.2)
    (Set.countable_range _)
  have hK : ∀ t : ℝ, IsAlgebraic K t → t ∈ K := fun t ⟨p, p0, hp⟩ => clK p.natDegree t ⟨p, p0, le_rfl, hp⟩
  have key : ∀ t ∈ J, _ := fun t ht => nine_known (B := B) nc (hy.placed t ht) h hK fun i j => by
    obtain ⟨r, hr⟩ := hc i j t₀ ht₀ t ht
    exact isKRay_iff.2 ⟨(hy.placed t ht).ne_zero _, _, fun k => sK ⟨((i, j), k), rfl⟩, r, hr⟩
  have stat : ∀ v, (∀ t ∈ J, IsKRay K B.toBasis (y t v)) → v ∈ stationary y J := fun v hv =>
    constant_of_countable hJ (hy.cont v) (fun t ht => (hy.placed t ht).ne_zero v) (countable_kvec cK B.toBasis) fun t ht => by
      obtain ⟨q, kq, -, r, -, e⟩ := (hv t ht).vec
      exact ⟨q, kq, r, e⟩
  exact ⟨fun i => stat _ fun t ht => (key t ht).1 i, fun i j => stat _ fun t ht => (key t ht).2 i j⟩

end Labels

end RaySign
