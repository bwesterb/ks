import HighReflections.Cert

/-!
# Paths of length two from one ray (048e, section 3, second item)

`mate_paths`: the sum of `z` over the shared mates of `v` is at most `N - 1 + 2 c`, `N` the number of shared rays.
`cross`: the case of two bases with three shared rays and a common ray.
-/

open scoped InnerProductSpace

namespace HighReflections

open Classical TriangleRules
open FlatBudget HighMultiplicity
open NoFourfold (Covered Shared through)
open ReflectedRepairs (cm priv)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

omit [Fintype V] in
lemma mates_adj (hT : ∀ t ∈ T, G.IsNClique 3 t) {v u : V} (h : u ∈ mates T v) : G.Adj v u ∧ Shared T u := by
  obtain ⟨t, ht, h1, h2, h3, h4⟩ := mem_mates.1 h
  exact ⟨(hT t ht).isClique h1 h2 h3.symm, h4⟩

/-- **The paths of length two.** -/
theorem mate_paths (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) {v : V} (hv : Shared T v) :
    ∑ y ∈ mates T v, zz T y + 1 ≤ numSh T + 2 * occ T 3 v := by
  have hL : Linear T := linear_of_embedding hx hT
  set S : Finset V := Finset.univ.filter (Shared T) with hS
  have mS : ∀ v, v ∈ S ↔ Shared T v := fun v => by simp [hS]
  set B := (through T v).filter fun t => (sharedIn T t).card = 2 with hB
  set M := B.biUnion fun t => mt T t v with hM
  have cM : M.card = occ T 2 v := by
    rw [hM, Finset.card_biUnion]
    · have : ∀ t ∈ B, (mt T t v).card = 1 := fun t ht => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
        rw [card_mt h1 hv, h2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]; rfl
    · intro s hs t ht hst
      have hs := mem_through.1 (Finset.mem_filter.1 hs).1
      have ht := mem_through.1 (Finset.mem_filter.1 ht).1
      refine Finset.disjoint_left.2 fun u h1 h2 => hst ?_
      obtain ⟨h3, h4, -⟩ := mem_mt.1 h1
      obtain ⟨-, h5, -⟩ := mem_mt.1 h2
      exact hL.eq hs.1 ht.1 h3 h4 hs.2 h5 ht.2
  set U := (mates T v).biUnion fun y => (mates T y).erase v with hU
  have cU : U.card = ∑ y ∈ mates T v, ((mates T y).erase v).card := by
    refine Finset.card_biUnion fun y hy w hw hyw => Finset.disjoint_left.2 fun u h1 h2 => hyw ?_
    obtain ⟨n, h1⟩ := Finset.mem_erase.1 h1
    have h2 := Finset.mem_of_mem_erase h2
    exact square hx (mates_adj hT hy).1 (mates_adj hT h1).1 (mates_adj hT h2).1.symm (mates_adj hT hw).1.symm n.symm
  have sub : U ∪ M ⊆ S.erase v := by
    refine Finset.union_subset (fun u hu => ?_) fun u hu => ?_
    · obtain ⟨y, -, h⟩ := Finset.mem_biUnion.1 hu
      obtain ⟨n, h⟩ := Finset.mem_erase.1 h
      exact Finset.mem_erase.2 ⟨n, (mS _).2 (mates_adj hT h).2⟩
    · obtain ⟨t, -, h⟩ := Finset.mem_biUnion.1 hu
      obtain ⟨n, -, h⟩ := mem_mt.1 h
      exact Finset.mem_erase.2 ⟨n, (mS _).2 h⟩
  have dis : Disjoint U M := Finset.disjoint_left.2 fun u h1 h2 => by
    obtain ⟨y, hy, h⟩ := Finset.mem_biUnion.1 h1
    obtain ⟨n, h⟩ := Finset.mem_erase.1 h
    obtain ⟨t, ht, h'⟩ := Finset.mem_biUnion.1 h2
    obtain ⟨ht, c2⟩ := Finset.mem_filter.1 ht
    obtain ⟨tT, vt⟩ := mem_through.1 ht
    obtain ⟨-, ut, su⟩ := mem_mt.1 h'
    obtain ⟨w, h1, h2, e⟩ := TakeOver.third (hT t tT) vt ut n.symm
    have yw : y = w := square hx (mates_adj hT hy).1 (mates_adj hT h).1 h2 h1.symm n.symm
    subst yw
    have : ({v, u, y} : Finset V) ⊆ sharedIn T t := fun q hq => by
      refine Finset.mem_filter.2 ⟨by rw [e]; exact hq, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      exacts [hv, su, (mates_adj hT hy).2]
    have := Finset.card_le_card this
    rw [Finset.card_eq_three.2 ⟨v, u, y, n.symm, h1.ne, h2.ne, rfl⟩] at this
    omega
  have h1 := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis, cU, cM, Finset.card_erase_of_mem ((mS v).2 hv)] at h1
  have e : ∑ y ∈ mates T v, zz T y = ∑ y ∈ mates T v, ((mates T y).erase v).card + (mates T v).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨t, ht, a, b, n, -⟩ := mem_mates.1 hy
    have : v ∈ mates T y := mem_mates.2 ⟨t, ht, b, a, n.symm, hv⟩
    rw [Finset.card_erase_add_one this, card_mates hL]
  have p : 1 ≤ S.card := Finset.card_pos.2 ⟨v, (mS v).2 hv⟩
  rw [e, card_mates hL, (zz_eq hT hv).1]
  change _ + 1 ≤ S.card + _
  omega

/-- A ray in both of the two wholly shared bases: the other rays of these bases lie in at most `N - 5` bases with two shared rays. -/
theorem cross (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (h3 : bases T 3 = 2) {w : V} (hw : Shared T w) (cw : occ T 3 w = 2) :
    (∀ v, Shared T v → 2 ≤ occ T 3 v → v = w) ∧
      ∑ v with Shared T v, (if occ T 3 v = 1 then occ T 2 v else 0) + 5 ≤ numSh T := by
  have hL : Linear T := linear_of_embedding hx hT
  set D := T.filter fun t => (sharedIn T t).card = 3 with hD
  have sub : ∀ v, (through T v).filter (fun t => (sharedIn T t).card = 3) ⊆ D := fun v => Finset.filter_subset_filter _ (Finset.filter_subset _ _)
  have all : (through T w).filter (fun t => (sharedIn T t).card = 3) = D := Finset.eq_of_subset_of_card_le (sub w) (h3.trans cw.symm).le
  have hall : ∀ t ∈ D, w ∈ t := fun t ht => by rw [← all] at ht; exact (mem_through.1 (Finset.mem_filter.1 ht).1).2
  have only : ∀ v, Shared T v → 2 ≤ occ T 3 v → v = w := fun v _ h => by
    have : (through T v).filter (fun t => (sharedIn T t).card = 3) = D := Finset.eq_of_subset_of_card_le (sub v) (h3.le.trans h)
    obtain ⟨s, t, hst, e⟩ := Finset.card_eq_two.1 h3
    have hs : s ∈ D := by rw [hD, e]; simp
    have ht : t ∈ D := by rw [hD, e]; simp
    have h1 : s ∈ through T v := by rw [← this] at hs; exact (Finset.mem_filter.1 hs).1
    have h2 : t ∈ through T v := by rw [← this] at ht; exact (Finset.mem_filter.1 ht).1
    by_contra n
    exact hst (hL.eq (mem_through.1 h1).1 (mem_through.1 h2).1 n (mem_through.1 h1).2 (hall s hs) (mem_through.1 h2).2 (hall t ht))
  refine ⟨only, ?_⟩
  have p := mate_paths hx hT hw
  have mw : w ∈ Finset.univ.filter (Shared T) := by simpa using hw
  have sm : mates T w ⊆ (Finset.univ.filter (Shared T)).erase w := fun u hu => by
    obtain ⟨t, -, -, -, n, s⟩ := mem_mates.1 hu
    exact Finset.mem_erase.2 ⟨n, by simpa using s⟩
  have out : ∀ v ∈ (Finset.univ.filter (Shared T)).erase w, v ∉ mates T w → occ T 3 v = 0 := fun v hv h => by
    obtain ⟨n, hv⟩ := Finset.mem_erase.1 hv
    by_contra c
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero c)
    have := hall t (sub v ht)
    have ht := mem_through.1 (Finset.mem_filter.1 ht).1
    exact h (mem_mates.2 ⟨t, ht.1, this, ht.2, n, (Finset.mem_filter.1 hv).2⟩)
  have s3 : ∑ v with Shared T v, occ T 3 v = 3 * 2 := by rw [sum_occ, h3]
  rw [← Finset.add_sum_erase _ _ mw, cw, ← Finset.sum_subset sm out] at s3
  rw [← Finset.add_sum_erase _ _ mw, ite_eq_right (by omega), ← Finset.sum_subset sm fun v hv h => by rw [out v hv h]; rfl]
  have g : ∑ y ∈ mates T w, ((if occ T 3 y = 1 then occ T 2 y else 0) + 2 * occ T 3 y) ≤ ∑ y ∈ mates T w, zz T y :=
    Finset.sum_le_sum fun y hy => by
      rw [(zz_eq hT (mates_adj hT hy).2).1]; split_ifs <;> omega
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at g
  omega

end HighReflections
