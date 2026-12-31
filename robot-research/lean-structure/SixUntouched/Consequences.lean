import SixUntouched.Main

/-! # Section 3 of 057zh: frames, seven disjoint bases, and the tight perpendicular pair -/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches
open SixResidual (OnLine residual interiorTriples)
open Classical

namespace SixUntouched

open TwoThreefold (bases mul load cost free NoSquare mem_bases triangle mem_free third close base_eq Together)

variable {V : Type} [Fintype V] {x : V → E} {e : Fin 3 → E}

/-! ### Labels: any order, any frame -/

omit [Fintype V] in
/-- A ray in two coordinate planes is on the third axis. -/
theorem on_axis (h0 : ∀ v, x v ≠ 0) (he : Orthonormal ℝ e) {v : V} {i j : Fin 3} (n : i ≠ j) (hi : ⟪e i, x v⟫_ℝ = 0) (hj : ⟪e j, x v⟫_ℝ = 0) : ∃ k, OnLine x (e k) v := by
  obtain ⟨k, hk⟩ := (by decide : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, ∀ l, l ≠ k → l = i ∨ l = j) i j n
  have z : ∀ l, l ≠ k → TwelveInterior.coords e (x v) l = 0 := fun l hl => by rcases hk l hl with rfl | rfl <;> assumption
  refine ⟨k, SixResidual.onLine_of_ax he ⟨fun h => TwelveInterior.coords_ne he (h0 v) (_root_.funext fun l => ?_), z⟩⟩
  by_cases hl : l = k
  · subst hl; exact h
  · exact z l hl

/-- **A base disjoint from the axes has at most one label.** -/
theorem label_unique (hK : IsKS x) (he : Orthonormal ℝ e) {i j : Fin 3} (n : i ≠ j) : Disjoint (sidesAt x e i) (sidesAt x e j) := by
  rw [Finset.disjoint_left]
  intro t h1 h2
  obtain ⟨ht, u, hu, u0⟩ := Finset.mem_filter.1 h1
  obtain ⟨-, w, hw, w0⟩ := Finset.mem_filter.1 h2
  obtain ⟨tb, off⟩ := SixResidual.mem_residual.1 ht
  by_cases uw : u = w
  · subst uw
    obtain ⟨k, hk⟩ := on_axis hK.ne_zero he n u0 w0
    exact off u hu k hk
  · have o := (allBases_bases x t tb).1 (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hw) uw
    have o := o.2
    obtain ⟨k, ki, kj⟩ := (by decide : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j) i j n
    rw [TwelveInterior.inner_eq_dot he] at o
    have o : ∑ l, TwelveInterior.coords e (x u) l * TwelveInterior.coords e (x w) l = 0 := by rw [Fin.sum_univ_three]; exact o
    have s : ∀ l, l ≠ k → TwelveInterior.coords e (x u) l * TwelveInterior.coords e (x w) l = 0 := fun l hl => by
      have : l = i ∨ l = j ∨ l = k := by revert ki kj hl n; clear * -; revert i j k l; decide
      rcases this with rfl | rfl | rfl
      · exact mul_eq_zero_of_left u0 _
      · exact mul_eq_zero_of_right _ w0
      · exact absurd rfl hl
    rw [Finset.sum_eq_single k (fun l _ hl => s l hl) (fun h => absurd (Finset.mem_univ k) h)] at o
    rcases mul_eq_zero.1 o with o | o
    · obtain ⟨l, hl⟩ := on_axis hK.ne_zero he ki.symm u0 o
      exact off u hu l hl
    · obtain ⟨l, hl⟩ := on_axis hK.ne_zero he kj.symm w0 o
      exact off w hw l hl

/-- **The bases untouched at the axis `i` are the disjoint bases without the sides of label `i`.** -/
theorem untouched_axis (hK : IsKS x) (he : Orthonormal ℝ e) (i : Fin 3) : untouched x (allBases x) (e i) = residual x (allBases x) e \ sidesAt x e i := by
  ext t
  rw [mem_untouched, Finset.mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨SixResidual.mem_residual.2 ⟨h1, fun u hu j hj => ?_⟩, fun h => ?_⟩
    · obtain ⟨r, hr⟩ := hj
      by_cases ij : i = j
      · subst ij
        obtain ⟨w, hw, n, -⟩ := third (G := orthGraph x) (t := t) h1 u u
        have o := ((mem_bases (G := orthGraph x)).1 h1).1 u hu w hw n.symm
        have o := o.2
        rw [hr, real_inner_smul_left] at o
        exact h2 w hw ((mul_eq_zero.1 o).resolve_left fun r0 => hK.ne_zero u (by rw [hr, r0, zero_smul]))
      · exact h2 u hu (by rw [hr, real_inner_smul_right, he.2 ij, mul_zero])
    · obtain ⟨-, u, hu, u0⟩ := Finset.mem_filter.1 h
      exact h2 u hu u0
  · rintro ⟨h1, h2⟩
    exact ⟨(SixResidual.mem_residual.1 h1).1, fun u hu h => h2 (Finset.mem_filter.2 ⟨h1, u, hu, h⟩)⟩

theorem untouched_axis_card (hK : IsKS x) (he : Orthonormal ℝ e) (i : Fin 3) :
    (untouched x (allBases x) (e i)).card + (sidesAt x e i).card = (residual x (allBases x) e).card := by
  rw [untouched_axis hK he]
  exact Finset.card_sdiff_add_card_eq_card fun t ht => (Finset.mem_filter.1 ht).1

/-- Interior triples and sides together are all disjoint bases. -/
theorem interior_count (hK : IsKS x) (he : Orthonormal ℝ e) :
    (interiorTriples x (allBases x) e).card + ((sidesAt x e 0).card + (sidesAt x e 1).card + (sidesAt x e 2).card) = (residual x (allBases x) e).card := by
  rw [← Finset.card_union_of_disjoint (label_unique hK he (by decide)), ← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
  · congr 1
    ext t
    simp only [Finset.mem_union, SixResidual.mem_triples, sidesAt, Finset.mem_filter]
    constructor
    · rintro (h | (h | h) | h) <;> exact h.1
    · intro h
      by_cases c : ∀ v ∈ t, ∀ i, ⟪e i, x v⟫_ℝ ≠ 0
      · exact Or.inl ⟨h, c⟩
      · push Not at c
        obtain ⟨v, hv, i, hi⟩ := c
        fin_cases i
        exacts [Or.inr (Or.inl (Or.inl ⟨h, v, hv, hi⟩)), Or.inr (Or.inl (Or.inr ⟨h, v, hv, hi⟩)), Or.inr (Or.inr ⟨h, v, hv, hi⟩)]
  · rw [Finset.disjoint_left]
    intro t h1 h2
    have h1 := (SixResidual.mem_triples.1 h1).2
    simp only [Finset.mem_union, sidesAt, Finset.mem_filter] at h2
    rcases h2 with (⟨-, v, hv, h⟩ | ⟨-, v, hv, h⟩) | ⟨-, v, hv, h⟩ <;> exact h1 v hv _ h
  · exact Finset.disjoint_union_left.2 ⟨label_unique hK he (by decide), label_unique hK he (by decide)⟩

/-! ### At most thirty rays -/

/-- **Each label has at most `L - 6` sides**, `L` the number of bases disjoint from the axes, whether the axes are rays or not. -/
theorem sides_le (S : SixSearch) (A : Earlier) (hK : IsKS x) (h30 : Fintype.card V ≤ 30) (he : Orthonormal ℝ e) (i : Fin 3) :
    (sidesAt x e i).card + 6 ≤ (residual x (allBases x) e).card := by
  have := everyPlane S A x hK h30 (e i) (he.ne_zero i)
  have := untouched_axis_card hK he i
  omega

/-- **At seven disjoint bases** each label has at most one side, and at least four bases are interior triples. -/
theorem seven_sides (S : SixSearch) (A : Earlier) (hK : IsKS x) (h30 : Fintype.card V ≤ 30) (he : Orthonormal ℝ e) (h7 : (residual x (allBases x) e).card = 7) :
    (∀ i, (sidesAt x e i).card ≤ 1) ∧ 4 ≤ (interiorTriples x (allBases x) e).card := by
  have h : ∀ i, (sidesAt x e i).card ≤ 1 := fun i => by have := sides_le S A hK h30 he i; omega
  have := interior_count hK he
  have := h 0; have := h 1; have := h 2
  exact ⟨h, by omega⟩

/-- **056d, section 1**: for an essential frame base every label occurs (any order, any number of disjoint bases). -/
theorem label_occurs (hK : IsKS x) (he : Orthonormal ℝ e) {b : Finset V} (hb : EssentialBases.Essential x (allBases x) b)
    (hf : ∀ i, ∃ v ∈ b, OnLine x (e i) v) (i : Fin 3) : 1 ≤ (sidesAt x e i).card := by
  choose p hp hpe using hf
  obtain ⟨t, ht, h⟩ := EssentialBases.contact_of_essential ⟨hK.ne_zero, hK.not_parallel⟩ (SixResidual.ks_system hK).1 (SixResidual.ks_system hK).2 he hb hp hpe i
  exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, h⟩⟩

/-- **An essential frame base with seven disjoint bases**: exactly one side of each label and four interior triples. -/
theorem essential_seven (S : SixSearch) (A : Earlier) (hK : IsKS x) (h30 : Fintype.card V ≤ 30) (he : Orthonormal ℝ e) (h7 : (residual x (allBases x) e).card = 7)
    {b : Finset V} (hb : EssentialBases.Essential x (allBases x) b) (hf : ∀ i, ∃ v ∈ b, OnLine x (e i) v) :
    (∀ i, (sidesAt x e i).card = 1) ∧ (interiorTriples x (allBases x) e).card = 4 := by
  have h1 := (seven_sides S A hK h30 he h7).1
  have h2 := label_occurs hK he hb hf
  have h : ∀ i, (sidesAt x e i).card = 1 := fun i => le_antisymm (h1 i) (h2 i)
  have := interior_count hK he
  have := h 0; have := h 1; have := h 2
  exact ⟨h, by omega⟩

/-- In a critical family a base with a private ray is essential. -/
theorem essential_private (hc : OneCut.RayCritical x) {b : Finset V} (hb : b ∈ bases (orthGraph x)) {v : V} (hv : v ∈ b) (h1 : mul (orthGraph x) v = 1) :
    EssentialBases.Essential x (allBases x) b := by
  refine EssentialBases.essential_of_private (v := v) (fun u => ?_) fun t ht hvt => ?_
  · obtain ⟨c, c1, c2, c3⟩ := hc.needed u
    exact ⟨c, c1, fun a ha b hb n o => c2 a ha b hb ⟨n, o⟩, fun t ht => c3 t (SimpleGraph.mem_cliqueFinset_iff.2 (allBases_bases x t ht))⟩
  · rw [mul_eq] at h1
    exact Finset.card_le_one.1 h1.le t (Finset.mem_filter.2 ⟨ht, hvt⟩) b (Finset.mem_filter.2 ⟨hb, hv⟩)

/-- **The same for a frame base with a private ray in a ray-critical family.** -/
theorem private_frame (S : SixSearch) (A : Earlier) (hc : OneCut.RayCritical x) (h30 : Fintype.card V ≤ 30) (he : Orthonormal ℝ e)
    (h7 : (residual x (allBases x) e).card = 7) {b : Finset V} (hb : b ∈ bases (orthGraph x)) (hf : ∀ i, ∃ v ∈ b, OnLine x (e i) v)
    {v : V} (hv : v ∈ b) (h1 : mul (orthGraph x) v = 1) : (∀ i, (sidesAt x e i).card = 1) ∧ (interiorTriples x (allBases x) e).card = 4 :=
  essential_seven S A hc.ks h30 he h7 (essential_private hc hb hv h1) hf

/-- **The example of 057zh**: in a critical family of at most thirty rays let `u ⟂ w` and `r(u) + r(w) = T - 6`.  Then `u`, `w` are in a base with a
private ray `z`; exactly seven bases avoid this frame; `k(u) = r(w)`, `k(w) = r(u)`, `k(z) = T - 7`; `z` has degree three and its only extra
neighbour is in exactly one base. -/
theorem tight_pair (S : SixSearch) (A : Earlier) (S₇ : SevenApart30.SevenSearch) (hc : OneCut.RayCritical x) (h30 : Fintype.card V ≤ 30) {u w : V}
    (o : (orthGraph x).Adj u w) (h : mul (orthGraph x) u + mul (orthGraph x) w + 6 = (bases (orthGraph x)).card) :
    ∃ z, ({u, w, z} : Finset V) ∈ bases (orthGraph x) ∧ mul (orthGraph x) z = 1 ∧
      {t ∈ bases (orthGraph x) | u ∉ t ∧ w ∉ t ∧ z ∉ t}.card = 7 ∧
      load (orthGraph x) u = mul (orthGraph x) w ∧ load (orthGraph x) w = mul (orthGraph x) u ∧ load (orthGraph x) z + 7 = (bases (orthGraph x)).card ∧
      (orthGraph x).degree z = 3 ∧ ∃ y, (∀ y', CommonMate.Extra (orthGraph x) z y' ↔ y' = y) ∧ mul (orthGraph x) y = 1 := by
  have hK := hc.ks
  have hx : IsRays x := ⟨hK.ne_zero, hK.not_parallel⟩
  have cx : Cutting.IsRays x := ⟨hK.ne_zero, hK.not_parallel⟩
  have sq := TwoThreefold.noSquare hK
  obtain ⟨e, he, e0, e1, k⟩ := pair_frame hK o
  have h7 := remain A S₇ hK h30 he
  have l : SixResidual.Listed x (allBases x) e := by
    by_contra l
    rw [ite_eq_right l] at k; omega
  rw [ite_eq_left l] at k
  have m2 := listed_pos l 2
  obtain ⟨t, ht, f⟩ := l
  obtain ⟨z, zt, e2⟩ := f 2
  have ut : u ∈ t := by obtain ⟨v, hv, hv'⟩ := f 0; rwa [SixResidual.onLine_unique cx e0 hv']
  have wt : w ∈ t := by obtain ⟨v, hv, hv'⟩ := f 1; rwa [SixResidual.onLine_unique cx e1 hv']
  have off : ∀ {i j : Fin 3} {v v' : V}, i ≠ j → OnLine x (e i) v → OnLine x (e j) v' → v ≠ v' := by
    rintro i j v v' n ⟨r, hr⟩ ⟨s, hs⟩ rfl
    have : ⟪x v, x v⟫_ℝ = 0 := by nth_rw 1 [hr]; rw [hs, real_inner_smul_left, real_inner_smul_right, he.2 n, mul_zero, mul_zero]
    exact hK.ne_zero v (inner_self_eq_zero.1 this)
  have uz : u ≠ z := off (by decide) e0 e2
  have wz : w ≠ z := off (by decide) e1 e2
  have tb : t ∈ bases (orthGraph x) := ht
  have te : t = {u, w, z} := Eq.symm (Finset.eq_of_subset_of_card_le (by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
    (by rw [(mem_bases.1 tb).2, Finset.card_eq_three.2 ⟨u, w, z, o.1, uz, wz, rfl⟩]))
  have mz : SixResidual.mult x (allBases x) (e 2) = mul (orthGraph x) z := by
    rw [mul_eq]
    unfold SixResidual.mult
    congr 1; ext s
    simp only [Finset.mem_filter]
    refine and_congr Iff.rfl ⟨?_, fun h => ⟨z, h, e2⟩⟩
    rintro ⟨v, hv, hv'⟩
    rwa [SixResidual.onLine_unique cx e2 hv']
  rw [mz] at k m2
  have z1 : mul (orthGraph x) z = 1 := by omega
  have r7 : (residual x (allBases x) e).card = 7 := by omega
  obtain ⟨one, -⟩ := private_frame S A hc h30 he r7 tb f zt z1
  have six : ∀ i v, OnLine x (e i) v → load (orthGraph x) v + mul (orthGraph x) v + 6 = (bases (orthGraph x)).card := by
    rintro i v ⟨r, hr⟩
    have a := untouched_axis_card hK he i
    rw [untouched_line hx hr, one i, r7] at a
    have := free_card_eq hx v
    omega
  have lu := six 0 u e0
  have lw := six 1 w e1
  have lz := six 2 z e2
  refine ⟨z, te ▸ tb, z1, ?_, by omega, by omega, by omega, ?_⟩
  · rw [← r7]
    congr 1; ext s
    rw [Finset.mem_filter, SixResidual.mem_residual]
    refine and_congr Iff.rfl ⟨fun k v hv i hi => ?_, fun k => ⟨fun h => k u h 0 e0, fun h => k w h 1 e1, fun h => k z h 2 e2⟩⟩
    fin_cases i
    · exact k.1 (SixResidual.onLine_unique cx e0 hi ▸ hv)
    · exact k.2.1 (SixResidual.onLine_unique cx e1 hi ▸ hv)
    · exact k.2.2 (SixResidual.onLine_unique cx e2 hi ▸ hv)
  · -- the neighbours of `z`
    have adj := (mem_bases.1 tb).1
    let N := ((orthGraph x).neighborFinset z).erase u |>.erase w
    have uN : u ∈ (orthGraph x).neighborFinset z := by rw [SimpleGraph.mem_neighborFinset]; exact adj z zt u ut uz.symm
    have wN : w ∈ ((orthGraph x).neighborFinset z).erase u := Finset.mem_erase.2 ⟨o.1.symm, by rw [SimpleGraph.mem_neighborFinset]; exact adj z zt w wt wz.symm⟩
    have only : ∀ s ∈ bases (orthGraph x), z ∈ s → s = t := fun s hs hz => by
      rw [mul_eq] at z1
      exact Finset.card_le_one.1 z1.le s (Finset.mem_filter.2 ⟨hs, hz⟩) t (Finset.mem_filter.2 ⟨tb, zt⟩)
    have memN : ∀ y, y ∈ N ↔ CommonMate.Extra (orthGraph x) z y := fun y => by
      simp only [N, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨y1, y2, y3⟩
        refine ⟨y3, ?_⟩
        rintro ⟨s, s1, s2, s3⟩
        rw [only s s1 s2, te] at s3
        simp only [Finset.mem_insert, Finset.mem_singleton] at s3
        rcases s3 with s3 | s3 | s3
        exacts [y2 s3, y1 s3, y3.1 s3.symm]
      · rintro ⟨y1, y2⟩
        exact ⟨fun h => y2 ⟨t, tb, zt, h ▸ wt⟩, fun h => y2 ⟨t, tb, zt, h ▸ ut⟩, y1⟩
    have tog : ∀ v ∈ t, cost (orthGraph x) z v = mul (orthGraph x) v - 1 := fun v hv => ite_eq_left ⟨t, tb, zt, hv⟩
    have pos : ∀ v, 1 ≤ mul (orthGraph x) v := fun v => by
      obtain ⟨s, s1, s2⟩ := covered_of hc v
      rw [mul_eq]; exact Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨s1, s2⟩⟩
    have cN : ∀ y ∈ N, cost (orthGraph x) z y = mul (orthGraph x) y := fun y hy => ite_eq_right ((memN y).1 hy).2
    have sum : cost (orthGraph x) z u + (cost (orthGraph x) z w + ∑ y ∈ N, cost (orthGraph x) z y) = load (orthGraph x) z := by
      rw [Finset.add_sum_erase _ _ wN, Finset.add_sum_erase _ _ uN]
      unfold TwoThreefold.load
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y; simp
    rw [tog u ut, tog w wt, Finset.sum_congr rfl cN] at sum
    have pu := pos u
    have pw := pos w
    have s1 : ∑ y ∈ N, mul (orthGraph x) y = 1 := by
      change N.sum (mul (orthGraph x)) = 1
      omega
    have c1 : N.card = 1 := by
      refine le_antisymm ?_ (Finset.card_pos.2 ?_)
      · have := Finset.card_nsmul_le_sum N (fun y => mul (orthGraph x) y) 1 fun y _ => pos y
        rw [s1, smul_eq_mul, mul_one] at this; exact this
      · rw [Finset.nonempty_iff_ne_empty]
        intro h; rw [h, Finset.sum_empty] at s1; exact absurd s1 (by norm_num)
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 c1
    constructor
    · rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_erase_add_one uN, ← Finset.card_erase_add_one wN]
      change N.card + 1 + 1 = 3
      rw [c1]
    · refine ⟨y, fun y' => by rw [← memN, hy, Finset.mem_singleton], ?_⟩
      rw [hy, Finset.sum_singleton] at s1; exact s1

end SixUntouched
