import SixUntouched.Cut
import TwoThreefold.System
import TwoHighStars.Pair
import SixNeighbours.Main
import ForcedOne.Main
import NineRequired.Main
import EighteenActive.Main

/-! # A critical family with exactly five untouched bases gives a form (057zg, sections 1, 2 and 5) -/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches
open Classical

namespace SixUntouched

open TwoThreefold (bases mul load free NoSquare mem_bases triangle mem_free third close base_eq Together)
open TwoHighStars (Interiors)

section any
variable {V : Type} [Fintype V] {x : V → E}

theorem mul_eq (v : V) : mul (orthGraph x) v = {t ∈ bases (orthGraph x) | v ∈ t}.card := mul_def _ v

/-- Bases through one vertex use different neighbours. -/
theorem two_mul_le {G : SimpleGraph V} (sq : NoSquare G) (v : V) : 2 * mul G v ≤ G.degree v := by
  rw [mul_def, ← SimpleGraph.card_neighborFinset_eq_degree, mul_comm, ← smul_eq_mul]
  have e : ({t ∈ bases G | v ∈ t}.biUnion fun t => t.erase v).card = {t ∈ bases G | v ∈ t}.card • 2 := by
    rw [Finset.card_biUnion, Finset.sum_const_nat (m := 2), smul_eq_mul]
    · intro t ht
      obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
      rw [Finset.card_erase_of_mem t2, (mem_bases.1 t1).2]
    · intro t ht s hs n
      rw [Function.onFun, Finset.disjoint_left]
      intro u h1 h2
      obtain ⟨u1, u2⟩ := Finset.mem_erase.1 h1
      obtain ⟨-, u3⟩ := Finset.mem_erase.1 h2
      obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
      obtain ⟨s1, s2⟩ := Finset.mem_filter.1 hs
      exact n (base_eq sq t1 s1 u1 u2 t2 u3 s2)
  rw [← e]
  refine Finset.card_le_card fun u hu => ?_
  obtain ⟨t, ht, h⟩ := Finset.mem_biUnion.1 hu
  obtain ⟨u1, u2⟩ := Finset.mem_erase.1 h
  obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
  exact (G.mem_neighborFinset _ _).2 ((mem_bases.1 t1).1 v t2 u u2 u1.symm)

/-- In a critical family every ray is in a base. -/
theorem covered_of (hc : OneCut.RayCritical x) (v : V) : ∃ t ∈ bases (orthGraph x), v ∈ t := by
  by_contra n
  push Not at n
  obtain ⟨c, -, h1, h2⟩ := hc.needed v
  obtain ⟨a, b, d, ab, ad, bd, o1, o2, o3, n1, n2, n3⟩ := hc.ks.uncolourable c fun u hu w hw k o => h1 u hu w hw ⟨k, o⟩
  have ht := triangle (G := orthGraph x) ⟨ab, o1⟩ ⟨ad, o2⟩ ⟨bd, o3⟩
  obtain ⟨u, hu, uc⟩ := h2 _ ht (n _ ht)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  exacts [n1 uc, n2 uc, n3 uc]

/-- 046f, section 1, in one line. -/
theorem extra_of (hc : OneCut.RayCritical x) (v : V) :
    1 ≤ CommonMate.extraDeg (orthGraph x) v ∨ 2 ≤ mul (orthGraph x) v ∧ 2 ≤ TwoHighStars.sharedMates (orthGraph x) v := by
  obtain ⟨t, ht, hv⟩ := covered_of hc v
  have h1 : 1 ≤ mul (orthGraph x) v := by rw [mul_eq]; exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hv⟩⟩
  by_cases z : TwoHighStars.sharedMates (orthGraph x) v ≤ 1
  · exact Or.inl (TwoHighStars.ordinary_extra hc.ks hc.needed h1 z)
  by_cases m : 2 ≤ mul (orthGraph x) v
  · exact Or.inr ⟨m, by omega⟩
  -- a private ray
  · left
    obtain ⟨y, y1, y2⟩ := TwoThreefold.private_extra hc.needed hc.ks (v := v) (by omega)
    exact Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, y1, y2⟩⟩

/-- Every ray of a critical family has at least three neighbours. -/
theorem three_le (hc : OneCut.RayCritical x) (v : V) : 3 ≤ (orthGraph x).degree v := by
  have sq := TwoThreefold.noSquare hc.ks
  have h2 := two_mul_le sq v
  rcases extra_of hc v with h | h
  · obtain ⟨w, hw⟩ := Finset.card_pos.1 h
    obtain ⟨-, w1, w2⟩ := Finset.mem_filter.1 hw
    obtain ⟨t, ht, hv⟩ := covered_of hc v
    obtain ⟨a, ha, a1, -⟩ := third ht v v
    obtain ⟨b, hb, b1, b2⟩ := third ht v a
    have adj := (mem_bases.1 ht).1
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have : ({w, a, b} : Finset V) ⊆ (orthGraph x).neighborFinset v := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [SimpleGraph.mem_neighborFinset]
      rcases hu with rfl | rfl | rfl
      exacts [w1, adj v hv _ ha a1.symm, adj v hv _ hb b1.symm]
    refine le_trans (le_of_eq ?_) (Finset.card_le_card this)
    rw [Finset.card_eq_three.2 ⟨w, a, b, fun e => w2 ⟨t, ht, hv, e ▸ ha⟩, fun e => w2 ⟨t, ht, hv, e ▸ hb⟩, b2.symm, rfl⟩]
  · omega

/-- **047f at a perpendicular pair**: the two degrees have the sum at most 15 on thirty rays. -/
theorem degree_pair (I : Interiors 15) (hc : OneCut.RayCritical x) (h30 : Fintype.card V ≤ 30) {u w : V} (a : (orthGraph x).Adj u w) :
    (orthGraph x).degree u + (orthGraph x).degree w ≤ 15 := by
  by_cases h : Together (orthGraph x) u w
  · obtain ⟨t, ht, hu, hw⟩ := h
    obtain ⟨d, hd, d1, d2⟩ := third ht u w
    have e : t = {u, w, d} := Eq.symm (Finset.eq_of_subset_of_card_le (by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
      (by rw [(mem_bases.1 ht).2, Finset.card_eq_three.2 ⟨u, w, d, a.1, d1.symm, d2.symm, rfl⟩]))
    have := TwoHighStars.degree_bound I hc.ks h30 ht
    rw [e, Finset.sum_insert (by simp [a.1, d1.symm]), Finset.sum_insert (by simp [d2.symm]), Finset.sum_singleton] at this
    have := three_le hc d
    omega
  · -- the frame of the two rays and their common normal
    have hx := (⟨hc.ks.ne_zero, hc.ks.not_parallel⟩ : IsRays x)
    let r : V → ℝ := fun v => ‖x v‖⁻¹
    have r0 : ∀ v, r v ≠ 0 := fun v => inv_ne_zero (norm_ne_zero_iff.2 (hx.ne_zero v))
    have n1 : ∀ v, ‖r v • x v‖ = 1 := fun v => by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hx.ne_zero v))]
    have o : ⟪r u • x u, r w • x w⟫_ℝ = 0 := by rw [real_inner_smul_left, real_inner_smul_right, a.2, mul_zero, mul_zero]
    obtain ⟨p, p1, p2, p3⟩ := third_unit (n1 u) (n1 w) o
    let e : Fin 3 → E := ![r u • x u, r w • x w, p]
    have he : Orthonormal ℝ e := by
      constructor
      · intro i; fin_cases i; exacts [n1 u, n1 w, p1]
      · intro i j hij
        fin_cases i <;> fin_cases j <;> first
          | exact absurd rfl hij
          | exact o
          | exact p2
          | exact p3
          | (rw [real_inner_comm]; exact o)
          | (rw [real_inner_comm]; exact p2)
          | (rw [real_inner_comm]; exact p3)
    have h15 := I x hc.ks h30 e he
    have flat : ∀ v, SevenApart30.Interior (TwelveInterior.coords e (x v)) → v ∉ (orthGraph x).neighborFinset u ∪ (orthGraph x).neighborFinset w := by
      intro v hv m
      rw [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at m
      rcases m with m | m
      · exact hv 0 (by change ⟪r u • x u, x v⟫_ℝ = 0; rw [real_inner_smul_left, m.2, mul_zero])
      · exact hv 1 (by change ⟪r w • x w, x v⟫_ℝ = 0; rw [real_inner_smul_left, m.2, mul_zero])
    have dis : Disjoint ((orthGraph x).neighborFinset u) ((orthGraph x).neighborFinset w) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      rw [SimpleGraph.mem_neighborFinset] at h1 h2
      exact h ⟨_, triangle a h1 h2, by simp, by simp⟩
    have c := Finset.card_le_univ ((Finset.univ.filter fun v => SevenApart30.Interior (TwelveInterior.coords e (x v))) ∪
      ((orthGraph x).neighborFinset u ∪ (orthGraph x).neighborFinset w))
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun v h1 h2 => flat v (Finset.mem_filter.1 h1).2 h2), Finset.card_union_of_disjoint dis,
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at c
    omega

end any

section one
variable {V : Type} [Fintype V] {x : V → E} {X : V}

/-- Single horizontals of a system in which `X` cannot be zero, with five untouched bases. -/
theorem single_facts (hx : IsRays x) (h0 : NoZero (orthGraph x) X) (h5 : (free (orthGraph x) X).card = 5) {h : V} (hs : Single (orthGraph x) X h) :
    (∀ z, (orthGraph x).Adj h z → occ (orthGraph x) X z ≤ 1) ∧
    ∀ z z', (orthGraph x).Adj h z → (orthGraph x).Adj h z' → occ (orthGraph x) X z ≠ 0 → occ (orthGraph x) X z' ≠ 0 → z = z' := by
  have B := ((noZero_iff hx).1 h0).blocks
  have hh := (hor_iff hx).1 hs.1
  have le := unpaired hx (allBases_bases x) (hx.ne_zero X) B hh fun h' hh' o => hs.2 h' ((hor_iff hx).2 hh') ((adj_iff hx).2 o)
  rw [← free_eq hx, h5] at le
  have sub : ∀ z, (orthGraph x).Adj h z → {t ∈ untouched x (allBases x) (x X) | z ∈ t} ⊆ {t ∈ untouched x (allBases x) (x X) | ∃ u ∈ t, Orth x h u} :=
    fun z hz t ht => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ht).1, z, (Finset.mem_filter.1 ht).2, (adj_iff hx).1 hz⟩
  have m1 : {t ∈ untouched x (allBases x) (x X) | ∃ u ∈ t, Orth x h u}.card ≤ 1 := by change meeting x _ _ h ≤ 1; omega
  refine ⟨fun z hz => ?_, fun z z' hz hz' o o' => ?_⟩
  · rw [occ_eq hx]; exact (Finset.card_le_card (sub z hz)).trans m1
  · rw [occ_eq hx] at o o'
    obtain ⟨t, ht⟩ := Finset.card_ne_zero.1 o
    obtain ⟨t', ht'⟩ := Finset.card_ne_zero.1 o'
    have e := Finset.card_le_one.1 m1 t (sub z hz ht) t' (sub z' hz' ht')
    subst e
    by_contra n
    obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
    have := third_mem hx (allBases_bases x t (mem_untouched.1 t1).1) t2 (Finset.mem_filter.1 ht').2 n ((adj_iff hx).1 hz) ((adj_iff hx).1 hz')
    exact (mem_untouched.1 t1).2 h this hh

theorem alwaysOne_of (h0 : NoZero (orthGraph x) X) : ForcedOne.AlwaysOne x X := by
  intro c hc
  by_contra n
  obtain ⟨t, ht, k⟩ := h0 c (fun u hu w hw a => hc.not_orth u hu w hw a.1 a.2) n
  obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := SimpleGraph.is3Clique_iff.1 (SimpleGraph.mem_cliqueFinset_iff.1 ht)
  obtain ⟨i, hi⟩ := hc.meets ![u, v, w] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact uv.2
      | exact uw.2
      | exact vw.2
      | exact uv.symm.2
      | exact uw.symm.2
      | exact vw.symm.2) fun _ => Set.mem_univ _
  fin_cases i
  exacts [k u (by simp) hi, k v (by simp) hi, k w (by simp) hi]

/-- 037 and 027c at the horizontals of any system in which `X` cannot be zero. -/
theorem horizontal_counts (A : Earlier) (hx : IsRays x) (h0 : NoZero (orthGraph x) X) :
    23 ≤ Fintype.card V ∧ ∀ h, (orthGraph x).Adj X h → (orthGraph x).degree h + 19 ≤ Fintype.card V ∧ mul (orthGraph x) h + 9 ≤ (bases (orthGraph x)).card := by
  have one := alwaysOne_of h0
  refine ⟨ForcedOne.oneNeeds_23 A.active15 A.active16 A.prescribed17 V x X hx one, fun h hh =>
    ⟨ForcedOne.degree_add_19_of_one A.active15 A.active16 A.prescribed17 hx one hh, ?_⟩⟩
  by_contra c
  have s := Finset.card_filter_add_card_filter_not (s := bases (orthGraph x)) (fun t => h ∈ t)
  rw [← mul_eq] at s
  obtain ⟨S, h1, h2, h3⟩ := NineRequired.exists_choice (x := x) ⟨hx.ne_zero, hx.not_parallel⟩ (F := (bases (orthGraph x)).filter fun t => h ∉ t) (v := h)
    (fun t ht => ⟨SimpleGraph.mem_cliqueFinset_iff.1 (Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2⟩) (by omega)
  obtain ⟨t, ht, k⟩ := h0 S (fun u hu w hw a => h1 u hu w hw a.1 a.2) fun hX => h1 X hX h h2 hh.1 hh.2
  by_cases m : h ∈ t
  · exact k h m h2
  · obtain ⟨u, hu, u'⟩ := h3 t (Finset.mem_filter.2 ⟨ht, m⟩)
    exact k u hu u'

/-- The repeated rays (051l, 051p, 051q, 051r). -/
theorem repeats (A : Earlier) (hx : IsRays x) (h30 : Fintype.card V ≤ 30) (h0 : NoZero (orthGraph x) X) (h5 : (free (orthGraph x) X).card = 5) :
    (∀ u, occ (orthGraph x) X u ≤ 2) ∧ (Finset.univ.filter fun u => occ (orthGraph x) X u = 2).card ≤ 2 ∧
      ((Finset.univ.filter fun u => occ (orthGraph x) X u = 2).card = 2 → 6 ≤ (orthGraph x).degree X) := by
  have h0' := (noZero_iff hx).1 h0
  rw [free_eq hx] at h5
  obtain ⟨-, k2, k3⟩ := five_untouched hx h0' h5
  have e : (Finset.univ.filter fun u => occ (orthGraph x) X u = 2) = {u | mult x (allBases x) (x X) u = 2}.toFinset := by
    ext u; simp [occ_eq hx]
  refine ⟨fun u => by rw [occ_eq hx]; exact k2 u, by rw [e]; convert k3, fun two => ?_⟩
  have h13 : (usedRays x (allBases x) (x X)).card = 13 := by
    have s := sum_used (x := x) (p := x X) (allBases_bases x)
    rw [h5] at s
    have s1 : ∑ u ∈ usedRays x (allBases x) (x X), mult x (allBases x) (x X) u =
        ∑ u ∈ usedRays x (allBases x) (x X), (1 + if mult x (allBases x) (x X) u = 2 then 1 else 0) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have a := mem_used.1 hu
      have b := k2 u
      split_ifs <;> omega
    rw [s1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter] at s
    have s2 : (usedRays x (allBases x) (x X)).filter (fun u => mult x (allBases x) (x X) u = 2) = Finset.univ.filter fun u => occ (orthGraph x) X u = 2 := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, occ_eq hx]
      exact ⟨fun h => h.2, fun h => ⟨mem_used.2 (by omega), h⟩⟩
    rw [s2, two] at s
    omega
  have d : (FifthNeighbour.neighbours x X).card = (orthGraph x).degree X := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext u; simp [FifthNeighbour.neighbours]
  rw [← d]
  by_cases r : SixNeighbours.RepeatedTogether x X
  · exact SixNeighbours.six_neighbours hx (by omega) h0' h5 h13 r
  · exact A.apart x X hx (by omega) h0' h5 h13 r

end one

variable {V : Type} [Fintype V] {x : V → E} {X : V}

omit [Fintype V] in
/-- The rays of a part. -/
theorem part_rays (hx : IsRays x) (P : V → Prop) : IsRays (fun v : {v // P v} => x v) ∧ orthGraph (fun v : {v // P v} => x v) = sub (orthGraph x) P := by
  refine ⟨⟨fun v => hx.ne_zero _, fun u w n => hx.not_parallel _ _ fun e => n (Subtype.ext e)⟩, ?_⟩
  ext u w
  simp only [orthGraph_adj, SimpleGraph.comap_adj, ne_eq, Subtype.ext_iff]

/-- **A ray of a critical family of at most thirty rays, in at least one base, does not leave exactly five bases untouched.** -/
theorem not_five (S : SixSearch) (A : Earlier) (hc : OneCut.RayCritical x) (h30 : Fintype.card V ≤ 30) (X : V) : (free (orthGraph x) X).card ≠ 5 := by
  intro h5
  have hx := (⟨hc.ks.ne_zero, hc.ks.not_parallel⟩ : IsRays x)
  have sq := TwoThreefold.noSquare hc.ks
  have h0 : NoZero (orthGraph x) X := (noZero_iff hx).2 (ks_cannotBeZero hc.ks X).2
  have C : Cuttable (orthGraph x) X := ⟨sq, covered_of hc, fun h hs => (single_facts hx h0 h5 hs).2, h0⟩
  have hX : In (orthGraph x) X X := by
    obtain ⟨t, ht, m⟩ := covered_of hc X
    exact ⟨t, Cuttable.kept_of_pole ht m, m⟩
  -- the reduced system
  let P := In (orthGraph x) X
  let o : {v // P v} := ⟨X, hX⟩
  obtain ⟨hy, gy⟩ := part_rays hx P
  have H0 : NoZero (sub (orthGraph x) P) o := C.zero_kept hX
  have fP : ∀ t ∈ free (orthGraph x) X, ∀ u ∈ t, P u := fun t ht u hu => ⟨t, Cuttable.free_kept ht, hu⟩
  have H5 : (free (sub (orthGraph x) P) o).card = 5 := (free_card o fP).trans h5
  have occ' : ∀ u, occ (sub (orthGraph x) P) o u = occ (orthGraph x) X u.1 := fun u => occ_lift o u fP
  have kB : (bases (sub (orthGraph x) P)).card = (kept (orthGraph x) X).card := by rw [card_inside, C.inside_kept]
  have cov : ∀ u, ∃ t ∈ bases (sub (orthGraph x) P), u ∈ t := fun u => by
    obtain ⟨t, ht, hu⟩ := u.2
    obtain ⟨s, rfl⟩ := exists_lift (P := P) (t := t) fun v hv => ⟨t, ht, hv⟩
    exact ⟨s, lift_bases.2 (Cuttable.kept_base ht), (mem_lift.1 hu).2⟩
  have sgl : ∀ h : {v // P v}, Single (sub (orthGraph x) P) o h ↔ Single (orthGraph x) X h.1 := fun h => by
    refine ⟨fun k => ⟨k.1, fun h' hh' a => ?_⟩, fun k => ⟨k.1, fun h' => k.2 h'.1⟩⟩
    exact k.2 ⟨h', C.in_of_neighbour k.1 (fun s => s.2 h' hh' a) a⟩ hh' a
  have R : Reduced (sub (orthGraph x) P) o := by
    have one := two_mul_le sq X
    have two := EighteenActive.degree_add_19_le A.active15 A.active16 A.active17 hc.ks X
    have low := mul_part_le (G := orthGraph x) o
    obtain ⟨r1, r2, r3⟩ := repeats (x := fun v : {v // P v} => x v) (X := o) A hy ((Fintype.card_subtype_le _).trans h30) (by rw [gy]; exact H0) (by rw [gy]; exact H5)
    rw [gy] at r1 r2 r3
    refine ⟨square_part sq, H5, ⟨?_, ?_⟩, cov, fun h hs => ?_, r1, r2, r3, fun h hh n => ?_⟩
    · obtain ⟨t, ht, m⟩ := cov o
      rw [mul_def]; exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, m⟩⟩
    · change mul _ o ≤ mul _ X at low; omega
    · have hs' := (sgl h).1 hs
      obtain ⟨f1, f2⟩ := single_facts hx h0 h5 hs'
      obtain ⟨t, ht, m⟩ := h.2
      obtain ⟨z, z1, z2, -⟩ := (Finset.mem_filter.1 ht).2 h.1 m hs'
      obtain ⟨t', ht'⟩ := Finset.card_ne_zero.1 z2
      obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht'
      have Pz : P z := fP t' t1 z t2
      have az : CommonMate.Act (orthGraph x) X z := ⟨fun e => by
        obtain ⟨k, hk, -, -⟩ := third (mem_free.1 t1).1 X X
        by_cases e' : k = X
        · subst e'
          obtain ⟨j, hj, j1, -⟩ := third (mem_free.1 t1).1 k k
          exact (mem_free.1 t1).2 j hj ((mem_bases.1 (mem_free.1 t1).1).1 k hk j hj j1.symm)
        · exact (mem_free.1 t1).2 k hk ((mem_bases.1 (mem_free.1 t1).1).1 X (e ▸ t2) k hk (Ne.symm e')), (mem_free.1 t1).2 z t2⟩
      refine ⟨⟨z, Pz⟩, ⟨fun e => az.1 (congrArg Subtype.val e), az.2⟩, z1, ?_, fun w _ hw ow => ?_, fun s hs m => ?_⟩
      · rw [occ']; have := f1 z z1; change occ _ _ z = 1; omega
      · rw [occ'] at ow; exact Subtype.ext (f2 w.1 z hw z1 ow z2)
      · have ks : lift s ∈ kept (orthGraph x) X := by
          rw [← C.inside_kept]; exact Finset.mem_filter.2 ⟨lift_bases.1 hs, forall_lift.2 fun v _ => v.2⟩
        obtain ⟨z', a1, a2, a3⟩ := (Finset.mem_filter.1 ks).2 h.1 (mem_lift.2 ⟨h.2, m⟩) hs'
        have := f2 z' z a1 z1 a2 z2
        subst this
        exact fun k => a3 (mem_lift.2 ⟨Pz, k⟩)
    · have n' : ¬Single (orthGraph x) X h.1 := fun k => n ((sgl h).2 k)
      exact extra_part h (fun w hw => C.in_of_neighbour hh n' hw) (fun t ht m u hu => ⟨t, Cuttable.kept_of_paired hh n' ht m, hu⟩)
        (fun w hw t ht m u hu => ⟨t, C.kept_of_neighbour hh n' hw ht m, hu⟩) (extra_of hc h.1)
  -- the costs
  obtain ⟨c1, c2⟩ := C.cost
  rw [← kB] at c1 c2
  have cW : Fintype.card {v // P v} ≤ Fintype.card V := Fintype.card_subtype_le _
  have T : (bases (orthGraph x)).card ≤ top (sub (orthGraph x) P) := by
    unfold top
    change _ + Fintype.card {v // P v} ≤ _ at c1
    omega
  have whole : Fintype.card {v // P v} = 30 ∨ Fintype.card {v // P v} = 29 ∧ (∀ h, ¬Single (sub (orthGraph x) P) o h) → ∀ v, P v := by
    intro h
    have key : (kept (orthGraph x) X).card = (bases (orthGraph x)).card → ∀ v, P v := fun e v => by
      obtain ⟨t, ht, m⟩ := covered_of hc v
      rw [← Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _ : kept (orthGraph x) X ⊆ bases (orthGraph x)) e.ge] at ht
      exact ⟨t, ht, m⟩
    rcases h with h | ⟨h, hn⟩
    · intro v
      have : Fintype.card {v // P v} = Fintype.card V := by omega
      by_contra k
      exact absurd this (Fintype.card_subtype_lt k).ne
    · refine key ?_
      by_contra ne
      have le : (kept (orthGraph x) X).card ≤ (bases (orthGraph x)).card := Finset.card_le_card (Finset.filter_subset _ _)
      have := c2 (fun h hs hP => hn ⟨h, hP⟩ ((sgl ⟨h, hP⟩).2 hs)) (by rw [kB]; exact ne)
      change _ + Fintype.card {v // P v} + 1 ≤ _ at this
      omega
  have dle : ∀ v : {v // P v}, ∀ [Fintype ((sub (orthGraph x) P).neighborSet v)], max 3 ((sub (orthGraph x) P).degree v) ≤ (orthGraph x).degree v.1 := fun v _ => max_le (three_le hc v.1) (by convert degree_part_le (G := orthGraph x) v)
  have K : Counts (sub (orthGraph x) P) o := by
    obtain ⟨a1, a2⟩ := horizontal_counts (x := fun v : {v // P v} => x v) (X := o) A hy (by rw [gy]; exact H0)
    rw [gy] at a2
    refine ⟨⟨a1, cW.trans h30⟩, (A.twelve x hc.ks h30).trans T, ?_, fun h hh => (a2 h hh).1, fun h hh => (a2 h hh).2, fun v => ?_, fun v => ?_, fun a b d h1 h2 h3 => ?_,
      fun a b h => ?_, fun h u hu => ?_⟩
    · have := EighteenActive.degree_add_19_le A.active15 A.active16 A.active17 hc.ks X
      have h3 := @dle o _
      change _ ≤ (orthGraph x).degree X at h3
      exact (le_max_right _ _).trans (h3.trans (by omega))
    · have := NineRequired.members_le (x := x) ⟨hx.ne_zero, hx.not_parallel⟩ (F := bases (orthGraph x)) (fun t ht => SimpleGraph.mem_cliqueFinset_iff.1 ht)
        (fun c hc' => by
          obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, n1, n2, n3⟩ := hc.ks.uncolourable c hc'
          exact ⟨_, triangle (G := orthGraph x) ⟨uv, o1⟩ ⟨uw, o2⟩ ⟨vw, o3⟩, fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption⟩) v.1
      rw [← mul_eq] at this
      have := mul_part_le (G := orthGraph x) v
      omega
    · have := TwoThreefold.load_bound hc.ks h30 v.1
      have := touched_part_le sq v
      omega
    · have := TwoHighStars.degree_bound A.interiors hc.ks h30 (triangle (G := orthGraph x) (a := a.1) (b := b.1) (c := d.1) h1 h2 h3)
      rw [Finset.sum_insert (by simp [h1.1, h2.1]), Finset.sum_insert (by simp [h3.1]), Finset.sum_singleton] at this
      exact (add_le_add (add_le_add (@dle a _) (@dle b _)) (@dle d _)).trans (by omega)
    · have := degree_pair A.interiors hc h30 (u := a.1) (w := b.1) h
      exact (add_le_add (@dle a _) (@dle b _)).trans (by omega)
    · have all := whole (Or.inl h)
      exact extra_part u (fun w _ => all w) (fun _ _ _ w _ => all w) (fun _ _ _ _ _ w _ => all w) (extra_of hc u.1)
  -- the normal form
  have KG : KeptG (sub (orthGraph x) P) o := by
    refine ⟨fun u hu n => ?_, fun h hs => ?_⟩
    · obtain ⟨t, ht, m⟩ := cov u
      refine Cuttable.occ_pos (mem_free.2 ⟨ht, fun v hv a => ?_⟩) m
      by_cases e : v = u
      · subst e; exact hu.2 a
      · exact n v a ((mem_bases.1 ht).1 v hv u m e)
    · obtain ⟨z, -, z1, z2, -⟩ := R.single h hs
      exact ⟨z, z1, by omega⟩
  obtain ⟨z, a, b, G, gz⟩ := exists_good (x := fun v : {v // P v} => x v) (X := o) hy (by rw [gy]; exact H0) (by rw [gy]; exact H5) (by rw [gy]; exact KG) (by
    rw [gy]
    obtain ⟨t, ht, m⟩ := cov o
    obtain ⟨h, h1, n1, -⟩ := third ht o o
    obtain ⟨h', h2, n2, n3⟩ := third ht o h
    have adj := (mem_bases.1 ht).1
    exact ⟨h, h', adj _ m _ h1 n1.symm, adj _ m _ h2 n2.symm, adj _ h1 _ h2 n3.symm⟩)
  have p1 := places G
  have p2 := dots G
  have p3 := chain G
  rw [gz, gy] at p1 p2 p3
  refine S _ _ _ _ _ ⟨p1, p2, p3, R, K, H0, fun h s hs _ => ?_⟩
  have all := whole h
  obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, n1, n2, n3⟩ := hc.ks.uncolourable {v | (⟨v, all v⟩ : {v // P v}) ∈ s} fun u hu w hw n o => hs _ hu _ hw ⟨n, o⟩
  refine ⟨_, triangle (G := sub (orthGraph x) P) (a := ⟨u, all u⟩) (b := ⟨v, all v⟩) (c := ⟨w, all w⟩) (show (orthGraph x).Adj u v from ⟨uv, o1⟩) (show (orthGraph x).Adj u w from ⟨uw, o2⟩)
    (show (orthGraph x).Adj v w from ⟨vw, o3⟩), fun z hz => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> assumption

end SixUntouched
