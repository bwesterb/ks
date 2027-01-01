import NineOff.Statement
import SixUntouched.Reduce

/-! # Counting the bases off a frame -/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul Together mem_bases triangle third close base_eq NoSquare)
open CommonMate (extraDeg Extra)
open TwoHighStars (sharedMates Interiors)
open OneCut (RayCritical)

namespace NineOff

variable {V : Type} [Fintype V] {x : V → E}

theorem mul_eq (v : V) : mul (orthGraph x) v = ((bases (orthGraph x)).filter fun t => v ∈ t).card := SixUntouched.mul_eq v

theorem sq (h : IsKS x) : NoSquare (orthGraph x) := TwoThreefold.noSquare h

/-- Different neighbours: the `2r` mates and the extra neighbours. -/
theorem degree_ge (h : IsKS x) (v : V) : 2 * mul (orthGraph x) v + extraDeg (orthGraph x) v ≤ (orthGraph x).degree v := by
  set G := orthGraph x
  rw [mul_eq, ← SimpleGraph.card_neighborFinset_eq_degree, mul_comm, ← smul_eq_mul, extraDeg]
  have e : ((bases G).filter (fun t => v ∈ t) |>.biUnion fun t => t.erase v).card = ((bases G).filter fun t => v ∈ t).card • 2 := by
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
      exact n (base_eq (sq h) t1 s1 u1 u2 t2 u3 s2)
  rw [← e, ← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun u hu => ?_
    rcases Finset.mem_union.1 hu with hu | hu
    · obtain ⟨t, ht, h⟩ := Finset.mem_biUnion.1 hu
      obtain ⟨u1, u2⟩ := Finset.mem_erase.1 h
      obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
      exact (G.mem_neighborFinset _ _).2 ((mem_bases.1 t1).1 v t2 u u2 u1.symm)
    · exact (G.mem_neighborFinset _ _).2 (Finset.mem_filter.1 hu).2.1
  · rw [Finset.disjoint_left]
    intro u h1 h2
    obtain ⟨t, ht, h⟩ := Finset.mem_biUnion.1 h1
    obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
    exact (Finset.mem_filter.1 h2).2.2 ⟨t, t1, t2, (Finset.mem_erase.1 h).2⟩

/-- **Counting the bases by the rays of a set `A`** that has at most one ray in a base, `A` itself excepted. -/
theorem count_set {A : Finset V} {δ : ℕ} (hA : ∑ t ∈ bases (orthGraph x), ((A.filter fun v => v ∈ t).card - 1) = δ) :
    ((bases (orthGraph x)).filter fun t => ∀ v ∈ A, v ∉ t).card + ∑ v ∈ A, mul (orthGraph x) v = numB x + δ := by
  have e1 : ∑ v ∈ A, mul (orthGraph x) v = ∑ t ∈ bases (orthGraph x), (A.filter fun v => v ∈ t).card := by
    simp only [mul_eq, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [e1, ← hA, numB, Finset.card_filter, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : ∀ v ∈ A, v ∉ t
  · have : (A.filter fun v => v ∈ t).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun v hv => h v hv
    rw [ite_eq_left h, this]
  · have : 1 ≤ (A.filter fun v => v ∈ t).card := by
      push Not at h
      obtain ⟨v, v1, v2⟩ := h
      exact Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨v1, v2⟩⟩
    simp only [h, if_false]; omega

/-- A present base `t`: the number of bases disjoint from it. -/
theorem count_base (h : IsKS x) {t : Finset V} (ht : t ∈ bases (orthGraph x)) :
    ((bases (orthGraph x)).filter fun s => Disjoint s t).card + ∑ v ∈ t, mul (orthGraph x) v = numB x + 2 := by
  have e : ((bases (orthGraph x)).filter fun s => Disjoint s t) = (bases (orthGraph x)).filter fun s => ∀ v ∈ t, v ∉ s := by
    refine Finset.filter_congr fun s _ => ?_
    rw [Finset.disjoint_right]
  rw [e]
  refine count_set ?_
  rw [Finset.sum_eq_single_of_mem t ht]
  · rw [Finset.filter_true_of_mem fun v hv => hv, (mem_bases.1 ht).2]
  · intro s hs n
    have : (t.filter fun v => v ∈ s).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
      obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
      by_contra ab
      exact n (base_eq (sq h) hs ht ab a2 b2 a1 b1)
    omega

/-- An extra pair: the number of bases that miss it. -/
theorem count_extra {u w : V} (e : Extra (orthGraph x) u w) :
    ((bases (orthGraph x)).filter fun t => u ∉ t ∧ w ∉ t).card + (mul (orthGraph x) u + mul (orthGraph x) w) = numB x := by
  have h := count_set (x := x) (A := {u, w}) (δ := 0) (by
    refine Finset.sum_eq_zero fun t ht => ?_
    have : (({u, w} : Finset V).filter fun v => v ∈ t).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
      obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at a1 b1
      rcases a1 with rfl | rfl <;> rcases b1 with rfl | rfl
      exacts [rfl, absurd ⟨t, ht, a2, b2⟩ e.2, absurd ⟨t, ht, b2, a2⟩ e.2, rfl]
    omega)
  rw [Finset.sum_pair e.1.1, add_zero] at h
  rw [← h]
  congr 2
  refine Finset.filter_congr fun t _ => ?_
  simp

/-- A single ray. -/
theorem count_one (v : V) : ((bases (orthGraph x)).filter fun t => v ∉ t).card + mul (orthGraph x) v = numB x := by
  rw [mul_eq, numB, add_comm]
  exact Finset.card_filter_add_card_filter_not (s := bases (orthGraph x)) (fun t => v ∈ t)

/-! ### Frames -/

/-- The orthonormal frame of two rays at a right angle. -/
theorem frame_of_pair (h : IsKS x) {u w : V} (a : (orthGraph x).Adj u w) :
    ∃ e : Fin 3 → E, Orthonormal ℝ e ∧ (∀ v, ⟪e 0, x v⟫_ℝ = 0 ↔ (orthGraph x).Adj u v) ∧ (∀ v, ⟪e 1, x v⟫_ℝ = 0 ↔ (orthGraph x).Adj w v) ∧
      ∀ v, OnAxis x e v ↔ v = u ∨ v = w ∨ ((orthGraph x).Adj u v ∧ (orthGraph x).Adj w v) := by
  have hx : BowTies.IsRays x := ⟨h.ne_zero, h.not_parallel⟩
  have n0 : ∀ v, ‖x v‖ ≠ 0 := fun v => norm_ne_zero_iff.2 (h.ne_zero v)
  have n1 : ∀ v, ‖(‖x v‖)⁻¹ • x v‖ = 1 := fun v => by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (n0 v)]
  have o : ⟪(‖x u‖)⁻¹ • x u, (‖x w‖)⁻¹ • x w⟫_ℝ = 0 := by rw [real_inner_smul_left, real_inner_smul_right, a.2, mul_zero, mul_zero]
  obtain ⟨p, p1, p2, p3⟩ := SixUntouched.third_unit (n1 u) (n1 w) o
  let e : Fin 3 → E := ![(‖x u‖)⁻¹ • x u, (‖x w‖)⁻¹ • x w, p]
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
  have adj : ∀ c v, ⟪(‖x c‖)⁻¹ • x c, x v⟫_ℝ = 0 ↔ (orthGraph x).Adj c v := by
    intro c v
    rw [real_inner_smul_left, mul_eq_zero, or_iff_right (inv_ne_zero (n0 c)), orthGraph_adj]
    refine ⟨fun k => ⟨?_, k⟩, fun k => k.2⟩
    rintro rfl; exact h.ne_zero c (inner_self_eq_zero.1 k)
  have fr : TriangleRules.IsFrame (e 0) (e 1) (e 2) := ⟨n1 u, n1 w, p1, o, p2, p3⟩
  refine ⟨e, he, adj u, adj w, fun v => ?_⟩
  -- a ray with two zero coordinates is the third axis
  have same : ∀ {c v : V} {a b : E}, TriangleRules.IsFrame ((‖x c‖)⁻¹ • x c) a b → ⟪a, x v⟫_ℝ = 0 → ⟪b, x v⟫_ℝ = 0 → v = c := by
    intro c v a b f h1 h2
    by_contra n
    have k := fun z => f.inner (x v) z
    have h1' : ⟪x v, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h1
    have h2' : ⟪x v, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact h2
    have : x v = (⟪x v, (‖x c‖)⁻¹ • x c⟫_ℝ * (‖x c‖)⁻¹) • x c := by
      refine ext_inner_right ℝ fun z => ?_
      rw [k z, h1', h2', real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_comm z (x c)]; ring
    exact h.not_parallel c v (Ne.symm n) _ this
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (same fr (hi 1 (by decide)) (hi 2 (by decide)))
    · refine Or.inr (Or.inl (same (a := e 0) (b := e 2) ⟨n1 w, n1 u, p1, ?_, p3, p2⟩ (hi 0 (by decide)) (hi 2 (by decide))))
      rw [real_inner_comm]; exact o
    · exact Or.inr (Or.inr ⟨(adj u v).1 (hi 0 (by decide)), (adj w v).1 (hi 1 (by decide))⟩)
  · have sc : ∀ c z, ⟪z, (‖x c‖)⁻¹ • x c⟫_ℝ = 0 → ⟪z, x c⟫_ℝ = 0 := by
      intro c z hz; rw [real_inner_smul_right] at hz; exact (mul_eq_zero.1 hz).resolve_left (inv_ne_zero (n0 c))
    have p2' : ⟪p, (‖x u‖)⁻¹ • x u⟫_ℝ = 0 := by rw [real_inner_comm]; exact p2
    have p3' : ⟪p, (‖x w‖)⁻¹ • x w⟫_ℝ = 0 := by rw [real_inner_comm]; exact p3
    have o' : ⟪(‖x w‖)⁻¹ • x w, (‖x u‖)⁻¹ • x u⟫_ℝ = 0 := by rw [real_inner_comm]; exact o
    rintro (rfl | rfl | ⟨h1, h2⟩)
    · refine ⟨0, fun j hj => ?_⟩
      fin_cases j; exacts [absurd rfl hj, sc _ _ o', sc _ _ p2']
    · refine ⟨1, fun j hj => ?_⟩
      fin_cases j; exacts [sc _ _ o, absurd rfl hj, sc _ _ p3']
    · refine ⟨2, fun j hj => ?_⟩
      fin_cases j; exacts [(adj u v).2 h1, (adj w v).2 h2, absurd rfl hj]

/-- **057zj at a present base**: the three multiplicities add up to at most `T - 6`. -/
theorem eight_base (H : EightOff) (h : IsKS x) (h30 : Fintype.card V ≤ 30) {t : Finset V} (ht : t ∈ bases (orthGraph x)) :
    8 ≤ ((bases (orthGraph x)).filter fun s => Disjoint s t).card := by
  obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := Finset.card_eq_three.1 (mem_bases.1 ht).2
  have adj := (mem_bases.1 ht).1
  have auv := adj u (by simp) v (by simp) uv
  obtain ⟨e, he, -, -, ax⟩ := frame_of_pair h auv
  refine le_trans (H x h h30 e he) (Finset.card_le_card fun s hs => ?_)
  obtain ⟨s1, s2⟩ := Finset.mem_filter.1 hs
  refine Finset.mem_filter.2 ⟨s1, ?_⟩
  rw [Finset.disjoint_right]
  intro z hz zs
  refine s2 z zs ((ax z).2 ?_)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨adj u (by simp) z (by simp) uw, adj v (by simp) z (by simp) vw⟩)]

/-- **057zj at an extra pair**. -/
theorem eight_extra (H : EightOff) (h : IsKS x) (h30 : Fintype.card V ≤ 30) {u w : V} (a : Extra (orthGraph x) u w) :
    8 ≤ ((bases (orthGraph x)).filter fun t => u ∉ t ∧ w ∉ t).card := by
  obtain ⟨e, he, -, -, ax⟩ := frame_of_pair h a.1
  refine le_trans (H x h h30 e he) (Finset.card_le_card fun s hs => ?_)
  obtain ⟨s1, s2⟩ := Finset.mem_filter.1 hs
  exact Finset.mem_filter.2 ⟨s1, fun us => s2 u us ((ax u).2 (Or.inl rfl)), fun ws => s2 w ws ((ax w).2 (Or.inr (Or.inl rfl)))⟩

/-- **047f at an extra pair**: the two degrees add up to at most `N - 15`. -/
theorem degree_extra (I : Interiors 15) (h : IsKS x) (h30 : Fintype.card V ≤ 30) {u w : V} (a : Extra (orthGraph x) u w) :
    (orthGraph x).degree u + (orthGraph x).degree w + 15 ≤ Fintype.card V := by
  obtain ⟨e, he, e0, e1, -⟩ := frame_of_pair h a.1
  have h15 := I x h h30 e he
  have flat : ∀ v, SevenApart30.Interior (TwelveInterior.coords e (x v)) → v ∉ (orthGraph x).neighborFinset u ∪ (orthGraph x).neighborFinset w := by
    intro v hv m
    rw [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at m
    rcases m with m | m
    · exact hv 0 ((e0 v).2 m)
    · exact hv 1 ((e1 v).2 m)
  have dis : Disjoint ((orthGraph x).neighborFinset u) ((orthGraph x).neighborFinset w) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    rw [SimpleGraph.mem_neighborFinset] at h1 h2
    exact a.2 ⟨_, triangle a.1 h1 h2, by simp, by simp⟩
  have c := Finset.card_le_univ ((Finset.univ.filter fun v => SevenApart30.Interior (TwelveInterior.coords e (x v))) ∪
    ((orthGraph x).neighborFinset u ∪ (orthGraph x).neighborFinset w))
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun v h1 h2 => flat v (Finset.mem_filter.1 h1).2 h2), Finset.card_union_of_disjoint dis,
    SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at c
  omega

/-- Any two rays at a right angle are an extra pair, or the third ray of their base is present. -/
theorem extra_or_base {u w : V} (a : (orthGraph x).Adj u w) : Extra (orthGraph x) u w ∨ ∃ z, {u, w, z} ∈ bases (orthGraph x) ∧ u ≠ w ∧ u ≠ z ∧ w ≠ z := by
  by_cases h : Together (orthGraph x) u w
  · obtain ⟨t, ht, hu, hw⟩ := h
    obtain ⟨d, hd, d1, d2⟩ := third ht u w
    right
    refine ⟨d, ?_, a.1, d1.symm, d2.symm⟩
    have adj := (mem_bases.1 ht).1
    exact triangle a (adj u hu d hd d1.symm) (adj w hw d hd d2.symm)
  · exact Or.inl ⟨a, h⟩

/-! ### The rule of ten, and the largest multiplicities -/

/-- **056ay**. -/
theorem ten (C : Cited) (h : IsKS x) (h30 : Fintype.card V ≤ 30) (v : V) : mul (orthGraph x) v + 10 ≤ numB x := by
  have := C.ten x h h30 v
  have := count_one (x := x) v
  omega

/-- **091m with 057zh**: a ray in `T - 10` bases has degree at most `N - 21`, so `r ≤ 4` and `T ≤ 14`. -/
theorem full (C : Cited) (h : IsKS x) (h30 : Fintype.card V ≤ 30) {v : V} (hv : numB x = mul (orthGraph x) v + 10) :
    (orthGraph x).degree v + 21 ≤ Fintype.card V ∧ 24 + 2 * mul (orthGraph x) v ≤ Fintype.card V + sharedMates (orthGraph x) v := by
  obtain ⟨h1, h2⟩ := C.zero x h h30 v hv.le
  refine ⟨h1 ?_, h2⟩
  have hx : BowTies.IsRays x := ⟨h.ne_zero, h.not_parallel⟩
  have h6 := C.plane x h h30 (x v) (h.ne_zero v)
  have h10 := count_one (x := x) v
  have sub : QuadrantSwitches.untouched x (QuadrantSwitches.allBases x) (x v) ∪ ((bases (orthGraph x)).filter fun t => v ∉ t ∧ ∃ h ∈ t, (orthGraph x).Adj v h) ⊆
      (bases (orthGraph x)).filter fun t => v ∉ t := by
    intro t ht
    rcases Finset.mem_union.1 ht with ht | ht
    · obtain ⟨t1, t2⟩ := QuadrantSwitches.mem_untouched.1 ht
      have t1 : t ∈ bases (orthGraph x) := t1
      refine Finset.mem_filter.2 ⟨t1, fun vt => ?_⟩
      obtain ⟨d, hd, d1, -⟩ := third t1 v v
      exact t2 d hd ((mem_bases.1 t1).1 v vt d hd d1.symm).2
    · obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
      exact Finset.mem_filter.2 ⟨t1, t2.1⟩
  have dis : Disjoint (QuadrantSwitches.untouched x (QuadrantSwitches.allBases x) (x v)) ((bases (orthGraph x)).filter fun t => v ∉ t ∧ ∃ h ∈ t, (orthGraph x).Adj v h) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨t1, t2⟩ := QuadrantSwitches.mem_untouched.1 h1
    obtain ⟨-, -, d, hd, a⟩ := Finset.mem_filter.1 h2
    exact t2 d hd a.2
  have := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at this
  omega

theorem high_small (C : Cited) (h : IsKS x) (h30 : Fintype.card V ≤ 30) {v : V} (hv : numB x = mul (orthGraph x) v + 10) :
    mul (orthGraph x) v ≤ 4 ∧ numB x ≤ 14 := by
  have h1 := (full C h h30 hv).1
  have h2 := degree_ge h v
  omega

end NineOff
