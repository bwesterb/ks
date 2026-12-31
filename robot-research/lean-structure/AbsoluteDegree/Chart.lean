import AbsoluteDegree.Count

/-! The chart (074b, section 1): all rays from few variables, and only quadratic equations. -/

open Classical TriangleRules MvPolynomial
open NoFourfold (NoSquare)

namespace AbsoluteDegree

variable {V : Type} [Fintype V] {G : SimpleGraph V} {e : Fin 3 → V}

/-- The coordinates `u` of the rays of `G` in the frame `e`. -/
structure InFrame (G : SimpleGraph V) (e : Fin 3 → V) (u : V → Fin 3 → ℝ) : Prop where
  adj : ∀ v w, G.Adj v w ↔ v ≠ w ∧ ∑ c, u v c * u w c = 0
  off : ∀ a c, c ≠ a → u (e a) c = 0
  on : ∀ a, u (e a) a ≠ 0

theorem InFrame.zero_iff {u : V → Fin 3 → ℝ} (hu : InFrame G e u) {v : V} (hv : ∀ a, v ≠ e a)
    (c : Fin 3) : G.Adj (e c) v ↔ u v c = 0 := by
  rw [hu.adj, Finset.sum_eq_single c (fun b _ hb => by rw [hu.off c b hb, zero_mul]) (by simp)]
  constructor
  · rintro ⟨-, h⟩; exact (mul_eq_zero.1 h).resolve_left (hu.on c)
  · intro h; exact ⟨(hv c).symm, by rw [h, mul_zero]⟩

/-- The third index. -/
def oth (i c : Fin 3) : Fin 3 := -(i + c)

theorem oth_ne : ∀ i c : Fin 3, c ≠ i → oth i c ≠ i ∧ oth i c ≠ c ∧ oth i (oth i c) = c := by decide
theorem oth_all : ∀ i c b : Fin 3, c ≠ i → b = i ∨ b = c ∨ b = oth i c := by decide

theorem sum_oth {R : Type*} [CommRing R] (f : Fin 3 → R) (i c : Fin 3) (h : c ≠ i) :
    ∑ b, f b = f i + f c + f (oth i c) := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases c <;> first | exact absurd rfl h | skip
  all_goals try simp only [oth]
  all_goals first
    | (change f 0 + f 1 + f 2 = f 0 + f 1 + f 2; ring)
    | (change f 0 + f 1 + f 2 = f 0 + f 2 + f 1; ring)
    | (change f 0 + f 1 + f 2 = f 1 + f 0 + f 2; ring)
    | (change f 0 + f 1 + f 2 = f 1 + f 2 + f 0; ring)
    | (change f 0 + f 1 + f 2 = f 2 + f 0 + f 1; ring)
    | (change f 0 + f 1 + f 2 = f 2 + f 1 + f 0; ring)

/-- The first of the two supporting coordinates of the plane `c`: `i` if possible. -/
def fst (i c : Fin 3) : Fin 3 := if c = i then i + 1 else i

theorem fst_ne : ∀ i c : Fin 3, fst i c ≠ c := by decide

/-- The set of variables: one for each chosen plane ray, one for each interior outside `S` and each
plane `c ≠ i` without a chosen neighbour of it, one for each member of `S`. -/
noncomputable def vars (G : SimpleGraph V) (e : Fin 3 → V) (i : Fin 3) (S : Finset V) :
    Finset (V × Fin 3) :=
  (Finset.univ.biUnion fun c => (chosen G e c).image fun v => (v, c)) ∪
    ((Finset.univ.erase i).biUnion fun c => ((interior G e \ S).filter fun y =>
      ¬∃ v ∈ chosen G e c, G.Adj v y).image fun y => (y, c)) ∪ S.image fun x => (x, i)

theorem card_vars (sq : NoSquare G) (i : Fin 3) {S : Finset V} (hS : S ⊆ interior G e)
    (hfree : ∀ x ∈ S, ∀ c, c ≠ i → ∀ v ∈ chosen G e c, ¬G.Adj v x) :
    (vars G e i S).card + ff G e i + S.card ≤
      ∑ c, (chosen G e c).card + 2 * (interior G e).card := by
  have h1 : ff G e i ≤ ∑ c ∈ Finset.univ.erase i,
      ((interior G e \ S).filter fun y => ∃ v ∈ chosen G e c, G.Adj v y).card := by
    unfold ff
    refine Finset.sum_le_sum fun c hc => ?_
    unfold F inn
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, ← Finset.sum_sdiff hS]
    have h2 : ∑ x ∈ S, ∑ v ∈ chosen G e c, (if G.Adj v x then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun v hv =>
        if_neg (hfree x hx c (Finset.ne_of_mem_erase hc) v hv)
    rw [h2, add_zero]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [← Finset.card_filter]
    by_cases h : ∃ v ∈ chosen G e c, G.Adj v y
    · rw [if_pos h, Finset.card_le_one]
      intro v hv v' hv'
      rw [Finset.mem_filter] at hv hv'
      have m := mem_plane.1 (chosen_sub hv.1)
      have m' := mem_plane.1 (chosen_sub hv'.1)
      rcases sq (e c) v y v' m.1 hv.2 hv'.2.symm m'.1.symm with h3 | h3
      · exact absurd h3.symm ((mem_interior.1 (Finset.mem_sdiff.1 hy).1).1 c)
      · exact h3
    · rw [if_neg h, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun v hv h' => h ⟨v, hv, h'⟩
  have h3 : ∑ c ∈ Finset.univ.erase i,
        ((interior G e \ S).filter fun y => ∃ v ∈ chosen G e c, G.Adj v y).card +
      ∑ c ∈ Finset.univ.erase i,
        ((interior G e \ S).filter fun y => ¬∃ v ∈ chosen G e c, G.Adj v y).card =
      2 * (interior G e \ S).card := by
    rw [← Finset.sum_add_distrib]
    simp only [Finset.card_filter_add_card_filter_not]
    simp
  have h4 := Finset.card_sdiff_of_subset hS
  have h5 := Finset.card_le_card hS
  have h6 : (vars G e i S).card ≤ ∑ c, (chosen G e c).card + ∑ c ∈ Finset.univ.erase i,
        ((interior G e \ S).filter fun y => ¬∃ v ∈ chosen G e c, G.Adj v y).card + S.card := by
    unfold vars
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ?_ ?_)) Finset.card_image_le)
    · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c _ => Finset.card_image_le)
    · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c _ => Finset.card_image_le)
  omega

/-- The value of a variable at the given rays. -/
noncomputable def val (G : SimpleGraph V) (e : Fin 3 → V) (i : Fin 3) (S : Finset V)
    (u : V → Fin 3 → ℝ) (q : V × Fin 3) : ℝ :=
  if q.1 ∈ S then u q.1 (oth i (i + 1)) / u q.1 (i + 1)
  else if q.1 ∈ interior G e then u q.1 (oth i q.2) / u q.1 i
  else u q.1 (fst i q.2) / u q.1 (oth (fst i q.2) q.2)

section Chart
variable (W : Finset (V × Fin 3)) (a : V × Fin 3 → ℝ)

noncomputable def var (q : V × Fin 3) : MvPolynomial W ℚ := if h : q ∈ W then X ⟨q, h⟩ else 0

theorem var_deg (q : V × Fin 3) : (var W q).totalDegree ≤ 1 := by
  unfold var; split_ifs
  · exact (totalDegree_X _).le
  · simp

theorem var_val {q : V × Fin 3} (h : q ∈ W) : aeval (fun w : W => a w) (var W q) = a q := by
  unfold var; rw [dif_pos h, aeval_X]

/-- What is asked of the polynomials of a ray outside `S`. -/
structure Lin (G : SimpleGraph V) (e : Fin 3 → V) (i : Fin 3) (u : V → Fin 3 → ℝ) (v : V)
    (φ : Fin 3 → MvPolynomial W ℚ) : Prop where
  deg : ∀ c, (φ c).totalDegree ≤ 1
  value : ∃ s : ℝ, s ≠ 0 ∧ ∀ c, aeval (fun w : W => a w) (φ c) = s * u v c
  simple : φ i = 0 ∨ φ i = 1 ∨ ∃ c, c ≠ i ∧ v ∈ chosen G e c
  axis : ∀ b, v = e b → ∀ c, φ c = if c = b then 1 else 0

/-- What is asked of the polynomials of a member of `S`. -/
structure Quad (i : Fin 3) (u : V → Fin 3 → ℝ) (v : V) (φ : Fin 3 → MvPolynomial W ℚ) : Prop where
  deg : ∀ c, c ≠ i → (φ c).totalDegree ≤ 1
  degi : (φ i).totalDegree ≤ 2
  value : ∃ s : ℝ, s ≠ 0 ∧ ∀ c, aeval (fun w : W => a w) (φ c) = s * u v c

end Chart

theorem plane_val {u : V → Fin 3 → ℝ} (sq : NoSquare G) (he : Frame G e) (hu : InFrame G e u)
    {c : Fin 3} {v : V} (hv : v ∈ plane G e c) : u v c = 0 ∧ ∀ b, b ≠ c → u v b ≠ 0 := by
  have h := mem_plane.1 hv
  refine ⟨(hu.zero_iff h.2 c).1 h.1, fun b hb h0 => hb ?_⟩
  exact plane_index sq he ((hu.zero_iff h.2 b).2 h0) h.1 h.2

theorem interior_val {u : V → Fin 3 → ℝ} (hu : InFrame G e u) {v : V} (hv : v ∈ interior G e)
    (b : Fin 3) : u v b ≠ 0 := by
  have h := mem_interior.1 hv
  exact fun h0 => h.2 b ((hu.zero_iff h.1 b).2 h0)

theorem not_interior_of_plane {c : Fin 3} {v : V} (hv : v ∈ plane G e c) : v ∉ interior G e :=
  fun h => (mem_interior.1 h).2 c (mem_plane.1 hv).1

theorem exists_lin (sq : NoSquare G) (he : Frame G e) {u : V → Fin 3 → ℝ} (hu : InFrame G e u)
    (i : Fin 3) {S : Finset V} (hS : S ⊆ interior G e) {v : V} (hvS : v ∉ S) :
    ∃ φ, Lin (vars G e i S) (val G e i S u) G e i u v φ := by
  have degC : ∀ r : ℚ, (C r : MvPolynomial (vars G e i S) ℚ).totalDegree ≤ 1 := by
    intro r; rw [totalDegree_C]; exact zero_le_one
  have deg0 : (0 : MvPolynomial (vars G e i S) ℚ).totalDegree ≤ 1 := by simp
  have deg1 : (1 : MvPolynomial (vars G e i S) ℚ).totalDegree ≤ 1 := by simp
  have chosen_var : ∀ c, ∀ w ∈ chosen G e c, aeval (fun q : vars G e i S => val G e i S u q)
      (var (vars G e i S) (w, c)) = u w (fst i c) / u w (oth (fst i c) c) := by
    intro c w hw
    have h1 := not_interior_of_plane (chosen_sub hw)
    rw [var_val _ (val G e i S u)]
    · unfold val; rw [if_neg (fun h => h1 (hS h)), if_neg h1]
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2
        ⟨c, Finset.mem_univ _, Finset.mem_image_of_mem _ hw⟩))
  by_cases h1 : ∃ a, v = e a
  · obtain ⟨a, rfl⟩ := h1
    refine ⟨fun b => if b = a then 1 else 0, fun c => ?_, ⟨(u (e a) a)⁻¹, inv_ne_zero (hu.on a),
      fun c => ?_⟩, ?_, fun b hb c => by
        have : a = b := by by_contra h; exact (he a b h).ne hb
        rw [this]⟩
    · (try dsimp only); split_ifs
      · exact deg1
      · exact deg0
    · (try dsimp only); split_ifs with h
      · subst h; rw [map_one, inv_mul_cancel₀ (hu.on c)]
      · rw [map_zero, hu.off a c h, mul_zero]
    · by_cases h : i = a
      · exact Or.inr (Or.inl (if_pos h))
      · exact Or.inl (if_neg h)
  push Not at h1
  by_cases h2 : v ∈ interior G e
  · -- interiors outside `S`
    have key : ∀ b, b ≠ i → ∃ p : MvPolynomial (vars G e i S) ℚ, p.totalDegree ≤ 1 ∧
        aeval (fun q : vars G e i S => val G e i S u q) p = u v b / u v i := by
      intro b hb
      obtain ⟨o1, o2, o3⟩ := oth_ne i b hb
      by_cases h3 : ∃ w ∈ chosen G e (oth i b), G.Adj w v
      · obtain ⟨w, hw, hwv⟩ := h3
        refine ⟨-var _ (w, oth i b), by rw [totalDegree_neg]; exact var_deg _ _, ?_⟩
        rw [map_neg, chosen_var _ w hw]
        have h4 : fst i (oth i b) = i := by unfold fst; rw [if_neg o1]
        have h5 := plane_val sq he hu (chosen_sub hw)
        have h6 := ((hu.adj _ _).1 hwv).2
        rw [sum_oth _ i b hb, h5.1] at h6
        rw [h4, o3]
        have h7 := h5.2 b o2.symm
        have h8 := interior_val hu h2 i
        field_simp
        linear_combination -h6
      · refine ⟨var _ (v, oth i b), var_deg _ _, ?_⟩
        rw [var_val _ (val G e i S u)]
        · unfold val; rw [if_neg hvS, if_pos h2, o3]
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
            ⟨oth i b, Finset.mem_erase.2 ⟨o1, Finset.mem_univ _⟩, Finset.mem_image_of_mem _ ?_⟩))
          exact Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨h2, hvS⟩, h3⟩
    choose! p hp hp' using key
    have h8 := interior_val hu h2 i
    refine ⟨fun b => if b = i then 1 else p b, fun c => ?_, ⟨(u v i)⁻¹, inv_ne_zero h8,
      fun c => ?_⟩, Or.inr (Or.inl (if_pos rfl)), fun b hb => absurd hb (h1 b)⟩
    · (try dsimp only); split_ifs with h
      · exact deg1
      · exact hp c h
    · (try dsimp only); split_ifs with h
      · subst h; rw [map_one, inv_mul_cancel₀ h8]
      · rw [hp' c h]; ring
  · -- plane rays
    have h3 : ∃ c, v ∈ plane G e c := by
      rw [mem_interior] at h2
      push Not at h2
      obtain ⟨c, hc⟩ := h2 h1
      exact ⟨c, mem_plane.2 ⟨hc, h1⟩⟩
    obtain ⟨c, hc⟩ := h3
    have hv := plane_val sq he hu hc
    have f1 := fst_ne i c
    obtain ⟨o1, o2, o3⟩ := oth_ne (fst i c) c f1.symm
    have hall := oth_all (fst i c) c
    by_cases h4 : v ∈ chosen G e c
    · have hne := hv.2 _ o2
      refine ⟨fun b => if b = c then 0 else if b = fst i c then var _ (v, c) else 1, fun b => ?_,
        ⟨(u v (oth (fst i c) c))⁻¹, inv_ne_zero hne, fun b => ?_⟩, ?_, fun b hb => absurd hb (h1 b)⟩
      · (try dsimp only); split_ifs
        · exact deg0
        · exact var_deg _ _
        · exact deg1
      · (try dsimp only); split_ifs with h h'
        · subst h; rw [map_zero, hv.1, mul_zero]
        · subst h'; rw [chosen_var c v h4]; ring
        · rcases hall b f1.symm with h5 | h5 | h5
          · exact absurd h5 h'
          · exact absurd h5 h
          · subst h5; rw [map_one, inv_mul_cancel₀ hne]
      · by_cases h : i = c
        · exact Or.inl (if_pos h)
        · exact Or.inr (Or.inr ⟨c, Ne.symm h, h4⟩)
    · obtain ⟨w, hw, hvw, -⟩ := exists_mate (e := e) sq (Finset.mem_sdiff.2 ⟨hc, h4⟩)
      have hw' := plane_val sq he hu (chosen_sub hw)
      have hne := hv.2 _ f1
      refine ⟨fun b => if b = c then 0 else if b = fst i c then 1 else -var _ (w, c), fun b => ?_,
        ⟨(u v (fst i c))⁻¹, inv_ne_zero hne, fun b => ?_⟩, ?_, fun b hb => absurd hb (h1 b)⟩
      · (try dsimp only); split_ifs
        · exact deg0
        · exact deg1
        · rw [totalDegree_neg]; exact var_deg _ _
      · (try dsimp only); split_ifs with h h'
        · subst h; rw [map_zero, hv.1, mul_zero]
        · subst h'; rw [map_one, inv_mul_cancel₀ hne]
        · rcases hall b f1.symm with h5 | h5 | h5
          · exact absurd h5 h'
          · exact absurd h5 h
          · subst h5
            rw [map_neg, chosen_var c w hw]
            have h6 := ((hu.adj _ _).1 hvw).2
            rw [sum_oth _ (fst i c) c f1.symm, hv.1] at h6
            have h7 := hw'.2 _ o2
            field_simp
            linear_combination -h6
      · by_cases h : i = c
        · exact Or.inl (if_pos h)
        · refine Or.inr (Or.inl ?_)
          have : fst i c = i := by unfold fst; rw [if_neg (Ne.symm h)]
          (try dsimp only)
          rw [if_neg h, if_pos this.symm]

theorem succ_ne : ∀ i : Fin 3, i + 1 ≠ i := by decide

theorem exists_quad {u : V → Fin 3 → ℝ} (hu : InFrame G e u) (i : Fin 3) {S : Finset V}
    (hS : S ⊆ interior G e) {v w : V} (hv : v ∈ S) (hw : w ∈ interior G e) (hvw : G.Adj v w)
    {ψ : Fin 3 → MvPolynomial (vars G e i S) ℚ}
    (hψ : Lin (vars G e i S) (val G e i S u) G e i u w ψ) :
    ∃ φ, Quad (vars G e i S) (val G e i S u) i u v φ := by
  set j := i + 1 with hj
  have hji : j ≠ i := succ_ne i
  obtain ⟨o1, o2, o3⟩ := oth_ne i j hji
  set k := oth i j with hk
  have vj := interior_val hu (hS hv) j
  have wi := interior_val hu hw i
  let x : MvPolynomial (vars G e i S) ℚ := var _ (v, i)
  have xv : aeval (fun q : vars G e i S => val G e i S u q) x = u v k / u v j := by
    rw [var_val _ (val G e i S u)]
    · unfold val; rw [if_pos hv]
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)
  have simple : ψ i = 1 := by
    rcases hψ.simple with h | h | ⟨c, -, h⟩
    · obtain ⟨s, hs, h2⟩ := hψ.value
      have h3 := h2 i
      rw [h, map_zero] at h3
      exact absurd h3.symm (mul_ne_zero hs wi)
    · exact h
    · exact absurd hw (not_interior_of_plane (chosen_sub h))
  obtain ⟨s, hs, hval⟩ := hψ.value
  have hs1 : s * u w i = 1 := by rw [← hval i, simple, map_one]
  refine ⟨fun b => if b = i then -(ψ j + x * ψ k) else if b = j then 1 else x, fun c hc => ?_, ?_,
    ⟨(u v j)⁻¹, inv_ne_zero vj, fun c => ?_⟩⟩
  · (try dsimp only); rw [if_neg hc]; split_ifs
    · simp
    · exact var_deg _ _
  · (try dsimp only); rw [if_pos rfl, totalDegree_neg]
    refine (totalDegree_add _ _).trans (max_le ((hψ.deg j).trans (by norm_num)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have h1 : x.totalDegree ≤ 1 := var_deg _ _
    have h2 := hψ.deg k
    omega
  · (try dsimp only)
    split_ifs with h h'
    · subst h
      rw [map_neg, map_add, map_mul, xv, hval, hval]
      have h6 := ((hu.adj _ _).1 hvw).2
      rw [sum_oth _ c j hji] at h6
      field_simp
      linear_combination (-s) * h6 + u v c * hs1
    · subst h'; rw [map_one, inv_mul_cancel₀ vj]
    · rcases oth_all i j c hji with h5 | h5 | h5
      · exact absurd h5 h
      · exact absurd h5 h'
      · subst h5; rw [xv]; ring

/-- **The chart.**  Every ray is a polynomial in at most `N` variables and every right angle an
equation of degree at most two. -/
theorem chart (hG : Hyp G) (he : Frame G e) {u : V → Fin 3 → ℝ} (hu : InFrame G e u)
    (i : Fin 3) {S : Finset V} (hS : S ⊆ interior G e)
    (hind : ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y)
    (hfree : ∀ x ∈ S, ∀ c, c ≠ i → ∀ v ∈ chosen G e c, ¬G.Adj v x) :
    ∃ (W : Finset (V × Fin 3)) (Φ : V → Fin 3 → MvPolynomial W ℚ) (a : W → ℝ),
      W.card + ff G e i + S.card ≤ ∑ c, (chosen G e c).card + 2 * (interior G e).card ∧
      (∀ v w, G.Adj v w → (∑ c, Φ v c * Φ w c).totalDegree ≤ 2) ∧
      (∀ v, ∃ s : ℝ, s ≠ 0 ∧ ∀ c, aeval a (Φ v c) = s * u v c) ∧
      ∀ b c, Φ (e b) c = if c = b then 1 else 0 := by
  have hlin : ∀ v, ∃ φ, v ∉ S → Lin (vars G e i S) (val G e i S u) G e i u v φ := by
    intro v
    by_cases h : v ∈ S
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨φ, hφ⟩ := exists_lin hG.sq he hu i hS h
      exact ⟨φ, fun _ => hφ⟩
  choose L hL using hlin
  have hquad : ∀ v, ∃ φ, v ∈ S → Quad (vars G e i S) (val G e i S u) i u v φ := by
    intro v
    by_cases h : v ∈ S
    · obtain ⟨w, hw, hvw⟩ := interior_neighbour hG he (hS h)
      have hwS : w ∉ S := fun h' => hind v h w h' hvw
      obtain ⟨φ, hφ⟩ := exists_quad hu i hS h hw hvw (hL w hwS)
      exact ⟨φ, fun _ => hφ⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Q hQ using hquad
  let Φ : V → Fin 3 → MvPolynomial (vars G e i S) ℚ := fun v => if v ∈ S then Q v else L v
  have pS : ∀ v, v ∈ S → Φ v = Q v := fun v h => if_pos h
  have pL : ∀ v, v ∉ S → Φ v = L v := fun v h => if_neg h
  have one : ∀ v w, G.Adj v w → w ∉ S → (∑ c, Φ v c * Φ w c).totalDegree ≤ 2 := by
    intro v w h hw
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun c _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [pL w hw]
    have h1 := (hL w hw).deg c
    by_cases hv : v ∈ S
    · rw [pS v hv]
      by_cases hc : c = i
      · subst hc
        have h2 := (hQ v hv).degi
        have h3 : (L w c).totalDegree = 0 := by
          rcases (hL w hw).simple with h3 | h3 | ⟨d, hd, h3⟩
          · rw [h3]; simp
          · rw [h3]; simp
          · exact absurd h.symm (hfree v hv d hd w h3)
        omega
      · have := (hQ v hv).deg c hc; omega
    · rw [pL v hv]
      have := (hL v hv).deg c; omega
  refine ⟨vars G e i S, Φ, fun q => val G e i S u q, card_vars hG.sq i hS hfree, fun v w h => ?_,
    fun v => ?_, fun b c => ?_⟩
  · by_cases hw : w ∈ S
    · have hv : v ∉ S := fun h' => hind v h' w hw h
      have := one w v h.symm hv
      simpa only [mul_comm] using this
    · exact one v w h hw
  · by_cases hv : v ∈ S
    · rw [pS v hv]; exact (hQ v hv).value
    · rw [pL v hv]; exact (hL v hv).value
  · have h1 : e b ∉ S := fun h => (mem_interior.1 (hS h)).1 b rfl
    rw [pL _ h1]; exact (hL _ h1).axis b rfl c

end AbsoluteDegree
