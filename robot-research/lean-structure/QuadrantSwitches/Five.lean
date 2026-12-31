import QuadrantSwitches.Count

/-! Section 3 at `t = 5`: three groups that all meet every untouched base leave at most four bases. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies

namespace QuadrantSwitches

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {p a b : E}

/-- Horizontal rays with one angle modulo 90 degrees are equal or perpendicular. -/
theorem mates_of_angle (hx : IsRays x) (hp : p ≠ 0) (X : Axes p a b) {h k : V} (hh : Horizontal x p h)
    (hk : Horizontal x p k) (e : angle p a b (x h) = angle p a b (x k)) : Mates x p h k := by
  refine ⟨hh, hk, ?_⟩
  have ph : ⟪p, x h⟫_ℝ = 0 := hh
  have s1 := side_ne p (x h)
  have s2 := side_ne p (x k)
  rcases same_residue (X.plane' hp (hh.off hx hp)) (X.plane' hp (hk.off hx hp)) e with ⟨-, h1⟩ | ⟨-, h1⟩
  · left
    have h2 : ⟪x h, a⟫_ℝ * ⟪x k, b⟫_ℝ = ⟪x h, b⟫_ℝ * ⟪x k, a⟫_ℝ := by
      apply mul_left_cancel₀ (mul_ne_zero s1 s2); linear_combination h1
    have pd : ⟪p, ⟪x h, a⟫_ℝ • b - ⟪x h, b⟫_ℝ • a⟫_ℝ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, X.pa, X.pb]; ring
    refine ray_unique hx hp (d := ⟪x h, a⟫_ℝ • b - ⟪x h, b⟫_ℝ • a) (fun r hr => ?_) hh ?_ hk ?_
    · rw [hr, real_inner_smul_right] at pd
      have r0 := (mul_eq_zero.1 pd).resolve_right fun q => hp (inner_self_eq_zero.1 q)
      rw [r0, zero_smul] at hr
      apply X.plane hp (hh.off hx hp)
      have e1 := congrArg (fun z => ⟪z, b⟫_ℝ) hr
      have e2 := congrArg (fun z => ⟪z, a⟫_ℝ) hr
      have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact X.ab
      simp only [inner_sub_left, real_inner_smul_left, X.ab, ba, real_inner_self_eq_norm_sq, X.norm_a, X.norm_b,
        inner_zero_left] at e1 e2
      constructor <;> linarith
    · rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm (x h) b, real_inner_comm (x h) a]; ring
    · rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm (x k) b, real_inner_comm (x k) a]
      linear_combination h2
  · right
    show ⟪x h, x k⟫_ℝ = 0
    rw [X.inner hp, ph]
    have h2 : ⟪x h, a⟫_ℝ * ⟪x k, a⟫_ℝ + ⟪x h, b⟫_ℝ * ⟪x k, b⟫_ℝ = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero s1 s2); linear_combination h1
    linear_combination h2

/-- "The positive lengths are therefore determined." -/
theorem lengths {l₁ l₂ l₃ z₁ z₂ z₃ w₁ w₂ w₃ : ℝ} (a1 : 0 < l₁) (a2 : 0 < l₂) (a3 : 0 < l₃) (b1 : 0 < z₁) (b2 : 0 < z₂)
    (b3 : 0 < z₃) (c1 : 0 < w₁) (e12 : l₁ * l₂ * (z₁ * z₂) = w₁ * w₂)
    (e13 : l₁ * l₃ * (z₁ * z₃) = w₁ * w₃) (e23 : l₂ * l₃ * (z₂ * z₃) = w₂ * w₃) : w₁ = l₁ * z₁ := by
  have h : 0 < l₂ * l₃ * (z₂ * z₃) := by positivity
  have h1 : w₁ ^ 2 = (l₁ * z₁) ^ 2 := by
    apply mul_right_cancel₀ h.ne'
    calc w₁ ^ 2 * (l₂ * l₃ * (z₂ * z₃)) = (w₁ * w₂) * (w₁ * w₃) := by rw [e23]; ring
      _ = _ := by rw [← e12, ← e13]; ring
  exact (pow_left_inj₀ c1.le (by positivity) two_ne_zero).1 h1

/-- Three pairwise perpendicular active vectors are determined up to a factor by their quadrants and angles modulo 90
degrees. -/
theorem same_line (hp : p ≠ 0) (X : Axes p a b) {u u' : Fin 3 → E}
    (hu : ∀ i, ⟪p, u i⟫_ℝ ≠ 0 ∧ ∀ r : ℝ, u i ≠ r • p) (hu' : ∀ i, ⟪p, u' i⟫_ℝ ≠ 0 ∧ ∀ r : ℝ, u' i ≠ r • p)
    (o : ∀ i j, i ≠ j → ⟪u i, u j⟫_ℝ = 0) (o' : ∀ i j, i ≠ j → ⟪u' i, u' j⟫_ℝ = 0)
    (q : ∀ i, quadrant p a b (u i) = quadrant p a b (u' i)) (g : ∀ i, angle p a b (u i) = angle p a b (u' i)) (i : Fin 3) :
    ∃ r : ℝ, u' i = r • u i := by
  choose l l0 la lb using fun i => same_dir (X.plane' hp (hu i).2) (X.plane' hp (hu' i).2) (q i) (g i)
  have N : 0 < ‖p‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hp)
  have ne : (‖p‖⁻¹) ^ 2 ≠ 0 := by positivity
  have e : ∀ i j, i ≠ j → l i * l j * ((side p (u i) * ⟪p, u i⟫_ℝ) * (side p (u j) * ⟪p, u j⟫_ℝ)) =
      (side p (u' i) * ⟪p, u' i⟫_ℝ) * (side p (u' j) * ⟪p, u' j⟫_ℝ) := by
    intro i j n
    have h1 := o i j n
    have h2 := o' i j n
    rw [X.inner hp] at h1 h2
    apply mul_left_cancel₀ ne
    linear_combination l i * l j * side p (u i) * side p (u j) * h1 - side p (u' i) * side p (u' j) * h2
      + (side p (u' j) * ⟪u' j, a⟫_ℝ) * la i + (side p (u' j) * ⟪u' j, b⟫_ℝ) * lb i
      + (l i * side p (u i) * ⟪u i, a⟫_ℝ) * la j + (l i * side p (u i) * ⟪u i, b⟫_ℝ) * lb j
  obtain ⟨j, k, ij, ik, jk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by revert i; decide
  have key := lengths (l0 i) (l0 j) (l0 k) (side_pos (hu i).1) (side_pos (hu j).1) (side_pos (hu k).1)
    (side_pos (hu' i).1) (e i j ij) (e i k ik) (e j k jk)
  have s := side_ne p (u' i)
  have la := la i
  have lb := lb i
  refine ⟨l i * side p (u i) / side p (u' i), ?_⟩
  have F := X.frame hp
  have f : ∀ c, side p (u' i) * ⟪u' i, c⟫_ℝ = l i * (side p (u i) * ⟪u i, c⟫_ℝ) →
      ⟪u' i, c⟫_ℝ = l i * side p (u i) / side p (u' i) * ⟪u i, c⟫_ℝ := by
    intro c h; field_simp; linear_combination h
  have cc := f (‖p‖⁻¹ • p) (by
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm, real_inner_comm p (u i)]
    linear_combination ‖p‖⁻¹ * key)
  have ca := f a la
  have cb := f b lb
  generalize l i * side p (u i) / side p (u' i) = r at ca cb cc
  rw [F.repr (u' i), ca, cb, cc]
  conv_rhs => rw [F.repr (u i)]
  simp only [smul_add, smul_smul, mul_assoc]

theorem sorted_eq {a b c a' b' c' r s t : ℝ} (h1 : a < b) (h2 : b < c) (h1' : a' < b') (h2' : b' < c')
    (e : ({a, b, c} : Finset ℝ) = {r, s, t}) (e' : ({a', b', c'} : Finset ℝ) = {r, s, t}) :
    a = a' ∧ b = b' ∧ c = c' := by
  have h : ({a, b, c} : Finset ℝ) = {a', b', c'} := e.trans e'.symm
  have m : ∀ z, z ∈ ({a, b, c} : Finset ℝ) ↔ z ∈ ({a', b', c'} : Finset ℝ) := fun z => by rw [h]
  simp only [Finset.mem_insert, Finset.mem_singleton] at m
  have ma := (m a).1 (Or.inl rfl)
  have mb := (m b).1 (Or.inr (Or.inl rfl))
  have mc := (m c).1 (Or.inr (Or.inr rfl))
  have ma' := (m a').2 (Or.inl rfl)
  have mc' := (m c').2 (Or.inr (Or.inr rfl))
  have e1 : a = a' := le_antisymm (by rcases ma' with h | h | h <;> linarith) (by rcases ma with h | h | h <;> linarith)
  have e2 : c = c' := le_antisymm (by rcases mc with h | h | h <;> linarith) (by rcases mc' with h | h | h <;> linarith)
  refine ⟨e1, ?_, e2⟩
  rcases mb with h | h | h
  · linarith
  · exact h
  · linarith

/-- A base without a ray in quadrant `j`: its rays lie in the next three quadrants, and the angle modulo 90 degrees
increases from each to the next. -/
theorem ordered [Fintype V] (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (X : Axes p a b) {t : Finset V} (ht : t ∈ untouched x T p)
    {j : ZMod 4} (hj : ∀ u ∈ t, quadrant p a b (x u) ≠ j) : ∃ e : Fin 3 → V, (∀ i, e i ∈ t) ∧
      (∀ i i', i ≠ i' → Orth x (e i) (e i')) ∧ quadrant p a b (x (e 0)) = j + 1 ∧ quadrant p a b (x (e 1)) = j + 2 ∧
      quadrant p a b (x (e 2)) = j + 3 ∧ angle p a b (x (e 0)) < angle p a b (x (e 1)) ∧
      angle p a b (x (e 1)) < angle p a b (x (e 2)) ∧ t = {e 0, e 1, e 2} := by
  let k : V → ZMod 4 := fun u => quadrant p a b (x u)
  have prop : Proper x p k := fun u w hu hw o => (geo_obtuse hp X hu hw o).1
  have bs := hT t (mem_untouched.1 ht).1
  have hc : (t.image k).card = 3 := by
    rw [Finset.card_image_of_injOn fun u hu w hw e => three_colours hx hT prop ht hu hw e]; exact bs.2
  have im : t.image k = Finset.univ.erase j := by
    refine Finset.eq_of_subset_of_card_le (fun q hq => ?_) (by rw [hc, Finset.card_erase_of_mem (Finset.mem_univ j)]; rfl)
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hq
    exact Finset.mem_erase.2 ⟨hj u hu, Finset.mem_univ _⟩
  have z : ∀ j : ZMod 4, j + 1 ≠ j ∧ j + 2 ≠ j ∧ j + 3 ≠ j ∧ j + 1 ≠ j + 2 ∧ j + 1 ≠ j + 3 ∧ j + 2 ≠ j + 3 ∧
    j + 2 = j + 1 + 1 ∧ j + 3 = j + 2 + 1 := by decide
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8⟩ := z j
  have get : ∀ q, q ≠ j → ∃ u ∈ t, k u = q := fun q hq =>
    Finset.mem_image.1 (by rw [im]; exact Finset.mem_erase.2 ⟨hq, Finset.mem_univ _⟩)
  obtain ⟨u, hu, eu⟩ := get _ z1
  obtain ⟨v, hv, ev⟩ := get _ z2
  obtain ⟨w, hw, ew⟩ := get _ z3
  have uv : u ≠ v := by rintro rfl; exact z4 (eu.symm.trans ev)
  have uw : u ≠ w := by rintro rfl; exact z5 (eu.symm.trans ew)
  have vw : v ≠ w := by rintro rfl; exact z6 (ev.symm.trans ew)
  have ac := fun {u} (hu : u ∈ t) => active_of_untouched hx hT ht hu
  have te : t = {u, v, w} := by
    symm
    refine Finset.eq_of_subset_of_card_le (fun r hr => ?_) (by rw [bs.2, Finset.card_eq_three.2 ⟨_, _, _, uv, uw, vw, rfl⟩])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> assumption
  refine ⟨![u, v, w], ?_, ?_, eu, ev, ew, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> assumption
  · intro i i' n
    refine base_orth bs ?_ ?_ ?_
    · fin_cases i <;> assumption
    · fin_cases i' <;> assumption
    · fin_cases i <;> fin_cases i' <;> first | exact absurd rfl n | exact uv | exact uw | exact vw | exact uv.symm | exact uw.symm | exact vw.symm
  · exact (geo_obtuse hp X (ac hu) (ac hv) (base_orth bs hu hv uv)).2 (ev.trans (z7.trans (congrArg (· + 1) eu.symm)))
  · exact (geo_obtuse hp X (ac hv) (ac hw) (base_orth bs hv hw vw)).2 (ew.trans (z8.trans (congrArg (· + 1) ev.symm)))
  · exact te

/-- **Three groups that all meet every untouched base leave at most four untouched bases** (any `t`; only right angles
are used, not the hypothesis on `v`).  The groups are given by three horizontal rays, no two of them equal or perpendicular. -/
theorem three_groups [Fintype V] (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (h : Fin 3 → V)
    (hor : ∀ i, Horizontal x p (h i)) (hn : ∀ i j, i ≠ j → ¬Mates x p (h i) (h j))
    (H : ∀ i, ∀ t ∈ untouched x T p, ∃ u ∈ t, u ∈ around x p (h i)) : (untouched x T p).card ≤ 4 := by
  obtain ⟨a, b, X⟩ := exists_axes hp
  let ρ : V → ℝ := fun u => angle p a b (x u)
  let k : V → ZMod 4 := fun u => quadrant p a b (x u)
  have hρ : ∀ i, ∀ u ∈ around x p (h i), ρ u = ρ (h i) := by
    rintro i u ⟨h1, h', m, o⟩
    refine (geo_right hx hp X m.2.1 (Or.inr h1) o).2.symm.trans ?_
    rcases m.2.2 with e | o'
    · rw [e]
    · exact (geo_right hx hp X (hor i) (Or.inl m.2.1) o').2.symm
  have dif : ∀ i j, i ≠ j → ρ (h i) ≠ ρ (h j) := fun i j n e => hn i j n (mates_of_angle hx hp X (hor i) (hor j) e)
  -- the angles of a base
  have img : ∀ t ∈ untouched x T p, t.image ρ = {ρ (h 0), ρ (h 1), ρ (h 2)} := by
    intro t ht
    symm
    refine Finset.eq_of_subset_of_card_le (fun r hr => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      obtain ⟨i, rfl⟩ : ∃ i, r = ρ (h i) := by rcases hr with e | e | e <;> exact ⟨_, e⟩
      obtain ⟨u, hu, hg⟩ := H i t ht
      exact Finset.mem_image.2 ⟨u, hu, hρ i u hg⟩
    · rw [Finset.card_eq_three.2 ⟨_, _, _, dif 0 1 (by decide), dif 0 2 (by decide), dif 1 2 (by decide), rfl⟩]
      exact Finset.card_image_le.trans (hT t (mem_untouched.1 ht).1).2.le
  have ord : ∀ t ∈ untouched x T p, ∀ j, (∀ u ∈ t, k u ≠ j) → ∃ e : Fin 3 → V, (∀ i, e i ∈ t) ∧
      (∀ i i', i ≠ i' → Orth x (e i) (e i')) ∧ k (e 0) = j + 1 ∧ k (e 1) = j + 2 ∧ k (e 2) = j + 3 ∧
      ρ (e 0) < ρ (e 1) ∧ ρ (e 1) < ρ (e 2) ∧ ({ρ (e 0), ρ (e 1), ρ (e 2)} : Finset ℝ) = {ρ (h 0), ρ (h 1), ρ (h 2)} := by
    intro t ht j hj
    obtain ⟨e, h1, h2, h3, h4, h5, h6, h7, te⟩ := ordered hx hT hp X ht hj
    refine ⟨e, h1, h2, h3, h4, h5, h6, h7, ?_⟩
    rw [← img t ht]
    conv_rhs => rw [te]
    simp
  have miss : ∀ t ∈ untouched x T p, ∃ j, ∀ u ∈ t, k u ≠ j := by
    intro t ht
    by_contra! c
    have : (Finset.univ : Finset (ZMod 4)) ⊆ t.image k := fun j _ => by
      obtain ⟨u, hu, e⟩ := c j; exact Finset.mem_image.2 ⟨u, hu, e⟩
    have := (Finset.card_le_card this).trans Finset.card_image_le
    rw [(hT t (mem_untouched.1 ht).1).2] at this
    exact absurd this (by decide)
  choose! m hm using miss
  have inj : ∀ t ∈ untouched x T p, ∀ t' ∈ untouched x T p, m t = m t' → t = t' := by
    intro t ht t' ht' e
    obtain ⟨u, hu, o, k0, k1, k2, l1, l2, s⟩ := ord t ht _ (hm t ht)
    obtain ⟨u', hu', o', k0', k1', k2', l1', l2', s'⟩ := ord t' ht' _ (hm t' ht')
    obtain ⟨g0, g1, g2⟩ := sorted_eq l1 l2 l1' l2' s s'
    rw [← e] at k0' k1' k2'
    have sl := same_line hp X (u := fun i => x (u i)) (u' := fun i => x (u' i))
      (fun i => active_of_untouched hx hT ht (hu i)) (fun i => active_of_untouched hx hT ht' (hu' i))
      o o' (fun i => by
        fin_cases i
        · exact k0.trans k0'.symm
        · exact k1.trans k1'.symm
        · exact k2.trans k2'.symm)
      (fun i => by
        fin_cases i
        · exact g0
        · exact g1
        · exact g2)
    have same : ∀ i, u i = u' i := by
      intro i
      by_contra n
      obtain ⟨r, hr⟩ := sl i
      exact hx.not_parallel _ _ n r hr
    have n01 : u 0 ≠ u 1 := orth_ne hx (o 0 1 (by decide))
    exact base_ext hx (hT t (mem_untouched.1 ht).1) (hT t' (mem_untouched.1 ht').1) n01 (hu 0) (hu 1)
      (by rw [same 0]; exact hu' 0) (by rw [same 1]; exact hu' 1)
  calc (untouched x T p).card ≤ (Finset.univ : Finset (ZMod 4)).card :=
        Finset.card_le_card_of_injOn m (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) inj
    _ = 4 := rfl

set_option linter.unusedSectionVars false

section five
variable [Fintype V]

theorem mem_used {u : V} : u ∈ usedRays x T p ↔ mult x T p u ≠ 0 := by
  unfold usedRays mult
  rw [Finset.card_ne_zero]
  simp only [Finset.mem_biUnion, id, Finset.Nonempty, Finset.mem_filter]

theorem sum_used (hT : Bases x T) : ∑ u ∈ usedRays x T p, mult x T p u = 3 * (untouched x T p).card := by
  have h : ∀ t ∈ untouched x T p, {u ∈ t | u ∈ usedRays x T p}.card = 3 := by
    intro t ht
    have : {u ∈ t | u ∈ usedRays x T p} = t := by
      ext u
      rw [Finset.mem_filter]
      exact ⟨And.left, fun hu => ⟨hu, Finset.mem_biUnion.2 ⟨t, ht, hu⟩⟩⟩
    rw [this]; exact (hT t (mem_untouched.1 ht).1).2
  rw [sum_mult, Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **At five untouched bases at most two rays occur twice.** -/
theorem two_repeated (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    (h5 : (untouched x T p).card = 5) : {u | 2 ≤ mult x T p u}.toFinset.card ≤ 2 := by
  by_contra! c
  obtain ⟨u, v, w, hu, hv, hw, uv, uw, vw⟩ := Finset.two_lt_card_iff.1 c
  simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hu hv hw
  let r : Fin 3 → V := ![u, v, w]
  have hr : ∀ i, mult x T p (r i) + 3 = (untouched x T p).card := by
    intro i
    have := mult_le hx hT hp hB (r i)
    have : 2 ≤ mult x T p (r i) := by fin_cases i <;> assumption
    omega
  have inj : ∀ i j, i ≠ j → r i ≠ r j := by
    intro i j n
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl n | exact uv | exact uw | exact vw | exact uv.symm | exact uw.symm | exact vw.symm
  choose h h' y z z' hh hh' m o1 o2 o3 o4 _ _ dy dz dz' only all using fun i => top_structure hx hT hp hB (hr i)
  have act := fun i => mult_active hx hT (by have := hr i; omega : mult x T p (r i) ≠ 0)
  have := three_groups hx hT hp h hh (fun i j n M => by
      have s : SameGroup x p (r i) (r j) := ⟨act i, act j, Or.inr ⟨h i, h j, M, o1 i, o1 j⟩⟩
      have hj := hr j
      rcases only i _ s (by omega) with e | e | e | e
      · exact inj i j n e.symm
      · have := dy i; rw [← e] at this; omega
      · have := dz i; rw [← e] at this; omega
      · have := dz' i; rw [← e] at this; omega)
    (fun i t ht => by
      obtain ⟨w, hw, s⟩ := all i t ht
      exact ⟨w, hw, (group_eq_around hx hp (hh i) (act i) (o1 i) w).1 s⟩)
  omega

/-- **Five untouched bases use at least thirteen rays.** -/
theorem thirteen (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    (h5 : (untouched x T p).card = 5) : 13 ≤ (usedRays x T p).card := by
  have h1 := sum_used (x := x) (p := p) hT
  have h2 := two_repeated hx hT hp hB h5
  have h3 : ∑ u ∈ usedRays x T p, mult x T p u ≤ ∑ u ∈ usedRays x T p, (1 + if 2 ≤ mult x T p u then 1 else 0) := by
    refine Finset.sum_le_sum fun u _ => ?_
    have := mult_le hx hT hp hB u
    split_ifs <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter] at h3
  have h4 : ((usedRays x T p).filter fun u => 2 ≤ mult x T p u).card ≤ {u | 2 ≤ mult x T p u}.toFinset.card :=
    Finset.card_le_card fun u hu => by simpa using (Finset.mem_filter.1 hu).2
  omega

/-- Four untouched bases use twelve different rays. -/
theorem twelve (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    (h4 : (untouched x T p).card = 4) : (usedRays x T p).card = 12 := by
  have h1 := sum_used (x := x) (p := p) hT
  rw [Finset.sum_congr rfl (fun u hu => by
    have := mult_le hx hT hp hB u
    have := mem_used.1 hu
    omega : ∀ u ∈ usedRays x T p, mult x T p u = 1), Finset.sum_const, smul_eq_mul, mul_one, h4] at h1
  exact h1

/-- For `t ≥ 6` the number `n` of used rays satisfies `2t + 3 ≤ (t - 4)(n - 1)`. -/
theorem used_rays (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    (h6 : 6 ≤ (untouched x T p).card) :
    2 * (untouched x T p).card + 3 ≤ ((untouched x T p).card - 4) * ((usedRays x T p).card - 1) := by
  have h1 := sum_used (x := x) (p := p) hT
  have ne : (usedRays x T p).Nonempty := by
    by_contra c; rw [Finset.not_nonempty_iff_eq_empty.1 c] at h1; rw [Finset.sum_empty] at h1; omega
  obtain ⟨u, hu, hle⟩ : ∃ u ∈ usedRays x T p, ∀ w ∈ (usedRays x T p).erase u, mult x T p w ≤ (untouched x T p).card - 4 := by
    by_cases c : ∃ u ∈ usedRays x T p, mult x T p u + 3 = (untouched x T p).card
    · obtain ⟨u, hu, e⟩ := c
      refine ⟨u, hu, fun w hw => ?_⟩
      have := mult_le hx hT hp hB w
      have : mult x T p w + 3 ≠ (untouched x T p).card := fun e' =>
        (Finset.mem_erase.1 hw).1 (top_unique hx hT hp hB h6 e' e)
      omega
    · obtain ⟨u, hu⟩ := ne
      refine ⟨u, hu, fun w hw => ?_⟩
      have := mult_le hx hT hp hB w
      have : mult x T p w + 3 ≠ (untouched x T p).card := fun e' => c ⟨w, (Finset.mem_erase.1 hw).2, e'⟩
      omega
  rw [← Finset.add_sum_erase _ _ hu] at h1
  have h2 : ∑ w ∈ (usedRays x T p).erase u, mult x T p w ≤ _ := Finset.sum_le_card_nsmul _ _ _ hle
  rw [Finset.card_erase_of_mem hu, smul_eq_mul, mul_comm] at h2
  have := mult_le hx hT hp hB u
  omega

end five

end QuadrantSwitches
