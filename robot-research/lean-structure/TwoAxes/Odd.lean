import TwoAxes.Local

/-! # Connected interior rays with an odd cycle: `[F : K] ≤ 2` (049g, section 2) -/

open scoped InnerProductSpace
open TriangleRules CosineField RealEmbeddings LocalAngles BowTies OneSide OneCut

namespace TwoAxes

variable {V : Type} {x : V → E} {v a b : V}

/-- **Alternating products along walks.**  `H` nonzero, all products on edges in `K`: on an even walk the ratio of the ends,
on an odd walk their product is in `K`. -/
theorem walk_mem {W : Type*} {G : SimpleGraph W} {K : Subfield ℝ} {H : W → ℝ} (h0 : ∀ w, H w ≠ 0)
    (he : ∀ p q, G.Adj p q → H p * H q ∈ K) : ∀ {p q : W} (w : G.Walk p q),
    (Even w.length → H p / H q ∈ K) ∧ (Odd w.length → H p * H q ∈ K) := by
  intro p q w
  induction w with
  | nil => exact ⟨fun _ => by rw [div_self (h0 _)]; exact one_mem _, fun h => by simp at h⟩
  | @cons p r q e w ih =>
    have hp := h0 p; have hr := h0 r; have hq := h0 q
    rw [SimpleGraph.Walk.length_cons]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have o : Odd w.length := by rcases Nat.even_or_odd w.length with g | g; · exact absurd h (by rw [Nat.not_even_iff_odd]; exact g.add_one)
                                  · exact g
      rw [show H p / H q = H p * H r / (H r * H q) by field_simp]; exact div_mem (he _ _ e) (ih.2 o)
    · have o : Even w.length := by rcases Nat.even_or_odd w.length with g | g; · exact g
                                   · exact absurd h (by rw [Nat.not_odd_iff_even]; exact g.add_one)
      rw [show H p * H q = H p * H r / (H r / H q) by field_simp]; exact div_mem (he _ _ e) (ih.1 o)

/-- Connected with an odd closed walk: all products of two values are in `K`. -/
theorem all_products {W : Type*} {G : SimpleGraph W} {K : Subfield ℝ} {H : W → ℝ} (h0 : ∀ w, H w ≠ 0)
    (he : ∀ p q, G.Adj p q → H p * H q ∈ K) (hc : G.Preconnected) (ho : HasOddWalk G) (p q : W) : H p * H q ∈ K := by
  obtain ⟨u, w, hw⟩ := ho
  have u2 := (walk_mem h0 he w).2 hw
  have one : ∀ p, H u * H p ∈ K := fun p => by
    obtain ⟨r⟩ := hc u p
    have := h0 u; have := h0 p
    rcases Nat.even_or_odd r.length with g | g
    · rw [show H u * H p = H u * H u / (H u / H p) by field_simp]; exact div_mem u2 ((walk_mem h0 he r).1 g)
    · exact (walk_mem h0 he r).2 g
  have := h0 u
  rw [show H p * H q = H u * H p * (H u * H q) / (H u * H u) by field_simp]
  exact div_mem (mul_mem (one p) (one q)) u2

open Polynomial in
/-- A quadratic equation that is not trivial. -/
theorem exists_quadratic {K : Subfield ℝ} {r s t T : ℝ} (hr : r ∈ K) (hs : s ∈ K) (ht : t ∈ K)
    (hn : ¬(r = 0 ∧ s = 0 ∧ t = 0)) (h : r + s * T + t * T ^ 2 = 0) :
    ∃ f : K[X], f ≠ 0 ∧ f.natDegree ≤ 2 ∧ aeval T f = 0 := by
  refine ⟨C ⟨t, ht⟩ * X ^ 2 + C ⟨s, hs⟩ * X + C ⟨r, hr⟩, fun e => hn ?_, natDegree_quadratic_le, ?_⟩
  · have c := fun n => congrArg (fun p : K[X] => ((p.coeff n : K) : ℝ)) e
    have c0 := c 0; have c1 := c 1; have c2 := c 2
    simp [coeff_X, coeff_C] at c0 c1 c2
    exact ⟨c0, c1, c2⟩
  · simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]
    show t * T ^ 2 + s * T + r = 0
    linear_combination h

/-- The active rays are connected if the interior ones are. -/
theorem outside_connected (hr : IsRays x) (hb : Base x v a b) (h3 : ThreeNeighbours x) (hc : (insideGraph x v a b).Preconnected) :
    (outside x v).Preconnected := by
  have key : ∀ p : active x v, ∃ q : inside x v a b, (outside x v).Reachable p ⟨q, inside_active hb.va q.2⟩ := fun p => by
    rcases active_cases (a := a) (b := b) p.2 with g | g
    · exact ⟨⟨p, g⟩, SimpleGraph.Reachable.refl _⟩
    · obtain ⟨y, hy, o⟩ := boundary_neighbour hr hb h3 g
      exact ⟨⟨y, hy⟩, SimpleGraph.Adj.reachable ((outside_adj hr).2 o)⟩
  intro p q
  obtain ⟨p', hp⟩ := key p
  obtain ⟨q', hq⟩ := key q
  refine hp.trans (SimpleGraph.Reachable.trans ?_ hq.symm)
  let φ : insideGraph x v a b →g outside x v := ⟨fun w => ⟨w, inside_active hb.va w.2⟩, fun h => h⟩
  exact (hc p' q').map φ

section
variable (hr : IsRays x) (hb : Base x v a b)
include hr hb

theorem not_both {w : V} (ha : Orth x a w) (hw : w ≠ v) : ¬Orth x b w := fun g => by
  have ab : a ≠ b := fun e => orth_irr hr a (by have := hb.ab; rwa [← e] at this)
  exact hw (common_unique hr ab (orth_symm ha) (orth_symm g) hb.va hb.vb)

variable {h c d m : V → ℝ} {D : ℝ} (C : Chart x v a b h c d m D)
include C

omit hr hb C in
theorem turned_inside {w : V} (hw : w ∈ inside x v a b) (S T : ℝ) : turned x a b c d m D S T w = (m w * c w, m w * d w) := by
  unfold turned; rw [ite_eq_right hw.2.2, ite_eq_right hw.2.1]

omit hr hb in
theorem dot_inside {p q : V} (hp : p ∈ inside x v a b) (hq : q ∈ inside x v a b) (S T : ℝ) :
    dotT x a b c d m D S T p q ∈ innerField x v a b := by
  unfold dotT; rw [turned_inside hp, turned_inside hq]
  exact add_mem (mul_mem (C.mc p hp) (C.mc q hq)) (mul_mem C.mem (mul_mem (C.md p hp) (C.md q hq)))

/-- All products of two heights inside `R` are in `K`. -/
theorem inside_products (hc : (insideGraph x v a b).Preconnected) (ho : HasOddWalk (insideGraph x v a b)) {p q : V}
    (hp : p ∈ inside x v a b) (hq : q ∈ inside x v a b) :
    scale x a b c d m p * h p * (scale x a b c d m q * h q) ∈ innerField x v a b := by
  have act := fun (w : inside x v a b) => inside_active hb.va w.2
  exact all_products (H := fun w : inside x v a b => scale x a b c d m w * h w) (fun w => C.height_ne hr hb (act w))
    (fun p q o => by
      show scale x a b c d m p * h p * (scale x a b c d m q * h q) ∈ _
      rw [C.heights_mul hr hb (act p).1 (act q).1 o.2]; exact neg_mem (dot_inside C p.2 q.2 _ _)) hc ho ⟨p, hp⟩ ⟨q, hq⟩

/-- **A ray of `C` with two neighbours `y`, `z` in `R` whose ratio of heights is in `K` gives `T₀ ∈ K`.** -/
theorem slope_mem {w y z : V} (hw : w ∈ boundary x v a b) (hy : y ∈ inside x v a b) (hz : z ∈ inside x v a b) (yz : y ≠ z)
    (oy : Orth x w y) (oz : Orth x w z)
    (hK : scale x a b c d m y * h y / (scale x a b c d m z * h z) ∈ innerField x v a b) : d a / c a ∈ innerField x v a b := by
  have aw := hw.1
  have ay := inside_active hb.va hy; have az := inside_active hb.va hz
  have w0 := C.height_ne hr hb aw
  have z0 := C.height_ne hr hb az
  have e1 := C.heights_mul hr hb aw.1 ay.1 oy
  have e2 := C.heights_mul hr hb aw.1 az.1 oz
  have sy : scale x a b c d m y = m y := by unfold scale; rw [ite_eq_right hy.2.2, ite_eq_right hy.2.1]
  have sz : scale x a b c d m z = m z := by unfold scale; rw [ite_eq_right hz.2.2, ite_eq_right hz.2.1]
  set r := scale x a b c d m y * h y / (scale x a b c d m z * h z) with hr'
  have hy' : m y * h y = r * (m z * h z) := by rw [← sy, ← sz, hr', div_mul_cancel₀ _ z0]
  set P := m y * c y - r * (m z * c z) with hP
  set Q := m y * d y - r * (m z * d z) with hQ
  have PK : P ∈ innerField x v a b := sub_mem (C.mc y hy) (mul_mem hK (C.mc z hz))
  have QK : Q ∈ innerField x v a b := sub_mem (C.md y hy) (mul_mem hK (C.md z hz))
  have ne : ¬(P = 0 ∧ Q = 0) := fun g => by
    have m0 := C.m0 y
    refine hr.not_parallel z y yz.symm (r * m z / m y) (C.parallel _ ?_ ?_ ?_)
    · field_simp; linear_combination hy'
    · field_simp; linear_combination g.1
    · field_simp; linear_combination g.2
  have eq : (turned x a b c d m D 1 (d a / c a) w).1 * P + D * ((turned x a b c d m D 1 (d a / c a) w).2 * Q) = 0 := by
    unfold dotT at e1 e2
    rw [turned_inside hy, sy] at e1
    rw [turned_inside hz, sz] at e2
    simp only at e1 e2
    rw [hP, hQ]
    linear_combination e1 - r * e2 - scale x a b c d m w * h w * hy'
  have D0 := C.pos.ne'
  unfold turned at eq
  split_ifs at eq with h1 h2
  · have Q0 : Q ≠ 0 := fun g => ne ⟨by simpa [g] using eq, g⟩
    rw [show d a / c a = -P / (D * Q) by
      rw [eq_div_iff (mul_ne_zero D0 Q0)]; simp only at eq; linear_combination eq]
    exact div_mem (neg_mem PK) (mul_mem C.mem QK)
  · have P0 : P ≠ 0 := fun g => ne ⟨g, by simpa [g, D0] using eq⟩
    rw [show d a / c a = Q / P by
      rw [eq_div_iff P0]; apply mul_left_cancel₀ D0; simp only at eq; linear_combination -eq]
    exact div_mem QK PK
  · exact absurd (mem_boundary.1 hw).2 (by tauto)

open Polynomial in
/-- **(4)**: two mates `w`, `w'` in one coordinate plane with neighbours `y`, `z` in `R`: a quadratic equation for `T₀`. -/
theorem quadratic_equation {w w' y z : V} (hw : w ∈ boundary x v a b) (hw' : w' ∈ boundary x v a b)
    (same : (Orth x a w ∧ Orth x a w') ∨ (Orth x b w ∧ Orth x b w')) (o : Orth x w w')
    (hy : y ∈ inside x v a b) (hz : z ∈ inside x v a b) (oy : Orth x w y) (oz : Orth x w' z)
    (hK : scale x a b c d m y * h y * (scale x a b c d m z * h z) ∈ innerField x v a b) :
    ∃ f : (innerField x v a b)[X], f ≠ 0 ∧ f.natDegree ≤ 2 ∧ aeval (d a / c a) f = 0 := by
  have aw := hw.1; have aw' := hw'.1
  have ay := inside_active hb.va hy; have az := inside_active hb.va hz
  have k0 := mul_ne_zero (C.height_ne hr hb ay) (C.height_ne hr hb az)
  have e1 := C.heights_mul hr hb aw.1 ay.1 oy
  have e2 := C.heights_mul hr hb aw'.1 az.1 oz
  have e3 := C.heights_mul hr hb aw.1 aw'.1 o
  set κ := scale x a b c d m y * h y * (scale x a b c d m z * h z) with hκ
  have main : dotT x a b c d m D 1 (d a / c a) w y * dotT x a b c d m D 1 (d a / c a) w' z +
      dotT x a b c d m D 1 (d a / c a) w w' * κ = 0 := by
    rw [hκ]
    linear_combination -(scale x a b c d m w' * h w' * (scale x a b c d m z * h z)) * e1 +
      dotT x a b c d m D 1 (d a / c a) w y * e2 + κ * e3
  have D0 := C.pos
  have m0 := C.m0 y
  have fy : 0 < (m y * c y) ^ 2 + D * (m y * d y) ^ 2 := by
    have := C.flat_pos hr ay.1
    rw [show (m y * c y) ^ 2 + D * (m y * d y) ^ 2 = m y ^ 2 * (c y ^ 2 + D * d y ^ 2) by ring]; positivity
  have c1 := C.mc y hy; have d1 := C.md y hy; have c2 := C.mc z hz; have d2 := C.md z hz
  have DK := C.mem
  unfold dotT at main
  rw [turned_inside hy, turned_inside hz] at main
  simp only at main
  set p := m y * c y
  set q := m y * d y
  set p' := m z * c z
  set q' := m z * d z
  rcases same with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have n1 := not_both hr hb h1 aw.1
    have n2 := not_both hr hb h2 aw'.1
    unfold turned at main
    rw [ite_eq_right n1, ite_eq_right n2, ite_eq_left h1, ite_eq_left h2] at main
    refine exists_quadratic (r := D * (q * q') + κ) (s := -(D * (p * q' + p' * q))) (t := D * (p * p') + D * κ)
      (add_mem (mul_mem DK (mul_mem d1 d2)) hK) (neg_mem (mul_mem DK (add_mem (mul_mem c1 d2) (mul_mem c2 d1))))
      (add_mem (mul_mem DK (mul_mem c1 c2)) (mul_mem DK hK)) ?_ ?_
    · rintro ⟨r0, s0, t0⟩
      have : κ * (p ^ 2 + D * q ^ 2) = 0 := by linear_combination q ^ 2 * t0 + p * q * s0 + p ^ 2 * r0
      exact mul_ne_zero k0 fy.ne' this
    · apply mul_left_cancel₀ D0.ne'
      simp only at main; linear_combination main
  · unfold turned at main
    rw [ite_eq_left h1, ite_eq_left h2] at main
    refine exists_quadratic (r := p * p' + κ) (s := D * (p * q' + p' * q)) (t := D ^ 2 * (q * q') + D * κ)
      (add_mem (mul_mem c1 c2) hK) (mul_mem DK (add_mem (mul_mem c1 d2) (mul_mem c2 d1)))
      (add_mem (mul_mem (pow_mem DK 2) (mul_mem d1 d2)) (mul_mem DK hK)) ?_ ?_
    · rintro ⟨r0, s0, t0⟩
      have : κ * D * (p ^ 2 + D * q ^ 2) = 0 := by linear_combination p ^ 2 * t0 - D * p * q * s0 + D ^ 2 * q ^ 2 * r0
      exact mul_ne_zero (mul_ne_zero k0 D0.ne') fy.ne' this
    · simp only at main; linear_combination main

end

/-! ### Theorem 1 -/

/-- **`R` connected with an odd closed walk, and some active ray outside `R` has two neighbours in `R`: `F = K`.** -/
theorem inner_eq_of_two [Fintype V] (hx : RayCritical x) (hb : Base x v a b) (hc : (insideGraph x v a b).Preconnected)
    (ho : HasOddWalk (insideGraph x v a b)) {w y z : V} (hw : w ∈ boundary x v a b) (hy : y ∈ inside x v a b)
    (hz : z ∈ inside x v a b) (yz : y ≠ z) (oy : Orth x w y) (oz : Orth x w z) : innerField x v a b = cosField x := by
  have hr := hx.ks.isRays
  have h3 := three_of_critical hx
  obtain ⟨h, c, d, m, D, C⟩ := exists_chart hx.ks hb
  have n := C.height_ne hr hb (inside_active hb.va hz)
  have T := slope_mem hr hb C hw hy hz yz oy oz (by
    rw [show scale x a b c d m y * h y / (scale x a b c d m z * h z) = scale x a b c d m y * h y * (scale x a b c d m z * h z) /
      (scale x a b c d m z * h z * (scale x a b c d m z * h z)) by field_simp]
    exact div_mem (inside_products hr hb C hc ho hy hz) (inside_products hr hb C hc ho hz hz))
  rw [← plane_eq (above_of_critical hx v) (outside_connected hr hb h3 hc)]
  exact le_antisymm (innerField_le hb.va) (C.planeField_le hr hb h3 le_rfl T)

/-- **The only exception**: if no ray of `C` has two neighbours in `R`, every ray of `C` has degree three and completes, with a
mate in `C`, a base through `a` or through `b`. -/
theorem exception (hr : IsRays x) (hb : Base x v a b) (h3 : ThreeNeighbours x)
    (one : ∀ w ∈ boundary x v a b, ∀ y ∈ inside x v a b, ∀ z ∈ inside x v a b, Orth x w y → Orth x w z → y = z)
    {w : V} (hw : w ∈ boundary x v a b) : ((orthGraph x).neighborSet w).ncard = 3 ∧ ∃ w' ∈ boundary x v a b, Orth x w w' ∧
      ((Orth x a w ∧ Orth x a w') ∨ (Orth x b w ∧ Orth x b w')) := by
  -- by symmetry `w` is in the plane perpendicular to `a`
  have key : ∀ {a b : V}, Base x v a b → (∀ y ∈ inside x v a b, ∀ z ∈ inside x v a b, Orth x w y → Orth x w z → y = z) →
      w ∈ active x v → Orth x a w → ((orthGraph x).neighborSet w).ncard = 3 ∧ ∃ w' ∈ active x v, Orth x w w' ∧ Orth x a w' := by
    intro a b hb one aw h1
    obtain ⟨y, hy, oy⟩ := boundary_neighbour_a hr hb h3 aw h1
    have ya : y ≠ a := fun e => hy.1 (e ▸ hb.va)
    obtain ⟨w', aw', ow', h2⟩ : ∃ w' ∈ active x v, Orth x w w' ∧ Orth x a w' := by
      by_contra hn
      push Not at hn
      obtain ⟨p, q, r, pq, pr, qr, wp, wq, wr⟩ := h3 w
      have t := fun z (oz : Orth x w z) => (neighbour_cases hr hb aw h1 oz).imp (fun g => one z g y hy oz oy)
        (fun g => g.resolve_right fun g => hn z g.1 oz g.2)
      rcases t p wp with h | h <;> rcases t q wq with k | k <;> rcases t r wr with l | l <;> first
        | exact pq (h.trans k.symm)
        | exact pr (h.trans l.symm)
        | exact qr (k.trans l.symm)
    refine ⟨?_, w', aw', ow', h2⟩
    have e : (orthGraph x).neighborSet w = {y, a, w'} := by
      rw [neighborSet_eq hr]
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro oz
        rcases neighbour_cases hr hb aw h1 oz with g | g | g
        · exact Or.inl (one z g y hy oz oy)
        · exact Or.inr (Or.inl g)
        · exact Or.inr (Or.inr (mate_unique hr h1 oz g.2 ow' h2))
      · rintro (rfl | rfl | rfl)
        exacts [oy, orth_symm h1, ow']
    rw [e, Set.ncard_eq_three]
    exact ⟨y, a, w', ya, fun e => hy.2.1 (e ▸ h2), fun e => aw'.2 (e ▸ hb.va), rfl⟩
  obtain ⟨aw, h1 | h1⟩ := mem_boundary.1 hw
  · obtain ⟨e, w', aw', o, h2⟩ := key hb (one w hw) aw h1
    exact ⟨e, w', mem_boundary.2 ⟨aw', Or.inl h2⟩, o, Or.inl ⟨h1, h2⟩⟩
  · obtain ⟨e, w', aw', o, h2⟩ := key hb.symm (by rw [inside_symm]; exact one w hw) aw h1
    exact ⟨e, w', mem_boundary.2 ⟨aw', Or.inr h2⟩, o, Or.inr ⟨h1, h2⟩⟩

/-- **`R` connected with an odd closed walk: `[F : K] ≤ 2`.** -/
theorem degree_two [Fintype V] (hx : RayCritical x) (hb : Base x v a b) (hc : (insideGraph x v a b).Preconnected)
    (ho : HasOddWalk (insideGraph x v a b)) :
    0 < (innerField x v a b).relfinrank (cosField x) ∧ (innerField x v a b).relfinrank (cosField x) ≤ 2 := by
  have hr := hx.ks.isRays
  have h3 := three_of_critical hx
  by_cases two : ∃ w ∈ boundary x v a b, ∃ y ∈ inside x v a b, ∃ z ∈ inside x v a b, y ≠ z ∧ Orth x w y ∧ Orth x w z
  · obtain ⟨w, hw, y, hy, z, hz, yz, oy, oz⟩ := two
    rw [inner_eq_of_two hx hb hc ho hw hy hz yz oy oz, Subfield.relfinrank_self]; norm_num
  push Not at two
  have one : ∀ w ∈ boundary x v a b, ∀ y ∈ inside x v a b, ∀ z ∈ inside x v a b, Orth x w y → Orth x w z → y = z :=
    fun w hw y hy z hz oy oz => by
      by_contra yz; exact two w hw y hy z hz yz oy oz
  obtain ⟨w, hw, -⟩ := exists_boundary hr hb h3
  obtain ⟨-, w', hw', o, same⟩ := exception hr hb h3 one hw
  obtain ⟨y, hy, oy⟩ := boundary_neighbour hr hb h3 hw
  obtain ⟨z, hz, oz⟩ := boundary_neighbour hr hb h3 hw'
  obtain ⟨h, c, d, m, D, C⟩ := exists_chart hx.ks hb
  obtain ⟨f, f0, f2, hf⟩ := quadratic_equation hr hb C hw hw' same o hy hz oy oz (inside_products hr hb C hc ho hy hz)
  rw [← plane_eq (above_of_critical hx v) (outside_connected hr hb h3 hc)]
  exact degree_le (innerField_le hb.va) (fun L KL TL => C.planeField_le hr hb h3 KL TL) f0 f2 hf

end TwoAxes
