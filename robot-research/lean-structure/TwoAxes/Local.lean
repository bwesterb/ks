import TwoAxes.Chart

/-! # The rays on the coordinate planes and their neighbours; the unknown field has one generator `T₀` (049g, section 1) -/

open scoped InnerProductSpace
open TriangleRules CosineField RealEmbeddings LocalAngles BowTies OneSide OneCut

namespace TwoAxes

variable {V : Type} {x : V → E} {v a b : V}

/-- What is used of "every ray is needed": three different neighbours at every ray. -/
def ThreeNeighbours (x : V → E) : Prop :=
  ∀ w, ∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ Orth x w p ∧ Orth x w q ∧ Orth x w r

theorem three_of_critical [Fintype V] (h : RayCritical x) : ThreeNeighbours x := fun w => by
  have cr : Critical (orthGraph x) := ⟨h.ks.uncol, h.needed⟩
  obtain ⟨p, q, wp, wq, pq⟩ := cr.in_triangle w
  obtain ⟨r, wr, rp, rq⟩ := cr.third wp wq pq
  exact ⟨p, q, r, pq.ne, rp.symm, rq.symm, wp.2, wq.2, wr.2⟩

theorem inside_symm : inside x v a b = inside x v b a := by ext w; unfold inside; simp only [Set.mem_ofPred_eq]; tauto

theorem boundary_symm : boundary x v a b = boundary x v b a := by unfold boundary; rw [inside_symm]

theorem mem_boundary {w : V} : w ∈ boundary x v a b ↔ w ∈ active x v ∧ (Orth x a w ∨ Orth x b w) := by
  unfold boundary inside active; simp only [Set.mem_sdiff, Set.mem_ofPred_eq]; tauto

theorem active_cases {w : V} (h : w ∈ active x v) : w ∈ inside x v a b ∨ w ∈ boundary x v a b := by
  by_cases g : w ∈ inside x v a b
  exacts [Or.inl g, Or.inr ⟨h, g⟩]

/-- A ray in the plane perpendicular to `a` and one in the plane perpendicular to `b`, both active, are not at a right
angle. -/
theorem Base.apart (hb : Base x v a b) (h0 : ∀ w, x w ≠ 0) {w y : V} (hw : Orth x a w) (hy : Orth x b y) (o : Orth x w y) :
    Orth x v w ∨ Orth x v y := by
  have he := hb.axes h0
  have c1 : coord ![x v, x a, x b] (x w) 1 = 0 := by
    show ⟪x w, x a⟫_ℝ / _ = 0; rw [show ⟪x w, x a⟫_ℝ = 0 from orth_symm hw, zero_div]
  have c2 : coord ![x v, x a, x b] (x y) 2 = 0 := by
    show ⟪x y, x b⟫_ℝ / _ = 0; rw [show ⟪x y, x b⟫_ℝ = 0 from orth_symm hy, zero_div]
  have o' : ⟪x w, x y⟫_ℝ = 0 := o
  rw [he.inner, Fin.sum_univ_three, c1, c2, zero_mul, mul_zero, add_zero, add_zero, mul_eq_zero] at o'
  have n := norm_ne_zero_iff.2 (h0 v)
  refine o'.imp (fun g => ?_) (fun g => ?_)
  · have g : ⟪x w, x v⟫_ℝ / ‖x v‖ = 0 := g
    exact orth_symm ((div_eq_zero_iff.1 g).resolve_right n)
  · have g : ⟪x y, x v⟫_ℝ / ‖x v‖ = 0 := g
    exact orth_symm ((div_eq_zero_iff.1 g).resolve_right n)

section
variable (hr : IsRays x) (hb : Base x v a b)
include hr hb

/-- **Neighbours of a ray `w` of `C` in the plane perpendicular to `a`**: interior rays, `a`, and one mate in that plane. -/
theorem neighbour_cases {w y : V} (hw : w ∈ active x v) (aw : Orth x a w) (o : Orth x w y) :
    y ∈ inside x v a b ∨ y = a ∨ (y ∈ active x v ∧ Orth x a y) := by
  by_cases vy : Orth x v y
  · exact Or.inr (Or.inl (common_unique hr hw.1.symm (orth_symm vy) (orth_symm o) (orth_symm hb.va) aw))
  have yv : y ≠ v := fun e => hw.2 (orth_symm (e ▸ o))
  by_cases ay : Orth x a y
  · exact Or.inr (Or.inr ⟨⟨yv, vy⟩, ay⟩)
  by_cases bY : Orth x b y
  · exact ((hb.apart hr.ne_zero aw bY o).elim hw.2 vy).elim
  · exact Or.inl ⟨vy, ay, bY⟩

omit hb in
theorem mate_unique {w y z : V} (aw : Orth x a w) (oy : Orth x w y) (ay : Orth x a y) (oz : Orth x w z) (az : Orth x a z) :
    y = z := third_unique hr aw (orth_symm ay) (orth_symm oy) (orth_symm az) (orth_symm oz)

theorem boundary_neighbour_a (h3 : ThreeNeighbours x) {w : V} (hw : w ∈ active x v) (aw : Orth x a w) :
    ∃ y ∈ inside x v a b, Orth x w y := by
  obtain ⟨p, q, r, pq, pr, qr, wp, wq, wr⟩ := h3 w
  by_contra hn
  push Not at hn
  have u := fun y z (oy : Orth x w y) (oz : Orth x w z) (ay : Orth x a y) (az : Orth x a z) =>
    mate_unique hr aw oy ay oz az
  rcases neighbour_cases hr hb hw aw wp with h | h | h <;> [exact hn _ h wp; skip; skip] <;>
  rcases neighbour_cases hr hb hw aw wq with k | k | k <;> [exact hn _ k wq; skip; skip; exact hn _ k wq; skip; skip] <;>
  rcases neighbour_cases hr hb hw aw wr with l | l | l <;> first
    | exact hn _ l wr
    | exact pq (h.trans k.symm)
    | exact pr (h.trans l.symm)
    | exact qr (k.trans l.symm)
    | exact pq (u _ _ wp wq h.2 k.2)
    | exact pr (u _ _ wp wr h.2 l.2)
    | exact qr (u _ _ wq wr k.2 l.2)

/-- **Every ray of `C` has a neighbour in `R`.** -/
theorem boundary_neighbour (h3 : ThreeNeighbours x) {w : V} (hw : w ∈ boundary x v a b) : ∃ y ∈ inside x v a b, Orth x w y := by
  obtain ⟨h1, h2 | h2⟩ := mem_boundary.1 hw
  · exact boundary_neighbour_a hr hb h3 h1 h2
  · rw [inside_symm]; exact boundary_neighbour_a hr hb.symm h3 h1 h2

/-- **Every ray perpendicular to `v`, other than `a` and `b`, has a neighbour in `R`.** -/
theorem horizontal_neighbour (h3 : ThreeNeighbours x) {w : V} (hw : Orth x v w) (wa : w ≠ a) (wb : w ≠ b) :
    ∃ y ∈ inside x v a b, Orth x w y := by
  obtain ⟨p, q, r, pq, pr, qr, wp, wq, wr⟩ := h3 w
  by_contra hn
  push Not at hn
  have u : ∀ y, Orth x w y → y = v ∨ Orth x v y := fun y o => by
    by_contra g
    push Not at g
    refine hn y ⟨g.2, fun ay => g.1 ?_, fun bY => g.1 ?_⟩ o
    · exact common_unique hr wa (orth_symm o) (orth_symm ay) hw hb.va
    · exact common_unique hr wb (orth_symm o) (orth_symm bY) hw hb.vb
  have t := fun y z (oy : Orth x w y) (oz : Orth x w z) (ay : Orth x v y) (az : Orth x v z) =>
    third_unique hr hw (orth_symm ay) (orth_symm oy) (orth_symm az) (orth_symm oz)
  rcases u p wp with h | h <;> rcases u q wq with k | k <;> rcases u r wr with l | l <;> first
    | exact pq (h.trans k.symm)
    | exact pr (h.trans l.symm)
    | exact qr (k.trans l.symm)
    | exact pq (t _ _ wp wq h k)
    | exact pr (t _ _ wp wr h l)
    | exact qr (t _ _ wq wr k l)

/-- `C` is not empty: `a` has a third neighbour. -/
theorem exists_boundary (h3 : ThreeNeighbours x) : ∃ w ∈ boundary x v a b, Orth x a w := by
  obtain ⟨p, q, r, pq, pr, qr, wp, wq, wr⟩ := h3 a
  have key : ∀ y, Orth x a y → y = v ∨ y = b ∨ (y ∈ boundary x v a b ∧ Orth x a y) := fun y o => by
    by_cases yv : y = v
    · exact Or.inl yv
    by_cases vy : Orth x v y
    · exact Or.inr (Or.inl (third_unique hr hb.va (orth_symm vy) (orth_symm o) (orth_symm hb.vb) (orth_symm hb.ab)))
    · exact Or.inr (Or.inr ⟨mem_boundary.2 ⟨⟨yv, vy⟩, Or.inl o⟩, o⟩)
  rcases key p wp with h | h | h <;> [skip; skip; exact ⟨p, h⟩] <;>
  rcases key q wq with k | k | k <;> [skip; skip; exact ⟨q, k⟩; skip; skip; exact ⟨q, k⟩] <;>
  rcases key r wr with l | l | l <;> first
    | exact ⟨r, l⟩
    | exact (pq (h.trans k.symm)).elim
    | exact (pr (h.trans l.symm)).elim
    | exact (qr (k.trans l.symm)).elim

end

/-! ### `|C| = s` -/

theorem neighborSet_eq (hr : IsRays x) (w : V) : (orthGraph x).neighborSet w = {y | Orth x w y} := by
  ext y
  exact ⟨fun h => h.2, fun h => ⟨fun e => orth_irr hr w (by have h : Orth x w y := h; rwa [← e] at h), h⟩⟩

theorem ncard_neighbours [Finite V] (hr : IsRays x) (hb : Base x v a b) :
    ((orthGraph x).neighborSet a).ncard = {w | w ∈ active x v ∧ Orth x a w}.ncard + 2 := by
  have e : (orthGraph x).neighborSet a = {w | w ∈ active x v ∧ Orth x a w} ∪ {v, b} := by
    rw [neighborSet_eq hr]
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro o
      by_cases yv : y = v
      · exact Or.inr (Or.inl yv)
      by_cases vy : Orth x v y
      · exact Or.inr (Or.inr (third_unique hr hb.va (orth_symm vy) (orth_symm o) (orth_symm hb.vb) (orth_symm hb.ab)))
      · exact Or.inl ⟨⟨yv, vy⟩, o⟩
    · rintro (h | rfl | rfl)
      exacts [h.2, orth_symm hb.va, hb.ab]
  have vb : v ≠ b := fun e => orth_irr hr v (by have := hb.vb; rwa [← e] at this)
  rw [e, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _), Set.ncard_pair vb]
  rw [Set.disjoint_left]
  rintro y hy (rfl | rfl)
  exacts [hy.1.1 rfl, hy.1.2 hb.vb]

/-- **`|C| = d(a) + d(b) - 4`.** -/
theorem ncard_boundary [Finite V] (hr : IsRays x) (hb : Base x v a b) : (boundary x v a b).ncard = sides x a b := by
  have e : boundary x v a b = {w | w ∈ active x v ∧ Orth x a w} ∪ {w | w ∈ active x v ∧ Orth x b w} := by
    ext w; rw [mem_boundary]; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
  have ab : a ≠ b := fun e => orth_irr hr a (by have := hb.ab; rwa [← e] at this)
  unfold sides
  rw [e, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _), ncard_neighbours hr hb, ncard_neighbours hr hb.symm]
  · omega
  · rw [Set.disjoint_left]
    rintro w ⟨h1, h2⟩ ⟨-, h3⟩
    exact h1.1 (common_unique hr ab (orth_symm h2) (orth_symm h3) hb.va hb.vb)

/-! ### `K ≤ P_v ≤ K(T₀)` -/

theorem innerField_le (hv : Orth x v a) : innerField x v a b ≤ planeField x v :=
  Subfield.closure_mono (by
    rintro _ ⟨p, hp, q, hq, rfl⟩
    exact ⟨p, q, (inside_active hv hp).1, (inside_active hv hq).1, rfl⟩)

namespace Chart
variable {h c d m : V → ℝ} {D : ℝ} (C : Chart x v a b h c d m D)
include C

theorem parallel {p q : V} (k : ℝ) (h1 : h q = k * h p) (h2 : c q = k * c p) (h3 : d q = k * d p) : x q = k • x p := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, C.inn, C.inn, C.inn, C.inn, h1, h2, h3]
  ring

/-- **(2)**: `P_v` lies in every field that contains `K` and `T₀`. -/
theorem planeField_le (hr : IsRays x) (hb : Base x v a b) (h3 : ThreeNeighbours x) {L : Subfield ℝ}
    (KL : innerField x v a b ≤ L) (hT : d a / c a ∈ L) : planeField x v ≤ L := by
  have DL := KL C.mem
  have DT : -(D * (d a / c a)) ∈ L := neg_mem (mul_mem DL hT)
  have rep : ∀ w, w ≠ v → ∃ k : ℝ, k ≠ 0 ∧ k * c w ∈ L ∧ k * d w ∈ L := fun w hw => by
    by_cases g : w ∈ inside x v a b ∨ Orth x b w ∨ Orth x a w
    · refine ⟨scale x a b c d m w, C.scale_ne hr hb hw, ?_⟩
      have t := C.turned_start hr hb hw
      have t1 : (turned x a b c d m D 1 (d a / c a) w).1 = scale x a b c d m w * c w := congrArg Prod.fst t
      have t2 : (turned x a b c d m D 1 (d a / c a) w).2 = scale x a b c d m w * d w := congrArg Prod.snd t
      rw [← t1, ← t2]
      unfold turned
      split_ifs with h1 h2
      · exact ⟨one_mem _, hT⟩
      · exact ⟨DT, one_mem _⟩
      · rcases g with g | g | g
        · exact ⟨KL (C.mc w g), KL (C.md w g)⟩
        · exact absurd g h1
        · exact absurd g h2
    · push Not at g
      have vw : Orth x v w := by
        by_contra n; exact g.1 ⟨n, g.2.2, g.2.1⟩
      obtain ⟨y, hy, o⟩ := horizontal_neighbour hr hb h3 vw (fun e => g.2.1 (by rw [e]; exact orth_symm hb.ab))
        (fun e => g.2.2 (by rw [e]; exact hb.ab))
      have o : ⟪x w, x y⟫_ℝ = 0 := o
      rw [C.inn, (C.orth_v w).1 vw] at o
      have m0 := C.m0 y
      have D0 := C.pos.ne'
      have f := C.flat_pos hr hw
      have fy := C.flat_pos hr (inside_active hb.va hy).1
      by_cases c0 : c w = 0
      · have dw : d w ≠ 0 := fun e => by rw [c0, e] at f; norm_num at f
        exact ⟨1 / d w, one_div_ne_zero dw, by rw [c0, mul_zero]; exact zero_mem _, by rw [one_div_mul_cancel dw]; exact one_mem _⟩
      · have dy : d y ≠ 0 := fun e => by
          rw [e] at o
          have : c y = 0 := (mul_eq_zero.1 (show c w * c y = 0 by linear_combination o)).resolve_left c0
          rw [this, e] at fy; norm_num at fy
        refine ⟨1 / c w, one_div_ne_zero c0, by rw [one_div_mul_cancel c0]; exact one_mem _, ?_⟩
        rw [show 1 / c w * d w = -(m y * c y) / (D * (m y * d y)) by field_simp; linear_combination o]
        exact div_mem (neg_mem (KL (C.mc y hy))) (mul_mem DL (KL (C.md y hy)))
  refine Subfield.closure_le.2 ?_
  rintro _ ⟨p, q, hp, hq, rfl⟩
  obtain ⟨k, k0, k1, k2⟩ := rep p hp
  obtain ⟨l, l0, l1, l2⟩ := rep q hq
  rw [cosSq_proj C.inn C.hv C.cv C.dv, show (c p * c q + D * (d p * d q)) ^ 2 / ((c p ^ 2 + D * d p ^ 2) * (c q ^ 2 + D * d q ^ 2)) =
    (k * c p * (l * c q) + D * (k * d p * (l * d q))) ^ 2 / (((k * c p) ^ 2 + D * (k * d p) ^ 2) * ((l * c q) ^ 2 + D * (l * d q) ^ 2)) by
      rw [show (k * c p * (l * c q) + D * (k * d p * (l * d q))) ^ 2 = (k ^ 2 * l ^ 2) * (c p * c q + D * (d p * d q)) ^ 2 by ring,
        show ((k * c p) ^ 2 + D * (k * d p) ^ 2) * ((l * c q) ^ 2 + D * (l * d q) ^ 2) =
          (k ^ 2 * l ^ 2) * ((c p ^ 2 + D * d p ^ 2) * (c q ^ 2 + D * d q ^ 2)) by ring, mul_div_mul_left _ _ (by positivity)]]
  exact div_mem (pow_mem (add_mem (mul_mem k1 l1) (mul_mem DL (mul_mem k2 l2))) 2)
    (mul_mem (add_mem (pow_mem k1 2) (mul_mem DL (pow_mem k2 2))) (add_mem (pow_mem l1 2) (mul_mem DL (pow_mem l2 2))))

/-- **(3)**: the product of two scaled heights on a right angle. -/
theorem heights_mul (hr : IsRays x) (hb : Base x v a b) {p q : V} (hp : p ≠ v) (hq : q ≠ v) (o : Orth x p q) :
    scale x a b c d m p * h p * (scale x a b c d m q * h q) = -dotT x a b c d m D 1 (d a / c a) p q := by
  have o : ⟪x p, x q⟫_ℝ = 0 := o
  rw [C.inn] at o
  rw [C.dot_start hr hb hp hq]; linear_combination scale x a b c d m p * scale x a b c d m q * o

theorem height_ne (hr : IsRays x) (hb : Base x v a b) {p : V} (hp : p ∈ active x v) : scale x a b c d m p * h p ≠ 0 :=
  mul_ne_zero (C.scale_ne hr hb hp.1) ((C.active_iff p).1 hp).1

end Chart

/-! ### Degree from an equation for `T₀` -/

open Polynomial in
/-- `K ≤ P ≤ K(T)` and `T` a root of a polynomial of degree at most `B`: the degree of `P` over `K` is finite, at most `B`. -/
theorem degree_le {K P : Subfield ℝ} {T : ℝ} (KP : K ≤ P) (PL : ∀ L : Subfield ℝ, K ≤ L → T ∈ L → P ≤ L) {B : ℕ}
    {f : K[X]} (f0 : f ≠ 0) (fB : f.natDegree ≤ B) (hf : aeval T f = 0) : 0 < K.relfinrank P ∧ K.relfinrank P ≤ B := by
  have int : IsIntegral K T := (show IsAlgebraic K T from ⟨f, f0, hf⟩).isIntegral
  set S := IntermediateField.adjoin K {T} with hS
  have KS : K ≤ S.toSubfield := fun r hr => S.algebraMap_mem ⟨r, hr⟩
  have PS : P ≤ S.toSubfield := PL _ KS (IntermediateField.subset_adjoin K _ rfl)
  have e : K.relfinrank S.toSubfield = (minpoly K T).natDegree := by
    rw [Subfield.relfinrank_eq_finrank_of_le KS, show Subfield.extendScalars KS = S from by ext; rfl, hS,
      IntermediateField.adjoin.finrank int]
  have le : (minpoly K T).natDegree ≤ B := (natDegree_le_of_dvd (minpoly.dvd K T hf) f0).trans fB
  have pos := minpoly.natDegree_pos int
  have mul := Subfield.relfinrank_mul_relfinrank KP PS
  rw [e] at mul
  have : 0 < K.relfinrank P := Nat.pos_of_ne_zero fun g => by rw [g, zero_mul] at mul; omega
  exact ⟨this, (Nat.le_of_dvd pos ⟨_, mul.symm⟩).trans le⟩

end TwoAxes
