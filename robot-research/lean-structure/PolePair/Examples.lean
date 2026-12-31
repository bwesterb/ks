import PolePair.Main
import Exchange.Examples

/-!
# Controls

* `hypotheses_met`: 24 rays with whole-number coordinates satisfy all hypotheses of `extra_pair_colourable` (exactly twelve bases, an extra pair
  of rays of multiplicity three).
* `geometry_met`: on the 31 rays of Conway and Kochen `Poled` (all geometric conditions of a form) holds together with "no colouring", for an
  extra pair of rays of multiplicity two.
* `twelve_needed`: without the bound on the number of bases the theorem is false: 35 rays, the 31 of Conway and Kochen and two more bases.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual hiding mult FourteenInterior
open TwoThreefold
open Exchange.Examples (vec dot inner_vec ck ck_isKS)

namespace PolePair.Examples

/-! ### Rays with whole coordinates -/

def crossZ (p q : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (p.2.1 * q.2.2 - p.2.2 * q.2.1, p.2.2 * q.1 - p.1 * q.2.2, p.1 * q.2.1 - p.2.1 * q.1)

/-- Different vectors on different lines, none zero. -/
def raysOK {n : ℕ} (z : Fin n → ℤ × ℤ × ℤ) : Bool :=
  (List.finRange n).all fun i => !(dot (z i) (z i) == 0) && (List.finRange n).all fun j => i == j || !(crossZ (z i) (z j) == (0, 0, 0))

lemma rays_of {n : ℕ} {z : Fin n → ℤ × ℤ × ℤ} (h : raysOK z = true) : Cutting.IsRays fun i => vec (z i) := by
  unfold raysOK at h
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Bool.or_eq_true, beq_iff_eq] at h
  have nz : ∀ i, vec (z i) ≠ 0 := fun i h0 => by
    have := inner_vec (z i) (z i)
    rw [h0, inner_zero_left] at this
    exact (h i (List.mem_finRange i)).1 (by exact_mod_cast this.symm)
  refine ⟨nz, fun i j hij r e => ?_⟩
  refine ((h i (List.mem_finRange i)).2 j (List.mem_finRange j)).elim hij fun hc => hc ?_
  have e0 := congrArg (fun v : E => v 0) e
  have e1 := congrArg (fun v : E => v 1) e
  have e2 := congrArg (fun v : E => v 2) e
  simp only [vec, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2
  have a0 : ((z i).2.1 * (z j).2.2 - (z i).2.2 * (z j).2.1 : ℝ) = 0 := by rw [e1, e2]; ring
  have a1 : ((z i).2.2 * (z j).1 - (z i).1 * (z j).2.2 : ℝ) = 0 := by rw [e0, e2]; ring
  have a2 : ((z i).1 * (z j).2.1 - (z i).2.1 * (z j).1 : ℝ) = 0 := by rw [e0, e1]; ring
  unfold crossZ
  ext
  exacts [by exact_mod_cast a0, by exact_mod_cast a1, by exact_mod_cast a2]

lemma adj_iff {n : ℕ} {z : Fin n → ℤ × ℤ × ℤ} {i j : Fin n} : (orthGraph fun i => vec (z i)).Adj i j ↔ i ≠ j ∧ dot (z i) (z j) = 0 := by
  rw [orthGraph_adj, inner_vec]; exact and_congr_right' (by exact_mod_cast Iff.rfl)

/-! ### The hypotheses can be met -/

def z24 : Fin 24 → ℤ × ℤ × ℤ :=
  ![(1, 0, 0), (0, 1, 0), (0, 1, 1), (0, 1, -1), (1, 0, 1), (1, 0, -1), (0, 1, 2), (0, 2, -1), (1, 0, 2), (2, 0, -1), (0, 1, 3), (0, 3, -1),
    (1, 0, 3), (3, 0, -1), (1, 1, 3), (2, 1, -1), (4, -7, 1), (1, 2, -1), (7, -4, -1), (3, 1, 2), (1, -1, -1), (1, 5, -4), (1, -1, 1), (1, 2, 1)]

/-- The twelve bases. -/
def sets24 : Finset (Finset (Fin 24)) :=
  {{0, 2, 3}, {0, 6, 7}, {0, 10, 11}, {1, 4, 5}, {1, 8, 9}, {1, 12, 13}, {2, 15, 22}, {4, 17, 20}, {5, 22, 23}, {14, 15, 16}, {14, 17, 18}, {19, 20, 21}}

def adj24 (i j : Fin 24) : Bool := !(i == j) && dot (z24 i) (z24 j) == 0

set_option maxRecDepth 100000 in
lemma all24 : ((List.finRange 24).all fun a => ((List.finRange 24).filter (adj24 a)).all fun b => ((List.finRange 24).filter fun c =>
    adj24 a c && adj24 b c).all fun c => decide (({a, b, c} : Finset (Fin 24)) ∈ sets24)) = true := by decide +kernel

lemma adj24_iff {i j : Fin 24} : (orthGraph fun i => vec (z24 i)).Adj i j ↔ adj24 i j = true := by
  rw [adj_iff]; simp [adj24]

lemma tri24 {a b c : Fin 24} (h : (adj24 a b && adj24 a c && adj24 b c) = true) :
    ({a, b, c} : Finset (Fin 24)) ∈ bases (orthGraph fun i => vec (z24 i)) := by
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have := triangle (adj24_iff.2 h.1.1) (adj24_iff.2 h.1.2) (adj24_iff.2 h.2)
  convert this

lemma bases24 : bases (orthGraph fun i => vec (z24 i)) = sets24 := by
  ext t
  constructor
  · intro ht
    obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := Finset.card_eq_three.1 (mem_bases.1 ht).2
    have adj := (mem_bases.1 ht).1
    have h1 := adj24_iff.1 (adj a (by simp) b (by simp) ab)
    have h2 := adj24_iff.1 (adj a (by simp) c (by simp) ac)
    have h3 := adj24_iff.1 (adj b (by simp) c (by simp) bc)
    have h := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 all24 a (List.mem_finRange a)) b
      (List.mem_filter.2 ⟨List.mem_finRange b, h1⟩)) c (List.mem_filter.2 ⟨List.mem_finRange c, by rw [h2, h3]; rfl⟩)
    have := of_decide_eq_true h
    convert this
  · intro ht
    simp only [sets24, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact tri24 (by decide +kernel)

/-- **All hypotheses of `extra_pair_colourable` can be met.** -/
theorem hypotheses_met : ∃ (x : Fin 24 → E) (a b : Fin 24), Cutting.IsRays x ∧ (bases (orthGraph x)).card = 12 ∧
    mul (orthGraph x) a = 3 ∧ mul (orthGraph x) b = 3 ∧ ⟪x a, x b⟫_ℝ = 0 ∧ ¬Together (orthGraph x) a b := by
  refine ⟨fun i => vec (z24 i), 0, 1, rays_of (by decide +kernel), by rw [bases24]; decide +kernel, ?_, ?_, ?_, ?_⟩
  · rw [mul_eq, bases24]; decide +kernel
  · rw [mul_eq, bases24]; decide +kernel
  · rw [inner_vec]; norm_num [dot, z24]
  · rintro ⟨t, ht, h⟩
    rw [bases24] at ht
    simp only [sets24, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd h (by decide)

/-! ### The geometric conditions can be met without a colouring -/

/-- **`Poled` and "no colouring" hold together**: the 31 rays of Conway and Kochen, an extra pair of rays (numbers 11 and 4, both in two bases). -/
theorem geometry_met : ∃ (G : SimpleGraph (Fin 31)) (place : Fin 31 → Place) (p : Fin 2 → Fin 31) (l : Fin 3 → Fin 31 → ℝ),
    Poled G place p l ∧ GraphUncolourable G (bases G) := by
  have hK := ck_isKS
  have o : (orthGraph ck).Adj 4 11 := adj_iff.2 (by decide +kernel)
  obtain ⟨z, e, S⟩ := exists_setup (p := ![4, 11]) hK o (by
    rintro ⟨t, ht, h1, h2⟩
    obtain ⟨c, hc, c1, c2⟩ := third ht 4 11
    have a1 := adj_iff.1 ((mem_bases.1 ht).1 4 h1 c hc c1.symm)
    have a2 := adj_iff.1 ((mem_bases.1 ht).1 11 h2 c hc c2.symm)
    have a1 := a1.2
    have a2 := a2.2
    clear ht hc c1 c2
    revert a1 a2; revert c; decide +kernel)
  exact ⟨orthGraph ck, _, _, _, S.poled, unc hK⟩

/-! ### The number of bases matters -/

/-- The 31 rays of Conway and Kochen and two more perpendicular pairs, one orthogonal to the ray 4, one to the ray 11. -/
def z35 (i : Fin 35) : ℤ × ℤ × ℤ :=
  if h : i.1 < 31 then Exchange.Examples.z ⟨i.1, h⟩ else [(4, 1, -1), (1, -2, 2), (3, 2, -1), (1, -4, -5)].getD (i.1 - 31) (0, 0, 0)

lemma three_le {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n} (T : Finset (Finset (Fin n))) (h3 : 3 ≤ T.card)
    (h : ∀ t ∈ T, v ∈ t ∧ t ∈ bases G) : 3 ≤ mul G v := by
  rw [mul_eq]
  exact h3.trans (Finset.card_le_card fun t ht => Finset.mem_filter.2 ⟨(h t ht).2, (h t ht).1⟩)

lemma tri35 {a b c : Fin 35} (h : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ dot (z35 a) (z35 b) = 0 ∧ dot (z35 a) (z35 c) = 0 ∧ dot (z35 b) (z35 c) = 0) :
    ({a, b, c} : Finset (Fin 35)) ∈ bases (orthGraph fun i => vec (z35 i)) := by
  have := triangle (G := orthGraph fun i => vec (z35 i)) (adj_iff.2 ⟨h.1, h.2.2.2.1⟩) (adj_iff.2 ⟨h.2.1, h.2.2.2.2.1⟩)
    (adj_iff.2 ⟨h.2.2.1, h.2.2.2.2.2⟩)
  convert this

/-- **The bound on the number of bases cannot be left out**: 35 different rays without a colouring, with an extra pair of rays in at least three
bases each. -/
theorem twelve_needed : ∃ (x : Fin 35 → E) (a b : Fin 35), Cutting.IsRays x ∧ 3 ≤ mul (orthGraph x) a ∧ 3 ≤ mul (orthGraph x) b ∧
    ⟪x a, x b⟫_ℝ = 0 ∧ ¬Together (orthGraph x) a b ∧ ¬∃ c, Colours x c := by
  refine ⟨fun i => vec (z35 i), 4, 11, rays_of (by decide +kernel), ?_, ?_, ?_, ?_, ?_⟩
  · refine three_le {{2, 4, 15}, {4, 19, 28}, {4, 31, 32}} (by decide +kernel) fun t ht => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> exact ⟨by decide, tri35 (by decide +kernel)⟩
  · refine three_le {{8, 11, 20}, {11, 14, 25}, {11, 33, 34}} (by decide +kernel) fun t ht => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> exact ⟨by decide, tri35 (by decide +kernel)⟩
  · rw [inner_vec]; exact_mod_cast (by decide +kernel : dot (z35 4) (z35 11) = 0)
  · rintro ⟨t, ht, h1, h2⟩
    obtain ⟨c, hc, c1, c2⟩ := third ht 4 11
    have a1 := (adj_iff.1 ((mem_bases.1 ht).1 4 h1 c hc c1.symm)).2
    have a2 := (adj_iff.1 ((mem_bases.1 ht).1 11 h2 c hc c2.symm)).2
    clear ht hc c1 c2
    revert a1 a2; revert c; decide +kernel
  · rintro ⟨c, h1, h2⟩
    let f : Fin 31 → Fin 35 := Fin.castLE (by norm_num)
    have fz : ∀ i, vec (z35 (f i)) = ck i := fun i => by
      have : z35 (f i) = Exchange.Examples.z i := dif_pos i.2
      rw [this]; rfl
    have fi : ∀ {i j}, i ≠ j → f i ≠ f j := fun h e => h (Fin.castLE_injective _ e)
    obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, n1, n2, n3⟩ := ck_isKS.uncolourable {i | f i ∈ c} fun i hi j hj hij => by
      have : ⟪vec (z35 (f i)), vec (z35 (f j))⟫_ℝ ≠ 0 := h1 _ hi _ hj (fi hij)
      rwa [fz, fz] at this
    rw [← fz, ← fz] at o1 o2 o3
    obtain ⟨y, ⟨hy, hyc⟩, -⟩ := h2 _ (triangle (G := orthGraph fun i => vec (z35 i)) ⟨fi uv, o1⟩ ⟨fi uw, o2⟩ ⟨fi vw, o3⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    exacts [n1 hyc, n2 hyc, n3 hyc]

end PolePair.Examples
