import LocalAngles.Rot

/-! # Half turns along an induced cycle of length five, six or seven (049f, section 4) -/

open scoped Matrix
open CriticalFields

namespace LocalAngles

/-- `y 0, …, y (n-1)` are the rays of an induced cycle: orthogonal exactly at neighbours. -/
structure Ring {n : ℕ} [NeZero n] (y : Fin n → R3) : Prop where
  unit : ∀ i, y i ⬝ᵥ y i = 1
  cross : ∀ i j, i ≠ j → y i ⨯₃ y j ≠ 0
  orth : ∀ i j, i ≠ j → (y i ⬝ᵥ y j = 0 ↔ j = i + 1 ∨ i = j + 1)

/-- Neither equal nor neighbours on the cycle. -/
def far {n : ℕ} [NeZero n] (i j : Fin n) : Bool := i ≠ j && (j ≠ i + 1 && i ≠ j + 1)

/-- The shapes of a word of half turns, in a suitable cyclic order, that are treated one by one. -/
def shape {n : ℕ} [NeZero n] : List (Fin n) → Bool
  | [_] => true
  | [i, j] => i ≠ j
  | [i, j, _] => far i j
  | [i, j, k, l] => i ≠ j && [i, j, k, l].any fun p => [i, j, k, l].any fun q => q == p + 1 + 1 &&
      [i, j, k, l].any fun m => !(m == p) && !(m == p + 1 + 1)
  | [a, b, c, d, e] => b == a + 1 && (c == b + 1 && (d == c + 1 || e == d + 1))
  | [a, b, c, d, e, f] => b == a + 1 && (c == b + 1 && (d == c + 1 && f == e + 1))
  | [a, b, c, d, e, f, g] => b == a + 1 && (c == b + 1 && (d == c + 1 && (e == d + 1 &&
      (f == e + 1 && (g == f + 1 && a == g + 1)))))
  | _ => false

theorem shapes5 : ∀ l ∈ (List.finRange 5).sublists, l = [] ∨ ∃ k : Fin 7, shape (l.rotate k) = true := by
  decide +kernel
theorem shapes6 : ∀ l ∈ (List.finRange 6).sublists, l = [] ∨ ∃ k : Fin 7, shape (l.rotate k) = true := by
  decide +kernel
theorem shapes7 : ∀ l ∈ (List.finRange 7).sublists, l = [] ∨ ∃ k : Fin 7, shape (l.rotate k) = true := by
  decide +kernel

theorem steps5 : (∀ i : Fin 5, i ≠ i + 1) ∧ ∀ i : Fin 5, far i (i + 1 + 1) = true := by decide
theorem steps6 : (∀ i : Fin 6, i ≠ i + 1) ∧ ∀ i : Fin 6, far i (i + 1 + 1) = true := by decide
theorem steps7 : (∀ i : Fin 7, i ≠ i + 1) ∧ ∀ i : Fin 7, far i (i + 1 + 1) = true := by decide

/-- For three rays `a ⟂ b ⟂ c`, `a` and `c` different: `c` is not orthogonal to `a × b`. -/
theorem run_three {a b c : R3} (ab : ON a b) (bc : ON b c) (ac : a ⨯₃ c ≠ 0) : (a ⨯₃ b) ⬝ᵥ c ≠ 0 := by
  intro h
  have : Same a c := same_of_perp (a := b) (b := a ⨯₃ b) ab.right'.cross_ne ab.pp bc.vv ab.pv
    (dot_self_cross a b) bc.vp (by rw [dotProduct_comm]; exact h)
  exact ac this.cross

variable {n : ℕ} [NeZero n] {y : Fin n → R3}

theorem Ring.on (h : Ring y) (hs : ∀ i : Fin n, i ≠ i + 1) (i : Fin n) : ON (y i) (y (i + 1)) :=
  ⟨h.unit _, h.unit _, (h.orth _ _ (hs i)).2 (Or.inl rfl)⟩

theorem Ring.far_dot (h : Ring y) {i j : Fin n} (hf : far i j = true) : y i ⬝ᵥ y j ≠ 0 := by
  simp only [far, Bool.and_eq_true, decide_eq_true_eq] at hf
  rw [Ne, h.orth _ _ hf.1, not_or]; exact hf.2

theorem Ring.far_cross (h : Ring y) {i j : Fin n} (hf : far i j = true) : y i ⨯₃ y j ≠ 0 := by
  simp only [far, Bool.and_eq_true, decide_eq_true_eq] at hf
  exact h.cross _ _ hf.1

/-- No word of one of these shapes has product 1. -/
theorem Ring.shape_ne (h : Ring y) (hs : ∀ i : Fin n, i ≠ i + 1) (hf : ∀ i : Fin n, far i (i + 1 + 1) = true)
    (l : List (Fin n)) (hl : shape l = true) : (l.map fun i => half (y i)).prod ≠ 1 := by
  intro e
  have on := h.on hs
  have p34 : ∀ i, (y i ⨯₃ y (i + 1)) ⬝ᵥ (y (i + 1 + 1) ⨯₃ y (i + 1 + 1 + 1)) ≠ 0 := by
    intro i
    rw [cross_dot_cross, (on (i + 1)).pv, mul_zero, sub_zero]
    exact mul_ne_zero (h.far_dot (hf i)) (h.far_dot (hf (i + 1)))
  match l, hl with
  | [i], _ => exact half_ne_one (h.unit i) (by simpa using e)
  | [i, j], hl =>
    simp only [shape, decide_eq_true_eq] at hl
    exact h.cross i j hl (half_two (h.unit i) (h.unit j) (by simpa using e))
  | [i, j, k], hl =>
    exact h.far_dot hl (half_three (h.unit i) (h.unit j) (h.unit k) (by simpa [mul_assoc] using e))
  | [i, j, k, l], hl =>
    simp only [shape, Bool.and_eq_true, decide_eq_true_eq] at hl
    obtain ⟨hij, hl⟩ := hl
    obtain ⟨p, hp, hl⟩ := List.any_eq_true.1 hl
    obtain ⟨q, hq, hl⟩ := List.any_eq_true.1 hl
    simp only [Bool.and_eq_true, beq_iff_eq] at hl
    obtain ⟨rfl, hl⟩ := hl
    obtain ⟨m, hm, hl⟩ := List.any_eq_true.1 hl
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hl
    have hc := h.cross i j hij
    obtain ⟨h3, h4⟩ := half_four (h.unit i) (h.unit j) (h.unit k) (h.unit l) hc (by simpa [mul_assoc] using e)
    -- the normal of the plane
    have hN : ∀ z ∈ [i, j, k, l], (y i ⨯₃ y j) ⬝ᵥ y z = 0 := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · rw [dotProduct_comm]; exact dot_self_cross _ _
      · rw [dotProduct_comm]; exact dot_cross_self _ _
      · exact h3
      · exact h4
    -- it is the vertex between `p` and `p + 2`
    obtain ⟨r, hr, er⟩ := perp_two (w := y (p + 1)) (h.far_cross (hf p)) (fun h0 => by
      have := h.unit (p + 1); simp [h0] at this) (on p).vp (on (p + 1)).pv
    obtain ⟨s, hs', es⟩ := perp_two (h.far_cross (hf p)) hc (hN p hp) (hN _ hq)
    have hz : y (p + 1) ⬝ᵥ y m = 0 := by
      have := hN m hm
      rw [es, smul_dotProduct, smul_eq_mul] at this
      rw [er, smul_dotProduct, (mul_eq_zero.1 this).resolve_left hs', smul_zero]
    by_cases hpm : p + 1 = m
    · rw [hpm, h.unit] at hz; exact one_ne_zero hz
    · rcases (h.orth _ _ hpm).1 hz with h' | h'
      · exact hl.2 h'
      · exact hl.1 (add_right_cancel h').symm
  | [a, b, c, d, e'], hl =>
    simp only [shape, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hl
    obtain ⟨rfl, rfl, hl⟩ := hl
    rcases hl with rfl | rfl
    · refine p34 a (half_three (on a).ww (on (a + 1 + 1)).ww (h.unit e') ?_)
      rw [← half_mul (on a), ← half_mul (on (a + 1 + 1))]
      simpa [mul_assoc] using e
    · refine run_three (on a) (on (a + 1)) (h.far_cross (hf a))
        (half_three (on a).ww (h.unit (a + 1 + 1)) (on d).ww ?_)
      rw [← half_mul (on a), ← half_mul (on d)]
      simpa [mul_assoc] using e
  | [a, b, c, d, e', f], hl =>
    simp only [shape, Bool.and_eq_true, beq_iff_eq] at hl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hl
    refine p34 a (half_three (on a).ww (on (a + 1 + 1)).ww (on e').ww ?_)
    rw [← half_mul (on a), ← half_mul (on (a + 1 + 1)), ← half_mul (on e')]
    simpa [mul_assoc] using e
  | [a, b, c, d, e', f, g], hl =>
    simp only [shape, Bool.and_eq_true, beq_iff_eq] at hl
    obtain ⟨hb, hc, hd, he, hf', hg, ha⟩ := hl
    have ab : ON (y a) (y b) := hb ▸ on a
    have bc : ON (y b) (y c) := hc ▸ on b
    have cd : ON (y c) (y d) := hd ▸ on c
    have ef : ON (y e') (y f) := hf' ▸ on e'
    have fg : ON (y f) (y g) := hg ▸ on f
    have ga : ON (y g) (y a) := ha ▸ on g
    have ac : far a c = true := by rw [hc, hb]; exact hf a
    have eg : far e' g = true := by rw [hg, hf']; exact hf e'
    have gb : far g b = true := by rw [hb, ha]; exact hf g
    have fa : far f a = true := by rw [ha, hg]; exact hf f
    set p := y a ⨯₃ y b with hp
    set q := y c ⨯₃ y d with hq
    set r := y e' ⨯₃ y f with hr
    -- the first two pair normals are different
    have pq : p ⨯₃ q ≠ 0 := fun h0 => by
      refine run_three ab bc (h.far_cross ac) ?_
      rcases same_of_cross ab.ww cd.ww h0 with e | e
      · rw [e, dotProduct_comm]; exact dot_self_cross _ _
      · rw [e, neg_dotProduct, dotProduct_comm]; simp
    obtain ⟨mr, mg⟩ := half_four ab.ww cd.ww ef.ww (h.unit g) pq (by
      rw [← half_mul ab, ← half_mul cd, ← half_mul ef]; simpa [mul_assoc] using e)
    have mp : (p ⨯₃ q) ⬝ᵥ p = 0 := by rw [dotProduct_comm]; exact dot_self_cross _ _
    -- the normal of the common plane is `a` and also `f`
    have pg : p ⨯₃ y g ≠ 0 := fun h0 => by
      apply h.far_dot gb
      rcases same_of_cross ab.ww (h.unit g) h0 with e | e
      · rw [← e, dotProduct_comm]; exact dot_cross_self _ _
      · rw [← neg_eq_iff_eq_neg.2 e, neg_dotProduct, dotProduct_comm]; simp
    have rg : r ⨯₃ y g ≠ 0 := fun h0 => by
      apply h.far_dot eg
      rcases same_of_cross ef.ww (h.unit g) h0 with e | e
      · rw [← e]; exact dot_self_cross _ _
      · rw [← neg_eq_iff_eq_neg.2 e]; simp
    have ya : y a ≠ 0 := fun h0 => by have := h.unit a; simp [h0] at this
    have yf : y f ≠ 0 := fun h0 => by have := h.unit f; simp [h0] at this
    obtain ⟨s1, n1, e1⟩ := perp_two pg pq mp mg
    obtain ⟨s2, n2, e2⟩ := perp_two pg ya (dot_self_cross _ _) ga.vp
    obtain ⟨s3, n3, e3⟩ := perp_two rg pq mr mg
    obtain ⟨s4, n4, e4⟩ := perp_two rg yf (dot_cross_self _ _) fg.pv
    apply h.far_cross fa
    have e5 : p ⨯₃ y g = (s1⁻¹ * s3) • (r ⨯₃ y g) := by
      rw [mul_smul, ← e3, e1, smul_smul, inv_mul_cancel₀ n1, one_smul]
    rw [e4, e2, e5]; simp

/-- **The half turns of a nonempty set of vertices, in cyclic order, never multiply to 1**; `ε` is the set. -/
theorem Ring.word_ne (h : Ring y) (hn : n = 5 ∨ n = 6 ∨ n = 7) (ε : Fin n → Bool) (hε : ∃ i, ε i = true) :
    ((List.finRange n).map fun i => if ε i then half (y i) else 1).prod ≠ 1 := by
  intro e
  have e1 : ∀ l : List (Fin n), (l.map fun i => if ε i then half (y i) else 1).prod =
      ((l.filter ε).map fun i => half (y i)).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => by_cases ha : ε a = true <;> simp [ha, ih]
  rw [e1] at e
  have hsub : (List.finRange n).filter ε ∈ (List.finRange n).sublists := List.mem_sublists.2 List.filter_sublist
  have key : (∀ i : Fin n, i ≠ i + 1) ∧ (∀ i : Fin n, far i (i + 1 + 1) = true) ∧
      ((List.finRange n).filter ε = [] ∨ ∃ k : Fin 7, shape (((List.finRange n).filter ε).rotate k) = true) := by
    rcases hn with rfl | rfl | rfl
    · exact ⟨steps5.1, steps5.2, shapes5 _ hsub⟩
    · exact ⟨steps6.1, steps6.2, shapes6 _ hsub⟩
    · exact ⟨steps7.1, steps7.2, shapes7 _ hsub⟩
  obtain ⟨k1, k2, k3⟩ := key
  rcases k3 with k3 | ⟨k, hk⟩
  · obtain ⟨i, hi⟩ := hε
    have : i ∈ (List.finRange n).filter ε := List.mem_filter.2 ⟨List.mem_finRange i, hi⟩
    rw [k3] at this; simp at this
  · refine h.shape_ne k1 k2 _ hk ?_
    rw [List.map_rotate]
    exact List.prod_rotate_eq_one_of_prod_eq_one e _

end LocalAngles
