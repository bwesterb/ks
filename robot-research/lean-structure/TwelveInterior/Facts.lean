import TwelveInterior.Criterion

/-!
# Two interior rays: octants, logarithms, equation (3) (math-model 047, section 2)
-/

namespace TwelveInterior

/-- The next label in cyclic order. -/
def cyc (i : ℕ) : ℕ := i % 3 + 1

variable {p q r p' q' : ℝ × ℝ}

/-- All coordinates are nonzero. -/
def Nz (p : ℝ × ℝ) : Prop := p.1 ≠ 0 ∧ p.2 ≠ 0

lemma dot_vec : dot (vec p) (vec q) = 1 + p.1 * q.1 + p.2 * q.2 := by simp [dot, vec]

/-- The four sign patterns. -/
lemma oct_cases (hp : Nz p) : (0 < p.1 ∧ 0 < p.2 ∧ oct p = 0) ∨ (p.1 < 0 ∧ p.2 < 0 ∧ oct p = 1) ∨
    (p.1 < 0 ∧ 0 < p.2 ∧ oct p = 2) ∨ (0 < p.1 ∧ p.2 < 0 ∧ oct p = 3) := by
  rcases lt_or_gt_of_ne hp.1 with a | a <;> rcases lt_or_gt_of_ne hp.2 with b | b <;>
    simp [oct, a, b, not_lt_of_gt a, not_lt_of_gt b]

/-- **Equation (3)**: rays at a right angle are in different octants; `i` = the exclusive or. -/
theorem perp_facts (hp : Nz p) (hq : Nz q) (h : dot (vec p) (vec q) = 0) :
    oct p ≠ oct q ∧
    Real.exp (lg (cyc (oct p ^^^ oct q)) p + lg (cyc (oct p ^^^ oct q)) q) +
      Real.exp (-lg (cyc (cyc (oct p ^^^ oct q))) p - lg (cyc (cyc (oct p ^^^ oct q))) q) = 1 := by
  rw [dot_vec] at h
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
  simp only at h
  have e1 : ∀ x : ℝ, x ≠ 0 → Real.exp (Real.log |x|) = |x| := fun x hx => Real.exp_log (abs_pos.2 hx)
  have ha := e1 a hp.1; have hb := e1 b hp.2; have hc := e1 c hq.1; have hd := e1 d hq.2
  have k1 : oct (a, b) ^^^ oct (c, d) = 1 → a * c < 0 → b * d < 0 →
      Real.exp (lg (cyc (oct (a, b) ^^^ oct (c, d))) (a, b) + lg (cyc (oct (a, b) ^^^ oct (c, d))) (c, d)) +
      Real.exp (-lg (cyc (cyc (oct (a, b) ^^^ oct (c, d)))) (a, b) -
        lg (cyc (cyc (oct (a, b) ^^^ oct (c, d)))) (c, d)) = 1 := by
    intro e h1 h2
    rw [e]
    norm_num [cyc, lg, -Real.log_abs]
    rw [Real.exp_add, Real.exp_add, ha, hb, hc, hd, ← abs_mul, ← abs_mul, abs_of_neg h1, abs_of_neg h2]
    linarith
  have k2 : oct (a, b) ^^^ oct (c, d) = 2 → a * c < 0 → 0 < b * d →
      Real.exp (lg (cyc (oct (a, b) ^^^ oct (c, d))) (a, b) + lg (cyc (oct (a, b) ^^^ oct (c, d))) (c, d)) +
      Real.exp (-lg (cyc (cyc (oct (a, b) ^^^ oct (c, d)))) (a, b) -
        lg (cyc (cyc (oct (a, b) ^^^ oct (c, d)))) (c, d)) = 1 := by
    intro e h1 h2
    rw [e]
    norm_num [cyc, lg, -Real.log_abs]
    have f1 : -Real.log |a| + -Real.log |c| = -(Real.log |a| + Real.log |c|) := by ring
    have f2 : Real.log |b| - Real.log |a| - (Real.log |c| - Real.log |d|) =
      (Real.log |b| + Real.log |d|) - (Real.log |a| + Real.log |c|) := by ring
    rw [f1, f2, Real.exp_neg, Real.exp_sub, Real.exp_add, Real.exp_add, ha, hb, hc, hd, ← abs_mul,
      ← abs_mul, abs_of_neg h1, abs_of_pos h2]
    have : -(a * c) ≠ 0 := by linarith
    rw [inv_eq_one_div, ← add_div, div_eq_one_iff_eq this]; linarith
  have k3 : oct (a, b) ^^^ oct (c, d) = 3 → 0 < a * c → b * d < 0 →
      Real.exp (lg (cyc (oct (a, b) ^^^ oct (c, d))) (a, b) + lg (cyc (oct (a, b) ^^^ oct (c, d))) (c, d)) +
      Real.exp (-lg (cyc (cyc (oct (a, b) ^^^ oct (c, d)))) (a, b) -
        lg (cyc (cyc (oct (a, b) ^^^ oct (c, d)))) (c, d)) = 1 := by
    intro e h1 h2
    rw [e]
    norm_num [cyc, lg, -Real.log_abs]
    have f1 : Real.log |a| - Real.log |b| + (Real.log |c| - Real.log |d|) =
      (Real.log |a| + Real.log |c|) - (Real.log |b| + Real.log |d|) := by ring
    have f2 : -Real.log |b| - Real.log |d| = -(Real.log |b| + Real.log |d|) := by ring
    rw [f1, f2, Real.exp_neg, Real.exp_sub, Real.exp_add, Real.exp_add, ha, hb, hc, hd, ← abs_mul,
      ← abs_mul, abs_of_pos h1, abs_of_neg h2]
    have : -(b * d) ≠ 0 := by linarith
    rw [inv_eq_one_div, ← add_div, div_eq_one_iff_eq this]; linarith
  rcases oct_cases hp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
  rcases oct_cases hq with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ <;>
  simp only at h1 h2 h4 h5 <;>
  first
    | (exfalso; nlinarith [mul_pos_of_neg_of_neg h1 h4, mul_pos_of_neg_of_neg h2 h5])
    | (exfalso; nlinarith [mul_pos h1 h4, mul_pos h2 h5])
    | (exfalso; nlinarith [mul_pos_of_neg_of_neg h1 h4, mul_pos h2 h5])
    | (exfalso; nlinarith [mul_pos h1 h4, mul_pos_of_neg_of_neg h2 h5])
    | (refine ⟨by simp [h3, h6], ?_⟩
       have e : oct (a, b) ^^^ oct (c, d) = 1 ∨ oct (a, b) ^^^ oct (c, d) = 2 ∨
         oct (a, b) ^^^ oct (c, d) = 3 := by simp [h3, h6]
       first
        | exact k1 (by simp [h3, h6]) (by nlinarith) (by nlinarith)
        | exact k2 (by simp [h3, h6]) (by nlinarith) (by nlinarith)
        | exact k3 (by simp [h3, h6]) (by nlinarith) (by nlinarith))

/-- `log |x / y|` with the sign of `x y`. -/
noncomputable def slog (x y : ℝ) : ℝ :=
  if 0 < x * y then Real.log |x| - Real.log |y| else -(Real.log |x| - Real.log |y|)

lemma log_eq {x y z w : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) :
    Real.log |x| - Real.log |y| = Real.log |z| - Real.log |w| ↔ |x * w| = |y * z| := by
  have h1 : Real.log |x * w| = Real.log |x| + Real.log |w| := by
    rw [abs_mul, Real.log_mul (abs_ne_zero.2 hx) (abs_ne_zero.2 hw)]
  have h2 : Real.log |y * z| = Real.log |y| + Real.log |z| := by
    rw [abs_mul, Real.log_mul (abs_ne_zero.2 hy) (abs_ne_zero.2 hz)]
  constructor
  · intro h
    refine Real.log_injOn_pos (Set.mem_Ioi.2 (abs_pos.2 (mul_ne_zero hx hw)))
      (Set.mem_Ioi.2 (abs_pos.2 (mul_ne_zero hy hz))) ?_
    rw [h1, h2]; linarith
  · intro h; rw [h, h2] at h1; linarith

lemma core_same {x y z w : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) :
    x * w = y * z ↔ (0 < x * y ↔ 0 < z * w) ∧ slog x y = slog z w := by
  have xy := mul_ne_zero hx hy; have zw := mul_ne_zero hz hw
  have e : (x * w) * (y * z) = (x * y) * (z * w) := by ring
  constructor
  · intro h
    have s : 0 < (x * y) * (z * w) := by
      rw [← e, h]; exact mul_self_pos.2 (mul_ne_zero hy hz)
    have i : 0 < x * y ↔ 0 < z * w := ⟨fun h => (mul_pos_iff_of_pos_left h).1 s,
      fun h => (mul_pos_iff_of_pos_right h).1 s⟩
    have l := (log_eq hx hy hz hw).2 (by rw [h])
    refine ⟨i, ?_⟩
    unfold slog
    by_cases h1 : 0 < x * y
    · rw [ite_eq_left h1, ite_eq_left (i.1 h1), l]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (i.2 h)), l]
  · rintro ⟨i, h⟩
    have l : |x * w| = |y * z| := by
      rw [← log_eq hx hy hz hw]
      unfold slog at h
      by_cases h1 : 0 < x * y
      · rwa [ite_eq_left h1, ite_eq_left (i.1 h1)] at h
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (i.2 h))] at h; exact neg_injective h
    rcases abs_eq_abs.1 l with h2 | h2
    · exact h2
    · exfalso
      have s : (x * y) * (z * w) < 0 := by
        rw [← e, h2]; have := mul_self_pos.2 (mul_ne_zero hy hz); linarith
      rcases lt_or_gt_of_ne xy with h3 | h3
      · have : ¬0 < z * w := fun h => not_lt_of_gt h3 (i.2 h)
        rcases lt_or_gt_of_ne zw with h4 | h4
        · linarith [mul_pos_of_neg_of_neg h3 h4]
        · exact this h4
      · linarith [mul_pos h3 (i.1 h3)]

lemma core_opp {x y z w : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) :
    x * z + y * w = 0 ↔ ¬(0 < x * y ↔ 0 < z * w) ∧ slog x y = slog z w := by
  have h := core_same hx hy (neg_ne_zero.2 hw) hz
  have zw := mul_ne_zero hz hw
  have e1 : 0 < -w * z ↔ ¬0 < z * w := by
    rw [show -w * z = -(z * w) by ring, neg_pos]
    exact ⟨not_lt_of_gt, fun h => lt_of_le_of_ne (not_lt.1 h) zw⟩
  have e2 : slog (-w) z = slog z w := by
    unfold slog; simp only [e1, abs_neg]
    by_cases h1 : 0 < z * w
    · rw [ite_eq_right (not_not.2 h1), ite_eq_left h1]; ring
    · rw [ite_eq_left h1, ite_eq_right h1]; ring
  rw [e1, e2] at h
  rw [show x * z + y * w = 0 ↔ x * z = y * -w from ⟨fun h => by linarith, fun h => by linarith⟩, h]
  tauto

lemma pos_iff (hp : Nz p) : (pos (oct p) 1 = true ↔ 0 < p.1 * p.2) ∧
    (pos (oct p) 2 = true ↔ 0 < p.2 * 1) ∧ (pos (oct p) 3 = true ↔ 0 < 1 * p.1) := by
  rcases oct_cases hp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    simp [h3, pos, h1, h2, mul_pos_iff, not_lt_of_gt h1, not_lt_of_gt h2]

lemma val_eq (hp : Nz p) : val 1 p = slog p.1 p.2 ∧ val 2 p = slog p.2 1 ∧ val 3 p = slog 1 p.1 := by
  obtain ⟨h1, h2, h3⟩ := pos_iff hp
  simp only [val, slog, lg, h1, h2, h3]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

lemma bool_iff {a b : Bool} {P Q : Prop} (h : a = true ↔ P) (h' : b = true ↔ Q) :
    a = b ↔ (P ↔ Q) := by rw [← h, ← h']; exact Bool.eq_iff_iff

/-- `hᵢ(p) = hᵢ(q)` in logarithms. -/
theorem same_iff_val (hp : Nz p) (hq : Nz q) (i : Fin 3) : Same i (vec p) (vec q) ↔
    pos (oct p) (i + 1) = pos (oct q) (i + 1) ∧ val (i + 1) p = val (i + 1) q := by
  obtain ⟨p1, p2, p3⟩ := pos_iff hp
  obtain ⟨q1, q2, q3⟩ := pos_iff hq
  obtain ⟨v1, v2, v3⟩ := val_eq hp
  obtain ⟨w1, w2, w3⟩ := val_eq hq
  have o : (1 : ℝ) ≠ 0 := one_ne_zero
  fin_cases i
  · simp only [Fin.zero_eta, zero_add]
    rw [same_iff (j := 1) (k := 2) (by decide) (by decide) (by decide), bool_iff p1 q1, v1, w1,
      ← core_same hp.1 hp.2 hq.1 hq.2]
    simp [vec]
  · simp only [Fin.mk_one, Nat.reduceAdd]
    rw [same_iff (j := 2) (k := 0) (by decide) (by decide) (by decide), bool_iff p2 q2, v2, w2,
      ← core_same hp.2 o hq.2 o]
    simp [vec]
  · simp only [Fin.reduceFinMk, Nat.reduceAdd]
    rw [same_iff (j := 0) (k := 1) (by decide) (by decide) (by decide), bool_iff p3 q3, v3, w3,
      ← core_same o hp.1 o hq.1]
    simp [vec]

theorem opp_iff_val (hp : Nz p) (hq : Nz q) (i : Fin 3) : Opp i (vec p) (vec q) ↔
    pos (oct p) (i + 1) ≠ pos (oct q) (i + 1) ∧ val (i + 1) p = val (i + 1) q := by
  obtain ⟨p1, p2, p3⟩ := pos_iff hp
  obtain ⟨q1, q2, q3⟩ := pos_iff hq
  obtain ⟨v1, v2, v3⟩ := val_eq hp
  obtain ⟨w1, w2, w3⟩ := val_eq hq
  have o : (1 : ℝ) ≠ 0 := one_ne_zero
  rw [Opp, dot_vec, Ne]
  fin_cases i
  · simp only [Fin.zero_eta, zero_add]
    rw [bool_iff p1 q1, v1, w1, ← core_opp hp.1 hp.2 hq.1 hq.2]
    simp only [vec, Matrix.cons_val]
    constructor <;> intro h <;> linarith
  · simp only [Fin.mk_one, Nat.reduceAdd]
    rw [bool_iff p2 q2, v2, w2, ← core_opp hp.2 o hq.2 o]
    simp only [vec, Matrix.cons_val]
    constructor <;> intro h <;> linarith
  · simp only [Fin.reduceFinMk, Nat.reduceAdd]
    rw [bool_iff p3 q3, v3, w3, ← core_opp o hp.1 o hq.1]
    simp only [vec, Matrix.cons_val]
    constructor <;> intro h <;> linarith

/-- Same octant and two equal values: the same ray. -/
theorem eq_of_two (hp : Nz p) (hq : Nz q) (h : oct p = oct q) {i j : Fin 3} (hij : i ≠ j)
    (h1 : val (i + 1) p = val (i + 1) q) (h2 : val (j + 1) p = val (j + 1) q) : p = q := by
  have a := (same_iff_val hp hq i).2 ⟨by rw [h], h1⟩
  have b := (same_iff_val hp hq j).2 ⟨by rw [h], h2⟩
  obtain ⟨x, y⟩ := p; obtain ⟨z, w⟩ := q
  have hx : x ≠ 0 := hp.1
  have hy : y ≠ 0 := hp.2
  have hz : z ≠ 0 := hq.1
  have a1 := a 0 1; have a2 := a 0 2; have a3 := a 1 2
  have b1 := b 0 1; have b2 := b 0 2; have b3 := b 1 2
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | (simp [vec] at a1 a2 a3 b1 b2 b3
       simp_all [mul_comm]
       try exact mul_right_cancel₀ hy (by linarith))

/-- Two rays with parallel projections have no common neighbour. -/
theorem no_common (hr : Nz r) (hpq : p ≠ q) (i : Fin 3) (h : Same i (vec p) (vec q))
    (h1 : dot (vec p) (vec r) = 0) (h2 : dot (vec q) (vec r) = 0) : False := by
  rw [dot_vec] at h1 h2
  apply hpq
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q; obtain ⟨e, f⟩ := r
  have he : e ≠ 0 := hr.1
  have hf : f ≠ 0 := hr.2
  simp only at h1 h2
  fin_cases i
  · have h3 := h 1 2 (by decide) (by decide)
    simp only [vec, Matrix.cons_val] at h3
    have k1 : (a - c) * 1 = 0 := by linear_combination a * h2 - c * h1 - f * h3
    have k2 : (b - d) * 1 = 0 := by linear_combination b * h2 - d * h1 + e * h3
    rw [sub_eq_zero.1 (show a - c = 0 by simpa using k1), sub_eq_zero.1 (show b - d = 0 by simpa using k2)]
  · have := h 0 2 (by decide) (by decide)
    simp [vec] at this
    subst this
    have : e * (a - c) = 0 := by linarith
    rw [sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left he)]
  · have := h 0 1 (by decide) (by decide)
    simp [vec] at this
    subst this
    have : f * (b - d) = 0 := by linarith
    rw [sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hf)]

/-- No ring of four right angles. -/
theorem no_square (h1 : p ≠ q) (h2 : p' ≠ q') (a : dot (vec p) (vec p') = 0)
    (b : dot (vec p) (vec q') = 0) (c : dot (vec q) (vec p') = 0) (d : dot (vec q) (vec q') = 0) :
    False := by
  rw [dot_vec] at a b c d
  obtain ⟨x, y⟩ := p; obtain ⟨z, w⟩ := q; obtain ⟨s, t⟩ := p'; obtain ⟨u, v⟩ := q'
  simp only at a b c d
  have e1 : (x - z) * s + (y - w) * t = 0 := by linarith
  have e2 : (x - z) * u + (y - w) * v = 0 := by linarith
  have k : s * v = t * u := by
    by_contra k
    have k1 : (x - z) * (s * v - t * u) = 0 := by linear_combination v * e1 - t * e2
    have k2 : (y - w) * (s * v - t * u) = 0 := by linear_combination s * e2 - u * e1
    have k' : s * v - t * u ≠ 0 := sub_ne_zero.2 k
    exact h1 (Prod.ext (sub_eq_zero.1 ((mul_eq_zero.1 k1).resolve_right k'))
      (sub_eq_zero.1 ((mul_eq_zero.1 k2).resolve_right k')))
  exact h2 (Prod.ext (show s = u by linear_combination s * b - u * a - y * k)
    (show t = v by linear_combination t * b - v * a + x * k))

end TwelveInterior
