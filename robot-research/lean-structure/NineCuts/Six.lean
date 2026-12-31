import NineCuts.Data.T6E
import NineCuts.Statement
import SevenApart.Pairs
import EightMargin.Main
import TwoTerminals.Four

/-!
# Two rays with `|cos| ≥ 7/8` and six bases (027h, section 1)
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)
open SevenApart
open TwoTerminals (Extends absCos)

namespace NineCuts

theorem tilt6 : EightMargin.Tilt (fun t : Fin table6.m => (table6.p t : ℝ)) (NineRequired.wid 32 fun (t : Fin table6.m) k => (table6.w t k : ℝ))
    (table6.P : ℝ) (84361421832 : ℕ) (391911617 : ℕ) (1 / 16) (84371421833 : ℕ) :=
  tiltM (M := 30) table6_ok (by norm_num) table6_lines (by norm_num)

theorem cosSq_nonneg (u w : E) : 0 ≤ cosSq u w := by unfold cosSq; positivity

theorem cosSq_nn (v a : E) (ha : a ≠ 0) : cosSq v (nn a) = cosSq v a := by
  unfold nn; exact EightMargin.cosSq_smul (inv_ne_zero (norm_ne_zero_iff.2 ha)) v a

theorem cosSq_neg (v a : E) : cosSq v (-a) = cosSq v a := by
  have := EightMargin.cosSq_smul (r := -1) (by norm_num) v a
  rwa [neg_one_smul] at this

/-- The bisector `v` of two lines with `p = |cos|`: both have height `(1 + p) / 2`; in a base with one ray perpendicular to the
first line and another one perpendicular to the second, the third ray has height at least `2 p / (1 + p)`. -/
theorem bisector {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) : ∃ v : E, v ≠ 0 ∧ (1 + absCos a b) / 2 ≤ cosSq v a ∧ (1 + absCos a b) / 2 ≤ cosSq v b ∧
    ∀ y y' z : E, y ≠ 0 → y' ≠ 0 → z ≠ 0 → ⟪z, y⟫_ℝ = 0 → ⟪z, y'⟫_ℝ = 0 → ⟪y, y'⟫_ℝ = 0 → ⟪a, y⟫_ℝ = 0 → ⟪b, y'⟫_ℝ = 0 →
      2 * absCos a b / (1 + absCos a b) ≤ cosSq v z := by
  obtain ⟨u, w, hu, hw, h0, hp, ea, eb, za, zb⟩ : ∃ u w : E, ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ 0 ≤ ⟪u, w⟫_ℝ ∧ absCos a b = ⟪u, w⟫_ℝ ∧
      (∀ v, cosSq v a = cosSq v u) ∧ (∀ v, cosSq v b = cosSq v w) ∧ (∀ y, ⟪a, y⟫_ℝ = 0 → ⟪u, nn y⟫_ℝ = 0) ∧
        ∀ y, ⟪b, y⟫_ℝ = 0 → ⟪w, nn y⟫_ℝ = 0 := by
    have e := TwoTerminals.absCos_eq a b
    rcases abs_cases ⟪nn a, nn b⟫_ℝ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨nn a, nn b, nn_norm ha, nn_norm hb, h2, e.trans h1, fun v => (cosSq_nn v a ha).symm, fun v => (cosSq_nn v b hb).symm,
        fun y => nn_orth, fun y => nn_orth⟩
    · exact ⟨nn a, -nn b, nn_norm ha, by rw [norm_neg]; exact nn_norm hb, by rw [inner_neg_right]; linarith,
        by rw [inner_neg_right]; exact e.trans h1, fun v => (cosSq_nn v a ha).symm, fun v => by rw [cosSq_neg]; exact (cosSq_nn v b hb).symm,
        fun y => nn_orth, fun y h => by rw [inner_neg_left, nn_orth h, neg_zero]⟩
  rw [hp]
  have uu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have ww : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
  set p := ⟪u, w⟫_ℝ with hpd
  have wu : ⟪w, u⟫_ℝ = p := by rw [real_inner_comm]
  have nv : ‖u + w‖ ^ 2 = 2 * (1 + p) := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right, uu, ww, wu]; ring
  have p1 : 0 < 1 + p := by linarith
  have key : ∀ z, ‖z‖ = 1 → cosSq (u + w) z = (⟪u, z⟫_ℝ + ⟪w, z⟫_ℝ) ^ 2 / (2 * (1 + p)) := fun z hz => by
    unfold cosSq; rw [nv, hz, inner_add_left]; norm_num
  refine ⟨u + w, fun h => ?_, ?_, ?_, ?_⟩
  · rw [h, norm_zero] at nv; linarith
  · rw [ea, key u hu, uu, wu, div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
  · rw [eb, key w hw, ww, div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
  · intro y y' z hy hy' hz zy zy' yy' ay by'
    rw [← cosSq_nn _ z hz, key _ (nn_norm hz)]
    have ex := expand (nn_norm hz) (nn_norm hy) (nn_norm hy') (nn_orth zy) (nn_orth zy') (nn_orth yy') w
    have e : p = ⟪u, nn z⟫_ℝ * ⟪w, nn z⟫_ℝ := by
      have e1 := congrArg (fun q => ⟪u, q⟫_ℝ) ex
      simp only [inner_add_right, real_inner_smul_right] at e1
      rw [za y ay, zb y' by'] at e1
      rw [hpd, e1]; ring
    rw [div_le_div_iff₀ p1 (by linarith)]
    nlinarith [sq_nonneg (⟪u, nn z⟫_ℝ - ⟪w, nn z⟫_ℝ)]

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {a b : V}

theorem noRight_union {S c : Set V} (h1 : NoRightAngle x S) (h2 : NoRightAngle x c) (h : ∀ q ∈ S, ∀ y ∈ c, ⟪x q, x y⟫_ℝ ≠ 0) :
    NoRightAngle x (S ∪ c) := by
  rintro p (hp | hp) q (hq | hq) hne
  · exact h1 p hp q hq hne
  · exact h p hp q hq
  · rw [real_inner_comm]; exact h q hq p hp
  · exact h2 p hp q hq hne

theorem noRight_pair {a b : V} (h : ⟪x a, x b⟫_ℝ ≠ 0) : NoRightAngle x {a, b} := by
  rintro p (rfl | rfl) q (rfl | rfl) hne
  · exact absurd rfl hne
  · exact h
  · rw [real_inner_comm]; exact h
  · exact absurd rfl hne

/-- **027h, section 1**: two rays with `|cos| ≥ 7/8` can both be 1 over at most six bases.  (`a = b` is allowed.) -/
theorem six_bases (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h6 : F.card ≤ 6) (h : 7 / 8 ≤ absCos (x a) (x b)) : Extends x a b F := by
  classical
  have hab := TwoTerminals.inner_ne_of_pos (x := x) (a := a) (b := b) (by linarith)
  obtain ⟨v, hv, h1, h2, h3⟩ := bisector (hx.ne_zero a) (hx.ne_zero b)
  set p := absCos (x a) (x b)
  -- heights of the rays perpendicular to `a` or to `b`
  have la : ∀ y, ⟪x a, x y⟫_ℝ = 0 → cosSq v (x y) ≤ 1 / 16 := fun y hy => by
    have := height_two hv (hx.ne_zero a) (hx.ne_zero y) hy; linarith
  have lb : ∀ y, ⟪x b, x y⟫_ℝ = 0 → cosSq v (x y) ≤ 1 / 16 := fun y hy => by
    have := height_two hv (hx.ne_zero b) (hx.ne_zero y) hy; linarith
  let A : Set V := {y | ⟪x a, x y⟫_ℝ ≠ 0 ∧ ⟪x b, x y⟫_ℝ ≠ 0 ∧ 0 < cosSq v (x y)}
  have nA : ∀ y, y ∉ A → ⟪x a, x y⟫_ℝ = 0 ∨ ⟪x b, x y⟫_ℝ = 0 ∨ cosSq v (x y) = 0 := fun y hy => by
    by_contra hcon
    push Not at hcon
    exact hy ⟨hcon.1, hcon.2.1, lt_of_le_of_ne (cosSq_nonneg _ _) (Ne.symm hcon.2.2)⟩
  have lA : ∀ y, y ∉ A → cosSq v (x y) ≤ 1 / 16 := fun y hy => by
    rcases nA y hy with h | h | h
    · exact la y h
    · exact lb y h
    · rw [h]; norm_num
  let F' : Finset (Finset V) := {t ∈ F | a ∉ t ∧ b ∉ t}
  have hF' : ∀ t ∈ F', IsBase x t := fun t ht => hF t (Finset.mem_filter.1 ht).1
  have c6 : F'.card ≤ 6 := (Finset.card_filter_le _ _).trans h6
  -- a selection for `F'` that respects `a` and `b` is enough
  have fin : ∀ c : Set V, NoRightAngle x c → (∀ y ∈ c, ⟪x a, x y⟫_ℝ ≠ 0 ∧ ⟪x b, x y⟫_ℝ ≠ 0) → (∀ t ∈ F', ∃ y ∈ t, y ∈ c) → Extends x a b F := by
    intro c c1 c2 c3
    refine ⟨{a, b} ∪ c, noRight_union (noRight_pair hab) c1 ?_, by simp, by simp, fun t ht => ?_⟩
    · rintro q (rfl | rfl) y hy
      · exact (c2 y hy).1
      · exact (c2 y hy).2
    · by_cases h1 : a ∈ t
      · exact ⟨a, h1, by simp⟩
      by_cases h2 : b ∈ t
      · exact ⟨b, h2, by simp⟩
      obtain ⟨y, h3, h4⟩ := c3 t (Finset.mem_filter.2 ⟨ht, h1, h2⟩)
      exact ⟨y, h3, Or.inr h4⟩
  by_cases hs : ∃ T ∈ F', ∃ z, ∀ y ∈ T, y ∈ A → y = z
  · -- a base with at most one available ray
    obtain ⟨T, hT, z₀, hz₀⟩ := hs
    have hB := hF' T hT
    have aT := (Finset.mem_filter.1 hT).2.1
    have bT := (Finset.mem_filter.1 hT).2.2
    obtain ⟨z, zT, zA⟩ : ∃ z ∈ T, z ∈ A := by
      by_contra hcon
      push Not at hcon
      obtain ⟨p, q, r, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 hB
      have := height_sum hx hv hB (a := p) (b := q) (c := r) (by simp) (by simp) (by simp) h1.ne h2.ne h3.ne
      linarith [lA p (hcon p (by simp)), lA q (hcon q (by simp)), lA r (hcon r (by simp))]
    obtain ⟨y, yT, zy, -⟩ := third_of hB z z
    obtain ⟨y', yT', zy', yy'⟩ := third_of hB z y
    have only : ∀ q ∈ T, z ≠ q → q ∉ A := fun q hq hne hqA => hne ((hz₀ z zT zA).trans (hz₀ q hq hqA).symm)
    have sum := height_sum hx hv hB zT yT yT' zy zy' yy'
    have o := fun {p q} hp hq hne => (hB.isClique (x := p) hp (y := q) hq hne).2
    have hz : 14 / 15 ≤ cosSq v (x z) := by
      have q1 := lA y (only y yT zy)
      have q2 := lA y' (only y' yT' zy')
      have p1 : (14 : ℝ) / 15 ≤ 2 * p / (1 + p) := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      rcases nA y (only y yT zy) with i | i | i
      · rcases nA y' (only y' yT' zy') with j | j | j
        · exact absurd (SevenApart.separate hx hB aT yT yT' i j) yy'
        · exact p1.trans (h3 _ _ _ (hx.ne_zero y) (hx.ne_zero y') (hx.ne_zero z) (o zT yT zy) (o zT yT' zy') (o yT yT' yy') i j)
        · linarith
      · rcases nA y' (only y' yT' zy') with j | j | j
        · exact p1.trans (h3 _ _ _ (hx.ne_zero y') (hx.ne_zero y) (hx.ne_zero z) (o zT yT' zy') (o zT yT zy) (o yT' yT yy'.symm) j i)
        · exact absurd (SevenApart.separate hx hB bT yT yT' i j) yy'
        · linarith
      · linarith
    obtain ⟨c, c1, c2, c3⟩ := margin_five V x v (F'.erase T) hx hv (fun t ht => hF' t (Finset.mem_of_mem_erase ht))
      (by rw [Finset.card_erase_of_mem hT]; omega)
    refine fin ({z} ∪ c) (noRight_union (by rintro p rfl q rfl hne; exact absurd rfl hne) c1 ?_) ?_ ?_
    · rintro q rfl y hy h0
      have := height_two hv (hx.ne_zero q) (hx.ne_zero y) h0
      linarith [c3 y hy]
    · rintro y (rfl | hy)
      · exact ⟨zA.1, zA.2.1⟩
      · exact ⟨fun h0 => by linarith [c3 y hy, la y h0], fun h0 => by linarith [c3 y hy, lb y h0]⟩
    · intro t ht
      by_cases h : t = T
      · exact ⟨z, h ▸ zT, Or.inl rfl⟩
      · obtain ⟨y, h1, h2⟩ := c2 t (Finset.mem_erase.2 ⟨h, ht⟩)
        exact ⟨y, h1, Or.inr h2⟩
  · -- every base has two available rays: the arcs
    push Not at hs
    by_contra hcon
    have S := tilt6
    have P0 : ((table6.P : ℕ) : ℝ) = 100000000006 := by rw [table6_P]; norm_num
    refine absurd (winners (A := A) (F := F') hx hv hF' (fun y hy => hy.2.2) (fun c c1 c2 => ?_) S.p_nonneg S.w_nonneg S.w_le (by norm_num) S.contact
      (fun _ => 84361421832) fun T hT => ?_) (not_le.2 ?_)
    · by_contra hc
      push Not at hc
      exact hcon (fin c c2 (fun y hy => ⟨(c1 hy).1, (c1 hy).2.1⟩) hc)
    · have hB := hF' T hT
      obtain ⟨y₁, m1, A1, -⟩ := hs T hT a
      obtain ⟨y₂, m2, A2, h12⟩ := hs T hT y₁
      obtain ⟨y₃, m3, h13, h23⟩ := third_of hB y₁ y₂
      have sum := height_sum hx hv hB m1 m2 m3 h12.symm h13 h23
      by_cases A3 : y₃ ∈ A
      · refine Or.inl ⟨y₁, m1, y₂, m2, y₃, m3, h12.symm, h13, h23, A1, A2, A3, ?_⟩
        have := S.triple _ _ _ A1.2.2 A2.2.2 A3.2.2 sum
        push_cast at this
        exact this
      · refine Or.inr ⟨y₁, m1, y₂, m2, h12.symm, A1, A2, ?_⟩
        have := S.pair _ _ A1.2.2 A2.2.2 (by linarith [lA y₃ A3]) (by linarith [cosSq_nonneg v (x y₃)])
        push_cast at this
        linarith
    · rw [S.sum, P0, Finset.sum_const, nsmul_eq_mul]
      push_cast
      interval_cases F'.card <;> norm_num [Nat.choose]

end NineCuts
