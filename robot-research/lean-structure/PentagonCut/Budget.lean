import PentagonCut.Statement
import SevenApart.Pairs
import SevenApart.Main
import EightMargin.Main
import TwoTerminals.Main
import TwoTerminals.FiveMain

/-!
# Two directions and a list of bases

`budget`: the table `cap` for two directions (vectors, not necessarily rays of the family) and one optional extra base through two rays of the
family.  The first part follows `NineCuts/Budget.lean` (027h), which was not finished when this file was written.
-/

open scoped InnerProductSpace LinearAlgebra.Projectivization
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)
open SevenApart
open TwoTerminals (Extends absCos)

namespace PentagonCut

theorem cosSq_nonneg (u w : E) : 0 ≤ cosSq u w := by unfold cosSq; positivity

theorem cosSq_comm (u w : E) : cosSq u w = cosSq w u := EightMargin.cosSq_comm u w

theorem cosSq_self {u : E} (hu : u ≠ 0) : cosSq u u = 1 := by
  unfold cosSq; rw [real_inner_self_eq_norm_sq]
  have := norm_ne_zero_iff.2 hu
  field_simp

theorem cosSq_scale {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (u w : E) : cosSq (r • u) (s • w) = cosSq u w := by
  rw [EightMargin.cosSq_smul hs, cosSq_comm, EightMargin.cosSq_smul hr, cosSq_comm]

theorem cosSq_le_one (u w : E) : cosSq u w ≤ 1 := by
  unfold cosSq
  apply div_le_one_of_le₀ _ (by positivity)
  rw [← mul_pow]
  exact sq_le_sq' (by linarith [abs_le.1 (abs_real_inner_le_norm u w)]) (real_inner_le_norm u w)

theorem absCos_sq (u w : E) : absCos u w ^ 2 = cosSq u w := Real.sq_sqrt (cosSq_nonneg u w)

theorem absCos_nonneg (u w : E) : 0 ≤ absCos u w := Real.sqrt_nonneg _

theorem lt_absCos {q : ℝ} {u w : E} (h : q ^ 2 < cosSq u w) : q < absCos u w :=
  lt_of_pow_lt_pow_left₀ 2 (absCos_nonneg u w) (by rwa [absCos_sq])

variable {V : Type} {x : V → E} {F : Finset (Finset V)}

theorem noRight_union {S c : Set V} (h1 : NoRightAngle x S) (h2 : NoRightAngle x c) (h : ∀ q ∈ S, ∀ y ∈ c, ⟪x q, x y⟫_ℝ ≠ 0) :
    NoRightAngle x (S ∪ c) := by
  rintro p (hp | hp) q (hq | hq) hne
  · exact h1 p hp q hq hne
  · exact h p hp q hq
  · rw [real_inner_comm]; exact h q hq p hp
  · exact h2 p hp q hq hne

theorem noRight_single (a : V) : NoRightAngle x {a} := by
  rintro p rfl q rfl hne; exact absurd rfl hne

/-- From a margin to pairs (027e at the bisector): `|cos| ≥ 1 - 2 d` is enough. -/
theorem extends_of_margin {m : ℕ} {d : ℝ} (hm : Margin m d) (hd : d < 1 / 2) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hc : F.card ≤ m) {a b : V}
    (h : 1 - 2 * d ≤ absCos (x a) (x b)) : Extends x a b F := by
  have hab := TwoTerminals.inner_ne_of_pos (x := x) (a := a) (b := b) (by linarith)
  obtain ⟨v, hv, h1, h2⟩ := midpoint (hx.ne_zero a) (hx.ne_zero b)
  change (1 + absCos (x a) (x b)) / 2 ≤ _ at h1
  change (1 + absCos (x a) (x b)) / 2 ≤ _ at h2
  obtain ⟨c, c1, c2, c3⟩ := hm V x v F hx hv hF hc
  refine ⟨{a} ∪ ({b} ∪ c), noRight_union (noRight_single a) (noRight_union (noRight_single b) c1 ?_) ?_, by simp, by simp, fun t ht => ?_⟩
  · rintro q rfl y hy h0
    have := height_two hv (hx.ne_zero q) (hx.ne_zero y) h0; linarith [c3 y hy]
  · rintro q rfl y (rfl | hy) h0
    · exact hab h0
    · have := height_two hv (hx.ne_zero q) (hx.ne_zero y) h0; linarith [c3 y hy]
  · obtain ⟨y, hy, hyc⟩ := c2 t ht; exact ⟨y, hy, Or.inr (Or.inr hyc)⟩

theorem cap_nonneg (j : ℕ) : 0 ≤ cap j := by unfold cap; split <;> positivity

theorem cap_ge {j : ℕ} (h : 9 ≤ j) : cap j = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]; rfl

theorem cap_le_one (j : ℕ) : cap j ≤ 1 := by unfold cap; split <;> norm_num

theorem cap_mono : Monotone cap := by
  refine monotone_nat_of_le_succ fun n => ?_
  rcases Nat.lt_or_ge n 9 with h | h
  · interval_cases n <;> simp only [cap] <;> norm_num
  · rw [cap_ge h, cap_ge (by omega)]

/-- `f(i) + f(j) < 1` if `i, j ≥ 1` and `i + j ≤ 9`. -/
theorem cap_add {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : i + j ≤ 9) : cap i + cap j < 1 := by
  have : i ≤ 8 := by omega
  have : j ≤ 8 := by omega
  interval_cases i <;> interval_cases j <;> first | omega | (simp only [cap]; norm_num)

/-- The bounds for two rays of a family. -/
theorem ray_budget (h6 : SixBases) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) {j : ℕ} (hc : F.card ≤ j) {a b : V}
    (h : cap j < cosSq (x a) (x b)) : Extends x a b F := by
  have hj : j ≤ 8 := by
    by_contra hcon
    rw [cap_ge (by omega)] at h
    exact absurd h (not_lt.2 (cosSq_le_one _ _))
  by_cases hab : a = b
  · subst hab
    refine extends_of_margin EightMargin.margin_eight' (by norm_num) hx hF (hc.trans hj) ?_
    unfold absCos; rw [cosSq_self (hx.ne_zero a)]; norm_num
  have r5 : (1 / √5 : ℝ) ^ 2 = 1 / 5 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  interval_cases j <;> simp only [cap] at h
  · exact TwoTerminals.one_base hx hF (by omega) (lt_absCos (by simpa using h))
  · exact TwoTerminals.one_base hx hF (by omega) (lt_absCos (by simpa using h))
  · exact TwoTerminals.two_bases hx hF hc (lt_absCos (by norm_num; linarith))
  · exact TwoTerminals.three_bases hx hF hc (lt_absCos (by rw [r5]; exact h))
  · exact TwoTerminals.four_bases hx hF hc hab (lt_trans (by linarith [TwoTerminals.p4_high]) (lt_absCos h))
  · exact TwoTerminals.five_bases hx hF hc hab (lt_absCos h).le
  · exact h6 V x F a b hx hF hc (lt_absCos (by norm_num; linarith)).le
  · exact extends_of_margin margin_seven (by norm_num) hx hF hc (by have := (lt_absCos h).le; linarith)
  · exact extends_of_margin EightMargin.margin_eight (by norm_num) hx hF hc (by have := (lt_absCos h).le; linarith)

/-! ### All lines of space -/

abbrev Line : Type := ℙ ℝ E

noncomputable def vec (l : Line) : E := l.rep

theorem isRays_vec : IsRays vec := TwoTerminals.isRays_all

theorem vec_mk (v : E) (hv : v ≠ 0) : ∃ r : ℝ, r ≠ 0 ∧ vec (Projectivization.mk ℝ v hv) = r • v := TwoTerminals.rep_mk v hv

/-- The rays of a family as lines. -/
noncomputable def toLine (hx : IsRays x) : V ↪ Line where
  toFun a := Projectivization.mk ℝ (x a) (hx.ne_zero a)
  inj' a b h := by
    by_contra hab
    obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 h
    exact hx.not_parallel b a (Ne.symm hab) r hr.symm

theorem toLine_vec (hx : IsRays x) (a : V) : ∃ r : ℝ, r ≠ 0 ∧ vec (toLine hx a) = r • x a := vec_mk _ _

theorem toLine_orth (hx : IsRays x) (a b : V) : ⟪vec (toLine hx a), vec (toLine hx b)⟫_ℝ = 0 ↔ ⟪x a, x b⟫_ℝ = 0 := by
  obtain ⟨r, hr, h⟩ := toLine_vec hx a
  obtain ⟨s, hs, h'⟩ := toLine_vec hx b
  rw [h, h', real_inner_smul_left, real_inner_smul_right]
  simp [hr, hs]

theorem toLine_base (hx : IsRays x) {t : Finset V} (ht : IsBase x t) : IsBase vec (t.map (toLine hx)) := by
  classical
  obtain ⟨p, q, r, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
  refine SimpleGraph.is3Clique_iff.2 ⟨toLine hx p, toLine hx q, toLine hx r, ?_, ?_, ?_, by simp [Finset.map_insert]⟩
  · exact ⟨(toLine hx).injective.ne h1.ne, (toLine_orth hx _ _).2 h1.2⟩
  · exact ⟨(toLine hx).injective.ne h2.ne, (toLine_orth hx _ _).2 h2.2⟩
  · exact ⟨(toLine hx).injective.ne h3.ne, (toLine_orth hx _ _).2 h3.2⟩

/-- **The table for two directions** `u`, `w`, with one extra base `y, z, n` whose third ray `n` need not belong to the family.  If `F` has at
most `j` members (`j - 1` if the extra base is used) and `cos²` exceeds `cap j`, there is a selection for `F` without a ray perpendicular to
`u` or `w`; with the extra base it contains `y` or `z`, or `n` is perpendicular to neither `u` nor `w`. -/
theorem budget (h6 : SixBases) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) {j : ℕ} {u w : E} (hu : u ≠ 0) (hw : w ≠ 0)
    (h : cap j < cosSq u w) (D : Option (V × V × E))
    (hD : ∀ y z n, D = some (y, z, n) → ⟪x y, x z⟫_ℝ = 0 ∧ n ≠ 0 ∧ ⟪x y, n⟫_ℝ = 0 ∧ ⟪x z, n⟫_ℝ = 0)
    (hc : F.card + (if D.isSome then 1 else 0) ≤ j) :
    ∃ s : Set V, NoRightAngle x s ∧ (∀ t ∈ F, ∃ a ∈ t, a ∈ s) ∧ (∀ a ∈ s, ⟪u, x a⟫_ℝ ≠ 0 ∧ ⟪w, x a⟫_ℝ ≠ 0) ∧
      ∀ y z n, D = some (y, z, n) → y ∈ s ∨ z ∈ s ∨ ⟪u, n⟫_ℝ ≠ 0 ∧ ⟪w, n⟫_ℝ ≠ 0 := by
  classical
  let L := F.map (Finset.mapEmbedding (toLine hx)).toEmbedding
  obtain ⟨X, hX1, hX2, hX3⟩ : ∃ X : Finset (Finset Line), (∀ t ∈ X, IsBase vec t) ∧ (X.card ≤ if D.isSome then 1 else 0) ∧
      ∀ y z n, D = some (y, z, n) → ∀ hn : n ≠ 0, {toLine hx y, toLine hx z, Projectivization.mk ℝ n hn} ∈ X := by
    rcases D with _ | ⟨y, z, n⟩
    · exact ⟨∅, by simp, by simp, by simp⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hD y z n rfl
      refine ⟨{{toLine hx y, toLine hx z, Projectivization.mk ℝ n h2}}, fun t ht => ?_, by simp, ?_⟩
      swap
      · rintro y' z' n' h hn
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp
      rw [Finset.mem_singleton] at ht
      subst ht
      obtain ⟨r, hr, er⟩ := vec_mk n h2
      obtain ⟨p, hp, ep⟩ := toLine_vec hx y
      obtain ⟨q, hq, eq⟩ := toLine_vec hx z
      have ne : ∀ a b : Line, ⟪vec a, vec b⟫_ℝ = 0 → a ≠ b := fun a b h e => by
        subst e; exact isRays_vec.ne_zero a (inner_self_eq_zero.1 h)
      have o1 := (toLine_orth hx y z).2 h1
      have o2 : ⟪vec (toLine hx y), vec (Projectivization.mk ℝ n h2)⟫_ℝ = 0 := by
        rw [er, ep, real_inner_smul_left, real_inner_smul_right, h3]; ring
      have o3 : ⟪vec (toLine hx z), vec (Projectivization.mk ℝ n h2)⟫_ℝ = 0 := by
        rw [er, eq, real_inner_smul_left, real_inner_smul_right, h4]; ring
      exact SimpleGraph.is3Clique_iff.2 ⟨_, _, _, ⟨ne _ _ o1, o1⟩, ⟨ne _ _ o2, o2⟩, ⟨ne _ _ o3, o3⟩, rfl⟩
  obtain ⟨r, hr, er⟩ := vec_mk u hu
  obtain ⟨s, hs, es⟩ := vec_mk w hw
  obtain ⟨c, c1, ca, cb, c2⟩ := ray_budget h6 isRays_vec (F := L ∪ X) (j := j) (a := Projectivization.mk ℝ u hu) (b := Projectivization.mk ℝ w hw)
    (fun t ht => by
      rcases Finset.mem_union.1 ht with ht | ht
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ht
        exact toLine_base hx (hF s hs)
      · exact hX1 t ht)
    ((Finset.card_union_le _ _).trans (by rw [Finset.card_map]; exact (Nat.add_le_add_left hX2 _).trans hc))
    (by rwa [er, es, cosSq_scale hr hs])
  have key : ∀ a ∈ c, ∀ y ∈ c, ⟪vec a, vec y⟫_ℝ ≠ 0 := fun a ha y hy => by
    by_cases h : a = y
    · rw [h]; exact fun h => isRays_vec.ne_zero y (inner_self_eq_zero.1 h)
    · exact c1 a ha y hy h
  have ku : ∀ y ∈ c, ⟪u, vec y⟫_ℝ ≠ 0 ∧ ⟪w, vec y⟫_ℝ ≠ 0 := fun y hy => by
    have k1 := key _ ca y hy
    have k2 := key _ cb y hy
    rw [er, real_inner_smul_left] at k1
    rw [es, real_inner_smul_left] at k2
    exact ⟨right_ne_zero_of_mul k1, right_ne_zero_of_mul k2⟩
  refine ⟨{a | toLine hx a ∈ c}, ?_, fun t ht => ?_, fun a ha => ?_, fun y z n hDD => ?_⟩
  · intro a ha b hb hab h
    exact c1 _ ha _ hb ((toLine hx).injective.ne hab) ((toLine_orth hx a b).2 h)
  · obtain ⟨y, hy, hyc⟩ := c2 (t.map (toLine hx)) (Finset.mem_union_left _ (Finset.mem_map.2 ⟨t, ht, rfl⟩))
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hy
    exact ⟨a, ha, hyc⟩
  · obtain ⟨q, -, eq⟩ := toLine_vec hx a
    have := ku _ ha
    rw [eq, real_inner_smul_right, real_inner_smul_right] at this
    exact ⟨right_ne_zero_of_mul this.1, right_ne_zero_of_mul this.2⟩
  · obtain ⟨-, h2, -, -⟩ := hD y z n hDD
    obtain ⟨l, hl, hlc⟩ := c2 {toLine hx y, toLine hx z, Projectivization.mk ℝ n h2} (Finset.mem_union_right _ (hX3 y z n hDD h2))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact Or.inl hlc
    · exact Or.inr (Or.inl hlc)
    · obtain ⟨q, -, eq⟩ := vec_mk n h2
      have := ku _ hlc
      rw [eq, real_inner_smul_right, real_inner_smul_right] at this
      exact Or.inr (Or.inr ⟨right_ne_zero_of_mul this.1, right_ne_zero_of_mul this.2⟩)

/-- At most eight bases: a direction can be 1. -/
theorem one_can (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hc : F.card ≤ 8) {v : E} (hv : v ≠ 0) :
    ∃ s : Set V, NoRightAngle x s ∧ (∀ t ∈ F, ∃ a ∈ t, a ∈ s) ∧ ∀ a ∈ s, ⟪v, x a⟫_ℝ ≠ 0 := by
  obtain ⟨c, c1, c2, c3⟩ := EightMargin.margin_eight V x v F hx hv hF hc
  refine ⟨c, c1, c2, fun a ha h0 => ?_⟩
  have := c3 a ha
  unfold ThreeSquares.cosSq at this
  rw [h0] at this
  norm_num at this

end PentagonCut
