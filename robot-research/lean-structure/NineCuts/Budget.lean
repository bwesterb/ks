import NineCuts.Six
import TwoTerminals.Main
import TwoTerminals.FiveMain

/-!
# The bounds for two directions and up to eight bases (027h, section 2)

`budget`: if two directions cannot both be 1 over at most `j ≤ 8` bases, then the squared `|cos|` of their angle is at most `bud j`.
`two_sum`, `three_sum`: the inequalities (1) and (2).
-/

open scoped InnerProductSpace LinearAlgebra.Projectivization
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)
open SevenApart
open TwoTerminals (Extends absCos)

namespace NineCuts

/-! ### Directions as lines -/

theorem isRays_vec : IsRays vec := TwoTerminals.isRays_all

theorem vec_mk (v : E) (hv : v ≠ 0) : ∃ r : ℝ, r ≠ 0 ∧ vec (Projectivization.mk ℝ v hv) = r • v := TwoTerminals.rep_mk v hv

theorem cosSq_scale {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (u w : E) : cosSq (r • u) (s • w) = cosSq u w := by
  rw [EightMargin.cosSq_smul hs, EightMargin.cosSq_comm, EightMargin.cosSq_smul hr, EightMargin.cosSq_comm]

theorem cosSq_self {u : E} (hu : u ≠ 0) : cosSq u u = 1 := by
  unfold cosSq; rw [real_inner_self_eq_norm_sq]
  have := norm_ne_zero_iff.2 hu
  field_simp

variable {V : Type} {x : V → E} {F G : Finset (Finset V)}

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

theorem Both.mono {u w : E} (h : Both x u w G) (hFG : F ⊆ G) : Both x u w F := by
  obtain ⟨h0, c, h1, h2, h3⟩ := h
  exact ⟨h0, c, h1, fun t ht => h2 t (hFG ht), h3⟩

theorem Both.symm {u w : E} (h : Both x u w F) : Both x w u F := by
  obtain ⟨h0, c, h1, h2, h3⟩ := h
  exact ⟨by rwa [real_inner_comm], c, h1, h2, fun a ha => (h3 a ha).symm⟩

/-- For two rays of the family `Both` is the notion of 027f. -/
theorem both_iff (hx : IsRays x) (a b : V) : Both x (x a) (x b) F ↔ Extends x a b F := by
  have self : ∀ a, ⟪x a, x a⟫_ℝ ≠ 0 := fun a h => hx.ne_zero a (inner_self_eq_zero.1 h)
  constructor
  · rintro ⟨h0, c, h1, h2, h3⟩
    refine ⟨{a, b} ∪ c, noRight_union (noRight_pair h0) h1 ?_, by simp, by simp, fun t ht => ?_⟩
    · rintro q (rfl | rfl) y hy
      · exact (h3 y hy).1
      · exact (h3 y hy).2
    · obtain ⟨y, h4, h5⟩ := h2 t ht; exact ⟨y, h4, Or.inr h5⟩
  · rintro ⟨c, h1, ha, hb, h2⟩
    have key : ∀ a ∈ c, ∀ y ∈ c, ⟪x a, x y⟫_ℝ ≠ 0 := fun a ha y hy => by
      by_cases h : a = y
      · rw [h]; exact self y
      · exact h1 a ha y hy h
    exact ⟨key a ha b hb, c, h1, h2, fun y hy => ⟨key a ha y hy, key b hb y hy⟩⟩

/-- `v` can be 1: `Both` with `u = w = v` is the negation of `ForcesPole`. -/
theorem both_self {v : E} (hv : v ≠ 0) : Both x v v F ↔ ¬EightMargin.ForcesPole x v F := by
  unfold EightMargin.ForcesPole
  constructor
  · rintro ⟨-, c, h1, h2, h3⟩ hf
    obtain ⟨a, ha, h0⟩ := hf c h1 h2
    exact (h3 a ha).1 h0
  · intro h
    push Not at h
    obtain ⟨c, h1, h2, h3⟩ := h
    exact ⟨fun h => hv (inner_self_eq_zero.1 h), c, h1, h2, fun a ha => ⟨h3 a ha, h3 a ha⟩⟩

theorem both_of_lines (hx : IsRays x) {u w : E} (hu : u ≠ 0) (hw : w ≠ 0)
    (h : Extends vec (Projectivization.mk ℝ u hu) (Projectivization.mk ℝ w hw) (F.map (Finset.mapEmbedding (toLine hx)).toEmbedding)) :
    Both x u w F := by
  obtain ⟨h0, c, h1, h2, h3⟩ := (both_iff isRays_vec _ _).2 h
  obtain ⟨r, hr, er⟩ := vec_mk u hu
  obtain ⟨s, hs, es⟩ := vec_mk w hw
  rw [er, es, real_inner_smul_left, real_inner_smul_right] at h0
  refine ⟨fun h => h0 (by rw [h]; ring), {a | toLine hx a ∈ c}, ?_, fun t ht => ?_, fun a ha => ?_⟩
  · intro a ha b hb hab h
    exact h1 _ ha _ hb ((toLine hx).injective.ne hab) ((toLine_orth hx a b).2 h)
  · obtain ⟨y, hy, hyc⟩ := h2 (t.map (toLine hx)) (Finset.mem_map.2 ⟨t, ht, rfl⟩)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hy
    exact ⟨a, ha, hyc⟩
  · obtain ⟨q, -, eq⟩ := toLine_vec hx a
    have := h3 _ ha
    rw [er, es, eq, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right] at this
    exact ⟨fun h => this.1 (by rw [h]; ring), fun h => this.2 (by rw [h]; ring)⟩

/-! ### The bounds -/

/-- From a margin to pairs (027e at the bisector): `|cos| ≥ 1 - 2 d` is enough. -/
theorem extends_of_margin {m : ℕ} {d : ℝ} (hm : Margin m d) (hd : d < 1 / 2) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hc : F.card ≤ m) {a b : V}
    (h : 1 - 2 * d ≤ absCos (x a) (x b)) : Extends x a b F := by
  obtain ⟨v, hv, h1, h2, -⟩ := bisector (hx.ne_zero a) (hx.ne_zero b)
  obtain ⟨c, c1, c2, c3⟩ := hm V x v F hx hv hF hc
  refine (both_iff hx a b).1 ⟨TwoTerminals.inner_ne_of_pos (by linarith), c, c1, c2, fun y hy => ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
  · have := height_two hv (hx.ne_zero a) (hx.ne_zero y) h0; linarith [c3 y hy]
  · have := height_two hv (hx.ne_zero b) (hx.ne_zero y) h0; linarith [c3 y hy]

theorem absCos_sq (u w : E) : absCos u w ^ 2 = cosSq u w := Real.sq_sqrt (cosSq_nonneg u w)

theorem absCos_nonneg (u w : E) : 0 ≤ absCos u w := Real.sqrt_nonneg _

theorem lt_absCos {q : ℝ} {u w : E} (h : q ^ 2 < cosSq u w) : q < absCos u w :=
  lt_of_pow_lt_pow_left₀ 2 (absCos_nonneg u w) (by rwa [absCos_sq])

/-- The bounds for two rays of a family. -/
theorem ray_budget (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) {j : ℕ} (hj : j ≤ 8) (hc : F.card ≤ j) {a b : V}
    (h : bud j < cosSq (x a) (x b)) : Extends x a b F := by
  by_cases hab : a = b
  · subst hab
    refine extends_of_margin EightMargin.margin_eight' (by norm_num) hx hF (hc.trans hj) ?_
    unfold absCos; rw [cosSq_self (hx.ne_zero a)]; norm_num
  have r5 : (1 / √5 : ℝ) ^ 2 = 1 / 5 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  interval_cases j <;> simp only [bud] at h
  · exact TwoTerminals.one_base hx hF (by omega) (lt_absCos (by simpa using h))
  · exact TwoTerminals.one_base hx hF (by omega) (lt_absCos (by simpa using h))
  · exact TwoTerminals.two_bases hx hF hc (lt_absCos (by norm_num; linarith))
  · exact TwoTerminals.three_bases hx hF hc (lt_absCos (by rw [r5]; exact h))
  · exact TwoTerminals.four_bases hx hF hc hab (lt_trans (by linarith [TwoTerminals.p4_high]) (lt_absCos h))
  · exact TwoTerminals.five_bases hx hF hc hab (lt_absCos h).le
  · exact six_bases hx hF hc (lt_absCos h).le
  · exact extends_of_margin margin_seven (by norm_num) hx hF hc (by have := (lt_absCos h).le; linarith)
  · exact extends_of_margin EightMargin.margin_eight (by norm_num) hx hF hc (by have := (lt_absCos h).le; linarith)

/-- **027h, section 2, the table.**  If the directions `u` and `w` cannot both be 1 over at most `j ≤ 8` bases, then `cos² ≤ bud j`. -/
theorem budget (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) {j : ℕ} (hj : j ≤ 8) (hc : F.card ≤ j) {u w : E} (hu : u ≠ 0) (hw : w ≠ 0)
    (h : ¬Both x u w F) : cosSq u w ≤ bud j := by
  by_contra hcon
  refine h (both_of_lines hx hu hw (ray_budget isRays_vec (fun t ht => ?_) hj (by rwa [Finset.card_map]) ?_))
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ht
    exact toLine_base hx (hF s hs)
  · obtain ⟨r, hr, er⟩ := vec_mk u hu
    obtain ⟨s, hs, es⟩ := vec_mk w hw
    rw [er, es, cosSq_scale hr hs]
    exact not_le.1 hcon

/-- **Inequality (1).** -/
theorem two_sum {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : i + j ≤ 9) : bud i + bud j < 1 := by
  have : i ≤ 8 := by omega
  have : j ≤ 8 := by omega
  interval_cases i <;> interval_cases j <;> first | omega | (simp only [bud]; norm_num)

/-- **Inequality (2).** -/
theorem three_sum {i j k : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k) (h : i + j + k ≤ 10) : bud i + bud j + bud k < 1 := by
  have : i ≤ 6 := by omega
  have : j ≤ 6 := by omega
  have : k ≤ 6 := by omega
  interval_cases i <;> interval_cases j <;> interval_cases k <;> first | omega | (simp only [bud]; norm_num)

/-- The largest sum in (2) is `569/576`, at `2 + 2 + 6`, and in (1) `2556801/2560000`, at `1 + 8`. -/
theorem worst : bud 2 + bud 2 + bud 6 = 569 / 576 ∧ bud 1 + bud 8 = 2556801 / 2560000 := by
  constructor <;> (simp only [bud]; norm_num)

end NineCuts
