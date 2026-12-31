import ClosedNeighbourhood.Statement
import OneSide.Basic
import OneCut.Main

/-! # Section 1: the horizontal rays, the contact sets, the pairs -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut OneSide

namespace ClosedNeighbourhood

variable {V : Type} {x : V → E} {v : V} {S W A c : Set V}

/-! ### Colourings, with triples -/

theorem col_hit (hc : IsColouring x A c) {a b d : V} (ha : a ∈ A) (hb : b ∈ A) (hd : d ∈ A) (ab : Orth x a b)
    (ad : Orth x a d) (bd : Orth x b d) : a ∈ c ∨ b ∈ c ∨ d ∈ c := by
  obtain ⟨i, hi⟩ := hc.meets _ (isBase_of ab ad bd) (by intro i; fin_cases i <;> assumption)
  fin_cases i
  exacts [Or.inl hi, Or.inr (Or.inl hi), Or.inr (Or.inr hi)]

theorem col_indep (hx : IsRays x) (hc : IsColouring x A c) {a b : V} (ha : a ∈ c) (hb : b ∈ c) : ¬Orth x a b :=
  fun o => hc.not_orth a ha b hb (hx.ne_of_orth o) o

theorem col_mk (h1 : c ⊆ A) (h2 : ∀ a ∈ c, ∀ b ∈ c, ¬Orth x a b)
    (h3 : ∀ a b d, a ∈ A → b ∈ A → d ∈ A → Orth x a b → Orth x a d → Orth x b d → a ∈ c ∨ b ∈ c ∨ d ∈ c) :
    IsColouring x A c := by
  refine ⟨h1, fun a ha b hb _ => h2 a ha b hb, fun T hT hA => ?_⟩
  rcases h3 (T 0) (T 1) (T 2) (hA 0) (hA 1) (hA 2) (hT 0 1 (by decide)) (hT 0 2 (by decide)) (hT 1 2 (by decide))
    with h | h | h
  exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

/-! ### The horizontal rays -/

/-- Two horizontal neighbours of a horizontal ray are equal: the right angles in `H` are a matching. -/
theorem partner_unique (hx : IsRays x) {h k k' : V} (vh : Orth x v h) (vk : Orth x v k) (vk' : Orth x v k')
    (hk : Orth x h k) (hk' : Orth x h k') : k = k' :=
  common_unique hx (hx.ne_of_orth vh) (orth_symm vk) (orth_symm hk) (orth_symm vk') (orth_symm hk')

/-- An active ray has at most one horizontal neighbour. -/
theorem horizontal_unique (hx : IsRays x) {a h k : V} (ha : a ∈ active x v) (vh : Orth x v h) (vk : Orth x v k)
    (oh : Orth x h a) (ok : Orth x k a) : h = k :=
  common_unique hx (Ne.symm ha.1) (orth_symm vh) oh (orth_symm vk) ok

/-- The contact sets are disjoint. -/
theorem contact_disjoint (hx : IsRays x) {h k : V} (vh : Orth x v h) (vk : Orth x v k) (hk : h ≠ k) :
    Disjoint (contact x v h) (contact x v k) :=
  Set.disjoint_left.2 fun _ h1 h2 => hk (horizontal_unique hx h1.1 vh vk h1.2 h2.2)

/-- The pairs of all `M_h` are a matching: an active ray has at most one partner. -/
theorem pair_unique (hx : IsRays x) {h k a b b' : V} (vh : Orth x v h) (vk : Orth x v k) (p : IsPair x v h a b)
    (q : IsPair x v k a b') : h = k ∧ b = b' := by
  obtain rfl := horizontal_unique hx p.left vh vk p.ha q.ha
  exact ⟨rfl, third_unique hx p.ha (orth_symm p.hb) (orth_symm p.ab) (orth_symm q.hb) (orth_symm q.ab)⟩

theorem IsPair.symm {h a b : V} (p : IsPair x v h a b) : IsPair x v h b a := ⟨p.right, p.left, orth_symm p.ab, p.hb, p.ha⟩

/-- A mate of a horizontal ray in a base without `v` is active. -/
theorem active_of (hx : IsRays x) {h a b : V} (vh : Orth x v h) (ha : Orth x h a) (hb : Orth x h b) (ab : Orth x a b)
    (av : a ≠ v) (bv : b ≠ v) : a ∈ active x v :=
  ⟨av, fun o => bv (third_unique hx ha (orth_symm hb) (orth_symm ab) vh o)⟩

theorem isPair_of (hx : IsRays x) {h a b : V} (vh : Orth x v h) (ha : Orth x h a) (hb : Orth x h b) (ab : Orth x a b)
    (av : a ≠ v) (bv : b ≠ v) : IsPair x v h a b :=
  ⟨active_of hx vh ha hb ab av bv, active_of hx vh hb ha (orth_symm ab) bv av, ab, ha, hb⟩

/-- **The three kinds of bases**: through `v`, with exactly one horizontal ray and a pair, untouched. -/
theorem base_cases (hx : IsRays x) {a b d : V} (ab : Orth x a b) (ad : Orth x a d) (bd : Orth x b d) {C : Prop}
    (h1 : a = v ∨ b = v ∨ d = v → C)
    (h2 : ∀ h p q, Orth x v h → IsPair x v h p q → ({a, b, d} : Set V) = {h, p, q} → C)
    (h3 : a ∈ active x v → b ∈ active x v → d ∈ active x v → C) : C := by
  by_cases hv : a = v ∨ b = v ∨ d = v
  · exact h1 hv
  push Not at hv
  obtain ⟨av, bv, dv⟩ := hv
  by_cases va : Orth x v a
  · exact h2 a b d va (isPair_of hx va ab ad bd bv dv) rfl
  by_cases vb : Orth x v b
  · exact h2 b a d vb (isPair_of hx vb (orth_symm ab) bd ad av dv) (by ext; simp; tauto)
  by_cases vd : Orth x v d
  · exact h2 d a b vd (isPair_of hx vd (orth_symm ad) (orth_symm bd) ab av bv) (by ext; simp; tauto)
  exact h3 ⟨av, va⟩ ⟨bv, vb⟩ ⟨dv, vd⟩

theorem not_active_self : v ∉ active x v := fun h => h.1 rfl
theorem not_active_hor {h : V} (vh : Orth x v h) : h ∉ active x v := fun k => k.2 vh
theorem hor_ne (hx : IsRays x) {h : V} (vh : Orth x v h) : h ≠ v := (hx.ne_of_orth vh).symm

/-- **ZZ needs no extra test on the active rays**: members of the contact sets of two horizontal rays at a right angle are never
at a right angle.  (The projections beside `v` are at a right angle, the parts along `v` are not 0.) -/
theorem contacts_not_orth (hx : IsRays x) {h k a b : V} (vh : Orth x v h) (vk : Orth x v k) (hk : Orth x h k)
    (ha : a ∈ contact x v h) (hb : b ∈ contact x v k) : ¬Orth x a b := by
  intro o
  -- `a` is in the plane of `v` and `k`, and `b` is at a right angle to `k`
  obtain ⟨r, s, e⟩ := FifteenActive.mem_span_pair (hx.ne_zero v) (hx.ne_zero k) (hx.ne_zero h) vk (orth_symm vh) hk ha.2
  have kb : ⟪x k, x b⟫_ℝ = 0 := hb.2
  have o' : ⟪x a, x b⟫_ℝ = 0 := o
  rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left, kb, mul_zero, add_zero] at o'
  rcases mul_eq_zero.1 o' with h0 | h0
  · refine ha.1.2 ?_
    have : ⟪x k, x v⟫_ℝ = 0 := orth_symm vk
    rw [h0, zero_smul, zero_add] at e
    change ⟪x v, x a⟫_ℝ = 0
    rw [e, real_inner_smul_right, show ⟪x v, x k⟫_ℝ = 0 from vk, mul_zero]
  · exact hb.1.2 h0

end ClosedNeighbourhood
