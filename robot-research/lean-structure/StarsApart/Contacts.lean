import StarsApart.Main
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The contacts between the leaves of the two stars (section 1)

The text follows the contacts "along paths or around cycles".  Cycles do not exist (`no_cycle`): the contact graph is a union of paths.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace StarsApart

variable {V : Type} {x : V → E} {X Y f g : V} {T : Set (Finset V)} {H U W : E}

/-- Two bases with two common rays are equal. -/
theorem base_eq (hx : IsRays x) {s t : Finset V} (hs : IsBase x s) (ht : IsBase x t) {a b : V} (h : a ≠ b) (as : a ∈ s) (bs : b ∈ s) (at' : a ∈ t)
    (bt : b ∈ t) : s = t := by
  obtain ⟨c, cs, c1, c2, c3⟩ := split hs as bs h
  obtain ⟨d, dt, d1, d2, d3⟩ := split ht at' bt h
  obtain ⟨r, -, hr⟩ := par (hx.ne_zero a) (hx.ne_zero b) (base_orth hs as bs h) (hx.ne_zero c) (hx.ne_zero d) (base_orth hs cs as c1) (base_orth hs cs bs c2)
    (base_orth ht dt at' d1) (base_orth ht dt bt d2)
  have e : c = d := eq_of_smul hx hr
  subst e
  ext w
  constructor
  · intro hw; rcases c3 w hw with rfl | rfl | rfl <;> assumption
  · intro hw; rcases d3 w hw with rfl | rfl | rfl <;> assumption

/-- A ray other than the centre `Y` is at a right angle to at most one leaf of the star through `Y`.  So `f` hits at most one leaf of each star, and the
contacts between the leaves of the two stars form a matching. -/
theorem one_leaf (S : Stars x X Y T) (gY : g ≠ Y) {a b : V} (la : LeafAt T Y a) (lb : LeafAt T Y b) (ha : ⟪x g, x a⟫_ℝ = 0) (hb : ⟪x g, x b⟫_ℝ = 0) : a = b := by
  by_contra n
  obtain ⟨r, hr⟩ := BowTies.perp_unique (S.rays.ne_zero a) (S.rays.ne_zero g) (ray_ne S.rays n) ha hb (sy (S.symm.leaf_perp la)) (sy (S.symm.leaf_perp lb))
  exact gY (eq_of_smul S.rays hr)

/-- Leaves of different bases of one star are not at a right angle. -/
theorem same_star (S : Stars x X Y T) {s t : Finset V} (hs : s ∈ T) (ht : t ∈ T) (hst : s ≠ t) (Xs : X ∈ s) (Xt : X ∈ t) {a b : V} (ha : a ∈ s)
    (hb : b ∈ t) (na : a ≠ X) (nb : b ≠ X) : ⟪x a, x b⟫_ℝ ≠ 0 := by
  intro o
  obtain ⟨c, hc, c1, c2, -⟩ := split (S.base s hs) Xs ha na.symm
  have : c = b := one_leaf S.symm (fun e => na e) ⟨s, hs, Xs, hc, c1⟩ ⟨t, ht, Xt, hb, nb⟩ (base_orth (S.base s hs) ha hc c2.symm) o
  subst this
  exact hst (base_eq S.rays (S.base s hs) (S.base t ht) nb hc Xs hb Xt)

/-- Two bases without a common ray, one through `X` and one through `Y`, have at most one contact between leaves. -/
theorem one_contact (S : Stars x X Y T) {s t : Finset V} (hs : s ∈ T) (ht : t ∈ T) (hd : Disjoint s t) (Xs : X ∈ s) (Yt : Y ∈ t) {a a' b b' : V}
    (ha : a ∈ s) (ha' : a' ∈ s) (hb : b ∈ t) (hb' : b' ∈ t) (na : a ≠ X) (na' : a' ≠ X) (nb : b ≠ Y) (nb' : b' ≠ Y)
    (o : ⟪x a, x b⟫_ℝ = 0) (o' : ⟪x a', x b'⟫_ℝ = 0) : a = a' ∧ b = b' := by
  have la : LeafAt T X a := ⟨s, hs, Xs, ha, na⟩
  have la' : LeafAt T X a' := ⟨s, hs, Xs, ha', na'⟩
  have lb : LeafAt T Y b := ⟨t, ht, Yt, hb, nb⟩
  have lb' : LeafAt T Y b' := ⟨t, ht, Yt, hb', nb'⟩
  have aY : a ≠ Y := fun e => Finset.disjoint_left.1 hd ha (e ▸ Yt)
  have bX : b ≠ X := fun e => Finset.disjoint_left.1 hd Xs (e ▸ hb)
  by_cases e : a = a'
  · subst e; exact ⟨rfl, one_leaf S aY lb lb' o o'⟩
  by_cases e' : b = b'
  · subst e'; exact absurd (one_leaf S.symm bX la la' (sy o) (sy o')) e
  -- both pairs are used: `a` is at a right angle to `a'` and `b`, and `b'` too
  exfalso
  have aa := base_orth (S.base s hs) ha ha' e
  have bb := base_orth (S.base t ht) hb hb' e'
  have a'b : a' ≠ b := fun k => Finset.disjoint_left.1 hd ha' (k ▸ hb)
  obtain ⟨r, hr⟩ := BowTies.perp_unique (S.rays.ne_zero a') (S.rays.ne_zero a) (ray_ne S.rays a'b) aa o (sy o') (sy bb)
  exact Finset.disjoint_left.1 hd ha (eq_of_smul S.rays hr ▸ hb')

/-! ### A height that changes by the factor `p` along every contact -/

/-- The height of a base: the slope `u/h` of its leaf with positive slope. -/
def Val (x : V → E) (X Y : V) (H U W : E) (t : Finset V) (r : ℝ) : Prop :=
  (X ∈ t ∧ ∃ a ∈ t, a ≠ X ∧ 0 < ⟪x a, H⟫_ℝ * ⟪x a, U⟫_ℝ ∧ ⟪x a, U⟫_ℝ = r * ⟪x a, H⟫_ℝ) ∨
  (Y ∈ t ∧ ∃ a ∈ t, a ≠ Y ∧ 0 < ⟪x a, H⟫_ℝ * ⟪x a, W⟫_ℝ ∧ ⟪x a, W⟫_ℝ = r * ⟪x a, H⟫_ℝ)

theorem Val.symm {t : Finset V} {r : ℝ} (h : Val x X Y H U W t r) : Val x Y X H W U t r := Or.symm h

section
variable (S : Stars x X Y T) (A : Axes (x X) (x Y) H U W)
include S A

omit A in
theorem Val.at {t : Finset V} {r : ℝ} (ht : t ∈ T) (hX : X ∈ t) (h : Val x X Y H U W t r) :
    ∃ a ∈ t, a ≠ X ∧ 0 < ⟪x a, H⟫_ℝ * ⟪x a, U⟫_ℝ ∧ ⟪x a, U⟫_ℝ = r * ⟪x a, H⟫_ℝ :=
  h.elim And.right fun h => absurd ⟨hX, h.1⟩ (S.notBoth t ht)

/-- Bases of one star with the same height are equal. -/
theorem val_inj {s t : Finset V} (hs : s ∈ T) (ht : t ∈ T) (Xs : X ∈ s) (Xt : X ∈ t) {r : ℝ} (h : Val x X Y H U W s r) (h' : Val x X Y H U W t r) : s = t := by
  obtain ⟨a, ha, na, pa, ea⟩ := h.at S hs Xs
  obtain ⟨b, hb, nb, pb, eb⟩ := h'.at S ht Xt
  have a0 : ⟪x a, H⟫_ℝ ≠ 0 := fun k => by rw [k, zero_mul] at pa; exact lt_irrefl _ pa
  have la := S.leaf_perp ⟨s, hs, Xs, ha, na⟩
  have lb := S.leaf_perp ⟨t, ht, Xt, hb, nb⟩
  have : x b - (⟪x b, H⟫_ℝ / ⟪x a, H⟫_ℝ) • x a = 0 := by
    apply A.zero (S.rays.ne_zero X)
    · rw [inner_sub_left, real_inner_smul_left, la, lb]; ring
    · rw [inner_sub_left, real_inner_smul_left, ea, eb]; field_simp; ring
    · rw [inner_sub_left, real_inner_smul_left]; field_simp; ring
  have e : a = b := eq_of_smul S.rays (sub_eq_zero.1 this)
  subst e
  exact base_eq S.rays (S.base s hs) (S.base t ht) na ha Xs hb Xt

theorem val_unique {t : Finset V} (ht : t ∈ T) (Xt : X ∈ t) {r r' : ℝ} (h : Val x X Y H U W t r) (h' : Val x X Y H U W t r') : r = r' := by
  obtain ⟨a, ha, na, pa, ea⟩ := h.at S ht Xt
  obtain ⟨b, hb, nb, pb, eb⟩ := h'.at S ht Xt
  have a0 : ⟪x a, H⟫_ℝ ≠ 0 := fun k => by rw [k, zero_mul] at pa; exact lt_irrefl _ pa
  have b0 : ⟪x b, H⟫_ℝ ≠ 0 := fun k => by rw [k, zero_mul] at pb; exact lt_irrefl _ pb
  have e : a = b := by
    by_contra n
    have o := base_orth (S.base t ht) ha hb n
    rw [same_inner S A ⟨t, ht, Xt, ha, na⟩, add_comm] at o
    exact pos_cross zero_le_one ⟨a0, pa.le⟩ ⟨b0, pb.le⟩ (by linarith)
  subst e
  exact mul_right_cancel₀ a0 (ea.symm.trans eb)

/-- Along a contact with the positive leaf at `X` the height goes down by `p`. -/
theorem val_down {s t : Finset V} (hs : s ∈ T) (ht : t ∈ T) (Xs : X ∈ s) (Yt : Y ∈ t) {a b : V} (ha : a ∈ s) (hb : b ∈ t)
    (na : a ≠ X) (nb : b ≠ Y) (o : ⟪x a, x b⟫_ℝ = 0) (hpos : 0 < ⟪x a, H⟫_ℝ * ⟪x a, U⟫_ℝ) (p0 : 0 < ⟪U, W⟫_ℝ) :
    ∃ r, 0 < r ∧ Val x X Y H U W s r ∧ Val x X Y H U W t (⟪U, W⟫_ℝ * r) := by
  obtain ⟨b', hb', n1, n2, -⟩ := split (S.base t ht) Yt hb nb.symm
  have lb : LeafAt T Y b := ⟨t, ht, Yt, hb, nb⟩
  have lb' : LeafAt T Y b' := ⟨t, ht, Yt, hb', n1⟩
  rw [cross_inner S A ⟨s, hs, Xs, ha, na⟩ lb] at o
  have o' := base_orth (S.base t ht) hb hb' n2.symm
  rw [same_inner S.symm A.symm lb] at o'
  have m1 := coord_ne S.symm A.symm lb
  have m2 := coord_ne S.symm A.symm lb'
  have h0 : ⟪x a, H⟫_ℝ ≠ 0 := fun k => by rw [k, zero_mul] at hpos; exact lt_irrefl _ hpos
  have u0 : ⟪x a, U⟫_ℝ ≠ 0 := fun k => by rw [k, mul_zero] at hpos; exact lt_irrefl _ hpos
  set h := ⟪x a, H⟫_ℝ
  set u := ⟪x a, U⟫_ℝ
  set h1 := ⟪x b, H⟫_ℝ
  set w1 := ⟪x b, W⟫_ℝ
  set h2 := ⟪x b', H⟫_ℝ
  set w2 := ⟪x b', W⟫_ℝ
  set p := ⟪U, W⟫_ℝ
  have w0 : w1 ≠ 0 := by
    intro k; rw [k, mul_zero, mul_zero, add_zero] at o
    exact m1 ⟨(mul_eq_zero.1 o).resolve_left h0, k⟩
  have r0 : 0 < u / h := by rw [show u / h = h * u / h ^ 2 by field_simp]; positivity
  have key : w2 = p * (u / h) * h2 := by
    have : w1 * (h * w2 - p * u * h2) = 0 := by linear_combination h * o' - h2 * o
    have := (mul_eq_zero.1 this).resolve_left w0
    field_simp; linarith
  have h20 : h2 ≠ 0 := fun k => m2 ⟨k, by rw [key, k, mul_zero]⟩
  exact ⟨u / h, r0, Or.inl ⟨Xs, a, ha, na, hpos, by change u = u / h * h; field_simp⟩,
    Or.inr ⟨Yt, b', hb', n1, by change 0 < h2 * w2; rw [key]; have : 0 < h2 ^ 2 := by positivity
                                have := mul_pos (mul_pos p0 r0) this; linarith, key⟩⟩

/-- Along every contact the height changes by the factor `p`. -/
theorem val_edge {s t : Finset V} (hs : s ∈ T) (ht : t ∈ T) (hd : Disjoint s t) (Xs : X ∈ s) (Yt : Y ∈ t) {a b : V} (ha : a ∈ s) (hb : b ∈ t)
    (na : a ≠ X) (nb : b ≠ Y) (o : ⟪x a, x b⟫_ℝ = 0) :
    0 < ⟪U, W⟫_ℝ ∧ ∃ r r', 0 < r ∧ 0 < r' ∧ Val x X Y H U W s r ∧ Val x X Y H U W t r' ∧ (r' = ⟪U, W⟫_ℝ * r ∨ r = ⟪U, W⟫_ℝ * r') := by
  have la : LeafAt T X a := ⟨s, hs, Xs, ha, na⟩
  have lb : LeafAt T Y b := ⟨t, ht, Yt, hb, nb⟩
  have oo := o
  rw [cross_inner S A la lb] at oo
  have p0 : 0 < ⟪U, W⟫_ℝ := by
    refine lt_of_le_of_ne A.pos fun k => ?_
    rw [← k, zero_mul, add_zero] at oo
    exact mul_ne_zero (perp_leaf S A k.symm la).1 (perp_leaf S.symm A.symm (sy k.symm) lb).1 oo
  have m1 := coord_ne S A la
  have m2 := coord_ne S.symm A.symm lb
  -- a leaf with a coordinate 0 would give a common ray
  have hz : ∀ {c d : V}, c ∈ s → d ∈ t → c ≠ X → d ≠ Y → ⟪x c, U⟫_ℝ = 0 → ⟪x d, W⟫_ℝ = 0 → False := by
    intro c d hc hd' nc nd h1 h2
    obtain ⟨r, -, hr⟩ := par (S.rays.ne_zero X) (ne_of_unit A.nU) A.XU (ne_of_unit A.nH) (S.rays.ne_zero c) (sy A.XH) (sy A.UH)
      (S.leaf_perp ⟨s, hs, Xs, hc, nc⟩) h1
    obtain ⟨q, q0, hq⟩ := par (S.rays.ne_zero Y) (ne_of_unit A.nW) A.YW (ne_of_unit A.nH) (S.rays.ne_zero d) (sy A.YH) (sy A.WH)
      (S.symm.leaf_perp ⟨t, ht, Yt, hd', nd⟩) h2
    have : x c = (r * q⁻¹) • x d := by rw [hr, hq, smul_smul, mul_assoc, inv_mul_cancel₀ q0, mul_one]
    exact Finset.disjoint_left.1 hd hc (eq_of_smul S.rays this ▸ hd')
  obtain ⟨a', ha', a1, a2, -⟩ := split (S.base s hs) Xs ha na.symm
  obtain ⟨b', hb', b1, b2, -⟩ := split (S.base t ht) Yt hb nb.symm
  have oa := base_orth (S.base s hs) ha ha' a2.symm
  rw [same_inner S A la] at oa
  have ob := base_orth (S.base t ht) hb hb' b2.symm
  rw [same_inner S.symm A.symm lb] at ob
  have u0 : ⟪x a, U⟫_ℝ ≠ 0 := by
    intro k
    rw [k, zero_mul, mul_zero, add_zero] at oo
    have k' := (mul_eq_zero.1 oo).resolve_left fun q => m1 ⟨q, k⟩
    rw [k', zero_mul, add_zero] at ob
    exact hz ha hb' na b1 k ((mul_eq_zero.1 ob).resolve_left fun q => m2 ⟨k', q⟩)
  have h0 : ⟪x a, H⟫_ℝ ≠ 0 := by
    intro k
    rw [k, zero_mul, zero_add] at oo
    have k' := (mul_eq_zero.1 ((mul_eq_zero.1 oo).resolve_left p0.ne')).resolve_left u0
    rw [k, zero_mul, add_zero] at oa
    exact hz ha' hb a1 nb ((mul_eq_zero.1 oa).resolve_left u0) k'
  rcases lt_or_gt_of_ne (mul_ne_zero h0 u0) with k | k
  · have w0 : 0 < ⟪x b, H⟫_ℝ * ⟪x b, W⟫_ℝ := by
      have e : ⟪U, W⟫_ℝ * ((⟪x a, H⟫_ℝ * ⟪x a, U⟫_ℝ) * (⟪x b, H⟫_ℝ * ⟪x b, W⟫_ℝ)) = -(⟪x a, H⟫_ℝ * ⟪x b, H⟫_ℝ) ^ 2 := by
        linear_combination ⟪x a, H⟫_ℝ * ⟪x b, H⟫_ℝ * oo
      have hb0 : ⟪x b, H⟫_ℝ ≠ 0 := by
        intro q; rw [q, mul_zero, zero_add] at oo
        exact m2 ⟨q, (mul_eq_zero.1 ((mul_eq_zero.1 oo).resolve_left p0.ne')).resolve_left u0⟩
      have e' : 0 < (⟪x a, H⟫_ℝ * ⟪x b, H⟫_ℝ) ^ 2 := by have := mul_ne_zero h0 hb0; positivity
      by_contra q
      have := mul_nonneg p0.le (mul_nonneg_of_nonpos_of_nonpos k.le (not_lt.1 q))
      linarith
    obtain ⟨r, r0, v1, v2⟩ := val_down S.symm A.symm ht hs Yt Xs hb ha nb na (sy o) w0 (by rw [real_inner_comm]; exact p0)
    rw [real_inner_comm] at v2
    exact ⟨p0, _, r, mul_pos p0 r0, r0, v2.symm, v1.symm, Or.inr rfl⟩
  · obtain ⟨r, r0, v1, v2⟩ := val_down S A hs ht Xs Yt ha hb na nb o k p0
    exact ⟨p0, r, _, r0, mul_pos p0 r0, v1, v2, Or.inl rfl⟩

/-- A height on the contact graph: positive, multiplied or divided by `p < 1` along every edge, and different on different neighbours of one base. -/
theorem exists_height : ∃ (p : ℝ) (k : Finset V → ℝ), 0 ≤ p ∧ p < 1 ∧
    (∀ s t, (contactGraph x X Y T).Adj s t → 0 < p ∧ 0 < k s ∧ 0 < k t ∧ (k t = p * k s ∨ k s = p * k t)) ∧
    ∀ t s s', (contactGraph x X Y T).Adj t s → (contactGraph x X Y T).Adj t s' → k s = k s' → s = s' := by
  classical
  let k : Finset V → ℝ := fun t => if h : ∃ r, Val x X Y H U W t r then h.choose else 0
  have hk : ∀ {t r}, t ∈ T → Val x X Y H U W t r → k t = r ∧ Val x X Y H U W t (k t) := by
    intro t r ht v
    have h : ∃ r, Val x X Y H U W t r := ⟨r, v⟩
    have e : k t = h.choose := by simp only [k, dite_eq_left h]
    refine ⟨?_, by rw [e]; exact h.choose_spec⟩
    rw [e]
    rcases S.centre t ht with c | c
    exacts [val_unique S A ht c h.choose_spec v, val_unique S.symm A.symm ht c h.choose_spec.symm v.symm]
  have edge : ∀ s t, (contactGraph x X Y T).Adj s t → 0 < ⟪U, W⟫_ℝ ∧ 0 < k s ∧ 0 < k t ∧ (k t = ⟪U, W⟫_ℝ * k s ∨ k s = ⟪U, W⟫_ℝ * k t) ∧
      Val x X Y H U W s (k s) ∧ Val x X Y H U W t (k t) := by
    have main : ∀ s t, X ∈ s → Y ∈ t → (contactGraph x X Y T).Adj s t → 0 < ⟪U, W⟫_ℝ ∧ 0 < k s ∧ 0 < k t ∧
        (k t = ⟪U, W⟫_ℝ * k s ∨ k s = ⟪U, W⟫_ℝ * k t) ∧ Val x X Y H U W s (k s) ∧ Val x X Y H U W t (k t) := by
      rintro s t Xs Yt ⟨hs, ht, hd, -, a, ha, b, hb, n1, -, -, n4, o⟩
      obtain ⟨p0, r, r', r0, r0', v, v', e⟩ := val_edge S A hs ht hd Xs Yt ha hb n1 n4 o
      obtain ⟨e1, v1⟩ := hk hs v
      obtain ⟨e2, v2⟩ := hk ht v'
      exact ⟨p0, by rw [e1]; exact r0, by rw [e2]; exact r0', by rw [e1, e2]; exact e, v1, v2⟩
    intro s t h
    rcases h.2.2.2.1 with ⟨c, d⟩ | ⟨c, d⟩
    · exact main s t c d h
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := main t s d c h.symm
      exact ⟨h1, h3, h2, h4.symm, h6, h5⟩
  refine ⟨⟪U, W⟫_ℝ, k, A.pos, A.lt_one (S.rays.ne_zero X) (S.rays.ne_zero Y) (ray_ne S.rays S.ne), fun s t h => ?_, fun t s s' h h' e => ?_⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := edge s t h; exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨-, -, -, -, -, v⟩ := edge t s h
    obtain ⟨-, -, -, -, -, v'⟩ := edge t s' h'
    rw [← e] at v'
    have no := S.notBoth t h.1
    rcases h.2.2.2.1 with ⟨c, d⟩ | ⟨c, d⟩ <;> rcases h'.2.2.2.1 with ⟨c', d'⟩ | ⟨c', d'⟩
    · exact val_inj S.symm A.symm h.2.1 h'.2.1 d d' v.symm v'.symm
    · exact absurd ⟨c, c'⟩ no
    · exact absurd ⟨c', c⟩ no
    · exact val_inj S A h.2.1 h'.2.1 d d' v v'

end

/-- **Every base has contacts with at most two bases of the other star.** -/
theorem degree_le_two (S : Stars x X Y T) {t s₁ s₂ s₃ : Finset V} (h₁ : (contactGraph x X Y T).Adj t s₁) (h₂ : (contactGraph x X Y T).Adj t s₂)
    (h₃ : (contactGraph x X Y T).Adj t s₃) : s₁ = s₂ ∨ s₁ = s₃ ∨ s₂ = s₃ := by
  obtain ⟨H, U, W, A⟩ := exists_axes (S.rays.ne_zero X) (S.rays.ne_zero Y) (ray_ne S.rays S.ne)
  obtain ⟨p, k, -, -, e, u⟩ := exists_height S A
  obtain ⟨p0, -, -, e1⟩ := e _ _ h₁
  obtain ⟨-, -, -, e2⟩ := e _ _ h₂
  obtain ⟨-, -, -, e3⟩ := e _ _ h₃
  have c : ∀ {a b : ℝ}, p * a = p * b → a = b := fun h => mul_left_cancel₀ p0.ne' h
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3
  · exact Or.inl (u t _ _ h₁ h₂ (e1.trans e2.symm))
  · exact Or.inl (u t _ _ h₁ h₂ (e1.trans e2.symm))
  · exact Or.inr (Or.inl (u t _ _ h₁ h₃ (e1.trans e3.symm)))
  · exact Or.inr (Or.inr (u t _ _ h₂ h₃ (c (e2.symm.trans e3))))
  · exact Or.inr (Or.inr (u t _ _ h₂ h₃ (e2.trans e3.symm)))
  · exact Or.inr (Or.inl (u t _ _ h₁ h₃ (c (e1.symm.trans e3))))
  · exact Or.inl (u t _ _ h₁ h₂ (c (e1.symm.trans e2)))
  · exact Or.inl (u t _ _ h₁ h₂ (c (e1.symm.trans e2)))

/-- **There are no cycles of contacts.**  (The text treats them as possible; the case is empty.) -/
theorem no_cycle (S : Stars x X Y T) : (contactGraph x X Y T).IsAcyclic := by
  classical
  obtain ⟨H, U, W, A⟩ := exists_axes (S.rays.ne_zero X) (S.rays.ne_zero Y) (ray_ne S.rays S.ne)
  obtain ⟨p, k, -, p1, e, u⟩ := exists_height S A
  intro v c hc
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image c.support.toFinset k ⟨v, by simp⟩
  rw [List.mem_toFinset] at hm
  have hc' := hc.rotate hm
  have hn := hc'.not_nil
  have sup : ∀ w, w ∈ (c.rotate m hm).support → k w ≤ k m := fun w hw => hmax w (by
    rw [List.mem_toFinset]; exact (SimpleGraph.Walk.mem_support_rotate_iff c m hm).1 hw)
  have a1 := (c.rotate m hm).adj_snd hn
  have a2 := ((c.rotate m hm).adj_penultimate hn).symm
  have go : ∀ w, w ∈ (c.rotate m hm).support → (contactGraph x X Y T).Adj m w → k w = p * k m := by
    intro w hw ha
    obtain ⟨p0, h1, h2, h3⟩ := e _ _ ha
    refine h3.resolve_right fun h => ?_
    have := sup w hw
    nlinarith
  exact hc'.snd_ne_penultimate (u m _ _ a1 a2 ((go _ (SimpleGraph.Walk.getVert_mem_support _ _) a1).trans (go _ (SimpleGraph.Walk.getVert_mem_support _ _) a2).symm))

end StarsApart
