import TightFrame.Statement
import Mathlib.Tactic

/-!
# Signed sums of bases (section 1, in general)

In any real inner product space of finite dimension.  `signed_sum`: multiply base `i` by a real number `c i` and add; what is left
is a multiple of the identity, with each ray multiplied by the sum of the `c i` over its places in the bases.
-/

open scoped InnerProductSpace

namespace TightFrame

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
theorem proj_smul {r : ℝ} (hr : r ≠ 0) (u w : F) : proj (r • u) w = proj u w := by
  by_cases hu : u = 0
  · simp [hu, proj]
  have : ⟪u, u⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hu
  rw [proj, proj, smul_smul, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right]
  congr 1; field_simp

/-- The projections on the lines of a base add up to the identity. -/
theorem IsBase.sum_proj {κ : Type*} [Fintype κ] {b : κ → F} (h : IsBase b) (w : F) : ∑ k, proj (b k) w = w := by
  have n0 : ∀ k, ‖b k‖ ≠ 0 := fun k => norm_ne_zero_iff.2 (h.ne_zero k)
  have on : Orthonormal ℝ fun k => (‖b k‖)⁻¹ • b k := by
    refine ⟨fun k => ?_, fun k l hkl => ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (n0 k)]
    · change ⟪(‖b k‖)⁻¹ • b k, (‖b l‖)⁻¹ • b l⟫_ℝ = 0
      rw [real_inner_smul_left, real_inner_smul_right, h.orth k l hkl]; ring
  have sp := on.linearIndependent.span_eq_top_of_card_eq_finrank' h.card
  have s := (OrthonormalBasis.mk on sp.ge).sum_repr' w
  rw [OrthonormalBasis.coe_mk] at s
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) s
  rw [← proj_smul (inv_ne_zero (n0 k)) (b k) w, proj, real_inner_self_eq_norm_sq, on.1 k]; simp

/-- Parseval for an orthogonal base. -/
theorem IsBase.inner {κ : Type*} [Fintype κ] {b : κ → F} (h : IsBase b) (v w : F) :
    ⟪v, w⟫_ℝ = ∑ k, ⟪b k, v⟫_ℝ * ⟪b k, w⟫_ℝ / ⟪b k, b k⟫_ℝ := by
  conv_lhs => rw [← h.sum_proj w]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [proj, real_inner_smul_right, real_inner_comm v (b k)]; ring

/-- The weight of a ray in a signed list of bases: the sum of `c i` over all places where it occurs. -/
def weight {ι κ V : Type*} [Fintype ι] [Fintype κ] [DecidableEq V] (b : ι → κ → V) (c : ι → ℝ) (v : V) : ℝ :=
  ∑ i, ∑ k, if b i k = v then c i else 0

/-- **Signed sums of bases.**  Rays `x v` in dimension `d = card κ`, a list of bases `b i` with real factors `c i`.  Then
`∑ (weight of v) P(v) = (∑ c i) I`.  Rays whose places cancel do not occur. -/
theorem signed_sum {ι κ V : Type*} [Fintype ι] [Fintype κ] [Fintype V] [DecidableEq V] (x : V → F) (b : ι → κ → V)
    (c : ι → ℝ) (hb : ∀ i, IsBase fun k => x (b i k)) (w : F) :
    ∑ v, weight b c v • proj (x v) w = (∑ i, c i) • w := by
  simp only [weight, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.smul_sum, (hb i).sum_proj]

omit F [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
/-- The trace of `signed_sum`: the weights add up to `d ∑ c i`. -/
theorem sum_weight {ι κ V : Type*} [Fintype ι] [Fintype κ] [Fintype V] [DecidableEq V] (b : ι → κ → V) (c : ι → ℝ) :
    ∑ v, weight b c v = Fintype.card κ * ∑ i, c i := by
  simp only [weight]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp

/-- If all weights are at most 0, the factors have a sum of at most 0.  So the signs of the weights alone never give a contradiction
with `signed_sum`; this needs no rays. -/
theorem sum_nonpos_of_weight {ι κ V : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] [Fintype V] [DecidableEq V] (b : ι → κ → V) (c : ι → ℝ)
    (h0 : ∀ v, weight b c v ≤ 0) : ∑ i, c i ≤ 0 := by
  have h := sum_weight b c
  have : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have h1 : ∑ v, weight b c v ≤ 0 := Finset.sum_nonpos fun v _ => h0 v
  by_contra hh
  push Not at hh
  have := mul_pos this hh
  linarith

/-- **Formula (1).**  A directed graph with vertices `X` and arcs `A` (any in-degrees; parallel arcs and loops are allowed),
the outgoing arcs in pairs: pair `i` has source `s i` and arcs `o (i, 0)`, `o (i, 1)`; the arcs also in triples `q (j, _)`.  Rays
`c x`, `n a`, `p a` with bases `{c, n, n}` for each pair, `{c, n, p}` for each arc at its target, `{p, p, p}` for each triple.  Then
`∑ (in(x) - out(x)/2) P(x) = (m/6) I`, with `m` the number of arcs and `out(x)/2` the number of pairs with source `x`. -/
theorem directed_sum {X : Type*} {A I J : Type} [Fintype X] [DecidableEq X] [Fintype A] [Fintype I] [Fintype J]
    (tgt : A → X) (s : I → X) (o : I × Fin 2 ≃ A) (q : J × Fin 3 ≃ A) (c : X → F) (n p : A → F)
    (h1 : ∀ i, IsBase ![c (s i), n (o (i, 0)), n (o (i, 1))]) (h2 : ∀ a, IsBase ![c (tgt a), n a, p a])
    (h3 : ∀ j, IsBase fun k => p (q (j, k))) (w : F) :
    ∑ x, (((Finset.univ.filter fun a => tgt a = x).card : ℝ) - (Finset.univ.filter fun i => s i = x).card) • proj (c x) w =
      ((Fintype.card A : ℝ) / 6) • w := by
  have fib : ∀ {Y : Type} [Fintype Y] (f : Y → X), ∑ x, ((Finset.univ.filter fun a => f a = x).card : ℝ) • proj (c x) w =
      ∑ y, proj (c (f y)) w := by
    intro Y _ f
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := f) (f := fun y => proj (c (f y)) w)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2], Finset.sum_const, Nat.cast_smul_eq_nsmul]
  have e1 : ∑ i, proj (c (s i)) w + ∑ a, proj (n a) w = (Fintype.card I : ℝ) • w := by
    have k : ∀ i, proj (c (s i)) w + ∑ k, proj (n (o (i, k))) w = w := fun i => by
      have := (h1 i).sum_proj w
      rw [Fin.sum_univ_three] at this
      rw [Fin.sum_univ_two, ← add_assoc]; exact this
    rw [← o.sum_comp, Fintype.sum_prod_type, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => k i]
    simp [Nat.cast_smul_eq_nsmul]
  have e2 : ∑ a, proj (c (tgt a)) w + ∑ a, proj (n a) w + ∑ a, proj (p a) w = (Fintype.card A : ℝ) • w := by
    have k : ∀ a, proj (c (tgt a)) w + proj (n a) w + proj (p a) w = w := fun a => by
      have := (h2 a).sum_proj w
      rw [Fin.sum_univ_three] at this; exact this
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun a _ => k a]
    simp [Nat.cast_smul_eq_nsmul]
  have e3 : ∑ a, proj (p a) w = (Fintype.card J : ℝ) • w := by
    rw [← q.sum_comp, Fintype.sum_prod_type, Finset.sum_congr rfl fun j _ => (h3 j).sum_proj w]
    simp [Nat.cast_smul_eq_nsmul]
  have cI : (Fintype.card A : ℝ) = Fintype.card I * 2 := by
    rw [← Fintype.card_congr o, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have cJ : (Fintype.card A : ℝ) = Fintype.card J * 3 := by
    rw [← Fintype.card_congr q, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  simp only [sub_smul, Finset.sum_sub_distrib]
  rw [fib, fib]
  have k : (Fintype.card A : ℝ) / 6 = Fintype.card A - Fintype.card I - Fintype.card J := by linarith
  rw [k, sub_smul, sub_smul, ← e1, ← e2, ← e3]
  abel

end TightFrame
