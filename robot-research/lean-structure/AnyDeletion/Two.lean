import AnyDeletion.Chain
import AnyDeletion.Labels

/-!
# Exactly two blockers: at most one square root (064k sections 3 and 5)
-/

open scoped InnerProductSpace
open TriangleRules LinearRelations CosineField OneFailure SignField

namespace AnyDeletion

variable {V : Type} {x : V → E} {S : Set V} {L : Subfield ℝ}

/-- `1, α, β, αβ` are independent over `L`. -/
theorem indep4 {α β c0 c1 c2 c3 : ℝ} (h0 : c0 ∈ L) (h1 : c1 ∈ L) (h2 : c2 ∈ L) (h3 : c3 ∈ L) (ha : α ^ 2 ∈ L) (hb : β ^ 2 ∈ L) (na : α ∉ L) (nb : β ∉ L) (nab : α * β ∉ L)
    (h : c0 + c1 * α + c2 * β + c3 * (α * β) = 0) : c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  have two : (2 : ℝ) ∈ L := by exact_mod_cast natCast_mem L 2
  have lin : ∀ {p q : ℝ}, p ∈ L → q ∈ L → p + q * β = 0 → p = 0 ∧ q = 0 := fun {p q} hp hq e => by
    have q0 : q = 0 := by
      by_contra n
      exact nb (by rw [show β = -p / q by rw [eq_div_iff n]; linear_combination e]; exact L.div_mem (L.neg_mem hp) hq)
    exact ⟨by rw [q0] at e; linear_combination e, q0⟩
  by_cases k : c1 + c3 * β = 0
  · obtain ⟨k1, k3⟩ := lin h1 h3 k
    obtain ⟨k0, k2⟩ := lin h0 h2 (by linear_combination h - α * k)
    exact ⟨k0, k1, k2, k3⟩
  exfalso
  -- `α = X + Yβ` with `X, Y` in `L`
  have k' : c1 - c3 * β ≠ 0 := fun e => by
    obtain ⟨k1, k3⟩ := lin h1 (L.neg_mem h3) (by linear_combination e)
    exact k (by rw [k1, neg_eq_zero.1 k3]; ring)
  have N0 : c1 ^ 2 - c3 ^ 2 * β ^ 2 ≠ 0 := by rw [show c1 ^ 2 - c3 ^ 2 * β ^ 2 = (c1 + c3 * β) * (c1 - c3 * β) by ring]; exact mul_ne_zero k k'
  have NL : c1 ^ 2 - c3 ^ 2 * β ^ 2 ∈ L := L.sub_mem (L.pow_mem h1 2) (L.mul_mem (L.pow_mem h3 2) hb)
  obtain ⟨X, hX⟩ : ∃ X, X = (c2 * c3 * β ^ 2 - c0 * c1) / (c1 ^ 2 - c3 ^ 2 * β ^ 2) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (c0 * c3 - c1 * c2) / (c1 ^ 2 - c3 ^ 2 * β ^ 2) := ⟨_, rfl⟩
  have XL : X ∈ L := hX ▸ L.div_mem (L.sub_mem (L.mul_mem (L.mul_mem h2 h3) hb) (L.mul_mem h0 h1)) NL
  have YL : Y ∈ L := hY ▸ L.div_mem (L.sub_mem (L.mul_mem h0 h3) (L.mul_mem h1 h2)) NL
  have e : α = X + Y * β := by
    rw [hX, hY, div_mul_eq_mul_div, ← add_div, eq_div_iff N0]; linear_combination (c1 - c3 * β) * h
  have m : X * Y * β ∈ L := by
    rw [show X * Y * β = (α ^ 2 - X ^ 2 - Y ^ 2 * β ^ 2) / 2 by rw [e]; ring]
    exact L.div_mem (L.sub_mem (L.sub_mem ha (L.pow_mem XL 2)) (L.mul_mem (L.pow_mem YL 2) hb)) two
  have XY : X * Y = 0 := by
    by_contra n
    exact nb (by have := L.div_mem m (L.mul_mem XL YL); rwa [mul_div_cancel_left₀ _ n] at this)
  rcases mul_eq_zero.1 XY with z | z
  · exact nab (by rw [e, z, zero_add, mul_assoc, ← pow_two]; exact L.mul_mem YL hb)
  · exact na (by rw [e, z, zero_mul, add_zero]; exact XL)

variable (h : Selection x S) (hL : partField x S ≤ L) (nz : ¬ZeroLabel L x S)
include h hL nz

/-- **Section 3**: equation (1) gives the four triangles of `a, b, c, d` one common label, and splits into two equations. -/
theorem one_common {a b c d : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    {D k1 k2 k3 k4 : ℝ} (hD : D ∈ L) (h1 : k1 ∈ L) (h2 : k2 ∈ L) (h3 : k3 ∈ L) (h4 : k4 ∈ L) (D0 : D ≠ 0) (k10 : k1 ≠ 0)
    (e : D * g x c d - k1 * (g x a c * g x a d) - k2 * (g x b c * g x b d) + g x a b * (k3 * (g x a c * g x b d) + k4 * (g x b c * g x a d)) = 0) :
    lab L x a b d = lab L x a b c ∧ lab L x a c d = lab L x a b c ∧ lab L x b c d = lab L x a b c ∧ k1 * (g x a c * g x a d) + k2 * (g x b c * g x b d) = 0 ∧
      D * g x c d + g x a b * (k3 * (g x a c * g x b d) + k4 * (g x b c * g x a d)) = 0 := by
  have T1n := h.t_ne ha hb hc; have T2n := h.t_ne ha hb hd; have Zn := h.t_ne ha hc hd
  have T1s := t_mem hL ha hb hc; have T2s := t_mem hL ha hb hd; have Zs := t_mem hL ha hc hd
  have nl := fun {a b c} ha hb hc ab ac bc => (h.lab_one hL ha hb hc).not.1 (lab_ne h hL nz (a := a) (b := b) (c := c) ha hb hc ab ac bc)
  have n1 := nl ha hb hc ab ac bc; have n2 := nl ha hb hd ab ad bd; have n3 := nl ha hc hd ac ad cd
  have p2 := g_mem hL ha hb; have u2 := g_mem hL ha hc; have s2 := g_mem hL ha hd
  have p0 := h.g_ne ha hb; have u0 := h.g_ne ha hc; have s0 := h.g_ne ha hd
  have us0 := mul_ne_zero u0 s0
  have t1 : t x a b c = g x a b * g x b c * g x a c := by rw [t, g_comm c a]
  have t2 : t x a b d = g x a b * g x b d * g x a d := by rw [t, g_comm d a]
  have t3 : t x a c d = g x a c * g x c d * g x a d := by rw [t, g_comm d a]
  -- the equation times `us`
  have E : D * t x a c d - k1 * (g x a c ^ 2 * g x a d ^ 2) - k2 / g x a b ^ 2 * (t x a b c * t x a b d) + k3 * g x a c ^ 2 * t x a b d + k4 * g x a d ^ 2 * t x a b c = 0 := by
    rw [t1, t2, t3]; field_simp; linear_combination (g x a c * g x a d) * e
  have hc0 : -(k1 * (g x a c ^ 2 * g x a d ^ 2)) ∈ L := L.neg_mem (L.mul_mem h1 (L.mul_mem u2 s2))
  have c00 : -(k1 * (g x a c ^ 2 * g x a d ^ 2)) ≠ 0 := neg_ne_zero.2 (mul_ne_zero k10 (mul_ne_zero (pow_ne_zero 2 u0) (pow_ne_zero 2 s0)))
  have hc1 := L.mul_mem h4 s2; have hc2 := L.mul_mem h3 u2; have hc3 := L.div_mem h2 p2
  have quot : ∀ {T Z : ℝ}, T ≠ 0 → Z = Z * T / T ^ 2 * T := fun {T Z} T0 => by field_simp
  have T12 : t x a b c * t x a b d ∈ L := by
    by_contra n
    have : t x a c d * t x a b c ∈ L ∨ t x a c d * t x a b d ∈ L := by
      rcases h.lab_pairs hL ha hb hc hd ab ac ad bc bd cd with ⟨k, -⟩ | ⟨k, -⟩ | ⟨-, k⟩
      · exact absurd ((h.lab_eq hL ha hb hc ha hb hd).1 k) n
      · exact Or.inl ((h.lab_eq hL ha hc hd ha hb hc).1 k.symm)
      · exact Or.inr ((h.lab_eq hL ha hc hd ha hb hd).1 k.symm)
    rcases this with m | m
    · have l := L.div_mem m T1s
      have q := quot (Z := t x a c d) T1n
      refine c00 (indep4 hc0 (L.add_mem (L.mul_mem hD l) hc1) hc2 (L.neg_mem hc3) T1s T2s n1 n2 n ?_).1
      linear_combination E - D * q
    · have l := L.div_mem m T2s
      have q := quot (Z := t x a c d) T2n
      refine c00 (indep4 hc0 hc1 (L.add_mem (L.mul_mem hD l) hc2) (L.neg_mem hc3) T1s T2s n1 n2 n ?_).1
      linear_combination E - D * q
  have l := L.div_mem (show t x a b d * t x a b c ∈ L by rw [mul_comm]; exact T12) T1s
  have q := quot (Z := t x a b d) T1n
  obtain ⟨M, hM⟩ : ∃ M, M = t x a b d * t x a b c / t x a b c ^ 2 := ⟨_, rfl⟩
  rw [← hM] at l q
  have hc0' : -(k1 * (g x a c ^ 2 * g x a d ^ 2)) - k2 / g x a b ^ 2 * (t x a b c * t x a b d) ∈ L := L.sub_mem hc0 (L.mul_mem hc3 T12)
  have hc1' : k4 * g x a d ^ 2 + k3 * g x a c ^ 2 * M ∈ L := L.add_mem hc1 (L.mul_mem hc2 l)
  have Z1 : t x a c d * t x a b c ∈ L := by
    by_contra n
    refine D0 (indep4 hc0' hc1' hD L.zero_mem T1s Zs n1 n3 (by rwa [mul_comm]) ?_).2.2.1
    linear_combination E - k3 * g x a c ^ 2 * q
  have l' := L.div_mem Z1 T1s
  have q' := quot (Z := t x a c d) T1n
  obtain ⟨M', hM'⟩ : ∃ M, M = t x a c d * t x a b c / t x a b c ^ 2 := ⟨_, rfl⟩
  rw [← hM'] at l' q'
  have fin : (-(k1 * (g x a c ^ 2 * g x a d ^ 2)) - k2 / g x a b ^ 2 * (t x a b c * t x a b d)) + (k4 * g x a d ^ 2 + k3 * g x a c ^ 2 * M + D * M') * t x a b c = 0 := by
    linear_combination E - k3 * g x a c ^ 2 * q - D * q'
  have z1 : k4 * g x a d ^ 2 + k3 * g x a c ^ 2 * M + D * M' = 0 := by
    by_contra n
    refine n1 ?_
    rw [show t x a b c = -(-(k1 * (g x a c ^ 2 * g x a d ^ 2)) - k2 / g x a b ^ 2 * (t x a b c * t x a b d)) / (k4 * g x a d ^ 2 + k3 * g x a c ^ 2 * M + D * M') by
      rw [eq_div_iff n]; linear_combination fin]
    exact L.div_mem (L.neg_mem hc0') (L.add_mem hc1' (L.mul_mem hD l'))
  have z0 : -(k1 * (g x a c ^ 2 * g x a d ^ 2)) - k2 / g x a b ^ 2 * (t x a b c * t x a b d) = 0 := by rw [z1] at fin; linear_combination fin
  have e1 : lab L x a b d = lab L x a b c := (h.lab_eq hL ha hb hd ha hb hc).2 (by rw [mul_comm]; exact T12)
  have e2 : lab L x a c d = lab L x a b c := (h.lab_eq hL ha hc hd ha hb hc).2 Z1
  have f1 : k1 * (g x a c * g x a d) + k2 * (g x b c * g x b d) = 0 := by
    refine mul_left_cancel₀ us0 ?_
    rw [t1, t2] at z0
    field_simp at z0
    linear_combination -z0
  refine ⟨e1, e2, ?_, f1, by linear_combination e + f1⟩
  rcases h.lab_pairs hL ha hb hc hd ab ac ad bc bd cd with ⟨-, k⟩ | ⟨-, k⟩ | ⟨k, -⟩
  exacts [k ▸ e2, k ▸ e1, k.symm]

/-- **Sections 3 to 5**: the projection equation leaves at most one square root. -/
theorem projection_root {a b c d v : V} (hx : IsKS x) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (va : (orthGraph x).Adj v a) (vb : (orthGraph x).Adj v b) (nc : ¬(orthGraph x).Adj v c)
    (nd : ¬(orthGraph x).Adj v d) (c0 : ht x v c ≠ 0) (ab : a ≠ b) (P : Projection x a b c d) : OneRoot L (signField L x S) := by
  have ac : a ≠ c := fun e => nc (e ▸ va)
  have bc : b ≠ c := fun e => nc (e ▸ vb)
  have ad : a ≠ d := fun e => nd (e ▸ va)
  have bd : b ≠ d := fun e => nd (e ▸ vb)
  obtain ⟨m, P⟩ := P
  dsimp only at P
  have p2 := g_mem hL ha hb
  have p0 := h.g_ne ha hb
  have pp : 0 < g x a b ^ 2 := by positivity
  have p1 := h.g_lt ha hb ab
  obtain ⟨q, hq⟩ : ∃ q, q = (g x a b ^ 2) ^ m := ⟨_, rfl⟩
  have qL : q ∈ L := hq ▸ L.pow_mem p2 m
  have q0 : 0 < q := hq ▸ pow_pos pp m
  have q1 : q ≤ 1 := hq ▸ pow_le_one₀ pp.le p1.le
  rw [← hq] at P
  have DL : 1 - g x a b ^ 2 ∈ L := L.sub_mem L.one_mem p2
  have AL : 1 - g x a b ^ 2 * q ∈ L := L.sub_mem L.one_mem (L.mul_mem p2 qL)
  have BL : 1 - q ∈ L := L.sub_mem L.one_mem qL
  have D0 : 0 < 1 - g x a b ^ 2 := by linarith
  have A0 : 0 < 1 - g x a b ^ 2 * q := by nlinarith
  have AB : 1 - q < 1 - g x a b ^ 2 * q := by nlinarith
  have B0 : 0 ≤ 1 - q := by linarith
  have u0 := h.g_ne ha hc; have w0 := h.g_ne hb hc; have s0 := h.g_ne ha hd; have r0 := h.g_ne hb hd; have z0 := h.g_ne hc hd
  by_cases cd : c = d
  · -- one retained ray
    subst cd
    exfalso
    have cc := h.g_self hc
    rcases P with P | P
    · have F := frame hx (g_zero va.2) (g_zero vb.2) p1 c c
      rw [cc] at F P
      have : (1 - g x a b ^ 2) * (ht x v c * ht x v c) + q * ((g x b c - g x a b * g x a c) * (g x b c - g x a b * g x a c)) = 0 := by linear_combination P - F
      have h1 : 0 < (1 - g x a b ^ 2) * (ht x v c * ht x v c) := mul_pos D0 (mul_self_pos.2 c0)
      have h2 := mul_nonneg q0.le (mul_self_nonneg (g x b c - g x a b * g x a c))
      linarith
    · rw [cc] at P
      have k0 : 0 < (1 - g x a b ^ 2 * q) + (1 - q) := by linarith
      refine nz ⟨a, ha, b, hb, c, hc, ab, ac, bc, ?_⟩
      rw [tri_eq, show t x a b c = -((1 - g x a b ^ 2) - (1 - g x a b ^ 2 * q) * g x a c ^ 2 - (1 - g x a b ^ 2 * q) * g x b c ^ 2) / ((1 - g x a b ^ 2 * q) + (1 - q)) by
        rw [eq_div_iff k0.ne', t, g_comm c a]; linear_combination P]
      exact L.div_mem (L.neg_mem (L.sub_mem (L.sub_mem DL (L.mul_mem AL (g_mem hL ha hc))) (L.mul_mem AL (g_mem hL hb hc)))) (L.add_mem AL BL)
  -- the common part of the two cases
  have go : ∀ k2 k3, k2 ∈ L → k3 ∈ L → (1 - g x a b ^ 2) * g x c d - (1 - g x a b ^ 2 * q) * (g x a c * g x a d) - k2 * (g x b c * g x b d) +
      g x a b * (k3 * (g x a c * g x b d) + (1 - q) * (g x b c * g x a d)) = 0 → 0 ≤ k2 → (k2 = 1 - q ∨ (k2 = 1 - g x a b ^ 2 * q ∧ k3 = 1 - g x a b ^ 2 * q)) → OneRoot L (signField L x S) := by
    intro k2 k3 h2 h3 e k2n alt
    obtain ⟨e1, e2, e3, f1, f2⟩ := one_common h hL nz ha hb hc hd ab ac ad bc bd cd DL AL h2 h3 BL D0.ne' A0.ne' e
    -- if `|us| = |wr|`, the coefficients agree
    have eq : (g x a c * g x a d) ^ 2 = (g x b c * g x b d) ^ 2 → k2 = 1 - q → False := fun sq' k => by
      rw [k] at f1
      have k := congrArg (· ^ 2) (show (1 - g x a b ^ 2 * q) * (g x a c * g x a d) = -((1 - q) * (g x b c * g x b d)) by linear_combination f1)
      simp only [neg_sq] at k
      rw [mul_pow (1 - g x a b ^ 2 * q), mul_pow (1 - q), sq'] at k
      have k' := mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero w0 r0)) k
      nlinarith
    rcases same_label h hL nz ha hb hc hd ab ac ad bc bd cd e1 e2 e3 with R | T | T | T
    · exact R
    · -- `a, b` are a pair: `us = wr`
      exfalso
      have o := T.two
      rw [t, t, g_comm d a, g_comm d b] at o
      have usw : g x a c * g x a d = g x b c * g x b d := mul_right_cancel₀ z0 (by linear_combination o)
      rw [← usw, ← add_mul] at f1
      exact mul_ne_zero (by linarith) (mul_ne_zero u0 s0) f1
    · -- `a, c` are a pair
      exfalso
      have H := T.size
      have o1 := T.one; have o2 := T.two; have o3 := T.opp
      have hs : g x a d ^ 2 = g x a b ^ 2 := T.il
      have hw : g x b c ^ 2 = g x a b ^ 2 := by rw [g_comm]; exact T.jk
      have hz : g x c d ^ 2 = g x a b ^ 2 := T.jl
      have hr : g x b d ^ 2 = g x a c ^ 2 := T.kl
      rcases alt with alt | ⟨rfl, rfl⟩
      · exact eq (by rw [mul_pow, mul_pow, hs, hw, hr]; ring) alt
      rw [t, t, g_comm c b, g_comm b a, g_comm d a] at o1
      rw [t, t, g_comm d a, g_comm d c, g_comm c b] at o2
      rw [t, t, g_comm c b, g_comm b a, g_comm d a] at o3
      have m1 : g x b c * g x a b = g x c d * g x a d := mul_left_cancel₀ u0 (by linear_combination o1)
      have m3 : g x a c * g x b c = -(g x b d * g x a d) := mul_right_cancel₀ p0 (by linear_combination o3)
      -- the second equation times `z`
      have n1 : g x a b * g x a c * g x b d * g x c d = -(g x a c ^ 2 * g x a b ^ 2) := by
        refine mul_left_cancel₀ w0 ?_
        rw [show g x b c * (g x a b * g x a c * g x b d * g x c d) = (g x a c * g x b c) * (g x a b * g x b d * g x c d) by ring, m3,
          show -(g x b d * g x a d) * (g x a b * g x b d * g x c d) = -(g x b d ^ 2 * g x a b * (g x c d * g x a d)) by ring, ← m1, hr]; ring
      have n2 : g x a b * g x b c * g x a d * g x c d = g x a b ^ 2 * g x a b ^ 2 := by
        rw [show g x a b * g x b c * g x a d * g x c d = (g x b c * g x a b) * (g x c d * g x a d) by ring, ← m1, show g x b c * g x a b * (g x b c * g x a b) = g x b c ^ 2 * g x a b ^ 2 by ring, hw]
      have f := congrArg (· * g x c d) f2
      have : g x a b ^ 2 * (4 * g x a b ^ 2 * (1 - g x a b ^ 2 * q)) = 0 := by
        have k : (1 - g x a b ^ 2) * g x c d ^ 2 + (1 - g x a b ^ 2 * q) * (g x a b * g x a c * g x b d * g x c d) + (1 - q) * (g x a b * g x b c * g x a d * g x c d) = 0 := by
          simp only [zero_mul] at f; linear_combination f
        rw [n1, n2, hz, H] at k
        linear_combination k
      exact (by positivity : g x a b ^ 2 * (4 * g x a b ^ 2 * (1 - g x a b ^ 2 * q)) ≠ 0) this
    · -- `a, d` are a pair
      exfalso
      have H := T.size
      have o1 := T.one; have o3 := T.opp
      have hu : g x a c ^ 2 = g x a b ^ 2 := T.il
      have hr : g x b d ^ 2 = g x a b ^ 2 := by rw [g_comm]; exact T.jk
      have hz : g x c d ^ 2 = g x a b ^ 2 := by rw [g_comm]; exact T.jl
      have hw : g x b c ^ 2 = g x a d ^ 2 := T.kl
      rcases alt with alt | ⟨rfl, rfl⟩
      · exact eq (by rw [mul_pow, mul_pow, hu, hw, hr]; ring) alt
      rw [t, t, g_comm d b, g_comm b a, g_comm d c, g_comm c a] at o1
      rw [t, t, g_comm d b, g_comm b a, g_comm c a] at o3
      have m1 : g x b d * g x a b = g x c d * g x a c := mul_left_cancel₀ s0 (by linear_combination o1)
      have m3 : g x a d * g x b d = -(g x b c * g x a c) := mul_right_cancel₀ p0 (by linear_combination o3)
      have n1 : g x a b * g x a c * g x b d * g x c d = g x a b ^ 2 * g x a b ^ 2 := by
        rw [show g x a b * g x a c * g x b d * g x c d = (g x b d * g x a b) * (g x c d * g x a c) by ring, ← m1, show g x b d * g x a b * (g x b d * g x a b) = g x b d ^ 2 * g x a b ^ 2 by ring, hr]
      have n2 : g x a b * g x b c * g x a d * g x c d = -(g x a d ^ 2 * g x a b ^ 2) := by
        refine mul_left_cancel₀ u0 ?_
        rw [show g x a c * (g x a b * g x b c * g x a d * g x c d) = -(-(g x b c * g x a c)) * (g x a b * g x a d * g x c d) by ring, ← m3]
        refine mul_left_cancel₀ u0 ?_
        rw [show g x a c * (-(g x a d * g x b d) * (g x a b * g x a d * g x c d)) = -(g x a d ^ 2 * (g x b d * g x a b) * (g x c d * g x a c)) by ring, ← m1,
          show -(g x a d ^ 2 * (g x b d * g x a b) * (g x b d * g x a b)) = -(g x a d ^ 2 * (g x b d ^ 2 * g x a b ^ 2)) by ring, hr,
          show g x a c * (g x a c * -(g x a d ^ 2 * g x a b ^ 2)) = g x a c ^ 2 * -(g x a d ^ 2 * g x a b ^ 2) by ring, hu]; ring
      have f := congrArg (· * g x c d) f2
      have : g x a b ^ 2 * (4 * g x a b ^ 2 * (1 - q) + q * (1 - g x a b ^ 2 * g x a b ^ 2)) = 0 := by
        have k : (1 - g x a b ^ 2) * g x c d ^ 2 + (1 - g x a b ^ 2 * q) * (g x a b * g x a c * g x b d * g x c d) + (1 - q) * (g x a b * g x b c * g x a d * g x c d) = 0 := by
          simp only [zero_mul] at f; linear_combination f
        rw [n1, n2, hz, H] at k
        linear_combination k
      have h4 : 0 < q * (1 - g x a b ^ 2 * g x a b ^ 2) := mul_pos q0 (by nlinarith)
      have h5 : 0 ≤ 4 * g x a b ^ 2 * (1 - q) := by positivity
      exact mul_ne_zero pp.ne' (by linarith : 4 * g x a b ^ 2 * (1 - q) + q * (1 - g x a b ^ 2 * g x a b ^ 2) ≠ 0) this
  rcases P with P | P
  · exact go (1 - q) (1 - q) BL BL P B0 (Or.inl rfl)
  · exact go (1 - g x a b ^ 2 * q) (1 - g x a b ^ 2 * q) AL AL P A0.le (Or.inr ⟨rfl, rfl⟩)

end AnyDeletion
