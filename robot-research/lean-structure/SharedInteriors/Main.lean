import SharedInteriors.Lines
import AlternatingPaths.General

/-!
# Shared interiors force long alternating paths: the theorems (read this file after `Statement.lean`)

Sections 1 and 2 are `contact_table`, `shared_long`, `forced_coordinate` in `Pair.lean` (two bases only).
Here: four bases of interiors with different missing octants, `IsQuad x a b c p`; colourable or not, more interior
bases allowed, `L = ⊤` when there is no path.

The text has 20 (connected), 22 (a ray in three bases), 24 (star; path with `u` in octant 3; ray in three bases and
connected).  Proved here is more: **22** (connected), **24** (a ray in three bases, connected or not).
-/

open scoped InnerProductSpace symmDiff
open TriangleRules AlternatingPaths

namespace SharedInteriors

variable {V : Type*} {x : V → E} {a b c : E} {i j k l : Fin 4} {p : Fin 4 → Fin 4 → V}

/-! ### Pairs of the four bases -/

section
variable (h : IsFrame a b c) (H : IsQuad x a b c p)
include h H

/-- **Two of the four bases that share a ray have `L_ij ≥ 5`.** -/
theorem share_long (ij : i ≠ j) (s : ShareAt x p i j k) : 5 ≤ len x a b c p i j :=
  (shared_long h (misses_of_quad H i) (misses_of_quad H j) ij s.1.symm s.2.1.symm s.2.2).1

theorem len_symm (i j : Fin 4) : len x a b c p i j = len x a b c p j i := (lengths h H).symm i j

omit h in
theorem len_eq_one (ij : i ≠ j) : len x a b c p i j = 1 ↔ ⟪x (p i j), x (p j i)⟫_ℝ = 0 := by
  constructor
  · intro e; exact (SimpleGraph.edist_eq_one_iff_adj.1 e).1.2
  · intro o
    refine SimpleGraph.edist_eq_one_iff_adj.2 ⟨⟨?_, o⟩, Or.inr ⟨H.mem i j ij, H.not_mem ij⟩,
      Or.inl ⟨H.mem j i ij.symm, H.not_mem ij.symm⟩⟩
    intro e; exact H.not_mem ij (e ▸ H.mem j i ij.symm)

theorem len_pos (ij : i ≠ j) : 1 ≤ len x a b c p i j := by
  rcases pair_cases h (misses_of_quad H i) (misses_of_quad H j) ij with e | e | e
  · exact e.ge
  · exact (by decide : (1 : ℕ∞) ≤ 3).trans e.ge
  · exact (by decide : (1 : ℕ∞) ≤ 5).trans e

/-- Not direct: at least three. -/
theorem len_three (ij : i ≠ j) (n : ⟪x (p i j), x (p j i)⟫_ℝ ≠ 0) : 3 ≤ len x a b c p i j := by
  rcases pair_cases h (misses_of_quad H i) (misses_of_quad H j) ij with e | e | e
  · exact absurd ((len_eq_one H ij).1 e) n
  · exact e.ge
  · exact (by decide : (3 : ℕ∞) ≤ 5).trans e

/-- A short pair has one of its two products at most one. -/
theorem short_product (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (n : ¬5 ≤ len x a b c p i j) :
    endProduct x a b c i j (p i) (p j) (col i k) ≤ 1 ∨ endProduct x a b c i j (p i) (p j) (col i l) ≤ 1 := by
  by_contra! hno
  refine n (long_of_products h (misses_of_quad H i) (misses_of_quad H j) ij fun r hr => ?_)
  have : r = col i k ∨ r = col i l := by
    have n1 := col_ne i k j ik ij jk.symm; have n2 := col_ne i l j il ij jl.symm
    have n3 := col_ne i k l ik il kl
    clear hno n; generalize col i j = q at *; generalize col i k = s at *; generalize col i l = t at *
    revert q s t r; decide
  rcases this with rfl | rfl
  exacts [hno.1, hno.2]

omit h H in
/-- The six pairs in any order. -/
theorem sum_relabel {L : Fin 4 → Fin 4 → ℕ∞} (sy : ∀ i j, L i j = L j i) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    ∑ e ∈ pairs, L e.1 e.2 = L i j + L i k + L i l + L j k + L j l + L k l := by
  rw [sum_pairs]
  have s1 := sy 1 0; have s2 := sy 2 0; have s3 := sy 3 0; have s4 := sy 2 1; have s5 := sy 3 1; have s6 := sy 3 2
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | skip
  all_goals fin_cases k <;> first | exact absurd rfl ik | exact absurd rfl jk | skip
  all_goals fin_cases l <;> first | exact absurd rfl il | exact absurd rfl jl | exact absurd rfl kl | skip
  all_goals
    simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk, s1, s2, s3, s4, s5, s6]
    abel

/-- `Σ L ≥ 18 + 2(h − d)`, section 3. -/
theorem sum_counts : 18 + 2 * (long (len x a b c p) : ℕ∞) ≤
    ∑ e ∈ pairs, len x a b c p e.1 e.2 + 2 * (direct (len x a b c p) : ℕ∞) := by
  classical
  have n15 : ¬(5 : ℕ∞) ≤ 1 := by decide
  have n35 : ¬(5 : ℕ∞) ≤ 3 := by decide
  unfold long direct
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have e18 : (18 : ℕ∞) = ∑ _e ∈ pairs, 3 := by decide
  rw [e18, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  have ij : e.1 ≠ e.2 := by revert e; decide
  rcases pair_cases h (misses_of_quad H e.1) (misses_of_quad H e.2) ij with q | q | q
  · change len x a b c p e.1 e.2 = 1 at q
    simp only [q, ite_true, n15, ite_false]; decide
  · change len x a b c p e.1 e.2 = 3 at q
    simp only [q, n35, ite_false]; decide
  · change 5 ≤ len x a b c p e.1 e.2 at q
    have : len x a b c p e.1 e.2 ≠ 1 := fun z => n15 (z ▸ q)
    simp only [q, this, ite_true, ite_false]
    calc (3 + 2 * 1 : ℕ∞) = 5 := by decide
      _ ≤ _ := by simpa using q

/-! ### A ray in three bases -/

/-- A ray `y` in the three bases `D i, D j, D k`, with a direct pair `i l`: the pairs `j l`, `k l` are not direct and
not both short. -/
theorem three_direct_pair (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (s : ShareAt x p i j l) (t : ShareAt x p i k l) (o : ⟪x (p i l), x (p l i)⟫_ℝ = 0) :
    ⟪x (p j l), x (p l j)⟫_ℝ ≠ 0 ∧ ⟪x (p k l), x (p l k)⟫_ℝ ≠ 0 ∧
      (5 ≤ len x a b c p j l ∨ 5 ≤ len x a b c p k l) := by
  have s' := (ShareAt.symm H s).2.2; have t' := (ShareAt.symm H t).2.2
  have oj : ⟪x (p j l), x (p l i)⟫_ℝ = 0 := s'.orth o
  have ok : ⟪x (p k l), x (p l i)⟫_ℝ = 0 := t'.orth o
  have M := misses_of_quad H
  refine ⟨contact_not_direct h (M j) (M l) jl jl il.symm (by simp [ij]) oj,
    contact_not_direct h (M k) (M l) kl kl il.symm (by simp [ik]) ok, ?_⟩
  by_contra! hno
  have cj := contact_qs h (M j) (M l) jl jk ij.symm kl.symm il.symm ik.symm oj
  have ck := contact_qs h (M k) (M l) kl jk.symm ik.symm jl.symm il.symm ij.symm ok
  have pj := (short_product h H jl jk ij.symm kl.symm il.symm ik.symm hno.1.not_ge).resolve_left cj.not_ge
  have pk := (short_product h H kl jk.symm ik.symm jl.symm il.symm ij.symm hno.2.not_ge).resolve_left ck.not_ge
  -- the two rows left: opposite entries at `D l`, inverse ratios at `y`
  have O := (M l).opp h jl.symm kl.symm il.symm jk ij.symm ik.symm
  have e : SameLine (x (p j l)) (x (p k l)) := s'.trans t.2.2
  have R : ∀ q r, rat a b c (x (p j l)) q r = rat a b c (x (p k l)) q r := by
    obtain ⟨ρ, hρ⟩ := e
    have ρ0 : ρ ≠ 0 := by rintro rfl; exact quad_ne H jl (by rw [hρ, zero_smul])
    have : ∀ r, cd a b c (x (p j l)) r = ρ * cd a b c (x (p k l)) r := by
      intro r; rw [hρ]; fin_cases r <;> simp [cd, real_inner_smul_left]
    intro q r
    unfold rat
    rw [this, this, abs_mul, abs_mul, mul_div_mul_left _ _ (abs_ne_zero.2 ρ0)]
  have c1 : col j i = col l k := col_opp j i l k ij.symm jl jk il ik kl.symm
  have c2 : col k i = col l j := col_opp k i l j ik.symm kl jk.symm il ij jl.symm
  unfold endProduct at pj pk
  rw [R, c1, col_symm j l] at pj
  rw [c2, col_symm k l] at pk
  have y0 := (M k).abs_pos kl (col l j); have y1 := (M k).abs_pos kl (col l k)
  have r1 := (M l).rat_pos jl.symm (col l j) (col l k); have r2 := (M l).rat_pos kl.symm (col l k) (col l j)
  have inv : rat a b c (x (p k l)) (col l j) (col l k) * rat a b c (x (p k l)) (col l k) (col l j) = 1 := by
    unfold rat; field_simp
  have := mul_le_mul pj pk (by have := (M k).rat_pos kl (col l k) (col l j); positivity) zero_le_one
  have e2 : rat a b c (x (p k l)) (col l j) (col l k) * rat a b c (x (p l j)) (col l j) (col l k) *
      (rat a b c (x (p k l)) (col l k) (col l j) * rat a b c (x (p l k)) (col l k) (col l j)) =
      (rat a b c (x (p k l)) (col l j) (col l k) * rat a b c (x (p k l)) (col l k) (col l j)) *
      (rat a b c (x (p l j)) (col l j) (col l k) * rat a b c (x (p l k)) (col l k) (col l j)) := by ring
  rw [e2, inv] at this
  linarith

/-- **A ray in three of the bases: the sum is at least 24** (the text has 22, and 24 with connectivity). -/
theorem three_share (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (s : ShareAt x p i j l) (t : ShareAt x p i k l) : 24 ≤ ∑ e ∈ pairs, len x a b c p e.1 e.2 := by
  have sy := len_symm h H
  have L1 := share_long h H ij s
  have L2 := share_long h H ik t
  have u : ShareAt x p j k l := (ShareAt.symm H s).trans t
  have L3 := share_long h H jk u
  -- one direct pair among the last three costs two and one long pair gives two
  have key : ∀ {i j k : Fin 4}, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → ShareAt x p i j l → ShareAt x p i k l →
      ⟪x (p i l), x (p l i)⟫_ℝ = 0 →
      9 ≤ len x a b c p i l + len x a b c p j l + len x a b c p k l := by
    intro i j k ij ik il jk jl kl s t o
    obtain ⟨n1, n2, n3⟩ := three_direct_pair h H ij ik il jk jl kl s t o
    have m1 := len_three h H jl n1; have m2 := len_three h H kl n2
    have m0 := len_pos h H il
    rcases n3 with n3 | n3
    · calc (9 : ℕ∞) = 1 + 5 + 3 := by decide
        _ ≤ _ := add_le_add (add_le_add m0 n3) m2
    · calc (9 : ℕ∞) = 1 + 3 + 5 := by decide
        _ ≤ _ := add_le_add (add_le_add m0 m1) n3
  have nine : 9 ≤ len x a b c p i l + len x a b c p j l + len x a b c p k l := by
    by_cases o1 : ⟪x (p i l), x (p l i)⟫_ℝ = 0
    · exact key ij ik il jk jl kl s t o1
    by_cases o2 : ⟪x (p j l), x (p l j)⟫_ℝ = 0
    · have := key ij.symm jk jl ik il kl (ShareAt.symm H s) u o2
      rwa [add_comm (len x a b c p j l)] at this
    by_cases o3 : ⟪x (p k l), x (p l k)⟫_ℝ = 0
    · have := key ik.symm jk.symm kl ij il jl (ShareAt.symm H t) (ShareAt.symm H u) o3
      rwa [add_assoc, add_comm] at this
    calc (9 : ℕ∞) = 3 + 3 + 3 := by decide
      _ ≤ _ := add_le_add (add_le_add (len_three h H il o1) (len_three h H jl o2)) (len_three h H kl o3)
  rw [sum_relabel sy ij ik il jk jl kl]
  calc (24 : ℕ∞) = 5 + 5 + 5 + 9 := by decide
    _ ≤ len x a b c p i j + len x a b c p i k + len x a b c p j k +
        (len x a b c p i l + len x a b c p j l + len x a b c p k l) :=
      add_le_add (add_le_add (add_le_add L1 L2) L3) nine
    _ = _ := by ac_rfl

/-! ### Star -/

/-- **Star**: `D i` shares three different rays with `D j`, `D k`, `D l` (up to the names of the leaves their octants
are `k, l, j`).  The leaf pairs are not direct, and the sum is at least 24. -/
theorem star_sum (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (s : ShareAt x p i j k) (t : ShareAt x p i k l) (u : ShareAt x p i l j) :
    (3 ≤ len x a b c p j k ∧ 3 ≤ len x a b c p k l ∧ 3 ≤ len x a b c p j l) ∧
    24 ≤ ∑ e ∈ pairs, len x a b c p e.1 e.2 := by
  have key : ∀ {j k l : Fin 4}, i ≠ k → i ≠ l → j ≠ k → k ≠ l → j ≠ l → ShareAt x p i j k → ShareAt x p i k l →
      3 ≤ len x a b c p j k := by
    intro j k l ik il jk kl jl s t
    -- `p j k = y_j`, at a right angle to `y_k = p k l`, whose octant is not `j`
    refine len_three h H jk (contact_not_direct h (misses_of_quad H j) (misses_of_quad H k) jk (m := k) (n := l)
      jk kl (by simp [Ne.symm jl]) ?_)
    refine (ShareAt.symm H s).2.2.orth ?_
    rw [real_inner_comm]
    exact (ShareAt.symm H t).2.2.orth (H.orth i l k il ik kl.symm)
  have a1 := key ik il jk kl jl s t
  have a2 := key il ij kl jl.symm jk.symm t u
  have a3 := key ij ik jl.symm jk kl.symm u s
  rw [len_symm h H l j] at a3
  refine ⟨⟨a1, a2, a3⟩, ?_⟩
  rw [sum_relabel (len_symm h H) ij ik il jk jl kl]
  calc (24 : ℕ∞) = 5 + 5 + 5 + 3 + 3 + 3 := by decide
    _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (share_long h H ij s) (share_long h H ik t))
      (share_long h H il u)) a1) a3) a2

/-! ### Path -/

/-- **Path** `D i, D j, D k, D l` with successive intersections `u` in octant `k`, `v` in octant `i`, `w` in
octant `j`: the pair `i k` is direct, `i l` and `j l` are not, and the sum is at least 22 (the text allows `i l` direct
and has 20). -/
theorem path_k (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (u : ShareAt x p i j k) (v : ShareAt x p j k i) (w : ShareAt x p k l j) :
    (len x a b c p i k = 1 ∧ 3 ≤ len x a b c p i l ∧ 3 ≤ len x a b c p j l) ∧
    22 ≤ ∑ e ∈ pairs, len x a b c p e.1 e.2 := by
  have M := misses_of_quad H
  have ouv : ⟪x (p i k), x (p k i)⟫_ℝ = 0 := by
    refine u.2.2.orth ?_
    rw [real_inner_comm]; exact (ShareAt.symm H v).2.2.orth (H.orth j i k ij.symm jk ik)
  have a1 : len x a b c p i k = 1 := (len_eq_one H ik).2 ouv
  have a2 : 3 ≤ len x a b c p i l := by
    refine len_three h H il fun o => ?_
    -- the row `i XOR k` of the pair `i l`
    have D := direct_products h (M i) (M l) il o (col i k) (col_ne i k l ik il kl)
    have O1 := (M i).opp h il ik ij kl.symm jl.symm jk.symm
    have O2 := (M l).opp h il.symm jl.symm kl.symm ij ik jk
    have O3 := (M k).opp h jk.symm ik.symm kl ij.symm jl il
    have E := edge_abs h ik.symm (H.mem i k ik) (H.mem k i ik.symm) ouv rfl
      (by rw [col_symm k i, col_opp k j i l jk.symm ik.symm kl ij.symm jl il]; exact col_ne i l k il ik kl.symm :
        col k j ≠ col k i)
      (by rw [col_symm k i, col_opp k l i j kl ik.symm jk.symm il.symm jl.symm ij]; exact col_ne i j k ij ik jk :
        col k l ≠ col k i)
      (col_ne k j l jk.symm kl jl)
    have c1 : col k j = col i l := col_opp k j i l jk.symm ik.symm kl ij.symm jl il
    have c2 : col l j = col i k := col_opp l j i k jl.symm il.symm kl.symm ij.symm jk ik
    rw [col_symm k i, c1] at E O3
    rw [col_symm l i, c2] at O2
    have W : rat a b c (x (p k j)) (col i l) (col i k) = rat a b c (x (p l j)) (col i l) (col i k) := by
      obtain ⟨ρ, hρ⟩ := w.2.2
      have ρ0 : ρ ≠ 0 := by rintro rfl; exact quad_ne H jk.symm (by rw [hρ, zero_smul])
      have : ∀ r, cd a b c (x (p k j)) r = ρ * cd a b c (x (p l j)) r := by
        intro r; rw [hρ]; fin_cases r <;> simp [cd, real_inner_smul_left]
      unfold rat
      rw [this, this, abs_mul, abs_mul, mul_div_mul_left _ _ (abs_ne_zero.2 ρ0)]
    rw [W] at O3
    have pu2 := (M i).abs_pos ik (col i k); have pu3 := (M i).abs_pos ik (col i l)
    have pv2 := (M k).abs_pos ik.symm (col i k); have pv3 := (M k).abs_pos ik.symm (col i l)
    have pw2 := (M l).abs_pos jl.symm (col i k); have pw3 := (M l).abs_pos jl.symm (col i l)
    have py2 := (M i).abs_pos il (col i k); have py3 := (M i).abs_pos il (col i l)
    have pz2 := (M l).abs_pos il.symm (col i k); have pz3 := (M l).abs_pos il.symm (col i l)
    have uv' : |cd a b c (x (p i k)) (col i l)| * |cd a b c (x (p k i)) (col i l)| <
        |cd a b c (x (p i k)) (col i k)| * |cd a b c (x (p k i)) (col i k)| := by
      have := mul_pos ((M i).abs_pos ik (col k l)) ((M k).abs_pos ik.symm (col k l))
      linarith
    unfold endProduct at D
    unfold rat at D O1 O2 O3
    rw [div_mul_div_comm, div_lt_one (by positivity)] at D
    rw [div_mul_div_comm, one_lt_div (by positivity)] at O1 O2 O3
    -- `y₂u₃ > y₃u₂`, `z₂w₃ > z₃w₂`, `w₂v₃ > w₃v₂`, `u₂v₂ > u₃v₃`, `y₂z₂ < y₃z₃`
    generalize |cd a b c (x (p i l)) (col i k)| = y2 at *
    generalize |cd a b c (x (p i l)) (col i l)| = y3 at *
    generalize |cd a b c (x (p l i)) (col i k)| = z2 at *
    generalize |cd a b c (x (p l i)) (col i l)| = z3 at *
    generalize |cd a b c (x (p l j)) (col i k)| = w2 at *
    generalize |cd a b c (x (p l j)) (col i l)| = w3 at *
    generalize |cd a b c (x (p i k)) (col i k)| = u2 at *
    generalize |cd a b c (x (p i k)) (col i l)| = u3 at *
    generalize |cd a b c (x (p k i)) (col i k)| = v2 at *
    generalize |cd a b c (x (p k i)) (col i l)| = v3 at *
    have s1 := mul_lt_mul'' O1 O2 (by positivity) (by positivity)
    have s2 := mul_lt_mul'' O3 uv' (by positivity) (by positivity)
    have s3 := mul_lt_mul'' s1 s2 (by positivity) (by positivity)
    have : (y2 * z2) * (u3 * w3 * (w2 * v3) * (u2 * v2)) < (y3 * z3) * (u3 * w3 * (w2 * v3) * (u2 * v2)) :=
      mul_lt_mul_of_pos_right D (by positivity)
    nlinarith
  have a3 : 3 ≤ len x a b c p j l := by
    refine len_three h H jl (contact_not_direct h (M j) (M l) jl (m := i) (n := j) ij.symm jl.symm (by simp [il]) ?_)
    refine v.2.2.orth ?_
    rw [real_inner_comm]; exact (ShareAt.symm H w).2.2.orth (H.orth k j i jk.symm ik.symm ij.symm)
  refine ⟨⟨a1, a2, a3⟩, ?_⟩
  rw [sum_relabel (len_symm h H) ij ik il jk jl kl]
  calc (22 : ℕ∞) = 5 + 1 + 3 + 5 + 3 + 5 := by decide
    _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (share_long h H ij u) a1.ge) a2)
      (share_long h H jk v)) a3) (share_long h H kl w)

/-- **Path** with `u` in octant `l` (the text: `u` has octant 3): no pair is direct and the sum is at least 24. -/
theorem path_l (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (u : ShareAt x p i j l) (v : ShareAt x p j k i) (w : ShareAt x p k l j) :
    (3 ≤ len x a b c p i k ∧ 3 ≤ len x a b c p i l ∧ 3 ≤ len x a b c p j l) ∧
    24 ≤ ∑ e ∈ pairs, len x a b c p e.1 e.2 := by
  have M := misses_of_quad H
  have ouv : ⟪x (p i l), x (p k i)⟫_ℝ = 0 := by
    refine u.2.2.orth ?_
    rw [real_inner_comm]; exact (ShareAt.symm H v).2.2.orth (H.orth j i l ij.symm jl il)
  have a1 : 3 ≤ len x a b c p i k :=
    len_three h H ik (contact_not_direct h (M i) (M k) ik (m := l) (n := i) il ik.symm (by simp [kl.symm]) ouv)
  have a2 : 3 ≤ len x a b c p i l := by
    refine len_three h H il fun o => ?_
    -- a ring `u, v, w, z`
    have ovw : ⟪x (p k i), x (p k j)⟫_ℝ = 0 := H.orth k i j ik.symm jk.symm ij
    have owz : ⟪x (p k j), x (p l i)⟫_ℝ = 0 := w.2.2.orth (H.orth l j i jl.symm il.symm ij.symm)
    rcases no_ring (quad_ne H il) (quad_ne H ik.symm) (quad_ne H jk.symm) (quad_ne H il.symm) ouv ovw owz
      (by rw [real_inner_comm]; exact o) with q | q
    · exact jl (sameLine_class (H.off i l il) (H.mem i l il) (H.mem k j jk.symm) q).symm
    · exact share_unique H kl ij.symm w ⟨ik, il, q⟩
  have a3 : 3 ≤ len x a b c p j l := by
    refine len_three h H jl (contact_not_direct h (M j) (M l) jl (m := i) (n := j) ij.symm jl.symm (by simp [il]) ?_)
    refine v.2.2.orth ?_
    rw [real_inner_comm]; exact (ShareAt.symm H w).2.2.orth (H.orth k j i jk.symm ik.symm ij.symm)
  refine ⟨⟨a1, a2, a3⟩, ?_⟩
  rw [sum_relabel (len_symm h H) ij ik il jk jl kl]
  calc (24 : ℕ∞) = 5 + 3 + 3 + 5 + 3 + 5 := by decide
    _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (share_long h H ij u) a1) a2)
      (share_long h H jk v)) a3) (share_long h H kl w)

/-- A centre that meets the three other bases, through any rays: at least 24. -/
theorem centre (i : Fin 4) (s : ∀ j, i ≠ j → ∃ m, ShareAt x p i j m) : 24 ≤ ∑ e ∈ pairs, len x a b c p e.1 e.2 := by
  obtain ⟨j, k, l, ij, ik, il, jk, jl, kl⟩ : ∃ j k l : Fin 4, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
    clear s; revert i; decide
  obtain ⟨m, sj⟩ := s j ij
  obtain ⟨n, sk⟩ := s k ik
  obtain ⟨r, sl⟩ := s l il
  have oct : ∀ {i j k l m : Fin 4}, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → m ≠ i → m ≠ j → m = k ∨ m = l := by
    decide
  rcases oct ij ik il jk jl kl sj.1 sj.2.1 with rfl | rfl <;>
  rcases oct ik ij il jk.symm kl jl sk.1 sk.2.1 with rfl | rfl <;>
  rcases oct il ij ik jl.symm kl.symm jk sl.1 sl.2.1 with rfl | rfl
  · exact three_share h H ik il ij kl jk.symm jl.symm sk sl
  · exact three_share h H ij il ik jl jk kl.symm sj sl
  · exact (star_sum h H ij ik il jk jl kl sj sk sl).2
  · exact three_share h H ij il ik jl jk kl.symm sj sl
  · exact three_share h H ik il ij kl jk.symm jl.symm sk sl
  · exact (star_sum h H ij il ik jl jk kl.symm sj sl sk).2
  · exact three_share h H ij ik il jk jl kl sj sk
  · exact three_share h H ij ik il jk jl kl sj sk

/-- Three successive shared rays: at least 24, or the path of `path_k`. -/
theorem chain_cases (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) {m n r : Fin 4}
    (s : ShareAt x p i j m) (t : ShareAt x p j k n) (u : ShareAt x p k l r) :
    24 ≤ ∑ e ∈ pairs, len x a b c p e.1 e.2 ∨
    (ShareAt x p i j k ∧ ShareAt x p j k i ∧ ShareAt x p k l j) ∨
    (ShareAt x p l k j ∧ ShareAt x p k j l ∧ ShareAt x p j i k) := by
  have oct : ∀ {i j k l m : Fin 4}, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → m ≠ i → m ≠ j → m = k ∨ m = l := by
    decide
  rcases oct jk ij.symm jl ik.symm kl il t.1 t.2.1 with rfl | rfl
  · rcases oct kl ik.symm jk.symm il.symm jl.symm ij u.1 u.2.1 with rfl | rfl
    · exact Or.inl (three_share h H jk jl ij.symm kl ik.symm il.symm t (ShareAt.trans t u))
    · rcases oct ij ik il jk jl kl s.1 s.2.1 with rfl | rfl
      · exact Or.inr (Or.inl ⟨s, t, u⟩)
      · exact Or.inl (path_l h H ij ik il jk jl kl s t u).2
  · rcases oct ij ik il jk jl kl s.1 s.2.1 with rfl | rfl
    · rcases oct kl ik.symm jk.symm il.symm jl.symm ij u.1 u.2.1 with rfl | rfl
      · exact Or.inl (path_l h H kl.symm jl.symm il.symm jk.symm ik.symm ij.symm (ShareAt.symm H u) (ShareAt.symm H t)
          (ShareAt.symm H s)).2
      · exact Or.inr (Or.inr ⟨ShareAt.symm H u, ShareAt.symm H t, ShareAt.symm H s⟩)
    · exact Or.inl (three_share h H ij ik il jk jl kl s (ShareAt.trans s t))

omit h H in
/-- A connected graph on four points contains a star or a path with three edges. -/
theorem star_or_path {G : SimpleGraph (Fin 4)} (C : G.Connected) :
    ∃ i j k l : Fin 4, (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) ∧
      ((G.Adj i j ∧ G.Adj i k ∧ G.Adj i l) ∨ (G.Adj i j ∧ G.Adj j k ∧ G.Adj k l)) := by
  classical
  have cut : ∀ f : Fin 4 → Bool, (∀ i j, G.Adj i j → f i = f j) → ∀ i j, f i = f j := by
    intro f hf i j
    obtain ⟨w⟩ := C.preconnected i j
    induction w with
    | nil => rfl
    | cons e w ih => exact (hf _ _ e).trans ih
  let M : Fin 4 → Fin 4 → Bool := fun i j => decide (G.Adj i j)
  have sy : ∀ i j, M i j = M j i := fun i j => by simp only [M, G.adj_comm]
  have di : ∀ i, M i i = false := fun i => by simp [M]
  have hM : ∀ i j, G.Adj i j ↔ M i j = true := fun i j => by simp [M]
  simp only [hM] at cut ⊢
  let N : Bool → Bool → Bool → Bool → Bool → Bool → Fin 4 → Fin 4 → Bool := fun a b c d e f =>
    ![![false, a, b, c], ![a, false, d, e], ![b, d, false, f], ![c, e, f, false]]
  have eM : M = N (M 0 1) (M 0 2) (M 0 3) (M 1 2) (M 1 3) (M 2 3) := by
    have s1 := sy 1 0; have s2 := sy 2 0; have s3 := sy 3 0; have s4 := sy 2 1; have s5 := sy 3 1; have s6 := sy 3 2
    funext i j; fin_cases i <;> fin_cases j <;> simp [N, di, s1, s2, s3, s4, s5, s6]
  have key : ∀ a b c d e f : Bool, (∀ g : Fin 4 → Bool, (∀ i j, N a b c d e f i j = true → g i = g j) → ∀ i j, g i = g j) →
      ∃ i j k l : Fin 4, (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) ∧
      ((N a b c d e f i j = true ∧ N a b c d e f i k = true ∧ N a b c d e f i l = true) ∨
       (N a b c d e f i j = true ∧ N a b c d e f j k = true ∧ N a b c d e f k l = true)) := by
    decide +kernel
  rw [eM] at cut ⊢
  exact key _ _ _ _ _ _ cut

omit h in
theorem meet_share (e : (meetGraph x p).Adj i j) : ∃ m, ShareAt x p i j m := by
  rcases e.2 with ⟨m, s⟩ | ⟨m, s⟩
  exacts [⟨m, s⟩, ⟨m, ShareAt.symm H s⟩]

/-- **Connected by shared rays: at least 24, or the bases form a path with `u` in the octant that the third base misses**
(then the first and third base are a direct pair). -/
theorem connected_cases (C : (meetGraph x p).Connected) : 24 ≤ ∑ e ∈ pairs, len x a b c p e.1 e.2 ∨
    ∃ i j k l : Fin 4, (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) ∧
      ShareAt x p i j k ∧ ShareAt x p j k i ∧ ShareAt x p k l j := by
  obtain ⟨i, j, k, l, ⟨ij, ik, il, jk, jl, kl⟩, ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩⟩ := star_or_path C
  · left
    refine centre h H i fun m im => ?_
    have : ∀ i j k l m : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → i ≠ m → m = j ∨ m = k ∨ m = l := by decide
    rcases this i j k l m ij ik il jk jl kl im with rfl | rfl | rfl
    exacts [meet_share H e1, meet_share H e2, meet_share H e3]
  · obtain ⟨m, s⟩ := meet_share H e1
    obtain ⟨n, t⟩ := meet_share H e2
    obtain ⟨r, u⟩ := meet_share H e3
    rcases chain_cases h H ij ik il jk jl kl s t u with g | g | g
    · exact Or.inl g
    · exact Or.inr ⟨i, j, k, l, ⟨ij, ik, il, jk, jl, kl⟩, g⟩
    · exact Or.inr ⟨l, k, j, i, ⟨kl.symm, jl.symm, il.symm, jk.symm, ik.symm, ij.symm⟩, g⟩

/-- **Connected by shared rays: at least 22** (the text has 20). -/
theorem connected_sum (C : (meetGraph x p).Connected) : 22 ≤ ∑ e ∈ pairs, len x a b c p e.1 e.2 := by
  rcases connected_cases h H C with g | ⟨i, j, k, l, ⟨ij, ik, il, jk, jl, kl⟩, s, t, u⟩
  · exact (by decide : (22 : ℕ∞) ≤ 24).trans g
  · exact (path_k h H ij ik il jk jl kl s t u).2

/-- The four counts of section 3 as the text has them (weaker than `connected_sum`, `three_share`). -/
theorem text_counts :
    ((meetGraph x p).Connected → 20 ≤ ∑ e ∈ pairs, len x a b c p e.1 e.2) ∧
    (∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → ShareAt x p i j l → ShareAt x p i k l →
      22 ≤ ∑ e ∈ pairs, len x a b c p e.1 e.2) :=
  ⟨fun C => (by decide : (20 : ℕ∞) ≤ 22).trans (connected_sum h H C), fun _ _ _ _ ij ik il jk jl kl s t =>
    (by decide : (22 : ℕ∞) ≤ 24).trans (three_share h H ij ik il jk jl kl s t)⟩

/-- No ray in three bases: the intersection graph is a forest (section 3: a tree, if connected). -/
theorem intersection_forest (once : ∀ i j k m, i ≠ j → i ≠ k → j ≠ k → ShareAt x p i j m → ¬ShareAt x p i k m) :
    (meetGraph x p).IsAcyclic := by
  have tri : ∀ {i j k : Fin 4}, i ≠ j → i ≠ k → j ≠ k → (meetGraph x p).Adj i j → (meetGraph x p).Adj j k →
      (meetGraph x p).Adj i k → False := by
    intro i j k ij ik jk e1 e2 e3
    obtain ⟨m, s⟩ := meet_share H e1; obtain ⟨n, t⟩ := meet_share H e3; obtain ⟨r, u⟩ := meet_share H e2
    obtain ⟨rfl, -⟩ := triangle_common h H ij ik jk s t u
    exact once i j k m ij ik jk s t
  have ring : ∀ {i j k l : Fin 4}, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → (meetGraph x p).Adj i j →
      (meetGraph x p).Adj j k → (meetGraph x p).Adj k l → (meetGraph x p).Adj l i → False := by
    intro i j k l ij ik il jk jl kl e1 e2 e3 e4
    obtain ⟨m1, s1⟩ := meet_share H e1; obtain ⟨m2, s2⟩ := meet_share H e2
    obtain ⟨m3, s3⟩ := meet_share H e3; obtain ⟨m4, s4⟩ := meet_share H e4
    have n12 : m1 ≠ m2 := by rintro rfl; exact once j i k m1 ij.symm jk ik (ShareAt.symm H s1) s2
    have n23 : m2 ≠ m3 := by rintro rfl; exact once k j l m2 jk.symm kl jl (ShareAt.symm H s2) s3
    have n34 : m3 ≠ m4 := by rintro rfl; exact once l k i m3 kl.symm il.symm ik.symm (ShareAt.symm H s3) s4
    have n41 : m4 ≠ m1 := by rintro rfl; exact once i l j m4 il ij jl.symm (ShareAt.symm H s4) s1
    have o12 : ⟪x (p i m1), x (p j m2)⟫_ℝ = 0 := s1.2.2.orth (H.orth j m1 m2 s1.2.1.symm s2.1.symm n12)
    have o23 : ⟪x (p j m2), x (p k m3)⟫_ℝ = 0 := s2.2.2.orth (H.orth k m2 m3 s2.2.1.symm s3.1.symm n23)
    have o34 : ⟪x (p k m3), x (p l m4)⟫_ℝ = 0 := s3.2.2.orth (H.orth l m3 m4 s3.2.1.symm s4.1.symm n34)
    have o41 : ⟪x (p l m4), x (p i m1)⟫_ℝ = 0 := s4.2.2.orth (H.orth i m4 m1 s4.2.1.symm s1.1.symm n41)
    have all : ∀ i j k l m : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → m ≠ i → m ≠ j → m ≠ k → m ≠ l →
        False := by decide
    rcases no_ring (quad_ne H s1.1.symm) (quad_ne H s2.1.symm) (quad_ne H s3.1.symm) (quad_ne H s4.1.symm)
      o12 o23 o34 o41 with q | q
    · have := sameLine_class (H.off i m1 s1.1.symm) (H.mem i m1 s1.1.symm) (H.mem k m3 s3.1.symm) q
      subst this
      exact all i j k l m1 ij ik il jk jl kl s1.1 s1.2.1 s3.1 s3.2.1
    · have := sameLine_class (H.off j m2 s2.1.symm) (H.mem j m2 s2.1.symm) (H.mem l m4 s4.1.symm) q
      subst this
      exact all i j k l m2 ij ik il jk jl kl s4.2.1 s2.1 s2.2.1 s4.1
  intro i w hw
  have hl : w.length ≤ 4 := by simpa using hw.support_nodup.length_le_card
  have nd := hw.support_nodup
  match w, hw, hl, nd with
  | .nil, hw, _, _ => exact hw.ne_nil rfl
  | .cons e .nil, _, _, _ => exact e.ne rfl
  | .cons e (.cons f .nil), hw, _, _ => have := hw.three_le_length; simp at this
  | .cons e (.cons f (.cons g .nil)), _, _, nd => exact tri e.ne g.ne.symm f.ne e f g.symm
  | .cons e (.cons f (.cons g (.cons r .nil))), _, _, nd =>
    simp at nd
    exact ring e.ne (by tauto) r.ne.symm f.ne (by tauto) g.ne e f g r
  | .cons e (.cons f (.cons g (.cons r (.cons r' w)))), _, hl, _ => simp at hl; omega

end

/-! ### The theorem for an uncolourable family -/

section family
variable {V : Type} {x : V → E} {a b c : E} {T : Finset (Finset V)}

/-- **The theorem of 056az**, for an uncolourable family as in 056aw: `x` gives the rays, `T` the required bases, the
frame `a, b, c` is not a required base, exactly four required bases consist of interiors.  Then these are `D 0, ..., D 3`,
`D i` the one that misses octant `i`, with ray `p i j` in octant `j`; the six pairs are joined, and
* two bases with a common ray have `L_ij ≥ 5`;
* connected by common rays: sum `≥ 22` (text: 20);
* one of the four meets the three others (in particular a star through three different rays): sum `≥ 24`;
* a ray in at least three of the four: sum `≥ 24` (text: 22, and 24 when connected). -/
theorem shared_interiors (hT : Realizes x T) (unc : VectorUncolourable x T) (h : IsFrame a b c)
    (hF : ∀ t ∈ T, ∃ v ∈ t, ¬OnAxis a b c (x v)) (four : (interiorBases x T a b c).ncard = 4) :
    ∃ (D : Fin 4 → Finset V) (p : Fin 4 → Fin 4 → V),
      Function.Injective D ∧ Set.range D = interiorBases x T a b c ∧ IsQuad x a b c p ∧
      (∀ t ∈ T, ∀ i, (∀ v ∈ t, v ∉ selected x a b c i) ↔ t = D i) ∧
      (∀ i v, v ∈ D i ↔ ∃ j, i ≠ j ∧ v = p i j) ∧
      (∀ i j, i ≠ j → (pairGraph x a b c i j).Reachable (p i j) (p j i)) ∧
      let L := len x a b c p
      (∀ i j v, i ≠ j → v ∈ D i → v ∈ D j → 5 ≤ L i j) ∧
      ((interGraph D).Connected → 22 ≤ ∑ e ∈ pairs, L e.1 e.2) ∧
      ((∃ i, ∀ j, i ≠ j → (interGraph D).Adj i j) → 24 ≤ ∑ e ∈ pairs, L e.1 e.2) ∧
      ((∃ v i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ v ∈ D i ∧ v ∈ D j ∧ v ∈ D k) → 24 ≤ ∑ e ∈ pairs, L e.1 e.2) := by
  obtain ⟨D, p, inj, range, hm, one, mem, R, -, -⟩ := six_alternating_paths hT unc h hF four
  have DT : ∀ i, D i ∈ interiorBases x T a b c := fun i => range ▸ ⟨i, rfl⟩
  have cls : ∀ i, ∀ v ∈ D i, ∃ j, i ≠ j ∧ v ∈ selected x a b c j := by
    intro i v hv
    obtain ⟨o1, o2, o3⟩ := (DT i).2 v hv
    obtain ⟨j, hj⟩ := exists_class o1 o2 o3
    refine ⟨j, ?_, hj⟩
    rintro rfl
    exact (hm _ (DT i).1 i).2 rfl v hv hj
  have sel : ∀ i j, i ≠ j → p i j ∈ selected x a b c j := fun i j ij => (one i j ij _ (mem i j ij)).2 rfl
  have H : IsQuad x a b c p := by
    refine ⟨fun i j ij => (DT i).2 _ (mem i j ij), sel, fun i j k ij ik jk => ?_⟩
    refine (hT _ (DT i).1).2.2 _ (mem i j ij) _ (mem i k ik) fun e => ?_
    exact class_unique jk (sel i j ij) (e ▸ sel i k ik) ((DT i).2 _ (mem i j ij))
  have sh : ∀ i j v, v ∈ D i → v ∈ D j → ∃ m, i ≠ m ∧ j ≠ m ∧ v = p i m ∧ v = p j m := by
    intro i j v hi hj
    obtain ⟨m, im, hv⟩ := cls i v hi
    obtain ⟨n, jn, hv'⟩ := cls j v hj
    obtain rfl : m = n := by_contra fun mn => class_unique mn hv hv' ((DT i).2 v hi)
    exact ⟨m, im, jn, (one i m im v hi).1 hv, (one j m jn v hj).1 hv'⟩
  have share : ∀ i j v, v ∈ D i → v ∈ D j → ∃ m, v = p i m ∧ ShareAt x p i j m := by
    intro i j v hi hj
    obtain ⟨m, im, jm, e, e'⟩ := sh i j v hi hj
    exact ⟨m, e, im.symm, jm.symm, by rw [← e, ← e']; exact SameLine.refl _⟩
  have adj : ∀ i j, (interGraph D).Adj i j → ∃ m, ShareAt x p i j m := by
    rintro i j ⟨-, v, hi, hj⟩
    obtain ⟨m, -, s⟩ := share i j v hi hj; exact ⟨m, s⟩
  refine ⟨D, p, inj, range, H, hm, fun i v => ⟨fun hv => ?_, ?_⟩, R, ?_, ?_, ?_, ?_⟩
  · obtain ⟨j, ij, hj⟩ := cls i v hv; exact ⟨j, ij, (one i j ij v hv).1 hj⟩
  · rintro ⟨j, ij, rfl⟩; exact mem i j ij
  · intro i j v ij hi hj
    obtain ⟨m, -, s⟩ := share i j v hi hj
    exact share_long h H ij s
  · intro C
    refine connected_sum h H (C.mono fun i j e => ?_)
    exact ⟨e.1, Or.inl (adj i j e)⟩
  · rintro ⟨i, hi⟩
    exact centre h H i fun j ij => adj i j (hi j ij)
  · rintro ⟨v, i, j, k, ij, ik, jk, hi, hj, hk⟩
    obtain ⟨m, e, s⟩ := share i j v hi hj
    obtain ⟨n, e', t⟩ := share i k v hi hk
    obtain rfl : m = n := by
      by_contra mn
      exact class_unique mn (e ▸ sel i m s.1.symm) (e' ▸ sel i n t.1.symm) ((DT i).2 v hi)
    exact three_share h H ij ik s.1.symm jk s.2.1.symm t.2.1.symm s t

end family

end SharedInteriors
