import SharedInteriors.Statement

/-! Sections 1 and 2: two bases of interiors that miss the octants `i` and `j`. -/

open scoped InnerProductSpace symmDiff
open TriangleRules AlternatingPaths

namespace SharedInteriors

variable {V : Type*} {x : V → E} {a b c : E} {i j k l : Fin 4} {d e : Fin 4 → V}

theorem misses_of_quad {p : Fin 4 → Fin 4 → V} (H : IsQuad x a b c p) (i : Fin 4) : Misses x a b c i (p i) :=
  ⟨H.off i, H.mem i, H.orth i⟩

namespace Misses

theorem cd_ne (H : Misses x a b c i d) (ij : i ≠ j) (r : Fin 3) : cd a b c (x (d j)) r ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := H.off j ij
  fin_cases r <;> assumption

theorem abs_pos (H : Misses x a b c i d) (ij : i ≠ j) (r : Fin 3) : 0 < |cd a b c (x (d j)) r| :=
  _root_.abs_pos.2 (H.cd_ne ij r)

theorem rat_pos (H : Misses x a b c i d) (ij : i ≠ j) (q r : Fin 3) : 0 < rat a b c (x (d j)) q r :=
  div_pos (H.abs_pos ij r) (H.abs_pos ij q)

theorem not_mem (H : Misses x a b c i d) (ij : i ≠ j) : d j ∉ selected x a b c i :=
  fun h => class_unique ij h (H.mem j ij) (H.off j ij)

/-- The right angle between two rays of one base. -/
theorem eq_in (h : IsFrame a b c) (H : Misses x a b c i d) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k)
    (jl : j ≠ l) (kl : k ≠ l) :
    |cd a b c (x (d j)) (col i l)| * |cd a b c (x (d k)) (col i l)| =
      |cd a b c (x (d j)) (col i j)| * |cd a b c (x (d k)) (col i j)| +
      |cd a b c (x (d j)) (col i k)| * |cd a b c (x (d k)) (col i k)| :=
  edge_abs h jk (H.mem j ij) (H.mem k ik) (H.orth j k ij ik jk) (col_opp i l j k il ij ik jl.symm kl.symm jk)
    (col_ne i j l ij il jl) (col_ne i k l ik il kl) (col_ne i j k ij ik jk)

/-- 056aw (3): opposite entries of one matrix. -/
theorem opp (h : IsFrame a b c) (H : Misses x a b c i d) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k)
    (jl : j ≠ l) (kl : k ≠ l) :
    1 < rat a b c (x (d j)) (col i j) (col i k) * rat a b c (x (d k)) (col i k) (col i j) := by
  have eqs : ∀ {j k l : Fin 4}, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      rat a b c (x (d j)) (col i j) (col i l) * rat a b c (x (d k)) (col i k) (col i l) =
        rat a b c (x (d j)) (col i j) (col i k) + rat a b c (x (d k)) (col i k) (col i j) := by
    intro j k l ij ik il jk jl kl
    have e := H.eq_in h ij ik il jk jl kl
    have := H.abs_pos ij (col i j); have := H.abs_pos ik (col i k)
    unfold rat; field_simp; linarith
  exact (products (H.rat_pos ij _ _) (H.rat_pos ij _ _) (H.rat_pos ik _ _) (H.rat_pos ik _ _) (H.rat_pos il _ _)
    (H.rat_pos il _ _) (eqs ij ik il jk jl kl) (eqs ij il ik jl jk kl.symm) (eqs ik il ij kl jk.symm jl.symm)).1.1

end Misses

theorem endProduct_symm (r : Fin 3) : endProduct x a b c i j d e r = endProduct x a b c j i e d r := by
  unfold endProduct; rw [col_symm j i, mul_comm]

/-! ### The contact table -/

/-- `(q,q)`: a right angle between the end points means `P_s Q_s + P_t Q_t = 1`. -/
theorem contact_qq (h : IsFrame a b c) (H : Misses x a b c i d) (K : Misses x a b c j e) (ij : i ≠ j) (ik : i ≠ k)
    (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    ⟪x (d j), x (e i)⟫_ℝ = 0 ↔ endProduct x a b c i j d e (col i k) + endProduct x a b c i j d e (col i l) = 1 := by
  have n1 := col_ne i k j ik ij jk.symm; have n2 := col_ne i l j il ij jl.symm; have n3 := col_ne i k l ik il kl
  constructor
  · intro o
    exact edge_rat h ij.symm (H.mem j ij) (K.mem i ij.symm) o (col_symm i j) n1 n2 n3 (H.cd_ne ij _)
      (K.cd_ne ij.symm _)
  · intro o
    obtain ⟨ε, h1, hε⟩ := class_abs (H.mem j ij)
    obtain ⟨δ, h2, hδ⟩ := class_abs (K.mem i ij.symm)
    obtain ⟨τ, h3, t1, t2⟩ := sg_rel j i ij.symm
    have u0 := H.abs_pos ij (col i j); have v0 := K.abs_pos ij.symm (col i j)
    have o' : |cd a b c (x (d j)) (col i j)| * |cd a b c (x (e i)) (col i j)| =
        |cd a b c (x (d j)) (col i k)| * |cd a b c (x (e i)) (col i k)| +
        |cd a b c (x (d j)) (col i l)| * |cd a b c (x (e i)) (col i l)| := by
      unfold endProduct rat at o; field_simp at o; linarith
    rw [col_symm j i] at t1 t2
    rw [hε, hε, hε, hδ, hδ, hδ, t1, t2 _ n1, t2 _ n2] at o'
    have e0 := sg_sq j (col i j); have e1 := sg_sq j (col i k); have e2 := sg_sq j (col i l)
    rw [inner_cd h _ _ n1 n2 n3]
    have ne : ε * δ * τ ≠ 0 := by
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> norm_num
    apply mul_left_cancel₀ ne
    linear_combination -o' - ε * δ * τ * cd a b c (x (d j)) (col i j) * cd a b c (x (e i)) (col i j) * e0
      - ε * δ * τ * cd a b c (x (d j)) (col i k) * cd a b c (x (e i)) (col i k) * e1
      - ε * δ * τ * cd a b c (x (d j)) (col i l) * cd a b c (x (e i)) (col i l) * e2

/-- `(q,s)`: the end point of `d` at a right angle with the column `s` of `e`. -/
theorem contact_qs (h : IsFrame a b c) (H : Misses x a b c i d) (K : Misses x a b c j e) (ij : i ≠ j) (ik : i ≠ k)
    (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) (o : ⟪x (d j), x (e l)⟫_ℝ = 0) :
    1 < endProduct x a b c i j d e (col i k) := by
  have s := col_opp i k j l ik ij il jk.symm kl jl
  have E := edge_abs h jl (H.mem j ij) (K.mem l jl) o s (col_ne i j k ij ik jk) (col_ne i l k il ik kl.symm)
    (col_ne i j l ij il jl)
  have O := K.opp h ij.symm jl jk il ik kl.symm
  rw [col_symm j i, ← s] at O
  have p0 := H.abs_pos ij (col i j); have p1 := H.abs_pos ij (col i k); have p2 := H.abs_pos ij (col i l)
  have q0 := K.abs_pos jl (col i j); have q1 := K.abs_pos jl (col i k); have q2 := K.abs_pos jl (col i l)
  have lt : rat a b c (x (e l)) (col i k) (col i j) < rat a b c (x (d j)) (col i j) (col i k) := by
    unfold rat; rw [div_lt_div_iff₀ q1 p0]
    have := mul_pos p2 q2; linarith
  have r0 := K.rat_pos ij.symm (col i j) (col i k)
  unfold endProduct
  have := mul_lt_mul_of_pos_left lt r0
  linarith

/-- `(t,t)`. -/
theorem contact_tt (h : IsFrame a b c) (H : Misses x a b c i d) (K : Misses x a b c j e) (ij : i ≠ j) (ik : i ≠ k)
    (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) (o : ⟪x (d l), x (e k)⟫_ℝ = 0) :
    1 < endProduct x a b c i j d e (col i k) := by
  have s := col_opp i k j l ik ij il jk.symm kl jl
  have t := col_opp i l j k il ij ik jl.symm kl.symm jk
  have E := edge_abs h kl.symm (H.mem l il) (K.mem k jk) o (col_opp i j l k ij il ik jl jk kl.symm)
    (col_ne i k j ik ij jk.symm) (col_ne i l j il ij jl.symm) (col_ne i k l ik il kl)
  have A := H.eq_in h ij il ik jl jk kl.symm
  have B := K.eq_in h ij.symm jk jl ik il kl
  rw [col_symm j i, ← s, ← t] at B
  have p0 := H.abs_pos ij (col i j); have p1 := H.abs_pos ij (col i k); have p2 := H.abs_pos ij (col i l)
  have l0 := H.abs_pos il (col i j); have l1 := H.abs_pos il (col i k); have l2 := H.abs_pos il (col i l)
  have q0 := K.abs_pos ij.symm (col i j); have q1 := K.abs_pos ij.symm (col i k)
  have q2 := K.abs_pos ij.symm (col i l)
  have k0 := K.abs_pos jk (col i j); have k1 := K.abs_pos jk (col i k); have k2 := K.abs_pos jk (col i l)
  have x1 : |cd a b c (x (d l)) (col i j)| / |cd a b c (x (d l)) (col i k)| <
      rat a b c (x (d j)) (col i j) (col i k) := by
    unfold rat; rw [div_lt_div_iff₀ l1 p0]
    have := mul_pos p2 l2; linarith
  have x2 : |cd a b c (x (e k)) (col i j)| / |cd a b c (x (e k)) (col i k)| <
      rat a b c (x (e i)) (col i j) (col i k) := by
    unfold rat; rw [div_lt_div_iff₀ k1 q0]
    have := mul_pos q2 k2; linarith
  have x3 := mul_lt_mul'' x1 x2 (by positivity) (by positivity)
  refine lt_trans ?_ x3
  rw [div_mul_div_comm, one_lt_div (by positivity)]
  have := mul_pos l2 k2; linarith

/-- **The contact table of section 1.**  `d` misses octant `i`, `e` misses octant `j`; `k`, `l` are the two other
octants; `q = col i j`, `s = col i k`, `t = col i l`.  Column `r` of `d` lies in octant `i XOR r`: the columns
`q, s, t` of `d` are `d j, d k, d l`, those of `e` are `e i, e l, e k`. -/
theorem contact_table (h : IsFrame a b c) (H : Misses x a b c i d) (K : Misses x a b c j e) (ij : i ≠ j)
    (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    /- (q,q) -/ (⟪x (d j), x (e i)⟫_ℝ = 0 ↔
      endProduct x a b c i j d e (col i k) + endProduct x a b c i j d e (col i l) = 1) ∧
    /- (q,s), (s,q), (t,t) -/ (⟪x (d j), x (e l)⟫_ℝ = 0 ∨ ⟪x (d k), x (e i)⟫_ℝ = 0 ∨ ⟪x (d l), x (e k)⟫_ℝ = 0 →
      1 < endProduct x a b c i j d e (col i k)) ∧
    /- (q,t), (t,q), (s,s) -/ (⟪x (d j), x (e k)⟫_ℝ = 0 ∨ ⟪x (d l), x (e i)⟫_ℝ = 0 ∨ ⟪x (d k), x (e l)⟫_ℝ = 0 →
      1 < endProduct x a b c i j d e (col i l)) ∧
    /- (s,t), (t,s) -/ ⟪x (d k), x (e k)⟫_ℝ ≠ 0 ∧ ⟪x (d l), x (e l)⟫_ℝ ≠ 0 := by
  have key : ∀ {k l : Fin 4}, i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      (⟪x (d j), x (e l)⟫_ℝ = 0 ∨ ⟪x (d k), x (e i)⟫_ℝ = 0 ∨ ⟪x (d l), x (e k)⟫_ℝ = 0) →
      1 < endProduct x a b c i j d e (col i k) := by
    intro k l ik il jk jl kl o
    rcases o with o | o | o
    · exact contact_qs h H K ij ik il jk jl kl o
    · rw [endProduct_symm, col_opp i k j l ik ij il jk.symm kl jl]
      exact contact_qs h K H ij.symm jl jk il ik kl.symm (by rw [real_inner_comm]; exact o)
    · exact contact_tt h H K ij ik il jk jl kl o
  exact ⟨contact_qq h H K ij ik il jk jl kl, key ik il jk jl kl, key il ik jl jk kl.symm,
    class_not_orth h (H.mem k ik) (K.mem k jk), class_not_orth h (H.mem l il) (K.mem l jl)⟩

/-! ### Short paths -/

/-- One right angle: both products are below one. -/
theorem direct_products (h : IsFrame a b c) (H : Misses x a b c i d) (K : Misses x a b c j e) (ij : i ≠ j)
    (o : ⟪x (d j), x (e i)⟫_ℝ = 0) : ∀ r, r ≠ col i j → endProduct x a b c i j d e r < 1 := by
  intro r hr
  obtain ⟨s, hs, hrs⟩ : ∃ s, s ≠ col i j ∧ r ≠ s := by
    revert r; generalize col i j = q; revert q; decide
  have e := edge_rat h ij.symm (H.mem j ij) (K.mem i ij.symm) o (col_symm i j) hr hs hrs (H.cd_ne ij _)
    (K.cd_ne ij.symm _)
  have := mul_pos (H.rat_pos ij (col i j) s) (K.rat_pos ij.symm (col i j) s)
  unfold endProduct; linarith

/-- The two inner vertices of a path of length three. -/
theorem path_three
    (e3 : (pairGraph x a b c i j).edist (d j) (e i) = 3) :
    ∃ u v, (pairGraph x a b c i j).Adj (d j) u ∧ (pairGraph x a b c i j).Adj u v ∧
      (pairGraph x a b c i j).Adj v (e i) := by
  have hr : (pairGraph x a b c i j).Reachable (d j) (e i) :=
    SimpleGraph.reachable_of_edist_ne_top (by rw [e3]; decide)
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_edist
  exact walk_three w (by rw [e3] at hw; exact_mod_cast hw)

/-- The ratios of a path `d j, u, v, e i`: `u` is selected in column `i` only, `v` in column `j` only, their
coordinate `q` is not zero, and `P·A = A·B = B·Q = 1`. -/
theorem chart (h : IsFrame a b c) (H : Misses x a b c i d) (K : Misses x a b c j e) (ij : i ≠ j) {u v : V}
    (e1 : (pairGraph x a b c i j).Adj (d j) u) (e2 : (pairGraph x a b c i j).Adj u v)
    (e3 : (pairGraph x a b c i j).Adj v (e i)) {s t : Fin 3} (hs : s ≠ col i j) (ht : t ≠ col i j) (st : s ≠ t) :
    (InClass a b c i (x u) ∧ ¬InClass a b c j (x u) ∧ cd a b c (x u) (col i j) ≠ 0) ∧
    (InClass a b c j (x v) ∧ ¬InClass a b c i (x v) ∧ cd a b c (x v) (col i j) ≠ 0) ∧
    let R := fun w r => rat a b c (x w) (col i j) r
    R (d j) s * R u s + R (d j) t * R u t = 1 ∧ R u s * R v s + R u t * R v t = 1 ∧
      R v s * R (e i) s + R v t * R (e i) t = 1 := by
  have ind := fun i => selected_independent (x := x) h i
  have s1 := (switch_adj (ind i) (ind j) e1).resolve_left fun h => H.not_mem ij h.1
  have s2 := (switch_adj (ind i) (ind j) e2).resolve_right fun h => h.2.1 s1.2.2.1
  have u0 := col_coord_ne ij s1.2.2.1 s1.2.2.2
  have v0 := col_coord_ne ij.symm s2.2.2.1 s2.2.2.2
  rw [col_symm j i] at v0
  exact ⟨⟨s1.2.2.1, s1.2.2.2, u0⟩, ⟨s2.2.2.1, s2.2.2.2, v0⟩,
    edge_rat h ij.symm (H.mem j ij) s1.2.2.1 e1.1.2 (col_symm i j) hs ht st (H.cd_ne ij _) u0,
    edge_rat h ij s1.2.2.1 s2.2.2.1 e2.1.2 rfl hs ht st u0 v0,
    edge_rat h ij.symm s2.2.2.1 (K.mem i ij.symm) e3.1.2 (col_symm i j) hs ht st v0 (K.cd_ne ij.symm _)⟩

/-- The distance between the end points is odd, or infinite. -/
theorem pair_odd (h : IsFrame a b c) (H : Misses x a b c i d) (K : Misses x a b c j e) (ij : i ≠ j) :
    (pairGraph x a b c i j).edist (d j) (e i) = ⊤ ∨
      ∃ n : ℕ, (pairGraph x a b c i j).edist (d j) (e i) = ((2 * n + 1 : ℕ) : ℕ∞) := by
  by_cases hr : (pairGraph x a b c i j).Reachable (d j) (e i)
  · right
    obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_edist
    have hs : d j ∈ selected x a b c i ∆ selected x a b c j := Or.inr ⟨H.mem j ij, H.not_mem ij⟩
    have := (walk_odd (selected_independent h i) (selected_independent h j) w).2 hs
    have ho : ¬Even w.length := fun ev => H.not_mem ij ((this.1 ev).2 (K.mem i ij.symm))
    obtain ⟨n, hn⟩ := Nat.not_even_iff_odd.1 ho
    exact ⟨n, by rw [← hw, hn]⟩
  · left; exact SimpleGraph.edist_eq_top_of_not_reachable hr

theorem pair_cases (h : IsFrame a b c) (H : Misses x a b c i d) (K : Misses x a b c j e) (ij : i ≠ j) :
    (pairGraph x a b c i j).edist (d j) (e i) = 1 ∨ (pairGraph x a b c i j).edist (d j) (e i) = 3 ∨
      5 ≤ (pairGraph x a b c i j).edist (d j) (e i) := by
  rcases pair_odd h H K ij with h | ⟨n, h⟩
  · right; right; rw [h]; exact le_top
  · rcases n with _ | _ | n
    · left; rw [h]; rfl
    · right; left; rw [h]; rfl
    · right; right; rw [h]; exact_mod_cast (by omega : 5 ≤ 2 * (n + 1 + 1) + 1)

/-- **Both products above one: the pair is long.** -/
theorem long_of_products (h : IsFrame a b c) (H : Misses x a b c i d) (K : Misses x a b c j e) (ij : i ≠ j)
    (hp : ∀ r, r ≠ col i j → 1 < endProduct x a b c i j d e r) :
    5 ≤ (pairGraph x a b c i j).edist (d j) (e i) := by
  obtain ⟨s, t, hs, ht, st⟩ : ∃ s t, s ≠ col i j ∧ t ≠ col i j ∧ s ≠ t := by
    generalize col i j = q; revert q; decide
  rcases pair_cases h H K ij with e1 | e3 | e5
  · have := direct_products h H K ij (SimpleGraph.edist_eq_one_iff_adj.1 e1).1.2 s hs
    exact absurd (hp s hs) this.not_gt
  · obtain ⟨u, v, a1, a2, a3⟩ := path_three e3
    obtain ⟨-, -, c1, c2, c3⟩ := chart h H K ij a1 a2 a3 hs ht st
    rcases three_edges (rat_nonneg ..) (rat_nonneg ..) (rat_nonneg ..) (rat_nonneg ..) (rat_nonneg ..)
      (rat_nonneg ..) (rat_nonneg ..) (rat_nonneg ..) c1 c2 c3 with h | h
    exacts [absurd (hp s hs) (not_lt.2 h), absurd (hp t ht) (not_lt.2 h)]
  · exact e5

/-- **Shared interiors force long paths**: two bases of interiors that miss different octants and share a ray. -/
theorem shared_long (h : IsFrame a b c) (H : Misses x a b c i d) (K : Misses x a b c j e) (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (sh : SameLine (x (d k)) (x (e k))) :
    5 ≤ (pairGraph x a b c i j).edist (d j) (e i) ∧ ∀ r, r ≠ col i j → 1 < endProduct x a b c i j d e r := by
  obtain ⟨l, il, jl, kl⟩ := exists_fourth i j k
  obtain ⟨r, hr⟩ := sh
  have r0 : r ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hr
    exact (H.off k ik).1 (by rw [hr, inner_zero_left])
  have T := contact_table h H K ij ik il jk jl kl
  have o1 : ⟪x (d k), x (e i)⟫_ℝ = 0 := by
    rw [hr, real_inner_smul_left, K.orth k i jk ij.symm ik.symm, mul_zero]
  have o2 : ⟪x (d j), x (e k)⟫_ℝ = 0 := by
    have := H.orth j k ij ik jk
    rw [hr, real_inner_smul_right] at this
    exact (mul_eq_zero.1 this).resolve_left r0
  have P : ∀ r, r ≠ col i j → 1 < endProduct x a b c i j d e r := by
    intro r hr
    have : r = col i k ∨ r = col i l := by
      have n1 := col_ne i k j ik ij jk.symm; have n2 := col_ne i l j il ij jl.symm
      have n3 := col_ne i k l ik il kl
      clear T; generalize col i j = q at *; generalize col i k = s at *; generalize col i l = t at *
      revert q s t r; decide
    rcases this with rfl | rfl
    exacts [T.2.1 (Or.inr (Or.inl o1)), T.2.2.1 (Or.inl o2)]
  exact ⟨long_of_products h H K ij P, P⟩

/-- **Any other contact excludes a direct pair.** -/
theorem contact_not_direct (h : IsFrame a b c) (H : Misses x a b c i d) (K : Misses x a b c j e) (ij : i ≠ j)
    {m n : Fin 4} (im : i ≠ m) (jn : j ≠ n) (hmn : ¬(m = j ∧ n = i)) (o : ⟪x (d m), x (e n)⟫_ℝ = 0) :
    ⟪x (d j), x (e i)⟫_ℝ ≠ 0 := by
  intro o'
  have D := direct_products h H K ij o'
  by_cases mj : m = j
  · subst mj
    have ni : n ≠ i := fun e => hmn ⟨rfl, e⟩
    obtain ⟨k, ik, jk, nk⟩ := exists_fourth i m n
    exact absurd (contact_qs h H K ij ik ni.symm jk jn nk.symm o) (D _ (col_ne i k m ik ij jk.symm)).not_gt
  · by_cases ni : n = i
    · subst ni
      obtain ⟨l, il, jl, ml⟩ := exists_fourth n j m
      have := (contact_table h H K ij im il (Ne.symm mj) jl ml).2.1 (Or.inr (Or.inl o))
      exact absurd this (D _ (col_ne n m j im ij mj)).not_gt
    · by_cases mn : m = n
      · subst mn; exact class_not_orth h (H.mem m im) (K.mem m jn) o
      · have := contact_tt h H K ij (Ne.symm ni) im jn (Ne.symm mj) (Ne.symm mn) o
        exact absurd this (D _ (col_ne i n j (Ne.symm ni) ij jn.symm)).not_gt

/-! ### Section 2 -/

/-- The inequalities of section 2 for four pairs `P, A, B, Q` in the plane. -/
theorem forced_inequalities {Ps Pt As At Bs Bt Qs Qt : ℝ} (hPs : 0 ≤ Ps) (hPt : 0 ≤ Pt) (hAs : 0 ≤ As) (hAt : 0 ≤ At)
    (hBs : 0 ≤ Bs) (hBt : 0 ≤ Bt) (hQs : 0 ≤ Qs) (hQt : 0 ≤ Qt) (e1 : Ps * As + Pt * At = 1)
    (e2 : As * Bs + At * Bt = 1) (e3 : Bs * Qs + Bt * Qt = 1) (h : 1 < Ps * Qs) :
    Qt ≤ At ∧ Pt ≤ Bt ∧ As < Qs ∧ Bs < Ps ∧ 0 < At ∧ 0 < Bt := by
  have p0 : 0 < Ps := hPs.lt_of_ne (by rintro rfl; linarith)
  have q0 : 0 < Qs := hQs.lt_of_ne (by rintro rfl; linarith)
  have a1 : As < Qs := by
    have := mul_nonneg hPt hAt
    exact lt_of_mul_lt_mul_left (a := Ps) (by linarith) hPs
  have b1 : Bs < Ps := by
    have := mul_nonneg hBt hQt
    exact lt_of_mul_lt_mul_right (a := Qs) (by linarith) hQs
  have ab : As * Bs < 1 := by
    have x1 : As * Ps ≤ 1 := by have := mul_nonneg hPt hAt; linarith
    have x2 := mul_le_mul_of_nonneg_left b1.le hAs
    rcases hAs.eq_or_lt with z | z
    · rw [← z]; norm_num
    · have := mul_lt_mul_of_pos_left b1 z; linarith
  have ab' : 0 < At * Bt := by linarith
  have a0 : 0 < At := hAt.lt_of_ne (by rintro rfl; simp at ab')
  have b0 : 0 < Bt := hBt.lt_of_ne (by rintro rfl; simp at ab')
  refine ⟨le_of_mul_le_mul_left (a := Bt) ?_ b0, le_of_mul_le_mul_left (a := At) ?_ a0, a1, b1, a0, b0⟩
  · have := mul_le_mul_of_nonneg_left a1.le hBs; linarith
  · have := mul_le_mul_of_nonneg_left b1.le hAs; linarith

/-- **Section 2**: `P_s Q_s > 1` and a path `d j, u, v, e i`: the coordinate `t` of `u` and of `v` is not zero, and
the four inequalities hold (`A` belongs to `u`, `B` to `v`). -/
theorem forced_coordinate (h : IsFrame a b c) (H : Misses x a b c i d) (K : Misses x a b c j e) (ij : i ≠ j)
    {s t : Fin 3} (hs : s ≠ col i j) (ht : t ≠ col i j) (st : s ≠ t) (hp : 1 < endProduct x a b c i j d e s)
    {u v : V} (e1 : (pairGraph x a b c i j).Adj (d j) u) (e2 : (pairGraph x a b c i j).Adj u v)
    (e3 : (pairGraph x a b c i j).Adj v (e i)) :
    cd a b c (x u) t ≠ 0 ∧ cd a b c (x v) t ≠ 0 ∧
    let R := fun w r => rat a b c (x w) (col i j) r
    R (e i) t ≤ R u t ∧ R (d j) t ≤ R v t ∧ R u s < R (e i) s ∧ R v s < R (d j) s := by
  obtain ⟨-, -, c1, c2, c3⟩ := chart h H K ij e1 e2 e3 hs ht st
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := forced_inequalities (rat_nonneg ..) (rat_nonneg ..) (rat_nonneg ..)
    (rat_nonneg ..) (rat_nonneg ..) (rat_nonneg ..) (rat_nonneg ..) (rat_nonneg ..) c1 c2 c3 hp
  refine ⟨fun z => ?_, fun z => ?_, r1, r2, r3, r4⟩
  · unfold rat at r5; rw [z] at r5; simp at r5
  · unfold rat at r6; rw [z] at r6; simp at r6

end SharedInteriors
