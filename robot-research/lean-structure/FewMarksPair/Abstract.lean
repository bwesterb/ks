import Mathlib

/-! # The counting of 107u for a graph with a number at each vertex

`p x = 4 - k(x)`.  Nothing here speaks of rays. -/

open Classical Finset

namespace FewMarksPair

variable {W : Type} [Fintype W] {H : SimpleGraph W} {p : W → ℤ}

/-- Joined vertices. -/
theorem deg_sum (x : W) : ∑ y, (if H.Adj x y then (1 : ℤ) else 0) = H.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.sum_boole]; congr 2; ext y; simp

theorem edges_sum (Q : SimpleGraph W) : ∑ x, ∑ y, (if Q.Adj x y then (1 : ℤ) else 0) = 2 * #Q.edgeFinset := by
  simp only [deg_sum]; exact_mod_cast Q.sum_degrees_eq_twice_card_edges

/-- Ordered pairs, not joined, whose numbers add up to two. -/
noncomputable def pairs (H : SimpleGraph W) (p : W → ℤ) : ℤ := ∑ x, ∑ y, if x ≠ y ∧ ¬H.Adj x y ∧ p x + p y = 2 then (1 : ℤ) else 0

/-- What is used in both sections about a vertex with `p = 2`. -/
theorem two_zero (g : W → W → ℤ) (g0 : ∀ x y, 0 ≤ g x y) (gs : ∀ x y, g x y = g y x) (B : W → W → Prop) (n : ℤ)
    (hg : ∀ x y, p x = 2 → p y = 0 → ¬B x y → x ≠ y → ¬H.Adj x y → 1 ≤ g x y) (hn : ∀ x, p x = 2 → n ≤ ∑ y, if x ≠ y ∧ ¬H.Adj x y ∧ p y = 0 ∧ ¬B x y then (1 : ℤ) else 0) :
    2 * n * (∑ x, if p x = 2 then (1 : ℤ) else 0) ≤ ∑ x, ∑ y, g x y := by
  have key : ∀ x y, (if p x = 2 then (if x ≠ y ∧ ¬H.Adj x y ∧ p y = 0 ∧ ¬B x y then (1 : ℤ) else 0) else 0) + (if p y = 2 then (if y ≠ x ∧ ¬H.Adj y x ∧ p x = 0 ∧ ¬B y x then (1 : ℤ) else 0) else 0) ≤ g x y := by
    intro x y
    have a := g0 x y
    have b := hg x y; have c := hg y x; rw [gs y x] at c
    split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> first | omega | (have := b (by tauto) (by tauto) (by tauto) (by tauto) (by tauto); omega) | (have := c (by tauto) (by tauto) (by tauto) (by tauto) (by tauto); omega)
  have s := sum_le_sum fun x (_ : x ∈ univ) => sum_le_sum fun y (_ : y ∈ univ) => key x y
  simp only [sum_add_distrib] at s
  rw [sum_comm (f := fun x y => if p y = 2 then (if y ≠ x ∧ ¬H.Adj y x ∧ p x = 0 ∧ ¬B y x then (1 : ℤ) else 0) else 0)] at s
  have t : n * (∑ x, if p x = 2 then (1 : ℤ) else 0) ≤ ∑ x, ∑ y, (if p x = 2 then (if x ≠ y ∧ ¬H.Adj x y ∧ p y = 0 ∧ ¬B x y then (1 : ℤ) else 0) else 0) := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    by_cases h : p x = 2
    · simpa [h] using hn x h
    · simp [h]
  linarith

/-- `l`, `u`, `h` of the text. -/
theorem sum_p (le : ∀ x, p x ≤ 2) : ∑ x, p x ≤ (∑ x, if 1 ≤ p x then (1 : ℤ) else 0) + (∑ x, if p x = 2 then (1 : ℤ) else 0) - ∑ x, if p x ≤ -1 then (1 : ℤ) else 0 := by
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  have := le x; split_ifs <;> omega

/-- The low neighbours. -/
noncomputable def dl (H : SimpleGraph W) (p : W → ℤ) (x : W) : ℤ := ∑ y, if 1 ≤ p y ∧ H.Adj x y then (1 : ℤ) else 0

theorem low_pairs (g : W → W → ℤ) (g0 : ∀ x y, 0 ≤ g x y) (B : W → W → Prop) (b : ℤ) (hb : ∑ x, ∑ y, (if B x y then (1 : ℤ) else 0) ≤ b)
    (hg : ∀ x y, 1 ≤ p x → 1 ≤ p y → ¬B x y → x ≠ y → ¬H.Adj x y → 1 ≤ g x y) :
    (∑ x, if 1 ≤ p x then (1 : ℤ) else 0) * ((∑ x, if 1 ≤ p x then (1 : ℤ) else 0) - 1) - (∑ x, if 1 ≤ p x then dl H p x else 0) - b ≤ ∑ x, ∑ y, g x y := by
  set l := ∑ x, if 1 ≤ p x then (1 : ℤ) else 0 with hl
  have key : ∀ x, (if 1 ≤ p x then l - 1 - dl H p x else 0) - ∑ y, (if B x y then (1 : ℤ) else 0) ≤ ∑ y, g x y := fun x => by
    have B0 : 0 ≤ ∑ y, (if B x y then (1 : ℤ) else 0) := sum_nonneg fun y _ => by split_ifs <;> omega
    have G0 : 0 ≤ ∑ y, g x y := sum_nonneg fun y _ => g0 x y
    by_cases h : 1 ≤ p x
    · rw [ite_eq_left h]
      have one : ∑ y, (if y = x then (1 : ℤ) else 0) = 1 := by simp
      unfold dl; nth_rw 1 [← one]; rw [hl, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_le_sum fun y _ => ?_
      have a := g0 x y; have c := hg x y h
      by_cases h2 : y = x
      · subst h2; simp [h]; split_ifs <;> omega
      by_cases h1 : 1 ≤ p y <;> by_cases h3 : H.Adj x y <;> by_cases h4 : B x y <;> simp only [h1, h2, h3, h4, if_true, if_false, and_true, and_false, true_and] <;>
        first | omega | (have := c h1 h4 (fun e => h2 e.symm) h3; omega)
    · rw [ite_eq_right h]; omega
  have s := sum_le_sum fun x (_ : x ∈ univ) => key x
  rw [sum_sub_distrib] at s
  have e : ∑ x, (if 1 ≤ p x then l - 1 - dl H p x else 0) = l * (l - 1) - ∑ x, if 1 ≤ p x then dl H p x else 0 := by
    rw [hl, sum_mul, ← sum_sub_distrib]; refine sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  linarith

theorem card_le_one' {s : Finset W} (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → False) : #s ≤ 1 := card_le_one.2 fun a ha b hb => by by_contra n; exact h a ha b hb n

theorem card_le_two' {s : Finset W} (h : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≠ b → a ≠ c → b ≠ c → False) : #s ≤ 2 := by
  by_contra n
  obtain ⟨t, h1, h2⟩ := exists_subset_card_eq (show 3 ≤ #s by omega)
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := card_eq_three.1 h2
  exact h a (h1 (by simp)) b (h1 (by simp)) c (h1 (by simp)) ab ac bc

theorem card_le_three' {s : Finset W} (h : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ d ∈ s, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → False) : #s ≤ 3 := by
  by_contra n
  obtain ⟨t, h1, h2⟩ := exists_subset_card_eq (show 4 ≤ #s by omega)
  obtain ⟨a, b, c, d, ab, ac, ad, bc, bd, cd, rfl⟩ := card_eq_four.1 h2
  exact h a (h1 (by simp)) b (h1 (by simp)) c (h1 (by simp)) d (h1 (by simp)) ab ac ad bc bd cd

theorem dl_eq (x : W) : dl H p x = #{y | 1 ≤ p y ∧ H.Adj x y} := by unfold dl; rw [sum_boole]

theorem arith_two {o l u h s c : ℤ} (o9 : 9 ≤ o) (h0 : 0 ≤ h) (u1 : 1 ≤ u) (u3 : u ≤ 3) (uh : u + h ≤ o) (S : s ≤ l + u - h) (cnt : 2 * (o - 3 - h) * u ≤ c) : 4 * s - c ≤ 4 * l := by
  have : u = 1 ∨ u = 2 ∨ u = 3 := by omega
  rcases this with e | e | e <;> subst e <;> omega

theorem arith_low {l s c d : ℤ} (S : s ≤ l) (lp : l * (l - 1) - d - 0 ≤ c) (b2 : d ≤ 2 * l) : 4 * s - c ≤ 12 := by
  have : 0 ≤ (l - 3) * (l - 4) := by rcases le_or_gt l 3 with q | q <;> nlinarith
  nlinarith

theorem arith_low' {l s c d : ℤ} (S : s ≤ l) (lp : l * (l - 1) - d - 0 ≤ c) (b2 : d ≤ 1 * l) : 4 * s - c ≤ 9 := by nlinarith [sq_nonneg (l - 3)]

/-- **Section 2**, in ordered pairs: `8 o - 2 K - (G - W) ≤ 6`, and `≤ 4` without a triangle (here twice these, the second up to parity). -/
theorem section_two (o : 9 ≤ Fintype.card W) (h1 : ∀ x, (H.degree x : ℤ) ≤ 4 - p x) (K4 : ∀ a b c d, H.Adj a b → H.Adj a c → H.Adj a d → H.Adj b c → H.Adj b d → H.Adj c d → False)
    (h3 : ∀ x y, x ≠ y → ¬H.Adj x y → p x + p y ≤ 2 ∧ (p x + p y = 2 → ∀ z, H.Adj x z → ¬H.Adj y z)) :
    4 * ∑ x, p x - pairs H p ≤ 12 ∧ ((∀ a b c, H.Adj a b → H.Adj a c → ¬H.Adj b c) → 4 * ∑ x, p x - pairs H p ≤ 9) := by
  have g0 : ∀ x y, (0 : ℤ) ≤ if x ≠ y ∧ ¬H.Adj x y ∧ p x + p y = 2 then (1 : ℤ) else 0 := fun x y => by split_ifs <;> omega
  have P0 : 0 ≤ pairs H p := sum_nonneg fun x _ => sum_nonneg fun y _ => g0 x y
  have o' : (9 : ℤ) ≤ Fintype.card W := by exact_mod_cast o
  have cW : ∑ x : W, (1 : ℤ) = Fintype.card W := by simp
  by_cases A : ∃ x, 3 ≤ p x
  · obtain ⟨x, hx⟩ := A
    have d := h1 x
    have s : ∑ z, p z ≤ ∑ z, ((if z = x then (5 : ℤ) else 0) + 5 * (if H.Adj x z then (1 : ℤ) else 0) - 1) := sum_le_sum fun z _ => by
      have d' := h1 z
      by_cases e : z = x
      · subst e; simp; omega
      by_cases a : H.Adj x z
      · simp [e, a]; omega
      · have := (h3 x z (Ne.symm e) a).1; simp [e, a]; omega
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, deg_sum, cW] at s
    simp only [sum_ite_eq', mem_univ, if_true] at s
    constructor
    · omega
    · intro _; omega
  push Not at A
  have le2 : ∀ x, p x ≤ 2 := fun x => by have := A x; omega
  have S := sum_p le2
  set l := ∑ x, if 1 ≤ p x then (1 : ℤ) else 0 with hl
  set u := ∑ x, if p x = 2 then (1 : ℤ) else 0 with hu
  set h := ∑ x, if p x ≤ -1 then (1 : ℤ) else 0 with hh
  have h0 : 0 ≤ h := sum_nonneg fun x _ => by split_ifs <;> omega
  have lc : l = #{x | 1 ≤ p x} := by rw [hl, sum_boole]
  have ul : u ≤ l := sum_le_sum fun x _ => by split_ifs <;> omega
  have uh : u + h ≤ Fintype.card W := by rw [hu, hh, ← sum_add_distrib, ← cW]; exact sum_le_sum fun x _ => by split_ifs <;> omega
  by_cases U : ∃ x, p x = 2
  · obtain ⟨x, hx⟩ := U
    have u1 : 1 ≤ u := by rw [hu]; refine le_trans ?_ (single_le_sum (fun y _ => by split_ifs <;> omega) (mem_univ x)); simp [hx]
    have ax : ∀ y, 1 ≤ p y → y ≠ x → H.Adj x y := fun y hy n => by by_contra c; have := (h3 x y n.symm c).1; omega
    have cl : ∀ y z, 1 ≤ p y → 1 ≤ p z → y ≠ z → H.Adj y z := fun y z hy hz n => by
      by_cases e : y = x
      · subst e; exact ax z hz n.symm
      by_cases e' : z = x
      · subst e'; exact (ax y hy n).symm
      by_contra c
      obtain ⟨q1, q2⟩ := h3 y z n c
      exact q2 (by omega) x (ax y hy e).symm (ax z hz e').symm
    have cnt := two_zero (H := H) (p := p) (fun x y => if x ≠ y ∧ ¬H.Adj x y ∧ p x + p y = 2 then (1 : ℤ) else 0) g0
      (fun x y => by simp only [ne_comm, H.adj_comm, add_comm]) (fun _ _ => False) (Fintype.card W - 3 - h)
      (fun x y a b _ n c => by rw [ite_eq_left ⟨n, c, by omega⟩]) (fun y hy => by
        have d := h1 y
        have : ∑ z : W, ((1 : ℤ) - (if z = y then (1 : ℤ) else 0) - (if H.Adj y z then (1 : ℤ) else 0) - (if p z ≤ -1 then (1 : ℤ) else 0)) ≤ ∑ z, if y ≠ z ∧ ¬H.Adj y z ∧ p z = 0 ∧ ¬False then (1 : ℤ) else 0 :=
          sum_le_sum fun z _ => by
            by_cases e : z = y
            · subst e; simp [hy]
            by_cases a : H.Adj y z
            · simp [e, a, a.ne]; split_ifs <;> omega
            · have := (h3 y z (Ne.symm e) a).1
              by_cases q : p z = 0 <;> simp [e, a, q, Ne.symm e]; omega
        rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, deg_sum, cW, ← hh] at this
        simp only [sum_ite_eq', mem_univ, if_true] at this
        refine le_trans (b := _) ?_ (this.trans (le_of_eq (sum_congr rfl fun _ _ => by congr)))
        omega)
    rw [← hu] at cnt
    change _ ≤ pairs H p at cnt
    have low : ∀ v ∈ ({x | 1 ≤ p x} : Finset W), 1 ≤ p v := fun v hv => (mem_filter.1 hv).2
    have l3 : l ≤ 3 := by
      rw [lc]; exact_mod_cast card_le_three' fun a ha b hb c hc d hd ab ac ad bc bd cd =>
        K4 a b c d (cl _ _ (low a ha) (low b hb) ab) (cl _ _ (low a ha) (low c hc) ac) (cl _ _ (low a ha) (low d hd) ad) (cl _ _ (low b hb) (low c hc) bc) (cl _ _ (low b hb) (low d hd) bd) (cl _ _ (low c hc) (low d hd) cd)
    have main : 4 * ∑ x, p x - pairs H p ≤ 4 * l := arith_two o' h0 u1 (ul.trans l3) uh S cnt
    refine ⟨by omega, fun nt => ?_⟩
    have l2 : l ≤ 2 := by
      rw [lc]; exact_mod_cast card_le_two' fun a ha b hb c hc ab ac bc =>
        nt a b c (cl _ _ (low a ha) (low b hb) ab) (cl _ _ (low a ha) (low c hc) ac) (cl _ _ (low b hb) (low c hc) bc)
    omega
  push Not at U
  have u0 : u = 0 := sum_eq_zero fun x _ => by simp [U x]
  have le1 : ∀ x, p x ≤ 1 := fun x => by have := A x; have := U x; omega
  have lp := low_pairs (H := H) (p := p) (fun x y => if x ≠ y ∧ ¬H.Adj x y ∧ p x + p y = 2 then (1 : ℤ) else 0) g0 (fun _ _ => False) 0 (by simp)
    (fun x y a b _ n c => by have := le1 x; have := le1 y; rw [ite_eq_left ⟨n, c, by omega⟩])
  change _ ≤ pairs H p at lp
  rw [← hl] at lp
  -- two low neighbours of a low vertex are joined
  have adj : ∀ x y z, 1 ≤ p x → 1 ≤ p y → 1 ≤ p z → H.Adj x y → H.Adj x z → y ≠ z → H.Adj y z := fun x y z hx hy hz a b n => by
    by_contra c
    have := le1 y; have := le1 z
    exact (h3 y z n c).2 (by omega) x a.symm b.symm
  have bound : ∀ m : ℕ, (∀ x, 1 ≤ p x → #{y | 1 ≤ p y ∧ H.Adj x y} ≤ m) → ∑ x, (if 1 ≤ p x then dl H p x else 0) ≤ m * l := fun m hm => by
    rw [hl, mul_sum]; refine sum_le_sum fun x _ => ?_
    split_ifs with q
    · rw [dl_eq]; have := hm x q; push_cast; omega
    · simp
  have low : ∀ x, ∀ v ∈ ({y | 1 ≤ p y ∧ H.Adj x y} : Finset W), 1 ≤ p v ∧ H.Adj x v := fun x v hv => (mem_filter.1 hv).2
  have b2 := bound 2 fun x hx => card_le_two' fun a ha b hb c hc ab ac bc =>
    K4 x a b c (low x a ha).2 (low x b hb).2 (low x c hc).2 (adj x a b hx (low x a ha).1 (low x b hb).1 (low x a ha).2 (low x b hb).2 ab)
      (adj x a c hx (low x a ha).1 (low x c hc).1 (low x a ha).2 (low x c hc).2 ac) (adj x b c hx (low x b hb).1 (low x c hc).1 (low x b hb).2 (low x c hc).2 bc)
  push_cast at b2
  have S' : ∑ x, p x ≤ l := by omega
  refine ⟨arith_low S' lp b2, fun nt => ?_⟩
  have b1 := bound 1 fun x hx => card_le_one' fun a ha b hb ab =>
    nt x a b (low x a ha).2 (low x b hb).2 (adj x a b hx (low x a ha).1 (low x b hb).1 (low x a ha).2 (low x b hb).2 ab)
  push_cast at b1
  exact arith_low' S' lp b1

end FewMarksPair
