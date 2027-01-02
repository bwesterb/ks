import FewMarksPair.Abstract

/-! # The counting of 107u, section 3: one exceptional pair -/

open Classical Finset

namespace FewMarksPair

variable {W : Type} [Fintype W] {H : SimpleGraph W} {p : W → ℤ}

/-- The exceptional pair. -/
def Exc (c d x y : W) : Prop := x = c ∧ y = d ∨ x = d ∧ y = c

theorem Exc.symm {c d x y : W} (h : Exc c d x y) : Exc c d y x := by unfold Exc at *; tauto

theorem exc_row (c d x : W) (n : c ≠ d) : ∑ y, (if Exc c d x y then (1 : ℤ) else 0) ≤ (if x = c then (1 : ℤ) else 0) + if x = d then (1 : ℤ) else 0 := by
  have : ∀ y, (if Exc c d x y then (1 : ℤ) else 0) ≤ (if y = d then (if x = c then (1 : ℤ) else 0) else 0) + (if y = c then (if x = d then (1 : ℤ) else 0) else 0) := fun y => by
    unfold Exc; split_ifs <;> first | omega | tauto
  refine (sum_le_sum fun y _ => this y).trans ?_
  rw [sum_add_distrib]; simp

theorem arith_big {o s g px d q : ℤ} (o9 : 9 ≤ o) (h1 : d ≤ 4 - px) (hx : 3 ≤ px) (d0 : 0 ≤ d) (k : 4 * s - 2 * q ≤ (4 * px + 6) + 22 * d + 22 * 1 - 6 * o) (G : 2 * q ≤ g) : 4 * s - g < 12 := by
  rcases (show px = 3 ∨ px = 4 by omega) with e | e <;> subst e <;> omega

theorem arith_u {o l u h s c : ℤ} (o9 : 9 ≤ o) (h0 : 0 ≤ h) (u1 : 1 ≤ u) (l4 : l ≤ 4) (ul : u ≤ l) (l3 : 2 ≤ u → l ≤ 3) (uh : u + h ≤ o) (S : s ≤ l + u - h) (cnt : 2 * (o - 4 - h) * u ≤ c) : 4 * s - c < 12 := by
  have : u = 1 ∨ u = 2 ∨ u = 3 := by by_cases q : 2 ≤ u <;> [have := l3 q; skip] <;> omega
  rcases this with e | e | e
  · subst e; omega
  · have := l3 (by omega); subst e; omega
  · have := l3 (by omega); subst e; omega

theorem arith_three {l s c d h : ℤ} (h0 : 0 ≤ h) (S : s ≤ l - h) (lp : l * (l - 1) - d - 2 ≤ c) (b : d ≤ l + 1) (G : 12 ≤ 4 * s - c) : l = 3 ∧ d = l + 1 ∧ c = 0 ∧ s = 3 := by
  have l3 : l = 3 := by
    by_contra n
    have : 1 ≤ (l - 3) ^ 2 := by have : l - 3 ≠ 0 := fun e => n (by omega)
                                 have := sq_pos_of_ne_zero this; omega
    nlinarith
  subst l3; omega

/-- **Section 3**: if the count reaches its value, then the vertices with `p > 0` are a path of three vertices with `p = 1`, its ends are the exceptional pair, `∑ p = 3`, and the count of free pairs is zero. -/
theorem section_three (o : 9 ≤ Fintype.card W) (h1 : ∀ x, (H.degree x : ℤ) ≤ 4 - p x) (nt : ∀ a b c, H.Adj a b → H.Adj a c → ¬H.Adj b c)
    (sq : ∀ x y a b, x ≠ y → H.Adj x a → H.Adj y a → H.Adj x b → H.Adj y b → a = b) (c d : W) (cd : c ≠ d) (g : W → W → ℤ) (g0 : ∀ x y, 0 ≤ g x y) (gs : ∀ x y, g x y = g y x)
    (h3 : ∀ x y, x ≠ y → ¬H.Adj x y → ¬Exc c d x y → p x + p y ≤ 2 ∧ (p x + p y = 2 → 1 ≤ g x y ∧ ∀ z, H.Adj x z → ¬H.Adj y z)) (G : 12 ≤ 4 * ∑ x, p x - ∑ x, ∑ y, g x y) :
    (∑ x, ∑ y, g x y = 0) ∧ (∑ x, p x = 3) ∧ ∃ m, H.Adj m c ∧ H.Adj m d ∧ p m = 1 ∧ p c = 1 ∧ p d = 1 ∧ ∀ x, x ≠ m → x ≠ c → x ≠ d → p x ≤ 0 := by
  have o' : (9 : ℤ) ≤ Fintype.card W := by exact_mod_cast o
  have cW : ∑ x : W, (1 : ℤ) = Fintype.card W := by simp
  have row1 : ∀ x, ∑ y, (if Exc c d x y then (1 : ℤ) else 0) ≤ 1 := fun x => (exc_row c d x cd).trans (by split_ifs with a b <;> first | omega | exact absurd (a.symm.trans b) cd)
  by_cases A : ∃ x, 3 ≤ p x
  · exfalso
    obtain ⟨x, hx⟩ := A
    have s : ∑ z, (4 * p z - 2 * if z = x then 0 else g x z) ≤ ∑ z, ((if z = x then 4 * p x + 6 else 0) + 22 * (if H.Adj x z then (1 : ℤ) else 0) + 22 * (if Exc c d x z then (1 : ℤ) else 0) - 6 * 1) := sum_le_sum fun z _ => by
      have d' := h1 z; have dx := h1 x; have a0 := g0 x z
      have e0 : (0 : ℤ) ≤ if Exc c d x z then (1 : ℤ) else 0 := by split_ifs <;> omega
      by_cases e : z = x
      · subst e; simp; split_ifs <;> omega
      by_cases a : H.Adj x z
      · simp only [e, a, if_true, if_false]; omega
      by_cases b : Exc c d x z
      · simp only [e, a, b, if_true, if_false]; omega
      · obtain ⟨q1, q2⟩ := h3 x z (Ne.symm e) a b
        simp only [e, a, b, if_false]
        by_cases q : p x + p z = 2
        · have := (q2 q).1; omega
        · omega
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at s
    rw [deg_sum, cW] at s
    simp only [sum_ite_eq', mem_univ, if_true] at s
    have tot : 2 * ∑ z, (if z = x then 0 else g x z) ≤ ∑ x, ∑ y, g x y := by
      have k : ∀ y z, (if y = x then (if z = x then 0 else g x z) else 0) + (if z = x then (if y = x then 0 else g x y) else 0) ≤ g y z := fun y z => by
        have := g0 y z
        split_ifs with a b e <;> first | omega | (subst a; omega) | (rename_i b; subst b; rw [gs]; omega) | (subst_vars; rw [gs]; omega)
      have s := sum_le_sum fun y (_ : y ∈ univ) => sum_le_sum fun z (_ : z ∈ univ) => k y z
      simp only [sum_add_distrib] at s
      rw [sum_comm (f := fun y z => if z = x then (if y = x then 0 else g x y) else 0)] at s
      have e1 : ∀ f : W → ℤ, ∑ y, ∑ z, (if y = x then f z else 0) = ∑ z, f z := fun f => by rw [sum_comm]; simp
      rw [e1] at s
      linarith
    have r := row1 x
    have := arith_big (s := ∑ z, p z) o' (h1 x) hx (by positivity) (by linarith) tot
    omega
  push Not at A
  have le2 : ∀ x, p x ≤ 2 := fun x => by have := A x; omega
  have S := sum_p le2
  set l := ∑ x, if 1 ≤ p x then (1 : ℤ) else 0 with hl
  set u := ∑ x, if p x = 2 then (1 : ℤ) else 0 with hu
  set h := ∑ x, if p x ≤ -1 then (1 : ℤ) else 0 with hh
  have h0 : 0 ≤ h := sum_nonneg fun x _ => by split_ifs <;> omega
  have lc : l = #{x | 1 ≤ p x} := by rw [hl, sum_boole]
  have uc : u = #{x | p x = 2} := by rw [hu, sum_boole]
  have ul : u ≤ l := sum_le_sum fun x _ => by split_ifs <;> omega
  have uh : u + h ≤ Fintype.card W := by rw [hu, hh, ← sum_add_distrib, ← cW]; exact sum_le_sum fun x _ => by split_ifs <;> omega
  by_cases U : ∃ x, p x = 2
  · exfalso
    obtain ⟨x, hx⟩ := U
    have u1 : 1 ≤ u := by rw [hu]; refine le_trans ?_ (single_le_sum (fun y _ => by split_ifs <;> omega) (mem_univ x)); simp [hx]
    have ax : ∀ x, p x = 2 → ∀ y, 1 ≤ p y → y ≠ x → ¬Exc c d x y → H.Adj x y := fun x hx y hy n e => by by_contra k; have := (h3 x y n.symm k e).1; omega
    have cnt := two_zero (H := H) (p := p) g g0 gs (Exc c d) (Fintype.card W - 4 - h)
      (fun x y a b e n k => ((h3 x y n k e).2 (by omega)).1) (fun y hy => by
        have q := h1 y; have r := row1 y
        have : ∑ z : W, ((1 : ℤ) - (if z = y then (1 : ℤ) else 0) - (if H.Adj y z then (1 : ℤ) else 0) - (if p z ≤ -1 then (1 : ℤ) else 0) - (if Exc c d y z then (1 : ℤ) else 0)) ≤
            ∑ z, if y ≠ z ∧ ¬H.Adj y z ∧ p z = 0 ∧ ¬Exc c d y z then (1 : ℤ) else 0 :=
          sum_le_sum fun z _ => by
            by_cases e : z = y
            · subst e; simp [hy]; split_ifs <;> omega
            by_cases a : H.Adj y z
            · simp [e, a]; split_ifs <;> omega
            by_cases b : Exc c d y z
            · simp [e, a, b]; split_ifs <;> omega
            · have := (h3 y z (Ne.symm e) a b).1
              by_cases q : p z = 0 <;> simp [e, a, b, q, Ne.symm e]; omega
        rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, deg_sum, cW, ← hh] at this
        simp only [sum_ite_eq', mem_univ, if_true] at this
        omega)
    rw [← hu] at cnt
    have l4 : l ≤ 4 := by
      have q := h1 x; have r := row1 x
      have : l ≤ ∑ y, ((if y = x then (1 : ℤ) else 0) + (if H.Adj x y then (1 : ℤ) else 0) + (if Exc c d x y then (1 : ℤ) else 0)) := sum_le_sum fun y _ => by
        by_cases a : 1 ≤ p y
        · by_cases b : y = x
          · rw [ite_eq_left a, ite_eq_left b]; split_ifs <;> omega
          by_cases e : Exc c d x y
          · rw [ite_eq_left a, ite_eq_left e]; split_ifs <;> omega
          · rw [ite_eq_left a, ite_eq_left (ax x hx y a b e)]; split_ifs <;> omega
        · rw [ite_eq_right a]; split_ifs <;> omega
      rw [sum_add_distrib, sum_add_distrib, deg_sum] at this
      simp only [sum_ite_eq', mem_univ, if_true] at this
      omega
    have l3 : 2 ≤ u → l ≤ 3 := fun u2 => by
      by_contra n
      have u2' : 1 < #{x | p x = 2} := by omega
      obtain ⟨y, hy, z, hz, yz⟩ := one_lt_card.1 u2'
      replace hy : p y = 2 := (mem_filter.1 hy).2; replace hz : p z = 2 := (mem_filter.1 hz).2
      have lc' : 4 ≤ #{x | 1 ≤ p x} := by omega
      -- a vertex with `p = 2` has a low vertex that is not joined to it
      have ex : ∀ y, p y = 2 → ∃ w, 1 ≤ p w ∧ Exc c d y w := fun y hy => by
        by_contra k
        push Not at k
        have sub : ({x | 1 ≤ p x} : Finset W) ⊆ insert y (H.neighborFinset y) := fun w hw => by
          by_cases e : w = y
          · simp [e]
          · simp [ax y hy w (mem_filter.1 hw).2 e (k w (mem_filter.1 hw).2)]
        have a := (card_le_card sub).trans (card_insert_le _ _)
        have b := h1 y; rw [SimpleGraph.card_neighborFinset_eq_degree] at a; omega
      obtain ⟨w, -, e1⟩ := ex y hy; obtain ⟨v, -, e2⟩ := ex z hz
      have ew : w = z := by unfold Exc at e1 e2; rcases e1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases e2 with ⟨a', b'⟩ | ⟨a', b'⟩ <;> first | exact absurd (a.trans a'.symm) yz | exact b.trans a'.symm
      subst ew
      have two : 1 < #(({x | 1 ≤ p x} : Finset W) \ {y, w}) := by
        have := le_card_sdiff ({y, w} : Finset W) ({x | 1 ≤ p x} : Finset W)
        have : #({y, w} : Finset W) ≤ 2 := card_le_two
        omega
      obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.1 two
      simp only [mem_sdiff, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, not_or] at ha hb
      have nx : ∀ v, v ≠ y → v ≠ w → ¬Exc c d y v ∧ ¬Exc c d w v := fun v n1 n2 => by
        constructor <;> intro k <;> unfold Exc at e1 k <;> rcases e1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases k with ⟨a', b'⟩ | ⟨a', b'⟩ <;> subst_vars <;> first | exact n1 rfl | exact n2 rfl | exact cd rfl | exact yz rfl
      have na := nx a ha.2.1 ha.2.2; have nb := nx b hb.2.1 hb.2.2
      exact ab (sq y w a b yz (ax y hy a ha.1 ha.2.1 na.1) (ax w hz a ha.1 ha.2.2 na.2) (ax y hy b hb.1 hb.2.1 nb.1) (ax w hz b hb.1 hb.2.2 nb.2))
    have := arith_u o' h0 u1 l4 ul l3 uh S cnt
    omega
  push Not at U
  have u0 : u = 0 := sum_eq_zero fun x _ => by simp [U x]
  have le1 : ∀ x, p x ≤ 1 := fun x => by have := A x; have := U x; omega
  have eb : ∑ x, ∑ y, (if Exc c d x y then (1 : ℤ) else 0) ≤ 2 := by
    refine (sum_le_sum fun x _ => exc_row c d x cd).trans ?_
    rw [sum_add_distrib]; simp
  have lp := low_pairs (H := H) (p := p) g g0 (Exc c d) 2 eb (fun x y a b e n k => by have := le1 x; have := le1 y; exact ((h3 x y n k e).2 (by omega)).1)
  rw [← hl] at lp
  -- two low neighbours of a low vertex are the exceptional pair
  have ends : ∀ x y z, 1 ≤ p y → 1 ≤ p z → H.Adj x y → H.Adj x z → y ≠ z → Exc c d y z := fun x y z hy hz a b n => by
    by_contra k
    have := le1 y; have := le1 z
    exact ((h3 y z n (nt x y z a b) k).2 (by omega)).2 x a.symm b.symm
  have d2 : ∀ x, 1 ≤ p x → dl H p x ≤ 1 + if 1 ≤ p c ∧ 1 ≤ p d ∧ H.Adj x c ∧ H.Adj x d then 1 else 0 := fun x hx => by
    rw [dl_eq]
    by_cases k : #{y | 1 ≤ p y ∧ H.Adj x y} ≤ 1
    · split_ifs <;> omega
    push Not at k
    obtain ⟨y, hy, z, hz, yz⟩ := one_lt_card.1 k
    simp only [mem_filter, mem_univ, true_and] at hy hz
    have e := ends x y z hy.1 hz.1 hy.2 hz.2 yz
    have all : 1 ≤ p c ∧ 1 ≤ p d ∧ H.Adj x c ∧ H.Adj x d := by unfold Exc at e; rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    rw [ite_eq_left all]
    have : ({y | 1 ≤ p y ∧ H.Adj x y} : Finset W) ⊆ {c, d} := fun w hw => by
      simp only [mem_filter, mem_univ, true_and] at hw
      by_cases wc : w = c
      · simp [wc]
      · have := ends x c w all.1 hw.1 all.2.2.1 hw.2 (Ne.symm wc)
        unfold Exc at this; simp; tauto
    have := (card_le_card this).trans card_le_two
    omega
  have dsum : ∑ x, (if 1 ≤ p x then dl H p x else 0) ≤ l + ∑ x, if 1 ≤ p x ∧ 1 ≤ p c ∧ 1 ≤ p d ∧ H.Adj x c ∧ H.Adj x d then (1 : ℤ) else 0 := by
    rw [hl, ← sum_add_distrib]; refine sum_le_sum fun x _ => ?_
    by_cases q : 1 ≤ p x
    · have := d2 x q; simpa [q] using this
    · simp [q]
  have one : ∑ x, (if 1 ≤ p x ∧ 1 ≤ p c ∧ 1 ≤ p d ∧ H.Adj x c ∧ H.Adj x d then (1 : ℤ) else 0) ≤ 1 := by
    rw [sum_boole]; exact_mod_cast card_le_one.2 fun a ha b hb => by
      simp only [mem_filter, mem_univ, true_and] at ha hb
      exact sq c d a b cd ha.2.2.2.1.symm ha.2.2.2.2.symm hb.2.2.2.1.symm hb.2.2.2.2.symm
  obtain ⟨r1, r2, r3, r4⟩ := arith_three h0 (by omega) lp (by omega) G
  refine ⟨r3, r4, ?_⟩
  have pos : ∑ x, (if 1 ≤ p x ∧ 1 ≤ p c ∧ 1 ≤ p d ∧ H.Adj x c ∧ H.Adj x d then (1 : ℤ) else 0) ≠ 0 := by omega
  obtain ⟨m, -, hm⟩ := exists_ne_zero_of_sum_ne_zero pos
  have hm : 1 ≤ p m ∧ 1 ≤ p c ∧ 1 ≤ p d ∧ H.Adj m c ∧ H.Adj m d := by by_contra k; simp [k] at hm
  refine ⟨m, hm.2.2.2.1, hm.2.2.2.2, by have := le1 m; omega, by have := le1 c; omega, by have := le1 d; omega, fun x n1 n2 n3 => ?_⟩
  by_contra k
  have sub : ({x, m, c, d} : Finset W) ⊆ ({x | 1 ≤ p x} : Finset W) := fun w hw => by
    simp only [mem_insert, mem_singleton] at hw
    simp only [mem_filter, mem_univ, true_and]
    rcases hw with rfl | rfl | rfl | rfl <;> omega
  have := card_le_card sub
  rw [card_insert_of_notMem (by simp [n1, n2, n3]), card_insert_of_notMem (by simp [hm.2.2.2.1.ne, hm.2.2.2.2.ne]), card_pair cd] at this
  omega

end FewMarksPair
