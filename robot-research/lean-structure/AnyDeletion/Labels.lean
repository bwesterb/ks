import AnyDeletion.Statement

/-!
# Four rays with one common label (064k sections 3 and 4)

`S` any set of nonzero vectors on different lines, no two at a right angle; `L` contains their squared cosines; the label of a triangle is the class of its signed product modulo `L`.
If the four triangles of `a, b, c, d` have the same nonzero label, either all triangles of `S` have it, or no fifth ray is needed any more to know the figure: `a, b, c, d` are two pairs
(`TwoPairs`).  The proof is shorter than in the text: it does not use the list of all six rays.
-/

open scoped InnerProductSpace
open TriangleRules LinearRelations CosineField SignField

namespace AnyDeletion

variable {V : Type} {x : V → E} {S : Set V} {L : Subfield ℝ}

/-- **Two full pairs** `i, j` and `k, l`: the four cross products have the same square `H`, the products inside the pairs have the same square `1 - 4H`, and the signs are as for the vectors
`(0,1,r), (0,1,-r), (r,0,1), (-r,0,1)`. -/
structure TwoPairs (x : V → E) (i j k l : V) : Prop where
  il : g x i l ^ 2 = g x i k ^ 2
  jk : g x j k ^ 2 = g x i k ^ 2
  jl : g x j l ^ 2 = g x i k ^ 2
  kl : g x k l ^ 2 = g x i j ^ 2
  one : t x i j k = t x i j l
  two : t x i k l = t x j k l
  opp : t x i j k = -t x i k l
  size : g x i j ^ 2 = 1 - 4 * g x i k ^ 2

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
/-- The set of the pairs with another label is a cut. -/
theorem cut : ∀ ab ac ad bc bd cd : Bool, (ab && (ac == bc)) || (ac && (ab == bc)) || (bc && (ab == ac)) → (ab && (ad == bd)) || (ad && (ab == bd)) || (bd && (ab == ad)) →
    (ac && (ad == cd)) || (ad && (ac == cd)) || (cd && (ac == ad)) → (bc && (bd == cd)) || (bd && (bc == cd)) || (cd && (bc == bd)) →
    (ab ∧ ac ∧ ad ∧ bc ∧ bd ∧ cd) ∨ (bc ∧ bd ∧ cd ∧ !ab) ∨ (ac ∧ ad ∧ cd ∧ !ab) ∨ (ab ∧ ad ∧ bd ∧ !ac) ∨ (ab ∧ ac ∧ bc ∧ !ad) ∨ (ab ∧ cd ∧ !ac) ∨ (ac ∧ bd ∧ !ab) ∨ (ad ∧ bc ∧ !ab) := by decide

variable (h : Selection x S) (hL : partField x S ≤ L) (nz : ¬ZeroLabel L x S)

include h hL nz in
theorem lab_ne {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : lab L x a b c ≠ 1 := fun k =>
  nz ⟨a, ha, b, hb, c, hc, ab, ac, bc, by rw [tri_eq]; exact (h.lab_one hL ha hb hc).1 k⟩

include h hL nz in
/-- One ray against three: impossible. -/
theorem three_one {X : Cls L} {i j k l e : V} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hl : l ∈ S) (he : e ∈ S) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (ie : i ≠ e) (je : j ≠ e) (ke : k ≠ e) (le : l ≠ e) (ijk : lab L x i j k = X) (ijl : lab L x i j l = X) (ikl : lab L x i k l = X) (jkl : lab L x j k l = X)
    (jke : lab L x j k e = X) (jle : lab L x j l e = X) (kle : lab L x k l e = X) (ije : lab L x i j e ≠ X) (ike : lab L x i k e ≠ X) : False := by
  have ne := fun {a b c} ha hb hc ab ac bc => lab_ne h hL nz (a := a) (b := b) (c := c) ha hb hc ab ac bc
  have e1 : lab L x j k i = X := by rw [← lab_rot]; exact ijk
  have e2 : lab L x j l i = X := by rw [← lab_rot]; exact ijl
  have e3 : lab L x k l i = X := by rw [← lab_rot]; exact ikl
  have f1 : lab L x j i e ≠ X := by rw [← lab_flip]; exact ije
  have f2 : lab L x k i e ≠ X := by rw [← lab_flip]; exact ike
  have a1 := (h.lab_two hL hj hk hi he jk ij.symm je ik.symm ke ie (e1.trans jke.symm) (by rw [e1]; exact f1.symm) (ne hj hk hi jk ij.symm ik.symm) (ne hj hi he ij.symm je ie)).1
  have a2 := (h.lab_two hL hj hl hi he jl ij.symm je il.symm le ie (e2.trans jle.symm) (by rw [e2]; exact f1.symm) (ne hj hl hi jl ij.symm il.symm) (ne hj hi he ij.symm je ie)).1
  have a3 := (h.lab_two hL hk hl hi he kl ik.symm ke il.symm le ie (e3.trans kle.symm) (by rw [e3]; exact f2.symm) (ne hk hl hi kl ik.symm il.symm) (ne hk hi he ik.symm ke ie)).1
  have s1 := h.lab_sum hL hj hk hl he jk jl je kl ke le (jkl.trans jke.symm) (jkl.trans jle.symm) (ne hj hk hl jk jl kl)
  have s2 := h.lab_sum hL hj hk hl hi jk jl ij.symm kl ik.symm il.symm (jkl.trans e1.symm) (jkl.trans e2.symm) (ne hj hk hl jk jl kl)
  exact h.t_ne hj hk hl (by linarith)

include h hL nz in
/-- Two against two: two full pairs. -/
theorem two_two {X : Cls L} {i j k l e : V} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hl : l ∈ S) (he : e ∈ S) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (ie : i ≠ e) (je : j ≠ e) (ke : k ≠ e) (le : l ≠ e) (ijk : lab L x i j k = X) (ijl : lab L x i j l = X) (ikl : lab L x i k l = X) (jkl : lab L x j k l = X)
    (ije : lab L x i j e = X) (kle : lab L x k l e = X) (ike : lab L x i k e ≠ X) : TwoPairs x i j k l := by
  have ne := fun {a b c} ha hb hc ab ac bc => lab_ne h hL nz (a := a) (b := b) (c := c) ha hb hc ab ac bc
  have jke : lab L x j k e ≠ X := by
    rcases h.lab_pairs hL hi hj hk he ij ik ie jk je ke with ⟨-, k2⟩ | ⟨k1, -⟩ | ⟨-, k2⟩
    exacts [k2 ▸ ike, absurd (k1.symm.trans ijk) ike, absurd (k2.symm.trans ije) ike]
  have ile : lab L x i l e ≠ X := by
    rcases h.lab_pairs hL hi hk hl he ik il ie kl ke le with ⟨k1, -⟩ | ⟨-, k2⟩ | ⟨-, k2⟩
    exacts [absurd (k1.symm.trans ikl) ike, absurd (k2.trans kle) ike, k2 ▸ ike]
  have e3 : lab L x k l i = X := by rw [← lab_rot]; exact ikl
  have e4 : lab L x k l j = X := by rw [← lab_rot]; exact jkl
  obtain ⟨a1, -, q1, q2, q3⟩ := h.lab_two hL hi hj hk he ij ik ie jk je ke (ijk.trans ije.symm) (by rw [ijk]; exact ike.symm) (ne hi hj hk ij ik jk) (ne hi hk he ik ie ke)
  obtain ⟨a2, -, r1, r2, r3⟩ := h.lab_two hL hi hj hl he ij il ie jl je le (ijl.trans ije.symm) (by rw [ijl]; exact ile.symm) (ne hi hj hl ij il jl) (ne hi hl he il ie le)
  have a3 := (h.lab_two hL hk hl hi he kl ik.symm ke il.symm le ie (e3.trans kle.symm) (by rw [e3, ← lab_flip]; exact ike.symm) (ne hk hl hi kl ik.symm il.symm) (ne hk hi he ik.symm ke ie)).1
  have a4 := (h.lab_two hL hk hl hj he kl jk.symm ke jl.symm le je (e4.trans kle.symm) (by rw [e4, ← lab_flip]; exact jke.symm) (ne hk hl hj kl jk.symm jl.symm) (ne hk hj he jk.symm ke je)).1
  have s := h.lab_sum hL hi hj hk hl ij ik il jk jl kl (ijk.trans ijl.symm) (ijk.trans ikl.symm) (ne hi hj hk ij ik jk)
  have o1 : t x i j k = t x i j l := by rw [a1, a2]
  have o2 : t x i k l = t x j k l := by rw [t_rot i k l, t_rot j k l, a3, a4]
  have o3 : t x i j k = -t x i k l := by linarith
  have hil : g x i l ^ 2 = g x i k ^ 2 := by rw [← r1, q1]
  have hjl : g x j l ^ 2 = g x i k ^ 2 := by rw [r2, hil]
  have G := (h.four hL hi hj hk hl ij ik il jk jl kl)
  have gr := G.gram
  have ga := G.a0; have gb := G.b0; have gc := G.c0; have gd := G.d0; have ge := G.e0; have gf := G.f0
  have a1' := G.a1
  have H0 : g x i k ^ 2 ≠ 0 := pow_ne_zero 2 gb
  rw [t, t, g_comm k i, g_comm l i] at o1
  rw [t, t, g_comm l i, g_comm l j] at o2
  have o3' := o3
  rw [t, t, g_comm k i, g_comm l i] at o3
  set a := g x i j
  set b := g x i k
  set c := g x i l
  set d := g x j k
  set e' := g x j l
  set f := g x k l
  have m1 : d * b = e' * c := mul_left_cancel₀ ga (by linear_combination o1)
  have m2 : b * c = d * e' := mul_right_cancel₀ gf (by linear_combination o2)
  have m3 : a * d = -(c * f) := mul_right_cancel₀ gb (by linear_combination o3)
  have kl' : f ^ 2 = a ^ 2 := by
    refine mul_left_cancel₀ H0 ?_
    have : (a * d) ^ 2 = (c * f) ^ 2 := by rw [m3]; ring
    rw [mul_pow, mul_pow, q2, hil] at this
    linear_combination -this
  refine ⟨hil, q2, hjl, kl', by rw [a1, a2], by rw [t_rot i k l, t_rot j k l, a3, a4], o3', ?_⟩
  -- the Gram determinant is `(1 - a²)(1 - a² - 4b²)`
  have n1 : a * c * d * f = -(b ^ 2 * a ^ 2) := by
    rw [show a * c * d * f = (a * d) * (c * f) by ring, m3, ← hil, ← kl']; ring
  have n2 : b * c * d * e' = b ^ 2 * b ^ 2 := by
    rw [show b * c * d * e' = (d * b) * (e' * c) by ring, ← m1]; rw [show d * b * (d * b) = d ^ 2 * b ^ 2 by ring, q2]
  have n3 : a * b * e' * f = -(b ^ 2 * a ^ 2) := by
    refine mul_left_cancel₀ (mul_ne_zero gc gd) ?_
    rw [show c * d * (a * b * e' * f) = (a * c * d * f) * (b * e') by ring, n1]
    have : b * e' = c * d := by
      refine mul_left_cancel₀ (mul_ne_zero gb gd) ?_
      rw [show b * d * (b * e') = b ^ 2 * (d * e') by ring, ← m2, show b * d * (c * d) = d ^ 2 * (b * c) by ring, q2]
    rw [this]; ring
  have s' : a * b * d + a * c * e' + b * c * f + d * e' * f = 0 := by linear_combination (-a) * m1 + (-f) * m2 + 2 * b * m3 + 0 * o1
  have : (1 - a ^ 2) * (1 - a ^ 2 - 4 * b ^ 2) = 0 := by
    have k := gr
    rw [s', n1, n2, n3, hil, q2, hjl, kl'] at k
    linear_combination k
  rcases mul_eq_zero.1 this with k | k <;> linarith

include h hL in
/-- If every triangle has the label of `a, b, c`, one root is enough. -/
theorem oneRoot_of_same {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (all : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → lab L x p q r = lab L x a b c) :
    OneRoot L (signField L x S) := by
  have T2 := t_mem hL ha hb hc
  have T0 := h.t_ne ha hb hc
  refine oneRoot_between (s := t x a b c) T2 le_signField (Subfield.closure_le.2 ?_)
  rintro r (hr | ⟨p, hp, q, hq, r, hr, rfl⟩)
  · exact le_adjoinTwo _ _ _ hr
  · rw [tri_eq]
    by_cases m : t x p q r ∈ L
    · exact le_adjoinTwo _ _ _ m
    obtain ⟨pq, pr, qr⟩ := h.distinct hL hp hq hr m
    have k := (h.lab_eq hL hp hq hr ha hb hc).1 (all p hp q hq r hr pq pr qr)
    rw [show t x p q r = t x p q r * t x a b c / t x a b c ^ 2 * t x a b c by field_simp]
    exact Subfield.mul_mem _ (le_adjoinTwo _ _ _ (L.div_mem k T2)) left_mem

include h hL nz in
/-- **Four rays with one common label**: one square root suffices for `S`, or the four rays are two full pairs. -/
theorem same_label {a b c d : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (e1 : lab L x a b d = lab L x a b c) (e2 : lab L x a c d = lab L x a b c) (e3 : lab L x b c d = lab L x a b c) :
    OneRoot L (signField L x S) ∨ TwoPairs x a b c d ∨ TwoPairs x a c b d ∨ TwoPairs x a d b c := by
  classical
  obtain ⟨X, hX⟩ : ∃ X, X = lab L x a b c := ⟨_, rfl⟩
  rw [← hX] at e1 e2 e3
  have e0 := hX.symm
  by_cases tp : TwoPairs x a b c d ∨ TwoPairs x a c b d ∨ TwoPairs x a d b c
  · exact Or.inr tp
  left
  have pr := fun {i j k e} hi hj hk he ij ik ie jk je ke => h.lab_pairs hL (a := i) (b := j) (c := k) (d := e) hi hj hk he ij ik ie jk je ke
  have r3 : ∀ {p q r : V}, lab L x p q r = X → lab L x q p r = X ∧ lab L x p r q = X ∧ lab L x q r p = X ∧ lab L x r p q = X ∧ lab L x r q p = X := fun {p q r} k => by
    have k1 : lab L x q p r = X := by rw [← lab_flip]; exact k
    have k2 : lab L x p r q = X := by rw [← lab_right]; exact k
    exact ⟨k1, k2, by rw [← lab_rot]; exact k, by rw [lab_rot]; exact k, by rw [lab_rot]; exact k1⟩
  -- with a fifth ray all triangles have the label `X`
  have five : ∀ e ∈ S, a ≠ e → b ≠ e → c ≠ e → d ≠ e → lab L x a b e = X ∧ lab L x a c e = X ∧ lab L x a d e = X ∧ lab L x b c e = X ∧ lab L x b d e = X ∧ lab L x c d e = X := by
    intro e he ae be ce de
    have par : ∀ {i j k}, i ∈ S → j ∈ S → k ∈ S → i ≠ j → i ≠ k → j ≠ k → i ≠ e → j ≠ e → k ≠ e → lab L x i j k = X →
        ((decide (lab L x i j e = X) && (decide (lab L x i k e = X) == decide (lab L x j k e = X))) || (decide (lab L x i k e = X) && (decide (lab L x i j e = X) == decide (lab L x j k e = X))) ||
          (decide (lab L x j k e = X) && (decide (lab L x i j e = X) == decide (lab L x i k e = X)))) = true := fun {i j k} hi hj hk ij ik jk ie je ke m => by
      rcases pr hi hj hk he ij ik ie jk je ke with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rw [m] at k1 <;> simp [← k1, k2]
    have key := cut _ _ _ _ _ _ (par ha hb hc ab ac bc ae be ce e0) (par ha hb hd ab ad bd ae be de e1) (par ha hc hd ac ad cd ae ce de e2) (par hb hc hd bc bd cd be ce de e3)
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at key
    have third : ∀ {i j k}, i ∈ S → j ∈ S → k ∈ S → i ≠ j → i ≠ k → j ≠ k → i ≠ e → j ≠ e → k ≠ e → lab L x i j k = X → lab L x j k e = X → lab L x i j e ≠ X → lab L x i k e ≠ X :=
      fun {i j k} hi hj hk ij ik jk ie je ke m m' n => by
        rcases pr hi hj hk he ij ik ie jk je ke with ⟨k1, -⟩ | ⟨-, k2⟩ | ⟨-, k2⟩
        exacts [absurd (k1.symm.trans m) n, absurd (k2.trans m') n, k2 ▸ n]
    have s0 := r3 e0; have s1 := r3 e1; have s2 := r3 e2; have s3 := r3 e3
    rcases key with k | ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
    · exact k
    · exact (three_one h hL nz ha hb hc hd he ab ac ad bc bd cd ae be ce de e0 e1 e2 e3 k1 k2 k3 k4 (third ha hb hc ab ac bc ae be ce e0 k1 k4)).elim
    · have k4' : lab L x b a e ≠ X := by rw [← lab_flip]; exact k4
      exact (three_one h hL nz hb ha hc hd he ab.symm bc bd ac ad cd be ae ce de s0.1 s1.1 e3 e2 k1 k2 k3 k4' (third hb ha hc ab.symm bc ac be ae ce s0.1 k1 k4')).elim
    · have k4' : lab L x c a e ≠ X := by rw [← lab_flip]; exact k4
      exact (three_one h hL nz hc ha hb hd he ac.symm bc.symm cd ab ad bd ce ae be de s0.2.2.2.1 s2.1 s3.1 e1 k1 k2 k3 k4'
        (third hc ha hb ac.symm bc.symm ab ce ae be s0.2.2.2.1 k1 k4')).elim
    · have k4' : lab L x d a e ≠ X := by rw [← lab_flip]; exact k4
      exact (three_one h hL nz hd ha hb hc he ad.symm bd.symm cd.symm ab ac bc de ae be ce s1.2.2.2.1 s2.2.2.2.1 s3.2.2.2.1 e0 k1 k2 k3 k4'
        (third hd ha hb ad.symm bd.symm ab de ae be s1.2.2.2.1 k1 k4')).elim
    · exact absurd (Or.inl (two_two h hL nz ha hb hc hd he ab ac ad bc bd cd ae be ce de e0 e1 e2 e3 k1 k2 k3)) tp
    · exact absurd (Or.inr (Or.inl (two_two h hL nz ha hc hb hd he ac ab ad bc.symm cd bd ae ce be de s0.2.1 e2 e1 s3.1 k1 k2 k3))) tp
    · exact absurd (Or.inr (Or.inr (two_two h hL nz ha hd hb hc he ad ab ac bd.symm cd.symm bc ae de be ce s1.2.1 s2.2.1 e0 s3.2.2.2.1 k1 k2 k3))) tp
  -- the triangles at `a`
  have at_a : ∀ p ∈ S, ∀ q ∈ S, a ≠ p → a ≠ q → p ≠ q → lab L x a p q = X := by
    intro p hp q hq ap aq pq
    by_cases old : (p = b ∨ p = c ∨ p = d) ∧ (q = b ∨ q = c ∨ q = d)
    · obtain ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ := old <;> first | exact absurd rfl pq | assumption | (rw [lab_right]; assumption)
    by_cases o1 : p = b ∨ p = c ∨ p = d
    · have : b ≠ q ∧ c ≠ q ∧ d ≠ q := ⟨fun k => old ⟨o1, Or.inl k.symm⟩, fun k => old ⟨o1, Or.inr (Or.inl k.symm)⟩, fun k => old ⟨o1, Or.inr (Or.inr k.symm)⟩⟩
      have f := five q hq aq this.1 this.2.1 this.2.2
      rcases o1 with rfl | rfl | rfl
      exacts [f.1, f.2.1, f.2.2.1]
    by_cases o2 : q = b ∨ q = c ∨ q = d
    · have f := five p hp ap (fun k => o1 (Or.inl k.symm)) (fun k => o1 (Or.inr (Or.inl k.symm))) (fun k => o1 (Or.inr (Or.inr k.symm)))
      rw [lab_right]
      rcases o2 with rfl | rfl | rfl
      exacts [f.1, f.2.1, f.2.2.1]
    push Not at o1 o2
    have f := five p hp ap o1.1.symm o1.2.1.symm o1.2.2.symm
    have f' := five q hq aq o2.1.symm o2.2.1.symm o2.2.2.symm
    have ne := fun {a b c} ha hb hc ab ac bc => lab_ne h hL nz (a := a) (b := b) (c := c) ha hb hc ab ac bc
    by_contra n
    have nb : lab L x b p q ≠ X := by
      rcases pr ha hb hp hq ab ap aq o1.1.symm o2.1.symm pq with ⟨-, k2⟩ | ⟨k1, -⟩ | ⟨-, k2⟩
      exacts [k2 ▸ n, absurd (k1.symm.trans f.1) n, absurd (k2.symm.trans f'.1) n]
    have a1 := (h.lab_two hL ha hb hp hq ab ap aq o1.1.symm o2.1.symm pq (f.1.trans f'.1.symm) (by rw [f.1]; exact Ne.symm n) (ne ha hb hp ab ap o1.1.symm) (ne ha hp hq ap aq pq)).1
    have a2 := (h.lab_two hL ha hc hp hq ac ap aq o1.2.1.symm o2.2.1.symm pq (f.2.1.trans f'.2.1.symm) (by rw [f.2.1]; exact Ne.symm n) (ne ha hc hp ac ap o1.2.1.symm) (ne ha hp hq ap aq pq)).1
    have a3 := (h.lab_two hL hb hc hp hq bc o1.1.symm o2.1.symm o1.2.1.symm o2.2.1.symm pq (f.2.2.2.1.trans f'.2.2.2.1.symm) (by rw [f.2.2.2.1]; exact nb.symm)
      (ne hb hc hp bc o1.1.symm o1.2.1.symm) (ne hb hp hq o1.1.symm o2.1.symm pq)).1
    have s1 := h.lab_sum hL ha hb hc hp ab ac ap bc o1.1.symm o1.2.1.symm (e0.trans f.1.symm) (e0.trans f.2.1.symm) (ne ha hb hc ab ac bc)
    have s2 := h.lab_sum hL ha hb hc hq ab ac aq bc o2.1.symm o2.2.1.symm (e0.trans f'.1.symm) (e0.trans f'.2.1.symm) (ne ha hb hc ab ac bc)
    exact h.t_ne ha hb hc (by linarith)
  refine oneRoot_of_same h hL ha hb hc fun p hp q hq r hr pq pr' qr => ?_
  rw [← hX]
  by_cases k1 : a = p
  · subst k1; exact at_a q hq r hr pq pr' qr
  by_cases k2 : a = q
  · subst k2; exact (r3 (at_a p hp r hr k1 qr pr')).1
  by_cases k3 : a = r
  · subst k3; exact (r3 (at_a p hp q hq k1 k2 pq)).2.2.1
  have b1 := at_a p hp q hq k1 k2 pq; have b2 := at_a p hp r hr k1 k3 pr'; have b3 := at_a q hq r hr k2 k3 qr
  rcases pr ha hp hq hr k1 k2 k3 pq pr' qr with ⟨-, m⟩ | ⟨-, m⟩ | ⟨m, -⟩
  exacts [m.symm.trans b3, m.symm.trans b2, m.symm.trans b1]

end AnyDeletion
