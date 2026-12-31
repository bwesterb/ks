import OddTransversal.Statement

/-! # Section 2, the algebra: products of coordinates of pairs of rays, for coordinates in abstract form -/

namespace OddTransversal

variable {V : Type} {L K : Subfield ℝ} {S : Set V} {c : V → Fin 3 → ℝ}

theorem three_mem {A B C : ℝ} (hA : A ^ 2 ∈ L) (hB : B ^ 2 ∈ L) (hC : C ^ 2 ∈ L) (hs : A + B + C ∈ L) (hp : A * B * C ∈ L) (n : A ∉ L) : (B = -A ∧ C ∈ L) ∨ (C = -A ∧ B ∈ L) := by
  have A0 : A ≠ 0 := fun e => n (e ▸ L.zero_mem)
  have two : (2 : ℝ) ∈ L := by exact_mod_cast natCast_mem L 2
  -- `BC = kA` with `k` in `L`
  set l := A + B + C with hl
  set k := A * B * C / A ^ 2 with hk
  have kL : k ∈ L := L.div_mem hp hA
  have BC : B * C = k * A := by rw [hk]; field_simp
  have kl : k = -l := by
    by_contra ne
    apply n
    have e : A = (l ^ 2 + A ^ 2 - B ^ 2 - C ^ 2) / (2 * (k + l)) := by
      have : k + l ≠ 0 := fun z => ne (by linarith)
      rw [eq_div_iff (mul_ne_zero two_ne_zero this)]
      have : B + C = l - A := by rw [hl]; ring
      linear_combination (B + C + l - A) * this - 2 * BC
    rw [e]
    exact L.div_mem (L.sub_mem (L.sub_mem (L.add_mem (L.pow_mem hs 2) hA) hB) hC) (L.mul_mem two (L.add_mem kL hs))
  have z : (B + A) * (C + A) = 0 := by linear_combination BC + A * hl + A * kl
  rcases mul_eq_zero.1 z with h | h
  · exact Or.inl ⟨by linarith, by have : C = l := by rw [hl]; linarith
                                  rw [this]; exact hs⟩
  · exact Or.inr ⟨by linarith, by have : B = l := by rw [hl]; linarith
                                  rw [this]; exact hs⟩

/-- `T v w i`: the product of the two coordinates other than `i` of both rays. -/
def T (c : V → Fin 3 → ℝ) (v w : V) (i : Fin 3) : ℝ := c v (i + 1) * c v (i + 2) * (c w (i + 1) * c w (i + 2))

/-- What is known of the coordinates: squares and squares of inner products are in `L`. -/
structure Known (L : Subfield ℝ) (S : Set V) (c : V → Fin 3 → ℝ) : Prop where
  sq : ∀ v ∈ S, ∀ i, c v i ^ 2 ∈ L
  dot : ∀ v ∈ S, ∀ w ∈ S, (∑ i, c v i * c w i) ^ 2 ∈ L

theorem T_comm (v w : V) (i : Fin 3) : T c v w i = T c w v i := by unfold T; ring

variable (h : Known L S c)
include h

theorem Known.T_sq {v w : V} (hv : v ∈ S) (hw : w ∈ S) (i : Fin 3) : T c v w i ^ 2 ∈ L := by
  rw [show T c v w i ^ 2 = c v (i + 1) ^ 2 * c v (i + 2) ^ 2 * (c w (i + 1) ^ 2 * c w (i + 2) ^ 2) by unfold T; ring]
  exact L.mul_mem (L.mul_mem (h.sq v hv _) (h.sq v hv _)) (L.mul_mem (h.sq w hw _) (h.sq w hw _))

theorem Known.T_sum {v w : V} (hv : v ∈ S) (hw : w ∈ S) : T c v w 0 + T c v w 1 + T c v w 2 ∈ L := by
  have two : (2 : ℝ) ∈ L := by exact_mod_cast natCast_mem L 2
  have e : T c v w 0 + T c v w 1 + T c v w 2 = ((∑ i, c v i * c w i) ^ 2 - ∑ i, c v i ^ 2 * c w i ^ 2) / 2 := by
    simp only [Fin.sum_univ_three, T, zero_add, show (1 : Fin 3) + 1 = 2 by decide, show (1 : Fin 3) + 2 = 0 by decide, show (2 : Fin 3) + 1 = 0 by decide, show (2 : Fin 3) + 2 = 1 by decide]
    ring
  rw [e]
  exact L.div_mem (L.sub_mem (h.dot v hv w hw) (sum_mem fun i _ => L.mul_mem (h.sq v hv i) (h.sq w hw i))) two

theorem Known.T_prod {v w : V} (hv : v ∈ S) (hw : w ∈ S) : T c v w 0 * T c v w 1 * T c v w 2 ∈ L := by
  have e : T c v w 0 * T c v w 1 * T c v w 2 = (c v 0 ^ 2 * c v 1 ^ 2 * c v 2 ^ 2) * (c w 0 ^ 2 * c w 1 ^ 2 * c w 2 ^ 2) := by
    simp only [T, zero_add, show (1 : Fin 3) + 1 = 2 by decide, show (1 : Fin 3) + 2 = 0 by decide, show (2 : Fin 3) + 1 = 0 by decide, show (2 : Fin 3) + 2 = 1 by decide]
    ring
  rw [e]
  exact L.mul_mem (L.mul_mem (L.mul_mem (h.sq v hv 0) (h.sq v hv 1)) (h.sq v hv 2)) (L.mul_mem (L.mul_mem (h.sq w hw 0) (h.sq w hw 1)) (h.sq w hw 2))

/-- **Two rays**: all three products are in `L`, or exactly one, and then the two others have sum zero. -/
theorem Known.types {v w : V} (hv : v ∈ S) (hw : w ∈ S) :
    (∀ i, T c v w i ∈ L) ∨ ∃ a, T c v w a ∈ L ∧ (∀ i, i ≠ a → T c v w i ∉ L) ∧ T c v w (a + 2) = -T c v w (a + 1) := by
  by_cases k : ∀ i, T c v w i ∈ L
  · exact Or.inl k
  right
  have s := h.T_sum hv hw; have p := h.T_prod hv hw
  have q := h.T_sq hv hw
  have neg : ∀ {a b : ℝ}, b = -a → a ∉ L → b ∉ L := fun {a b} e n m => n (by rw [show a = -b by rw [e]; ring]; exact L.neg_mem m)
  push Not at k
  obtain ⟨i, hi⟩ := k
  fin_cases i
  · rcases three_mem (q 0) (q 1) (q 2) s p hi with ⟨e, m⟩ | ⟨e, m⟩
    · exact ⟨2, m, fun j hj => by fin_cases j; exacts [hi, neg e hi, absurd rfl hj], e⟩
    · exact ⟨1, m, fun j hj => by fin_cases j; exacts [hi, absurd rfl hj, neg e hi], by show T c v w 0 = - T c v w 2; rw [e]; ring⟩
  · rcases three_mem (q 1) (q 0) (q 2) (by rwa [add_comm (T c v w 1)]) (by rwa [mul_comm (T c v w 1)]) hi with ⟨e, m⟩ | ⟨e, m⟩
    · exact ⟨2, m, fun j hj => by fin_cases j; exacts [neg e hi, hi, absurd rfl hj], by show T c v w 1 = - T c v w 0; rw [e]; ring⟩
    · exact ⟨0, m, fun j hj => by fin_cases j; exacts [absurd rfl hj, hi, neg e hi], e⟩
  · rcases three_mem (q 2) (q 0) (q 1) (by rwa [show T c v w 2 + T c v w 0 + T c v w 1 = T c v w 0 + T c v w 1 + T c v w 2 by ring])
      (by rwa [show T c v w 2 * T c v w 0 * T c v w 1 = T c v w 0 * T c v w 1 * T c v w 2 by ring]) hi with ⟨e, m⟩ | ⟨e, m⟩
    · exact ⟨1, m, fun j hj => by fin_cases j; exacts [neg e hi, absurd rfl hj, hi], e⟩
    · exact ⟨0, m, fun j hj => by fin_cases j; exacts [absurd rfl hj, neg e hi, hi], by show T c v w 2 = - T c v w 1; rw [e]; ring⟩

omit h in
/-- An interior ray. -/
def Inner (c : V → Fin 3 → ℝ) (v : V) : Prop := ∀ i, c v i ≠ 0

omit h in
theorem T_self_ne {u : V} (hu : Inner c u) (i : Fin 3) : 0 < T c u u i :=
  mul_self_pos.2 (mul_ne_zero (hu _) (hu _))

theorem Known.T_self {u : V} (hu : u ∈ S) (i : Fin 3) : T c u u i ∈ L := by
  rw [show T c u u i = c u (i + 1) ^ 2 * c u (i + 2) ^ 2 by unfold T; ring]
  exact L.mul_mem (h.sq u hu _) (h.sq u hu _)

omit h in
theorem T_rel (v w u : V) (i : Fin 3) : T c v w i * T c u u i = T c v u i * T c w u i := by unfold T; ring

/-- Change of the reference ray. -/
theorem Known.trans {v w u : V} (hu : u ∈ S) (iu : Inner c u) (i : Fin 3) (m : T c v u i * T c w u i ∈ L) : T c v w i ∈ L := by
  rw [show T c v w i = T c v u i * T c w u i / T c u u i by rw [← T_rel, mul_div_cancel_right₀ _ (T_self_ne iu i).ne']]
  exact L.div_mem m (h.T_self hu i)

/-- A product outside `L` with some ray at `a + 1`, `a + 2`: the ray is interior. -/
theorem Known.inner_of {v u : V} {a : Fin 3} (n : ∀ i, i ≠ a → T c v u i ∉ L) : Inner c v := by
  have z : ∀ i, i ≠ a → c v (i + 1) ≠ 0 ∧ c v (i + 2) ≠ 0 := fun i hi =>
    ⟨fun e => n i hi (by unfold T; rw [e]; simp), fun e => n i hi (by unfold T; rw [e]; simp)⟩
  intro j
  have e1 : j + 1 + 2 = j := by clear * -; revert j; decide
  have e2 : j + 2 + 1 = j := by clear * -; revert j; decide
  have e3 : j + 1 ≠ j + 2 := by clear * -; revert j; decide
  by_cases k : j + 2 = a
  · have := (z (j + 1) (by rw [← k]; exact e3)).2
    rwa [e1] at this
  · have := (z (j + 2) k).1
    rwa [e2] at this

/-- **One root.**  All products with an interior ray `u` that are not in `L` differ by factors from `L`. -/
theorem Known.same {u v w : V} (hu : u ∈ S) (iu : Inner c u) (hv : v ∈ S) (hw : w ∈ S) {i j : Fin 3} (ni : T c v u i ∉ L) (nj : T c w u j ∉ L) : T c v u i * T c w u j ∈ L := by
  obtain ⟨a, ha, na, ea⟩ := (h.types hv hu).resolve_left fun k => ni (k i)
  obtain ⟨b, hb, nb, eb⟩ := (h.types hw hu).resolve_left fun k => nj (k j)
  have iv := h.inner_of na; have iw := h.inner_of nb
  have ne : ∀ {v w : V}, Inner c v → Inner c w → ∀ i, T c v w i ≠ 0 := fun {v w} iv iw i => mul_ne_zero (mul_ne_zero (iv _) (iv _)) (mul_ne_zero (iw _) (iw _))
  -- all nontrivial products of one ray agree up to sign
  have sg : ∀ {v : V} {a : Fin 3}, T c v u (a + 2) = -T c v u (a + 1) → ∀ i m, i ≠ a → m ≠ a → T c v u i = T c v u m ∨ T c v u i = -T c v u m := fun {v a} e i m hi hm => by
    have cs : ∀ a i : Fin 3, i ≠ a → i = a + 1 ∨ i = a + 2 := by decide
    rcases cs a i hi with rfl | rfl <;> rcases cs a m hm with rfl | rfl
    · exact Or.inl rfl
    · right; rw [e]; ring
    · right; exact e
    · exact Or.inl rfl
  have ia : i ≠ a := fun e => ni (e ▸ ha)
  have jb : j ≠ b := fun e => nj (e ▸ hb)
  obtain ⟨m, ma, mb⟩ : ∃ m : Fin 3, m ≠ a ∧ m ≠ b := by clear * -; revert a b; decide
  suffices k : T c v u m * T c w u m ∈ L by
    rcases sg ea i m ia ma with e | e <;> rcases sg eb j m jb mb with e' | e' <;> rw [e, e']
    · exact k
    · rw [mul_neg]; exact L.neg_mem k
    · rw [neg_mul]; exact L.neg_mem k
    · rw [neg_mul_neg]; exact k
  suffices k : T c v w m ∈ L by rw [← T_rel]; exact L.mul_mem k (h.T_self hu m)
  by_contra nm
  obtain ⟨e, he, ne', ee⟩ := (h.types hv hw).resolve_left fun k => nm (k m)
  have em : m ≠ e := fun k => nm (k ▸ he)
  by_cases ab : a = b
  · subst ab
    have ma' : T c v w a ∈ L := h.trans hu iu a (L.mul_mem ha hb)
    have ae : a = e := by by_contra k; exact ne' a k ma'
    subst ae
    have r1 := T_rel (c := c) v w u (a + 1)
    have r2 := T_rel (c := c) v w u (a + 2)
    rw [ea, eb, ee, neg_mul_neg, ← r1] at r2
    have p1 := T_self_ne iu (a + 1); have p2 := T_self_ne iu (a + 2)
    have : T c v w (a + 1) * (T c u u (a + 1) + T c u u (a + 2)) = 0 := by linarith
    rcases mul_eq_zero.1 this with z | z
    · exact ne iv iw _ z
    · linarith
  · have cs : e = a ∨ e = b := by clear * - ma mb em ab; revert a b m e; decide
    have q := L.mul_mem he (h.T_self hu e)
    rw [T_rel] at q
    rcases cs with rfl | rfl
    · refine nb e ab ?_
      have := L.div_mem q ha
      rwa [mul_div_cancel_left₀ _ (ne iv iu e)] at this
    · refine na e (Ne.symm ab) ?_
      have := L.div_mem q hb
      rwa [mul_div_cancel_right₀ _ (ne iw iu e)] at this

end OddTransversal
