import Specialize.Orders

/-!
# Main theorems of 070b

`x` is a Kochen-Specker system, `v` a discrete place over 2 with residue field `𝔽₂` of its field of squared cosines (`BinaryPlace`), `D` the
largest pole order in the table of squared cosines (`MaxPole`), `e` the order of 2.

* `exists_pole`, `exists_maxPole`: poles exist; `two_le_pole`: `D ≥ 2`.
* `pole_two`: `D = 2` only if `e = 1`; `pole_three`: `D = 3` only if `e ≥ 2`; `pole_unramified`: `e = 1` leaves `D = 2` and `D ≥ 4`.
* `pattern_two`, `pattern_three`: the patterns.
-/

open scoped InnerProductSpace WithZero
open TriangleRules CosineField RealEmbeddings WithZero DyadicAngles

namespace Specialize

variable {V : Type} {x : V → E} {v : Valuation (cosField x) ℤᵐ⁰}

theorem cosF_comm (a b : V) : cosF x a b = cosF x b a := Subtype.ext (by
  change cosSq _ _ = cosSq _ _; rw [cosSq, cosSq, real_inner_comm, mul_comm (‖x a‖ ^ 2)])

theorem exists_red (hv : BinaryPlace v) : ∃ (R : Subring ℝ) (φ : R →+* ZMod 2), Red x v R φ := by
  obtain ⟨R, φ, h1, h2⟩ := exists_reduction hv
  exact ⟨R, φ, h1, fun s t h => (h2 s t h).1, fun s t h => (h2 s t h).2⟩

/-- **Some squared cosine has a pole** (from 069). -/
theorem exists_pole (hx : IsKS x) (hv : BinaryPlace v) : ∃ a b, 1 < v (cosF x a b) := by
  obtain ⟨R, φ, hR⟩ := exists_red (x := x) hv
  by_contra hn
  push Not at hn
  have := bound (m := 0) hx.ne_zero hR.root φ hx.uncolourable (fun P hP => ⟨_, F2.colouring 0, fun r hr => by
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hP)] at hr; simp at hr⟩)
  have e : exc x R = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro a ⟨p, q, -, -, -, h⟩
    apply h
    rw [← U_sq]
    exact R.pow_mem ((hR.mem _ _ (U_cos p q)).2 (hn p q)) 2
  rw [e, Set.encard_empty] at this; simp at this

theorem exists_maxPole [Finite V] (hx : IsKS x) (hv : BinaryPlace v) : ∃ D, MaxPole x v D := by
  obtain ⟨a, b, h⟩ := exists_pole hx hv
  have : Nonempty (V × V) := ⟨(a, b)⟩
  obtain ⟨⟨p, q⟩, hm⟩ := Finite.exists_max fun s : V × V => v (cosF x s.1 s.2)
  have nz : v (cosF x p q) ≠ 0 := (zero_lt_one.trans (h.trans_le (hm (a, b)))).ne'
  exact ⟨log (v (cosF x p q)), fun a b => by rw [exp_log nz]; exact hm (a, b), p, q, (exp_log nz).symm⟩

theorem one_le_pole (hx : IsKS x) (hv : BinaryPlace v) {D : ℤ} (hD : MaxPole x v D) : 1 ≤ D := by
  obtain ⟨a, b, h⟩ := exists_pole hx hv
  have := h.trans_le (hD.1 a b)
  rw [one_lt_exp_iff] at this; omega

/-- **A base without maximal poles**, and the selection of `Select.lean`, with the heights in that base. -/
theorem base_below (hx : IsKS x) (hv : BinaryPlace v) {D : ℤ} (hD : MaxPole x v D) :
    ∃ (b : Fin 3 → V) (g : V → V → cosField x) (h : V → ℤ) (r : V → Fin 3 → ZMod 2) (sel : Set V), IsAxes (x ∘ b) ∧
      Gram (cosF x) g b ∧ Labels v (cosF x) b h r ∧ (∀ p, h p ≤ D - 1) ∧ (∀ a ∈ sel, ∃ y, v (cosF x a y) = exp D) ∧
      (∀ a ∈ sel, ∀ b ∈ sel, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) ∧
      ∀ p q r, p ≠ q → p ≠ r → q ≠ r → ⟪x p, x q⟫_ℝ = 0 → ⟪x p, x r⟫_ℝ = 0 → ⟪x q, x r⟫_ℝ = 0 →
        p ∉ sel → q ∉ sel → r ∉ sel → ∀ a, a = p ∨ a = q ∨ a = r → ∀ y, v (cosF x a y) ≤ exp (D - 1) := by
  obtain ⟨R, φ, hR⟩ := exists_red (x := x) hv
  obtain ⟨sel, s1, s2, s3⟩ := selection' hx.ne_zero hR (one_le_pole hx hv hD) hD.1
  obtain ⟨p, q, r, npq, npr, nqr, pq, pr, qr, hp, hq, hr⟩ := hx.uncolourable sel s2
  have low := s3 p q r npq npr nqr pq pr qr hp hq hr
  have ax : IsAxes (x ∘ ![p, q, r]) := by
    refine ⟨fun i => hx.ne_zero _, fun i j hij => ?_⟩
    have pq' := pq; have pr' := pr; have qr' := qr
    rw [real_inner_comm] at pq' pr' qr'
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption
  obtain ⟨g, hg⟩ := exists_gram hx ax
  obtain ⟨h, l, hL⟩ := exists_labels hv hx.ne_zero hR ax
  refine ⟨_, g, h, l, sel, ax, hg, hL, fun a => ?_, s1, s2, s3⟩
  obtain ⟨i, hi⟩ := (by decide : ∀ r : Fin 3 → ZMod 2, r ≠ 0 → ∃ i, r i = 1) _ (hL.ne a)
  have e := (hL.coeq a i).2 hi
  have := low (![p, q, r] i) (by fin_cases i <;> simp) a
  rwa [cosF_comm, e, exp_le_exp] at this

/-- **`D ≥ 2`.** -/
theorem two_le_pole (hx : IsKS x) (hv : BinaryPlace v) {D : ℤ} (hD : MaxPole x v D) : 2 ≤ D := by
  obtain ⟨b, g, h, r, sel, -, -, hL, hh, -⟩ := base_below hx hv hD
  obtain ⟨p, q, e⟩ := hD.2
  have := hL.le p q
  rw [e, exp_le_exp] at this
  have := hh p; have := hh q; omega

/-- **Sections 2 and 3**: for `D = 2, 3` all three types occur in the base; one ray `w a` has height `D - 1`, the two others have height 1. -/
theorem small_case (hx : IsKS x) (hv : BinaryPlace v) {D : ℤ} (hD : MaxPole x v D) (h3 : D ≤ 3) :
    ∃ (b : Fin 3 → V) (g : V → V → cosField x) (h : V → ℤ) (r : V → Fin 3 → ZMod 2) (w : Fin 3 → V) (a : Fin 3), IsAxes (x ∘ b) ∧
      Gram (cosF x) g b ∧ Labels v (cosF x) b h r ∧ (∀ i, r (w i) = lam i) ∧ h (w a) = D - 1 ∧ ∀ i, i ≠ a → h (w i) = 1 := by
  have h2 := two_le_pole hx hv hD
  obtain ⟨b, g, h, r, sel, ax, hg, hL, hh, s1, s2, s3⟩ := base_below hx hv hD
  -- the maximal pair
  obtain ⟨p, q, i, i', e, hii, hi, hi', hp, hq⟩ : ∃ p q i i', v (cosF x p q) = exp D ∧ i ≠ i' ∧ r p = lam i ∧ r q = lam i' ∧
      h p = D - 1 ∧ h q = 1 := by
    obtain ⟨p, q, e⟩ := hD.2
    have l := hL.le p q
    rw [e, exp_le_exp] at l
    have lp := hh p; have lq := hh q
    obtain ⟨i, hi⟩ := hL.type hg (p := p) (by omega)
    obtain ⟨i', hi'⟩ := hL.type hg (p := q) (by omega)
    have hii : i ≠ i' := by
      rintro rfl
      have := hL.equal_types hv hg hi hi'
      rw [e, exp_le_exp] at this; omega
    have s := (hL.eq p q).2 (by rw [hi, hi', lam_dot]; exact hii)
    rw [e, exp_inj] at s
    rcases le_total (h q) (h p) with k | k
    · exact ⟨p, q, i, i', e, hii, hi, hi', by omega, by omega⟩
    · exact ⟨q, p, i', i, by rw [cosF_comm]; exact e, hii.symm, hi', hi, by omega, by omega⟩
  -- heights of the other types
  have ht : ∀ u k, h u ≠ 0 → r u = lam k → k ≠ i → h u = 1 := by
    intro u k h0 hk hki
    have s := (hL.eq u p).2 (by rw [hk, hi, lam_dot]; exact hki)
    have := hD.1 u p
    rw [s, exp_le_exp] at this
    have := hL.nonneg u; omega
  -- positive heights are exactly the rays with a maximal pole
  have pos : ∀ u, h u ≠ 0 → ∃ y, v (cosF x u y) = exp D := by
    intro u h0
    obtain ⟨k, hk⟩ := hL.type hg h0
    by_cases hki : k = i
    · subst hki
      refine ⟨q, ?_⟩
      rw [(hL.eq u q).2 (by rw [hk, hi', lam_dot]; exact hii), exp_inj, hq]
      have := hL.nonneg u; have := hh u
      by_contra hne
      exact hL.same_height hv hg hk hi hi' hii (by omega) (by omega)
    · refine ⟨p, ?_⟩
      rw [(hL.eq u p).2 (by rw [hk, hi, lam_dot]; exact hki), exp_inj, ht u k h0 hk hki, hp]; ring
  have zero : ∀ u, (∃ y, v (cosF x u y) = exp D) → h u ≠ 0 := by
    rintro u ⟨y, hy⟩ h0
    have := hL.le u y
    rw [hy, exp_le_exp, h0] at this
    have := hh y; omega
  have orth : ∀ {a c}, ⟪x a, x c⟫_ℝ = 0 → r a ⬝ᵥ r c = 0 := fun {a c} ho => by
    rw [← bit0, Ne, ← hL.eq]
    have : cosF x a c = 0 := Subtype.ext ((cosSq_eq_zero (hx.ne_zero a) (hx.ne_zero c)).2 ho)
    rw [this, map_zero]; exact exp_ne_zero.symm
  -- every type occurs
  have occ : ∀ k, ∃ u, r u = lam k := by
    intro k
    by_contra hn
    push Not at hn
    have mixed : ∀ a ∈ sel, ∀ c, r c = F2.ax k → ⟪x a, x c⟫_ℝ ≠ 0 := by
      intro a ha c hc ho
      obtain ⟨j, hj⟩ := hL.type hg (zero a (s1 a ha))
      have hjk : j ≠ k := fun e => hn a (by rw [hj, e])
      have := orth ho
      rw [hj, hc] at this
      exact (by decide : ∀ j k : Fin 3, j ≠ k → lam j ⬝ᵥ F2.ax k ≠ 0) j k hjk this
    obtain ⟨p, q, t, npq, npt, nqt, pq, pt, qt, hp, hq, ht⟩ := hx.uncolourable (sel ∪ {a | r a = F2.ax k}) (by
      rintro a (ha | ha) c (hc | hc) hne
      · exact s2 a ha c hc hne
      · exact mixed a ha c hc
      · rw [real_inner_comm]; exact mixed c hc a ha
      · intro ho
        have := orth ho
        rw [show r a = F2.ax k from ha, show r c = F2.ax k from hc] at this
        exact (by decide : ∀ j : Fin 3, F2.ax j ⬝ᵥ F2.ax j ≠ 0) k this)
    have low := s3 p q t npq npt nqt pq pt qt (fun h => hp (Or.inl h)) (fun h => hq (Or.inl h)) (fun h => ht (Or.inl h))
    have un : ∀ a, a = p ∨ a = q ∨ a = t → r a ⬝ᵥ r a = 1 := fun a ha => by
      rw [← hL.zero_iff hg]
      by_contra h0
      obtain ⟨y, hy⟩ := pos a h0
      have := low a ha y
      rw [hy, exp_le_exp] at this; omega
    rcases (F2.colouring k).base _ _ _ (un p (by simp)) (un q (by simp)) (un t (by simp)) (orth pq) (orth pt) (orth qt) with h | h | h
    · exact hp (Or.inr h)
    · exact hq (Or.inr h)
    · exact ht (Or.inr h)
  choose w hw using occ
  refine ⟨b, g, h, r, Function.update w i p, i, ax, hg, hL, fun j => ?_, by rw [Function.update_self]; exact hp, fun j hj => ?_⟩
  · by_cases hj : j = i
    · rw [hj, Function.update_self]; exact hi
    · rw [Function.update_of_ne hj]; exact hw j
  · rw [Function.update_of_ne hj]
    refine ht _ j (fun h0 => ?_) (hw j) hj
    rw [hL.zero_iff hg, hw, lam_dot] at h0; exact h0 rfl

/-- **`D = 2` requires `e = 1`.** -/
theorem pole_two (hx : IsKS x) (hv : BinaryPlace v) (hD : MaxPole x v 2) : v 2 = exp (-1 : ℤ) := by
  obtain ⟨b, g, h, r, w, a, -, hg, hL, hw, h1, h2⟩ := small_case hx hv hD (by norm_num)
  have one : ∀ i, h (w i) = 1 := fun i => by
    by_cases e : i = a
    · rw [e, h1]; norm_num
    · exact h2 i e
  obtain ⟨t, t1, -, t3⟩ := hL.three_types hv hg hw
  exact two_of_ones hv (fun i => t1 i (one i)) (t3 fun i => (one i).ge)

/-- **`D = 3` requires `e ≥ 2`.** -/
theorem pole_three (hx : IsKS x) (hv : BinaryPlace v) (hD : MaxPole x v 3) : v 2 ≤ exp (-2 : ℤ) := by
  obtain ⟨b, g, h, r, w, a, -, hg, hL, hw, h1, h2⟩ := small_case hx hv hD le_rfl
  obtain ⟨t, t1, t2, t3⟩ := hL.three_types hv hg hw
  obtain ⟨j, k, hj, hk, hkj⟩ := two_others a
  refine two_of_two hv (i := j) (j := k) (k := a) (Ne.symm hkj) hj (Ne.symm hk) (t1 j (h2 j (Ne.symm hj))) (t1 k (h2 k hk))
    (t2 a (by omega)) (t3 fun i => ?_)
  by_cases e : i = a
  · rw [e]; omega
  · rw [h2 i e]

/-- **If 2 is a uniformizer (`e = 1`), then `D = 2` or `D ≥ 4`.** -/
theorem pole_unramified (hx : IsKS x) (hv : BinaryPlace v) (h2 : v 2 = exp (-1 : ℤ)) {D : ℤ} (hD : MaxPole x v D) : D = 2 ∨ 4 ≤ D := by
  have := two_le_pole hx hv hD
  have : D ≠ 3 := by
    rintro rfl
    have := pole_three hx hv hD
    rw [h2, exp_le_exp] at this; omega
  omega

/-- **If `e ≥ 2` (for instance with the uniformizer `√2` of `ℚ(√2)`), some squared cosine has a pole of order at least 3.** -/
theorem pole_ramified (hx : IsKS x) (hv : BinaryPlace v) (h2 : v 2 ≠ exp (-1 : ℤ)) {D : ℤ} (hD : MaxPole x v D) : 3 ≤ D := by
  have := two_le_pole hx hv hD
  have : D ≠ 2 := by rintro rfl; exact h2 (pole_two hx hv hD)
  omega

theorem pattern_of (hx : IsKS x) (hv : BinaryPlace v) {D : ℤ} (hD : MaxPole x v D) (h3 : D ≤ 3) :
    ∃ a, HasPattern x v fun i => if i = a then D - 1 else 1 := by
  have := two_le_pole hx hv hD
  obtain ⟨b, g, h, r, w, a, ax, hg, hL, hw, h1, h2⟩ := small_case hx hv hD h3
  have hh : ∀ i, h (w i) = if i = a then D - 1 else 1 := fun i => by
    split_ifs with e
    · rw [e]; exact h1
    · exact h2 i e
  refine ⟨a, b, w, ax, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · dsimp only; split_ifs <;> omega
  · dsimp only; rw [← hh, lt_exp]; exact hL.small (by rw [hw]; simp [lam])
  · dsimp only; rw [← hh, hL.coeq, hw]; simp [lam, hij]

/-- **The pattern at `D = 2`**: heights 1, 1, 1. -/
theorem pattern_two (hx : IsKS x) (hv : BinaryPlace v) (hD : MaxPole x v 2) : HasPattern x v fun _ => 1 := by
  obtain ⟨a, h⟩ := pattern_of hx hv hD (by norm_num)
  have : (fun i => if i = a then (2 : ℤ) - 1 else 1) = fun _ => 1 := by funext i; split_ifs <;> norm_num
  rwa [this] at h

/-- **The pattern at `D = 3`**: heights 2, 1, 1. -/
theorem pattern_three (hx : IsKS x) (hv : BinaryPlace v) (hD : MaxPole x v 3) : ∃ a, HasPattern x v fun i => if i = a then 2 else 1 := by
  obtain ⟨a, h⟩ := pattern_of hx hv hD le_rfl
  exact ⟨a, by norm_num at h; exact h⟩

/-- **Three parts at `D = 2`**: three rays, any two of them with a maximal pole. -/
theorem parts_two (hx : IsKS x) (hv : BinaryPlace v) (hD : MaxPole x v 2) :
    ∃ w : Fin 3 → V, ∀ i j, i ≠ j → v (cosF x (w i) (w j)) = exp 2 := by
  obtain ⟨b, g, h, r, w, a, -, hg, hL, hw, h1, h2⟩ := small_case hx hv hD (by norm_num)
  have one : ∀ i, h (w i) = 1 := fun i => by
    by_cases e : i = a
    · rw [e, h1]; norm_num
    · exact h2 i e
  refine ⟨w, fun i j hij => ?_⟩
  rw [(hL.eq _ _).2 (by rw [hw, hw, lam_dot]; exact hij), one, one]; norm_num

/-- **Two parts at `D = 3`**: no three rays have maximal poles in pairs. -/
theorem parts_three (hx : IsKS x) (hv : BinaryPlace v) (hD : MaxPole x v 3) (p q u : V) :
    ¬(v (cosF x p q) = exp 3 ∧ v (cosF x p u) = exp 3 ∧ v (cosF x q u) = exp 3) := by
  obtain ⟨b, g, h, r, sel, -, hg, hL, hh, -⟩ := base_below hx hv hD
  have key : ∀ p q, v (cosF x p q) = exp 3 → h p + h q = 3 := by
    intro p q e
    have l := hL.le p q
    rw [e, exp_le_exp] at l
    have lp := hh p; have lq := hh q
    obtain ⟨i, hi⟩ := hL.type hg (p := p) (by omega)
    obtain ⟨i', hi'⟩ := hL.type hg (p := q) (by omega)
    have hii : i ≠ i' := by
      rintro rfl
      have := hL.equal_types hv hg hi hi'
      rw [e, exp_le_exp] at this; omega
    have s := (hL.eq p q).2 (by rw [hi, hi', lam_dot]; exact hii)
    rw [e, exp_inj] at s; exact s.symm
  rintro ⟨h1, h2, h3⟩
  have := key _ _ h1; have := key _ _ h2; have := key _ _ h3; omega

end Specialize
