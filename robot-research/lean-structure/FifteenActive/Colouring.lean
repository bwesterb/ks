import FifteenActive.Reduction

/-! # The second colouring: the state is 0

`x` are any rays, finitely or infinitely many, whose active rays for `p` are exactly the fifteen of
the example.  Then there is a colouring. -/

open scoped InnerProductSpace
open TriangleRules

namespace FifteenActive

/-- Everything the colouring uses about the active rays. -/
structure Known {V : Type} (x : V → E) (p : E) (l : ℕ → V) : Prop where
  ne_zero : ∀ v, x v ≠ 0
  not_parallel : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v
  active : ∀ v, Active x p v → ∃ i ∈ actives, v = l i
  coords : ∃ L : E ≃ₗᵢ[ℝ] E, (∀ i ∈ actives, ∃ r : ℝ, r ≠ 0 ∧ x (l i) = r • L (ex i)) ∧
    ∃ r : ℝ, r ≠ 0 ∧ p = r • L (ex 19)

theorem symm0 {u v : E} (h : ⟪u, v⟫_ℝ = 0) : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact h

theorem Known.colouring {V : Type} {x : V → E} {p : E} {l : ℕ → V} (h : Known x p l) :
    ∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) ∧
      ∀ t ∈ bases x, ∃ a ∈ t, a ∈ c := by
  classical
  obtain ⟨L, hL, rp, hrp, hp⟩ := h.coords
  have hp0 : p ≠ 0 := by
    rw [hp]; exact smul_ne_zero hrp ((map_ne_zero_iff L L.injective).2 (ex_ne_zero (by norm_num)))
  -- right angles between the known rays are those of the example
  have ho : ∀ i ∈ actives, ∀ j ∈ actives, (⟪x (l i), x (l j)⟫_ℝ = 0 ↔ oZ i j = true) := by
    intro i hi j hj
    obtain ⟨r, hr, e⟩ := hL i hi
    obtain ⟨s, hs, e'⟩ := hL j hj
    rw [e, e', real_inner_smul_left, real_inner_smul_right, L.inner_map_map, ← inner_ex_zero]
    simp [hr, hs]
  have hop : ∀ i ∈ actives, ⟪x (l i), p⟫_ℝ ≠ 0 := by
    intro i hi
    obtain ⟨r, hr, e⟩ := hL i hi
    rw [e, hp, real_inner_smul_left, real_inner_smul_right, L.inner_map_map]
    refine mul_ne_zero hr (mul_ne_zero hrp fun h0 => ?_)
    rw [inner_ex_zero, actives_state i hi] at h0; exact absurd h0 (by decide)
  have hk0 : ∀ k ∈ hors, L (ex k) ≠ 0 := fun k hk =>
    (map_ne_zero_iff L L.injective).2 (ex_ne_zero (hors_lt hk))
  -- horizontal rays: at a right angle to `p`
  let H : V → Prop := fun w => ⟪x w, p⟫_ℝ = 0
  let K : V → Prop := fun w => ∃ k ∈ hors, ∃ r : ℝ, x w = r • L (ex k)
  let G : V → Prop := fun w => ∀ s ∈ ones, ⟪x w, x (l s)⟫_ℝ ≠ 0
  -- two horizontal rays at a right angle: a third ray at a right angle to both is on the line of `p`
  have third : ∀ a b, H a → H b → ⟪x a, x b⟫_ℝ = 0 → ∀ u : E, ⟪u, x a⟫_ℝ = 0 → ⟪u, x b⟫_ℝ = 0 →
      ∃ r : ℝ, u = r • p := fun a b ha hb hab u h1 h2 =>
    perp_unique (h.ne_zero a) (h.ne_zero b) hab hp0 h1 h2 (symm0 ha) (symm0 hb)
  -- in the plane a ray has at most one ray at a right angle
  have mate : ∀ a b b', H a → H b → H b' → ⟪x a, x b⟫_ℝ = 0 → ⟪x a, x b'⟫_ℝ = 0 →
      ∃ r : ℝ, x b' = r • x b := fun a b b' ha hb hb' h1 h2 =>
    perp_unique (h.ne_zero a) hp0 ha (h.ne_zero b) (symm0 h2) hb' (symm0 h1) hb
  have mate' : ∀ a b b', H a → H b → H b' → ⟪x a, x b⟫_ℝ = 0 → ⟪x a, x b'⟫_ℝ = 0 → b' = b := by
    intro a b b' ha hb hb' h1 h2
    by_contra hne
    obtain ⟨r, e⟩ := mate a b b' ha hb hb' h1 h2
    exact h.not_parallel b b' (Ne.symm hne) r e
  -- `K` rays are good, and not at a right angle to one another
  have kg : ∀ w, K w → G w := by
    rintro w ⟨k, hk, r, e⟩ s hs h0
    obtain ⟨q, hq, e'⟩ := hL s (ones_sub hs)
    have hr : r ≠ 0 := by rintro rfl; exact h.ne_zero w (by rw [e, zero_smul])
    rw [e, e', real_inner_smul_left, real_inner_smul_right, L.inner_map_map] at h0
    have h1 := (mul_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hr)).resolve_left hq
    rw [inner_ex_zero, hors_ones k hk s hs] at h1; exact absurd h1 (by decide)
  have kk : ∀ v w, v ≠ w → K v → K w → ⟪x v, x w⟫_ℝ ≠ 0 := by
    rintro v w hvw ⟨k, hk, r, e⟩ ⟨m, hm, q, e'⟩ h0
    have hr : r ≠ 0 := by rintro rfl; exact h.ne_zero v (by rw [e, zero_smul])
    have hq : q ≠ 0 := by rintro rfl; exact h.ne_zero w (by rw [e', zero_smul])
    by_cases hkm : k = m
    · subst hkm
      refine h.not_parallel v w hvw (q / r) ?_
      rw [e, e', smul_smul, div_mul_cancel₀ _ hr]
    · rw [e, e', real_inner_smul_left, real_inner_smul_right, L.inner_map_map] at h0
      have h1 := (mul_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hr)).resolve_left hq
      rw [inner_ex_zero, hors_fact k hk m hm hkm] at h1; exact absurd h1 (by decide)
  -- one of two horizontal rays at a right angle is good
  have good : ∀ a b, H a → H b → ⟪x a, x b⟫_ℝ = 0 → G a ∨ G b := by
    intro a b ha hb hab
    by_contra hn
    obtain ⟨hna, hnb⟩ := not_or.1 hn
    simp only [G, not_forall, not_not] at hna hnb
    obtain ⟨s, hs, h1⟩ := hna
    obtain ⟨s', hs', h2⟩ := hnb
    -- `a` is on the line of `s × state`, `b` on that of `s' × state`
    have key : ∀ a s, H a → s ∈ ones → ⟪x a, x (l s)⟫_ℝ = 0 →
        ∃ r : ℝ, ∀ k, L.symm (x a) k = r * crs (ex s) (ex 19) k := by
      intro a s ha hs h1
      obtain ⟨q, hq, e'⟩ := hL s (ones_sub hs)
      have g1 : ⟪L.symm (x a), ex s⟫_ℝ = 0 := by
        rw [← L.inner_map_map, L.apply_symm_apply]
        rw [e', real_inner_smul_right] at h1
        exact (mul_eq_zero.1 h1).resolve_left hq
      have g2 : ⟪L.symm (x a), ex 19⟫_ℝ = 0 := by
        rw [← L.inner_map_map, L.apply_symm_apply]
        have h1 : ⟪x a, p⟫_ℝ = 0 := ha
        rw [hp, real_inner_smul_right] at h1
        exact (mul_eq_zero.1 h1).resolve_left hrp
      have hc : crs (ex s) (ex 19) ≠ 0 := crs_ex_ne (actives_lt (ones_sub hs)) (by norm_num)
        (by rintro rfl; revert hs; decide)
      let m : E := !₂[crs (ex s) (ex 19) 0, crs (ex s) (ex 19) 1, crs (ex s) (ex 19) 2]
      have hm : ∀ k, m k = crs (ex s) (ex 19) k := by intro k; fin_cases k <;> rfl
      obtain ⟨r, hr⟩ := par_of_perp (m := m) hc
        (fun h0 => hc (by funext k; rw [← hm, h0]; rfl)) g1 g2
        (by rw [inner_eq_dot]; simp only [dot, hm]; simp only [crs, Matrix.cons_val]; ring)
        (by rw [inner_eq_dot]; simp only [dot, hm]; simp only [crs, Matrix.cons_val]; ring)
      exact ⟨r, fun k => by rw [hr, PiLp.smul_apply, smul_eq_mul, hm]⟩
    obtain ⟨r, hr⟩ := key a s ha hs h1
    obtain ⟨r', hr'⟩ := key b s' hb hs' h2
    have hr0 : r ≠ 0 := by
      rintro rfl
      apply h.ne_zero a
      apply L.symm.injective
      rw [map_zero]; ext k; rw [hr]; simp
    have hr0' : r' ≠ 0 := by
      rintro rfl
      apply h.ne_zero b
      apply L.symm.injective
      rw [map_zero]; ext k; rw [hr']; simp
    rw [← L.symm.inner_map_map, inner_eq_dot] at hab
    have h3 : r * r' * (dotZ (crsZ (exZ s) (exZ 19)) (crsZ (exZ s') (exZ 19))).val = 0 := by
      rw [← hab]
      simp only [dot, hr, hr', dotZ, val_add, val_mul, crs_ex]; ring
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact (mul_ne_zero hr0 hr0') h4
    · exact blocked_fact s hs s' hs' (val_eq_zero.1 h4)
  -- the colouring
  let P : V → Prop := fun w => H w ∧ (K w ∨ (G w ∧ ∀ w', H w' → ⟪x w, x w'⟫_ℝ = 0 →
    ¬K w' ∧ (G w' → WellOrderingRel w w')))
  have pg : ∀ w, P w → G w := by
    rintro w ⟨-, hk | hg⟩
    · exact kg w hk
    · exact hg.1
  have pp : ∀ a b, a ≠ b → P a → P b → ⟪x a, x b⟫_ℝ ≠ 0 := by
    intro a b hab ha hb h0
    have hga := pg a ha
    have hgb := pg b hb
    obtain ⟨ha, hka | ⟨-, ha'⟩⟩ := ha <;> obtain ⟨hb, hkb | ⟨-, hb'⟩⟩ := hb
    · exact kk a b hab hka hkb h0
    · exact (hb' a ha (symm0 h0)).1 hka
    · exact (ha' b hb h0).1 hkb
    · exact asymm_of WellOrderingRel ((ha' b hb h0).2 hgb) ((hb' a ha (symm0 h0)).2 hga)
  -- a horizontal right angle has a 1
  have hit : ∀ a b, H a → H b → ⟪x a, x b⟫_ℝ = 0 → P a ∨ P b := by
    intro a b ha hb hab
    have ma : ∀ w', H w' → ⟪x a, x w'⟫_ℝ = 0 → w' = b := fun w' hw h1 => mate' a b w' ha hb hw hab h1
    have mb : ∀ w', H w' → ⟪x b, x w'⟫_ℝ = 0 → w' = a :=
      fun w' hw h1 => mate' b a w' hb ha hw (symm0 hab) h1
    by_cases hka : K a
    · exact Or.inl ⟨ha, Or.inl hka⟩
    by_cases hkb : K b
    · exact Or.inr ⟨hb, Or.inl hkb⟩
    have hne : a ≠ b := by rintro rfl; exact h.ne_zero a (inner_self_eq_zero.1 hab)
    by_cases hga : G a
    · by_cases hgb : G b
      · rcases trichotomous_of WellOrderingRel a b with hlt | e | hlt
        · exact Or.inl ⟨ha, Or.inr ⟨hga, fun w' hw h1 => by
            rw [ma w' hw h1]; exact ⟨hkb, fun _ => hlt⟩⟩⟩
        · exact absurd e hne
        · exact Or.inr ⟨hb, Or.inr ⟨hgb, fun w' hw h1 => by
            rw [mb w' hw h1]; exact ⟨hka, fun _ => hlt⟩⟩⟩
      · exact Or.inl ⟨ha, Or.inr ⟨hga, fun w' hw h1 => by
          rw [ma w' hw h1]; exact ⟨hkb, fun g => absurd g hgb⟩⟩⟩
    · have hgb := (good a b ha hb hab).resolve_left hga
      exact Or.inr ⟨hb, Or.inr ⟨hgb, fun w' hw h1 => by
        rw [mb w' hw h1]; exact ⟨hka, fun g => absurd g hga⟩⟩⟩
  -- a base with one horizontal ray `a` and two active rays
  have one : ∀ a b d, H a → Active x p b → Active x p d → ⟪x a, x b⟫_ℝ = 0 → ⟪x a, x d⟫_ℝ = 0 →
      ⟪x b, x d⟫_ℝ = 0 → P a := by
    intro a b d ha hb hd hab had hbd
    obtain ⟨i, hi, rfl⟩ := h.active b hb
    obtain ⟨j, hj, rfl⟩ := h.active d hd
    have hij := (ho i hi j hj).1 hbd
    obtain ⟨r, hr, e⟩ := hL i hi
    obtain ⟨s, hs, e'⟩ := hL j hj
    obtain ⟨α, β, hpab⟩ := mem_span_pair (h.ne_zero _) (h.ne_zero _) (h.ne_zero a) hbd hab had ha
    have hdet : ∀ k, ex 19 k = rp⁻¹ * (α * r * ex i k + β * s * ex j k) := by
      have : ex 19 = rp⁻¹ • ((α * r) • ex i + (β * s) • ex j) := by
        apply L.injective
        rw [map_smul, map_add, map_smul, map_smul, eq_inv_smul_iff₀ hrp, ← hp, hpab, e, e',
          smul_smul, smul_smul]
      intro k; rw [this]
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    have hd0 : dotZ (crsZ (exZ i) (exZ j)) (exZ 19) = ⟨0, 0, 0, 0⟩ := by
      rw [← val_eq_zero]
      simp only [dotZ, val_add, val_mul, ← crs_ex, ← ex_apply, hdet]
      simp only [crs, Matrix.cons_val]; ring
    have hne : i ≠ j := by
      rintro rfl; exact h.ne_zero _ (inner_self_eq_zero.1 hbd)
    obtain ⟨k, hk, h1, h2⟩ := pairs_hor i hi j hj (pairs_fact i hi j hj hij hd0) hne
    refine ⟨ha, Or.inl ⟨k, hk, ?_⟩⟩
    refine perp_unique (h.ne_zero _) (h.ne_zero _) hbd (hk0 k hk) hab had ?_ ?_
    · rw [e, real_inner_smul_right, L.inner_map_map, inner_ex_zero.2 h1, mul_zero]
    · rw [e', real_inner_smul_right, L.inner_map_map, inner_ex_zero.2 h2, mul_zero]
  refine ⟨{w | (∃ s ∈ ones, w = l s) ∨ P w}, ?_, ?_⟩
  · rintro a (⟨s, hs, rfl⟩ | ha) b (⟨s', hs', rfl⟩ | hb) hab
    · intro h0
      have := (ho s (ones_sub hs) s' (ones_sub hs')).1 h0
      rw [ones_fact s hs s' hs' fun e => hab (by rw [e])] at this
      exact absurd this (by decide)
    · exact fun h0 => pg b hb s hs (symm0 h0)
    · exact pg a ha s' hs'
    · exact pp a b hab ha hb
  · rintro t ⟨h3, ht⟩
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.1 h3
    have o1 : ⟪x u, x v⟫_ℝ = 0 := ht u (by simp) v (by simp) huv
    have o2 : ⟪x u, x w⟫_ℝ = 0 := ht u (by simp) w (by simp) huw
    have o3 : ⟪x v, x w⟫_ℝ = 0 := ht v (by simp) w (by simp) hvw
    -- two horizontal rays
    have two : ∀ a b, a ∈ ({u, v, w} : Finset V) → b ∈ ({u, v, w} : Finset V) → H a → H b →
        ⟪x a, x b⟫_ℝ = 0 → ∃ z ∈ ({u, v, w} : Finset V), (∃ s ∈ ones, z = l s) ∨ P z := by
      intro a b ha hb ha' hb' h0
      rcases hit a b ha' hb' h0 with h1 | h1
      · exact ⟨a, ha, Or.inr h1⟩
      · exact ⟨b, hb, Or.inr h1⟩
    -- if a ray of the base is on the line of `p`, the rays at a right angle to it are horizontal
    have line : ∀ a b, (∃ r : ℝ, x a = r • p) → ⟪x a, x b⟫_ℝ = 0 → H b := by
      rintro a b ⟨r, e⟩ h0
      have hr : r ≠ 0 := by rintro rfl; exact h.ne_zero a (by rw [e, zero_smul])
      rw [e, real_inner_smul_left] at h0
      exact symm0 ((mul_eq_zero.1 h0).resolve_left hr)
    have act : ∀ a, ¬H a → (¬∃ r : ℝ, x a = r • p) → Active x p a :=
      fun a h1 h2 => ⟨h1, fun r e => h2 ⟨r, e⟩⟩
    by_cases lu : ∃ r : ℝ, x u = r • p
    · exact two v w (by simp) (by simp) (line u v lu o1) (line u w lu o2) o3
    by_cases lv : ∃ r : ℝ, x v = r • p
    · exact two u w (by simp) (by simp) (line v u lv (symm0 o1)) (line v w lv o3) o2
    by_cases lw : ∃ r : ℝ, x w = r • p
    · exact two u v (by simp) (by simp) (line w u lw (symm0 o2)) (line w v lw (symm0 o3)) o1
    by_cases hu : H u
    · by_cases hv : H v
      · exact two u v (by simp) (by simp) hu hv o1
      by_cases hw : H w
      · exact two u w (by simp) (by simp) hu hw o2
      exact ⟨u, by simp, Or.inr (one u v w hu (act v hv lv) (act w hw lw) o1 o2 o3)⟩
    by_cases hv : H v
    · by_cases hw : H w
      · exact two v w (by simp) (by simp) hv hw o3
      exact ⟨v, by simp, Or.inr (one v u w hv (act u hu lu) (act w hw lw) (symm0 o1) o3 o2)⟩
    by_cases hw : H w
    · exact ⟨w, by simp, Or.inr (one w u v hw (act u hu lu) (act v hv lv) (symm0 o2) (symm0 o3) o1)⟩
    -- three active rays
    obtain ⟨i, hi, rfl⟩ := h.active u (act u hu lu)
    obtain ⟨j, hj, rfl⟩ := h.active v (act v hv lv)
    obtain ⟨k, hk, rfl⟩ := h.active w (act w hw lw)
    obtain ⟨s, hs, hst⟩ := triples_hit _ (triples_fact i hi j hj ((ho i hi j hj).1 o1) k hk
      ((ho i hi k hk).1 o2) ((ho j hj k hk).1 o3))
    refine ⟨l s, ?_, Or.inl ⟨s, hs, rfl⟩⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hst ⊢
    rcases hst with rfl | rfl | rfl <;> simp

end FifteenActive
