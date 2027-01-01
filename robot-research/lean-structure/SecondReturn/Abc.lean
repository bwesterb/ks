import SecondReturn.Tests
import ThreeProjections.Fill

/-! # Dropping the three blockers (064zd, 064zf) for the word `R(C,A,E)` -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes

namespace SecondReturn

theorem nodup_three (l : List (Fin 3)) (n : l ≠ []) (d : l.Nodup) : (∃ i, l = [i]) ∨ (∃ i j, i ≠ j ∧ l = [i, j]) ∨ ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ l = [i, j, k] := by
  have h := d.length_le_card
  rw [Fintype.card_fin] at h
  match l, n, d, h with
  | [i], _, _, _ => exact Or.inl ⟨i, rfl⟩
  | [i, j], _, d, _ => exact Or.inr (Or.inl ⟨i, j, by simpa using d, rfl⟩)
  | [i, j, k], _, d, _ => exact Or.inr (Or.inr ⟨i, j, k, by simp at d; tauto, by simp at d; tauto, by simp at d; tauto, rfl⟩)
  | _ :: _ :: _ :: _ :: _, _, _, h => simp at h; omega

open ThreeProjections Extension in
/-- **All words in different letters** for two prescribed rays when `P₀ X`, `P₁ Y`, `P₂ Y` are common normals: six products are left (064zn1, section 3). -/
theorem words_two {C H : Fin 3 → E} (T : Tri C H) {X Y : E} (gX : Good C H X) (gY : Good C H Y) (aX : ∃ (r : ℝ) (j : Fin 3), 0 < r ∧ Widening.proj (C 0) X = r • H j) (aY : ∀ i, i ≠ 0 → ∃ (r : ℝ) (j : Fin 3), 0 < r ∧ Widening.proj (C i) Y = r • H j)
    (s1 : 0 < ⟪Widening.proj (C 0) Y, Widening.proj (C 1) X⟫_ℝ) (s2 : 0 < ⟪Widening.proj (C 0) Y, Widening.proj (C 2) X⟫_ℝ) (s3 : 0 < ⟪Widening.proj (C 1) X, Widening.proj (C 2) X⟫_ℝ)
    (s4 : 0 < ⟪Widening.proj (C 1) (Widening.proj (C 0) Y), Widening.proj (C 2) X⟫_ℝ) (s5 : 0 < ⟪Widening.proj (C 2) (Widening.proj (C 0) Y), Widening.proj (C 1) X⟫_ℝ) (s6 : 0 < ⟪Widening.proj (C 1) X, Widening.proj (C 0) (Widening.proj (C 2) X)⟫_ℝ) :
    ∀ U ∈ ({X, Y} : Set E), ∀ V ∈ ({X, Y} : Set E), ∀ l : List (Fin 3), l ≠ [] → l.Nodup → 0 < ⟪V, pr C l U⟫_ℝ := by
  have sw : ∀ c x y : E, ⟪Widening.proj c x, y⟫_ℝ = ⟪x, Widening.proj c y⟫_ℝ := fun c x y => by rw [(adj _ _ _).1, (adj _ _ _).2]
  have co : ∀ x y : E, ⟪x, y⟫_ℝ = ⟪y, x⟫_ℝ := fun x y => real_inner_comm y x
  have ab : ∀ {U V : E} {i : Fin 3}, (∃ (r : ℝ) (j : Fin 3), 0 < r ∧ Widening.proj (C i) U = r • H j) → Good C H V → 0 < ⟪V, Widening.proj (C i) U⟫_ℝ := fun {U V i} ⟨r, j, r0, e⟩ g => by
    rw [e, real_inner_smul_right]; exact mul_pos r0 (g j).1
  have idem : ∀ i x, Widening.proj (C i) (Widening.proj (C i) x) = Widening.proj (C i) x := fun i x => by
    have := perp_proj (T.unit i) x
    nth_rw 1 [Widening.proj]; rw [this, zero_smul, sub_zero]
  have sq : ∀ {U : E} (i : Fin 3), Good C H U → 0 < ⟪U, Widening.proj (C i) U⟫_ℝ := fun {U} i g => by
    rw [← idem, ← sw]; refine real_inner_self_pos.2 fun e => ?_
    have := (T.good g i i).1; rw [e, inner_zero_left] at this; exact lt_irrefl _ this
  have gP := fun {U : E} (i : Fin 3) (g : Good C H U) => T.good g i
  have t12 : ∀ i : Fin 3, i ≠ 0 → i = 1 ∨ i = 2 := by decide
  -- the two kinds of words that end at a common normal
  have XX : ∀ l : List (Fin 3), l ≠ [] → l.Nodup → 0 < ⟪X, pr C l X⟫_ℝ := fun l n d => by
    rcases nodup_three l n d with ⟨i, rfl⟩ | ⟨i, j, ij, rfl⟩ | ⟨i, j, k, ij, ik, jk, rfl⟩ <;> simp only [pr]
    · exact sq i gX
    · by_cases j0 : j = 0
      · rw [← sw]; subst j0; exact ab aX (gP _ gX)
      by_cases i0 : i = 0
      · rw [← sw, co]; subst i0; exact ab aX (gP _ gX)
      rw [← sw]
      rcases t12 i i0 with rfl | rfl <;> rcases t12 j j0 with rfl | rfl
      exacts [(ij rfl).elim, s3, by rw [co]; exact s3, (ij rfl).elim]
    · by_cases k0 : k = 0
      · rw [← sw, ← sw]; subst k0; exact ab aX (gP _ (gP _ gX))
      by_cases i0 : i = 0
      · rw [← sw, co]; subst i0; exact ab aX (gP _ (gP _ gX))
      have j0 : j = 0 := (by decide : ∀ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ k ≠ 0 ∧ i ≠ 0 → j = 0) i j k ⟨ij, ik, jk, k0, i0⟩
      subst j0; rw [← sw]
      rcases t12 i i0 with rfl | rfl <;> rcases t12 k k0 with rfl | rfl
      exacts [(ik rfl).elim, s6, by rw [← sw, co]; exact s6, (ik rfl).elim]
  have YY : ∀ l : List (Fin 3), l ≠ [] → l.Nodup → 0 < ⟪Y, pr C l Y⟫_ℝ := fun l n d => by
    rcases nodup_three l n d with ⟨i, rfl⟩ | ⟨i, j, ij, rfl⟩ | ⟨i, j, k, ij, ik, jk, rfl⟩ <;> simp only [pr]
    · exact sq i gY
    · by_cases j0 : j = 0
      · rw [← sw, co]; exact ab (aY i fun e => ij (by rw [e, j0])) (gP _ gY)
      rw [← sw]; exact ab (aY j j0) (gP _ gY)
    · by_cases k0 : k = 0
      · rw [← sw, co]; exact ab (aY i fun e => ik (by rw [e, k0])) (gP _ (gP _ gY))
      rw [← sw, ← sw]; exact ab (aY k k0) (gP _ (gP _ gY))
  have YX : ∀ l : List (Fin 3), l ≠ [] → l.Nodup → 0 < ⟪Y, pr C l X⟫_ℝ := fun l n d => by
    rcases nodup_three l n d with ⟨i, rfl⟩ | ⟨i, j, ij, rfl⟩ | ⟨i, j, k, ij, ik, jk, rfl⟩ <;> simp only [pr]
    · by_cases i0 : i = 0
      · subst i0; exact ab aX gY
      rw [← sw, co]; exact ab (aY i i0) gX
    · by_cases i0 : i = 0
      · subst i0; rw [← sw]; rcases t12 j ij.symm with rfl | rfl
        exacts [s1, s2]
      rw [← sw, co]; exact ab (aY i i0) (gP _ gX)
    · by_cases i0 : i = 0
      · subst i0; rw [← sw, ← sw]; rcases t12 j ij.symm with rfl | rfl <;> rcases t12 k ik.symm with rfl | rfl
        exacts [(jk rfl).elim, s4, s5, (jk rfl).elim]
      rw [← sw, co]; exact ab (aY i i0) (gP _ (gP _ gX))
  have rev : ∀ l : List (Fin 3), l ≠ [] → l.Nodup → ∃ l' : List (Fin 3), l' ≠ [] ∧ l'.Nodup ∧ ⟪X, pr C l Y⟫_ℝ = ⟪Y, pr C l' X⟫_ℝ := fun l n d => by
    rcases nodup_three l n d with ⟨i, rfl⟩ | ⟨i, j, ij, rfl⟩ | ⟨i, j, k, ij, ik, jk, rfl⟩
    · exact ⟨[i], n, d, by simp only [pr]; rw [← sw, co]⟩
    · exact ⟨[j, i], by simp, by simp [ij.symm], by simp only [pr]; rw [← sw, ← sw, co]⟩
    · exact ⟨[k, j, i], by simp, by simp [ij.symm, ik.symm, jk.symm], by simp only [pr]; rw [← sw, ← sw, ← sw, co]⟩
  rintro U (rfl | rfl) V (rfl | rfl) l n d
  · exact XX l n d
  · exact YX l n d
  · obtain ⟨l', n', d', e⟩ := rev l n d
    rw [e]; exact YX l' n' d'
  · exact YY l n d

open ThreeProjections in
/-- **Drop the three blockers and keep D, E**, with the centres themselves and products without roots. -/
theorem three_blockers {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ single z ax) {c H : Fin 3 → E} (hc : ∀ i, x (z (![0, 1, 2] i)) = c i)
    (dual : ∀ i j, i ≠ j → ⟪c i, H j⟫_ℝ = 0) (dpos : ∀ i, 0 < ⟪c i, H i⟫_ℝ) (pos : ∀ i j, i ≠ j → 0 < ⟪H i, H j⟫_ℝ) {X Y : E} {ε ε' : ℝ} (e0 : ε ≠ 0) (e0' : ε' ≠ 0) (hX : X = ε • x (z 3)) (hY : Y = ε' • x (z 4))
    (gX : ∀ i, 0 < ⟪X, H i⟫_ℝ ∧ 0 < ⟪X, pj (c i) (H i)⟫_ℝ) (gY : ∀ i, 0 < ⟪Y, H i⟫_ℝ ∧ 0 < ⟪Y, pj (c i) (H i)⟫_ℝ) (aX : ∃ (r : ℝ) (j : Fin 3), 0 < r ∧ pj (c 0) X = r • H j) (aY : ∀ i, i ≠ 0 → ∃ (r : ℝ) (j : Fin 3), 0 < r ∧ pj (c i) Y = r • H j)
    (s1 : 0 < ⟪pj (c 0) Y, pj (c 1) X⟫_ℝ) (s2 : 0 < ⟪pj (c 0) Y, pj (c 2) X⟫_ℝ) (s3 : 0 < ⟪pj (c 1) X, pj (c 2) X⟫_ℝ)
    (s4 : 0 < ⟪pj (c 1) (pj (c 0) Y), pj (c 2) X⟫_ℝ) (s5 : 0 < ⟪pj (c 2) (pj (c 0) Y), pj (c 1) X⟫_ℝ) (s6 : 0 < ⟪pj (c 1) X, pj (c 0) (pj (c 2) X)⟫_ℝ) : False := by
  have hx := k.sys.rays
  have cne : ∀ i, c i ≠ 0 := fun i e => by have := dpos i; rw [e, inner_zero_left] at this; exact lt_irrefl _ this
  have cn : ∀ i, 0 < ‖c i‖ := fun i => norm_pos_iff.2 (cne i)
  have Hne : ∀ i, H i ≠ 0 := fun i e => by have := dpos i; rw [e, inner_zero_right] at this; exact lt_irrefl _ this
  let C : Fin 3 → E := fun i => ThreeSquares.nz (c i)
  let K : Fin 3 → E := fun i => (‖c i‖ / ⟪c i, H i⟫_ℝ) • H i
  have Ce : ∀ i, C i = (‖c i‖)⁻¹ • c i := fun i => by simp [C, ThreeSquares.nz]
  have cc : ∀ i j : Fin 3, i ≠ j → (![0, 1, 2] i : Fin 5) ≠ ![0, 1, 2] j := by decide
  have rp : ∀ i, 0 < ‖c i‖ / ⟪c i, H i⟫_ℝ := fun i => div_pos (cn i) (dpos i)
  have pr1 : ∀ i v, Widening.proj (C i) v = (‖c i‖ ^ 2)⁻¹ • pj (c i) v := fun i v => by
    unfold Widening.proj pj; rw [Ce, real_inner_smul_left, real_inner_self_eq_norm_sq, smul_sub, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 (cn i).ne'), one_smul]
    congr 2; field_simp
  have np : ∀ i, 0 < (‖c i‖ ^ 2)⁻¹ := fun i => inv_pos.2 (pow_pos (cn i) 2)
  have pjs' : ∀ i (r : ℝ) v, pj (c i) (r • v) = r • pj (c i) v := fun i r v => by unfold pj; rw [real_inner_smul_right]; module
  have T : Tri C K := by
    refine ⟨fun i => ThreeSquares.norm_nz (cne i), fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · change ⟪C i, (‖c j‖ / ⟪c j, H j⟫_ℝ) • H j⟫_ℝ = _
      rw [Ce, real_inner_smul_left, real_inner_smul_right]
      split_ifs with e
      · subst e; have := (dpos i).ne'; have := (cn i).ne'; field_simp
      · rw [dual i j e]; ring
    · change 0 < ⟪(‖c i‖ / ⟪c i, H i⟫_ℝ) • H i, (‖c j‖ / ⟪c j, H j⟫_ℝ) • H j⟫_ℝ
      rw [real_inner_smul_left, real_inner_smul_right]
      refine mul_pos (rp i) (mul_pos (rp j) ?_)
      by_cases e : i = j
      · subst e; exact real_inner_self_pos.2 (Hne i)
      · exact pos i j e
    · rw [Ce i, Ce j, real_inner_smul_left, real_inner_smul_right]
      refine mul_ne_zero (inv_ne_zero (cn i).ne') (mul_ne_zero (inv_ne_zero (cn j).ne') ?_)
      by_cases e : i = j
      · subst e; exact (real_inner_self_pos.2 (cne i)).ne'
      · rw [← hc, ← hc]; exact k.non _ _ (cc i j e)
  have G : ∀ U : E, (∀ i, 0 < ⟪U, H i⟫_ℝ ∧ 0 < ⟪U, pj (c i) (H i)⟫_ℝ) → Good C K U := fun U g i => by
    refine ⟨?_, ?_⟩
    · change 0 < ⟪U, (‖c i‖ / ⟪c i, H i⟫_ℝ) • H i⟫_ℝ; rw [real_inner_smul_right]; exact mul_pos (rp i) (g i).1
    · rw [pr1]; change 0 < ⟪U, (‖c i‖ ^ 2)⁻¹ • pj (c i) ((‖c i‖ / ⟪c i, H i⟫_ℝ) • H i)⟫_ℝ
      rw [pjs', real_inner_smul_right, real_inner_smul_right]; exact mul_pos (np i) (mul_pos (rp i) (g i).2)
  have A : ∀ i U, (∃ (r : ℝ) (j : Fin 3), 0 < r ∧ pj (c i) U = r • H j) → ∃ (r : ℝ) (j : Fin 3), 0 < r ∧ Widening.proj (C i) U = r • K j := fun i U ⟨r, j, r0, e⟩ =>
    ⟨(‖c i‖ ^ 2)⁻¹ * r * (‖c j‖ / ⟪c j, H j⟫_ℝ)⁻¹, j, mul_pos (mul_pos (np i) r0) (inv_pos.2 (rp j)), by
      rw [pr1, e]; change _ = _ • ((‖c j‖ / ⟪c j, H j⟫_ℝ) • H j); rw [smul_smul, smul_smul, mul_assoc _ _ (‖c j‖ / _), inv_mul_cancel₀ (rp j).ne', mul_one]⟩
  have W := words_two T (G X gX) (G Y gY) (A 0 X aX) (fun i i0 => A i Y (aY i i0))
    (by rw [pr1, pr1, real_inner_smul_left, real_inner_smul_right]; exact mul_pos (np _) (mul_pos (np _) s1))
    (by rw [pr1, pr1, real_inner_smul_left, real_inner_smul_right]; exact mul_pos (np _) (mul_pos (np _) s2))
    (by rw [pr1, pr1, real_inner_smul_left, real_inner_smul_right]; exact mul_pos (np _) (mul_pos (np _) s3))
    (by rw [pr1, pr1, pr1, pjs', real_inner_smul_left, real_inner_smul_left, real_inner_smul_right]; exact mul_pos (np _) (mul_pos (np _) (mul_pos (np _) s4)))
    (by rw [pr1, pr1, pr1, pjs', real_inner_smul_left, real_inner_smul_left, real_inner_smul_right]; exact mul_pos (np _) (mul_pos (np _) (mul_pos (np _) s5)))
    (by rw [pr1, pr1, pr1, pjs', real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]; exact mul_pos (np _) (mul_pos (np _) (mul_pos (np _) s6)))
  have SS : ∀ U ∈ ({X, Y} : Set E), ∀ V ∈ ({X, Y} : Set E), ⟪V, U⟫_ℝ ≠ 0 := by
    have XY : ⟪X, Y⟫_ℝ ≠ 0 := by
      rw [hX, hY, real_inner_smul_left, real_inner_smul_right]; exact mul_ne_zero e0 (mul_ne_zero e0' (k.non 3 4 (by decide)))
    have Xn : X ≠ 0 := fun e => by have := (gX 0).1; rw [e, inner_zero_left] at this; exact lt_irrefl _ this
    have Yn : Y ≠ 0 := fun e => by have := (gY 0).1; rw [e, inner_zero_left] at this; exact lt_irrefl _ this
    rintro U (rfl | rfl) V (rfl | rfl)
    exacts [(real_inner_self_pos.2 Xn).ne', fun e => XY (isy e), XY, (real_inner_self_pos.2 Yn).ne']
  let w : Fin 3 → V := fun i => z (![0, 1, 2] i)
  let P : Set V := {z 3, z 4}
  have hP : NoRightAngle x P := by
    rintro _ (rfl | rfl) _ (rfl | rfl) n
    exacts [(n rfl).elim, k.non 3 4 (by decide), k.non 4 3 (by decide), (n rfl).elim]
  have offP : ∀ i, w i ∉ P := by
    rintro i (e | e)
    · exact k.inj _ _ ((by decide : ∀ i : Fin 3, (![0, 1, 2] i : Fin 5) ≠ 3) i) e
    · exact k.inj _ _ ((by decide : ∀ i : Fin 3, (![0, 1, 2] i : Fin 5) ≠ 4) i) e
  have ww : ∀ i j, ⟪x (w i), x (w j)⟫_ℝ ≠ 0 := fun i j => by
    by_cases e : i = j
    · subst e; exact (self_pos hx _).ne'
    · exact k.non _ _ (cc i j e)
  have L : Filled x w P := by
    refine FiveTools.lift hx ww hP offP fun K' k' a B => ?_
    have B' : Extension.Bases (fun y => C (k' y)) a := by
      have : (fun y => ThreeSquares.nz (x (w (k' y)))) = fun y => C (k' y) := by funext y; change ThreeSquares.nz (x (z (![0, 1, 2] (k' y)))) = ThreeSquares.nz (c (k' y)); rw [hc]
      rw [← this]; exact B
    obtain ⟨s, h1, h2⟩ := three_stars T SS (by rintro U (rfl | rfl); exacts [G _ gX, G _ gY]) W k' B'
    refine ⟨s, h1, ?_⟩
    rintro p (rfl | rfl) y' e
    · exact h2 X (Or.inl rfl) y' (by rw [hX, real_inner_smul_left, e, mul_zero])
    · exact h2 Y (Or.inr rfl) y' (by rw [hY, real_inner_smul_left, e, mul_zero])
  refine k.refute single_two L (fun n => ?_) (Or.inr ⟨fun i => ⟨![0, 1, 2] i, i, rfl, by fin_cases i <;> rfl⟩, 0, ?_⟩)
  · fin_cases n
    exacts [Or.inr ⟨0, rfl⟩, Or.inr ⟨1, rfl⟩, Or.inr ⟨2, rfl⟩, Or.inl (Or.inl rfl), Or.inl (Or.inr rfl)]
  · rintro p (rfl | rfl) e
    · have := (k.block 3 0).1 (isy e); revert this; decide
    · have := (k.block 4 0).1 (isy e); revert this; decide

variable {b u a t m z M : ℝ}

/-- **Drop A, B, C** for `0 < t < u` and `m ≤ -J/H` (064zn, section 4; tables 064zn1, section 3). -/
theorem Nin.abc (h : Nin b u a t (-m) z M) (t0 : 0 < t) (ut : t < u) (m0 : 0 < m) (z0 : 0 < z) (M0 : 0 < M) (q : b ^ 2 * t + u ≤ m * (1 + b ^ 2)) : False := by
  obtain ⟨hb, -, -, ht, hm, hz, Y, y, F, t₀, q', ax, k, y0, y1, y2, y3, y4, -⟩ := h
  obtain ⟨w, k', w5, -⟩ := FirstTypes.rescale k (fun n => if n = 1 then -1 else 1) (fun n => by split_ifs <;> norm_num)
  have b2 : 0 < b ^ 2 := by positivity
  have u0 : 0 < u := t0.trans ut
  have w0 : w (q' 0) = !₂[1, 0, 0] := by rw [w5, y0]; simp
  have w1 : w (q' 1) = !₂[-1, -b, 0] := by rw [w5, y1]; simp only [ite_true, smv]; exact v3 (by ring) (by ring) (by ring)
  have w2 : w (q' 2) = !₂[-(b * t), u, 1] := by rw [w5, y2]; simp
  have w3 : w (q' 3) = !₂[1, 0, b * m] := by rw [w5, y3]; simp
  have w4 : w (q' 4) = !₂[1, b, -(b * z)] := by rw [w5, y4]; simp
  obtain ⟨J, hJ⟩ : ∃ J, J = b ^ 2 * t + u := ⟨_, rfl⟩
  have J0 : 0 < J := by rw [hJ]; positivity
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = b ^ 2 * t ^ 2 + u ^ 2 := ⟨_, rfl⟩
  have Z0 : 0 < Z := by rw [hZ]; positivity
  have tu : 0 < u - t := sub_pos.2 ut
  have uzz : 0 < z - u := by linarith
  have pA : ∀ p r s : ℝ, pj (!₂[1, 0, 0] : E) !₂[p, r, s] = !₂[0, r, s] := fun p r s => by rw [pj3]; exact v3 (by ring) (by ring) (by ring)
  have pB : ∀ p r s : ℝ, pj (!₂[-1, -b, 0] : E) !₂[p, r, s] = !₂[b ^ 2 * p - b * r, r - b * p, (1 + b ^ 2) * s] := fun p r s => by rw [pj3]; exact v3 (by ring) (by ring) (by ring)
  have pC : ∀ p r s : ℝ, pj (!₂[-(b * t), u, 1] : E) !₂[p, r, s] = !₂[(1 + Z) * p + b * t * (-(b * t * p) + u * r + s), (1 + Z) * r - u * (-(b * t * p) + u * r + s), (1 + Z) * s - (-(b * t * p) + u * r + s)] := fun p r s => by rw [pj3, hZ]; exact v3 (by ring) (by ring) (by ring)
  have D2 : pj (!₂[-(b * t), u, 1] : E) !₂[1, 0, b * m] = !₂[1 + u ^ 2 + b ^ 2 * t * m, b * (t - m) * u, b * (m * Z + t)] := by rw [pC]; exact v3 (by rw [hZ]; ring) (by ring) (by ring)
  have E0 : pj (!₂[1, 0, 0] : E) !₂[-1, -b, b * z] = !₂[0, -b, b * z] := pA _ _ _
  have D1 : pj (!₂[-1, -b, 0] : E) !₂[1, 0, b * m] = !₂[b ^ 2, -b, (1 + b ^ 2) * (b * m)] := by rw [pB]; exact v3 (by ring) (by ring) (by ring)
  have f1 : 0 < (u - t) + z * Z := by positivity
  have f2 : 0 < m * Z + t := by positivity
  have f3 : 0 < z * t - u * t := by have := mul_pos uzz t0; linarith
  have f4 : 0 < u ^ 2 - u * t := by have := mul_pos u0 tu; linarith
  refine three_blockers k' (c := ![!₂[1, 0, 0], !₂[-1, -b, 0], !₂[-(b * t), u, 1]]) (H := ![!₂[b, -1, J], !₂[0, -1, u], !₂[0, 0, 1]]) (X := !₂[1, 0, b * m]) (Y := !₂[-1, -b, b * z]) (ε := 1) (ε' := -1) ?_ ?_ ?_ ?_ one_ne_zero (by norm_num) (by rw [w3, one_smul]) (by rw [w4, smv]; exact v3 (by ring) (by ring) (by ring)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i; exacts [w0, w1, w2]
  · intro i j n; fin_cases i <;> fin_cases j
    · exact (n rfl).elim
    · change ⟪(!₂[1, 0, 0] : E), !₂[0, -1, u]⟫_ℝ = 0; rw [ip3]; ring
    · change ⟪(!₂[1, 0, 0] : E), !₂[0, 0, 1]⟫_ℝ = 0; rw [ip3]; ring
    · change ⟪(!₂[-1, -b, 0] : E), !₂[b, -1, J]⟫_ℝ = 0; rw [ip3]; ring
    · exact (n rfl).elim
    · change ⟪(!₂[-1, -b, 0] : E), !₂[0, 0, 1]⟫_ℝ = 0; rw [ip3]; ring
    · change ⟪(!₂[-(b * t), u, 1] : E), !₂[b, -1, J]⟫_ℝ = 0; rw [ip3, hJ]; ring
    · change ⟪(!₂[-(b * t), u, 1] : E), !₂[0, -1, u]⟫_ℝ = 0; rw [ip3]; ring
    · exact (n rfl).elim
  · intro i; fin_cases i
    · change 0 < ⟪(!₂[1, 0, 0] : E), !₂[b, -1, J]⟫_ℝ; rw [ip3]; linarith
    · change 0 < ⟪(!₂[-1, -b, 0] : E), !₂[0, -1, u]⟫_ℝ; rw [ip3]; linarith
    · change 0 < ⟪(!₂[-(b * t), u, 1] : E), !₂[0, 0, 1]⟫_ℝ; rw [ip3]; linarith
  · have a1 : 0 < ⟪(!₂[b, -1, J] : E), !₂[0, -1, u]⟫_ℝ := by rw [ip3]; have := mul_pos J0 u0; linarith
    have a2 : 0 < ⟪(!₂[b, -1, J] : E), !₂[0, 0, 1]⟫_ℝ := by rw [ip3]; linarith
    have a3 : 0 < ⟪(!₂[0, -1, u] : E), !₂[0, 0, 1]⟫_ℝ := by rw [ip3]; linarith
    intro i j n; fin_cases i <;> fin_cases j
    exacts [(n rfl).elim, a1, a2, by rw [real_inner_comm]; exact a1, (n rfl).elim, a3, by rw [real_inner_comm]; exact a2, by rw [real_inner_comm]; exact a3, (n rfl).elim]
  · intro i; fin_cases i
    · change 0 < ⟪(!₂[1, 0, b * m] : E), !₂[b, -1, J]⟫_ℝ ∧ 0 < ⟪(!₂[1, 0, b * m] : E), pj !₂[1, 0, 0] !₂[b, -1, J]⟫_ℝ
      rw [pA, ip3, ip3]; exact ⟨by have : 0 < b * m * J := by positivity
                                   linarith, by have : 0 < b * m * J := by positivity
                                                linarith⟩
    · change 0 < ⟪(!₂[1, 0, b * m] : E), !₂[0, -1, u]⟫_ℝ ∧ 0 < ⟪(!₂[1, 0, b * m] : E), pj !₂[-1, -b, 0] !₂[0, -1, u]⟫_ℝ
      rw [pB, ip3, ip3]; have : 0 < b * m * u := by positivity
      have : 0 < b * m * ((1 + b ^ 2) * u) := by positivity
      exact ⟨by linarith, by linarith⟩
    · change 0 < ⟪(!₂[1, 0, b * m] : E), !₂[0, 0, 1]⟫_ℝ ∧ 0 < ⟪(!₂[1, 0, b * m] : E), pj !₂[-(b * t), u, 1] !₂[0, 0, 1]⟫_ℝ
      rw [pC, ip3, ip3]; have : 0 < b * m := by positivity
      have := mul_pos hb f2
      exact ⟨by linarith, by linarith⟩
  · intro i; fin_cases i
    · change 0 < ⟪(!₂[-1, -b, b * z] : E), !₂[b, -1, J]⟫_ℝ ∧ 0 < ⟪(!₂[-1, -b, b * z] : E), pj !₂[1, 0, 0] !₂[b, -1, J]⟫_ℝ
      rw [pA, ip3, ip3]; have : 0 < b * z * J := by positivity
      exact ⟨by linarith, by linarith⟩
    · change 0 < ⟪(!₂[-1, -b, b * z] : E), !₂[0, -1, u]⟫_ℝ ∧ 0 < ⟪(!₂[-1, -b, b * z] : E), pj !₂[-1, -b, 0] !₂[0, -1, u]⟫_ℝ
      rw [pB, ip3, ip3]; have : 0 < b * z * u := by positivity
      have : 0 < b * z * ((1 + b ^ 2) * u) := by positivity
      exact ⟨by linarith, by linarith⟩
    · change 0 < ⟪(!₂[-1, -b, b * z] : E), !₂[0, 0, 1]⟫_ℝ ∧ 0 < ⟪(!₂[-1, -b, b * z] : E), pj !₂[-(b * t), u, 1] !₂[0, 0, 1]⟫_ℝ
      rw [pC, ip3, ip3]; have : 0 < b * z := by positivity
      have := mul_pos hb f1
      exact ⟨by linarith, by linarith⟩
  · exact ⟨b * m, 2, by positivity, by change pj !₂[1, 0, 0] !₂[1, 0, b * m] = (b * m) • !₂[0, 0, 1]; rw [pA, smv]; exact v3 (by ring) (by ring) (by ring)⟩
  · intro i i0; fin_cases i
    · exact (i0 rfl).elim
    · exact ⟨(1 + b ^ 2) * (b * z), 2, by positivity, by change pj !₂[-1, -b, 0] !₂[-1, -b, b * z] = ((1 + b ^ 2) * (b * z)) • !₂[0, 0, 1]; rw [pB, smv]; exact v3 (by ring) (by ring) (by ring)⟩
    · refine ⟨(t + M) * b * J, 1, by positivity, ?_⟩
      change pj !₂[-(b * t), u, 1] !₂[-1, -b, b * z] = ((t + M) * b * J) • !₂[0, -1, u]
      rw [pC, smv, hZ, hJ, hz]; refine v3 ?_ ?_ ?_
      · linear_combination hm
      · linear_combination b * hm
      · linear_combination b * (t - u) * hm
  · change 0 < ⟪pj !₂[1, 0, 0] !₂[-1, -b, b * z], pj !₂[-1, -b, 0] !₂[1, 0, b * m]⟫_ℝ
    rw [E0, D1, ip3]; have : 0 < b * z * ((1 + b ^ 2) * (b * m)) := by positivity
    linarith
  · change 0 < ⟪pj !₂[1, 0, 0] !₂[-1, -b, b * z], pj !₂[-(b * t), u, 1] !₂[1, 0, b * m]⟫_ℝ
    rw [E0, D2, ip3]; have : 0 < b ^ 2 * (z * t - u * t + m * u + z * (m * Z)) := by positivity
    linarith
  · change 0 < ⟪pj !₂[-1, -b, 0] !₂[1, 0, b * m], pj !₂[-(b * t), u, 1] !₂[1, 0, b * m]⟫_ℝ
    rw [D1, D2, ip3]; have : 0 < b ^ 2 * (1 + (u ^ 2 - u * t) + b ^ 2 * t * m + m * u + (1 + b ^ 2) * m * (m * Z + t)) := by positivity
    linarith
  · change 0 < ⟪pj !₂[-1, -b, 0] (pj !₂[1, 0, 0] !₂[-1, -b, b * z]), pj !₂[-(b * t), u, 1] !₂[1, 0, b * m]⟫_ℝ
    rw [E0, D2, pB, ip3]; have : 0 < b ^ 2 * (1 + (u ^ 2 - u * t) + b ^ 2 * t * m + m * u + (1 + b ^ 2) * z * (m * Z + t)) := by positivity
    linarith
  · change 0 < ⟪pj !₂[-(b * t), u, 1] (pj !₂[1, 0, 0] !₂[-1, -b, b * z]), pj !₂[-1, -b, 0] !₂[1, 0, b * m]⟫_ℝ
    rw [E0, D1, pC, ip3]
    have i3 : 0 < b ^ 2 * (b ^ 2 * (t * M) + (1 + Z) + M * u + (1 + b ^ 2) * m * (u + z * Z)) := by positivity
    refine lt_of_lt_of_eq i3 (by rw [hz]; ring)
  · change 0 < ⟪pj !₂[-1, -b, 0] !₂[1, 0, b * m], pj !₂[1, 0, 0] (pj !₂[-(b * t), u, 1] !₂[1, 0, b * m])⟫_ℝ
    rw [D1, D2, pA, ip3]
    have i1 := mul_le_mul_of_nonneg_right q f2.le
    have i2 : 0 < b ^ 2 * (m * u + b ^ 2 * t * (m * Z + t) + u * (m * Z)) := by positivity
    have i3 := mul_le_mul_of_nonneg_left i1 b2.le
    linarith

end SecondReturn
