import ElevenRays.Cycles
import CosineField.Controls

/-!
# Section 5 of 070c: ten rays are not enough

The ten lines through opposite vertices of a regular dodecahedron, `φ = (1+√5)/2`: (1,±1,±1) and the cyclic permutations of (0, φ-1, ±φ); the second placement replaces √5 by -√5.
-/

open scoped InnerProductSpace
open TriangleRules
open CosineField hiding Congruent

namespace ElevenRays

/-- The number `(a + b s) / 2`; for `s = √5` or `s = -√5`. -/
noncomputable def half (s : ℝ) (z : ℤ × ℤ) : ℝ := (z.1 + z.2 * s) / 2

/-- Twice the coordinates of the ten rays, `(a, b)` for `a + b√5`: `φ = (1,1)/2`, `φ - 1 = (-1,1)/2`. -/
def tenZ : Fin 10 → Fin 3 → ℤ × ℤ :=
  ![![(2, 0), (2, 0), (2, 0)], ![(2, 0), (2, 0), (-2, 0)], ![(2, 0), (-2, 0), (2, 0)], ![(2, 0), (-2, 0), (-2, 0)],
    ![(0, 0), (-1, 1), (1, 1)], ![(0, 0), (-1, 1), (-1, -1)], ![(1, 1), (0, 0), (-1, 1)], ![(-1, -1), (0, 0), (-1, 1)], ![(-1, 1), (1, 1), (0, 0)], ![(-1, 1), (-1, -1), (0, 0)]]

/-- The ten rays with `s` in place of `√5`. -/
noncomputable def tenWith (s : ℝ) (v : Fin 10) : E := !₂[half s (tenZ v 0), half s (tenZ v 1), half s (tenZ v 2)]

/-- **The ten rays of the dodecahedron.** -/
noncomputable def dodec : Fin 10 → E := tenWith √5

/-- **The conjugate placement**: `-√5` in place of `√5`. -/
noncomputable def dodec' : Fin 10 → E := tenWith (-√5)

/-- In coordinates with `φ`, as in the text. -/
theorem dodec_text : let φ : ℝ := (1 + √5) / 2
    dodec = ![!₂[1, 1, 1], !₂[1, 1, -1], !₂[1, -1, 1], !₂[1, -1, -1], !₂[0, φ - 1, φ], !₂[0, φ - 1, -φ], !₂[φ, 0, φ - 1], !₂[-φ, 0, φ - 1], !₂[φ - 1, φ, 0], !₂[φ - 1, -φ, 0]] := by
  intro φ
  have e : ∀ a b c a' b' c' : ℝ, a = a' → b = b' → c = c' → (!₂[a, b, c] : E) = !₂[a', b', c'] := by rintro a b c _ _ _ rfl rfl rfl; rfl
  ext1 v
  fin_cases v <;> refine e _ _ _ _ _ _ ?_ ?_ ?_ <;> simp [half, tenZ, φ] <;> ring

/-- Inner products times 4, `(a, b)` for `a + b√5`. -/
def dotZ (v w : Fin 10) : ℤ × ℤ :=
  (∑ i, ((tenZ v i).1 * (tenZ w i).1 + 5 * ((tenZ v i).2 * (tenZ w i).2)), ∑ i, ((tenZ v i).1 * (tenZ w i).2 + (tenZ v i).2 * (tenZ w i).1))

theorem inner_ten {s : ℝ} (hs : s ^ 2 = 5) (v w : Fin 10) : ⟪tenWith s v, tenWith s w⟫_ℝ = ((dotZ v w).1 + (dotZ v w).2 * s) / 4 := by
  simp only [tenWith, half, dotZ, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  linear_combination ((tenZ v 0).2 * (tenZ w 0).2 + (tenZ v 1).2 * (tenZ w 1).2 + (tenZ v 2).2 * (tenZ w 2).2 : ℝ) / 4 * hs

/-- All vectors have squared length three; inner products of different ones are `±1` or `±√5`. -/
theorem dot_table : (∀ v, dotZ v v = (12, 0)) ∧ ∀ v w, v ≠ w → dotZ v w ∈ [((4 : ℤ), (0 : ℤ)), (-4, 0), (0, 4), (0, -4)] := by decide +kernel

theorem five_sq : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
theorem five_sq' : (-√(5 : ℝ)) ^ 2 = 5 := by rw [neg_sq, five_sq]

section
variable {s : ℝ} (hs : s ^ 2 = 5)
include hs

theorem ten_norm (v : Fin 10) : ‖tenWith s v‖ ^ 2 = 3 := by
  rw [← real_inner_self_eq_norm_sq, inner_ten hs, dot_table.1]; norm_num

theorem ten_ne (v : Fin 10) : tenWith s v ≠ 0 := fun h => by have := ten_norm hs v; rw [h] at this; norm_num at this

/-- The squared cosines are 1/9 and 5/9, whatever the sign of the root. -/
theorem ten_cosSq {v w : Fin 10} (vw : v ≠ w) : cosSq (tenWith s v) (tenWith s w) = if (dotZ v w).2 = 0 then 1 / 9 else 5 / 9 := by
  unfold cosSq
  rw [ten_norm hs, ten_norm hs, inner_ten hs]
  have := dot_table.2 v w vw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with e | e | e | e <;> rw [e] <;> simp <;> [norm_num; norm_num; skip; skip] <;> field_simp <;> linarith

theorem ten_self (v : Fin 10) : cosSq (tenWith s v) (tenWith s v) = 1 := by
  unfold cosSq; rw [real_inner_self_eq_norm_sq, ten_norm hs]; norm_num

theorem ten_rays : BowTies.IsRays (tenWith s) := ⟨ten_ne hs, fun v w vw r hr => by
  have := (cosSq_eq_one (ten_ne hs v) (ten_ne hs w)).2 ⟨r, hr⟩
  rw [ten_cosSq hs vw] at this
  split_ifs at this <;> norm_num at this⟩

/-- **No three rays are coplanar.** -/
theorem ten_plane {a b c : Fin 10} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {n : E} (n0 : n ≠ 0) (h1 : ⟪n, tenWith s a⟫_ℝ = 0) (h2 : ⟪n, tenWith s b⟫_ℝ = 0) (h3 : ⟪n, tenWith s c⟫_ℝ = 0) : False := by
  have ne := ten_ne hs
  have z : ∀ v, ⟪n, tenWith s v⟫_ℝ = 0 → ⟪n, unit (tenWith s) v⟫_ℝ = 0 := fun v h => (unit_plane ne (fun _ => n) 0 v).2 h
  have d := (gram_det (unit_self (ne a)) (unit_self (ne b)) (unit_self (ne c))).1 ⟨n, n0, z a h1, z b h2, z c h3⟩
  have q1 := unit_sq (tenWith s) a b; have q2 := unit_sq (tenWith s) b c; have q3 := unit_sq (tenWith s) c a
  rw [ten_cosSq hs ab] at q1; rw [ten_cosSq hs bc] at q2; rw [ten_cosSq hs ac.symm] at q3
  revert d q1 q2 q3
  generalize ⟪unit (tenWith s) a, unit (tenWith s) b⟫_ℝ = p; generalize ⟪unit (tenWith s) b, unit (tenWith s) c⟫_ℝ = q; generalize ⟪unit (tenWith s) c, unit (tenWith s) a⟫_ℝ = r
  intro d q1 q2 q3
  have m : (1 - p ^ 2 - q ^ 2 - r ^ 2) ^ 2 = 4 * (p ^ 2 * q ^ 2 * r ^ 2) := by linear_combination (1 - p ^ 2 - q ^ 2 - r ^ 2 - 2 * (p * q * r)) * d
  rw [q1, q2, q3] at m
  split_ifs at m <;> norm_num at m

/-- **Three planes contain at most six of the ten rays.** -/
theorem ten_planes (n : Fin 3 → E) (n0 : ∀ i, n i ≠ 0) (F : Finset (Fin 10)) (h : ∀ v ∈ F, ∃ i, ⟪n i, tenWith s v⟫_ℝ = 0) : F.card ≤ 6 := by
  classical
  have c : ∀ i, (F.filter fun v => ⟪n i, tenWith s v⟫_ℝ = 0).card ≤ 2 := fun i => by
    by_contra k
    obtain ⟨a, ha, b, hb, d, hd, ab, ad, bd⟩ := Finset.two_lt_card.1 (not_le.1 k)
    exact ten_plane hs ab ad bd (n0 i) (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2 (Finset.mem_filter.1 hd).2
  have cov : F ⊆ Finset.univ.biUnion fun i => F.filter fun v => ⟪n i, tenWith s v⟫_ℝ = 0 := fun v hv => by
    obtain ⟨i, hi⟩ := h v hv
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨hv, hi⟩⟩
  have := (Finset.card_le_card cov).trans (Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ 2 fun i _ => c i))
  simpa using this

theorem ten_not_exceptional : ¬Exceptional (tenWith s) := fun ⟨e, he⟩ => by
  have := ten_planes hs e (fun i => he.frame.ne_zero i) Finset.univ fun v _ => he.cover v
  simp at this

/-- The signed product of (1,1,1), (1,1,-1), (0,φ-1,φ). -/
theorem ten_tri : SignField.tri (tenWith s 0) (tenWith s 1) (tenWith s 4) = -s / 27 := by
  unfold SignField.tri
  rw [ten_norm hs, ten_norm hs, ten_norm hs, inner_ten hs, inner_ten hs, inner_ten hs, show dotZ 0 1 = (4, 0) by decide +kernel, show dotZ 1 4 = (-4, 0) by decide +kernel, show dotZ 4 0 = (0, 4) by decide +kernel]
  push_cast; ring

end

/-- **Sharpness.**  Ten rays, not exceptional, with a second placement with the same squared cosines that is not congruent.  So eleven cannot be replaced by ten. -/
theorem ten_not_enough : BowTies.IsRays dodec ∧ BowTies.IsRays dodec' ∧ SameCosines dodec dodec' ∧ ¬Congruent dodec dodec' ∧ ¬Exceptional dodec := by
  refine ⟨ten_rays five_sq, ten_rays five_sq', fun v w => ?_, fun c => ?_, ten_not_exceptional five_sq⟩
  · by_cases vw : v = w
    · subst vw; exact (ten_self five_sq' v).trans (ten_self five_sq v).symm
    · exact (ten_cosSq five_sq' vw).trans (ten_cosSq five_sq vw).symm
  · have := congruent_tri c 0 1 4
    change SignField.tri (tenWith (-√5) 0) (tenWith (-√5) 1) (tenWith (-√5) 4) = SignField.tri (tenWith √5 0) (tenWith √5 1) (tenWith √5 4) at this
    rw [ten_tri five_sq', ten_tri five_sq] at this
    have p : 0 < √(5 : ℝ) := by positivity
    linarith

open CosineField.Examples (Q mem_Q Q_le not_mem_Q)

/-- **The fields**: the squared cosines are rational, the cyclic products generate `ℚ(√5)`, of degree two. -/
theorem ten_fields : cosField dodec = Q ∧ Fields.coordField dodec = adjoinTwo Q √5 1 ∧ Q.relfinrank (Fields.coordField dodec) = 2 := by
  have n0 : ∀ v, dodec v ≠ 0 := ten_ne five_sq
  have e2 : Fields.coordField dodec = adjoinTwo Q √5 1 := by
    apply le_antisymm
    · have g : ∀ v w, ⟪dodec v, dodec w⟫_ℝ ∈ adjoinTwo Q √5 1 := fun v w => by
        have r : ∀ q : ℚ, (q : ℝ) ∈ adjoinTwo Q √5 1 := fun q => SubfieldClass.ratCast_mem _ q
        rw [show ⟪dodec v, dodec w⟫_ℝ = _ from inner_ten five_sq v w]
        have := Subfield.add_mem _ (r ((dotZ v w).1 / 4)) (Subfield.mul_mem _ (r ((dotZ v w).2 / 4)) (Subfield.subset_closure (Or.inr (Or.inl rfl)) : √5 ∈ adjoinTwo Q √5 1))
        push_cast at this
        convert this using 1; ring
      refine Subfield.closure_le.2 ?_
      rintro r ⟨a, l, rfl⟩
      have w : ∀ (l : List (Fin 10)) a, Fields.walkProd dodec a l ∈ adjoinTwo Q √5 1 := fun l => by
        induction l with
        | nil => exact fun a => Subfield.one_mem _
        | cons b l ih => exact fun a => Subfield.mul_mem _ (Subfield.div_mem _ (g a b) (g b b)) (ih b)
      exact w _ _
    · refine Subfield.closure_le.2 ?_
      rintro r (hr | hr | hr)
      · exact Q_le _ hr
      · have t := tri_mem n0 0 1 4
        rw [show SignField.tri (dodec 0) (dodec 1) (dodec 4) = _ from ten_tri five_sq] at t
        have := Subfield.mul_mem _ (SubfieldClass.ratCast_mem (Fields.coordField dodec) (-27)) t
        rw [hr]
        change √5 ∈ Fields.coordField dodec
        rwa [show ((-27 : ℚ) : ℝ) * (-√5 / 27) = √5 by push_cast; ring] at this
      · rw [Set.mem_singleton_iff.1 hr]; exact Subfield.one_mem _
  refine ⟨le_antisymm (Subfield.closure_le.2 ?_) (Q_le _), e2, ?_⟩
  · rintro r ⟨v, w, rfl⟩
    change cosSq (tenWith √5 v) (tenWith √5 w) ∈ Q
    by_cases vw : v = w
    · subst vw; rw [ten_self five_sq]; exact Q.one_mem
    · rw [ten_cosSq five_sq vw]
      split_ifs
      exacts [⟨1 / 9, by simp⟩, ⟨5 / 9, by simp⟩]
  · rw [e2]
    refine degree_two ?_ (not_mem_Q ?_) Q.one_mem
    · rw [five_sq]; exact ⟨5, by simp⟩
    · have := (show Nat.Prime 5 by norm_num).irrational_sqrt; exact_mod_cast this

end ElevenRays
