import RamseyTest.Colour

/-! # Section 3: from the failure of the common fit to at most sixteen points -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares

namespace RamseyTest

variable {D : Derivation ℚ ℝ ℝ}

/-- A vector in the span of a family is a combination of at most as many members as the dimension. -/
theorem few {α M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M] {T : Set α} {g : α → M} {t : M} (h : t ∈ Submodule.span ℝ (g '' T)) :
    ∃ F : Finset α, ↑F ⊆ T ∧ F.card ≤ Module.finrank ℝ M ∧ ∃ c : α → ℝ, ∑ a ∈ F, c a • g a = t := by
  classical
  rcases isEmpty_or_nonempty α with he | hne
  · rw [Set.eq_empty_of_isEmpty T, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at h
    exact ⟨∅, by simp, by simp, fun _ => 0, by simp [h]⟩
  obtain ⟨b, hb, sp, li⟩ := exists_linearIndependent ℝ (g '' T)
  have fin : b.Finite := li.setFinite
  haveI : Fintype b := fin.fintype
  have hc : fin.toFinset.card ≤ Module.finrank ℝ M := by
    have := li.fintype_card_le_finrank
    rwa [← Set.toFinset_card, ← Set.Finite.toFinset_eq_toFinset fin] at this
  have hb' : ∀ m ∈ b, ∃ a, a ∈ T ∧ g a = m := fun m hm => hb hm
  choose! p hp hg using hb'
  rw [← sp, ← fin.coe_toFinset, Submodule.mem_span_finset] at h
  obtain ⟨f, -, hf⟩ := h
  have inj : Set.InjOn p (fin.toFinset : Set M) := fun m hm n hn e => by
    have hm := fin.mem_toFinset.1 hm; have hn := fin.mem_toFinset.1 hn
    rw [← hg m hm, ← hg n hn, e]
  refine ⟨fin.toFinset.image p, ?_, Finset.card_image_le.trans hc, fun a => f (g a), ?_⟩
  · intro a ha
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    exact hp m (fin.mem_toFinset.1 hm)
  · rw [Finset.sum_image inj, ← hf]
    exact Finset.sum_congr rfl fun m hm => by simp only [hg m (fin.mem_toFinset.1 hm)]

/-- The ten rows of (5). -/
noncomputable def col10 (D : Derivation ℚ ℝ ℝ) (p : E) : Fin 10 → ℝ :=
  ![p 0 * p 0, p 1 * p 1, p 2 * p 2, p 1 * p 2, p 0 * p 2, p 0 * p 1, p 1 * D (p 2) - p 2 * D (p 1), p 2 * D (p 0) - p 0 * D (p 2), p 0 * D (p 1) - p 1 * D (p 0),
    D (p 0) ^ 2 + D (p 1) ^ 2 + D (p 2) ^ 2]

/-- The sixteen rows of (5) and (6). -/
noncomputable def col16 (D : Derivation ℚ ℝ ℝ) (p : E) : Fin 16 → ℝ :=
  ![p 0 * p 0, p 1 * p 1, p 2 * p 2, p 1 * p 2, p 0 * p 2, p 0 * p 1, p 1 * D (p 2) - p 2 * D (p 1), p 2 * D (p 0) - p 0 * D (p 2), p 0 * D (p 1) - p 1 * D (p 0),
    D (p 0) ^ 2 + D (p 1) ^ 2 + D (p 2) ^ 2, p 0, p 1, p 2, D (p 0), D (p 1), D (p 2)]

/-- **No common fit: the right side of (5) is in the span of the columns.** -/
theorem in_span {Y : Set E} (h : ¬∃ H : Matrix (Fin 3) (Fin 3) ℝ, H.IsSymm ∧ ∃ b, ∀ p ∈ Y, Fit D H b p) : (Pi.single 9 1 : Fin 10 → ℝ) ∈ Submodule.span ℝ (col10 D '' Y) := by
  by_contra n
  obtain ⟨f, f1, f2⟩ := Submodule.exists_le_ker_of_notMem n
  let c : Fin 10 → ℝ := fun i => f (Pi.single i 1)
  have fc : ∀ v : Fin 10 → ℝ, f v = ∑ i, v i * c i := fun v => by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (Pi.single i (v i) : Fin 10 → ℝ) = v i • Pi.single i 1 by rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul]; rfl
  have c9 : c 9 ≠ 0 := f1
  refine h ⟨!![-(c 0 / c 9), -(c 5 / (2 * c 9)), -(c 4 / (2 * c 9)); -(c 5 / (2 * c 9)), -(c 1 / c 9), -(c 3 / (2 * c 9)); -(c 4 / (2 * c 9)), -(c 3 / (2 * c 9)), -(c 2 / c 9)], ?_,
    !₂[-(c 6 / (2 * c 9)), -(c 7 / (2 * c 9)), -(c 8 / (2 * c 9))], fun p hp => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · have k : f (col10 D p) = 0 := f2 (Submodule.subset_span ⟨p, hp, rfl⟩)
    rw [fc] at k
    simp only [Fin.sum_univ_succ, col10] at k
    simp at k
    unfold Fit
    simp only [inner_eq, dv, cr, Fin.sum_univ_three]
    simp
    field_simp
    linear_combination (2 : ℝ) * k

/-- **At most sixteen points, at most ten directions** (section 3).  `Y` a set of unit vectors that contains `-p` with each `p`; no common fit on `Y`. -/
theorem exists_weights {Y : Set E} (unit : ∀ p ∈ Y, ‖p‖ = 1) (neg : ∀ p ∈ Y, -p ∈ Y) (h : ¬∃ H : Matrix (Fin 3) (Fin 3) ℝ, H.IsSymm ∧ ∃ b, ∀ p ∈ Y, Fit D H b p) :
    ∃ T : Finset E, ↑T ⊆ Y ∧ T.card ≤ 16 ∧ (∃ Q : Finset E, Q.card ≤ 10 ∧ ∀ p ∈ T, p ∈ Q ∨ -p ∈ Q) ∧ ∃ w, Weights D (fun p : T => (p : E)) w := by
  classical
  obtain ⟨Q, QY, Qc, c, hc⟩ := few (in_span h)
  rw [Module.finrank_fin_fun] at Qc
  have co : ∀ i, ∑ p ∈ Q, c p * col10 D p i = (Pi.single 9 1 : Fin 10 → ℝ) i := fun i => by rw [← hc]; simp [Finset.sum_apply]
  have sp : (Pi.single 9 1 : Fin 16 → ℝ) ∈ Submodule.span ℝ (col16 D '' {p | p ∈ Q ∨ -p ∈ Q}) := by
    have e : (Pi.single 9 1 : Fin 16 → ℝ) = ∑ p ∈ Q, ((c p / 2) • col16 D p + (c p / 2) • col16 D (-p)) := by
      ext i
      rw [Finset.sum_apply]
      have low : ∀ (j : Fin 10) (k : Fin 16), (∀ p : E, col16 D p k = col10 D p j) → (∀ p : E, col10 D (-p) j = col10 D p j) →
          (Pi.single 9 1 : Fin 16 → ℝ) k = (Pi.single 9 1 : Fin 10 → ℝ) j → (Pi.single 9 1 : Fin 16 → ℝ) k = ∑ p ∈ Q, ((c p / 2) • col16 D p + (c p / 2) • col16 D (-p)) k := fun j k h1 h2 h3 => by
        rw [h3, ← co j]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, h1, h1, h2, smul_eq_mul]; ring
      have high : ∀ k : Fin 16, (∀ p : E, col16 D (-p) k = -col16 D p k) → (Pi.single 9 1 : Fin 16 → ℝ) k = 0 → (Pi.single 9 1 : Fin 16 → ℝ) k =
          ∑ p ∈ Q, ((c p / 2) • col16 D p + (c p / 2) • col16 D (-p)) k := fun k h1 h2 => by
        rw [h2]; symm
        exact Finset.sum_eq_zero fun p _ => by rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, h1, smul_eq_mul, smul_eq_mul]; ring
      have even : ∀ j (p : E), col10 D (-p) j = col10 D p j := fun j p => by fin_cases j <;> simp [col10]
      fin_cases i
      exacts [low 0 0 (fun _ => rfl) (even 0) rfl, low 1 1 (fun _ => rfl) (even 1) rfl, low 2 2 (fun _ => rfl) (even 2) rfl, low 3 3 (fun _ => rfl) (even 3) rfl,
        low 4 4 (fun _ => rfl) (even 4) rfl, low 5 5 (fun _ => rfl) (even 5) rfl, low 6 6 (fun _ => rfl) (even 6) rfl, low 7 7 (fun _ => rfl) (even 7) rfl,
        low 8 8 (fun _ => rfl) (even 8) rfl, low 9 9 (fun _ => rfl) (even 9) (by simp), high 10 (fun p => rfl) rfl, high 11 (fun p => rfl) rfl, high 12 (fun p => rfl) rfl,
        high 13 (fun p => map_neg D _) rfl, high 14 (fun p => map_neg D _) rfl, high 15 (fun p => map_neg D _) rfl]
    rw [e]
    exact Submodule.sum_mem _ fun p hp => Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, Or.inl hp, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨-p, Or.inr (by rwa [neg_neg]), rfl⟩))
  obtain ⟨T, TQ, Tc, w, hw⟩ := few sp
  rw [Module.finrank_fin_fun] at Tc
  have TY : ↑T ⊆ Y := fun p hp => by
    rcases TQ hp with k | k
    · exact QY k
    · simpa using neg _ (QY k)
  have cw : ∀ i, ∑ p : T, w p * col16 D p i = (Pi.single 9 1 : Fin 16 → ℝ) i := fun i => by
    exact (Finset.sum_coe_sort T fun p => w p * col16 D p i).trans (by rw [← hw, Finset.sum_apply]; rfl)
  refine ⟨T, TY, Tc, ⟨Q, Qc, fun p hp => TQ hp⟩, fun p => w p, ?_⟩
  have sec : ∀ k l, ∑ p : T, w p * ((p : E) k * (p : E) l) = 0 := fun k l => by
    have flip : ∀ k l, ∑ p : T, w p * ((p : E) k * (p : E) l) = ∑ p : T, w p * ((p : E) l * (p : E) k) := fun k l =>
      Finset.sum_congr rfl fun p _ => by rw [mul_comm ((p : E) k)]
    fin_cases k <;> fin_cases l
    exacts [cw 0, cw 5, cw 4, (flip _ _).trans (cw 5), cw 1, cw 3, (flip _ _).trans (cw 4), (flip _ _).trans (cw 3), cw 2]
  refine ⟨?_, fun k => ?_, fun k => ?_, sec, fun k l => ?_, ?_⟩
  · have : ∀ p : T, w p = w p * ((p : E) 0 * (p : E) 0) + w p * ((p : E) 1 * (p : E) 1) + w p * ((p : E) 2 * (p : E) 2) := fun p => by
      have u := unit _ (TY p.2)
      have : ⟪(p : E), (p : E)⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, u, one_pow]
      rw [inner_eq] at this
      linear_combination (-(w p)) * this
    rw [Finset.sum_congr rfl fun p _ => this p, Finset.sum_add_distrib, Finset.sum_add_distrib, sec, sec, sec]; norm_num
  · fin_cases k
    exacts [cw 10, cw 11, cw 12]
  · fin_cases k
    exacts [cw 13, cw 14, cw 15]
  · have anti : ∀ k l, ∑ p : T, w p * ((p : E) k * D ((p : E) l) - (p : E) l * D ((p : E) k)) = 0 → ∑ p : T, w p * ((p : E) l * D ((p : E) k) - (p : E) k * D ((p : E) l)) = 0 := fun k l h => by
      rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← h]; exact Finset.sum_congr rfl fun p _ => by ring
    have self : ∀ k, ∑ p : T, w p * ((p : E) k * D ((p : E) k) - (p : E) k * D ((p : E) k)) = 0 := fun k => by simp
    fin_cases k <;> fin_cases l
    exacts [self 0, cw 8, anti _ _ (cw 7), anti _ _ (cw 8), self 1, cw 6, cw 7, anti _ _ (cw 6), self 2]
  · have k := cw 9
    rw [Pi.single_eq_same] at k
    rw [← k]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [speed, Fin.sum_univ_three]; rfl

end RamseyTest
