import SphericalMixtures.Strict
import SphericalMixtures.Rules

/-! # `V_D`, `W_D` and `d_D`; when `d_D = 0` -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares Finset
open SevenAndThree (RealRays)

namespace SphericalMixtures

theorem finrank_sym0 : Module.finrank ℝ sym0 ≤ 5 := by
  let f : sym0 →ₗ[ℝ] Fin 5 → ℝ :=
    { toFun := fun H => ![H.1 0 0, H.1 1 1, H.1 0 1, H.1 0 2, H.1 1 2]
      map_add' := fun H K => by ext i; fin_cases i <;> rfl
      map_smul' := fun r H => by ext i; fin_cases i <;> rfl }
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨H, hs, ht⟩ h
    have g := fun i => congrFun h i
    have g0 : H 0 0 = 0 := g 0
    have g1 : H 1 1 = 0 := g 1
    have g2 : H 0 1 = 0 := g 2
    have g3 : H 0 2 = 0 := g 3
    have g4 : H 1 2 = 0 := g 4
    have s : ∀ i j, H i j = H j i := fun i j => congrFun (congrFun hs j) i
    rw [Matrix.trace_fin_three] at ht
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> first | assumption | (rw [s]; assumption) | linarith
  simpa using LinearMap.finrank_le_finrank_of_injective inj

/-- The matrix with five given entries. -/
def five (a : Fin 5 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![a 0, a 2, a 3; a 2, a 1, a 4; a 3, a 4, -a 0 - a 1]

theorem finrank_sym0_ge : 5 ≤ Module.finrank ℝ sym0 := by
  have m : ∀ a, five a ∈ sym0 := fun a => ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, by simp [five, Matrix.trace_fin_three]⟩
  let f : (Fin 5 → ℝ) →ₗ[ℝ] sym0 :=
    { toFun := fun a => ⟨five a, m a⟩
      map_add' := fun a b => by
        apply Subtype.ext
        change five (a + b) = five a + five b
        ext i j; fin_cases i <;> fin_cases j <;> simp [five]; ring
      map_smul' := fun r a => by
        apply Subtype.ext
        change five (r • a) = r • five a
        ext i j; fin_cases i <;> fin_cases j <;> simp [five]; ring }
  have inj : Function.Injective f := by
    intro a b h
    have h' : five a = five b := congrArg Subtype.val h
    have g := fun i j => congrFun (congrFun h' i) j
    have g0 : a 0 = b 0 := g 0 0
    have g1 : a 1 = b 1 := g 1 1
    have g2 : a 2 = b 2 := g 0 1
    have g3 : a 3 = b 3 := g 0 2
    have g4 : a 4 = b 4 := g 1 2
    ext i; fin_cases i <;> assumption
  simpa using LinearMap.finrank_le_finrank_of_injective inj

section
variable {V : Type} [Fintype V] {x : V → E}

/-- `dim W_D ≤ 5`. -/
theorem finrank_variations : Module.finrank ℝ (variations x) ≤ 5 := (Submodule.finrank_mono inf_le_left).trans finrank_sym0

theorem defect_zero : defect x = 0 ↔ ∀ H ∈ sym0, readings x H ∈ face (orthGraph x) := by
  constructor
  · intro h H hH
    have : variations x = sym0 := Submodule.eq_of_le_of_finrank_le inf_le_left (by unfold defect at h; have := finrank_sym0; omega)
    rw [← this] at hH; exact hH.2
  · intro h
    have e : variations x = sym0 := le_antisymm inf_le_left fun H hH => ⟨hH, h H hH⟩
    have five := finrank_sym0_ge
    unfold defect; rw [e]; omega

variable {G : SimpleGraph V}

/-- The space `V_D` by coefficients. -/
theorem mem_face {v : V → ℝ} (h : v ∈ face G) : ∃ α : Finset V → ℝ, (∀ c, α c ≠ 0 → c ∈ usable G fun _ => 1 / 3) ∧ ∑ c, α c = 0 ∧ ∀ w, v w = ∑ c, α c * ind c w := by
  classical
  unfold face vectorSpan at h
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨_, ⟨c, hc, rfl⟩, _, ⟨d, hd, rfl⟩, rfl⟩ := hv
    refine ⟨fun e => (if e = c then 1 else 0) - if e = d then 1 else 0, fun e he => ?_, by simp, fun w => ?_⟩
    · by_cases h1 : e = c
      · rwa [h1]
      · by_cases h2 : e = d
        · rwa [h2]
        · simp [h1, h2] at he
    · simp [sub_mul]
  | zero => exact ⟨0, fun c h => absurd rfl h, by simp, by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨α, a1, a2, a3⟩ := hv; obtain ⟨β, b1, b2, b3⟩ := hw
    refine ⟨α + β, fun c hc => ?_, by simp [sum_add_distrib, a2, b2], fun u => by simp [a3, b3, add_mul, sum_add_distrib]⟩
    by_cases h : α c = 0
    · exact b1 c fun h' => hc (by simp [h, h'])
    · exact a1 c h
  | smul r v _ hv =>
    obtain ⟨α, a1, a2, a3⟩ := hv
    exact ⟨r • α, fun c hc => a1 c fun h => hc (by simp [h]), by simp [← mul_sum, a2], fun u => by simp [a3, mul_assoc, mul_sum]⟩

theorem ind_sub_mem {c d : Finset V} (hc : c ∈ usable G fun _ => 1 / 3) (hd : d ∈ usable G fun _ => 1 / 3) : ind c - ind d ∈ face G :=
  vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem _ hc) (Set.mem_image_of_mem _ hd)

/-- Differences of mixtures of usable colourings lie in `V_D`. -/
theorem sub_mem_face {μ ν : Finset V → ℝ} {p q : V → ℝ} (hμ : Mix G μ p) (hν : Mix G ν q) (h1 : ∀ c, μ c ≠ 0 → c ∈ usable G fun _ => 1 / 3)
    (h2 : ∀ c, ν c ≠ 0 → c ∈ usable G fun _ => 1 / 3) : p - q ∈ face G := by
  obtain ⟨c₀, -, h0⟩ := exists_ne_zero_of_sum_ne_zero (by rw [hμ.total]; exact one_ne_zero : ∑ c, μ c ≠ 0)
  have key : ∀ {μ : Finset V → ℝ} {p : V → ℝ}, Mix G μ p → (∀ c, μ c ≠ 0 → c ∈ usable G fun _ => 1 / 3) → p - ind c₀ ∈ face G := fun {μ p} hμ h => by
    have e : p - ind c₀ = ∑ c, μ c • (ind c - ind c₀) := by
      ext v
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib]
      rw [← hμ.marginal, ← sum_mul, hμ.total, one_mul]
    rw [e]
    refine Submodule.sum_mem _ fun c _ => ?_
    by_cases hc : μ c = 0
    · rw [hc, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (ind_sub_mem (h c hc) (h1 c₀ h0))
  have := Submodule.sub_mem _ (key hμ h1) (key hν h2)
  rwa [sub_sub_sub_cancel_right] at this

theorem norm_sq_coords (v : E) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [sq_abs]
theorem inner_coords (u v : E) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp; ring

/-- If `s > 0` works, the shifted squared projections lie in `V_D`. -/
theorem shifted_mem (hx : RealRays x) {s : ℝ} (hs : 0 < s) (w : Works x s) {u : E} (hu : u ≠ 0) : (fun v => cosSq u (x v) - 1 / 3) ∈ face (orthGraph x) := by
  have use : ∀ u : E, ‖u‖ = 1 → ∃ μ, Mix (orthGraph x) μ (noisy x s u) ∧ (∀ c, μ c ≠ 0 → c ∈ usable (orthGraph x) fun _ => 1 / 3) ∧
      ∃ ν, Mix (orthGraph x) ν (fun _ => 1 / 3) ∧ ∀ c, ν c ≠ 0 → c ∈ usable (orthGraph x) fun _ => 1 / 3 := fun u h1 => by
    obtain ⟨B, hB⟩ := exists_axes h1
    choose μ hμ using fun j : Fin 3 => w.2.2 (B j) (B.orthonormal.ne_zero j)
    have key := Mix.average (w := fun _ : Fin 3 => (1 / 3 : ℝ)) (fun _ => by norm_num) (by simp) hμ
    have e : (fun v => ∑ a : Fin 3, 1 / 3 * noisy x s (B a) v) = fun _ => 1 / 3 := by ext v; exact average_axes B (hx.1 v) s
    rw [e] at key
    refine ⟨μ 0, by rw [← hB]; exact hμ 0, fun c hc => usable_of_ne key (ne_of_gt ?_), _, key, fun c hc => usable_of_ne key hc⟩
    exact sum_pos' (fun j _ => mul_nonneg (by norm_num) ((hμ j).nonneg c)) ⟨0, mem_univ _, mul_pos (by norm_num) (lt_of_le_of_ne ((hμ 0).nonneg c) hc.symm)⟩
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  obtain ⟨μ, h1, h2, ν, h3, h4⟩ := use (‖u‖⁻¹ • u) (by simp [norm_smul, hn])
  have m := Submodule.smul_mem _ s⁻¹ (sub_mem_face h1 h3 h2 h4)
  convert m using 1
  ext v; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, noisy, cosSq_smul (inv_ne_zero hn)]; field_simp; ring

theorem readings_one (hx : ∀ v, x v ≠ 0) (v : V) : readings x 1 v = 1 := by
  have : ‖x v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hx v))
  change (∑ i, ∑ j, (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (x v i * x v j)) / ‖x v‖ ^ 2 = 1
  rw [div_eq_one_iff_eq this, norm_sq_coords]
  simp [Fin.sum_univ_three, Matrix.one_apply]; ring

/-- A symmetric matrix as a sum of six squares. -/
theorem readings_six {H : Matrix (Fin 3) (Fin 3) ℝ} (hs : H.transpose = H) (v : V) : readings x H v =
    (H 0 0 - H 0 1 - H 0 2) * cosSq !₂[1, 0, 0] (x v) + (H 1 1 - H 0 1 - H 1 2) * cosSq !₂[0, 1, 0] (x v) + (H 2 2 - H 0 2 - H 1 2) * cosSq !₂[0, 0, 1] (x v) +
      2 * H 0 1 * cosSq !₂[1, 1, 0] (x v) + 2 * H 0 2 * cosSq !₂[1, 0, 1] (x v) + 2 * H 1 2 * cosSq !₂[0, 1, 1] (x v) := by
  have s : ∀ i j, H i j = H j i := fun i j => congrFun (congrFun hs j) i
  change (∑ i, ∑ j, H i j * (x v i * x v j)) / ‖x v‖ ^ 2 = _
  unfold cosSq
  simp only [norm_sq_coords !₂[_, _, _], inner_coords]
  simp only [Fin.sum_univ_three, s 1 0, s 2 0, s 2 1]
  simp; norm_num
  ring

theorem defectZero : DefectZero := by
  classical
  intro V _ x hx hu
  rw [defect_zero]
  constructor
  · intro h
    obtain ⟨μ, hμ, hf⟩ := full hu
    -- coefficients for a spanning list
    let T : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun i j => (1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1) - (if i = j then (1 / 3 : ℝ) else 0) • 1
    have hT : ∀ i j, T i j ∈ sym0 := fun i j => by
      constructor
      · simp only [T, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_one, add_comm]
      · fin_cases i <;> fin_cases j <;> simp [T, Matrix.trace_fin_three, Matrix.single_apply] <;> norm_num
    choose α a1 a2 a3 using fun i j => mem_face (h _ (hT i j))
    let C := ∑ i, ∑ j, ∑ c, |α i j c|
    have C0 : 0 ≤ C := by positivity
    obtain ⟨ε, εpos, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ c ∈ usable (orthGraph x) (fun _ => 1 / 3), ε ≤ μ c := by
      let g : Finset V → ℝ := fun c => if μ c = 0 then 1 else μ c
      obtain ⟨c₀, -, hm⟩ := exists_min_image (univ : Finset (Finset V)) g ⟨∅, mem_univ _⟩
      have gp : ∀ c, 0 < g c := fun c => by
        by_cases h : μ c = 0
        · simp [g, h]
        · simp only [g, h, if_false]; exact lt_of_le_of_ne (hμ.nonneg c) (Ne.symm h)
      refine ⟨g c₀, gp c₀, fun c hc => (hm c (mem_univ c)).trans_eq ?_⟩
      simp [g, ((hf c).1 hc).ne']
    refine ⟨min 1 (ε / (C + 1)), lt_min one_pos (by positivity), (lt_min one_pos (by positivity)).le, min_le_left _ _, fun u hu0 => ?_⟩
    set s := min 1 (ε / (C + 1))
    have s0 : 0 < s := lt_min one_pos (by positivity)
    have sC : s * C ≤ ε := by
      have := (le_div_iff₀ (by positivity : 0 < C + 1)).1 (min_le_right 1 (ε / (C + 1)))
      change s * (C + 1) ≤ ε at this; linarith
    let w := nz u
    have w1 : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by rw [← norm_sq_coords, nz_unit hu0]; norm_num
    have wle : ∀ i, |w i| ≤ 1 := fun i => abs_le_one_iff_mul_self_le_one.2 (by fin_cases i <;> simp <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)])
    let β : Finset V → ℝ := fun c => ∑ i, ∑ j, w i * w j * α i j c
    have β0 : ∀ c, c ∉ usable (orthGraph x) (fun _ => 1 / 3) → β c = 0 := fun c hc => sum_eq_zero fun i _ => sum_eq_zero fun j _ => by
      rw [by_contra fun h => hc (a1 i j c h), mul_zero]
    have βb : ∀ c, |β c| ≤ C := fun c => by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
      rw [abs_mul, abs_mul]
      refine le_trans (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ (wle i) (abs_nonneg _) (wle j))) ?_
      exact single_le_sum (f := fun c => |α i j c|) (fun c _ => abs_nonneg _) (mem_univ c)
    refine ⟨fun c => μ c + s * β c, ⟨fun c => ?_, fun c hc => ?_, ?_, fun v => ?_⟩⟩
    · by_cases hc : c ∈ usable (orthGraph x) (fun _ => 1 / 3)
      · have := hε c hc; have := (abs_le.1 (βb c)).1; nlinarith
      · rw [β0 c hc, mul_zero, add_zero]; exact hμ.nonneg c
    · by_contra hcol
      have h1 : μ c = 0 := by_contra fun h => hcol (hμ.support c h)
      exact hc (by rw [h1, β0 c fun h => hcol (usable_colouring h)]; ring)
    · rw [sum_add_distrib, ← mul_sum, hμ.total]
      have : ∑ c, β c = 0 := by
        simp only [β]; rw [sum_comm]
        refine sum_eq_zero fun i _ => ?_
        rw [sum_comm]; exact sum_eq_zero fun j _ => by rw [← mul_sum, a2, mul_zero]
      rw [this]; ring
    · have e1 : ∑ c, (μ c + s * β c) * ind c v = 1 / 3 + s * ∑ c, β c * ind c v := by
        have := hμ.marginal v
        simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]; rw [← this]
      have e2 : ∑ c, β c * ind c v = ∑ i, ∑ j, w i * w j * readings x (T i j) v := by
        simp only [a3, β, sum_mul, mul_sum]; rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]; exact sum_congr rfl fun j _ => sum_congr rfl fun c _ => by ring
      have e3 : ∑ i, ∑ j, w i * w j * readings x (T i j) v = cosSq u (x v) - 1 / 3 := by
        have n0 : ‖x v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hx.1 v))
        have r : ∀ i j, readings x (T i j) v = x v i * x v j / ‖x v‖ ^ 2 - if i = j then 1 / 3 else 0 := fun i j => by
          simp only [T, map_sub, map_smul, map_add, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, readings_one hx.1 v, smul_eq_mul, mul_one]
          congr 1
          have q : ∀ i j, readings x (Matrix.single i j 1) v = x v i * x v j / ‖x v‖ ^ 2 := fun i j => by
            change (∑ k, ∑ l, (Matrix.single i j (1 : ℝ)) k l * (x v k * x v l)) / ‖x v‖ ^ 2 = _
            simp [Matrix.single_apply, ite_and]
          rw [q, q]; ring
        have c1 : cosSq u (x v) = (w 0 * x v 0 + w 1 * x v 1 + w 2 * x v 2) ^ 2 / ‖x v‖ ^ 2 := by
          have : cosSq u (x v) = cosSq w (x v) := by
            simp only [w, nz]; exact (cosSq_smul (inv_ne_zero (norm_ne_zero_iff.2 hu0)) _ _).symm
          rw [this]; unfold cosSq; rw [nz_unit hu0, inner_coords]; ring
        rw [c1]
        simp only [r, Fin.sum_univ_three]
        simp
        linear_combination -(1 / 3 : ℝ) * w1
      rw [e1, e2, e3]; unfold noisy; ring
  · rintro ⟨s, hs, w⟩ H ⟨h1, h2⟩
    have ne : ∀ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 ≠ 0 → (!₂[a, b, c] : E) ≠ 0 := fun a b c h e => h (by
      have h0 : a = 0 := by simpa using congrArg (fun v : E => v 0) e
      have h1 : b = 0 := by simpa using congrArg (fun v : E => v 1) e
      have h2 : c = 0 := by simpa using congrArg (fun v : E => v 2) e
      rw [h0, h1, h2]; norm_num)
    have m := fun a b c h => shifted_mem hx hs w (ne a b c h)
    have k := Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ (H 0 0 - H 0 1 - H 0 2) (m 1 0 0 (by norm_num))) (Submodule.smul_mem _ (H 1 1 - H 0 1 - H 1 2) (m 0 1 0 (by norm_num))))
      (Submodule.smul_mem _ (H 2 2 - H 0 2 - H 1 2) (m 0 0 1 (by norm_num)))) (Submodule.smul_mem _ (2 * H 0 1) (m 1 1 0 (by norm_num))))
      (Submodule.smul_mem _ (2 * H 0 2) (m 1 0 1 (by norm_num)))) (Submodule.smul_mem _ (2 * H 1 2) (m 0 1 1 (by norm_num)))
    convert k using 1
    ext v
    rw [readings_six h1]
    rw [Matrix.trace_fin_three] at h2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (1 / 3 : ℝ) * h2

end

end SphericalMixtures
