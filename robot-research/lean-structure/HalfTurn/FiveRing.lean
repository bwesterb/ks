import HalfTurn.Pentagon

/-! # Rings of five pivots in a system of rays (060c for the rings of 060) -/

open scoped InnerProductSpace
open Real TriangleRules BowTies FrameRings

namespace HalfTurn

variable {V : Type} {x : V → E}

/-- **A ring of 060 with five different pivots and turns of at most 45 degrees.**  The five pivots form a ring of five
rays, the squared cosines of the neighbours are at most 1/2, and the ring turns by 190.52... to 190.86... degrees. -/
theorem five_pivots (hx : IsRays x) {L : Axes x} {F : ℕ → Frame (orthGraph x)} {v : ℕ → V}
    {β : ℕ → Equiv.Perm (Fin 3)} (h : IsRing L.toSlots 5 F v β) (hv : ∀ k < 5, ∀ l < 5, v k = v l → k = l)
    (hs : ∀ k < 5, L.turn (F k) (F (k + 1)) (β k) ≤ π / 4) :
    Ring5 (fun i : Fin 5 => x (v i)) ∧ (∀ i, csq (fun i : Fin 5 => x (v i)) i ≤ 1 / 2) ∧
      2 * π / 3 + 2 * arcsin (1 / √3) ≤ L.total 5 F β ∧ L.total 5 F β ≤ 5 * arcsin ((√5 - 1) / 2) := by
  classical
  let u : Fin 5 → V := fun i => v i
  let Fr : Fin 5 → Frame (orthGraph x) := ![F 1, F 2, F 3, F 4, F 0]
  let b : Fin 5 → Equiv.Perm (Fin 3) := fun i => β i
  have ud : ∀ i j, u i = u j → i = j := fun i j e => Fin.ext (hv i i.2 j j.2 e)
  have c := h.closed
  have in1 : ∀ i, u i ∈ Fr i := by
    intro i; fin_cases i
    · exact (h.pivot 0 (by omega)).2
    · exact (h.pivot 1 (by omega)).2
    · exact (h.pivot 2 (by omega)).2
    · exact (h.pivot 3 (by omega)).2
    · show v 4 ∈ F 0; rw [← c]; exact (h.pivot 4 (by omega)).2
  have in2 : ∀ i, u (i + 1) ∈ Fr i := by
    intro i; fin_cases i
    · exact (h.pivot 1 (by omega)).1
    · exact (h.pivot 2 (by omega)).1
    · exact (h.pivot 3 (by omega)).1
    · exact (h.pivot 4 (by omega)).1
    · exact (h.pivot 0 (by omega)).1
  have keep : ∀ i, b i (L.place (Fr (i + 4)) (u i)) = L.place (Fr i) (u i) := by
    intro i; fin_cases i
    · exact h.keeps 0 (by omega)
    · exact h.keeps 1 (by omega)
    · exact h.keeps 2 (by omega)
    · exact h.keeps 3 (by omega)
    · have := h.keeps 4 (by omega)
      rw [c] at this; exact this
  have tot : L.total 5 F β = ∑ i, L.turn (Fr (i + 4)) (Fr i) (b i) := by
    rw [Fin.sum_univ_five]
    unfold Axes.total
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, c]
    rfl
  have short : ∀ i, L.turn (Fr (i + 4)) (Fr i) (b i) ≤ π / 4 := by
    intro i; fin_cases i
    · exact hs 0 (by omega)
    · exact hs 1 (by omega)
    · exact hs 2 (by omega)
    · exact hs 3 (by omega)
    · have := hs 4 (by omega)
      rw [c] at this; exact this
  have ne1 : ∀ i : Fin 5, i ≠ i + 1 ∧ i + 2 ≠ i := by decide
  have hp : Ring5 (fun i : Fin 5 => x (v i)) := by
    refine ⟨fun i => hx.ne_zero _, fun i => ?_, fun i => ?_⟩
    · exact ((Fr i).adj (in1 i) (in2 i) fun e => (ne1 i).1 (ud _ _ e)).2
    · rintro ⟨r, hr⟩
      exact hx.not_parallel (u i) (u (i + 2)) (fun e => (ne1 i).2 (ud _ _ e).symm) r hr
  -- the slots of the two pivots of each frame, numbered 0 and 1
  have ex : ∀ s t : Fin 3, s ≠ t → ∃ e : Equiv.Perm (Fin 3), e 0 = s ∧ e 1 = t := by decide
  have hE : ∀ i, ∃ e : Equiv.Perm (Fin 3), e 0 = L.place (Fr i) (u i) ∧ e 1 = L.place (Fr i) (u (i + 1)) := fun i =>
    ex _ _ fun e => (ne1 i).1 (ud _ _ (L.inj (Fr i) _ (in1 i) _ (in2 i) e))
  choose e e0 e1 using hE
  let g : Fin 5 → Fin 3 → E := fun i l => L.axis (Fr i) (e i l)
  let γ : Fin 5 → Equiv.Perm (Fin 3) := fun i => (e i)⁻¹ * b i * e (i + 4)
  have hg : EdgeFrames (fun i : Fin 5 => x (v i)) g := by
    refine ⟨fun i => (L.isAxes _).comp _, fun i => ?_, fun i => ?_⟩
    · show SameLine _ (L.axis (Fr i) (e i 0))
      rw [e0, L.on_ray _ _ (in1 i)]; exact SameLine.refl _
    · show SameLine _ (L.axis (Fr i) (e i 1))
      rw [e1, L.on_ray _ _ (in2 i)]; exact SameLine.refl _
  have ht : ∀ i, turnAt g γ i = L.turn (Fr (i + 4)) (Fr i) (b i) := by
    intro i
    unfold turnAt Axes.turn turning
    rw [← Equiv.sum_comp (e (i + 4)) fun l => lineAngle (L.axis (Fr (i + 4)) l) (L.axis (Fr i) (b i l))]
    simp only [g, γ, Equiv.Perm.mul_apply, FrameRings.apply_inv]
  have hγ : ShortChoice g γ := by
    refine fun i => ⟨?_, by rw [ht]; exact short i⟩
    show (e i)⁻¹ (b i (e (i + 4) 1)) = 0
    rw [e1, (idx5 i).1, keep, Equiv.Perm.inv_eq_iff_eq, e0]
  have hm : MovesAll (once γ) := by
    have : once γ = (e 4)⁻¹ * around β 5 * e 4 := by
      show (e 4)⁻¹ * b 4 * e 3 * ((e 3)⁻¹ * b 3 * e 2) * ((e 2)⁻¹ * b 2 * e 1) * ((e 1)⁻¹ * b 1 * e 0) *
        ((e 0)⁻¹ * b 0 * e 4) = (e 4)⁻¹ * (β 4 * (β 3 * (β 2 * (β 1 * (β 0 * 1))))) * e 4
      show (e 4)⁻¹ * β 4 * e 3 * ((e 3)⁻¹ * β 3 * e 2) * ((e 2)⁻¹ * β 2 * e 1) * ((e 1)⁻¹ * β 1 * e 0) *
        ((e 0)⁻¹ * β 0 * e 4) = _
      group
    rw [this]
    intro i hi
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq] at hi
    exact h.moves _ hi
  obtain ⟨b1, b2, -, -⟩ := five_bounds hp hg hγ hm
  rw [Finset.sum_congr rfl fun i _ => ht i, ← tot] at b1 b2
  exact ⟨hp, (can_cycle_iff hp hg).1 ⟨γ, hγ, hm⟩, b1, b2⟩

/-! ### The bounds are attained -/

/-- **The lower ends are attained**, together: squared cosines 1/2, 1/3, 1/4, 1/3, 1/2. -/
theorem lower_sharp : ∃ (p : Fin 5 → E) (g : Fin 5 → Fin 3 → E) (β : Fin 5 → Equiv.Perm (Fin 3)), Ring5 p ∧ EdgeFrames p g ∧
    ShortChoice g β ∧ MovesAll (once β) ∧ ∑ i, turnAt g β i = 2 * π / 3 + 2 * arcsin (1 / √3) ∧
    2 - ∑ i, csq p i = 1 / 12 := by
  have v : five (1 / 2) (3 / 4) = ![1 / 2, 1 / 3, 1 / 4, 1 / 3, 1 / 2] := by
    funext i; fin_cases i <;> simp [five] <;> norm_num
  have b : ∀ i, 0 < five (1 / 2) (3 / 4) i ∧ five (1 / 2) (3 / 4) i ≤ 1 / 2 := by
    rw [v]; intro i; fin_cases i <;> constructor <;> norm_num
  obtain ⟨p, hp, e⟩ := exists_ring (isFive_five (t := 1 / 2) (a := 3 / 4) (by norm_num) (by norm_num)) (fun i => (b i).1)
    fun i => by linarith [(b i).2]
  obtain ⟨g, hg⟩ := hp.exists_frames
  obtain ⟨β, h1, h2⟩ := (can_cycle_iff hp hg).2 (by rw [e]; exact fun i => (b i).2)
  refine ⟨p, g, β, hp, hg, h1, h2, ?_, ?_⟩
  · rw [← turnSum_extreme, ← e]
    exact Finset.sum_congr rfl fun i _ => turnAt_B hg (h1 i).1 ((cycles_iff hp hg h1).1 h2 i) (hp.ne_zero _)
  · rw [e, v, Fin.sum_univ_five]
    show (2 : ℝ) - (1 / 2 + 1 / 3 + 1 / 4 + 1 / 3 + 1 / 2) = 1 / 12
    norm_num

/-- **The upper ends are attained**, together: all squared cosines `(3 - √5)/2`. -/
theorem upper_sharp : ∃ (p : Fin 5 → E) (g : Fin 5 → Fin 3 → E) (β : Fin 5 → Equiv.Perm (Fin 3)), Ring5 p ∧ EdgeFrames p g ∧
    ShortChoice g β ∧ MovesAll (once β) ∧ ∑ i, turnAt g β i = 5 * arcsin ((√5 - 1) / 2) ∧
    2 - ∑ i, csq p i = 2 - 5 * (3 - √5) / 2 := by
  obtain ⟨p1, p2⟩ := φ_bounds
  have hf : IsFive fun _ => φ ^ 2 := fun i => by
    show φ ^ 2 = (1 - φ ^ 2) * (1 - φ ^ 2)
    rw [φ_sq]; linear_combination -φ_sq
  obtain ⟨p, hp, e⟩ := exists_ring hf (fun i => by positivity) fun i => by nlinarith
  obtain ⟨g, hg⟩ := hp.exists_frames
  obtain ⟨β, h1, h2⟩ := (can_cycle_iff hp hg).2 (by rw [e]; exact fun i => by nlinarith)
  refine ⟨p, g, β, hp, hg, h1, h2, ?_, ?_⟩
  · have : ∀ i, turnAt g β i = arcsin ((√5 - 1) / 2) := fun i => by
      rw [turnAt_B hg (h1 i).1 ((cycles_iff hp hg h1).1 h2 i) (hp.ne_zero _), e]
      show arcsin √(φ ^ 2) = arcsin φ
      rw [sqrt_sq (by linarith)]
    rw [Finset.sum_congr rfl fun i _ => this i]; simp
  · rw [e, Fin.sum_univ_five]
    show 2 - (φ ^ 2 + φ ^ 2 + φ ^ 2 + φ ^ 2 + φ ^ 2) = _
    rw [φ_sq]; unfold φ; ring

/-- **Some rings of five never cycle**: squared cosines 1/4, 5/9, 5/8, 1/3, 1/6. -/
theorem not_all_cycle : ∃ p : Fin 5 → E, Ring5 p ∧ ∀ g β, EdgeFrames p g → ShortChoice g β → ¬MovesAll (once β) := by
  have v : five (1 / 4) (3 / 8) = ![1 / 4, 5 / 9, 5 / 8, 1 / 3, 1 / 6] := by
    funext i; fin_cases i <;> simp [five] <;> norm_num
  have b : ∀ i, 0 < five (1 / 4) (3 / 8) i ∧ five (1 / 4) (3 / 8) i < 1 := by
    rw [v]; intro i; fin_cases i <;> constructor <;> norm_num
  obtain ⟨p, hp, e⟩ := exists_ring (isFive_five (t := 1 / 4) (a := 3 / 8) (by norm_num) (by norm_num)) (fun i => (b i).1)
    fun i => (b i).2
  refine ⟨p, hp, fun g β hg h1 h2 => ?_⟩
  have := (can_cycle_iff hp hg).1 ⟨β, h1, h2⟩ 2
  rw [e, v] at this
  have : (5 / 8 : ℝ) ≤ 1 / 2 := this
  norm_num at this

end HalfTurn
