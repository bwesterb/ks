import WeightedCircle.Order
import CapCircles.Cover

/-!
# The list of a circle exists
-/

open scoped InnerProductSpace
open Classical

namespace WeightedCircle

open TriangleRules (E)
open Independent Polygon

variable {V : Type} [Fintype V]

theorem line_angle {a b c y : E} (e : OrthonormalBasis (Fin 3) ℝ E) (ha : e 0 = a) (hb : e 1 = b) (hc : e 2 = c) (o : ⟪a, y⟫_ℝ = 0) (hy : y ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ t < Real.pi ∧ ∃ s : ℝ, s ≠ 0 ∧ y = s • (Real.cos t • b + Real.sin t • c) := by
  have hπ := Real.pi_pos
  have r := e.sum_repr y
  simp only [Fin.sum_univ_three, e.repr_apply_apply, ha, hb, hc, o, zero_smul, zero_add] at r
  set z : ℂ := ⟨⟪b, y⟫_ℝ, ⟪c, y⟫_ℝ⟩ with hz
  have z0 : ‖z‖ ≠ 0 := by
    intro h
    have h := norm_eq_zero.1 h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [hz, Complex.zero_re, Complex.zero_im] at h1 h2
    rw [h1, h2] at r; simp at r; exact hy r.symm
  have c1 : ‖z‖ * Real.cos z.arg = ⟪b, y⟫_ℝ := Complex.norm_mul_cos_arg z
  have c2 : ‖z‖ * Real.sin z.arg = ⟪c, y⟫_ℝ := Complex.norm_mul_sin_arg z
  have up : y = ‖z‖ • (Real.cos z.arg • b + Real.sin z.arg • c) := by
    rw [smul_add, smul_smul, smul_smul, c1, c2]; exact r.symm
  have a1 := Complex.neg_pi_lt_arg z
  have a2 := Complex.arg_le_pi z
  rcases lt_or_ge z.arg 0 with h | h
  · refine ⟨z.arg + Real.pi, by linarith, by linarith, -‖z‖, neg_ne_zero.2 z0, ?_⟩
    rw [Real.cos_add_pi, Real.sin_add_pi]; nth_rw 1 [up]; module
  · rcases a2.lt_or_eq with h' | h'
    · exact ⟨z.arg, h, h', ‖z‖, z0, up⟩
    · refine ⟨0, le_rfl, hπ, -‖z‖, neg_ne_zero.2 z0, ?_⟩
      rw [h'] at up
      nth_rw 1 [up]; simp only [Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero]; module

/-- **The list exists** for every ray. -/
theorem exists_list (x : V → E) (h0 : ∀ v, x v ≠ 0) (w : V → ℕ) (v : V) : ∃ b c ψ σ, CircleList x w v b c ψ σ := by
  have hπ := Real.pi_pos
  obtain ⟨e, he⟩ := CapCircles.exists_frame (h0 v)
  have F : Frame (‖x v‖⁻¹ • x v) (e 1) (e 2) := by
    rw [← he]
    have o := e.orthonormal
    exact ⟨o.1 0, o.1 1, o.1 2, o.2 (by decide), o.2 (by decide), o.2 (by decide)⟩
  have g : ∀ y : V, ∃ t : ℝ, 0 ≤ t ∧ t < Real.pi ∧ (⟪x v, x y⟫_ℝ = 0 → ∃ s : ℝ, s ≠ 0 ∧ x y = s • (Real.cos t • e 1 + Real.sin t • e 2)) := by
    intro y
    by_cases o : ⟪x v, x y⟫_ℝ = 0
    · obtain ⟨t, t0, t1, h⟩ := line_angle e he rfl rfl (y := x y) (by rw [real_inner_smul_left, o, mul_zero]) (h0 y)
      exact ⟨t, t0, t1, fun _ => h⟩
    · exact ⟨0, le_rfl, hπ, fun h => absurd h o⟩
  choose g g0 g1 g2 using g
  let I := Σ y : {y // y ∈ nbrs x v}, Fin (min (w v) (w y.1))
  have cI : Fintype.card I = len x w v := by
    simp only [I, Fintype.card_sigma, Fintype.card_fin]
    exact (nbrs x v).sum_coe_sort fun y => min (w v) (w y)
  generalize hn : len x w v = n at cI
  by_cases n0 : n = 0
  · refine ⟨e 1, e 2, fun _ => 0, fun _ => v, F, fun h => absurd (hn.trans n0) h, fun j hj => by omega, fun y hy => ?_⟩
    have := Finset.single_le_sum (f := fun y => min (w v) (w y)) (fun _ _ => Nat.zero_le _) hy
    change _ ≤ len x w v at this
    rw [hn, n0] at this ⊢
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty]; omega
  have np : 0 < n := Nat.pos_of_ne_zero n0
  let q : I ≃ Fin n := Fintype.equivFinOfCardEq cI
  let k : Fin n → ℝ := fun i => g (q.symm i).1.1
  let s : Fin n ≃ I := (Tuple.sort k).trans q.symm
  have ms : Monotone fun i => g (s i).1.1 := Tuple.monotone_sort k
  let a : ℕ → Fin n := fun j => ⟨j % n, Nat.mod_lt _ np⟩
  have aj : ∀ j < n, j / n = 0 := fun j hj => Nat.div_eq_of_lt hj
  refine ⟨e 1, e 2, fun j => g (s (a j)).1.1 + (j / n : ℕ) * Real.pi, fun j => (s (a j)).1.1, F, fun _ => ?_, ?_, ?_⟩
  · rw [hn]
    refine ⟨fun i j hij => ?_, fun j => ?_⟩
    · have d := Nat.div_le_div_right (c := n) hij
      rcases d.eq_or_lt with d | d
      · have m : a i ≤ a j := by
          have h1 := Nat.div_add_mod i n
          have h2 := Nat.div_add_mod j n
          rw [d] at h1
          exact Fin.mk_le_mk.2 (by omega)
        have := ms m
        rw [d]; linarith
      · have h1 := g1 (s (a i)).1.1
        have h2 := g0 (s (a j)).1.1
        have h3 : ((i / n : ℕ) : ℝ) + 1 ≤ ((j / n : ℕ) : ℝ) := by exact_mod_cast d
        change g _ + _ ≤ g _ + _
        nlinarith
    · have : a (j + n) = a j := by simp [a]
      simp only [this, Nat.add_div_right j np]; push_cast; ring
  · intro j hj
    rw [hn] at hj
    simp only [aj j hj, Nat.cast_zero, zero_mul, add_zero]
    exact g2 _ (Finset.mem_filter.1 (s (a j)).1.2).2
  · intro y hy
    rw [hn]
    have e1 : ((Finset.range n).filter fun j => (s (a j)).1.1 = y).card = (Finset.univ.filter fun i : I => i.1.1 = y).card := by
      refine Finset.card_bij (fun j _ => s (a j)) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2⟩
      · intro i hi j hj h
        have h := Fin.mk.inj_iff.1 (s.injective h)
        rwa [Nat.mod_eq_of_lt (Finset.mem_range.1 (Finset.mem_filter.1 hi).1), Nat.mod_eq_of_lt (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)] at h
      · intro i hi
        have : a (s.symm i).1 = s.symm i := Fin.ext (Nat.mod_eq_of_lt (s.symm i).2)
        refine ⟨(s.symm i).1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (s.symm i).2, ?_⟩, ?_⟩
        · rw [this, s.apply_symm_apply]; exact (Finset.mem_filter.1 hi).2
        · rw [this, s.apply_symm_apply]
    rw [e1]
    have e2 : (Finset.univ.filter fun i : I => i.1.1 = y) = Finset.univ.image fun m : Fin (min (w v) (w y)) => (⟨⟨y, hy⟩, m⟩ : I) := by
      ext ⟨⟨z, hz⟩, m⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro rfl; exact ⟨m, rfl⟩
      · rintro ⟨m', h⟩; exact (congrArg (fun i : I => i.1.1) h).symm
    have inj : Function.Injective fun m : Fin (min (w v) (w y)) => (⟨⟨y, hy⟩, m⟩ : I) := fun m m' h => eq_of_heq (Sigma.mk.inj_iff.1 h).2
    rw [e2, Finset.card_image_of_injective _ inj]; simp

end WeightedCircle
