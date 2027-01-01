import FiveShared.Free

/-! # Controls: the definitions say something, and the sizes are needed -/

open TriangleRules BowTies BalancedCuts

namespace FiveShared

/-- Without the bound on the sizes the theorem is false: one side is a whole Kochen–Specker system and the other a single ray of it; one common ray and no agreement. -/
theorem size_needed {V : Type} [Fintype V] [DecidableEq V] {x : V → E} (h : IsKS x) (v : V) : ¬Agree x Finset.univ {v} ∧ (Finset.univ ∩ {v} : Finset V).card = 1 :=
  ⟨not_agree h (fun v => Or.inl (Finset.mem_univ v)) fun _ _ _ _ _ b => absurd (Finset.mem_univ _) b, by simp⟩

/-- The three axes. -/
noncomputable def axes : Fin 3 → E := fun i => EuclideanSpace.single i 1

theorem axes_rays : IsRays axes := by
  refine ⟨fun v h => ?_, fun v w n r h => ?_⟩
  · have := congrFun (congrArg WithLp.ofLp h) v
    simp [axes] at this
  · have := congrFun (congrArg WithLp.ofLp h) w
    simp [axes, n] at this

theorem axes_base : Base axes 0 1 2 := by refine ⟨?_, ?_, ?_⟩ <;> simp [Orth, axes, EuclideanSpace.inner_single_left]

/-- **The type of a base**: exactly the three singletons. -/
theorem base_type : typ axes Finset.univ Finset.univ = {{0}, {1}, {2}} := by
  have mk : ∀ i : Fin 3, {i} ∈ typ axes Finset.univ Finset.univ := fun i => by
    refine ⟨Finset.subset_univ _, {i}, mkCol (fun a _ => by simp) ?_ fun a _ b _ d _ T => ?_, fun v _ => by simp⟩
    · rintro _ rfl _ rfl o; exact axes_rays.ne_of_orth o rfl
    · have ab := axes_rays.ne_of_orth T.1
      have ad := axes_rays.ne_of_orth T.2.1
      have bd := axes_rays.ne_of_orth T.2.2
      have key : ∀ a b d i : Fin 3, a ≠ b → a ≠ d → b ≠ d → a = i ∨ b = i ∨ d = i := by decide
      exact key a b d i ab ad bd
  ext W
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, by rintro (rfl | rfl | rfl) <;> exact mk _⟩
  rintro ⟨-, c, hc, e⟩
  have one : ∀ i j : Fin 3, i ∈ c → j ∈ c → i = j := fun i j hi hj => by
    by_contra n
    refine BalancedCuts.apart axes_rays hc hi hj ?_
    have : ∀ i j : Fin 3, i ≠ j → Orth axes i j := fun i j n => by simp [Orth, axes, EuclideanSpace.inner_single_left, n]
    exact this i j n
  have eq : ∀ i : Fin 3, i ∈ c → W = {i} := fun i hi => Finset.ext fun j => by
    rw [← e j (Finset.mem_univ j), Finset.mem_singleton]
    exact ⟨fun hj => one j i hj hi, fun k => k ▸ hi⟩
  rcases meet hc (Finset.mem_coe.2 (Finset.mem_univ 0)) (Finset.mem_coe.2 (Finset.mem_univ 1)) (Finset.mem_coe.2 (Finset.mem_univ 2)) axes_base with h | h | h
  exacts [Or.inl (eq 0 h), Or.inr (Or.inl (eq 1 h)), Or.inr (Or.inr (eq 2 h))]

/-- **The forms**: twice `v₀ v₁` is a form with trace zero that vanishes at the axes and not everywhere. -/
theorem form_example : (∀ i, bil ![0, 0, 1, 0, 0] (axes i) (axes i) = 0) ∧ bil ![0, 0, 1, 0, 0] !₂[1, 1, 0] !₂[1, 1, 0] = 2 := by
  constructor
  · intro i; fin_cases i <;> simp [bil, axes]
  · simp [bil]; norm_num

end FiveShared
