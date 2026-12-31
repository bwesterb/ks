import SharedRaySix.Seventh

/-! The theorems of `Statement.lean`. -/

open scoped InnerProductSpace
open TriangleRules SevenAndThree

namespace SharedRaySix

variable {V : Type} {v : V → E}

/-! ### Angles -/

theorem cosSq_smul {a b : E} {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    ThreeSquares.cosSq (r • a) (s • b) = ThreeSquares.cosSq a b := by
  unfold ThreeSquares.cosSq
  rw [inner_smul_left, inner_smul_right, norm_smul, norm_smul, conj_trivial, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]
  have h : r ^ 2 * s ^ 2 ≠ 0 := by positivity
  rw [show r ^ 2 * (s ^ 2 * ⟪a, b⟫_ℝ ^ 2) = r ^ 2 * s ^ 2 * ⟪a, b⟫_ℝ ^ 2 by ring,
    show r ^ 2 * ‖a‖ ^ 2 * (s ^ 2 * ‖b‖ ^ 2) = r ^ 2 * s ^ 2 * (‖a‖ ^ 2 * ‖b‖ ^ 2) by ring, mul_div_mul_left _ _ h]

theorem cosSq_map (U : E ≃ₗᵢ[ℝ] E) (a b : E) : ThreeSquares.cosSq (U a) (U b) = ThreeSquares.cosSq a b := by
  unfold ThreeSquares.cosSq
  rw [U.inner_map_map, U.norm_map, U.norm_map]

theorem cosSq_comm (a b : E) : ThreeSquares.cosSq a b = ThreeSquares.cosSq b a := by
  unfold ThreeSquares.cosSq
  rw [real_inner_comm, mul_comm (‖a‖ ^ 2)]

/-- The squared cosines in integer coordinates. -/
theorem cosSq_real (k : Fin 4) (r s : Fin 3 → ℤ) : ThreeSquares.cosSq (real k r) (real k s) =
    ((met k 0 * r 0 * s 0 + met k 1 * r 1 * s 1 + met k 2 * r 2 * s 2 : ℤ) : ℝ) ^ 2 /
      (((met k 0 * r 0 * r 0 + met k 1 * r 1 * r 1 + met k 2 * r 2 * r 2 : ℤ) : ℝ) *
        ((met k 0 * s 0 * s 0 + met k 1 * s 1 * s 1 + met k 2 * s 2 * s 2 : ℤ) : ℝ)) := by
  unfold ThreeSquares.cosSq
  rw [inner_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_real, inner_real]

theorem near_table (k : Fin 4) :
    ThreeSquares.cosSq (real k (iA 0)) (real k (iB k 0)) ≤ nearest k ∧
    ThreeSquares.cosSq (real k (iA 0)) (real k (iB k 1)) ≤ nearest k ∧
    ThreeSquares.cosSq (real k (iA 1)) (real k (iB k 0)) ≤ nearest k ∧
    ThreeSquares.cosSq (real k (iA 1)) (real k (iB k 1)) ≤ nearest k ∧
    (ThreeSquares.cosSq (real k (iA 0)) (real k (iB k 0)) = nearest k ∨
      ThreeSquares.cosSq (real k (iA 0)) (real k (iB k 1)) = nearest k) := by
  simp only [cosSq_real]
  fin_cases k <;> simp [met, iA, iB, nearest] <;> norm_num

theorem perm_ne {τ : Equiv.Perm (Fin 3)} (h : τ 2 = 2) {a : Fin 3} : a ≠ 2 ↔ τ a ≠ 2 := by
  rw [ne_eq, ne_eq, not_iff_not]
  constructor
  · rintro rfl; exact h
  · intro e; exact τ.injective (e.trans h.symm)

theorem near_of {k : Fin 4} {U : E ≃ₗᵢ[ℝ] E} {A B : Fin 3 → V} {τ τ' : Equiv.Perm (Fin 3)} (t : τ 2 = 2)
    (t' : τ' 2 = 2) (h1 : ∀ a, ∃ r : ℝ, r ≠ 0 ∧ v (A a) = r • U (real k (iA (τ a))))
    (h2 : ∀ a, ∃ r : ℝ, r ≠ 0 ∧ v (B a) = r • U (real k (iB k (τ' a)))) : Nearest v A B (nearest k) := by
  have e : ∀ a b, ThreeSquares.cosSq (v (A a)) (v (B b)) =
      ThreeSquares.cosSq (real k (iA (τ a))) (real k (iB k (τ' b))) := by
    intro a b
    obtain ⟨r, hr, e⟩ := h1 a
    obtain ⟨s, hs, e'⟩ := h2 b
    rw [e, e', cosSq_smul hr hs, cosSq_map]
  obtain ⟨n0, n1, n2, n3, n4⟩ := near_table k
  constructor
  · have s0 : τ.symm 0 ≠ 2 := by rw [perm_ne t, τ.apply_symm_apply]; decide
    have s1 : τ'.symm 0 ≠ 2 := by rw [perm_ne t', τ'.apply_symm_apply]; decide
    have s2 : τ'.symm 1 ≠ 2 := by rw [perm_ne t', τ'.apply_symm_apply]; decide
    rcases n4 with n4 | n4
    · exact ⟨_, _, s0, s1, by rw [e, τ.apply_symm_apply, τ'.apply_symm_apply]; exact n4⟩
    · exact ⟨_, _, s0, s2, by rw [e, τ.apply_symm_apply, τ'.apply_symm_apply]; exact n4⟩
  · intro a b ha hb
    rw [e]
    have ha' := (perm_ne t).1 ha
    have hb' := (perm_ne t').1 hb
    have ha' : τ a = 0 ∨ τ a = 1 := by omega
    have hb' : τ' b = 0 ∨ τ' b = 1 := by omega
    rcases ha' with p | p <;> rcases hb' with p' | p' <;> rw [p, p'] <;> assumption

theorem Nearest.swap {A B : Fin 3 → V} {c : ℝ} (h : Nearest v A B c) : Nearest v B A c := by
  obtain ⟨⟨a, b, ha, hb, e⟩, h⟩ := h
  exact ⟨⟨b, a, hb, ha, by rw [cosSq_comm]; exact e⟩, fun a b ha hb => by rw [cosSq_comm]; exact h b a hb ha⟩

theorem Nearest.unique {A B : Fin 3 → V} {c d : ℝ} (h : Nearest v A B c) (h' : Nearest v A B d) : c = d := by
  obtain ⟨⟨a, b, ha, hb, e⟩, h⟩ := h
  obtain ⟨⟨a', b', ha', hb', e'⟩, h'⟩ := h'
  exact le_antisymm (e ▸ h' a b ha hb) (e' ▸ h a' b' ha' hb')

theorem Matched.near {A B : Fin 3 → V} {C : Fin 4 → Fin 3 → V} {k : Fin 4} {U : E ≃ₗᵢ[ℝ] E}
    {σ : Equiv.Perm (Fin 4)} (M : Matched v A B C k U σ) : Nearest v A B (nearest k) := by
  rcases M.AB with ⟨τ, τ', t, t', h1, h2⟩ | ⟨τ, τ', t, t', h1, h2⟩
  · exact near_of t t' h1 h2
  · exact (near_of t t' h1 h2).swap

theorem nearest_inj : Function.Injective nearest := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (simp [nearest] at h; norm_num at h)

theorem classification : Classification := by
  intro V v A B hS C hC hav
  obtain ⟨k, ar⟩ := arrangement hS hC hav
  obtain ⟨U, σ, M⟩ := ar.int.matched hS
  exact ⟨k, ⟨ar, M.near⟩, fun j hj => nearest_inj (hj.2.unique M.near)⟩

/-! ### 056bp43 -/

theorem tri0 : ∀ k : Fin 4, ∀ j : Fin 4, j = 0 ∨ j = 2 → (met k 0 * iA 0 0 * iC k j 0 0 +
    met k 1 * iA 0 1 * iC k j 0 1 + met k 2 * iA 0 2 * iC k j 0 2 : ℤ) = 0 := by decide

theorem tri1 : ∀ k : Fin 4, k ≠ 0 → (met k 0 * iC k 0 0 0 * iC k 2 0 0 + met k 1 * iC k 0 0 1 * iC k 2 0 1 +
    met k 2 * iC k 0 0 2 * iC k 2 0 2 : ℤ) = 0 := by decide

/-- Arrangements 1, 2, 3 have a triple through a mate of `X`. -/
theorem has_triple {A B : Fin 3 → V} {C : Fin 4 → Fin 3 → V} {k : Fin 4} (hk : k ≠ 0) {U : E ≃ₗᵢ[ℝ] E}
    {σ : Equiv.Perm (Fin 4)} (M : Matched v A B C k U σ) : ¬NoMateTriple v A B C := by
  intro hT
  obtain ⟨τ, h⟩ := M.C (σ.symm 0)
  rw [σ.apply_symm_apply] at h
  obtain ⟨τ', h'⟩ := M.C (σ.symm 2)
  rw [σ.apply_symm_apply] at h'
  have hc : ∃ m c, c ≠ 2 ∧ (m = A c ∨ m = B c) ∧ ∃ r : ℝ, r ≠ 0 ∧ v m = r • U (real k (iA 0)) := by
    rcases M.AB with ⟨τ, τ', t, t', h1, h2⟩ | ⟨τ, τ', t, t', h1, h2⟩
    · have := h1 (τ.symm 0)
      rw [τ.apply_symm_apply] at this
      exact ⟨_, τ.symm 0, by rw [perm_ne t, τ.apply_symm_apply]; decide, Or.inl rfl, this⟩
    · have := h1 (τ.symm 0)
      rw [τ.apply_symm_apply] at this
      exact ⟨_, τ.symm 0, by rw [perm_ne t, τ.apply_symm_apply]; decide, Or.inr rfl, this⟩
  obtain ⟨m, c, c2, hm, r, hr, e⟩ := hc
  obtain ⟨s, hs, e0⟩ := h (τ.symm 0)
  obtain ⟨s', hs', e2⟩ := h' (τ'.symm 0)
  rw [τ.apply_symm_apply] at e0
  rw [τ'.apply_symm_apply] at e2
  have z : ∀ (p q : Fin 3 → ℤ), (met k 0 * p 0 * q 0 + met k 1 * p 1 * q 1 + met k 2 * p 2 * q 2 : ℤ) = 0 →
      ∀ a b : ℝ, ⟪a • U (real k p), b • U (real k q)⟫_ℝ = 0 := by
    intro p q h a b
    rw [inner_smul_left, inner_smul_right, U.inner_map_map, inner_real, h]; simp
  refine hT m c c2 hm _ _ (σ.symm.injective.ne (show (0 : Fin 4) ≠ 2 by decide)) (τ.symm 0) (τ'.symm 0) ⟨?_, ?_, ?_⟩
  · rw [e, e0]; exact z _ _ (tri0 k 0 (Or.inl rfl)) _ _
  · rw [e, e2]; exact z _ _ (tri0 k 2 (Or.inr rfl)) _ _
  · rw [e0, e2]; exact z _ _ (tri1 k hk) _ _

theorem rigidity : Rigidity := by
  intro V v A B hS C hC hav hT
  obtain ⟨k, ar⟩ := arrangement hS hC hav
  obtain ⟨U, σ, M⟩ := ar.int.matched hS
  have : k = 0 := by
    by_contra h
    exact has_triple h M hT
  subst this
  exact ⟨ar, M.near⟩

/-! ### Seven bases -/

theorem Further.sub {A B : Fin 3 → V} {n m : ℕ} {C : Fin n → Fin 3 → V} (hC : Further v A B C) (f : Fin m → Fin n)
    (hf : Function.Injective f) : Further v A B (fun i => C (f i)) :=
  ⟨fun i => hC.base _, fun i => hC.apartA _, fun i => hC.apartB _, fun _ _ h => hC.apart _ _ (hf.ne h),
    fun i => hC.meetA _, fun i => hC.meetB _, fun _ _ h => hC.meet _ _ (hf.ne h)⟩

theorem at_most_three : AtMostThree := by
  classical
  intro V v A B hS n C hC hn
  by_contra h0
  have h4 : {i | ¬UsesX v A (C i)}.ncard = 4 := by
    have := at_most_four v A B hS C hC; omega
  set S := {i | ¬UsesX v A (C i)} with hSdef
  have hcard : S.toFinset.card = 4 := by rw [← Set.ncard_eq_toFinset_card']; exact h4
  let f : Fin 4 ↪o Fin n := S.toFinset.orderEmbOfFin hcard
  have hf : ∀ i, f i ∈ S := fun i => Set.mem_toFinset.1 (Finset.orderEmbOfFin_mem _ hcard i)
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S.toFinset := by
    by_contra h
    push Not at h
    have : S.toFinset = Finset.univ := Finset.eq_univ_of_forall h
    rw [this, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have ne : ∀ i, f i ≠ j := fun i e => hj (Set.mem_toFinset.2 (e ▸ hf i))
  exact no_seventh v A B hS (fun i => C (f i)) (hC.sub f f.injective) hf (C j) (hC.base j) (hC.apartA j)
    (hC.apartB j) (fun i => hC.apart _ _ (ne i)) (hC.meetA j) (hC.meetB j) (fun i => hC.meet _ _ (ne i))

theorem seven_bases : SevenBases := by
  classical
  intro V v A B hS C hC
  have h3 := at_most_three v A B hS C hC le_rfl
  have hc := Set.ncard_add_ncard_compl {i | UsesX v A (C i)}
  have e : {i | UsesX v A (C i)}ᶜ = {i | ¬UsesX v A (C i)} := rfl
  rw [e] at hc
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hc
  have h2 : 2 ≤ {i | UsesX v A (C i)}.ncard := by omega
  refine ⟨h2, ?_⟩
  obtain ⟨i, hi, j, hj, hij⟩ := (Set.one_lt_ncard (Set.toFinite _)).1 h2
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hj
  have hA := hS.baseA
  have hB := hS.baseB
  have hx := hS.rays
  have nz : ∀ w, ⟪v w, v w⟫_ℝ ≠ 0 := fun w => inner_self_ne_zero.2 (hx.1 w)
  have iA : ∀ c d, c ≠ d → A c ≠ A d := fun c d h e => nz (A c) (by have := hA c d h; rwa [← e] at this)
  have iB : ∀ c d, c ≠ d → B c ≠ B d := fun c d h e => nz (B c) (by have := hB c d h; rwa [← e] at this)
  -- a ray of `A` other than `X` is not in `B`
  have AB : ∀ c d, c ≠ 2 → d ≠ 2 → A c ≠ B d := by
    intro c d hc hd e
    apply hS.different
    obtain ⟨U, h, bb, N, hb⟩ := exists_norm hS
    exfalso
    have key : ∀ α β, (![A 0, A 1] : Fin 2 → V) α ≠ bb β := by
      intro α β e
      have l1 := N.la α
      have l2 := N.lb β
      rw [← e] at l2
      obtain ⟨s, hs, h0, h1, -⟩ := l1
      obtain ⟨s', hs', h0', h1', -⟩ := l2
      have hh := N.pos.ne'
      rw [h0] at h0'
      rw [h1] at h1'
      rcases fin2 α with rfl | rfl <;> rcases fin2 β with rfl | rfl <;>
        simp [ax, ay, bx, by', hs', hh] at h0' h1' <;>
        first | exact hs' h0'.symm | exact hs' h1'.symm
    have hc' : c = 0 ∨ c = 1 := by omega
    have hd' : d = 0 ∨ d = 1 := by omega
    have ea : ∃ α, (![A 0, A 1] : Fin 2 → V) α = A c := by
      rcases hc' with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    have eb : ∃ β, bb β = B d := by
      rcases hb with ⟨p, p'⟩ | ⟨p, p'⟩ <;> rcases hd' with rfl | rfl
      · exact ⟨0, p⟩
      · exact ⟨1, p'⟩
      · exact ⟨1, p'⟩
      · exact ⟨0, p⟩
    obtain ⟨α, ea⟩ := ea
    obtain ⟨β, eb⟩ := eb
    exact key α β (by rw [ea, eb, e])
  have cA := hC.apartA
  have cB := hC.apartB
  refine ⟨![A 0, A 1, B 0, B 1, C i a, C j b], ?_, ?_⟩
  · have n1 := iA 0 1 (by decide)
    have n2 := iB 0 1 (by decide)
    have n3 := AB 0 0 (by decide) (by decide)
    have n4 := AB 0 1 (by decide) (by decide)
    have n5 := AB 1 0 (by decide) (by decide)
    have n6 := AB 1 1 (by decide) (by decide)
    have n7 := hC.apart i j hij a b
    intro p q h
    fin_cases p <;> fin_cases q <;> first
      | rfl
      | exact absurd h n1 | exact absurd h.symm n1 | exact absurd h n2 | exact absurd h.symm n2
      | exact absurd h n3 | exact absurd h.symm n3 | exact absurd h n4 | exact absurd h.symm n4
      | exact absurd h n5 | exact absurd h.symm n5 | exact absurd h n6 | exact absurd h.symm n6
      | exact absurd h n7 | exact absurd h.symm n7
      | exact absurd h (cA _ _ _) | exact absurd h.symm (cA _ _ _)
      | exact absurd h (cB _ _ _) | exact absurd h.symm (cB _ _ _)
  · intro p
    fin_cases p
    · exact hA 0 2 (by decide)
    · exact hA 1 2 (by decide)
    · show ⟪v (B 0), v (A 2)⟫_ℝ = 0
      rw [hS.common]; exact hB 0 2 (by decide)
    · show ⟪v (B 1), v (A 2)⟫_ℝ = 0
      rw [hS.common]; exact hB 1 2 (by decide)
    · exact ha
    · exact hb

end SharedRaySix
