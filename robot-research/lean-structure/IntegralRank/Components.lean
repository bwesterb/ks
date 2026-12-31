import IntegralRank.Smith

/-!
# At most `H - 3` components (057zzax, section 3)

READ THIS.  `componentBound`: the ordinary graph of an independent list with a dependence without zero terms has at most `H - 3` components, `H` the number of high rays.  The function that is constant up to the side
sign on each component gives a relation between the projectors of the high rays; `three`: three rays that are not a base have no relation of their projectors with a multiple of the identity; so the entries at the
other `H - 3` high rays determine the function.  Used of the dependence: only that the ordinary graph has two sides.  Nothing assumed.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays)
open EvenBases (mult used mem_used mult_pos)
open ModularRank

namespace IntegralRank

/-! ### Three projectors -/

/-- A vector at a right angle to `u` and not to `z`. -/
theorem off {u z : E} (u0 : u ≠ 0) (h : ∀ r : ℝ, z ≠ r • u) : ∃ w : E, ⟪w, u⟫_ℝ = 0 ∧ ⟪w, z⟫_ℝ ≠ 0 := by
  have uu : ⟪u, u⟫_ℝ ≠ 0 := inner_self_ne_zero.2 u0
  set w := z - (⟪u, z⟫_ℝ / ⟪u, u⟫_ℝ) • u with hw
  have o : ⟪w, u⟫_ℝ = 0 := by rw [hw, inner_sub_left, real_inner_smul_left, real_inner_comm u z]; field_simp; ring
  refine ⟨w, o, fun k => h (⟪u, z⟫_ℝ / ⟪u, u⟫_ℝ) (sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_))⟩
  change ⟪w, w⟫_ℝ = 0
  nth_rw 2 [hw]
  rw [inner_sub_right, real_inner_smul_right, k, o]; ring

/-- A vector at right angles to two others. -/
theorem normal (a b : E) : ∃ w : E, w ≠ 0 ∧ ⟪a, w⟫_ℝ = 0 ∧ ⟪b, w⟫_ℝ = 0 := by
  let F : E →ₗ[ℝ] ℝ × ℝ := (innerₛₗ ℝ a).prod (innerₛₗ ℝ b)
  have k : LinearMap.ker F ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by rw [finrank_euclideanSpace_fin, Module.finrank_prod, Module.finrank_self]; norm_num)
  obtain ⟨w, hw, w0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot k
  have := LinearMap.mem_ker.1 hw
  exact ⟨w, w0, congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- A relation `p P_a + q P_b + r P_c = k I` with `k ≠ 0`: `c` is at right angles to `a` and `b`. -/
theorem third_right {a b c : E} {p q r k : ℝ} (k0 : k ≠ 0) (h : ∀ w w' : E, p * (⟪w, a⟫_ℝ * ⟪a, w'⟫_ℝ) + q * (⟪w, b⟫_ℝ * ⟪b, w'⟫_ℝ) + r * (⟪w, c⟫_ℝ * ⟪c, w'⟫_ℝ) = k * ⟪w, w'⟫_ℝ) :
    ⟪a, c⟫_ℝ = 0 ∧ ⟪b, c⟫_ℝ = 0 := by
  obtain ⟨w, w0, wa, wb⟩ := normal a b
  have wa' : ⟪w, a⟫_ℝ = 0 := (real_inner_comm _ _).trans wa
  have wb' : ⟪w, b⟫_ℝ = 0 := (real_inner_comm _ _).trans wb
  have s := h w w
  have nz : r * ⟪w, c⟫_ℝ ≠ 0 := fun z => by
    rw [wa, wb] at s
    exact mul_ne_zero k0 (inner_self_ne_zero.2 w0) (by linear_combination ⟪c, w⟫_ℝ * z - s)
  have ha := h w a; have hb := h w b
  rw [wa', wb'] at ha; rw [wa', wb'] at hb
  exact ⟨(real_inner_comm _ _).trans (mul_left_cancel₀ nz (by linear_combination ha)), (real_inner_comm _ _).trans (mul_left_cancel₀ nz (by linear_combination hb))⟩

/-- **Three rays that are not a base** have no relation between their projectors and the identity. -/
theorem three {a b c : E} (a0 : a ≠ 0) (b0 : b ≠ 0) (ab : ∀ r : ℝ, b ≠ r • a) (ac : ∀ r : ℝ, c ≠ r • a) (bc : ∀ r : ℝ, c ≠ r • b)
    (no : ¬(⟪a, b⟫_ℝ = 0 ∧ ⟪a, c⟫_ℝ = 0 ∧ ⟪b, c⟫_ℝ = 0)) {p q r k : ℝ}
    (h : ∀ w w' : E, p * (⟪w, a⟫_ℝ * ⟪a, w'⟫_ℝ) + q * (⟪w, b⟫_ℝ * ⟪b, w'⟫_ℝ) + r * (⟪w, c⟫_ℝ * ⟪c, w'⟫_ℝ) = k * ⟪w, w'⟫_ℝ) : p = 0 ∧ q = 0 ∧ r = 0 := by
  have k0 : k = 0 := by
    by_contra k0
    obtain ⟨h1, h2⟩ := third_right k0 h
    obtain ⟨h3, -⟩ := third_right (a := a) (b := c) (c := b) (p := p) (q := r) (r := q) k0 fun w w' => by rw [← h w w']; ring
    exact no ⟨h3, h1, h2⟩
  have rev : ∀ {u v : E}, u ≠ 0 → (∀ r : ℝ, v ≠ r • u) → v ≠ 0 → ∀ r : ℝ, u ≠ r • v := fun {u v} u0 h v0 r e => by
    have r0 : r ≠ 0 := by rintro rfl; exact u0 (by rw [e, zero_smul])
    exact h r⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ r0, one_smul])
  have c0 : c ≠ 0 := fun e => ac 0 (by rw [e, zero_smul])
  have fl : ∀ {u v : E}, ⟪u, v⟫_ℝ = 0 → ⟪v, u⟫_ℝ = 0 := fun h => (real_inner_comm _ _).trans h
  have fl' : ∀ {u v : E}, ⟪u, v⟫_ℝ ≠ 0 → ⟪v, u⟫_ℝ ≠ 0 := fun h k => h (fl k)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨w, h1, h2⟩ := off b0 (rev a0 ab b0); obtain ⟨w', h3, h4⟩ := off c0 (rev a0 ac c0)
    have := h w w'
    rw [h1, fl h3, k0] at this
    exact (mul_eq_zero.1 (by linear_combination this : p * (⟪w, a⟫_ℝ * ⟪a, w'⟫_ℝ) = 0)).resolve_right (mul_ne_zero h2 (fl' h4))
  · obtain ⟨w, h1, h2⟩ := off a0 ab; obtain ⟨w', h3, h4⟩ := off c0 (rev b0 bc c0)
    have := h w w'
    rw [h1, fl h3, k0] at this
    exact (mul_eq_zero.1 (by linear_combination this : q * (⟪w, b⟫_ℝ * ⟪b, w'⟫_ℝ) = 0)).resolve_right (mul_ne_zero h2 (fl' h4))
  · obtain ⟨w, h1, h2⟩ := off a0 ac; obtain ⟨w', h3, h4⟩ := off b0 bc
    have := h w w'
    rw [h1, fl h3, k0] at this
    exact (mul_eq_zero.1 (by linear_combination this : r * (⟪w, c⟫_ℝ * ⟪c, w'⟫_ℝ) = 0)).resolve_right (mul_ne_zero h2 (fl' h4))

/-! ### The sides of the ordinary graph -/

variable {V : Type} [DecidableEq V] {T : Finset (Finset V)}

theorem two_at {R : Type*} [AddCommMonoid R] (g : Finset V → R) {v : V} (m : mult T v = 2) {s t : T} (st : s ≠ t) (hs : v ∈ s.1) (ht : v ∈ t.1) : rel T g v = g s.1 + g t.1 := by
  have ne : s.1 ≠ t.1 := fun e => st (Subtype.ext e)
  have : T.filter (fun u => v ∈ u) = {s.1, t.1} := (eq_of_subset_of_card_le (insert_subset (mem_filter.2 ⟨s.2, hs⟩) (singleton_subset_iff.2 (mem_filter.2 ⟨t.2, ht⟩))) (by rw [card_pair ne]; exact m.le)).symm
  rw [rel, this, sum_pair ne]

/-- **Two sides**: a sign for each base, opposite at the ends of every edge. -/
theorem sides {K : Type} [Field K] {c : Finset V → K} (two : (2 : K) ≠ 0) (c0 : ∀ t ∈ T, c t ≠ 0) (hc : ∀ v, rel T c v = 0) :
    ∃ σ : T → ℝ, (∀ t, σ t = 1 ∨ σ t = -1) ∧ ∀ s t, (ordinary T).Adj s t → σ s + σ t = 0 := by
  classical
  have adj : ∀ s t, (ordinary T).Adj s t → c s.1 = -c t.1 := fun s t ⟨st, v, m, h1, h2⟩ => by
    have := hc v; rw [two_at c m st h1 h2] at this; exact eq_neg_of_add_eq_zero_left this
  have pm : ∀ s t, (ordinary T).Walk s t → c t.1 = c s.1 ∨ c t.1 = -c s.1 := fun s t w => by
    induction w with
    | nil => exact Or.inl rfl
    | cons a _ ih => rw [adj _ _ a, neg_neg]; exact ih.symm
  choose root hr using fun C : (ordinary T).ConnectedComponent => C.exists_rep
  have pr : ∀ t, c t.1 = c (root ((ordinary T).connectedComponentMk t)).1 ∨ c t.1 = -c (root ((ordinary T).connectedComponentMk t)).1 := fun t =>
    (SimpleGraph.ConnectedComponent.exact (hr ((ordinary T).connectedComponentMk t))).elim fun w => pm _ t w
  refine ⟨fun t => if c t.1 = c (root ((ordinary T).connectedComponentMk t)).1 then 1 else -1, fun t => by dsimp only; split_ifs <;> simp, fun s t a => ?_⟩
  have e : (ordinary T).connectedComponentMk s = (ordinary T).connectedComponentMk t := SimpleGraph.ConnectedComponent.sound a.reachable
  dsimp only
  rw [e, adj s t a]
  have z := pr t
  have r0 := c0 _ (root ((ordinary T).connectedComponentMk t)).2
  set ρ := c (root ((ordinary T).connectedComponentMk t)).1
  have ne : -ρ ≠ ρ := fun k => r0 ((mul_eq_zero.1 (by linear_combination -k : (2 : K) * ρ = 0)).resolve_left two)
  rcases z with z | z <;> rw [z]
  · rw [ite_eq_right ne, ite_eq_left rfl]; norm_num
  · rw [neg_neg, ite_eq_left rfl, ite_eq_right ne]; norm_num

/-! ### The bound -/

variable {x : V → E}

theorem mem_high {v : V} : v ∈ high T ↔ 3 ≤ mult T v := by
  rw [high, mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mult_pos.2 (by omega), h⟩⟩

/-- Three high rays that are not a base. -/
theorem exists_three (h : EvenBases.Unit x T) (four : 4 ≤ (high T).card) : ∃ a ∈ high T, ∃ b ∈ high T, ∃ c ∈ high T, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬(⟪x a, x b⟫_ℝ = 0 ∧ ⟪x a, x c⟫_ℝ = 0 ∧ ⟪x b, x c⟫_ℝ = 0) := by
  obtain ⟨S, sub, c4⟩ := exists_subset_card_eq four
  obtain ⟨a, b, c, d, ab, ac, ad, bc, bd, cd, rfl⟩ := card_eq_four.1 c4
  have A := sub (show a ∈ _ by simp); have B := sub (show b ∈ _ by simp); have C := sub (show c ∈ _ by simp); have D := sub (show d ∈ _ by simp)
  by_cases k : ⟪x a, x b⟫_ℝ = 0 ∧ ⟪x a, x c⟫_ℝ = 0 ∧ ⟪x b, x c⟫_ℝ = 0
  · exact ⟨a, A, b, B, d, D, ab, ad, bd, fun k' => cd (h.sq a b c d ab ⟨ac, k.2.1⟩ ⟨bc, k.2.2⟩ ⟨ad, k'.2.1⟩ ⟨bd, k'.2.2⟩)⟩
  · exact ⟨a, A, b, B, c, C, ab, ac, bc, k⟩

theorem bound_unit (h : EvenBases.Unit x T) (ind : Indep ℝ T) (lo : ∀ v ∈ used T, 2 ≤ mult T v) {σ : T → ℝ} (s1 : ∀ t, σ t = 1 ∨ σ t = -1) (s2 : ∀ s t, (ordinary T).Adj s t → σ s + σ t = 0)
    (four : 4 ≤ (high T).card) : comps T + 3 ≤ (high T).card := by
  classical
  obtain ⟨a, A, b, B, c, C, ab, ac, bc, no⟩ := exists_three h four
  let H := high T \ {a, b, c}
  -- the function on the bases that a function on the components gives
  let g : ((ordinary T).ConnectedComponent → ℝ) → Finset V → ℝ := fun φ t => if ht : t ∈ T then σ ⟨t, ht⟩ * φ ((ordinary T).connectedComponentMk ⟨t, ht⟩) else 0
  have hg : ∀ φ (t : T), g φ t.1 = σ t * φ ((ordinary T).connectedComponentMk t) := fun φ t => by simp [g]
  have g_add : ∀ φ ψ t, g (φ + ψ) t = g φ t + g ψ t := fun φ ψ t => by simp only [g]; split_ifs <;> simp [mul_add]
  have g_smul : ∀ (r : ℝ) φ t, g (r • φ) t = r * g φ t := fun r φ t => by simp only [g]; split_ifs <;> simp [mul_left_comm]
  let F : ((ordinary T).ConnectedComponent → ℝ) →ₗ[ℝ] (H → ℝ) :=
    { toFun := fun φ v => rel T (g φ) v.1
      map_add' := fun φ ψ => by ext v; simp only [rel, g_add, sum_add_distrib, Pi.add_apply]
      map_smul' := fun r φ => by ext v; simp only [rel, g_smul, ← mul_sum, Pi.smul_apply, RingHom.id_apply, smul_eq_mul] }
  have inj : Function.Injective F := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun φ hφ => ?_)
    have out : ∀ v, v ≠ a → v ≠ b → v ≠ c → rel T (g φ) v = 0 := fun v va vb vc => by
      by_cases hv : v ∈ used T
      · rcases (lo v hv).eq_or_lt with m | m
        · obtain ⟨s, t, st, e⟩ := card_eq_two.1 m.symm
          have hs := mem_filter.1 (e.symm ▸ mem_insert_self s {t} : s ∈ T.filter fun t => v ∈ t)
          have ht := mem_filter.1 (e.symm ▸ mem_insert_of_mem (mem_singleton_self t) : t ∈ T.filter fun t => v ∈ t)
          have ne : (⟨s, hs.1⟩ : T) ≠ ⟨t, ht.1⟩ := fun k => st (congrArg Subtype.val k)
          have ad : (ordinary T).Adj ⟨s, hs.1⟩ ⟨t, ht.1⟩ := ⟨ne, v, m.symm, hs.2, ht.2⟩
          rw [two_at (g φ) m.symm ne hs.2 ht.2, hg, hg, SimpleGraph.ConnectedComponent.sound ad.reachable, ← add_mul, s2 _ _ ad, zero_mul]
        · exact congrFun hφ ⟨v, mem_sdiff.2 ⟨mem_high.2 m, by simp [va, vb, vc]⟩⟩
      · exact rel_unused _ hv
    have sub : ({a, b, c} : Finset V) ⊆ used T := fun v hv => by
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> exact (mem_filter.1 ‹_›).1
    have z := three (h.ne_zero a) (h.ne_zero b) (h.lines a b ab) (h.lines a c ac) (h.lines b c bc) no (p := rel T (g φ) a) (q := rel T (g φ) b) (r := rel T (g φ) c) (k := ∑ t ∈ T, g φ t) fun w w' => by
      rw [← frame_rel h (g φ) w w', ← sum_subset sub fun v _ hv => ?_]
      · rw [sum_insert (by simp [ab, ac]), sum_insert (by simp [bc]), sum_singleton]; simp only [pr]; ring
      · simp only [mem_insert, mem_singleton, not_or] at hv
        rw [out v hv.1 hv.2.1 hv.2.2, zero_mul]
    have all : ∀ v, rel T (g φ) v = 0 := fun v => by
      by_cases va : v = a
      · rw [va]; exact z.1
      by_cases vb : v = b
      · rw [vb]; exact z.2.1
      by_cases vc : v = c
      · rw [vc]; exact z.2.2
      exact out v va vb vc
    have g0 := ind _ all
    ext C
    obtain ⟨t, rfl⟩ := C.exists_rep
    have := g0 t.1 t.2
    rw [hg] at this
    exact (mul_eq_zero.1 this).resolve_left (by rcases s1 t with e | e <;> rw [e] <;> norm_num)
  have fin := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_sdiff_of_subset (by
    intro v hv; simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl <;> assumption), card_eq_three.2 ⟨a, b, c, ab, ac, bc, rfl⟩] at fin
  rw [comps, Nat.card_eq_fintype_card]; omega

/-- **Section 3.** -/
theorem componentBound : ComponentBound := fun V _ x T K _ c two hx hT ind c0 hc four => by
  obtain ⟨y, h1, h2, h3, -⟩ := exists_unit_pr hx
  obtain ⟨σ, s1, s2⟩ := sides two c0 hc
  exact bound_unit (unit_of' h1 h2 h3 hT) ind (two_le c0 hc) s1 s2 four

end IntegralRank
