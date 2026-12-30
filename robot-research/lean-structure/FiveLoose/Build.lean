import FiveLoose.Struct

/-!
# The cases (4, 4) and (3, 5)

From the numbers of math-model 041b alone: the bases through `h` and those of `Y` correspond, one base of `Y` joins the two bases of `Z`
that miss `h`, the others have a ray of `Q` each.  So the list is `bases4` or `bases3`.
-/

open Classical
open TriangleRules Exchange Cutting SharedDegree OneException FiveLoose.Search
open scoped InnerProductSpace
set_option linter.unusedSectionVars false

namespace FiveLoose
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {h : V}

/-- What is known of a base of `Y`: the ray `m` shared with the base `h, m, p`. -/
structure Mate (T : Finset (Finset V)) (h : V) (A : Finset V) (m p : V) : Prop where
  mem : ({h, m, p} : Finset V) ∈ marked T h
  hm : m ∈ A
  only : ∀ B ∈ marked T h, (ordGraph h).Adj B A → B = {h, m, p}

/-- A base of `Y` with a ray `q` of `Q` and the ray `s` shared with `X`. -/
structure Arm (T : Finset (Finset V)) (h : V) (A X : Finset V) (m p s q : V) : Prop extends Mate T h A m p where
  eq : A = {m, s, q}
  hq : q ∈ sideQ T h
  hX : X ∈ sideZ T h ∧ h ∉ X
  hs : s ∈ X

section
variable (S : Indep x T h) (hn : (Partial.raysOf T).card ≤ 30) (h0 : (alone T h).card = 0) (hY : (sideY T h).card = (marked T h).card)
include S hn h0 hY

omit hn in
theorem mate {A : Finset V} (hA : A ∈ sideY T h) : ∃ m p, Mate T h A m p := by
  have h2 := Finset.card_eq_zero.1 h0
  have yT : ∀ {A}, A ∈ sideY T h → A ∈ T := fun hA => (mem_free.1 (Y_sub hA)).1
  have yh : ∀ {A}, A ∈ sideY T h → h ∉ A := fun hA => (mem_unmarked.1 (free_unmarked (Y_sub hA))).2
  have ge : ∀ B ∈ marked T h, 1 ≤ (nbY T h B).card := fun B hB => S.one_nbr (by rw [h2, Finset.sdiff_empty]; exact hB)
  have hU : ((marked T h).biUnion (nbY T h)).card = ∑ B ∈ marked T h, (nbY T h B).card := Finset.card_biUnion fun B hB C hC n => by
    refine Finset.disjoint_left.2 fun A hA hA' => n ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hA
    exact S.one_marked (yT h1) (yh h1) hB hC h2 (Finset.mem_filter.1 hA').2
  have hUs : (marked T h).biUnion (nbY T h) ⊆ sideY T h := Finset.biUnion_subset.2 fun B _ => Finset.filter_subset _ _
  have ge' := Finset.sum_le_sum ge
  rw [Finset.sum_const, smul_eq_mul, mul_one] at ge'
  have hUe : (marked T h).biUnion (nbY T h) = sideY T h := Finset.eq_of_subset_of_card_le hUs (by omega)
  have hA' := hA
  rw [← hUe] at hA'
  obtain ⟨B, hB, h3⟩ := Finset.mem_biUnion.1 hA'
  obtain ⟨-, e⟩ := Finset.mem_filter.1 h3
  obtain ⟨n, u, hu, uB, uA⟩ := id e
  obtain ⟨hBT, hhB⟩ := mem_marked.1 hB
  obtain ⟨p, hp, ph, pu, -⟩ := third (S.three hBT) hhB uB hu.symm
  have hB' : ({h, u, p} : Finset V) = B := base_eq (S.three hBT) hhB uB hp hu.symm ph.symm pu.symm
  exact ⟨u, p, hB' ▸ hB, uA, fun C hC e' => by rw [hB']; exact S.one_marked (yT hA) (yh hA) hC hB e' e⟩

/-- A ray of a base of `Y` other than `m` is in `Q` or in a base of `Z` that misses `h`. -/
theorem other {A : Finset V} (hA : A ∈ sideY T h) {m p u : V} (H : Mate T h A m p) (hu : u ∈ A) (n : u ≠ m) :
    u ∈ sideQ T h ∨ ∃ X, (X ∈ sideZ T h ∧ h ∉ X) ∧ u ∈ X := by
  by_contra! hcon
  obtain ⟨X, hX, huX⟩ : ∃ X ∈ sideZ T h, u ∈ X := by
    by_contra! h1; exact hcon.1 (Indep.mem_Q.2 ⟨⟨A, hA, hu⟩, h1⟩)
  have hAT := (mem_free.1 (Y_sub hA)).1
  have hAh := (mem_unmarked.1 (free_unmarked (Y_sub hA))).2
  have hhX : h ∈ X := by by_contra e; exact hcon.2 X ⟨hX, e⟩ huX
  have hXT := (mem_Z.1 hX).1
  have nXA : X ≠ A := fun e => hAh (e ▸ hhX)
  have e := H.only X (mem_marked.2 ⟨hXT, hhX⟩) ⟨nXA, u, fun e => hAh (e ▸ hu), huX, hu⟩
  exact n (S.share hXT hAT nXA huX (by rw [e]; simp) hu H.hm)

/-- A base of `Y`: an arm, or it joins two bases of `Z` that miss `h`. -/
theorem kinds {A : Finset V} (hA : A ∈ sideY T h) : ∃ m p, (∃ s q X, Arm T h A X m p s q) ∨
    (∀ q ∈ sideQ T h, q ∉ A) ∧ Mate T h A m p ∧ ∃ l r X X', A = {m, l, r} ∧ (X ∈ sideZ T h ∧ h ∉ X) ∧ (X' ∈ sideZ T h ∧ h ∉ X') ∧ X ≠ X' ∧ l ∈ X ∧ r ∈ X' := by
  obtain ⟨m, p, H⟩ := mate S h0 hY hA
  refine ⟨m, p, ?_⟩
  have hAT := (mem_free.1 (Y_sub hA)).1
  have h3 := S.three hAT
  obtain ⟨u, hu, um⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) m
  obtain ⟨v, hv, vm, vu, -⟩ := third h3 H.hm hu um.symm
  have e : ({m, u, v} : Finset V) = A := base_eq h3 H.hm hu hv um.symm vm.symm vu.symm
  have e' : ({m, v, u} : Finset V) = A := base_eq h3 H.hm hv hu vm.symm um.symm vu
  by_cases hq : ∃ q ∈ sideQ T h, q ∈ A
  · left
    have arm : ∀ {s q}, ({m, s, q} : Finset V) = A → s ∈ A → q ∈ A → s ≠ m → s ≠ q → q ∈ sideQ T h → ∃ s q X, Arm T h A X m p s q := by
      intro s q e hs hqA sm sq hq
      rcases other S hn h0 hY hA H hs sm with h4 | ⟨X, h4, h5⟩
      · exact absurd (S.Q_one hA h4 hq hs hqA) sq
      · exact ⟨s, q, X, ⟨H, e.symm, hq, h4, h5⟩⟩
    obtain ⟨q, hq, hqA⟩ := hq
    have hqA' := hqA
    rw [← e] at hqA'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqA'
    rcases hqA' with rfl | rfl | rfl
    · refine absurd ?_ ((Indep.mem_Q.1 hq).2 _ (Indep.marked_mem_Z H.mem)); simp
    · exact arm e' hv hu vm vu hq
    · exact arm e hu hv um vu.symm hq
  · right
    push Not at hq
    obtain ⟨X, h4, h5⟩ := (other S hn h0 hY hA H hu um).resolve_left fun e => hq u e hu
    obtain ⟨X', h6, h7⟩ := (other S hn h0 hY hA H hv vm).resolve_left fun e => hq v e hv
    refine ⟨hq, H, u, v, X, X', e.symm, h4, h6, fun e => ?_, h5, h7⟩
    subst e
    exact vu (S.share (mem_Z.1 h4.1).1 hAT (fun e => (mem_Z.1 h4.1).2 (e ▸ Y_sub hA)) h7 h5 hv hu)

/-- The base without a ray of `Q`, and the others. -/
theorem parts : ∃ A₀ ∈ sideY T h, (∀ q ∈ sideQ T h, q ∉ A₀) ∧ ∀ A ∈ sideY T h, A ≠ A₀ → ∃ q ∈ sideQ T h, q ∈ A := by
  have h1 := (S.five hn).1
  set F := (sideY T h).filter fun A => ∃ q ∈ sideQ T h, q ∈ A with hF
  have ex : ∀ q, ∃ A, q ∈ sideQ T h → A ∈ sideY T h ∧ q ∈ A := fun q => by
    by_cases e : q ∈ sideQ T h
    · obtain ⟨⟨A, hA, h2⟩, -⟩ := Indep.mem_Q.1 e; exact ⟨A, fun _ => ⟨hA, h2⟩⟩
    · exact ⟨∅, fun e' => absurd e' e⟩
  choose a ha using ex
  have e1 : F = (sideQ T h).image a := by
    ext A
    simp only [hF, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hA, q, hq, hqA⟩
      refine ⟨q, hq, ?_⟩
      by_contra n
      exact S.free_disj (Y_sub (ha q hq).1) (Y_sub hA) n (ha q hq).2 hqA
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(ha q hq).1, q, hq, (ha q hq).2⟩
  have e2 : F.card = (sideQ T h).card := by
    rw [e1, Finset.card_image_of_injOn fun q hq r hr e => ?_]
    have hq := Finset.mem_coe.1 hq
    have hr := Finset.mem_coe.1 hr
    have e : a q = a r := e
    exact S.Q_one (ha q hq).1 hq hr (ha q hq).2 (e ▸ (ha r hr).2)
  have e3 : (sideY T h \ F).card = 1 := by
    have hsub : F ⊆ sideY T h := Finset.filter_subset _ _
    have := Finset.card_sdiff_add_card_eq_card hsub
    omega
  obtain ⟨A₀, hA₀⟩ := Finset.card_eq_one.1 e3
  have h4 : A₀ ∈ sideY T h \ F := by rw [hA₀]; simp
  obtain ⟨h5, h6⟩ := Finset.mem_sdiff.1 h4
  refine ⟨A₀, h5, fun q hq h7 => h6 (Finset.mem_filter.2 ⟨h5, q, hq, h7⟩), fun A hA n => ?_⟩
  by_contra h8
  have : A ∈ sideY T h \ F := Finset.mem_sdiff.2 ⟨hA, fun e => h8 (Finset.mem_filter.1 e).2⟩
  rw [hA₀, Finset.mem_singleton] at this; exact n this

omit hn in
/-- Every base through `h` is the mate of one of `Y`. -/
theorem marked_form {B : Finset V} (hB : B ∈ marked T h) : ∃ A ∈ sideY T h, ∀ m p, Mate T h A m p → B = {h, m, p} := by
  have := S.one_nbr (B := B) (by rw [Finset.card_eq_zero.1 h0, Finset.sdiff_empty]; exact hB)
  obtain ⟨A, hA⟩ := Finset.card_pos.1 (by omega : 0 < (nbY T h B).card)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hA
  exact ⟨A, h1, fun m p H => H.only B hB h2⟩
end

theorem small_of {bases : List (ℕ × ℕ × ℕ)} {L0 : ℕ} (H : ∀ t ∈ bases, t.1 < L0 ∧ t.2.1 < L0 ∧ t.2.2 < L0) : ∀ t ∈ bases, ∀ a, inT a t → a < L0 := by
  rintro t ht a (rfl | rfl | rfl)
  exacts [(H t ht).1, (H t ht).2.1, (H t ht).2.2]
theorem small3 : ∀ t ∈ bases3, ∀ a, inT a t → a < 15 := small_of (by decide)
theorem small4 : ∀ t ∈ bases4, ∀ a, inT a t → a < 18 := small_of (by decide)

/-- **Names, `t = 3`.** -/
theorem build3 (S : Indep x T h) (h0 : (alone T h).card = 0) (hY : (sideY T h).card = (marked T h).card) (hl : (loose T h).card = 5) {A₀ A₁ A₂ X X' : Finset V}
    {m₀ p₀ l r m₁ p₁ s₁ q₁ m₂ p₂ s₂ q₂ : V} (y₀ : A₀ ∈ sideY T h) (y₁ : A₁ ∈ sideY T h) (y₂ : A₂ ∈ sideY T h) (H₀ : Mate T h A₀ m₀ p₀) (e₀ : A₀ = {m₀, l, r})
    (hX : X ∈ sideZ T h) (hX' : X' ∈ sideZ T h) (hlX : l ∈ X) (hrX : r ∈ X') (H₁ : Arm T h A₁ X m₁ p₁ s₁ q₁) (H₂ : Arm T h A₂ X' m₂ p₂ s₂ q₂)
    (n₁ : A₀ ≠ A₁) (n₂ : A₀ ≠ A₂) (hYc : ∀ A ∈ sideY T h, A = A₀ ∨ A = A₁ ∨ A = A₂) (hZc : ∀ B ∈ sideZ T h, h ∉ B → B = X ∨ B = X') :
    ∃ g, Lbl T h 3 15 bases3 g ∧ g 0 = h ∧ g 7 = q₁ ∧ g 9 = q₂ := by
  have ls : l ≠ s₁ := fun e => S.free_disj (Y_sub y₀) (Y_sub y₁) n₁ (by rw [e₀]; simp : l ∈ A₀) (by rw [H₁.eq, e]; simp)
  have rs : r ≠ s₂ := fun e => S.free_disj (Y_sub y₀) (Y_sub y₂) n₂ (by rw [e₀]; simp : r ∈ A₀) (by rw [H₂.eq, e]; simp)
  obtain ⟨u, hu, ul, us, -⟩ := third (S.three (mem_Z.1 hX).1) hlX H₁.hs ls
  obtain ⟨v, hv, vr, vs, -⟩ := third (S.three (mem_Z.1 hX').1) hrX H₂.hs rs
  have eX : X = {l, s₁, u} := (base_eq (S.three (mem_Z.1 hX).1) hlX H₁.hs hu ls ul.symm us.symm).symm
  have eX' : X' = {r, s₂, v} := (base_eq (S.three (mem_Z.1 hX').1) hrX H₂.hs hv rs vr.symm vs.symm).symm
  have f₀ := e₀ ▸ y₀
  have f₁ := H₁.eq ▸ y₁
  have f₂ := H₂.eq ▸ y₂
  have f := eX ▸ hX
  have f' := eX' ▸ hX'
  let g : ℕ → V := fun a => [h, m₀, m₁, m₂, l, r, s₁, q₁, s₂, q₂, p₀, p₁, p₂, u, v].getD a h
  refine ⟨g, ⟨rfl, fun A hA => ?_, fun t ht hy => ?_, fun t ht hy => ?_, by rw [hl], fun t ht a ha => ?_⟩, rfl, rfl, rfl⟩
  · by_cases hZ : A ∈ sideZ T h
    · right
      by_cases hhA : h ∈ A
      · obtain ⟨A', h1, h2⟩ := marked_form S h0 hY (mem_marked.2 ⟨hA, hhA⟩)
        rcases hYc A' h1 with rfl | rfl | rfl
        · exact ⟨(0, 1, 10), by simp [bases3], h2 _ _ H₀⟩
        · exact ⟨(0, 2, 11), by simp [bases3], h2 _ _ H₁.toMate⟩
        · exact ⟨(0, 3, 12), by simp [bases3], h2 _ _ H₂.toMate⟩
      · rcases hZc A hZ hhA with rfl | rfl
        · exact ⟨(4, 6, 13), by simp [bases3], eX⟩
        · exact ⟨(5, 8, 14), by simp [bases3], eX'⟩
    · have hf : A ∈ free T h := by by_contra e; exact hZ (mem_Z.2 ⟨hA, e⟩)
      by_cases hy : A ∈ sideY T h
      · right
        rcases hYc A hy with rfl | rfl | rfl
        · exact ⟨(1, 4, 5), by simp [bases3], e₀⟩
        · exact ⟨(2, 6, 7), by simp [bases3], H₁.eq⟩
        · exact ⟨(3, 8, 9), by simp [bases3], H₂.eq⟩
      · exact Or.inl (by rw [loose_eq]; exact Finset.mem_sdiff.2 ⟨hf, hy⟩)
  · simp only [bases3, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact absurd hy (by decide)
      | exact f₀
      | exact f₁
      | exact f₂
  · simp only [bases3, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact absurd (by decide) hy
      | exact Indep.marked_mem_Z H₀.mem
      | exact Indep.marked_mem_Z H₁.mem
      | exact Indep.marked_mem_Z H₂.mem
      | exact f
      | exact f'
  · exact small3 t ht a ha

/-- **Names, `t = 4`.** -/
theorem build4 (S : Indep x T h) (h0 : (alone T h).card = 0) (hY : (sideY T h).card = (marked T h).card) (hl : (loose T h).card = 4) {A₀ A₁ A₂ A₃ X X' : Finset V}
    {m₀ p₀ l r m₁ p₁ s₁ q₁ m₂ p₂ s₂ q₂ m₃ p₃ s₃ q₃ : V} (y₀ : A₀ ∈ sideY T h) (y₁ : A₁ ∈ sideY T h) (y₂ : A₂ ∈ sideY T h) (y₃ : A₃ ∈ sideY T h)
    (H₀ : Mate T h A₀ m₀ p₀) (e₀ : A₀ = {m₀, l, r}) (hX : X ∈ sideZ T h) (hX' : X' ∈ sideZ T h) (hlX : l ∈ X) (hrX : r ∈ X')
    (H₁ : Arm T h A₁ X m₁ p₁ s₁ q₁) (H₂ : Arm T h A₂ X m₂ p₂ s₂ q₂) (H₃ : Arm T h A₃ X' m₃ p₃ s₃ q₃)
    (n₁ : A₀ ≠ A₁) (n₂ : A₀ ≠ A₂) (n₃ : A₀ ≠ A₃) (n₁₂ : A₁ ≠ A₂) (hYc : ∀ A ∈ sideY T h, A = A₀ ∨ A = A₁ ∨ A = A₂ ∨ A = A₃)
    (hZc : ∀ B ∈ sideZ T h, h ∉ B → B = X ∨ B = X') : ∃ g, Lbl T h 4 18 bases4 g := by
  have ls : l ≠ s₁ := fun e => S.free_disj (Y_sub y₀) (Y_sub y₁) n₁ (by rw [e₀]; simp : l ∈ A₀) (by rw [H₁.eq, e]; simp)
  have lt : l ≠ s₂ := fun e => S.free_disj (Y_sub y₀) (Y_sub y₂) n₂ (by rw [e₀]; simp : l ∈ A₀) (by rw [H₂.eq, e]; simp)
  have st : s₁ ≠ s₂ := fun e => S.free_disj (Y_sub y₁) (Y_sub y₂) n₁₂ (by rw [H₁.eq]; simp : s₁ ∈ A₁) (by rw [H₂.eq, e]; simp)
  have rs : r ≠ s₃ := fun e => S.free_disj (Y_sub y₀) (Y_sub y₃) n₃ (by rw [e₀]; simp : r ∈ A₀) (by rw [H₃.eq, e]; simp)
  obtain ⟨v, hv, vr, vs, -⟩ := third (S.three (mem_Z.1 hX').1) hrX H₃.hs rs
  have eX : X = {l, s₁, s₂} := (base_eq (S.three (mem_Z.1 hX).1) hlX H₁.hs H₂.hs ls lt st).symm
  have eX' : X' = {r, s₃, v} := (base_eq (S.three (mem_Z.1 hX').1) hrX H₃.hs hv rs vr.symm vs.symm).symm
  have f₀ := e₀ ▸ y₀
  have f₁ := H₁.eq ▸ y₁
  have f₂ := H₂.eq ▸ y₂
  have f₃ := H₃.eq ▸ y₃
  have f := eX ▸ hX
  have f' := eX' ▸ hX'
  let g : ℕ → V := fun a => [h, m₀, m₁, m₂, m₃, l, r, s₁, q₁, s₂, q₂, s₃, q₃, p₀, p₁, p₂, p₃, v].getD a h
  refine ⟨g, ⟨rfl, fun A hA => ?_, fun t ht hy => ?_, fun t ht hy => ?_, by rw [hl], small4⟩⟩
  · by_cases hZ : A ∈ sideZ T h
    · right
      by_cases hhA : h ∈ A
      · obtain ⟨A', h1, h2⟩ := marked_form S h0 hY (mem_marked.2 ⟨hA, hhA⟩)
        rcases hYc A' h1 with rfl | rfl | rfl | rfl
        · exact ⟨(0, 1, 13), by simp [bases4], h2 _ _ H₀⟩
        · exact ⟨(0, 2, 14), by simp [bases4], h2 _ _ H₁.toMate⟩
        · exact ⟨(0, 3, 15), by simp [bases4], h2 _ _ H₂.toMate⟩
        · exact ⟨(0, 4, 16), by simp [bases4], h2 _ _ H₃.toMate⟩
      · rcases hZc A hZ hhA with rfl | rfl
        · exact ⟨(5, 7, 9), by simp [bases4], eX⟩
        · exact ⟨(6, 11, 17), by simp [bases4], eX'⟩
    · have hf : A ∈ free T h := by by_contra e; exact hZ (mem_Z.2 ⟨hA, e⟩)
      by_cases hy : A ∈ sideY T h
      · right
        rcases hYc A hy with rfl | rfl | rfl | rfl
        · exact ⟨(1, 5, 6), by simp [bases4], e₀⟩
        · exact ⟨(2, 7, 8), by simp [bases4], H₁.eq⟩
        · exact ⟨(3, 9, 10), by simp [bases4], H₂.eq⟩
        · exact ⟨(4, 11, 12), by simp [bases4], H₃.eq⟩
      · exact Or.inl (by rw [loose_eq]; exact Finset.mem_sdiff.2 ⟨hf, hy⟩)
  · simp only [bases4, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact absurd hy (by decide)
      | exact f₀
      | exact f₁
      | exact f₂
      | exact f₃
  · simp only [bases4, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact absurd (by decide) hy
      | exact Indep.marked_mem_Z H₀.mem
      | exact Indep.marked_mem_Z H₁.mem
      | exact Indep.marked_mem_Z H₂.mem
      | exact Indep.marked_mem_Z H₃.mem
      | exact f
      | exact f'

/-- The two bases of `Z` that miss `h`. -/
theorem plain (hc : ((sideZ T h).filter fun A => h ∉ A).card = 2) {X X' : Finset V} (hX : X ∈ sideZ T h ∧ h ∉ X) (hX' : X' ∈ sideZ T h ∧ h ∉ X') (n : X ≠ X') :
    ∀ B ∈ sideZ T h, h ∉ B → B = X ∨ B = X' := fun B hB hh => by
  have e : ({X, X'} : Finset (Finset V)) = (sideZ T h).filter fun A => h ∉ A :=
    Finset.eq_of_subset_of_card_le (fun C hC => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl
      exacts [Finset.mem_filter.2 hX, Finset.mem_filter.2 hX']) (by rw [hc, Finset.card_pair n])
  have : B ∈ ({X, X'} : Finset (Finset V)) := by rw [e]; exact Finset.mem_filter.2 ⟨hB, hh⟩
  simpa using this

set_option maxHeartbeats 1000000 in
/-- **Four bases through `h`, four loose bases: names.** -/
theorem names4 (S : Indep x T h) (hn : (Partial.raysOf T).card ≤ 30) (h0 : (alone T h).card = 0) (ht : (marked T h).card = 4) (hl : (loose T h).card = 4) :
    ∃ g, Lbl T h 4 18 bases4 g := by
  obtain ⟨-, -, h8, h5, hZ, hX, -⟩ := S.numbers hn
  have h1 := loose_card (T := T) (h := h)
  have hY : (sideY T h).card = (marked T h).card := by omega
  obtain ⟨A₀, y₀, z₀, hA⟩ := parts S hn h0 hY
  obtain ⟨m₀, p₀, hk⟩ := kinds S hn h0 hY y₀
  obtain ⟨-, H₀, l, r, X, X', e₀, hX1, hX2, nX, hlX, hrX⟩ := hk.resolve_left fun ⟨s, q, X, H⟩ => z₀ q H.hq (by rw [H.eq]; simp)
  have hZc := plain (by omega) hX1 hX2 nX
  obtain ⟨A₁, A₂, A₃, n₁₂, n₁₃, n₂₃, e⟩ := Finset.card_eq_three.1 (by rw [Finset.card_erase_of_mem y₀]; omega : ((sideY T h).erase A₀).card = 3)
  have mem : ∀ A, A ∈ (sideY T h).erase A₀ ↔ A = A₁ ∨ A = A₂ ∨ A = A₃ := fun A => by rw [e]; simp
  have hYc : ∀ A ∈ sideY T h, A = A₀ ∨ A = A₁ ∨ A = A₂ ∨ A = A₃ := fun A hA => by
    by_cases e : A = A₀
    · exact Or.inl e
    · exact Or.inr ((mem A).1 (Finset.mem_erase.2 ⟨e, hA⟩))
  have arm : ∀ A ∈ (sideY T h).erase A₀, ∃ m p s q, Arm T h A X m p s q ∨ Arm T h A X' m p s q := fun A h2 => by
    obtain ⟨n, h2⟩ := Finset.mem_erase.1 h2
    obtain ⟨m, p, hk⟩ := kinds S hn h0 hY h2
    obtain ⟨s, q, Y, H⟩ := hk.resolve_right fun H => by
      obtain ⟨q, hq, hqA⟩ := hA A h2 n; exact H.1 q hq hqA
    rcases hZc Y H.hX.1 H.hX.2 with rfl | rfl
    exacts [⟨m, p, s, q, Or.inl H⟩, ⟨m, p, s, q, Or.inr H⟩]
  have hb₁ := (mem A₁).2 (Or.inl rfl)
  have hb₂ := (mem A₂).2 (Or.inr (Or.inl rfl))
  have hb₃ := (mem A₃).2 (Or.inr (Or.inr rfl))
  obtain ⟨n₁, y₁⟩ := Finset.mem_erase.1 hb₁
  obtain ⟨n₂, y₂⟩ := Finset.mem_erase.1 hb₂
  obtain ⟨n₃, y₃⟩ := Finset.mem_erase.1 hb₃
  obtain ⟨m₁, p₁, s₁, q₁, H₁⟩ := arm A₁ hb₁
  obtain ⟨m₂, p₂, s₂, q₂, H₂⟩ := arm A₂ hb₂
  obtain ⟨m₃, p₃, s₃, q₃, H₃⟩ := arm A₃ hb₃
  -- not all three in one base
  have three : ∀ {X : Finset V} {l : V}, X ∈ sideZ T h → l ∈ X → l ∈ A₀ → Arm T h A₁ X m₁ p₁ s₁ q₁ → Arm T h A₂ X m₂ p₂ s₂ q₂ → Arm T h A₃ X m₃ p₃ s₃ q₃ → False := by
    intro X l hX hl hl0 K₁ K₂ K₃
    have d : ∀ {A B u v}, A ∈ sideY T h → B ∈ sideY T h → A ≠ B → u ∈ A → v ∈ B → u ≠ v := fun hA hB n hu hv e =>
      S.free_disj (Y_sub hA) (Y_sub hB) n hu (e ▸ hv)
    have i₁ : s₁ ∈ A₁ := by rw [K₁.eq]; simp
    have i₂ : s₂ ∈ A₂ := by rw [K₂.eq]; simp
    have i₃ : s₃ ∈ A₃ := by rw [K₃.eq]; simp
    have h4 := base_eq (S.three (mem_Z.1 hX).1) hl K₁.hs K₂.hs (d y₀ y₁ n₁.symm hl0 i₁) (d y₀ y₂ n₂.symm hl0 i₂) (d y₁ y₂ n₁₂ i₁ i₂)
    have h5 := K₃.hs
    rw [← h4] at h5
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5
    rcases h5 with h5 | h5 | h5
    · exact d y₀ y₃ n₃.symm hl0 i₃ h5.symm
    · exact d y₁ y₃ n₁₃ i₁ i₃ h5.symm
    · exact d y₂ y₃ n₂₃ i₂ i₃ h5.symm
  have hl0 : l ∈ A₀ := by rw [e₀]; simp
  have hr0 : r ∈ A₀ := by rw [e₀]; simp
  have e₀' : A₀ = {m₀, r, l} := by rw [e₀, Finset.pair_comm]
  have hZc' : ∀ B ∈ sideZ T h, h ∉ B → B = X' ∨ B = X := fun B hB hh => (hZc B hB hh).symm
  have c132 : ∀ A ∈ sideY T h, A = A₀ ∨ A = A₁ ∨ A = A₃ ∨ A = A₂ := fun A hA => (hYc A hA).imp_right fun h => h.imp_right Or.symm
  have c231 : ∀ A ∈ sideY T h, A = A₀ ∨ A = A₂ ∨ A = A₃ ∨ A = A₁ := fun A hA => (hYc A hA).imp_right fun h => or_assoc.1 h.symm
  rcases H₁ with K₁ | K₁ <;> rcases H₂ with K₂ | K₂ <;> rcases H₃ with K₃ | K₃
  · exact (three hX1.1 hlX hl0 K₁ K₂ K₃).elim
  · exact build4 S h0 hY hl y₀ y₁ y₂ y₃ H₀ e₀ hX1.1 hX2.1 hlX hrX K₁ K₂ K₃ n₁.symm n₂.symm n₃.symm n₁₂ hYc hZc
  · exact build4 S h0 hY hl y₀ y₁ y₃ y₂ H₀ e₀ hX1.1 hX2.1 hlX hrX K₁ K₃ K₂ n₁.symm n₃.symm n₂.symm n₁₃ c132 hZc
  · exact build4 S h0 hY hl y₀ y₂ y₃ y₁ H₀ e₀' hX2.1 hX1.1 hrX hlX K₂ K₃ K₁ n₂.symm n₃.symm n₁.symm n₂₃ c231 hZc'
  · exact build4 S h0 hY hl y₀ y₂ y₃ y₁ H₀ e₀ hX1.1 hX2.1 hlX hrX K₂ K₃ K₁ n₂.symm n₃.symm n₁.symm n₂₃ c231 hZc
  · exact build4 S h0 hY hl y₀ y₁ y₃ y₂ H₀ e₀' hX2.1 hX1.1 hrX hlX K₁ K₃ K₂ n₁.symm n₃.symm n₂.symm n₁₃ c132 hZc'
  · exact build4 S h0 hY hl y₀ y₁ y₂ y₃ H₀ e₀' hX2.1 hX1.1 hrX hlX K₁ K₂ K₃ n₁.symm n₂.symm n₃.symm n₁₂ hYc hZc'
  · exact (three hX2.1 hrX hr0 K₁ K₂ K₃).elim

set_option maxHeartbeats 1000000 in
/-- **Three bases through `h`, five loose bases: names**, with the ray 7 within 45 degrees of `h`. -/
theorem names3 (S : Indep x T h) (hn : (Partial.raysOf T).card ≤ 30) (h0 : (alone T h).card = 0) (ht : (marked T h).card = 3) (hl : (loose T h).card = 5) :
    ∃ g, Lbl T h 3 15 bases3 g ∧ 1 / 2 ≤ cosSq x h (g 7) ∧ g 9 ∈ sideQ T h ∧ ∀ q ∈ sideQ T h, q ≠ g 9 → q = g 7 := by
  obtain ⟨-, -, h8, h5, hZ, hX, -⟩ := S.numbers hn
  have h1 := loose_card (T := T) (h := h)
  have hY : (sideY T h).card = (marked T h).card := by omega
  obtain ⟨A₀, y₀, z₀, hA⟩ := parts S hn h0 hY
  obtain ⟨m₀, p₀, hk⟩ := kinds S hn h0 hY y₀
  obtain ⟨-, H₀, l, r, X, X', e₀, hX1, hX2, nX, hlX, hrX⟩ := hk.resolve_left fun ⟨s, q, X, H⟩ => z₀ q H.hq (by rw [H.eq]; simp)
  have hZc := plain (by omega) hX1 hX2 nX
  obtain ⟨A₁, A₂, n₁₂, e⟩ := Finset.card_eq_two.1 (by rw [Finset.card_erase_of_mem y₀]; omega : ((sideY T h).erase A₀).card = 2)
  have mem : ∀ A, A ∈ (sideY T h).erase A₀ ↔ A = A₁ ∨ A = A₂ := fun A => by rw [e]; simp
  have hYc : ∀ A ∈ sideY T h, A = A₀ ∨ A = A₁ ∨ A = A₂ := fun A hA => by
    by_cases e : A = A₀
    · exact Or.inl e
    · exact Or.inr ((mem A).1 (Finset.mem_erase.2 ⟨e, hA⟩))
  have arm : ∀ A ∈ (sideY T h).erase A₀, ∃ m p s q, Arm T h A X m p s q ∨ Arm T h A X' m p s q := fun A h2 => by
    obtain ⟨n, h2⟩ := Finset.mem_erase.1 h2
    obtain ⟨m, p, hk⟩ := kinds S hn h0 hY h2
    obtain ⟨s, q, Y, H⟩ := hk.resolve_right fun H => by
      obtain ⟨q, hq, hqA⟩ := hA A h2 n; exact H.1 q hq hqA
    rcases hZc Y H.hX.1 H.hX.2 with rfl | rfl
    exacts [⟨m, p, s, q, Or.inl H⟩, ⟨m, p, s, q, Or.inr H⟩]
  have hb₁ := (mem A₁).2 (Or.inl rfl)
  have hb₂ := (mem A₂).2 (Or.inr rfl)
  obtain ⟨n₁, y₁⟩ := Finset.mem_erase.1 hb₁
  obtain ⟨n₂, y₂⟩ := Finset.mem_erase.1 hb₂
  obtain ⟨m₁, p₁, s₁, q₁, H₁⟩ := arm A₁ hb₁
  obtain ⟨m₂, p₂, s₂, q₂, H₂⟩ := arm A₂ hb₂
  -- not both in one base: the other one would be a leaf
  have two : ∀ {X X' : Finset V}, X ∈ sideZ T h ∧ h ∉ X → X' ∈ sideZ T h ∧ h ∉ X' → X ≠ X' → (∃ u ∈ A₀, u ∈ X' ∧ u ≠ h) → Arm T h A₁ X m₁ p₁ s₁ q₁ → Arm T h A₂ X m₂ p₂ s₂ q₂ → False := by
    intro X X' hX hX' n ⟨u, hu, huX, huh⟩ K₁ K₂
    have hT := (mem_Z.1 hX'.1).1
    have nA : X' ≠ A₀ := fun e => (mem_Z.1 hX'.1).2 (e ▸ Y_sub y₀)
    obtain ⟨D, hD, nD, e⟩ := S.no_leaf hT hX'.2 (mem_free.1 (Y_sub y₀)).1 ⟨nA, u, huh, huX, hu⟩
    have hDY := S.Z_nbr hX'.1 hD e
    obtain ⟨-, w, hw, wX, wD⟩ := e
    have key : ∀ {A m p s q}, Arm T h A X m p s q → w ∈ A → False := by
      intro A m p s q K hwA
      rw [K.eq] at hwA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwA
      rcases hwA with rfl | rfl | rfl
      · exact hw (S.Z_away _ (Indep.marked_mem_Z K.mem) _ hX'.1 (fun e => hX'.2 (by rw [← e]; simp)) w (by simp) wX)
      · exact hw (S.Z_away _ hX.1 _ hX'.1 n w K.hs wX)
      · exact (Indep.mem_Q.1 K.hq).2 _ hX'.1 wX
    rcases hYc D hDY with rfl | rfl | rfl
    · exact nD rfl
    · exact key K₁ wD
    · exact key K₂ wD
  have hl0 : l ∈ A₀ := by rw [e₀]; simp
  have hr0 : r ∈ A₀ := by rw [e₀]; simp
  have hA₀ := (mem_unmarked.1 (free_unmarked (Y_sub y₀))).2
  have lh : l ≠ h := fun e => hA₀ (e ▸ hl0)
  have rh : r ≠ h := fun e => hA₀ (e ▸ hr0)
  have e₀' : A₀ = {m₀, r, l} := by rw [e₀, Finset.pair_comm]
  have hZc' : ∀ B ∈ sideZ T h, h ∉ B → B = X' ∨ B = X := fun B hB hh => (hZc B hB hh).symm
  have hYc' : ∀ A ∈ sideY T h, A = A₀ ∨ A = A₂ ∨ A = A₁ := fun A hA => (hYc A hA).imp_right Or.symm
  have q₁A : q₁ ∈ A₁ := by rcases H₁ with K | K <;> rw [K.eq] <;> simp
  have q₂A : q₂ ∈ A₂ := by rcases H₂ with K | K <;> rw [K.eq] <;> simp
  have hq₁ : q₁ ∈ sideQ T h := by rcases H₁ with K | K <;> exact K.hq
  have hq₂ : q₂ ∈ sideQ T h := by rcases H₂ with K | K <;> exact K.hq
  have nq : q₁ ≠ q₂ := fun e => S.free_disj (Y_sub y₁) (Y_sub y₂) n₁₂ q₁A (e ▸ q₂A)
  have hQ : ({q₁, q₂} : Finset V) = sideQ T h := Finset.eq_of_subset_of_card_le (fun q hq => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl <;> assumption) (by
    rw [Finset.card_pair nq]; have := (S.five hn).1; omega)
  have hsum := S.Q_le hn
  rw [← hQ, Finset.sum_pair nq] at hsum
  have Q₁ : ∀ q ∈ sideQ T h, q ≠ q₂ → q = q₁ := fun q hq n => by rw [← hQ] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; exact hq.resolve_right n
  have Q₂ : ∀ q ∈ sideQ T h, q ≠ q₁ → q = q₂ := fun q hq n => by rw [← hQ] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; exact hq.resolve_left n
  have fin₁ : 1 / 2 ≤ cosSq x h q₁ → (∃ g, Lbl T h 3 15 bases3 g ∧ g 0 = h ∧ g 7 = q₁ ∧ g 9 = q₂) →
      ∃ g, Lbl T h 3 15 bases3 g ∧ 1 / 2 ≤ cosSq x h (g 7) ∧ g 9 ∈ sideQ T h ∧ ∀ q ∈ sideQ T h, q ≠ g 9 → q = g 7 :=
    fun h1 ⟨g, Λ, _, g7, g9⟩ => ⟨g, Λ, by rw [g7]; exact h1, by rw [g9]; exact hq₂, by rw [g7, g9]; exact Q₁⟩
  have fin₂ : 1 / 2 ≤ cosSq x h q₂ → (∃ g, Lbl T h 3 15 bases3 g ∧ g 0 = h ∧ g 7 = q₂ ∧ g 9 = q₁) →
      ∃ g, Lbl T h 3 15 bases3 g ∧ 1 / 2 ≤ cosSq x h (g 7) ∧ g 9 ∈ sideQ T h ∧ ∀ q ∈ sideQ T h, q ≠ g 9 → q = g 7 :=
    fun h1 ⟨g, Λ, _, g7, g9⟩ => ⟨g, Λ, by rw [g7]; exact h1, by rw [g9]; exact hq₁, by rw [g7, g9]; exact Q₂⟩
  rcases H₁ with K₁ | K₁ <;> rcases H₂ with K₂ | K₂
  · exact (two hX1 hX2 nX ⟨r, hr0, hrX, rh⟩ K₁ K₂).elim
  · rcases le_or_gt (1 / 2) (cosSq x h q₁) with h3 | h3
    · exact fin₁ h3 (build3 S h0 hY hl y₀ y₁ y₂ H₀ e₀ hX1.1 hX2.1 hlX hrX K₁ K₂ n₁.symm n₂.symm hYc hZc)
    · exact fin₂ (by linarith) (build3 S h0 hY hl y₀ y₂ y₁ H₀ e₀' hX2.1 hX1.1 hrX hlX K₂ K₁ n₂.symm n₁.symm hYc' hZc')
  · rcases le_or_gt (1 / 2) (cosSq x h q₁) with h3 | h3
    · exact fin₁ h3 (build3 S h0 hY hl y₀ y₁ y₂ H₀ e₀' hX2.1 hX1.1 hrX hlX K₁ K₂ n₁.symm n₂.symm hYc hZc')
    · exact fin₂ (by linarith) (build3 S h0 hY hl y₀ y₂ y₁ H₀ e₀ hX1.1 hX2.1 hlX hrX K₂ K₁ n₂.symm n₁.symm hYc' hZc)
  · exact (two hX2 hX1 nX.symm ⟨l, hl0, hlX, lh⟩ K₁ K₂).elim

end FiveLoose
