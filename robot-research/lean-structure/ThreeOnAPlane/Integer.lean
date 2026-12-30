import ThreeOnAPlane.Cosine
import Cutting.Main

/-! # 21 whole-number rays with a forced 0, and why 20 are not enough (math-model 051e) -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive TwoZeros

namespace ThreeOnAPlane

/-! ### The example, no hypothesis -/

theorem inner_vecZ (i j : ℕ) : ⟪vecZ i, vecZ j⟫_ℝ =
    ((coordsZ i 0 * coordsZ j 0 + coordsZ i 1 * coordsZ j 1 + coordsZ i 2 * coordsZ j 2 : ℤ) : ℝ) := by
  rw [inner_eq_dot]; simp [dot, vecZ]

/-- The table of right angles is that of the example of 051c with its common perpendicular 20. -/
theorem tableZ : ∀ i ∈ Finset.range 21, ∀ j ∈ Finset.range 21,
    decide (coordsZ i 0 * coordsZ j 0 + coordsZ i 1 * coordsZ j 1 + coordsZ i 2 * coordsZ j 2 = 0) =
      bit rows21 i j := by decide +kernel

theorem isTableZ : IsTable rows21 21 vecZ := fun i hi j hj => by
  rw [inner_vecZ, Int.cast_eq_zero, ← tableZ i (Finset.mem_range.2 hi) j (Finset.mem_range.2 hj), decide_eq_true_iff]

/-- **The 21 vectors are 21 different rays.** -/
theorem raysZ_rays : IsRays raysZ :=
  isTableZ.rays (by decide +kernel) (by decide +kernel)

/-- Every vector is primitive: its coordinates have no common divisor. -/
theorem coordsZ_primitive : ∀ i ∈ Finset.range 21,
    Int.gcd (coordsZ i 0) (Int.gcd (coordsZ i 1) (coordsZ i 2)) = 1 := by decide +kernel

theorem masksZ : (∀ O ∈ masks, okMask rows21 21 O = true) ∧ (∀ O ∈ enum rows21 21, O ∈ masks) ∧
    masks.length = 20 ∧ masks.Nodup ∧ (∀ O ∈ masks, O < 2 ^ 21 ∧ O.testBit 20 = false) ∧
    ∀ i ∈ Finset.range 20, (∃ O ∈ masks, O.testBit i = true) ∧ ∃ O ∈ masks, O.testBit i = false := by decide +kernel

/-- **The colourings of the 21 rays are the twenty of the list `masks`** (bit `i` is the value of the ray `i`). -/
theorem colouringZ_iff (c : Set (Fin 21)) :
    IsColouring raysZ Set.univ c ↔ ∃ O ∈ masks, c = {i : Fin 21 | O.testBit i = true} := by
  rw [show raysZ = fun i : Fin 21 => vecZ i from rfl, colouring_fin raysZ_rays isTableZ]
  constructor
  · intro g
    obtain ⟨O, hO, -, h⟩ := enum_complete 21 g
    refine ⟨O, masksZ.2.1 O hO, ?_⟩
    ext i
    exact ⟨fun hi => (h i i.2).2 ⟨i.2, hi⟩, fun hi => ((h i i.2).1 hi).2⟩
  · rintro ⟨O, hO, rfl⟩
    have g := good_of_ok (masksZ.1 O hO)
    exact ⟨fun i hi j hj h1 h2 => g.apart i hi j hj h1.2 h2.2, fun i hi j hj k hk h1 h2 h3 => by
      rcases g.hits i hi j hj k hk h1 h2 h3 with h | h | h
      exacts [Or.inl ⟨hi, h⟩, Or.inr (Or.inl ⟨by omega, h⟩), Or.inr (Or.inr ⟨by omega, h⟩)]⟩

/-- **There are exactly twenty colourings.** -/
theorem colouringZ_count : {c | IsColouring raysZ Set.univ c}.ncard = 20 := by
  have hr : {c | IsColouring raysZ Set.univ c} =
      (fun O : ℕ => ({i | O.testBit i = true} : Set (Fin 21))) '' (masks.toFinset : Set ℕ) := by
    ext c
    rw [Set.mem_ofPred_eq, colouringZ_iff]
    simp only [Set.mem_image, List.coe_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun ⟨O, h, e⟩ => ⟨O, h, e.symm⟩, fun ⟨O, h, e⟩ => ⟨O, h, e.symm⟩⟩
  rw [hr, Set.InjOn.ncard_image, Set.ncard_coe_finset, List.toFinset_card_of_nodup masksZ.2.2.2.1, masksZ.2.2.1]
  intro O hO O' hO' e
  simp only [List.coe_toFinset, Set.mem_ofPred_eq] at hO hO'
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 21
  · exact Bool.eq_iff_iff.2 (Set.ext_iff.1 e ⟨i, hi⟩)
  · have h2 : 2 ^ 21 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow ((masksZ.2.2.2.2.1 O hO).1.trans_le h2),
      Nat.testBit_lt_two_pow ((masksZ.2.2.2.2.1 O' hO').1.trans_le h2)]

/-- **The ray 20 is 0 in every colouring.** -/
theorem raysZ_forced : Forced raysZ 20 := by
  intro c hc h
  obtain ⟨O, hO, rfl⟩ := (colouringZ_iff c).1 hc
  exact Bool.false_ne_true ((masksZ.2.2.2.2.1 O hO).2.symm.trans h)

/-- **Every other ray takes both values.** -/
theorem raysZ_free (i : Fin 21) (hi : i ≠ 20) :
    (∃ c, IsColouring raysZ Set.univ c ∧ i ∈ c) ∧ ∃ c, IsColouring raysZ Set.univ c ∧ i ∉ c := by
  have h20 : (i : ℕ) < 20 := by
    have h := i.2
    have : (i : ℕ) ≠ 20 := fun e => hi (Fin.ext e)
    omega
  obtain ⟨⟨O, hO, h⟩, O', hO', h'⟩ := masksZ.2.2.2.2.2 i (Finset.mem_range.2 h20)
  exact ⟨⟨_, (colouringZ_iff _).2 ⟨O, hO, rfl⟩, h⟩, _, (colouringZ_iff _).2 ⟨O', hO', rfl⟩,
    fun e => Bool.false_ne_true (h'.symm.trans e)⟩

/-- **41 right angles, eleven bases**; the bases are those of 051c, and each of the rays 0 to 19 lies in one; the ray 20
is at a right angle to 17, 18, 19 only, and lies in no base. -/
theorem raysZ_pairs : (∀ i j : Fin 21, Orth raysZ i j ↔ bit rows21 i j = true) ∧
    (Finset.univ.filter fun q : Fin 21 × Fin 21 => q.1 < q.2 ∧ bit rows21 q.1 q.2 = true).card = 41 ∧
    (∀ i j k : Fin 21, i < j → j < k → (bit rows21 i j = true ∧ bit rows21 i k = true ∧ bit rows21 j k = true ↔
      ((i : ℕ), (j : ℕ), (k : ℕ)) ∈ bases20)) ∧ bases20.length = 11 ∧
    (∀ i ∈ Finset.range 20, ∃ t ∈ bases20, i ∈ [t.1, t.2.1, t.2.2]) ∧
    ∀ i : Fin 21, Orth raysZ 20 i ↔ i = 17 ∨ i = 18 ∨ i = 19 := by
  have o : ∀ i j : Fin 21, Orth raysZ i j ↔ bit rows21 i j = true := fun i j => isTableZ i i.2 j j.2
  refine ⟨o, by decide +kernel, by decide +kernel, by decide, by decide, fun i => ?_⟩
  rw [o]; revert i; decide +kernel

/-! ### At most twenty rays -/

/-- **A forced 0 on at most twenty rays is the known one** (051e, first assertion): there are exactly twenty rays, the
known ones up to rotation, with `v` the pole. -/
theorem forced_unique (h : Searches) {Y : Type} [Fintype Y] {y : Y → E} {v : Y} (hy : IsRays y)
    (hc : Fintype.card Y ≤ 20) (hf : Forced y v) : Fintype.card Y = 20 ∧ IsTwenty y v := by
  have h1 := zeroNeeds_twenty h.1 h.2.1 Y y v hy hf
  have h2 : Fintype.card Y = 20 := le_antisymm hc h1
  exact ⟨h2, forced_twenty_unique h.1 h.2.1 h.2.2 hy hf h2⟩

theorem IsTwenty.hasCopy {Y : Type} {y : Y → E} {v : Y} (h : IsTwenty y v) :
    ∃ l : ℕ → Y, l 19 = v ∧ IsCopy y 20 ex l := by
  obtain ⟨L, l, hl, h19, hL⟩ := h
  exact ⟨l, h19, hl, L, hL⟩

/-- **The distinguished ray belongs to no base**: no two rays at a right angle to `v` are at a right angle to each
other; and there are exactly four rays at a right angle to `v`. -/
theorem forced_no_base (h : Searches) {Y : Type} [Fintype Y] {y : Y → E} {v : Y} (hy : IsRays y)
    (hc : Fintype.card Y ≤ 20) (hf : Forced y v) :
    (∀ a b, Orth y v a → Orth y v b → ¬Orth y a b) ∧ {w | Orth y v w}.ncard = 4 := by
  obtain ⟨-, L, l, hl, h19, hL⟩ := forced_unique h hy hc hf
  have hL : ∀ i < 20, Dir (y (l i)) (L (ex i)) := hL
  have o : ∀ i < 20, ∀ j < 20, (Orth y (l i) (l j) ↔ bit rowsK i j = true) := fun i hi j hj => by
    rw [Orth, (hL i hi).inner (hL j hj), L.inner_map_map, inner_ex_zero,
      rowsK_eq i (Finset.mem_range.2 hi) j (Finset.mem_range.2 hj)]
  have f : (∀ i ∈ Finset.range 20, (bit rowsK 19 i = true ↔ i ∈ hors)) ∧
      ∀ i ∈ hors, ∀ j ∈ hors, bit rowsK i j = false := by decide +kernel
  have s : ∀ w, Orth y v w → ∃ i ∈ hors, l i = w := fun w hw => by
    obtain ⟨i, hi, rfl⟩ := hl.surjOn (Set.mem_univ w)
    have hi : i < 20 := hi
    rw [← h19, o 19 (by norm_num) i hi, f.1 i (Finset.mem_range.2 hi)] at hw
    exact ⟨i, hw, rfl⟩
  constructor
  · intro a b ha hb hab
    obtain ⟨i, hi, rfl⟩ := s a ha
    obtain ⟨j, hj, rfl⟩ := s b hb
    rw [o i (hors_lt hi) j (hors_lt hj), f.2 i hi j hj] at hab
    exact absurd hab (by decide)
  · have e : {w | Orth y v w} = l '' (hors : Set ℕ) := by
      ext w
      constructor
      · intro hw; obtain ⟨i, hi, e⟩ := s w hw; exact ⟨i, hi, e⟩
      · rintro ⟨i, hi, rfl⟩
        rw [Set.mem_ofPred_eq, ← h19, o 19 (by norm_num) i (hors_lt hi), f.1 i (Finset.mem_range.2 (hors_lt hi))]
        exact hi
    rw [e, Set.InjOn.ncard_image (hl.injOn.mono fun i hi => hors_lt hi), Set.ncard_coe_finset]
    decide

/-- **√2 is in the field of the squared cosines** of twenty rays with a forced 0. -/
theorem forced_sqrt2 (h : Searches) {Y : Type} [Fintype Y] {y : Y → E} {v : Y} (hy : IsRays y)
    (hc : Fintype.card Y ≤ 20) (hf : Forced y v) : Real.sqrt 2 ∈ CosineField.cosField y := by
  obtain ⟨l, -, hl, hL⟩ := IsTwenty.hasCopy (forced_unique h hy hc hf).2
  exact sqrt2_mem (n := 20) (by norm_num) ⟨hl.injOn, hL⟩

/-! ### Exactly 21 -/

theorem raysZ_rational : RationalUpToRotation raysZ :=
  ⟨LinearIsometryEquiv.refl ℝ E, fun w => ⟨1, fun k => coordsZ w k, by simp [raysZ, vecZ]⟩⟩

theorem integer_rational {Y : Type} (q : Y → Fin 3 → ℤ) :
    RationalUpToRotation (fun w => (!₂[(q w 0 : ℝ), (q w 1 : ℝ), (q w 2 : ℝ)] : E)) :=
  ⟨LinearIsometryEquiv.refl ℝ E, fun w => ⟨1, fun k => q w k, by simp⟩⟩

/-- **21 rays are needed**, also with rational representatives in any orthonormal frame. -/
theorem rationalZeroNeeds (h : Searches) : RationalZeroNeeds 21 := by
  intro Y _ y v hy hr hf
  by_contra hc
  exact sqrt2_not_rat (cosField_rational hr (forced_sqrt2 h hy (by omega) hf))

/-- **Exactly 21 rays with rational representatives force a 0** (051e). -/
theorem rational_exactly (h : Searches) (N : ℕ) : RationalZeroNeeds N ↔ N ≤ 21 := by
  constructor
  · intro hN
    simpa using hN (Fin 21) raysZ 20 raysZ_rays raysZ_rational raysZ_forced
  · intro hN Y _ y v hy hr hf
    exact hN.trans (rationalZeroNeeds h Y y v hy hr hf)

/-- **Exactly 21 whole-number rays force a 0** (051e). -/
theorem integer_exactly (h : Searches) (N : ℕ) : IntegerZeroNeeds N ↔ N ≤ 21 := by
  constructor
  · intro hN
    simpa using hN (Fin 21) (fun i => coordsZ i) 20 raysZ_rays raysZ_forced
  · intro hN Y _ q v hy hf
    exact hN.trans (rationalZeroNeeds h Y _ v hy (integer_rational q) hf)

/-- **In a Kochen-Specker system with rational representatives, every ray `v` together with all bases that avoid `v` has
at least 21 rays** (`Cutting.raysOff`).  The system may be infinite. -/
theorem raysOff_rational (h : Searches) {V : Type} {x : V → E} (hx : IsKS x) (hr : RationalUpToRotation x) (v : V) :
    21 ≤ (Cutting.raysOff x v).encard := by
  classical
  by_contra hlt
  have hfin : (Cutting.raysOff x v).Finite := by
    apply Set.finite_of_encard_le_coe (k := 21)
    exact (not_le.1 hlt).le
  have := hfin.fintype
  have hv : v ∈ Cutting.raysOff x v := Or.inl rfl
  have hy : IsRays (fun u : Cutting.raysOff x v => x u) :=
    ⟨fun _ => hx.ne_zero _, fun a b hab r => hx.not_parallel _ _ (fun e => hab (Subtype.ext e)) r⟩
  obtain ⟨L, hL⟩ := hr
  have h1 := rationalZeroNeeds h _ (fun u : Cutting.raysOff x v => x u) ⟨v, hv⟩ hy ⟨L, fun w => hL w⟩ (by
    intro c hc hvc
    obtain ⟨t, ht, hn⟩ := Cutting.forced hx v (Subtype.val '' c) (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact hc.not_orth a ha b hb fun e => hab (congrArg _ e)) ⟨_, hvc, rfl⟩
    obtain ⟨h3, ho⟩ : t.card = 3 ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → ⟪x a, x b⟫_ℝ = 0 := by
      have := ht.1
      rw [Exchange.IsBase, SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff] at this
      exact ⟨this.2, fun a ha b hb hab => by simpa [orthGraph_adj, hab] using this.1 ha hb hab⟩
    obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := Finset.card_eq_three.1 h3
    have m : ∀ a ∈ ({p, q, r} : Finset V), a ∈ Cutting.raysOff x v := fun a ha => Or.inr ⟨_, ht, ha⟩
    have o1 := ho p (by simp) q (by simp) pq
    have o2 := ho p (by simp) r (by simp) pr
    have o3 := ho q (by simp) r (by simp) qr
    obtain ⟨i, hi⟩ := hc.meets ![⟨p, m p (by simp)⟩, ⟨q, m q (by simp)⟩, ⟨r, m r (by simp)⟩] (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first
        | exact absurd rfl hab
        | exact o1
        | exact o2
        | exact o3
        | exact sym0 o1
        | exact sym0 o2
        | exact sym0 o3) fun _ => trivial
    fin_cases i
    exacts [hn p (by simp) ⟨_, hi, rfl⟩, hn q (by simp) ⟨_, hi, rfl⟩, hn r (by simp) ⟨_, hi, rfl⟩])
  apply hlt
  rw [← Set.coe_fintypeCard]
  exact_mod_cast h1

end ThreeOnAPlane
