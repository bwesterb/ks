import OneException.Equality

/-!
# A matching for each omission, and the sizes at 30 rays (math-model 041b, section 4)
-/

open Classical
open TriangleRules Exchange Cutting SharedDegree
open scoped InnerProductSpace

namespace OneException
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {h : V}

theorem mem_loose {A : Finset V} : A ∈ loose T h ↔ A ∈ T ∧ h ∉ A ∧ ∀ B ∈ T, ¬(ordGraph h).Adj A B := by simp [loose]
theorem mem_alone {A : Finset V} : A ∈ alone T h ↔ A ∈ T ∧ h ∈ A ∧ ∀ B ∈ T, ¬(ordGraph h).Adj A B := by simp [alone]

/-- A base joined to no other one is in no matching. -/
theorem not_matched {U M : Finset (Finset V)} (hU : U ⊆ T) (hM : IsMax (ordGraph h) U M) {A : Finset V}
    (hA : ∀ B ∈ T, ¬(ordGraph h).Adj A B) : A ∉ M := fun h1 => by
  obtain ⟨m, hm⟩ := hM.2.1
  exact hA _ (hU (hM.1 (hm A h1).1)) (hm A h1).2.1

theorem loose_eq : loose T h = free T h \ sideY T h := by
  ext A
  rw [Finset.mem_sdiff, mem_loose, mem_Y, mem_free]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨M, hM⟩ := exists_max (ordGraph h) (unmarked T h)
    exact ⟨⟨h1, mem_unmarked.2 ⟨h1, h2⟩, M, hM, not_matched unmarked_sub hM h3⟩, fun ⟨_, B, hB, e⟩ => h3 B hB e⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, (mem_unmarked.1 h2.1).2, fun B hB e => h3 ⟨⟨h1, h2⟩, B, hB, e⟩⟩

theorem loose_card : (loose T h).card + (sideY T h).card = (free T h).card := by
  rw [loose_eq]; exact Finset.card_sdiff_add_card_eq_card Y_sub

namespace Indep
variable (S : Indep x T h)
include S

/-- Different rays of `Q` lie in different bases. -/
theorem Q_one {A : Finset V} (hA : A ∈ sideY T h) {q r : V} (hq : q ∈ sideQ T h) (hr : r ∈ sideQ T h) (h1 : q ∈ A) (h2 : r ∈ A) :
    q = r := by
  by_contra n
  obtain ⟨hAf, B, hB, e⟩ := mem_Y.1 hA
  have hAT := (mem_free.1 hAf).1
  obtain ⟨D, hD, nD, e'⟩ := S.no_leaf hAT (mem_unmarked.1 (free_unmarked hAf)).2 hB e
  have hBZ := S.free_nbr hAf hB e
  have hDZ := S.free_nbr hAf hD e'
  obtain ⟨n1, u, hu, uA, uB⟩ := e
  obtain ⟨n2, v, hv, vA, vD⟩ := e'
  have huv : u ≠ v := fun e => by
    subst e
    rcases S.two hAT hB hD hu uA uB vD with e | e | e
    · exact n1 e
    · exact n2 e
    · exact nD e.symm
  have h4 : ({q, r, u, v} : Finset V).card = 4 := by
    have a1 := (mem_Q.1 hq).2 B hBZ
    have a2 := (mem_Q.1 hq).2 D hDZ
    have a3 := (mem_Q.1 hr).2 B hBZ
    have a4 := (mem_Q.1 hr).2 D hDZ
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair huv]
    · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl) <;> contradiction
    · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl | rfl) <;> contradiction
  have := Finset.card_le_card (by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption : ({q, r, u, v} : Finset V) ⊆ A)
  rw [h4, S.three hAT] at this
  omega

/-- The bases of `Y` without a ray of `Q` other than `q₀`. -/
noncomputable def _root_.OneException.keepY (T : Finset (Finset V)) (h q₀ : V) : Finset (Finset V) :=
  (sideY T h).filter fun A => ∀ q ∈ sideQ T h, q ≠ q₀ → q ∉ A

/-- The bases of `Z` that miss `h`. -/
noncomputable def _root_.OneException.plainZ (T : Finset (Finset V)) (h : V) : Finset (Finset V) := (sideZ T h).filter fun A => h ∉ A

omit S in
theorem mem_keepY {q₀ : V} {A : Finset V} : A ∈ keepY T h q₀ ↔ A ∈ sideY T h ∧ ∀ q ∈ sideQ T h, q ≠ q₀ → q ∉ A := by simp [keepY]
omit S in
theorem mem_plainZ {A : Finset V} : A ∈ plainZ T h ↔ A ∈ sideZ T h ∧ h ∉ A := by simp [plainZ]

theorem omission_matching (hn : (Partial.raysOf T).card ≤ 30) {q₀ : V} (h0 : q₀ ∈ sideQ T h) :
    Matchable (ordGraph h) (keepY T h q₀ ∪ plainZ T h) := by
  have mY : ∀ {A}, A ∈ keepY T h q₀ ↔ A ∈ sideY T h ∧ ∀ q ∈ sideQ T h, q ≠ q₀ → q ∉ A := mem_keepY
  have mX : ∀ {A}, A ∈ plainZ T h ↔ A ∈ sideZ T h ∧ h ∉ A := mem_plainZ
  obtain ⟨-, -, -, -, h2, h3, h4⟩ := S.numbers hn
  have hQt := (S.five hn).1
  have hcard : (plainZ T h).card = (keepY T h q₀).card := by
    choose! y hy hqy using fun q (hq : q ∈ sideQ T h) => (mem_Q.1 hq).1
    have e : sideY T h \ keepY T h q₀ = ((sideQ T h).erase q₀).image y := by
      ext A
      simp only [Finset.mem_sdiff, mem_keepY, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨h5, h6⟩
        obtain ⟨q, hq, n, hqA⟩ : ∃ q ∈ sideQ T h, q ≠ q₀ ∧ q ∈ A := by
          by_contra! hcon; exact h6 ⟨h5, hcon⟩
        refine ⟨q, ⟨n, hq⟩, ?_⟩
        by_contra n'
        exact S.free_disj (Y_sub (hy q hq)) (Y_sub h5) n' (hqy q hq) hqA
      · rintro ⟨q, ⟨n, hq⟩, rfl⟩
        exact ⟨hy q hq, fun h5 => h5.2 q hq n (hqy q hq)⟩
    have h5 := Finset.card_sdiff_add_card_eq_card (show keepY T h q₀ ⊆ sideY T h from Finset.filter_subset _ _)
    rw [e, Finset.card_image_of_injOn (fun q hq r hr e => by
      have hq := (Finset.mem_erase.1 (Finset.mem_coe.1 hq)).2
      have hr := (Finset.mem_erase.1 (Finset.mem_coe.1 hr)).2
      exact S.Q_one (hy q hq) hq hr (hqy q hq) (e ▸ hqy r hr)), Finset.card_erase_of_mem h0] at h5
    change (plainZ T h).card + _ = _ at h3
    have := Finset.card_pos.2 ⟨_, h0⟩
    omega
  have hyh : ∀ A ∈ sideY T h, h ∉ A := fun A hA => (mem_unmarked.1 (free_unmarked (Y_sub hA))).2
  -- Hall's condition, from the weights
  have hall : ∀ s ⊆ keepY T h q₀, s.card ≤ ((plainZ T h).filter fun B => ∃ A ∈ s, (ordGraph h).Adj A B).card := fun s hs => by
    set N := (plainZ T h).filter fun B => ∃ A ∈ s, (ordGraph h).Adj A B with hN
    have mN : ∀ {B}, B ∈ N ↔ B ∈ (plainZ T h) ∧ ∃ A ∈ s, (ordGraph h).Adj A B := by intro B; simp [hN]
    have total : ∀ F ⊆ T, Away F h → (∀ A ∈ F, h ∉ A) → ∑ v ∈ Partial.raysOf F, cosSq x h v = F.card := fun F hF hA hh => by
      have h5 := sum_away hA (cosSq x h)
      have h6 : marked F h = ∅ := Finset.filter_eq_empty_iff.2 fun A hA => hh A hA
      have h7 : h ∉ Partial.raysOf F := fun e => by obtain ⟨A, hA, h1⟩ := mem_rays.1 e; exact hh A hA h1
      rw [h6, Finset.erase_eq_of_notMem h7, Finset.sum_congr rfl fun A hA => cosSq_base S.rays (S.base A (hF hA))] at h5
      simpa using h5.symm
    have t1 := total s (fun A hA => (mem_free.1 (Y_sub (mY.1 (hs hA)).1)).1)
      (fun A hA B hB => S.Y_away A (mY.1 (hs hA)).1 B (mY.1 (hs hB)).1) fun A hA => hyh A (mY.1 (hs hA)).1
    have t2 := total N (fun A hA => (mem_Z.1 (mX.1 (mN.1 hA).1).1).1)
      (fun A hA B hB => S.Z_away A (mX.1 (mN.1 hA).1).1 B (mX.1 (mN.1 hB).1).1) fun A hA => (mX.1 (mN.1 hA).1).2
    have sub : (Partial.raysOf s).filter (fun v => cosSq x h v ≠ 0) ⊆ insert q₀ (Partial.raysOf N) := fun v hv => by
      obtain ⟨hv, h5⟩ := Finset.mem_filter.1 hv
      obtain ⟨A, hA, hvA⟩ := mem_rays.1 hv
      obtain ⟨h6, h7⟩ := mY.1 (hs hA)
      by_cases hvQ : v ∈ sideQ T h
      · exact Finset.mem_insert.2 (Or.inl (by by_contra n; exact h7 v hvQ n hvA))
      · obtain ⟨B, hB, hvB⟩ : ∃ B ∈ sideZ T h, v ∈ B := by
          by_contra! hcon; exact hvQ (mem_Q.2 ⟨⟨A, h6, hvA⟩, hcon⟩)
        have hvh : v ≠ h := fun e => hyh A h6 (e ▸ hvA)
        have hhB : h ∉ B := fun e => h5 ((cosSq_eq_zero S.rays).2 (S.adj (mem_Z.1 hB).1 e hvB hvh.symm).2)
        exact Finset.mem_insert_of_mem (mem_rays.2 ⟨B, mN.2 ⟨mX.2 ⟨hB, hhB⟩, A, hA, fun e => (mem_Z.1 hB).2 (e ▸ Y_sub h6), v, hvh, hvA, hvB⟩, hvB⟩)
    have h5 : ∑ v ∈ Partial.raysOf s, cosSq x h v ≤ ∑ v ∈ insert q₀ (Partial.raysOf N), cosSq x h v := by
      rw [← Finset.sum_filter_ne_zero]
      exact Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => cosSq_nonneg _
    have h6 : ∑ v ∈ insert q₀ (Partial.raysOf N), cosSq x h v ≤ cosSq x h q₀ + ∑ v ∈ Partial.raysOf N, cosSq x h v := by
      by_cases e : q₀ ∈ Partial.raysOf N
      · rw [Finset.insert_eq_of_mem e]; have := cosSq_nonneg (x := x) (h := h) q₀; linarith
      · rw [Finset.sum_insert e]
    have h7 := S.Q_pos h0
    rw [t1] at h5
    rw [t2] at h6
    have : (s.card : ℝ) < N.card + 1 := by linarith
    have : s.card < N.card + 1 := by exact_mod_cast this
    omega
  obtain ⟨g, hg, hgt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun A : (keepY T h q₀ : Finset (Finset V)) => (plainZ T h).filter fun B => (ordGraph h).Adj A B)).1 fun s => by
      have := hall (s.map ⟨Subtype.val, Subtype.val_injective⟩) fun A hA => by
        obtain ⟨A', -, e'⟩ := Finset.mem_map.1 hA; exact e' ▸ A'.2
      rw [Finset.card_map] at this
      refine this.trans (Finset.card_le_card fun B hB => ?_)
      obtain ⟨h5, A, hA, e⟩ := Finset.mem_filter.1 hB
      obtain ⟨A', hA', e'⟩ := Finset.mem_map.1 hA
      subst e'
      exact Finset.mem_biUnion.2 ⟨A', hA', Finset.mem_filter.2 ⟨h5, e⟩⟩
  have hgX : ∀ A : (keepY T h q₀ : Finset (Finset V)), g A ∈ (plainZ T h) := fun A => (Finset.mem_filter.1 (hgt A)).1
  have hgA : ∀ A : (keepY T h q₀ : Finset (Finset V)), (ordGraph h).Adj A (g A) := fun A => (Finset.mem_filter.1 (hgt A)).2
  have hsurj : Finset.univ.image g = (plainZ T h) := Finset.eq_of_subset_of_card_le (fun B hB => by
    obtain ⟨A, -, rfl⟩ := Finset.mem_image.1 hB; exact hgX A) (by
    rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_coe, hcard])
  have hdisj : ∀ A ∈ keepY T h q₀, A ∉ (plainZ T h) := fun A hA hA' => (mem_Z.1 (mX.1 hA').1).2 (Y_sub (mY.1 hA).1)
  have := matchable_biUnion (H := ordGraph h) (I := (Finset.univ : Finset (keepY T h q₀ : Finset (Finset V)))) (f := fun A => {A.1, g A}) (fun A _ B _ C h5 h6 => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5 h6
    rcases h5 with rfl | rfl <;> rcases h6 with h6 | h6
    · exact Subtype.ext h6
    · exact absurd (h6 ▸ hgX B) (hdisj _ A.2)
    · exact absurd (h6 ▸ hgX A) (hdisj _ B.2)
    · exact hg h6) fun A _ => by
      have := matchable_add (matchable_empty (H := ordGraph h)) (by simp) (by simp) (hgA A)
      convert this using 1
      ext; simp
  convert this using 1
  ext C
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h5 | h5)
    · exact ⟨⟨C, h5⟩, Or.inl rfl⟩
    · rw [← hsurj] at h5
      obtain ⟨A, -, rfl⟩ := Finset.mem_image.1 h5
      exact ⟨A, Or.inr rfl⟩
  · rintro ⟨A, rfl | rfl⟩
    · exact Or.inl A.2
    · exact Or.inr (hgX A)

theorem omission (hn : (Partial.raysOf T).card ≤ 30) {q₀ : V} (h0 : q₀ ∈ sideQ T h) :
    ∃ M ⊆ unmarked T h, Matchable (ordGraph h) M ∧
      ∀ A ∈ unmarked T h, (A ∉ M ↔ A ∈ loose T h ∨ ∃ q ∈ sideQ T h, q ≠ q₀ ∧ q ∈ A) := by
  refine ⟨_, ?_, S.omission_matching hn h0, fun A hA => ?_⟩
  · intro A hA
    rcases Finset.mem_union.1 hA with h1 | h1
    · exact free_unmarked (Y_sub (mem_keepY.1 h1).1)
    · exact mem_unmarked.2 ⟨(mem_Z.1 (mem_plainZ.1 h1).1).1, (mem_plainZ.1 h1).2⟩
  · obtain ⟨h1, h2⟩ := mem_unmarked.1 hA
    rw [loose_eq, Finset.mem_sdiff, Finset.mem_union, mem_keepY, mem_plainZ]
    by_cases h3 : A ∈ free T h
    · have h4 : A ∉ sideZ T h := fun e => (mem_Z.1 e).2 h3
      by_cases h5 : A ∈ sideY T h
      · simp only [h3, h4, h5, true_and, false_and, or_false, not_true, and_false, false_or]
        push Not; rfl
      · simp [h3, h4, h5]
    · have h4 : A ∈ sideZ T h := mem_Z.2 ⟨h1, h3⟩
      simp only [h3, h4, h2, not_false_iff, and_self, or_true, not_true, false_and, false_or, false_iff]
      rintro ⟨q, hq, -, h5⟩
      exact (mem_Q.1 hq).2 A h4 h5

theorem omission_colour (hn : (Partial.raysOf T).card ≤ 30) {q₀ : V} (h0 : q₀ ∈ sideQ T h) {c : Set V} (hc : Ind x c) (hh : h ∈ c)
    (hq : ∀ q ∈ sideQ T h, q ≠ q₀ → q ∈ c) : ∃ A ∈ loose T h, ∀ v ∈ A, v ∉ c := by
  by_contra! hl
  obtain ⟨M, hMU, hM, h1⟩ := S.omission hn h0
  obtain ⟨c', hc', h3, h4⟩ := S.repair (U := unmarked T h) unmarked_sub hMU hM hc (fun _ A hA => (mem_unmarked.1 hA).2)
    fun A hA hAM => by
      rcases (h1 A hA).1 hAM with h5 | ⟨q, h5, n, h6⟩
      · obtain ⟨v, hv, hvc⟩ := hl A h5
        exact ⟨v, hv, hvc, fun C hC hvC => (mem_loose.1 h5).2.2 C (unmarked_sub (hMU hC))
          ⟨fun e => hAM (e ▸ hC), v, fun e => (mem_loose.1 h5).2.1 (e ▸ hv), hv, hvC⟩⟩
      · refine ⟨q, h6, hq q h5 n, fun C hC hqC => ?_⟩
        by_cases h7 : C ∈ free T h
        · by_cases h8 : A ∈ free T h
          · exact S.free_disj h8 h7 (fun e => hAM (e ▸ hC)) h6 hqC
          · exact (mem_Q.1 h5).2 A (mem_Z.2 ⟨unmarked_sub hA, h8⟩) h6
        · exact (mem_Q.1 h5).2 C (mem_Z.2 ⟨unmarked_sub (hMU hC), h7⟩) hqC
  obtain ⟨B, hB, h5⟩ := S.nocol hc'
  obtain ⟨v, hv, hvc⟩ : ∃ v ∈ B, v ∈ c' := by
    by_cases e : h ∈ B
    · exact h4 hh B hB e
    · exact h3 B (mem_unmarked.2 ⟨hB, e⟩)
  exact h5 v hv hvc

/-! ### Sizes -/

/-- A base that misses `h` is joined to at most one base through `h`. -/
theorem one_marked {A B C : Finset V} (hA : A ∈ T) (hh : h ∉ A) (hB : B ∈ marked T h) (hC : C ∈ marked T h)
    (e : (ordGraph h).Adj B A) (e' : (ordGraph h).Adj C A) : B = C := by
  by_contra n
  obtain ⟨hB, hhB⟩ := mem_marked.1 hB
  obtain ⟨hC, hhC⟩ := mem_marked.1 hC
  obtain ⟨n1, u, hu, uB, uA⟩ := e
  obtain ⟨n2, v, hv, vC, vA⟩ := e'
  have := S.hit hA hh uA vA (S.adj hB hhB uB hu.symm) (S.adj hC hhC vC hv.symm)
  subst this
  rcases S.two hB hC hA hu uB vC uA with e | e | e
  · exact n e
  · exact n1 e
  · exact n2 e

/-- The neighbours of a base in `Y`. -/
noncomputable def _root_.OneException.nbY (T : Finset (Finset V)) (h : V) (B : Finset V) : Finset (Finset V) :=
  (sideY T h).filter fun A => (ordGraph h).Adj B A

omit S in
theorem marked_mem_Z {B : Finset V} (hB : B ∈ marked T h) : B ∈ sideZ T h := by
  rw [← marked_Z] at hB; exact (mem_marked.1 hB).1

/-- If all bases through `h` outside `F` have at least `k` neighbours, `Y` has at least `k (t - |F|)` members. -/
theorem nbrs_card {F : Finset (Finset V)} {k : ℕ} (hk : ∀ B ∈ marked T h \ F, k ≤ (nbY T h B).card) :
    (marked T h \ F).card * k ≤ (sideY T h).card := by
  rw [← smul_eq_mul]
  refine (Finset.card_nsmul_le_sum _ _ k hk).trans ?_
  rw [← Finset.card_biUnion]
  · exact Finset.card_le_card (Finset.biUnion_subset.2 fun B _ => Finset.filter_subset _ _)
  · intro B hB C hC n
    refine Finset.disjoint_left.2 fun A hA hA' => n ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hA
    exact S.one_marked (mem_free.1 (Y_sub h1)).1 (mem_unmarked.1 (free_unmarked (Y_sub h1))).2
      (Finset.mem_sdiff.1 hB).1 (Finset.mem_sdiff.1 hC).1 h2 (Finset.mem_filter.1 hA').2

theorem one_nbr {B : Finset V} (hB : B ∈ marked T h \ alone T h) : 1 ≤ (nbY T h B).card := by
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hB
  have h3 := mem_marked.1 h1
  obtain ⟨A, hA, e⟩ : ∃ A ∈ T, (ordGraph h).Adj B A := by
    by_contra! hcon; exact h2 (mem_alone.2 ⟨h3.1, h3.2, hcon⟩)
  exact Finset.card_pos.2 ⟨A, Finset.mem_filter.2 ⟨S.Z_nbr (marked_mem_Z h1) hA e, e⟩⟩

omit S in
theorem alone_sub : alone T h ⊆ marked T h := fun _ hA => mem_marked.2 ⟨(mem_alone.1 hA).1, (mem_alone.1 hA).2.1⟩

theorem alone_le (hn : (Partial.raysOf T).card ≤ 30) : (alone T h).card ≤ 1 := by
  obtain ⟨⟨C, hC⟩, -, -, -, h2, -, -⟩ := S.numbers hn
  obtain ⟨hCf, B, hB, e⟩ := mem_Y.1 hC
  have hBZ := S.free_nbr hCf hB e
  obtain ⟨-, M, hM, hBM⟩ := S.Z_exposed hBZ
  have h3 := S.Y_le closed_self hM
  rw [Z_T, Y_T] at h3
  have h4 : (sideZ T h).filter (fun A => A ∈ M) ⊆ (sideZ T h \ alone T h).erase B := fun A hA => by
    obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hA
    exact Finset.mem_erase.2 ⟨fun e => hBM (e ▸ h6), Finset.mem_sdiff.2 ⟨h5, fun h7 => not_matched subset_rfl hM (mem_alone.1 h7).2.2 h6⟩⟩
  have h5 := Finset.card_le_card h4
  have hBa : B ∈ sideZ T h \ alone T h := Finset.mem_sdiff.2 ⟨hBZ, fun h7 => (mem_alone.1 h7).2.2 C (mem_free.1 hCf).1 e.symm⟩
  rw [Finset.card_erase_of_mem hBa] at h5
  have h6 := Finset.card_sdiff_add_card_eq_card (fun A hA => marked_mem_Z (alone_sub hA) : alone T h ⊆ sideZ T h)
  have := Finset.card_pos.2 ⟨B, hBa⟩
  omega

/-- With an isolated marked base every other base through `h` has two neighbours. -/
theorem two_nbrs (hn : (Partial.raysOf T).card ≤ 30) (h1 : (alone T h).card = 1) {B : Finset V} (hB : B ∈ marked T h \ alone T h) :
    2 ≤ (nbY T h B).card := by
  by_contra hlt
  have h2 := S.one_nbr hB
  obtain ⟨-, -, h8, -, h3, h4, h5⟩ := S.numbers hn
  have h6 := S.nbrs_card (k := 1) fun B hB => S.one_nbr hB
  have h7 := Finset.card_sdiff_add_card_eq_card (alone_sub (T := T) (h := h))
  obtain ⟨hBm, hBa⟩ := Finset.mem_sdiff.1 hB
  obtain ⟨hBT, hhB⟩ := mem_marked.1 hBm
  have hBZ := marked_mem_Z hBm
  obtain ⟨D, hD⟩ := Finset.card_eq_one.1 (by omega : (nbY T h B).card = 1)
  obtain ⟨hDY, e⟩ := Finset.mem_filter.1 (by rw [← nbY, hD]; simp : D ∈ (sideY T h).filter fun A => (ordGraph h).Adj B A)
  obtain ⟨nBD, u, hu, uB, uD⟩ := e
  obtain ⟨p, hpB, hph, hpu, -⟩ := third (S.three hBT) hhB uB hu.symm
  have hDT := (mem_free.1 (Y_sub hDY)).1
  have hp : p ∈ sideP T h := mem_P.2 ⟨hph, ⟨B, hBZ, hpB⟩, fun A hA hpA => by
    have : A ∈ nbY T h B := Finset.mem_filter.2 ⟨hA, fun e => (mem_Z.1 hBZ).2 (e ▸ Y_sub hA), p, hph, hpB, hpA⟩
    rw [hD, Finset.mem_singleton] at this
    subst this
    exact hpu (S.share hBT hDT nBD hpB uB hpA uD)⟩
  have orth : ⟪x p, x h⟫_ℝ = 0 := (S.adj hBT hpB hhB hph).2
  obtain ⟨-, M, hM, hBM⟩ := S.Z_exposed hBZ
  have h9 := S.Y_le closed_self hM
  rw [Z_T, Y_T] at h9
  have hBa' : B ∈ sideZ T h \ alone T h := Finset.mem_sdiff.2 ⟨hBZ, hBa⟩
  have h10 : (sideZ T h).filter (fun A => A ∈ M) = (sideZ T h \ alone T h).erase B := Finset.eq_of_subset_of_card_le (fun A hA => by
    obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hA
    exact Finset.mem_erase.2 ⟨fun e => hBM (e ▸ h6), Finset.mem_sdiff.2 ⟨h5, fun h7 => not_matched subset_rfl hM (mem_alone.1 h7).2.2 h6⟩⟩) (by
      have := Finset.card_sdiff_add_card_eq_card (fun A hA => marked_mem_Z (alone_sub hA) : alone T h ⊆ sideZ T h)
      rw [Finset.card_erase_of_mem hBa']; omega)
  have h11 := loose_card (T := T) (h := h)
  refine S.finish hM hp (L := loose T h ∪ alone T h) (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    ((Finset.card_union_le _ _).trans (by omega)) (fun A hA => ?_) fun A hA hAM => ?_
  · rcases Finset.mem_union.1 hA with h12 | h12
    · have h13 := mem_loose.1 h12
      rw [loose_eq] at h12
      exact ⟨S.P_free hp (Finset.mem_sdiff.1 h12).1, h13.2.2, fun e => absurd e h13.2.1⟩
    · have h13 := mem_alone.1 h12
      exact ⟨fun e => hBa (S.P_private hp hBT h13.1 hpB e ▸ h12), h13.2.2, fun _ => orth⟩
  · by_cases h12 : A ∈ free T h
    · exact Or.inr (Finset.mem_union_left _ (by rw [loose_eq]; exact Finset.mem_sdiff.2 ⟨h12, fun e => hAM (S.Y_M hM e)⟩))
    by_cases h13 : A = B
    · exact Or.inl (h13 ▸ hpB)
    refine Or.inr (Finset.mem_union_right _ ?_)
    by_contra h14
    have : A ∈ (sideZ T h \ alone T h).erase B := Finset.mem_erase.2 ⟨h13, Finset.mem_sdiff.2 ⟨mem_Z.2 ⟨hA, h12⟩, h14⟩⟩
    rw [← h10] at this
    exact hAM (Finset.mem_filter.1 this).2

/-! ### At least three loose bases -/

/-- `v` can still be selected together with `h` and all of `Q` but `q₀`. -/
def _root_.OneException.Live (x : V → E) (T : Finset (Finset V)) (h q₀ v : V) : Prop :=
  ⟪x h, x v⟫_ℝ ≠ 0 ∧ ∀ q ∈ sideQ T h, q ≠ q₀ → ⟪x q, x v⟫_ℝ ≠ 0

/-- Of the rays of a loose base in `F` only one can be orthogonal to `q`, and it has weight at most `1 - cos²`. -/
theorem hit_weight {A F : Finset V} (hA : A ∈ loose T h) (hF : F ⊆ A) {q : V} (hq : q ∈ sideQ T h) :
    ∑ v ∈ F.filter (fun v => ⟪x q, x v⟫_ℝ = 0), cosSq x h v ≤ 1 - cosSq x h q ∧
    (∑ v ∈ F.filter (fun v => ⟪x q, x v⟫_ℝ = 0), cosSq x h v = 1 - cosSq x h q → ∃ v ∈ A, ⟪x q, x v⟫_ℝ = 0 ∧ cosSq x h v = 1 - cosSq x h q) := by
  have hA' := hA
  rw [loose_eq, Finset.mem_sdiff] at hA
  have hAT := (mem_free.1 hA.1).1
  have hqA : q ∉ A := fun e => by
    obtain ⟨⟨B, hB, hqB⟩, -⟩ := mem_Q.1 hq
    exact S.free_disj (Y_sub hB) hA.1 (fun e' => hA.2 (e' ▸ hB)) hqB e
  have h1 : (F.filter fun v => ⟪x q, x v⟫_ℝ = 0).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
    obtain ⟨ha, ha'⟩ := Finset.mem_filter.1 ha
    obtain ⟨hb, hb'⟩ := Finset.mem_filter.1 hb
    exact S.hit hAT hqA (hF ha) (hF hb) ⟨fun e => hqA (e ▸ hF ha), ha'⟩ ⟨fun e => hqA (e ▸ hF hb), hb'⟩
  rcases Finset.eq_empty_or_nonempty (F.filter fun v => ⟪x q, x v⟫_ℝ = 0) with e | ⟨a, ha⟩
  · rw [e, Finset.sum_empty]
    have := S.Q_pos hq
    exact ⟨this.le, fun h => absurd h this.ne⟩
  · have e := Finset.eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb => Finset.card_le_one.1 h1 b hb a ha⟩
    obtain ⟨ha, ha'⟩ := Finset.mem_filter.1 ha
    rw [e, Finset.sum_singleton]
    have := bessel (h := h) S.rays ha'
    exact ⟨by linarith, fun h1 => ⟨a, hF ha, ha', h1⟩⟩

theorem live_exists (hn : (Partial.raysOf T).card ≤ 30) {A : Finset V} (hA : A ∈ loose T h) {q₀ : V} (h0 : q₀ ∈ sideQ T h) :
    ∃ v ∈ A, Live x T h q₀ v := by
  by_contra! hno
  have h1 := cosSq_base (h := h) S.rays (S.base A (mem_loose.1 hA).1)
  have h2 : ∀ v ∈ A, cosSq x h v ≤ ∑ q ∈ (sideQ T h).erase q₀, if ⟪x q, x v⟫_ℝ = 0 then cosSq x h v else 0 := fun v hv => by
    have hpos : ∀ q ∈ (sideQ T h).erase q₀, 0 ≤ if ⟪x q, x v⟫_ℝ = 0 then cosSq x h v else 0 := fun q _ => by
      split_ifs; exacts [cosSq_nonneg _, le_rfl]
    have := hno v hv
    unfold Live at this
    push Not at this
    by_cases e : ⟪x h, x v⟫_ℝ = 0
    · rw [(cosSq_eq_zero S.rays).2 e] at hpos ⊢; exact Finset.sum_nonneg hpos
    · obtain ⟨q, hq, n, e'⟩ := this e
      refine le_trans ?_ (Finset.single_le_sum hpos (Finset.mem_erase.2 ⟨n, hq⟩))
      rw [ite_eq_left e']
  have h3 := Finset.sum_le_sum h2
  rw [h1, Finset.sum_comm] at h3
  have h4 : ∑ q ∈ (sideQ T h).erase q₀, ∑ v ∈ A, (if ⟪x q, x v⟫_ℝ = 0 then cosSq x h v else 0) ≤ ∑ q ∈ (sideQ T h).erase q₀, (1 - cosSq x h q) :=
    Finset.sum_le_sum fun q hq => by
      rw [← Finset.sum_filter]; exact (S.hit_weight hA subset_rfl (Finset.mem_erase.1 hq).2).1
  have h5 := Finset.sum_erase_add (sideQ T h) (fun q => 1 - cosSq x h q) h0
  have h6 := S.Q_le hn
  have h7 := S.Q_pos h0
  linarith

/-- If only the ray `a` of the loose base is ever live, its weight is at least one half; with equality the text's conclusion. -/
theorem half (hn : (Partial.raysOf T).card ≤ 30) {A : Finset V} (hA : A ∈ loose T h) {a : V} (ha : a ∈ A)
    (hl : ∀ q₀ ∈ sideQ T h, ∀ v ∈ A, Live x T h q₀ v → v = a) : 1 / 2 ≤ cosSq x h a ∧
    (cosSq x h a = 1 / 2 → ∀ q ∈ sideQ T h, ∃ v ∈ A, ⟪x q, x v⟫_ℝ = 0 ∧ cosSq x h v = 1 - cosSq x h q) := by
  have h1 := cosSq_base (h := h) S.rays (S.base A (mem_loose.1 hA).1)
  have h2 : ∀ v ∈ A.erase a, 2 * cosSq x h v ≤ ∑ q ∈ sideQ T h, if ⟪x q, x v⟫_ℝ = 0 then cosSq x h v else 0 := fun v hv => by
    obtain ⟨n, hv⟩ := Finset.mem_erase.1 hv
    have hpos : ∀ q ∈ sideQ T h, 0 ≤ if ⟪x q, x v⟫_ℝ = 0 then cosSq x h v else 0 := fun q _ => by
      split_ifs; exacts [cosSq_nonneg _, le_rfl]
    by_cases e : ⟪x h, x v⟫_ℝ = 0
    · rw [(cosSq_eq_zero S.rays).2 e] at hpos ⊢; rw [mul_zero]; exact Finset.sum_nonneg hpos
    have key : ∀ q₀ ∈ sideQ T h, ∃ q ∈ sideQ T h, q ≠ q₀ ∧ ⟪x q, x v⟫_ℝ = 0 := fun q₀ h0 => by
      by_contra! hcon; exact n (hl q₀ h0 v hv ⟨e, hcon⟩)
    obtain ⟨q₁, hq₁⟩ := Finset.card_pos.1 (by have := S.Q_two hn; omega : 0 < (sideQ T h).card)
    obtain ⟨q₂, hq₂, -, e₂⟩ := key q₁ hq₁
    obtain ⟨q₃, hq₃, n₃, e₃⟩ := key q₂ hq₂
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg (s := {q₂, q₃}) (by
      intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption) fun q hq _ => hpos q hq)
    rw [Finset.sum_pair n₃.symm, ite_eq_left e₂, ite_eq_left e₃]; ring
  have h3 := Finset.sum_le_sum h2
  rw [← Finset.mul_sum, Finset.sum_comm] at h3
  have h4 : ∀ q ∈ sideQ T h, ∑ v ∈ A.erase a, (if ⟪x q, x v⟫_ℝ = 0 then cosSq x h v else 0) ≤ 1 - cosSq x h q := fun q hq => by
    rw [← Finset.sum_filter]; exact (S.hit_weight hA (Finset.erase_subset _ _) hq).1
  have h5 := Finset.sum_le_sum h4
  have h6 := S.Q_le hn
  have h7 := Finset.sum_erase_add A (cosSq x h) ha
  refine ⟨by linarith, fun e q hq => ?_⟩
  have h8 := (Finset.sum_eq_sum_iff_of_le h4).1 (by linarith) q hq
  rw [← Finset.sum_filter] at h8
  exact (S.hit_weight hA (Finset.erase_subset _ _) hq).2 h8

/-- **At least three loose bases.** -/
theorem three_loose (hn : (Partial.raysOf T).card ≤ 30) : 3 ≤ (loose T h).card := by
  by_contra hlt
  have hQ2 := S.Q_two hn
  obtain ⟨q₁, hq₁⟩ := Finset.card_pos.1 (by omega : 0 < (sideQ T h).card)
  -- selecting live rays in the loose bases is impossible
  have sel : ∀ q₀ ∈ sideQ T h, ∀ D : Set V, Ind x D → (∀ v ∈ D, Live x T h q₀ v) → ∃ A ∈ loose T h, ∀ v ∈ A, v ∉ D := fun q₀ h0 D hD hl => by
    have hQQ : ∀ q ∈ sideQ T h, q ≠ q₀ → ∀ r ∈ sideQ T h, r ≠ q₀ → ⟪x q, x r⟫_ℝ ≠ 0 := fun q hq n r hr n' => by
      by_cases h3 : 3 ≤ (sideQ T h).card
      · exact S.Q_nonorth hn h3 hq hr
      · have : ((sideQ T h).erase q₀).card ≤ 1 := by rw [Finset.card_erase_of_mem h0]; omega
        rw [Finset.card_le_one.1 this q (Finset.mem_erase.2 ⟨n, hq⟩) r (Finset.mem_erase.2 ⟨n', hr⟩)]
        exact fun e => S.rays.ne_zero r (inner_self_eq_zero.1 e)
    obtain ⟨A, hA, h1⟩ := S.omission_colour hn h0 (c := {v | v = h ∨ (v ∈ sideQ T h ∧ v ≠ q₀) ∨ v ∈ D}) (by
      rintro v (rfl | ⟨hv, n⟩ | hv) w (rfl | ⟨hw, n'⟩ | hw) e
      · exact e.ne rfl
      · exact S.Q_active hn hw e.2
      · exact (hl w hw).1 e.2
      · exact S.Q_active hn hv e.symm.2
      · exact hQQ v hv n w hw n' e.2
      · exact (hl w hw).2 v hv n e.2
      · exact (hl v hv).1 e.symm.2
      · exact (hl v hv).2 w hw n' e.symm.2
      · exact hD v hv w hw e) (Or.inl rfl) fun q hq n => Or.inr (Or.inl ⟨hq, n⟩)
    exact ⟨A, hA, fun v hv hvD => h1 v hv (Or.inr (Or.inr hvD))⟩
  obtain ⟨A, hA, -⟩ := sel q₁ hq₁ ∅ (fun a ha => absurd ha (by simp)) (fun a ha => absurd ha (by simp))
  obtain ⟨A', hA', hAA⟩ : ∃ A' ∈ loose T h, ∀ B ∈ loose T h, B = A ∨ B = A' := by
    by_cases e : ∃ A' ∈ loose T h, A' ≠ A
    · obtain ⟨A', hA', n⟩ := e
      refine ⟨A', hA', fun B hB => ?_⟩
      by_contra! hcon
      have := Finset.card_le_card (by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption : ({B, A, A'} : Finset (Finset V)) ⊆ loose T h)
      rw [Finset.card_eq_three.2 ⟨B, A, A', hcon.1, hcon.2, n.symm, rfl⟩] at this
      omega
    · push Not at e
      exact ⟨A, hA, fun B hB => Or.inl (e B hB)⟩
  have hAT := (mem_loose.1 hA).1
  have hAT' := (mem_loose.1 hA').1
  -- all live pairs are orthogonal
  have pair : ∀ q₀ ∈ sideQ T h, ∀ v ∈ A, ∀ v' ∈ A', Live x T h q₀ v → Live x T h q₀ v' → (orthGraph x).Adj v v' := fun q₀ h0 v hv v' hv' l l' => by
    by_contra e
    obtain ⟨B, hB, h1⟩ := sel q₀ h0 {v, v'} (by
      rintro a (rfl | rfl) b (rfl | rfl) e'
      · exact e'.ne rfl
      · exact e e'
      · exact e e'.symm
      · exact e'.ne rfl) (by rintro a (rfl | rfl) <;> assumption)
    rcases hAA B hB with rfl | rfl
    · exact h1 v hv (by simp)
    · exact h1 v' hv' (by simp)
  have hne : A ≠ A' := fun e => by
    subst e
    obtain ⟨v, hv, l⟩ := S.live_exists hn hA hq₁
    exact (pair q₁ hq₁ v hv v hv l l).ne rfl
  have disj : ∀ v ∈ A, v ∉ A' := fun v hv hv' => (mem_loose.1 hA).2.2 A' hAT' ⟨hne, v, fun e => (mem_loose.1 hA).2.1 (e ▸ hv), hv, hv'⟩
  obtain ⟨a, ha, la⟩ := S.live_exists hn hA hq₁
  obtain ⟨a', ha', la'⟩ := S.live_exists hn hA' hq₁
  have haa := pair q₁ hq₁ a ha a' ha' la la'
  -- only one orthogonal pair between the two bases
  have one : ∀ b ∈ A, ∀ b' ∈ A', (orthGraph x).Adj b b' → b = a ∧ b' = a' := fun b hb b' hb' e => by
    have h1 : b = a := by
      by_contra n
      by_cases n' : b' = a'
      · subst n'
        exact n (S.hit hAT (fun h => disj b' h hb') hb ha e.symm haa.symm)
      · rcases S.sq a a' b' b haa (S.adj hAT' ha' hb' (Ne.symm n')) e.symm (S.adj hAT hb ha n) with h | h
        · exact disj a ha (h ▸ hb')
        · exact disj b hb (h ▸ ha')
    subst h1
    exact ⟨rfl, S.hit hAT' (disj b hb) hb' ha' e haa⟩
  obtain ⟨w1, w2⟩ := S.half hn hA ha fun q₀ h0 v hv l => by
    obtain ⟨v', hv', l'⟩ := S.live_exists hn hA' h0
    exact (one v hv v' hv' (pair q₀ h0 v hv v' hv' l l')).1
  obtain ⟨w1', w2'⟩ := S.half hn hA' ha' fun q₀ h0 v' hv' l' => by
    obtain ⟨v, hv, l⟩ := S.live_exists hn hA h0
    exact (one v hv v' hv' (pair q₀ h0 v hv v' hv' l l')).2
  have hb := bessel (h := h) S.rays haa.2
  obtain ⟨v, hv, e, c⟩ := w2 (by linarith) q₁ hq₁
  obtain ⟨v', hv', e', c'⟩ := w2' (by linarith) q₁ hq₁
  exact disj v hv (proj_unique S.rays (Q_ne hq₁) e e' c c' ▸ hv')

end Indep

theorem omission : Omission := fun _ _ _ S _ h0 => ⟨S.toIndep.omission S.card h0, fun _ hc hh hq =>
  S.toIndep.omission_colour S.card h0 (ind_iff.2 hc) hh hq⟩

theorem equalitySizes : EqualitySizes := fun x T h S => by
  have I := S.toIndep
  have h3 := I.three_loose S.card
  have h4 := I.alone_le S.card
  obtain ⟨-, -, h8, -, h5, h6, h7⟩ := I.numbers S.card
  have h9 := loose_card (T := T) (h := h)
  have h10 := Finset.card_sdiff_add_card_eq_card (Indep.alone_sub (T := T) (h := h))
  have h11 := I.nbrs_card (k := 1) fun B hB => I.one_nbr hB
  have h12 : (alone T h).card = 1 → (marked T h \ alone T h).card * 2 ≤ (sideY T h).card := fun e =>
    I.nbrs_card fun B hB => I.two_nbrs S.card e hB
  refine ⟨by omega, ?_, h3, h4, fun e => by omega, fun e => by have := h12 e; omega⟩
  by_cases e : (alone T h).card = 1
  · have := h12 e; omega
  · omega

end OneException
