import SharedDegree.FiveFive

/-!
# Fitting the parts into 31 rays (math-model 041, section 4)

Everything about angles enters through two hypotheses on the graph: `Small` (few disjoint bases have a colouring) and `Fixed`
(at most seven bases have a colouring in which a given outside ray is 1).
-/

set_option linter.unusedSectionVars false

open Classical
open NoFourfold (NoSquare)

namespace SharedDegree

variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)}

/-- Pairwise disjoint bases of the list with together at most `n` rays have a colouring. -/
def Small (G : SimpleGraph V) (T : Finset (Finset V)) (n : ℕ) : Prop :=
  ∀ F ⊆ T, (∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) → 3 * F.card ≤ n → Colourable G F

/-- At most seven bases of the list have a colouring in which a given ray outside them is 1. -/
def Fixed (G : SimpleGraph V) (T : Finset (Finset V)) : Prop :=
  ∀ F ⊆ T, ∀ v, (∀ t ∈ F, v ∉ t) → F.card ≤ 7 →
    ∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, ¬G.Adj a b) ∧ v ∈ c ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c

variable {S : Finset (Finset V)} {P : Finset (Finset (Finset V))}

theorem cover3 (i j : Fin 3) : j = i ∨ j = i + 1 ∨ j = i + 2 := by revert i j; decide

theorem choice_of_set [Nonempty V] {c : Set V} (hc : ∀ a ∈ c, ∀ b ∈ c, ¬G.Adj a b)
    (h : ∀ D ∈ P, ∃ v, IsBoundary D v ∧ v ∈ c) : HasChoice G P := by
  choose! b hb hbc using h
  exact ⟨b, hb, fun D hD D' hD' _ => hc _ (hbc D hD) _ (hbc D' hD')⟩

/-- Two sets of at least two rays, disjoint, have a pair that is not orthogonal. -/
theorem free_pair (hG : NoSquare G) {X Y : Finset V} (hX : 2 ≤ X.card) (hY : 2 ≤ Y.card) :
    ∃ p ∈ X, ∃ q ∈ Y, ¬G.Adj p q := by
  by_contra! hcon
  obtain ⟨p, hp, p', hp', h1⟩ := Finset.one_lt_card.1 hX
  obtain ⟨q, hq, q', hq', h2⟩ := Finset.one_lt_card.1 hY
  exact nosq hG h1 h2 (hcon p hp q hq) (hcon p hp q' hq') (hcon p' hp' q hq) (hcon p' hp' q' hq')

/-- At most one ray of a base leaves fewer than two rays of a set of at least three rays outside the base. -/
theorem few_bad (hG : NoSquare G) {B X : Finset V} (h3 : B.card = 3) (hc : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → G.Adj a b)
    (hX : 3 ≤ X.card) (hXB : ∀ p ∈ X, p ∉ B) : (B.filter fun a => (X.filter fun p => ¬G.Adj a p).card ≤ 1).card ≤ 1 := by
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  obtain ⟨ha, ha'⟩ := Finset.mem_filter.1 ha
  obtain ⟨hb, hb'⟩ := Finset.mem_filter.1 hb
  by_contra hne
  have h1 := Finset.card_filter_add_card_filter_not (s := X) (fun p => G.Adj a p)
  have h2 := Finset.card_filter_add_card_filter_not (s := X) (fun p => G.Adj b p)
  have h4 : Disjoint (X.filter fun p => G.Adj a p) (X.filter fun p => G.Adj b p) := Finset.disjoint_left.2 fun p h5 h6 => by
    obtain ⟨hp, h5⟩ := Finset.mem_filter.1 h5
    exact hne (hit_le hG h3 hc (hXB p hp) ha hb h5.symm (Finset.mem_filter.1 h6).2.symm)
  have h7 := Finset.card_le_card (Finset.union_subset (Finset.filter_subset (fun p => G.Adj a p) X)
    (Finset.filter_subset (fun p => G.Adj b p) X))
  rw [Finset.card_union_of_disjoint h4] at h7
  omega

namespace Setting
variable (h : Setting G T) (hP : Decomposition (baseGraph V) T S P)
include h hP

theorem sub {D : Finset (Finset V)} (hD : D ∈ P) : D ⊆ T := (hP.part D hD).1.trans Finset.sdiff_subset

/-- Different parts have no ray in common. -/
theorem rays_disj {D D' : Finset (Finset V)} (hD : D ∈ P) (hD' : D' ∈ P) (hne : D ≠ D') {v : V} (hv : v ∈ D.biUnion id) :
    v ∉ D'.biUnion id := fun hv' => by
  obtain ⟨A, hA, hvA⟩ := mem_biU.1 hv
  obtain ⟨B, hB, hvB⟩ := mem_biU.1 hv'
  have hAB : A ≠ B := fun e => hne (hP.disj D hD D' hD' A hA (e ▸ hB))
  exact hne (hP.disj D hD D' hD' B (hP.closed D hD A hA B ((hP.part D' hD').1 hB) ⟨hAB, v, hvA, hvB⟩) hB)

theorem sum_rays : ∑ D ∈ P, (D.biUnion id).card ≤ (T.biUnion id).card := by
  rw [← Finset.card_biUnion fun D hD D' hD' hne => Finset.disjoint_left.2 fun v hv => h.rays_disj hP hD hD' hne hv]
  refine Finset.card_le_card fun v hv => ?_
  obtain ⟨D, hD, hv⟩ := Finset.mem_biUnion.1 hv
  obtain ⟨A, hA, hvA⟩ := mem_biU.1 hv
  exact mem_biU.2 ⟨A, h.sub hP hD hA, hvA⟩

theorem single {D : Finset (Finset V)} (hD : D ∈ P) (h1 : D.card = 1) : ∃ B ∈ T, D = {B} ∧ (D.biUnion id).card = 3 ∧
    ∀ v ∈ B, IsBoundary D v := by
  obtain ⟨B, rfl⟩ := Finset.card_eq_one.1 h1
  have hB : B ∈ T := h.sub hP hD (by simp)
  refine ⟨B, hB, rfl, by simpa using h.three B hB, fun v hv => ⟨⟨B, by simp, hv⟩, fun X hX Y hY _ _ => ?_⟩⟩
  rw [Finset.mem_singleton.1 hX, Finset.mem_singleton.1 hY]

theorem exists_boundary {D : Finset (Finset V)} (hD : D ∈ P) : ∃ v, IsBoundary D v := by
  by_cases h1 : D.card = 1
  · obtain ⟨B, hB, -, -, h2⟩ := h.single hP hD h1
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by rw [h.three B hB]; norm_num : 0 < B.card)
    exact ⟨v, h2 v hv⟩
  · have := h.table (h.sub hP hD) (hP.part D hD).2 (hP.critical D hD) h1
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < (bd D).card)
    exact ⟨v, mem_bd.1 hv⟩

/-- All parts but one have at most seven bases together. -/
theorem all_but_one [Nonempty V] (h7 : Fixed G T) {E : Finset (Finset V)} (hE : E ∈ P)
    (hle : ∑ D ∈ P.erase E, D.card ≤ 7) : HasChoice G P := by
  obtain ⟨v, hv⟩ := h.exists_boundary hP hE
  have hsub : (P.erase E).biUnion id ⊆ T := fun A hA => by
    obtain ⟨D, hD, hA⟩ := Finset.mem_biUnion.1 hA
    exact h.sub hP (Finset.mem_of_mem_erase hD) hA
  have hvE : v ∈ E.biUnion id := mem_biU.2 hv.1
  obtain ⟨c, hc, hvc, hm⟩ := h7 _ hsub v (fun A hA hvA => by
    obtain ⟨D, hD, hA⟩ := Finset.mem_biUnion.1 hA
    have hD' := Finset.mem_erase.1 hD
    exact h.rays_disj hP hE hD'.2 hD'.1.symm hvE (mem_biU.2 ⟨A, hA, hvA⟩)) (Finset.card_biUnion_le.trans hle)
  refine choice_of_set hc fun D hD => ?_
  by_cases e : D = E
  · subst e; exact ⟨v, hv, hvc⟩
  · exact boundary_of_colouring h.plain (h.sub hP hD) (hP.part D hD).2 hc fun t ht =>
      hm t (Finset.mem_biUnion.2 ⟨D, Finset.mem_erase.2 ⟨e, hD⟩, ht⟩)

/-- Only single bases. -/
theorem all_single [Nonempty V] {n : ℕ} (hs : Small G T n) (hn : (T.biUnion id).card ≤ n) (h1 : ∀ D ∈ P, D.card = 1) :
    HasChoice G P := by
  have hsub : P.biUnion id ⊆ T := fun A hA => by
    obtain ⟨D, hD, hA⟩ := Finset.mem_biUnion.1 hA
    exact h.sub hP hD hA
  obtain ⟨c, hc, hm⟩ := hs (P.biUnion id) hsub (fun A hA B hB hne => by
    obtain ⟨D, hD, hA⟩ := Finset.mem_biUnion.1 hA
    obtain ⟨E, hE, hB⟩ := Finset.mem_biUnion.1 hB
    have hDE : D ≠ E := fun e => by
      subst e
      obtain ⟨X, hX⟩ := Finset.card_eq_one.1 (h1 D hD)
      simp only [id, hX, Finset.mem_singleton] at hA hB
      exact hne (hA.trans hB.symm)
    exact Finset.disjoint_left.2 fun v hv hv' => h.rays_disj hP hD hE hDE (mem_biU.2 ⟨A, hA, hv⟩) (mem_biU.2 ⟨B, hB, hv'⟩)) (by
    have h2 := h.sum_rays hP
    rw [Finset.sum_congr rfl fun D hD => (h.single hP hD (h1 D hD)).choose_spec.2.2.1, Finset.sum_const, smul_eq_mul] at h2
    have h3 : (P.biUnion id).card ≤ P.card := Finset.card_biUnion_le.trans (by
      simp only [id]
      rw [Finset.sum_congr rfl h1]; simp)
    omega)
  refine choice_of_set hc fun D hD => ?_
  exact boundary_of_colouring h.plain (h.sub hP hD) (hP.part D hD).2 hc fun t ht => hm t (Finset.mem_biUnion.2 ⟨D, hD, ht⟩)

/-- Boundary rays of one part against another part of five bases. -/
theorem hit_other {D E : Finset (Finset V)} (hD : D ∈ P) (hE : E ∈ P) (hne : D ≠ E) (h5 : E.card = 5) {z : V}
    (hz : z ∈ D.biUnion id) : ((bd E).filter fun u => G.Adj z u).card ≤ 2 :=
  h.hits_five (h.sub hP hE) (hP.critical E hE) h5 (h.rays_disj hP hD hE hne hz)

theorem bd_sub {D : Finset (Finset V)} {v : V} (hv : v ∈ bd D) : v ∈ D.biUnion id := mem_biU.2 (mem_bd.1 hv).1

/-- Three parts of five bases and nothing else. -/
theorem three_fives [Nonempty V] {D E F : Finset (Finset V)} (hPe : P = {D, E, F}) (hDE : D ≠ E) (hDF : D ≠ F) (hEF : E ≠ F)
    (hD : D.card = 5 ∧ (bd D).card = 5) (hE : E.card = 5 ∧ (bd E).card = 5) (hF : F.card = 5 ∧ (bd F).card = 5) :
    HasChoice G P := by
  have mD : D ∈ P := by rw [hPe]; simp
  have mE : E ∈ P := by rw [hPe]; simp
  have mF : F ∈ P := by rw [hPe]; simp
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < (bd D).card)
  obtain ⟨q, hq, hpq⟩ : ∃ q ∈ bd E, ¬G.Adj p q := by
    by_contra! hcon
    have := h.hit_other hP mD mE hDE hE.1 (h.bd_sub hP hp)
    rw [Finset.filter_true_of_mem hcon] at this
    omega
  obtain ⟨r, hr, hpr, hqr⟩ : ∃ r ∈ bd F, ¬G.Adj p r ∧ ¬G.Adj q r := by
    by_contra! hcon
    have h1 := h.hit_other hP mD mF hDF hF.1 (h.bd_sub hP hp)
    have h2 := h.hit_other hP mE mF hEF hF.1 (h.bd_sub hP hq)
    have h3 : bd F ⊆ ((bd F).filter fun u => G.Adj p u) ∪ ((bd F).filter fun u => G.Adj q u) := fun u hu => by
      by_cases e : G.Adj p u
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hu, e⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hu, hcon u hu e⟩)
    have := (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
    omega
  refine choice_of_set (c := {p, q, r}) ?_ fun X hX => ?_
  · rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) hab <;> first | exact hab.ne rfl | exact absurd hab ‹_› | exact absurd hab.symm ‹_›
  · rw [hPe] at hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl
    · exact ⟨p, mem_bd.1 hp, by simp⟩
    · exact ⟨q, mem_bd.1 hq, by simp⟩
    · exact ⟨r, mem_bd.1 hr, by simp⟩

/-- Two parts with at least three boundary rays each and at most one single base. -/
theorem two_and_one [Nonempty V] {D E : Finset (Finset V)} (hD : D ∈ P) (hE : E ∈ P) (hDE : D ≠ E)
    (hqD : 3 ≤ (bd D).card) (hqE : 3 ≤ (bd E).card) (hs : ∀ X ∈ P, X ≠ D → X ≠ E → X.card = 1)
    (h1 : ∀ X ∈ P, ∀ Y ∈ P, X ≠ D → X ≠ E → Y ≠ D → Y ≠ E → X = Y) : HasChoice G P := by
  by_cases hex : ∃ X ∈ P, X ≠ D ∧ X ≠ E
  · obtain ⟨X, hX, hXD, hXE⟩ := hex
    obtain ⟨B, hB, hXB, -, hbB⟩ := h.single hP hX (hs X hX hXD hXE)
    have hBX : ∀ v ∈ B, v ∈ X.biUnion id := fun v hv => mem_biU.2 ⟨B, by rw [hXB]; simp, hv⟩
    have b1 := few_bad h.square (h.three B hB) (h.plain.clique B hB) hqD fun p hp hpB =>
      h.rays_disj hP hX hD hXD (hBX p hpB) (h.bd_sub hP hp)
    have b2 := few_bad h.square (h.three B hB) (h.plain.clique B hB) hqE fun p hp hpB =>
      h.rays_disj hP hX hE hXE (hBX p hpB) (h.bd_sub hP hp)
    obtain ⟨a, ha, ha1, ha2⟩ : ∃ a ∈ B, 2 ≤ ((bd D).filter fun p => ¬G.Adj a p).card ∧ 2 ≤ ((bd E).filter fun p => ¬G.Adj a p).card := by
      by_contra! hcon
      have h3 : B ⊆ (B.filter fun a => ((bd D).filter fun p => ¬G.Adj a p).card ≤ 1) ∪
          (B.filter fun a => ((bd E).filter fun p => ¬G.Adj a p).card ≤ 1) := fun u hu => by
        by_cases e : ((bd D).filter fun p => ¬G.Adj u p).card ≤ 1
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hu, e⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hu, by have := hcon u hu (by omega); omega⟩)
      have := (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
      rw [h.three B hB] at this
      omega
    obtain ⟨p, hp, q, hq, hpq⟩ := free_pair h.square ha1 ha2
    obtain ⟨hp, hap⟩ := Finset.mem_filter.1 hp
    obtain ⟨hq, haq⟩ := Finset.mem_filter.1 hq
    refine choice_of_set (c := {p, q, a}) ?_ fun Y hY => ?_
    · rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) hab <;> first | exact hab.ne rfl | exact absurd hab ‹_› | exact absurd hab.symm ‹_›
    · by_cases eD : Y = D
      · subst eD; exact ⟨p, mem_bd.1 hp, by simp⟩
      by_cases eE : Y = E
      · subst eE; exact ⟨q, mem_bd.1 hq, by simp⟩
      obtain rfl := h1 X hX Y hY hXD hXE eD eE
      exact ⟨a, hbB a ha, by simp⟩
  · push Not at hex
    obtain ⟨p, hp, q, hq, hpq⟩ := free_pair h.square (by omega : 2 ≤ (bd D).card) (by omega : 2 ≤ (bd E).card)
    refine choice_of_set (c := {p, q}) ?_ fun Y hY => ?_
    · rintro a (rfl | rfl) b (rfl | rfl) hab <;> first | exact hab.ne rfl | exact absurd hab ‹_› | exact absurd hab.symm ‹_›
    · by_cases eD : Y = D
      · subst eD; exact ⟨p, mem_bd.1 hp, by simp⟩
      · obtain rfl := hex Y hY eD
        exact ⟨q, mem_bd.1 hq, by simp⟩

/-- Two parts of five bases and three single bases. -/
theorem two_fives [Nonempty V] {D E : Finset (Finset V)} (hD : D ∈ P) (hE : E ∈ P) (hDE : D ≠ E)
    (hD5 : D.card = 5 ∧ (bd D).card = 5) (hE5 : E.card = 5 ∧ (bd E).card = 5) (hs : ∀ X ∈ P, X ≠ D → X ≠ E → X.card = 1)
    (h3 : ((P.erase D).erase E).card = 3) : HasChoice G P := by
  obtain ⟨X₀, X₁, X₂, n01, n02, n12, hX⟩ := Finset.card_eq_three.1 h3
  let X : Fin 3 → Finset (Finset V) := ![X₀, X₁, X₂]
  have hXi : Function.Injective X := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp [X, n01, n02, n12, n01.symm, n02.symm, n12.symm] at e ⊢
  have hXm : ∀ i, X i ≠ E ∧ X i ≠ D ∧ X i ∈ P := fun i => by
    have : X i ∈ (P.erase D).erase E := by rw [hX]; fin_cases i <;> simp [X]
    simpa only [Finset.mem_erase] using this
  have hXs : ∀ Y ∈ P, Y ≠ D → Y ≠ E → ∃ i, Y = X i := fun Y hY h1 h2 => by
    have : Y ∈ (P.erase D).erase E := by simp only [Finset.mem_erase]; exact ⟨h2, h1, hY⟩
    rw [hX] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e | e
    · exact ⟨0, e⟩
    · exact ⟨1, e⟩
    · exact ⟨2, e⟩
  choose B hB hXB _ hbB using fun i => h.single hP (hXm i).2.2 (hs _ (hXm i).2.2 (hXm i).2.1 (hXm i).1)
  have hBX : ∀ i, ∀ v ∈ B i, v ∈ (X i).biUnion id := fun i v hv => mem_biU.2 ⟨B i, by rw [hXB i]; simp, hv⟩
  have C : FiveFive.Config G (bd D) (bd E) B :=
    { square := h.square
      cardX := hD5.2
      cardY := hE5.2
      cardB := fun i => h.three _ (hB i)
      clique := fun i => h.plain.clique _ (hB i)
      XY := fun v hv hv' => h.rays_disj hP hD hE hDE (h.bd_sub hP hv) (h.bd_sub hP hv')
      XB := fun v hv i hv' => h.rays_disj hP hD (hXm i).2.2 (hXm i).2.1.symm (h.bd_sub hP hv) (hBX i v hv')
      YB := fun v hv i hv' => h.rays_disj hP hE (hXm i).2.2 (hXm i).1.symm (h.bd_sub hP hv) (hBX i v hv')
      BB := fun i j hij v hv hv' => h.rays_disj hP (hXm i).2.2 (hXm j).2.2 (fun e => hij (hXi e)) (hBX i v hv) (hBX j v hv')
      hitX := by
        rintro z (hz | ⟨i, hz⟩)
        · exact h.hit_other hP hE hD hDE.symm hD5.1 (h.bd_sub hP hz)
        · exact h.hit_other hP (hXm i).2.2 hD (hXm i).2.1 hD5.1 (hBX i z hz)
      hitY := by
        rintro z (hz | ⟨i, hz⟩)
        · exact h.hit_other hP hD hE hDE hE5.1 (h.bd_sub hP hz)
        · exact h.hit_other hP (hXm i).2.2 hE (hXm i).1 hE5.1 (hBX i z hz) }
  obtain ⟨p, hp, q, hq, hpq, i, a, ha, b, hb, c, hc, hab, hbc, hca⟩ := C.exists_choice
  obtain ⟨ha, hpa, hqa⟩ := Finset.mem_filter.1 ha
  obtain ⟨hb, hpb, hqb⟩ := Finset.mem_filter.1 hb
  obtain ⟨hc, hpc, hqc⟩ := Finset.mem_filter.1 hc
  refine choice_of_set (c := {p, q, a, b, c}) ?_ fun Y hY => ?_
  · rintro u (rfl | rfl | rfl | rfl | rfl) v (rfl | rfl | rfl | rfl | rfl) huv <;>
      first | exact huv.ne rfl | exact absurd huv ‹_› | exact absurd huv.symm ‹_›
  · by_cases eD : Y = D
    · subst eD; exact ⟨p, mem_bd.1 hp, by simp⟩
    by_cases eE : Y = E
    · subst eE; exact ⟨q, mem_bd.1 hq, by simp⟩
    obtain ⟨j, rfl⟩ := hXs Y hY eD eE
    have : j = i ∨ j = i + 1 ∨ j = i + 2 := cover3 i j
    rcases this with rfl | rfl | rfl
    · exact ⟨a, hbB _ a ha, by simp⟩
    · exact ⟨b, hbB _ b hb, by simp⟩
    · exact ⟨c, hbB _ c hc, by simp⟩

/-- **Section 4**: on at most 31 rays the choice of section 2 exists. -/
theorem fit [Nonempty V] {n : ℕ} (hn31 : n ≤ 31) (hn : (T.biUnion id).card ≤ n) (hs : Small G T n) (h7 : Fixed G T) :
    HasChoice G P := by
  have hsum := (h.sum_rays hP).trans (hn.trans hn31)
  set N := P.filter fun D => ¬D.card = 1 with hN
  set O := P.filter fun D => D.card = 1 with hO
  have mN : ∀ {D}, D ∈ N ↔ D ∈ P ∧ D.card ≠ 1 := by intro D; simp [hN]
  have mO : ∀ {D}, D ∈ O ↔ D ∈ P ∧ D.card = 1 := by intro D; simp [hO]
  have tab := fun D (hD : D ∈ N) => h.table (h.sub hP (mN.1 hD).1) (hP.part D (mN.1 hD).1).2 (hP.critical D (mN.1 hD).1) (mN.1 hD).2
  have split : ∀ f : Finset (Finset V) → ℕ, ∑ D ∈ P, f D = ∑ D ∈ O, f D + ∑ D ∈ N, f D := fun f =>
    (Finset.sum_filter_add_sum_filter_not P _ f).symm
  have hO3 : ∑ D ∈ O, (D.biUnion id).card = 3 * O.card := by
    rw [Finset.sum_congr rfl fun D hD => (h.single hP (mO.1 hD).1 (mO.1 hD).2).choose_spec.2.2.1, Finset.sum_const, smul_eq_mul, mul_comm]
  have hO1 : ∑ D ∈ O, D.card = O.card := by
    rw [Finset.sum_congr rfl fun D hD => (mO.1 hD).2]; simp
  rw [split, hO3] at hsum
  -- all parts but `E`
  have but : ∀ E ∈ P, (O.card + ∑ D ∈ N, D.card ≤ 7 + E.card) → HasChoice G P := fun E hE hle => by
    refine h.all_but_one hP h7 hE ?_
    have h1 := Finset.sum_erase_add P (fun D => D.card) hE
    rw [split, hO1] at h1
    omega
  have hN3 : N.card ≤ 3 := by
    have := Finset.card_nsmul_le_sum N (fun D => (D.biUnion id).card) 10 fun D hD => by have := tab D hD; omega
    rw [smul_eq_mul] at this
    omega
  have hcases : N.card = 0 ∨ N.card = 1 ∨ N.card = 2 ∨ N.card = 3 := by omega
  rcases hcases with e | e | e | e
  · refine h.all_single hP hs hn fun D hD => ?_
    by_contra h1
    have : D ∈ N := mN.2 ⟨hD, h1⟩
    rw [Finset.card_eq_zero.1 e] at this
    simp at this
  · obtain ⟨D, hD⟩ := Finset.card_eq_one.1 e
    have mD : D ∈ N := by rw [hD]; simp
    have t := tab D mD
    rw [hD, Finset.sum_singleton] at hsum
    refine but D (mN.1 mD).1 ?_
    rw [hD, Finset.sum_singleton]
    omega
  · obtain ⟨D, E, hDE, hDEe⟩ := Finset.card_eq_two.1 e
    have mD : D ∈ N := by rw [hDEe]; simp
    have mE : E ∈ N := by rw [hDEe]; simp
    have t := tab D mD
    have t' := tab E mE
    rw [hDEe, Finset.sum_pair hDE] at hsum
    have butD := but D (mN.1 mD).1
    have butE := but E (mN.1 mE).1
    rw [hDEe, Finset.sum_pair hDE] at butD butE
    have hs : ∀ X ∈ P, X ≠ D → X ≠ E → X ∈ O := fun X hX h1 h2 => by
      by_contra h3
      have : X ∈ N := mN.2 ⟨hX, fun h4 => h3 (mO.2 ⟨hX, h4⟩)⟩
      rw [hDEe] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      tauto
    by_cases c1 : O.card + (D.card + E.card) ≤ 7 + D.card
    · exact butD c1
    by_cases c2 : O.card + (D.card + E.card) ≤ 7 + E.card
    · exact butE c2
    by_cases c3 : O.card ≤ 1
    · refine h.two_and_one hP (mN.1 mD).1 (mN.1 mE).1 hDE (by omega) (by omega) (fun X hX h1 h2 => (mO.1 (hs X hX h1 h2)).2)
        fun X hX Y hY h1 h2 h3 h4 => Finset.card_le_one.1 c3 X (hs X hX h1 h2) Y (hs Y hY h3 h4)
    · refine h.two_fives hP (mN.1 mD).1 (mN.1 mE).1 hDE ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (fun X hX h1 h2 => (mO.1 (hs X hX h1 h2)).2) ?_
      have h1 : (P.erase D).erase E = O := by
        ext X
        simp only [Finset.mem_erase]
        refine ⟨fun h => hs X h.2.2 h.2.1 h.1, fun h => ⟨?_, ?_, (mO.1 h).1⟩⟩
        · rintro rfl; exact (mN.1 mE).2 (mO.1 h).2
        · rintro rfl; exact (mN.1 mD).2 (mO.1 h).2
      rw [h1]; omega
  · obtain ⟨D, E, F, hDE, hDF, hEF, hNe⟩ := Finset.card_eq_three.1 e
    have mD : D ∈ N := by rw [hNe]; simp
    have mE : E ∈ N := by rw [hNe]; simp
    have mF : F ∈ N := by rw [hNe]; simp
    have t := tab D mD
    have t' := tab E mE
    have t'' := tab F mF
    rw [hNe, Finset.sum_insert (by simp [hDE, hDF]), Finset.sum_pair hEF] at hsum
    have hO0 : O = ∅ := Finset.card_eq_zero.1 (by omega)
    refine h.three_fives hP (D := D) (E := E) (F := F) ?_ hDE hDF hEF ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    rw [← hNe]
    refine (Finset.filter_true_of_mem fun X hX h1 => ?_).symm
    have : X ∈ O := mO.2 ⟨hX, h1⟩
    rw [hO0] at this
    simp at this

/-- The graph form of the theorem. -/
theorem colourable [Nonempty V] {n : ℕ} (hn31 : n ≤ 31) (hn : (T.biUnion id).card ≤ n) (hs : Small G T n) (h7 : Fixed G T) :
    Colourable G T :=
  (colourable_iff h.plain hP).2 (h.fit hP hn31 hn hs h7)

end Setting

end SharedDegree
