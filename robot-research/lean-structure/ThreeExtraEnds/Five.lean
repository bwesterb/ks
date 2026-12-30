import ThreeExtraEnds.Avoid
import TwoExtraEnds.Inside

/-!
# Parts of five bases

`safe_z`: a boundary ray orthogonal to an inner ray `u` is safe for `u`.  `safe_in`: a colouring of four of the five bases without `u`.
`Config`: two parts of five bases and three single bases as the lists of math-model 041, section 5.
The proofs follow `TwoExtraEnds/Inside.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Classical
open SharedDegree TwoExtraEnds

namespace ThreeExtraEnds.Two
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {h g p q : V}
variable {P : Finset (Finset (Finset V))} {C : Finset (Finset V)}
variable (E : Two G T h g p q) (hs : Strict (baseGraph V) T ∅ P C)
include E

theorem hit_eq {A : Finset V} (hA : A ∈ T) {a u v : V} (hp : a ∉ A) (hu : u ∈ A) (hv : v ∈ A) (h1 : G.Adj a u) (h2 : G.Adj a v) : u = v :=
  hit_le E.square (E.three A hA) (E.clique A hA) hp hu hv h1 h2

include hs

/-- **In a part of five bases a boundary ray `z` orthogonal to `u` is safe for `u`.** -/
theorem safe_z {F : Finset (Finset V)} (hF : F ∈ P) (h5 : F.card = 5) {u z : V} (adj : G.Adj u z) (away : ∀ A ∈ T, u ∈ A → z ∉ A)
    (hz : IsBoundary F z) : Safe u F z := by
  have hT := subD hs hF
  obtain ⟨A₀, hA0, hzA⟩ := hz.1
  refine ⟨hz, A₀, hA0, hzA, ?_⟩
  by_cases hhA : u ∈ A₀
  · exact absurd hzA (away A₀ (hT hA0) hhA)
  obtain ⟨m, hm⟩ := hs.critical F hF A₀ hA0
  have far : ∀ B ∈ F, u ∈ B → ¬(baseGraph V).Adj A₀ B := fun B hB hhB ⟨n, r, r1, r2⟩ => by
    have hrz : r ≠ z := fun e => n (hz.2 _ hA0 _ hB hzA (e ▸ r2))
    have hrh : r ≠ u := fun e => hhA (e ▸ r1)
    exact hrh (E.hit_eq (hT hB) (away B (hT hB) hhB) r2 hhB (E.clique A₀ (hT hA0) _ hzA _ r1 hrz.symm) adj.symm)
  refine ⟨m, fun A hA => ?_⟩
  obtain ⟨h1, ⟨h2, v, h3, h4⟩, h6⟩ := hm A hA
  refine ⟨h1, ⟨h2, v, fun e => ?_, h3, h4⟩, h6⟩
  subst e
  obtain ⟨a1, a2⟩ := Finset.mem_erase.1 hA
  obtain ⟨b1, b2⟩ := Finset.mem_erase.1 h1
  have hR : ((F.erase A₀).erase A).erase (m A) = nb F A₀ := by
    refine (Finset.eq_of_subset_of_card_le (fun B hB => ?_) ?_).symm
    · obtain ⟨c1, c2⟩ := mem_nb.1 hB
      simp only [Finset.mem_erase]
      exact ⟨fun e => far _ b2 h4 (e ▸ c2), fun e => far _ a2 h3 (e ▸ c2), c2.1.symm, c1⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h2.symm, h1⟩), Finset.card_erase_of_mem hA, Finset.card_erase_of_mem hA0, h5]
      exact Setting.two_le_nb (hs.critical F hF) (by omega) hA0
  obtain ⟨B, hB⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) (Setting.two_le_nb (hs.critical F hF) (by omega) hA0))
  have hB' := hB
  rw [← hR] at hB'
  simp only [Finset.mem_erase] at hB'
  obtain ⟨c1, c2, c3, c4⟩ := hB'
  obtain ⟨d1, d2, d3⟩ := hm B (Finset.mem_erase.2 ⟨c3, c4⟩)
  have hmB : m B ∈ nb F A₀ := by
    rw [← hR]
    simp only [Finset.mem_erase]
    exact ⟨fun e => c2 (by rw [← d3, e, h6]), fun e => c1 (by rw [← d3, e]), Finset.mem_erase.1 d1⟩
  exact E.setting.no_triangle (hT hA0) (hT c4) (hT (mem_nb.1 hmB).1) (mem_nb.1 hB).2 d2 (mem_nb.1 hmB).2.symm

/-- A colouring without `u` of four of five bases gives a safe ray, if the fifth base is not safe. -/
theorem safe_in {F : Finset (Finset V)} (hF : F ∈ P) (h5 : F.card = 5) {u : V} (hh : Inside u F) {U : Finset V}
    (hU : ¬Matchable (Use (· ≠ u)) (F.erase U)) {c : Set V} (hc : Ind G c)
    (hhc : u ∉ c) (hm : ∀ A ∈ F.erase U, ∃ v ∈ A, v ∈ c) : ∃ v ∈ c, Safe u F v := by
  have hT := subD hs hF
  set M₀ := F.filter fun A => ∃ v B, v ∈ A ∧ v ∈ c ∧ B ∈ F ∧ B ≠ A ∧ v ∈ B with hM0
  have ex : ∀ A, ∃ v B, A ∈ M₀ → v ∈ A ∧ v ∈ c ∧ B ∈ F ∧ B ≠ A ∧ v ∈ B := fun A => by
    by_cases e : A ∈ M₀
    · obtain ⟨v, B, h1⟩ := (Finset.mem_filter.1 e).2; exact ⟨v, B, fun _ => h1⟩
    · exact ⟨u, A, fun h1 => absurd h1 e⟩
  choose v m hvm using ex
  have MF : ∀ {A}, A ∈ M₀ → A ∈ F := fun hA => (Finset.mem_filter.1 hA).1
  have hmat : Matchable (Use (· ≠ u)) M₀ := ⟨m, fun A hA => by
    obtain ⟨h1, h2, h3, h4, h6⟩ := hvm A hA
    have hvh : v A ≠ u := fun e => hhc (e ▸ h2)
    have hm : m A ∈ M₀ := Finset.mem_filter.2 ⟨h3, v A, A, h6, h2, MF hA, h4.symm, h1⟩
    refine ⟨hm, ⟨h4.symm, v A, hvh, h1, h6⟩, ?_⟩
    obtain ⟨g1, g2, g3, g4, g5⟩ := hvm _ hm
    have e : v (m A) = v A := by
      by_contra n; exact hc _ g2 _ h2 (E.clique _ (hT h3) _ g1 _ h6 n)
    rw [e] at g5
    rcases E.two _ (hT g3) _ (hT h3) _ (hT (MF hA)) _ g5 h6 h1 with e1 | e1 | e1
    · exact absurd e1 g4
    · exact e1
    · exact absurd e1 h4⟩
  obtain ⟨M, h1, h2, h3, h4⟩ := OneException.exists_max_superset (fun A hA => MF hA) hmat
  obtain ⟨A₁, hA1, -, -, -, k1, -⟩ := id hh
  have h6 := h4 _ (Finset.erase_subset _ _) (E.safe_end hs hF hA1 k1)
  rw [Finset.card_erase_of_mem hA1, h5] at h6
  have h7 := even_of_matchable h3
  have h8 := Finset.card_le_card h2
  have h9 : M.card = 4 := by obtain ⟨k, hk⟩ := h7; omega
  have h10 := Finset.card_sdiff_add_card_eq_card h2
  obtain ⟨A, hA⟩ := Finset.card_eq_one.1 (by omega : (F \ M).card = 1)
  have hAM : A ∈ F \ M := by rw [hA]; simp
  obtain ⟨a1, a2⟩ := Finset.mem_sdiff.1 hAM
  have eM : M = F.erase A := Finset.eq_of_subset_of_card_le (fun B hB => Finset.mem_erase.2 ⟨fun e => a2 (e ▸ hB), h2 hB⟩)
    (by rw [Finset.card_erase_of_mem a1, h5, h9])
  have hAU : A ≠ U := fun e => hU (e ▸ eM ▸ h3)
  obtain ⟨w, hw, hwc⟩ := hm A (Finset.mem_erase.2 ⟨hAU, a1⟩)
  have only : ∀ B ∈ F, w ∈ B → B = A := fun B hB hpB => by
    by_contra n
    exact a2 (h1 (Finset.mem_filter.2 ⟨a1, w, B, hw, hwc, hB, n, hpB⟩))
  exact ⟨w, hwc, ⟨⟨A, a1, hw⟩, fun B hB B' hB' b b' => (only B hB b).trans (only B' hB' b').symm⟩, A, a1, hw, eM ▸ h3⟩

/-- In a part of five bases every base has one boundary ray. -/
theorem one_each {F : Finset (Finset V)} (hF : F ∈ P) (hF5 : F.card = 5 ∧ (bd F).card = 5) : ∀ A ∈ F, ∃ v ∈ A, IsBoundary F v := fun A hA => by
  by_contra! hcon
  have h1 := Setting.sum_bd (D := F)
  rw [← Finset.sum_erase_add F _ hA, Finset.filter_eq_empty_iff.2 fun v hv => hcon v hv, Finset.card_empty] at h1
  have h2 := Finset.sum_le_card_nsmul (F.erase A) (fun A => (A.filter (IsBoundary F)).card) 1 fun B hB =>
    bd_le_one E.setting (subD hs hF) (hs.critical F hF) (by omega) (Finset.mem_of_mem_erase hB)
  rw [Finset.card_erase_of_mem hA, smul_eq_mul] at h2
  omega

/-- The boundary ray at a base through `u` hits no ray of the single base that contains the extra neighbour `z` of `u`. -/
theorem far {F : Finset (Finset V)} (hF : F ∈ P) {u z : V} (hu : Inside u F) (adj : G.Adj u z) (away : ∀ A ∈ T, u ∈ A → z ∉ A)
    {B : Finset V} (hB : B ∈ T) (hzB : z ∈ B) {A : Finset V} (hA : A ∈ F) (huA : u ∈ A) {v : V} (hv : v ∈ A) (hb : IsBoundary F v) :
    ∀ a ∈ B, ¬G.Adj v a := fun a ha e => by
  have hT := subD hs hF
  obtain ⟨A₁, hA1, A₂, hA2, n, k1, k2⟩ := id hu
  have hph : v ≠ u := fun e => n (hb.2 _ hA1 _ hA2 (e ▸ k1) (e ▸ k2))
  have hzA := away A (hT hA) huA
  have e' := E.clique A (hT hA) v hv u huA hph
  by_cases haz : a = z
  · subst haz
    exact hph (E.hit_eq (hT hA) hzA hv huA e.symm adj.symm)
  · rcases E.square v a z u e (E.clique _ hB a ha z hzB haz) adj.symm e'.symm with g | g
    · exact hzA (g ▸ hv)
    · exact away _ hB (g ▸ ha) hzB

/-- **Two parts of five and three single bases, as lists.** -/
theorem config {F J : Finset (Finset V)} (hF : F ∈ P) (hJ : J ∈ P) (hFJ : F ≠ J) (hF5 : F.card = 5 ∧ (bd F).card = 5)
    (hJ5 : J.card = 5 ∧ (bd J).card = 5) (hO : ∀ D ∈ P, D ≠ F → D ≠ J → D.card = 1) (h3 : ((P.erase F).erase J).card = 3) :
    ∃ (X : Fin 3 → Finset (Finset V)) (B : Fin 3 → Finset V), Function.Injective X ∧ (∀ i, X i ∈ P ∧ X i ≠ F ∧ X i ≠ J ∧ X i = {B i} ∧ B i ∈ T) ∧
      (∀ i, ∀ v ∈ B i, IsBoundary (X i) v) ∧ (∀ D ∈ P, D = F ∨ D = J ∨ ∃ i, D = X i) ∧ FiveFive.Config G (bd F) (bd J) B := by
  obtain ⟨X₀, X₁, X₂, n01, n02, n12, hX⟩ := Finset.card_eq_three.1 h3
  let X : Fin 3 → Finset (Finset V) := ![X₀, X₁, X₂]
  have hXi : Function.Injective X := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp [X, n01, n02, n12, n01.symm, n02.symm, n12.symm] at e ⊢
  have hXm : ∀ i, X i ≠ J ∧ X i ≠ F ∧ X i ∈ P := fun i => by
    have : X i ∈ (P.erase F).erase J := by rw [hX]; fin_cases i <;> simp [X]
    simpa only [Finset.mem_erase] using this
  have hXs : ∀ Y ∈ P, Y ≠ F → Y ≠ J → ∃ i, Y = X i := fun Y hY h1 h2 => by
    have : Y ∈ (P.erase F).erase J := by simp only [Finset.mem_erase]; exact ⟨h2, h1, hY⟩
    rw [hX] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e | e
    · exact ⟨0, e⟩
    · exact ⟨1, e⟩
    · exact ⟨2, e⟩
  choose B hXB hB hB3 hbB using fun i => E.single hs (hXm i).2.2 (hO _ (hXm i).2.2 (hXm i).2.1 (hXm i).1)
  have hBX : ∀ i, B i ∈ X i := fun i => by rw [hXB i]; simp
  have hits : ∀ D ∈ P, ∀ D' ∈ P, D ≠ D' → D'.card = 5 → ∀ v, IsBoundary D v → ((bd D').filter fun u => G.Adj v u).card ≤ 2 :=
    fun D hD D' hD' n h5 v hv => by have := E.hits hs hD hD' n (by omega) hv; omega
  refine ⟨X, B, hXi, fun i => ⟨(hXm i).2.2, (hXm i).2.1, (hXm i).1, hXB i, hB i⟩, hbB, fun D hD => ?_,
    { square := E.square
      cardX := hF5.2
      cardY := hJ5.2
      cardB := hB3
      clique := fun i => E.clique _ (hB i)
      XY := fun v hv hv' => E.bd_out hs hF hJ hFJ (mem_bd.1 hv) (mem_biU.2 (mem_bd.1 hv').1)
      XB := fun v hv i hv' => E.bd_out hs hF (hXm i).2.2 (hXm i).2.1.symm (mem_bd.1 hv) (mem_biU.2 ⟨B i, hBX i, hv'⟩)
      YB := fun v hv i hv' => E.bd_out hs hJ (hXm i).2.2 (hXm i).1.symm (mem_bd.1 hv) (mem_biU.2 ⟨B i, hBX i, hv'⟩)
      BB := fun i j hij v hv hv' => hij (hXi (E.disj hs (hXm i).2.2 (hXm j).2.2 (hBX i) (hBX j) hv hv'))
      hitX := by
        rintro w (hw | ⟨i, hw⟩)
        · exact hits J hJ F hF hFJ.symm hF5.1 w (mem_bd.1 hw)
        · exact hits _ (hXm i).2.2 F hF (hXm i).2.1 hF5.1 w (hbB i w hw)
      hitY := by
        rintro w (hw | ⟨i, hw⟩)
        · exact hits F hF J hJ hFJ hJ5.1 w (mem_bd.1 hw)
        · exact hits _ (hXm i).2.2 J hJ (hXm i).1 hJ5.1 w (hbB i w hw) }⟩
  by_cases e : D = F
  · exact Or.inl e
  by_cases e' : D = J
  · exact Or.inr (Or.inl e')
  · exact Or.inr (Or.inr (hXs D hD e e'))

omit E hs in
/-- A solved choice as one set of rays. -/
theorem of_solved {B : Fin 3 → Finset V} {u v : V} (huv : ¬G.Adj u v) (hsol : FiveFive.Solved G (FiveFive.left G B u v)) :
    ∃ c : Set V, Ind G c ∧ u ∈ c ∧ v ∈ c ∧ (∀ w ∈ c, w = u ∨ w = v ∨ ∃ i, w ∈ B i) ∧ ∀ i, ∃ a ∈ B i, a ∈ c := by
  obtain ⟨i, a, ha, b, hb, d, hd, hab, hbd, hda⟩ := hsol
  obtain ⟨ha, hpa, hqa⟩ := Finset.mem_filter.1 ha
  obtain ⟨hb, hpb, hqb⟩ := Finset.mem_filter.1 hb
  obtain ⟨hd, hpd, hqd⟩ := Finset.mem_filter.1 hd
  refine ⟨{u, v, a, b, d}, ?_, by simp, by simp, ?_, fun j => ?_⟩
  · rintro u (rfl | rfl | rfl | rfl | rfl) v (rfl | rfl | rfl | rfl | rfl) huv <;>
      first | exact huv.ne rfl | exact absurd huv ‹_› | exact absurd huv.symm ‹_›
  · rintro w (rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨_, ha⟩)
    · exact Or.inr (Or.inr ⟨_, hb⟩)
    · exact Or.inr (Or.inr ⟨_, hd⟩)
  · have : j = i ∨ j = i + 1 ∨ j = i + 2 := cover3 i j
    rcases this with rfl | rfl | rfl
    · exact ⟨a, ha, by simp⟩
    · exact ⟨b, hb, by simp⟩
    · exact ⟨d, hd, by simp⟩

end ThreeExtraEnds.Two
