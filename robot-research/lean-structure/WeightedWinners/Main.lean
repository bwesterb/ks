import WeightedWinners.Final

/-! # The statements of `Statement.lean` -/

open MeasureTheory
open Classical TriangleRules

namespace WeightedWinners

open EndPrices
open ThreeLoose (numExtra Pieces)

theorem selectionTheorem : SelectionTheorem := by
  intro V _ G T x ω hω hx hG hc h1
  refine ⟨?_, shares_ge_one_w hω hx hG hc h1⟩
  have s := selection_ae_w hω hx hG (fun t ht => ⟨Finset.card_pos.1 (by rw [(hc t ht).card_eq]; norm_num),
    (hc t ht).isClique⟩) h1
  exact TakeOver.dir_ac.ae_le s

theorem angularTheorem : AngularTheorem := by
  intro a b c h
  refine ⟨fun Φ Θ => share_centre h Φ Θ, fun θ => ?_, fun φ Θ hl hu => ⟨share_pair_mixed h φ Θ hl hu, share_pair_one h φ Θ hl hu⟩⟩
  have := sh_one h single_high (Real.cos_sq_add_sin_sq θ)
  refine (measureReal_mono (fun p hp => ?_) (measure_ne_top _ _)).trans (this.trans ?_)
  · obtain ⟨⟨_, h1, h2⟩, _, h3⟩ := hp
    simp only [Mates.at', Real.cos_zero, Real.sin_zero, zero_add, Real.cos_pi_div_two, Real.sin_pi_div_two, one_smul,
      zero_smul, add_zero] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · have := sq_nonneg (1 - 2 * Real.cos θ ^ 2)
    gcongr
    linarith

theorem thirtyThreeGraph : ThirtyThreeGraph := by
  intro V _ G x S
  obtain ⟨h1, h2⟩ := S.thirtyThree
  refine ⟨h1, fun h => ?_⟩
  obtain ⟨-, h3⟩ := h2 h
  have c4 : (Finset.univ.filter (IsShared G)).card = 4 := S.card_shared
  rcases h3 with h3 | ⟨a, b, c⟩
  · left
    intro v hv
    rw [nS_card] at h3
    have := Finset.eq_of_subset_of_card_le (s := Finset.univ.filter fun v => IsShared G v ∧ Prot G v)
      (t := Finset.univ.filter (IsShared G)) (fun u hu => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu.1) (by omega)
    have hv : v ∈ Finset.univ.filter (IsShared G) := by simp [hv]
    rw [← this] at hv
    exact (Finset.mem_filter.1 hv).2.2.2.1
  · right
    rw [nS_card] at a b c
    obtain ⟨u, hu⟩ := Finset.card_pos.1 (by rw [b]; norm_num)
    obtain ⟨-, su, m3, pu⟩ := Finset.mem_filter.1 hu
    obtain ⟨v, sv, huv, mv, -⟩ := S.three_unprotected su m3 pu
    -- the four shared rays
    set P := Finset.univ.filter fun v => IsShared G v ∧ Prot G v
    set Q := Finset.univ.filter fun v => IsShared G v ∧ mm G v = 3 ∧ ¬Prot G v
    set R := Finset.univ.filter fun v => IsShared G v ∧ mm G v = 2
    have d1 : Disjoint P Q := Finset.disjoint_left.2 fun z h1 h2 =>
      (Finset.mem_filter.1 h2).2.2.2 (Finset.mem_filter.1 h1).2.2
    have d2 : Disjoint (P ∪ Q) R := Finset.disjoint_left.2 fun z h1 h2 => by
      have e := (Finset.mem_filter.1 h2).2.2
      rcases Finset.mem_union.1 h1 with h1 | h1
      · have := (Finset.mem_filter.1 h1).2.2.2.1; omega
      · have := (Finset.mem_filter.1 h1).2.2.1; omega
    have e : (P ∪ Q) ∪ R = Finset.univ.filter (IsShared G) := by
      refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
      · simp only [P, Q, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; tauto
      · rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1]; omega
    have sp : ∀ w, IsShared G w → mm G w = 3 ∨ w ∈ R := fun w hw => by
      have hw : w ∈ (P ∪ Q) ∪ R := by rw [e]; simp [hw]
      rcases Finset.mem_union.1 hw with h | h
      · left
        rcases Finset.mem_union.1 h with h | h
        · exact (Finset.mem_filter.1 h).2.2.2.1
        · exact (Finset.mem_filter.1 h).2.2.1
      · exact Or.inr h
    have hR : v ∈ R := (sp v sv).resolve_left (by omega)
    refine ⟨v, u, sv, su, huv.1.symm, (Finset.mem_filter.1 hR).2.2, fun w hw hne => (sp w hw).resolve_right fun h => ?_⟩
    exact hne (Finset.card_le_one.1 c.le w h v hR)

section
variable {V : Type} [Fintype V] {x : V → E}

/-- The systems of the text. -/
theorem sys_of_pieces (h : IsKS x) {L : Fin 3 → Fin 3 → V} {W : Fin 4 → Fin 5 → V} (hP : Pieces x L W) :
    Sys (orthGraph x) x := by
  obtain ⟨h1, h2, h3, h4, -⟩ := pieces_facts h hP
  exact ⟨h.embedding, h.uncol, h1, h2, by rw [h3], h4, le_rfl⟩

end

theorem thirtyThree : ThirtyThree := fun x h _ _ hP => thirtyThreeGraph _ x (sys_of_pieces h hP)

theorem thirtyFourGraph : ThirtyFourGraph := fun _ _ S => S.thirtyFour

theorem thirtyFour : ThirtyFour := fun x h _ _ hP => thirtyFourGraph _ x (sys_of_pieces h hP)

theorem thirtyFourSmallest : ThirtyFourSmallest := by
  intro V _ x h hn hT hl
  obtain ⟨b, L, W, hP, hb⟩ := ThreeLoose.pieces_of_count h hl (by omega)
  obtain rfl : b = 4 := by omega
  exact thirtyFour x h.ks L W hP

theorem fiveBowTies : FiveBowTies := fun _ h hn hT hf h1 =>
  Bows.five (s := 5) ⟨h.embedding, h.uncol, hf, h1, by rw [hn], hT, by norm_num⟩ rfl

end WeightedWinners
