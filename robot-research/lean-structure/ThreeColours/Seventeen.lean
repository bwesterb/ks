import ThreeColours.Marks
import ThreeColours.Shapes
import ThreeColours.Data17b

/-! 073b, the cuts, the poles alone, the colourings of the text. -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares
open SevenAndThree (RealRays NoSquare)

namespace ThreeColours

/-! ### Kernel checks -/

set_option maxRecDepth 100000 in
theorem sixWords_ok : ∀ k, WordsOk 17 (sixMask k) (sixWords k) 2 5 ∧ (k ≠ 2 → WordsOk 17 (sixMask k) (sixWords k) 3 8) := by decide +kernel

set_option maxRecDepth 100000 in
theorem specialCols_ok : ∀ m ∈ specialCols, okCol 17 (sixMask 2) m = true := by decide +kernel

/-- The marks as a list. -/
def badList : List ℕ := [0, 13, 14, 15, 16]

set_option maxRecDepth 100000 in
theorem special_marks : marksOk 17 badList.reverse 5 0 specialCols [] [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem special_two : allCol 17 (sixMask 2) (fun m => decide (2 ≤ badList.countP fun v => m.testBit v)) 17 0 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem pole_adj : ∀ i j, (i ≠ j ∧ dotZ (poles i) (poles j) = 0) ↔ (i ≠ j ∧ adjb poleMask i j = true) := by decide +kernel

set_option maxRecDepth 100000 in
theorem pole_stuck : stuck poleMask 13 0 0 0 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem pole_bodies : allCol 13 poleMask (fun m => decide (([4, 6, 10, 12] : List ℕ).countP (fun v => m.testBit v) ≤ 1)) 13 0 0 = true := by decide +kernel

/-- The masks of the choice `a`. -/
def maskOf (a : Fin 4 → Fin 3) : List ℕ := choiceMask.getD (27 * (a 0).val + 9 * (a 1).val + 3 * (a 2).val + (a 3).val) []

/-- The colouring of the text as a mask. -/
def textOf (a : Fin 4 → Fin 3) (s t : Bool) : ℕ := (textMask.getD (27 * (a 0).val + 9 * (a 1).val + 3 * (a 2).val + (a 3).val) []).getD (2 * s.toNat + t.toNat) 0

set_option maxRecDepth 100000 in
theorem choice_adj : ∀ a i j, (i ≠ j ∧ dotZ (rays a i) (rays a j) = 0) ↔ (i ≠ j ∧ adjb (maskOf a) i j = true) := by decide +kernel

set_option maxRecDepth 100000 in
theorem text_ok : ∀ a s t, okCol 17 (maskOf a) (textOf a s t) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem text_eq : ∀ a s t, textColouring a s t = setOf 17 (textOf a s t) := by decide +kernel

/-! ### 073, the poles and the colourings of the text -/

theorem pole_graph : (orthGraph fun k => rv (poles k)) = maskGraph 13 poleMask := by
  ext i j; exact orthZ.trans (pole_adj i j)

theorem polesFail : PolesFail := by
  unfold PolesFail
  rw [pole_graph]
  refine ⟨not_colorable pole_stuck, fun c hc => ?_⟩
  obtain ⟨m, hm, rfl⟩ := all_colourings pole_bodies hc
  have h4 := of_decide_eq_true hm
  intro i j hi hj
  rw [mem_setOf] at hi hj
  by_contra hij
  have k : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases k i with rfl | rfl | rfl | rfl <;> rcases k j with rfl | rfl | rfl | rfl <;> first | exact hij rfl | (simp [body] at hi hj; simp [List.countP_cons, hi, hj] at h4; done) | (simp [body] at hi hj; simp [List.countP_cons, hi, hj] at h4; omega)

theorem textColourings : TextColourings := by
  intro a s t
  have : orthGraph (shape a) = maskGraph 17 (maskOf a) := by ext i j; exact shape_adj.trans (choice_adj a i j)
  rw [this, text_eq]
  exact okCol_iff.1 (text_ok a s t)

/-! ### At most seventeen rays -/

section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The rays in bases have a proper three-colouring, or they are seventeen and one of the six shapes. -/
theorem inBase_cases (h16 : Search16) (h17 : Search17) {x : V → E} (hx : RealRays x) [DecidableRel (orthGraph x).Adj] (hc : (inBase (orthGraph x)).card ≤ 17) :
    Spread (orthGraph x) (1 / 3) ∨ ∃ (k : Fin 6) (f : Fin 17 → V) (U : E ≃ₗᵢ[ℝ] E), Function.Injective f ∧ (∀ i, f i ∈ inBase (orthGraph x)) ∧ ∀ i, ∃ r : ℝ, x (f i) = r • U (shape (six k) i) := by
  set S := inBase (orthGraph x)
  have hS : RealRays (part x S) := realRays_comp hx Subtype.val_injective
  have cov := covered_inBase x
  by_cases h3 : (orthGraph (part x S)).Colorable 3
  · exact .inl (spread_inBase (spread_third h3) (by norm_num))
  · right
    have h16' : ¬S.card ≤ 16 := fun h => h3 (threeColours16 h16 _ _ hS cov (by rwa [Fintype.card_coe]))
    obtain ⟨k, e, U, hU⟩ := isShape_of h17 hS (by rw [Fintype.card_coe]; omega) cov h3
    exact ⟨k, fun i => e i, U, Subtype.val_injective.comp e.injective, fun i => (e i).2, hU⟩

theorem classify (h16 : Search16) (h17 : Search17) {x : V → E} (hx : RealRays x) (hV : Fintype.card V ≤ 17) : Spread (orthGraph x) (1 / 3) ∨ IsShape x := by
  classical
  rcases inBase_cases h16 h17 hx ((Finset.card_le_univ _).trans hV) with h | ⟨k, f, U, hf, _, hU⟩
  · exact .inl h
  · have := Fintype.card_le_of_injective f hf
    rw [Fintype.card_fin] at this
    exact .inr ⟨k, isCopy_of (by omega) hf hU⟩

theorem shape_spread {x : V → E} (hx : RealRays x) {k : Fin 6} (h : IsCopy x (shape (six k))) : Spread (orthGraph x) (2 / 5) ∧ (k ≠ 2 → Spread (orthGraph x) (3 / 8)) := by
  obtain ⟨e⟩ := h.iso hx.1
  rw [six_graph] at e
  exact ⟨by simpa using ((sixWords_ok k).1.spread (by norm_num)).iso (by positivity) e, fun hk => by simpa using (((sixWords_ok k).2 hk).spread (by norm_num)).iso (by positivity) e⟩

end

theorem twoFifths17 (h16 : Search16) (h17 : Search17) : TwoFifths 17 := by
  intro V _ _ x hx hV
  rcases classify h16 h17 hx hV with h | ⟨k, h⟩
  · exact SpreadP.mono h (by norm_num)
  · exact (shape_spread hx h).1

theorem threeEighths (h16 : Search16) (h17 : Search17) : ThreeEighths := by
  intro V _ _ x hx hV hs
  rcases classify h16 h17 hx hV with h | ⟨k, h⟩
  · exact SpreadP.mono h (by norm_num)
  · exact (shape_spread hx h).2 (by rintro rfl; exact hs h)

theorem weights_of {n : ℕ} (h : TwoFifths n) : Weights n := fun V _ _ x hx hV _ hw => SpreadP.weight (h V x hx hV) hw

/-! ### Five marks -/

theorem badMarks_val : badMarks.map Fin.val = (badList : Multiset ℕ) := by decide

theorem special_graph : orthGraph special = maskGraph 17 (sixMask 2) := six_graph 2

theorem special_blocks {c : Finset (Fin 17)} (hc : IsColouring (orthGraph special) c) : 2 ≤ badMarks.countP (· ∈ c) := by
  rw [special_graph] at hc
  exact two_marks special_two hc badMarks_val

/-- In the exception every KS colouring selects two marks. -/
theorem exception_blocks {V : Type} [DecidableEq V] {x : V → E} (hx : RealRays x) {m : Multiset V} (h : Exception x m) {c : Finset V} (hc : IsColouring (orthGraph x) c) : 2 ≤ m.countP (· ∈ c) := by
  obtain ⟨f, U, hf, hU, rfl⟩ := h
  have k : ∀ i j, (orthGraph special).Adj i j → (orthGraph x).Adj (f i) (f j) := fun i j h => by
    obtain ⟨r, hr⟩ := hU i
    obtain ⟨s, hs⟩ := hU j
    exact ⟨hf.ne h.1, (orth_smul hr hs (hx.1 _) (hx.1 _)).2 h.2⟩
  have hc' : IsColouring (orthGraph special) (Finset.univ.filter fun i => f i ∈ c) := by
    refine ⟨fun v hv w hw h => ?_, fun t ht => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv hw
      exact hc.apart _ hv _ hw (k _ _ h)
    · obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
      obtain ⟨v, hv, h⟩ := hc.meets _ (SimpleGraph.is3Clique_iff.2 ⟨_, _, _, k _ _ hab, k _ _ had, k _ _ hbd, rfl⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨a, by simp, by simpa using h⟩
      · exact ⟨b, by simp, by simpa using h⟩
      · exact ⟨d, by simp, by simpa using h⟩
  have := special_blocks hc'
  rw [Multiset.countP_map]
  rw [Multiset.countP_eq_card_filter] at this
  simpa using this

theorem sharp : Sharp := by
  rintro q ⟨μ, h1, h2, h3, h4⟩
  have e : ∀ c : Finset (Fin 17), badMarks.countP (· ∈ c) = ∑ v ∈ ({0, 13, 14, 15, 16} : Finset (Fin 17)), if v ∈ c then 1 else 0 := fun c => by
    rw [show badMarks = 0 ::ₘ 13 ::ₘ 14 ::ₘ 15 ::ₘ 16 ::ₘ 0 from rfl]
    simp only [Multiset.countP_cons, Multiset.countP_zero]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have h5 : (2 : ℝ) ≤ ∑ c, μ c * (badMarks.countP (· ∈ c) : ℝ) := by
    calc (2 : ℝ) = ∑ c, μ c * 2 := by rw [← Finset.sum_mul, h3, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun c _ => by
        by_cases h0 : μ c = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left (by exact_mod_cast special_blocks (h2 c h0)) (h1 c)
  have h6 : ∑ c, μ c * (badMarks.countP (· ∈ c) : ℝ) = ∑ v ∈ ({0, 13, 14, 15, 16} : Finset (Fin 17)), ∑ c, if v ∈ c then μ c else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [e, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
  have h7 : ∑ v ∈ ({0, 13, 14, 15, 16} : Finset (Fin 17)), ∑ c, (if v ∈ c then μ c else 0) ≤ 5 * q := by
    refine (Finset.sum_le_card_nsmul _ _ q fun v _ => h4 v).trans (le_of_eq ?_)
    rw [show ({0, 13, 14, 15, 16} : Finset (Fin 17)).card = 5 by decide, nsmul_eq_mul]; norm_num
  linarith

theorem special_five (m : Multiset (Fin 17)) (hm : m.card = 5) : (∃ c, IsColouring (orthGraph special) c ∧ m.countP (· ∈ c) ≤ 1) ∨ m = badMarks := by
  rw [special_graph]
  refine (five_marks specialCols_ok special_marks m hm).imp_right fun h => ?_
  rw [← badMarks_val] at h
  exact Multiset.map_injective Fin.val_injective h

theorem copy_special_marks {V : Type} [Fintype V] [DecidableEq V] {x : V → E} (hx : RealRays x) (h : IsCopy x special) (m : Multiset V) (hm : m.card = 5) :
    (∃ c, IsColouring (orthGraph x) c ∧ m.countP (· ∈ c) ≤ 1) ∨ Exception x m := by
  obtain ⟨e, U, hU⟩ := h
  rcases special_five (m.map e.symm) (by rw [Multiset.card_map, hm]) with ⟨c, hc, h⟩ | h
  · refine .inl ⟨_, hc.iso (⟨e, fun {i j} => by
      obtain ⟨r, hr⟩ := hU i
      obtain ⟨s, hs⟩ := hU j
      exact and_congr e.injective.ne_iff (orth_smul hr hs (hx.1 _) (hx.1 _))⟩ : orthGraph special ≃g orthGraph x), ?_⟩
    refine le_trans (le_of_eq ?_) h
    rw [Multiset.countP_map, Multiset.countP_eq_card_filter]
    congr 1
    refine Multiset.filter_congr fun v _ => ?_
    simp only [Finset.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro h; exact ⟨_, h, by simp⟩
  · refine .inr ⟨e, U, e.injective, hU, ?_⟩
    rw [← h, Multiset.map_map]; simp

theorem fiveMarks17 (h16 : Search16) (h17 : Search17) : FiveMarks 17 := by
  intro V _ _ x hx hV m hm
  constructor
  · rintro ⟨c, hc, h⟩ he
    have := exception_blocks hx he hc
    omega
  · intro he
    rcases classify h16 h17 hx hV with h | ⟨k, h⟩
    · exact SpreadP.marks h m hm (by norm_num)
    · by_cases hk : k = 2
      · subst hk
        exact (copy_special_marks hx h m hm).resolve_right he
      · exact SpreadP.marks ((shape_spread hx h).2 hk) m hm (by norm_num)

/-! ### Cuts -/

theorem real_nat {N : ℕ} {k : ℕ} {t : ℝ} (h : 1 ≤ (N : ℝ) * t) (ht : ((k : ℝ) - 1) * t < 1) (t0 : 0 < t) : k ≤ N := by
  by_contra hn
  have : (N : ℝ) + 1 ≤ k := by exact_mod_cast Nat.lt_of_not_le hn
  have := mul_le_mul_of_nonneg_right (by linarith : (N : ℝ) ≤ k - 1) t0.le
  linarith

theorem nineCrossings (h16 : Search16) (h17 : Search17) : NineCrossings := by
  intro V _ _ x S hx hn hS h1 h2 n1 n2
  have a := (classify h16 h17 (realRays_comp hx Subtype.val_injective : RealRays (part x S)) (by rwa [Fintype.card_coe])).resolve_right n1
  have b := (classify h16 h17 (realRays_comp hx Subtype.val_injective : RealRays (part x Sᶜ)) (by rwa [Fintype.card_coe])).resolve_right n2
  exact real_nat (cut_bound hn hS (by norm_num) (by norm_num) a b) (by norm_num) (by norm_num)

/-- At most 16 rays, coverage optional. -/
theorem spread16 (h16 : Search16) {V : Type} [Fintype V] [DecidableEq V] {x : V → E} (hx : RealRays x) (hV : Fintype.card V ≤ 16) : Spread (orthGraph x) (1 / 3) := by
  classical
  exact spread_inBase (spread_third (threeColours16 h16 _ _ (realRays_comp hx Subtype.val_injective) (covered_inBase x) (by rw [Fintype.card_coe]; exact (Finset.card_le_univ _).trans hV))) (by norm_num)

theorem nineCrossings16 (h16 : Search16) : NineCrossings16 := by
  intro V _ _ x S hx hn hS h1 h2
  exact real_nat (cut_bound hn hS (by norm_num) (by norm_num) (spread16 h16 (realRays_comp hx Subtype.val_injective) (by rwa [Fintype.card_coe]))
    (spread16 h16 (realRays_comp hx Subtype.val_injective) (by rwa [Fintype.card_coe]))) (by norm_num) (by norm_num)

theorem eightCrossings (h16 : Search16) (h17 : Search17) : EightCrossings := by
  intro V _ _ x S hx hn hS h1 h2
  have b := spread16 h16 (realRays_comp hx Subtype.val_injective : RealRays (part x Sᶜ)) (by rwa [Fintype.card_coe])
  refine ⟨real_nat (cut_bound hn hS (by norm_num) (by norm_num) (twoFifths17 h16 h17 _ _ (realRays_comp hx Subtype.val_injective : RealRays (part x S)) (by rwa [Fintype.card_coe])) b) (by norm_num) (by norm_num),
    fun h => real_nat (cut_bound hn hS (by norm_num) (by norm_num) (spread_third h) b) (by norm_num) (by norm_num)⟩

end ThreeColours
