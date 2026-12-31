import ThreeColours.Four
import ThreeColours.Embed

/-! Eighteen rays: the 77 rows, distributions, five marks, coordinates. -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares
open SevenAndThree (RealRays NoSquare)

namespace ThreeColours

/-! ### Kernel checks -/

/-- `σ` places the thirteen poles in the graph `g`; the pair `(0,1,-1)`, `(0,1,1)` need not be joined. -/
def PlacesPoles (g : List ℕ) (σ : List ℕ) : Prop :=
  (∀ i j : Fin 13, i ≠ j → σ.getD i 0 ≠ σ.getD j 0) ∧ (∀ i : Fin 13, σ.getD i 0 < 18) ∧
    ∀ i j : Fin 13, (i, j) ≠ (1, 3) → (i, j) ≠ (3, 1) → i ≠ j → dotZ (poles i) (poles j) = 0 → adjb g (σ.getD i 0) (σ.getD j 0) = true

instance (g : List ℕ) (σ : List ℕ) : Decidable (PlacesPoles g σ) := by unfold PlacesPoles; infer_instance

set_option maxRecDepth 100000 in
theorem rows_index : ∀ g ∈ rows18, ∃ h : Fin 77, g = row h := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows_kinds : ∀ h : Fin 77, (h : ℕ) ∈ kept ∨ h = 72 ∨ PlacesPoles (row h) (missing18.getD h []) ∧ adjb (row h) ((missing18.getD h []).getD 1 0) ((missing18.getD h []).getD 3 0) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem kept_fail : ∀ h ∈ kept, okCover 18 (row h) = true ∧ stuck (row h) 18 0 0 0 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kept_words : ∀ h ∈ kept, WordsOk 18 (row h) (words18.getD h []) 2 5 ∧ (h ≠ 2 → h ≠ 32 → ∃ q ∈ [(3, 8), (5, 13), (4, 11), (6, 17)], WordsOk 18 (row h) (words18.getD h []) q.1 q.2) := by decide +kernel

/-- The marks in the rows 2 and 32. -/
def tightBad (h : ℕ) : List ℕ := if h = 2 then [6, 8, 10, 12, 17] else [1, 10, 13, 15, 17]

set_option maxRecDepth 100000 in
theorem marks2 : marksOk 18 [17, 12, 10, 8, 6] 5 0 [8524, 169089, 150578, 13057, 164044, 103553, 101458, 151732, 133428] [] [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem marks32 : marksOk 18 [17, 15, 13, 10, 1] 5 0 [33554, 155692, 138433, 74913, 170060, 26890, 99380, 68754] [] [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem tight_places : ∀ h ∈ [2, 32], (∀ m ∈ tightCols h, okCol 18 (row h) m = true) ∧ Places 18 (row h) ([0, 0, 1, 1], tight18 h) ∧ badMarks.map (fun i => (tight18 h).getD i 0) = (tightBad h : Multiset ℕ) := by decide +kernel

theorem tight_ok : ∀ h ∈ [2, 32], (∀ m ∈ tightCols h, okCol 18 (row h) m = true) ∧ marksOk 18 (tightBad h).reverse 5 0 (tightCols h) [] [] = true ∧ Places 18 (row h) ([0, 0, 1, 1], tight18 h) ∧
    badMarks.map (fun i => (tight18 h).getD i 0) = (tightBad h : Multiset ℕ) := by
  intro h hh
  obtain ⟨h1, h2, h3⟩ := tight_places h hh
  refine ⟨h1, ?_, h2, h3⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl
  · exact marks2
  · exact marks32

/-! ### The classification -/

theorem PlacesPoles.copy {V : Type} {g σ : List ℕ} (h : PlacesPoles g σ) {x : V → E} (hx : RealRays x) (e : maskGraph 18 g ≃g orthGraph x) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ i : Fin 13, ∃ r : ℝ, x (e ⟨σ.getD i 0, h.2.1 i⟩) = r • U (rv (poles i)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Function.Injective fun i : Fin 13 => e ⟨σ.getD i 0, h2 i⟩ := fun i j hij => by
    by_contra hne
    exact h1 i j hne (Fin.ext_iff.1 (e.injective hij))
  exact missingPair (x ∘ fun i : Fin 13 => e ⟨σ.getD i 0, h2 i⟩) (realRays_comp hx hf) fun i j h h' ha => by
    obtain ⟨hne, hd⟩ := orthZ.1 ha
    exact (e.map_rel_iff'.2 (mkAdj (h2 i) (h2 j) (h1 i j hne) (h3 i j h h' hne hd))).2

theorem no_missing {V : Type} {g σ : List ℕ} (h : PlacesPoles g σ) (hn : adjb g (σ.getD 1 0) (σ.getD 3 0) = false) {x : V → E} (hx : RealRays x) (e : maskGraph 18 g ≃g orthGraph x) : False := by
  obtain ⟨U, hU⟩ := h.copy hx e
  obtain ⟨r, hr⟩ := hU 1
  obtain ⟨s, hs⟩ := hU 3
  have k : ⟪rv (poles 1), rv (poles 3)⟫_ℝ = 0 := by rw [inner_rv]; simp [poles]
  have hne := h.1 1 3 (by decide)
  have := e.map_rel_iff'.1 ⟨e.injective.ne fun he => hne (Fin.ext_iff.1 he), (orth_smul hr hs (hx.1 _) (hx.1 _)).2 k⟩
  have a := this.2
  change adjb g _ _ = true at a
  exact Bool.noConfusion (hn.symm.trans a)

theorem row_of (hS : Search18) {V : Type} [Fintype V] {x : V → E} (hx : RealRays x) (hV : Fintype.card V = 18) (hc : Covered (orthGraph x)) (h3 : ¬(orthGraph x).Colorable 3) :
    ∃ h ∈ kept, Nonempty (maskGraph 18 (row h) ≃g orthGraph x) := by
  obtain ⟨g, hg, ⟨e⟩⟩ := Survivors.apply hS hx hc hV h3
  obtain ⟨h, rfl⟩ := rows_index g hg
  rcases rows_kinds h with h' | rfl | ⟨h1, h2⟩
  · exact ⟨h, h', ⟨e⟩⟩
  · exact (no_row72 hx e).elim
  · exact (no_missing h1 h2 hx e).elim

theorem eighteen (hS : Search18) : Eighteen := by
  intro V _ x hx hV
  refine ⟨fun h => row_of hS hx hV h.1 h.2, fun ⟨h, hh, ⟨e⟩⟩ => ?_⟩
  obtain ⟨h1, h2⟩ := kept_fail h hh
  exact ⟨(covered_of h1).iso e, fun h => not_colorable h2 (colorable_iso e.symm h)⟩

/-! ### At most eighteen rays -/

section
variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem covered_of_univ {x : V → E} [DecidableRel (orthGraph x).Adj] (h : inBase (orthGraph x) = Finset.univ) : Covered (orthGraph x) := by
  classical
  intro v
  obtain ⟨a, b, h1, h2, h3⟩ := (Finset.mem_filter.1 (h ▸ Finset.mem_univ v : v ∈ inBase (orthGraph x))).2
  exact ⟨{v, a, b}, SimpleGraph.is3Clique_iff.2 ⟨v, a, b, h1, h2, h3, rfl⟩, by simp⟩

/-- Rays in no base are free. -/
theorem partial_whole {x : V → E} [DecidableRel (orthGraph x).Adj] {c : Finset V} (h : Partial (orthGraph x) (inBase (orthGraph x)) c) : IsColouring (orthGraph x) c :=
  ⟨h.apart, fun t ht => h.meets t ht (inBase_of ht)⟩

/-- **The cases for at most 18 rays.** -/
theorem cases18 (h16 : Search16) (h17 : Search17) (h18 : Search18) {x : V → E} (hx : RealRays x) [DecidableRel (orthGraph x).Adj] (hV : Fintype.card V ≤ 18) :
    Spread (orthGraph x) (1 / 3) ∨ (∃ k, IsCopy (part x (inBase (orthGraph x))) (shape (six k))) ∨ ∃ h ∈ kept, Nonempty (maskGraph 18 (row h) ≃g orthGraph x) := by
  set S := inBase (orthGraph x) with hSd
  have hS : RealRays (part x S) := realRays_comp hx Subtype.val_injective
  have cov := covered_inBase x
  by_cases h3 : (orthGraph (part x S)).Colorable 3
  · exact .inl (spread_inBase (spread_third h3) (by norm_num))
  right
  have h16' : ¬S.card ≤ 16 := fun h => h3 (threeColours16 h16 _ _ hS cov (by rwa [Fintype.card_coe]))
  have hc := Finset.card_le_univ S
  by_cases h17' : S.card = 17
  · exact .inl (isShape_of h17 hS (by rw [Fintype.card_coe]; omega) cov h3)
  · right
    have hu : S = Finset.univ := (Finset.card_eq_iff_eq_univ _).1 (by omega)
    refine row_of h18 hx (by omega) (covered_of_univ hu) fun h => h3 ?_
    exact h.of_hom (⟨Subtype.val, fun {a b} h => ⟨fun e => h.1 (Subtype.ext e), h.2⟩⟩ : orthGraph (part x S) →g orthGraph x)

/-- A special subsystem and five marks. -/
theorem special_part {x : V → E} (hx : RealRays x) [DecidableRel (orthGraph x).Adj] (h : IsCopy (part x (inBase (orthGraph x))) special) (m : Multiset V) (hm : m.card = 5) :
    (∃ c, IsColouring (orthGraph x) c ∧ m.countP (· ∈ c) ≤ 1) ∨ Exception x m := by
  set S := inBase (orthGraph x)
  have hS : RealRays (part x S) := realRays_comp hx Subtype.val_injective
  by_cases hmS : ∀ v ∈ m, v ∈ S
  · set m' : Multiset S := m.attach.map fun v : {v // v ∈ m} => (⟨v.1, hmS v.1 v.2⟩ : S)
    have e : m'.map Subtype.val = m := by simp only [m', Multiset.map_map]; exact Multiset.attach_map_val m
    rcases copy_special_marks hS h m' (by simp [m', hm]) with ⟨c, hc, h⟩ | ⟨f, U, hf, hU, he⟩
    · refine .inl ⟨_, partial_whole (partial_of hc), ?_⟩
      rw [← e, Multiset.countP_map]
      rw [Multiset.countP_eq_card_filter] at h
      refine le_trans (le_of_eq ?_) h
      congr 1
      exact Multiset.filter_congr fun v _ => by simp
    · exact .inr ⟨fun i => f i, U, Subtype.val_injective.comp hf, hU, by rw [← e, he, Multiset.map_map]; rfl⟩
  · left
    push Not at hmS
    obtain ⟨v, hv, hvS⟩ := hmS
    have sp := spread_part (shape_spread hS (k := 2) h).1 (by norm_num)
    obtain ⟨c, hc, hw⟩ := sp.weight (w := fun v => if v ∈ S then (m.count v : ℝ) else 0) fun v => by split_ifs <;> positivity
    have cnt : ∀ s : Finset V, ∑ v ∈ s, m.count v = m.countP (· ∈ s) := fun s => by
      rw [Multiset.countP_eq_card_filter, ← Multiset.sum_count_eq_card (s := s) (fun a ha => (Multiset.mem_filter.1 ha).2)]
      exact Finset.sum_congr rfl fun a ha => by rw [Multiset.count_filter_of_pos ha]
    have e1 : ∑ v ∈ c, (if v ∈ S then (m.count v : ℝ) else 0) = (m.countP (· ∈ c) : ℝ) := by
      rw [← cnt, Nat.cast_sum]
      exact Finset.sum_congr rfl fun v hv => if_pos (hc.sub hv)
    have e2 : ∑ v, (if v ∈ S then (m.count v : ℝ) else 0) = (m.countP (· ∈ S) : ℝ) := by
      rw [← cnt, Nat.cast_sum, Finset.sum_ite_mem, Finset.univ_inter]
    have lt : m.countP (· ∈ S) ≤ 4 := by
      have h1 := Multiset.countP_le_card (· ∈ S) m
      have h2 : m.countP (· ∈ S) ≠ m.card := fun h => hvS (Multiset.countP_eq_card.1 h v hv)
      omega
    rw [e1, e2] at hw
    have lt' : (m.countP (· ∈ S) : ℝ) ≤ 4 := by exact_mod_cast lt
    refine ⟨c, partial_whole hc, ?_⟩
    have : (m.countP (· ∈ c) : ℝ) < 2 := by linarith
    have : m.countP (· ∈ c) < 2 := by exact_mod_cast this
    omega

/-- Rows 2 and 32 and five marks. -/
theorem tight_marks {x : V → E} (hx : RealRays x) {h : ℕ} (hh : h ∈ [2, 32]) (e : maskGraph 18 (row h) ≃g orthGraph x) (m : Multiset V) (hm : m.card = 5) :
    (∃ c, IsColouring (orthGraph x) c ∧ m.countP (· ∈ c) ≤ 1) ∨ Exception x m := by
  obtain ⟨h1, h2, h3, h4⟩ := tight_ok h hh
  have em : (m.map e.symm).map e = m := by simp [Multiset.map_map]
  rcases five_marks h1 h2 (m.map e.symm) (by rw [Multiset.card_map, hm]) with ⟨c, hc, hl⟩ | hb
  · refine .inl ⟨_, hc.iso e, ?_⟩
    refine le_trans (le_of_eq ?_) hl
    rw [Multiset.countP_map, Multiset.countP_eq_card_filter]
    congr 1
    refine Multiset.filter_congr fun v _ => ?_
    simp only [Finset.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro h; exact ⟨_, h, by simp⟩
  · right
    obtain ⟨p1, p2, p3⟩ := h3
    let f : Fin 17 → Fin 18 := fun i => ⟨(tight18 h).getD i 0, p2 i⟩
    have hf : Function.Injective f := fun i j hij => by
      by_contra hne
      exact p1 i j hne (Fin.ext_iff.1 hij)
    obtain ⟨U, hU⟩ := rigid (ofList [0, 0, 1, 1]) (x ∘ e ∘ f) (realRays_comp hx (e.injective.comp hf)) fun i j h h' ha => by
      obtain ⟨hne, hd⟩ := shape_adj.1 ha
      exact (e.map_rel_iff'.2 (mkAdj (p2 i) (p2 j) (p1 i j hne) (p3 i j h h' hne hd))).2
    refine ⟨e ∘ f, U, e.injective.comp hf, fun i => ?_, ?_⟩
    · have : ofList [0, 0, 1, 1] = ![0, 0, 1, 1] := by decide
      rw [this] at hU; exact hU i
    · have : m.map e.symm = badMarks.map f := Multiset.map_injective Fin.val_injective (by rw [hb, ← h4, Multiset.map_map]; rfl)
      rw [← em, this, Multiset.map_map]

end

theorem twoFifths18 (h16 : Search16) (h17 : Search17) (h18 : Search18) : TwoFifths 18 := by
  classical
  intro V _ _ x hx hV
  rcases cases18 h16 h17 h18 hx hV with h | ⟨k, h⟩ | ⟨h, hh, ⟨e⟩⟩
  · exact SpreadP.mono h (by norm_num)
  · exact spread_inBase (shape_spread (realRays_comp hx Subtype.val_injective) h).1 (by norm_num)
  · simpa using ((kept_words h hh).1.spread (by norm_num)).iso (by positivity) e

theorem fiveMarks18 (h16 : Search16) (h17 : Search17) (h18 : Search18) : FiveMarks 18 := by
  classical
  intro V _ _ x hx hV m hm
  constructor
  · rintro ⟨c, hc, h⟩ he
    have := exception_blocks hx he hc
    omega
  · intro he
    rcases cases18 h16 h17 h18 hx hV with h | ⟨k, h⟩ | ⟨h, hh, ⟨e⟩⟩
    · exact SpreadP.marks h m hm (by norm_num)
    · by_cases hk : k = 2
      · subst hk
        exact (special_part hx h m hm).resolve_right he
      · exact SpreadP.marks (spread_inBase ((shape_spread (realRays_comp hx Subtype.val_injective) h).2 hk) (by norm_num)) m hm (by norm_num)
    · by_cases ht : h ∈ [2, 32]
      · exact (tight_marks hx ht e m hm).resolve_right he
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
        obtain ⟨q, hq, hw⟩ := (kept_words h hh).2 ht.1 ht.2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> exact SpreadP.marks ((hw.spread (by norm_num)).iso (by positivity) e) m hm (by norm_num)

end ThreeColours
