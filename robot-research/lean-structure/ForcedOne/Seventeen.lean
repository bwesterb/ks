import ForcedOne.Degree
import SeventeenActive.Five

/-! # Seventeen active rays (math-model 037): the example and two rays more, the second graph and one ray more, and the
minimal proofs with seventeen rays -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive EighteenActive

namespace ForcedOne

variable {V : Type} {x : V → E} {p : E} {L : E ≃ₗᵢ[ℝ] E}

/-! ### The graph with sixteen rays and one ray more -/

/-- The first colouring when the seventeenth ray has the label `z`. -/
def first : ℕ → Finset ℕ × Finset ℕ
  | 22 => ({0, 3, 7, 9, 12, 22}, {18})
  | 29 => ({0, 3, 9, 12, 15}, {18, 19, 25})
  | 30 => ({0, 3, 9, 12, 15}, {18, 19, 26})
  | 32 => ({0, 3, 9, 12, 15}, {18, 19, 27})
  | 33 => ({0, 3, 9, 12, 15}, {18, 19, 28})
  | _ => ({0, 3, 9, 12, 15}, {18, 19})
/-- The other colourings. -/
def others : ℕ → List (Finset ℕ × Finset ℕ)
  | 22 => [({0, 5, 9, 11, 15}, {17, 19}), ({3, 4, 6, 12, 14, 22}, {16, 20})]
  | 29 => [({4, 6, 11, 13, 15, 29}, {16, 17, 20}), ({1, 2, 5, 6, 11, 14}, {20, 25})]
  | 30 => [({4, 6, 11, 13, 15}, {16, 17, 20}), ({1, 2, 5, 6, 11, 14}, {20})]
  | 31 => [({4, 6, 11, 13, 15}, {16, 17, 20, 23}), ({1, 2, 5, 6, 11, 14}, {20, 23})]
  | 32 => [({4, 6, 11, 13, 15}, {16, 17, 20}), ({1, 2, 5, 6, 11, 14}, {20, 27})]
  | 33 => [({4, 6, 11, 13, 15, 33}, {16, 17, 20}), ({1, 2, 5, 6, 11, 14}, {20})]
  | _ => [({1, 2, 5, 6, 11, 14, 34}, {20}), ({1, 4, 6, 8, 12, 14}, {17, 24}), ({3, 4, 6, 9, 12, 15}, {16})]

theorem suitsZ : ∀ z ∈ newX, Suits (bit rowsX) 36 horX (first z).1 (first z).2 (others z) := by
  intro z hz
  constructor <;> (revert z; decide +kernel)

theorem goodsZ : ∀ z ∈ newX, ∀ a ∈ ((first z).1, (first z).2) :: others z,
    Good (bit rowsX) 36 21 (actX z) horX a.1 a.2 := by
  intro z hz a ha
  constructor <;> (revert a; revert z; decide +kernel)

/-- **The graph with sixteen rays and at most one active ray more** (after `EighteenActive.one_more_colouring`):
every ray `u` at a right angle to the state is 0 in some colouring. -/
theorem sixteen_prescribe2 (h0 : ∀ v, x v ≠ 0) (hn : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v)
    {l : ℕ → V} (hP : Placement16 (fun i => x (l i)) p)
    (hact : ∀ i ∈ Finset.range 16, ⟪x (l i), p⟫_ℝ ≠ 0) (w : V)
    (hl : ∀ v, Active x p v → v ≠ w → ∃ i ∈ Finset.range 16, v = l i) {u : V} (hu : ⟪x u, p⟫_ℝ = 0) :
    ∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) ∧ (∀ t ∈ bases x, ∃ a ∈ t, a ∈ c) ∧ u ∉ c := by
  classical
  obtain ⟨e, m, hG, hp, d⟩ := hP.rigid hact
  have hp' : p = gx e 21 := by rw [hp, gx_old e (by norm_num)]
  have d' : ∀ i ∈ Finset.range 16, Dir (x (l i)) (gx e i) := fun i hi => by
    rw [gx_old e (by have := Finset.mem_range.1 hi; omega)]; exact d i hi
  have lt16 : ∀ i ∈ Finset.range 16, i < 36 := fun i hi => by have := Finset.mem_range.1 hi; omega
  have ex : ∀ v, Active x p v → v ≠ w → ∃ i ∈ Finset.range 16, Dir (x v) (gx e i) := by
    intro v hv hvw
    obtain ⟨i, hi, rfl⟩ := hl v hv hvw
    exact ⟨i, hi, d' i hi⟩
  have hz : ∀ i < 36, gx e i ≠ 0 := fun i hi => gx_ne hG hi
  have ho : ∀ i < 36, ∀ j < 36, (⟪gx e i, gx e j⟫_ℝ = 0 ↔ bit rowsX i j = true) :=
    fun i hi j hj => gx_zero hG hi hj
  have hdp : Dir p (gx e 21) := by rw [hp']; exact Dir.refl _
  -- the new ray has a label, or is not active, or lies in no base with an active ray
  have key : Active x p w → (∃ k ∈ Finset.range 16 ∪ newX, Dir (x w) (gx e k)) ∨ Lonely x p w := by
    intro hw
    by_contra hno
    push Not at hno
    obtain ⟨hno, hlon⟩ := hno
    simp only [Lonely, not_forall] at hlon
    obtain ⟨b, c, hb, wb, wc, bc, -⟩ := hlon
    have hbw : b ≠ w := by rintro rfl; exact h0 _ (inner_self_eq_zero.1 wb)
    obtain ⟨i, hi, di⟩ := ex b hb hbw
    have wb' : ⟪x w, gx e i⟫_ℝ = 0 := ((Dir.refl _).inner di).1 wb
    by_cases hc : ⟪x c, p⟫_ℝ = 0
    · obtain ⟨h, hh, k, hk, o1, o2, o3⟩ := partner_fact i hi
      obtain ⟨lh, oh⟩ := horX_fact h hh
      have lk : k < 36 := by
        rcases Finset.mem_union.1 hk with hk | hk
        exacts [lt16 k hk, newX_lt k hk]
      have hph : ⟪gx e h, p⟫_ℝ = 0 := by rw [hp']; exact (ho h lh 21 (by norm_num)).2 oh
      have dc : Dir (x c) (gx e h) := dir_perp' hP.state (fun r e' => hb.2 r e') (h0 c)
        (hz h lh) (symm0 bc) hc ((Dir.refl _).inner di |>.2 ((ho h lh i (lt16 i hi)).2 o1)) hph
      refine hno k hk (dir_perp (a := gx e i) (b := gx e h) (hz i (lt16 i hi)) (hz h lh)
        (symm0 ((ho h lh i (lt16 i hi)).2 o1)) (h0 w) (hz k lk) wb' (((Dir.refl _).inner dc).1 wc)
        ((ho k lk i (lt16 i hi)).2 o2) ((ho k lk h lh).2 o3))
    · have hcact : Active x p c := by
        refine ⟨hc, fun r e' => ?_⟩
        rw [e', real_inner_smul_right] at bc
        rcases mul_eq_zero.1 bc with hr | hr
        · exact h0 c (by rw [e', hr, zero_smul])
        · exact hb.1 hr
      have hcw : c ≠ w := by rintro rfl; exact h0 _ (inner_self_eq_zero.1 wc)
      obtain ⟨j, hj, dj⟩ := ex c hcact hcw
      obtain ⟨k, hk, o1, o2⟩ := third_fact i hi j hj ((ho i (lt16 i hi) j (lt16 j hj)).1
        ((di.inner dj).1 bc))
      have lk : k < 36 := by
        simp only [Finset.mem_union, Finset.mem_singleton] at hk
        rcases hk with (hk | rfl) | hk
        exacts [lt16 k hk, by norm_num, (horX_fact k hk).1]
      have dk : Dir (x w) (gx e k) := dir_perp (hz i (lt16 i hi)) (hz j (lt16 j hj))
        ((di.inner dj).1 bc) (h0 w) (hz k lk) wb' (((Dir.refl _).inner dj).1 wc)
        ((ho k lk i (lt16 i hi)).2 o1) ((ho k lk j (lt16 j hj)).2 o2)
      simp only [Finset.mem_union, Finset.mem_singleton] at hk
      rcases hk with (hk | rfl) | hk
      · exact hno k (Finset.mem_union_left _ hk) dk
      · exact hno 22 (by decide) dk
      · refine hw.1 ((dk.inner hdp).2 ((ho k lk 21 (by norm_num)).2 (horX_fact k hk).2))
  by_cases hz' : ∃ k ∈ newX, Dir (x w) (gx e k)
  · obtain ⟨k, hk, dk⟩ := hz'
    refine table_prescribe (goodsZ k hk) (suitsZ k hk) hz ho hdp hP.state h0 hn (fun v hv => Or.inl ?_) hu
    by_cases hvw : v = w
    · subst hvw; exact ⟨k, Finset.mem_insert_self _ _, dk⟩
    · obtain ⟨i, hi, di⟩ := ex v hv hvw
      exact ⟨i, Finset.mem_insert_of_mem hi, di⟩
  · refine table_prescribe goodsX suitsX hz ho hdp hP.state h0 hn (fun v hv => ?_) hu
    by_cases hvw : v = w
    · subst hvw
      rcases key hv with ⟨k, hk, dk⟩ | h
      · rcases Finset.mem_union.1 hk with hk | hk
        · exact Or.inl ⟨k, hk, dk⟩
        · exact absurd ⟨k, hk, dk⟩ hz'
      · exact Or.inr h
    · exact Or.inl (ex v hv hvw)


/-! ### The example with fifteen rays and two rays more -/

/-- `SeventeenActive.Setup.extend`, with the directions that get a 1 written out. -/
theorem extendV (h : Setup x p L) {s : ℕ} (hs : s ∈ fam) (T M : Set V) (T1 : ∀ u ∈ T, ∀ w ∈ T, u = w)
    (TN : ∀ u ∈ T, New x p L u) (TA : ∀ u ∈ T, Allowed L s (x u)) (MH : ∀ g ∈ M, NewH x p L g)
    (MT : ∀ g ∈ M, ∀ u ∈ T, ⟪x g, x u⟫_ℝ ≠ 0) (MM : ∀ g ∈ M, ∀ k ∈ M, ⟪x g, x k⟫_ℝ ≠ 0)
    (cov : ∀ a b d, New x p L b → New x p L d → B3 x a b d →
      Hit x L s T M a ∨ Hit x L s T M b ∨ Hit x L s T M d) :
    ZeroV x p ((fun i => L (cl i)) '' (famS s : Set ℕ) ∪ x '' T) ((fun i => L (cl i)) '' (famK s : Set ℕ) ∪ x '' M) := by
  have good := fam_good s hs
  have hS : ∀ i ∈ famS s, i ∈ actC ∧ s.testBit i = true := fun i hi => Finset.mem_filter.1 hi
  have hK : ∀ i ∈ famK s, i ∈ horC ∧ s.testBit i = true := fun i hi => Finset.mem_filter.1 hi
  have lA : ∀ {i}, i ∈ actC → i ∈ actC ∪ horC := fun h => Finset.mem_union_left _ h
  have lH : ∀ {i}, i ∈ horC → i ∈ actC ∪ horC := fun h => Finset.mem_union_right _ h
  have z : Zero (fun i => L (cl i)) p actC (famS s) (famK s) := good.zero
    (fun i hi => h.X0 hi) (fun i hi j hj => h.XX hi hj) h.hp
  -- a direction at right angles to `p` and to an active label
  have hside : ∀ i ∈ actC, ∀ a : E, a ≠ 0 → ⟪a, p⟫_ℝ = 0 → ⟪a, L (cl i)⟫_ℝ = 0 →
      ∃ k ∈ horC, bit rowsC k i = true ∧ Dir a (L (cl k)) := by
    intro i hi a ha ap ai
    obtain ⟨k, hk, o, -⟩ := closed2 i hi
    refine ⟨k, hk, o, dir_perp' h.hp0 ?_ ha (h.X0 (lab_lt (lH hk))) ai ap
      ((h.XX (lab_lt (lH hk)) (lab_lt (lA hi))).2 o) (h.Xh hk)⟩
    intro r e
    have hr : r ≠ 0 := by rintro rfl; exact h.X0 (lab_lt (lA hi)) (by rw [e, zero_smul])
    -- the state is not a label of the closure
    obtain ⟨u, hu, hne⟩ := (by decide +kernel : ∀ i ∈ actC, ∃ u ∈ Finset.range 53,
      bit rowsC i u ≠ bit rowsC 19 u) i hi
    have hu := Finset.mem_range.1 hu
    have d1 : Dir (L (cl i)) p := ⟨r, hr, e⟩
    have d : Dir (L (cl i)) (L (cl 19)) := Dir.trans d1 h.hp
    apply hne
    rw [Bool.eq_iff_iff, ← h.XX (lab_lt (lA hi)) hu, ← h.XX (by norm_num) hu, d.zero_iff]
  -- in the plane: a direction at a right angle to a horizontal label
  have hmate : ∀ k ∈ horC, ∀ a : E, a ≠ 0 → ⟪a, p⟫_ℝ = 0 → ⟪a, L (cl k)⟫_ℝ = 0 →
      ∃ m ∈ horC, bit rowsC k m = true ∧ Dir a (L (cl m)) := by
    intro k hk a ha ap ak
    obtain ⟨m, hm, o⟩ := hor_mate k hk
    have lk := lab_lt (lH hk)
    have lm := lab_lt (lH hm)
    exact ⟨m, hm, o, dir_perp (h.X0 lk) h.hp0 (h.Xh hk) ha (h.X0 lm) ak ap
      (symm0 ((h.XX lk lm).2 o)) (h.Xh hm)⟩
  have old2 : ∀ i ∈ famS s, ∀ g ∈ M, ⟪x g, L (cl i)⟫_ℝ ≠ 0 := by
    intro i hi g hg h0
    obtain ⟨k, hk, -, d⟩ := hside i (hS i hi).1 _ (h.h0 g) (MH g hg).1 h0
    exact (MH g hg).2 k hk d
  have old3 : ∀ k ∈ famK s, ∀ g ∈ M, ⟪x g, L (cl k)⟫_ℝ ≠ 0 := by
    intro k hk g hg h0
    obtain ⟨m, hm, -, d⟩ := hmate k (hK k hk).1 _ (h.h0 g) (MH g hg).1 h0
    exact (MH g hg).2 m hm d
  -- directions forbidden by the new ray and by an old one
  have mix : ∀ i ∈ famS s, ∀ u ∈ T, ∀ a b : E, a ≠ 0 → b ≠ 0 → ⟪a, p⟫_ℝ = 0 → ⟪b, p⟫_ℝ = 0 →
      ⟪a, L (cl i)⟫_ℝ = 0 → ⟪b, x u⟫_ℝ = 0 → ⟪b, a⟫_ℝ ≠ 0 := by
    intro i hi u hu a b ha hb ap bp ai bu hab
    obtain ⟨k, hk, o, d⟩ := hside i (hS i hi).1 a ha ap ai
    obtain ⟨m, hm, o', d'⟩ := hmate k hk b hb bp (((Dir.refl b).inner d).1 hab)
    have hms := hK m (fam_mate s hs i hi k hk o m hm o')
    exact TA u hu m (lH hm) hms.2 (symm0 ((d'.zero_iff _).1 bu))
  refine ⟨h.hp0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ (⟨i, hi, rfl⟩ | ⟨u, hu, rfl⟩)
    exacts [h.Xa (hS i hi).1, (TN u hu).1.1]
  · rintro _ (⟨i, hi, rfl⟩ | ⟨u, hu, rfl⟩)
    exacts [h.Xh (hK i hi).1, (MH u hu).1]
  · rintro _ (⟨i, hi, rfl⟩ | ⟨u, hu, rfl⟩) _ (⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩) hd
    · exact z.ss i hi j hj (by rintro rfl; exact hd (Dir.refl _))
    · exact fun g => TA w hw i (lA (hS i hi).1) (hS i hi).2 (symm0 g)
    · exact TA u hu j (lA (hS j hj).1) (hS j hj).2
    · rw [T1 u hu w hw] at hd; exact absurd (Dir.refl _) hd
  · rintro _ (⟨i, hi, rfl⟩ | ⟨u, hu, rfl⟩) _ (⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact z.sk i hi j hj
    · exact old2 i hi w hw
    · exact fun g => TA u hu j (lH (hK j hj).1) (hK j hj).2 (symm0 g)
    · exact MT w hw u hu
  · rintro _ (⟨i, hi, rfl⟩ | ⟨u, hu, rfl⟩) _ (⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩) hd
    · exact z.kk i hi j hj (by rintro rfl; exact hd (Dir.refl _))
    · exact fun g => old3 i hi w hw (symm0 g)
    · exact old3 j hj u hu
    · exact MM u hu w hw
  · rintro _ (⟨i, hi, rfl⟩ | ⟨u, hu, rfl⟩) _ (⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩) a b ha hb ap bp au bw
    · exact z.blocked i hi j hj a b ha hb ap bp au bw
    · exact fun g => mix i hi w hw a b ha hb ap bp au bw (symm0 g)
    · exact mix j hj u hu b a hb ha bp ap bw au
    · rw [T1 w hw u hu] at bw
      have d := dir_perp' h.hp0 (TN u hu).1.2 ha hb au ap bw bp
      intro g
      exact hb (inner_self_eq_zero.1 ((d.zero_iff _).1 g))
  · intro a b d hb hd ab ad bd
    have fin : ∀ v, Hit x L s T M v → ∃ u, (u ∈ (fun i => L (cl i)) '' (famS s : Set ℕ) ∪ x '' T ∨
        u ∈ (fun i => L (cl i)) '' (famK s : Set ℕ) ∪ x '' M) ∧ Dir (x v) u := by
      rintro v (g | g | ⟨i, hi, g, d⟩)
      · exact ⟨_, Or.inl (Or.inr ⟨v, g, rfl⟩), Dir.refl _⟩
      · exact ⟨_, Or.inr (Or.inr ⟨v, g, rfl⟩), Dir.refl _⟩
      · rcases Finset.mem_union.1 hi with hi | hi
        · exact ⟨_, Or.inl (Or.inl ⟨i, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hi, g⟩), rfl⟩), d⟩
        · exact ⟨_, Or.inr (Or.inl ⟨i, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hi, g⟩), rfl⟩), d⟩
    have hp' : Dir p (L (ex 19)) := by rw [← cl_ex (by norm_num)]; exact h.hp
    -- the third ray of a base with one old active ray `b` and a new one `d` is new
    have one : ∀ a b d, Active x p b → InClosure x L b → New x p L d → B3 x a b d → New x p L a := by
      intro a b d hb hbc hd g
      by_contra hna
      refine hd.2 (third_closure h.h0 hp' hd.1 hb hbc (c := a) ?_ (symm0 g.2.2) (symm0 g.2.1) (symm0 g.1))
      by_cases ha : ⟪x a, p⟫_ℝ = 0
      · exact Or.inl ha
      · refine Or.inr (by_contra fun hac => hna ⟨⟨ha, h.line_perp hb (symm0 g.1)⟩, hac⟩)
    by_cases hbn : New x p L b
    · by_cases hdn : New x p L d
      · rcases cov a b d hbn hdn ⟨ab, ad, bd⟩ with g | g | g
        exacts [⟨a, by simp, fin a g⟩, ⟨b, by simp, fin b g⟩, ⟨d, by simp, fin d g⟩]
      · have hdc : InClosure x L d := by_contra fun g => hdn ⟨hd, g⟩
        have hB : B3 x a d b := ⟨ad, ab, symm0 bd⟩
        have han := one a d b hd hdc hbn hB
        rcases cov d b a hbn han hB.rot with g | g | g
        exacts [⟨d, by simp, fin d g⟩, ⟨b, by simp, fin b g⟩, ⟨a, by simp, fin a g⟩]
    · have hbc : InClosure x L b := by_contra fun g => hbn ⟨hb, g⟩
      by_cases hdn : New x p L d
      · have hB : B3 x a b d := ⟨ab, ad, bd⟩
        have han := one a b d hb hbc hdn hB
        rcases cov b d a hdn han hB.rot with g | g | g
        exacts [⟨b, by simp, fin b g⟩, ⟨d, by simp, fin d g⟩, ⟨a, by simp, fin a g⟩]
      · have hdc : InClosure x L d := by_contra fun g => hdn ⟨hd, g⟩
        obtain ⟨i, hi, di⟩ := hbc
        obtain ⟨j, hj, dj⟩ := hdc
        rcases z.cover i hi j hj ((di.inner dj).1 bd) with g | g | ⟨k, hk, k1, k2⟩
        · exact ⟨b, by simp, _, Or.inl (Or.inl ⟨i, g, rfl⟩), di⟩
        · exact ⟨d, by simp, _, Or.inl (Or.inl ⟨j, g, rfl⟩), dj⟩
        · have hkl : k ∈ actC ∪ horC := hk.elim (fun g => lA (hS k g).1) (fun g => lH (hK k g).1)
          refine ⟨a, by simp, _, hk.imp (fun g => Or.inl ⟨k, g, rfl⟩) (fun g => Or.inl ⟨k, g, rfl⟩), ?_⟩
          exact dir_perp (h.h0 b) (h.h0 d) bd (h.h0 a) (h.X0 (lab_lt hkl)) ab ad
            (symm0 ((di.zero_iff _).2 (symm0 k1))) (symm0 ((dj.zero_iff _).2 (symm0 k2)))

/-- In the plane at right angles to `p`: the two facts about labels used in `extendV`. -/
theorem side_mate (h : Setup x p L) :
    (∀ i ∈ actC, ∀ a : E, a ≠ 0 → ⟪a, p⟫_ℝ = 0 → ⟪a, L (cl i)⟫_ℝ = 0 →
      ∃ k ∈ horC, bit rowsC k i = true ∧ Dir a (L (cl k))) ∧
    ∀ k ∈ horC, ∀ a : E, a ≠ 0 → ⟪a, p⟫_ℝ = 0 → ⟪a, L (cl k)⟫_ℝ = 0 →
      ∃ m ∈ horC, bit rowsC k m = true ∧ Dir a (L (cl m)) := by
  have lA : ∀ {i}, i ∈ actC → i ∈ actC ∪ horC := fun h => Finset.mem_union_left _ h
  have lH : ∀ {i}, i ∈ horC → i ∈ actC ∪ horC := fun h => Finset.mem_union_right _ h
  have hside : ∀ i ∈ actC, ∀ a : E, a ≠ 0 → ⟪a, p⟫_ℝ = 0 → ⟪a, L (cl i)⟫_ℝ = 0 →
      ∃ k ∈ horC, bit rowsC k i = true ∧ Dir a (L (cl k)) := by
    intro i hi a ha ap ai
    obtain ⟨k, hk, o, -⟩ := closed2 i hi
    refine ⟨k, hk, o, dir_perp' h.hp0 ?_ ha (h.X0 (lab_lt (lH hk))) ai ap
      ((h.XX (lab_lt (lH hk)) (lab_lt (lA hi))).2 o) (h.Xh hk)⟩
    intro r e
    have hr : r ≠ 0 := by rintro rfl; exact h.X0 (lab_lt (lA hi)) (by rw [e, zero_smul])
    -- the state is not a label of the closure
    obtain ⟨u, hu, hne⟩ := (by decide +kernel : ∀ i ∈ actC, ∃ u ∈ Finset.range 53,
      bit rowsC i u ≠ bit rowsC 19 u) i hi
    have hu := Finset.mem_range.1 hu
    have d1 : Dir (L (cl i)) p := ⟨r, hr, e⟩
    have d : Dir (L (cl i)) (L (cl 19)) := Dir.trans d1 h.hp
    apply hne
    rw [Bool.eq_iff_iff, ← h.XX (lab_lt (lA hi)) hu, ← h.XX (by norm_num) hu, d.zero_iff]
  -- in the plane: a direction at a right angle to a horizontal label
  have hmate : ∀ k ∈ horC, ∀ a : E, a ≠ 0 → ⟪a, p⟫_ℝ = 0 → ⟪a, L (cl k)⟫_ℝ = 0 →
      ∃ m ∈ horC, bit rowsC k m = true ∧ Dir a (L (cl m)) := by
    intro k hk a ha ap ak
    obtain ⟨m, hm, o⟩ := hor_mate k hk
    have lk := lab_lt (lH hk)
    have lm := lab_lt (lH hm)
    exact ⟨m, hm, o, dir_perp (h.X0 lk) h.hp0 (h.Xh hk) ha (h.X0 lm) ak ap
      (symm0 ((h.XX lk lm).2 o)) (h.Xh hm)⟩
  exact ⟨hside, hmate⟩

/-- **At most two active rays outside the closure**: every ray `u` at a right angle to the state is 0 in some
colouring.  The case of two new rays in one base is `SeventeenActive.Setup.fact4`. -/
theorem fifteen_prescribe2 (h : Setup x p L) {v w : V} (hvw : ∀ a, New x p L a → a = v ∨ a = w) {u : V}
    (hu : ⟪x u, p⟫_ℝ = 0) :
    ∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) ∧ (∀ t ∈ bases x, ∃ a ∈ t, a ∈ c) ∧ u ∉ c := by
  classical
  have hp' : Dir p (L (ex 19)) := by rw [← cl_ex (by norm_num)]; exact h.hp
  have ne : ∀ {a b}, ⟪x a, x b⟫_ℝ = 0 → a ≠ b := by
    rintro a b o rfl; exact h.h0 a (inner_self_eq_zero.1 o)
  by_cases hB : ∃ a b d, New x p L b ∧ New x p L d ∧ B3 x a b d
  swap
  · -- every new ray is lonely
    push Not at hB
    refine table_prescribe (X := fun i => L (cl i)) goodsC suitsC (fun i hi => h.X0 hi)
      (fun i hi j hj => h.XX hi hj) h.hp h.hp0 h.h0 h.hn (fun a ha => ?_) hu
    by_cases hac : InClosure x L a
    · exact Or.inl hac
    refine Or.inr fun b c hb ab ac bc => ?_
    have hbn : ¬New x p L b := fun hbn => hB c a b ⟨ha, hac⟩ hbn ⟨symm0 ac, symm0 bc, ab⟩
    have hbc : InClosure x L b := by_contra fun g => hbn ⟨hb, g⟩
    refine hac (third_closure h.h0 hp' ha hb hbc (c := c) ?_ ab ac bc)
    by_cases hc : ⟪x c, p⟫_ℝ = 0
    · exact Or.inl hc
    · exact Or.inr (by_contra fun g => hB b a c ⟨ha, hac⟩ ⟨⟨hc, h.line_perp hb bc⟩, g⟩ ⟨symm0 ab, bc, ac⟩)
  obtain ⟨a, b, d, hb, hd, g⟩ := hB
  obtain ⟨side, mate⟩ := side_mate h
  -- the two new rays are `b` and `d`
  have two : ∀ e, New x p L e → e = b ∨ e = d := by
    intro e he
    have hbd := ne g.2.2
    rcases hvw b hb with rfl | rfl <;> rcases hvw d hd with rfl | rfl <;> rcases hvw e he with rfl | rfl <;>
      first | exact absurd rfl hbd | exact Or.inl rfl | exact Or.inr rfl
  have cov : ∀ (T M : Set V) (s : ℕ), Hit x L s T M a ∨ Hit x L s T M b ∨ Hit x L s T M d →
      ∀ a' b' d', New x p L b' → New x p L d' → B3 x a' b' d' →
        Hit x L s T M a' ∨ Hit x L s T M b' ∨ Hit x L s T M d' := by
    intro T M s hh a' b' d' hb' hd' g'
    have hne := ne g'.2.2
    rcases two b' hb' with rfl | rfl <;> rcases two d' hd' with rfl | rfl
    · exact absurd rfl hne
    · rw [h.third g'.2.2 g'.1 g'.2.1 g.1 g.2.1]; exact hh
    · rw [h.third g'.2.2 g'.1 g'.2.1 g.2.1 g.1]
      rcases hh with hh | hh | hh
      exacts [Or.inl hh, Or.inr (Or.inr hh), Or.inr (Or.inl hh)]
    · exact absurd rfl hne
  set m := cr p (x u) with hmdef
  have hm : m ≠ 0 := by
    intro e
    obtain ⟨r, hr⟩ := par_of_cr h.hp0 e
    rw [hr, real_inner_smul_left] at hu
    have := (mul_eq_zero.1 hu).resolve_right (inner_self_ne_zero.2 h.hp0)
    exact h.h0 u (by rw [hr, this, zero_smul])
  have hmp : ⟪m, p⟫_ℝ = 0 := cr_left _ _
  have hmu : ⟪x u, m⟫_ℝ = 0 := symm0 (cr_right _ _)
  have lA : ∀ {i}, i ∈ actC → i ∈ actC ∪ horC := fun h => Finset.mem_union_left _ h
  have lH : ∀ {i}, i ∈ horC → i ∈ actC ∪ horC := fun h => Finset.mem_union_right _ h
  -- what remains to be shown: a colouring `s` of the closure with `m` at 1 if `m` is in the closure
  have goal : ∀ s ∈ fam, ∀ T M : Set V, (∀ u ∈ T, ∀ w ∈ T, u = w) → (∀ u ∈ T, New x p L u) →
      (∀ u ∈ T, Allowed L s (x u)) → (∀ g ∈ M, NewH x p L g) → (∀ g ∈ M, ∀ u ∈ T, ⟪x g, x u⟫_ℝ ≠ 0) →
      (∀ g ∈ M, ∀ k ∈ M, ⟪x g, x k⟫_ℝ ≠ 0) → (Hit x L s T M a ∨ Hit x L s T M b ∨ Hit x L s T M d) →
      (∀ j ∈ horC, Dir m (L (cl j)) → s.testBit j = true) → (∀ t ∈ T, ⟪m, x t⟫_ℝ ≠ 0) →
      (∀ t ∈ M, ⟪m, x t⟫_ℝ ≠ 0) →
      ∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) ∧ (∀ t ∈ bases x, ∃ a ∈ t, a ∈ c) ∧ u ∉ c := by
    intro s hs T M T1 TN TA MH MT MM hh hj hT hM
    have z := extendV h hs T M T1 TN TA MH MT MM (cov T M s hh)
    have good := fam_good s hs
    have zz := good.zero (fun i hi => h.X0 hi) (fun i hi j hj => h.XX hi hj) h.hp
    have mS : ∀ j ∈ horC, Dir m (L (cl j)) → j ∈ famK s := fun j hjh d => Finset.mem_filter.2 ⟨hjh, hj j hjh d⟩
    obtain ⟨c, c1, c2, c3⟩ := zeroV_prescribe z h.h0 h.hn (by
        rintro _ (⟨k, hk, rfl⟩ | ⟨t, -, rfl⟩); exacts [zz.ne k hk, h.h0 t]) hm hmp (by
        rintro _ (⟨i, hi, rfl⟩ | ⟨t, ht, rfl⟩)
        · intro e
          obtain ⟨k, hk, -, dk⟩ := side i (Finset.mem_filter.1 hi).1 m hm hmp e
          exact zz.sk i hi k (mS k hk dk) ((dk.zero_iff _).1 e)
        · exact hT t ht) (by
        rintro _ (⟨i, hi, rfl⟩ | ⟨t, ht, rfl⟩)
        · intro e
          obtain ⟨k, hk, -, dk⟩ := mate i (Finset.mem_filter.1 hi).1 m hm hmp e
          have e := (dk.zero_iff _).1 e
          by_cases hki : k = i
          · subst hki; exact zz.ne k hi (inner_self_eq_zero.1 e)
          · exact zz.kk k (mS k hk dk) i hi hki e
        · exact hM t ht)
    exact ⟨c, c1, c2, c3 u hu hmu⟩
  -- a colouring of the closure with `m` at 1
  have some_s : ∃ s ∈ fam, ∀ j ∈ horC, Dir m (L (cl j)) → s.testBit j = true := by
    by_cases hj : ∃ j ∈ horC, Dir m (L (cl j))
    · obtain ⟨j, hj, dj⟩ := hj
      obtain ⟨s, hs, h1⟩ := (fam_one j (lH hj)).1
      refine ⟨s, hs, fun k hk dk => ?_⟩
      by_cases e : j = k
      · exact e ▸ h1
      · exact absurd (dj.symm.trans dk) (h.XD (lH hj) (lH hk) e)
    · push Not at hj
      obtain ⟨s, hs, -⟩ := (fam_one 8 (by decide +kernel)).1
      exact ⟨s, hs, fun j hj' d => absurd d (hj j hj')⟩
  rcases h.cases3 hb g with ha | ⟨i, hi, di⟩ | ha
  · rcases two a ha with e | e
    exacts [absurd e (ne g.1), absurd e (ne g.2.1)]
  · by_cases hj : ∃ j ∈ horC, Dir m (L (cl j))
    · obtain ⟨j, hj, dj⟩ := hj
      have only : ∀ s : ℕ, s.testBit j = true → ∀ k ∈ horC, Dir m (L (cl k)) → s.testBit k = true := by
        intro s h1 k hk dk
        by_cases e : j = k
        · exact e ▸ h1
        · exact absurd (dj.symm.trans dk) (h.XD (lH hj) (lH hk) e)
      have all : ∀ s : ℕ, s.testBit j = true → ∀ t, Allowed L s (x t) → ⟪m, x t⟫_ℝ ≠ 0 := by
        intro s h1 t ht e
        exact ht j (lH hj) h1 (symm0 ((dj.zero_iff _).1 e))
      rcases h.fact4 hb hd g.2.2 hi (lH hj) (symm0 ((di.zero_iff _).1 g.1)) (symm0 ((di.zero_iff _).1 g.2.1)) with
        ⟨s, hs, s1, s2⟩ | ⟨s, hs, s2, s3 | s3⟩
      · exact goal s hs ∅ ∅ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (Or.inl (Or.inr (Or.inr ⟨i, hi, s1, di⟩))) (only s s2) (by simp) (by simp)
      · exact goal s hs {b} ∅ (by rintro _ rfl _ rfl; rfl) (by rintro _ rfl; exact hb) (by rintro _ rfl; exact s3)
          (by simp) (by simp) (by simp) (Or.inr (Or.inl (Or.inl rfl))) (only s s2)
          (by rintro _ rfl; exact all s s2 _ s3) (by simp)
      · exact goal s hs {d} ∅ (by rintro _ rfl _ rfl; rfl) (by rintro _ rfl; exact hd) (by rintro _ rfl; exact s3)
          (by simp) (by simp) (by simp) (Or.inr (Or.inr (Or.inl rfl))) (only s s2)
          (by rintro _ rfl; exact all s s2 _ s3) (by simp)
    · push Not at hj
      obtain ⟨s, hs, s1⟩ := (fam_one i hi).1
      exact goal s hs ∅ ∅ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (Or.inl (Or.inr (Or.inr ⟨i, hi, s1, di⟩))) (fun j hj' d => absurd d (hj j hj')) (by simp) (by simp)
  · by_cases hma : ⟪m, x a⟫_ℝ = 0
    · -- `m` is outside the closure too; `b` gets a 1
      have hj : ∀ j ∈ horC, ¬Dir m (L (cl j)) := by
        intro j hj dj
        obtain ⟨k, hk, -, dk⟩ := mate j hj (x a) (h.h0 a) ha.1 (symm0 ((dj.zero_iff _).1 hma))
        exact ha.2 k hk dk
      obtain ⟨s, hs, s1⟩ := h.allowed hb
      refine goal s hs {b} ∅ (by rintro _ rfl _ rfl; rfl) (by rintro _ rfl; exact hb) (by rintro _ rfl; exact s1)
          (by simp) (by simp) (by simp) (Or.inr (Or.inl (Or.inl rfl))) (fun j hj' d => absurd d (hj j hj'))
          ?_ (by simp)
      intro t ht e
      rw [Set.mem_singleton_iff.1 ht] at e
      -- then `m` is on the line of `d`, which is active
      have dm : Dir m (x d) := dir_perp (h.h0 a) (h.h0 b) g.1 hm (h.h0 d) hma e (symm0 g.2.1) (symm0 g.2.2)
      exact hd.1.1 ((dm.zero_iff _).1 hmp)
    · obtain ⟨s, hs, s1⟩ := some_s
      exact goal s hs ∅ {a} (by simp) (by simp) (by simp) (by rintro _ rfl; exact ha) (by simp)
        (by rintro _ rfl _ rfl; exact inner_self_ne_zero.2 (h.h0 _)) (Or.inl (Or.inr (Or.inl rfl))) s1 (by simp)
        (by rintro _ rfl; exact hma)

/-! ### Seventeen -/

/-- A selection that leaves room for a 1 on `m`: the ray `u ⟂ m` is 0 in some colouring (after
`EighteenActive.Selection.colouring`). -/
theorem selection_prescribe (h0 : ∀ v, x v ≠ 0) (hn : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v)
    (hp : p ≠ 0) {S : Set {w // Active x p w}}
    (h : Selection (fun w : {w // Active x p w} => x w.1) p S) {m : E} (hm : m ≠ 0) (hmp : ⟪m, p⟫_ℝ = 0)
    (h1 : ∀ a ∈ S, ⟪m, x a.1⟫_ℝ ≠ 0) (h2 : ∀ b d, SpanPair (fun w : {w // Active x p w} => x w.1) p b d → b ∉ S →
      d ∉ S → ∀ k : E, k ≠ 0 → ⟪k, x b.1⟫_ℝ = 0 → ⟪k, x d.1⟫_ℝ = 0 → ⟪m, k⟫_ℝ ≠ 0)
    {u : V} (hu : ⟪x u, p⟫_ℝ = 0) (hum : ⟪x u, m⟫_ℝ = 0) :
    ∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) ∧ (∀ t ∈ bases x, ∃ a ∈ t, a ∈ c) ∧ u ∉ c := by
  classical
  set y : {w // Active x p w} → E := fun w => x w.1 with hy
  have ne : ∀ w, y w ≠ 0 := fun w => h0 _
  let K : Set E := {k | k ≠ 0 ∧ ∃ b d, SpanPair y p b d ∧ b ∉ S ∧ d ∉ S ∧ ⟪k, y b⟫_ℝ = 0 ∧
    ⟪k, y d⟫_ℝ = 0}
  -- two pairs with a common ray have the same third ray
  have share : ∀ b d d' (k m : E), k ≠ 0 → m ≠ 0 → SpanPair y p b d → SpanPair y p b d' →
      ⟪k, y b⟫_ℝ = 0 → ⟪k, y d⟫_ℝ = 0 → ⟪m, y b⟫_ℝ = 0 → ⟪m, y d'⟫_ℝ = 0 → Dir m k := by
    intro b d d' k m hk hm h1 h2 kb kd mb md
    exact dir_perp' hp (fun r e => b.2.2 r e) hm hk mb (h2.hor mb md) kb (h1.hor kb kd)
  have z : ZeroV x p (y '' S) K := by
    refine ⟨hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩; exact (h.active a ha).1
    · rintro k ⟨-, b, d, hs, -, -, kb, kd⟩; exact hs.hor kb kd
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hd
      exact h.one a ha b hb (by rintro rfl; exact hd (Dir.refl _))
    · rintro _ ⟨a, ha, rfl⟩ k ⟨hk, b, d, hs, hb, hd, kb, kd⟩
      exact h.three a ha b d hs hb hd k hk kb kd
    · rintro k ⟨hk, b, d, hs, hb, hd, kb, kd⟩ m ⟨hm, b', d', hs', hb', hd', mb, md⟩ hdir
      refine h.four b d b' d' hs hs' hb hd hb' hd' ?_ ?_ ?_ ?_ k m hk hm kb kd mb md
      · rintro rfl; exact hdir (share _ _ _ _ _ hk hm hs hs' kb kd mb md)
      · rintro rfl; exact hdir (share _ _ _ _ _ hk hm hs hs'.symm kb kd md mb)
      · rintro rfl; exact hdir (share _ _ _ _ _ hk hm hs.symm hs' kd kb mb md)
      · rintro rfl; exact hdir (share _ _ _ _ _ hk hm hs.symm hs'.symm kd kb md mb)
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ u w hu hw up wp ua wb
      by_cases hab : a = b
      · subst hab
        have d := dir_perp' hp (fun r e => a.2.2 r e) hu hw ua up wb wp
        rw [Ne, d.zero_iff]; exact inner_self_ne_zero.2 hw
      · exact h.two a ha b hb hab u w hu hw up wp ua wb
    · intro a b d hb hd ab ad bd
      by_cases bS : (⟨b, hb⟩ : {w // Active x p w}) ∈ S
      · exact ⟨b, by simp, _, Or.inl ⟨_, bS, rfl⟩, Dir.refl _⟩
      by_cases dS : (⟨d, hd⟩ : {w // Active x p w}) ∈ S
      · exact ⟨d, by simp, _, Or.inl ⟨_, dS, rfl⟩, Dir.refl _⟩
      by_cases ap : ⟪x a, p⟫_ℝ = 0
      · have hs := spanPair_of h0 hb hd ab ad bd ap
        exact ⟨a, by simp, x a, Or.inr ⟨h0 a, ⟨b, hb⟩, ⟨d, hd⟩, ⟨⟨hb.1, hb.2⟩, ⟨hd.1, hd.2⟩, bd, hs.2.2.2⟩,
          bS, dS, ab, ad⟩, Dir.refl _⟩
      · have ha : Active x p a := by
          refine ⟨ap, fun r e => ?_⟩
          rw [e, real_inner_smul_left] at ab
          rcases mul_eq_zero.1 ab with hr | hr
          · exact h0 a (by rw [e, hr, zero_smul])
          · exact hb.1 (symm0 hr)
        have hself : ∀ v, ⟪x v, x v⟫_ℝ ≠ 0 := fun v => inner_self_ne_zero.2 (h0 v)
        have nab : a ≠ b := by rintro rfl; exact hself _ ab
        have nad : a ≠ d := by rintro rfl; exact hself _ ad
        have nbd : b ≠ d := by rintro rfl; exact hself _ bd
        obtain ⟨c, hc, hcS⟩ := h.hits {⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩} ⟨Finset.card_eq_three.2
            ⟨_, _, _, by simpa using nab, by simpa using nad, by simpa using nbd, rfl⟩, by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro u (rfl | rfl | rfl) w (rfl | rfl | rfl) huw <;>
            first | exact absurd rfl huw | assumption | (apply symm0; assumption)⟩
          fun c _ => ⟨c.2.1, c.2.2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl
        · exact ⟨a, by simp, _, Or.inl ⟨_, hcS, rfl⟩, Dir.refl _⟩
        · exact absurd hcS bS
        · exact absurd hcS dS
  obtain ⟨c, c1, c2, c3⟩ := zeroV_prescribe z h0 hn (fun k hk => hk.1) hm hmp
    (by rintro _ ⟨a, ha, rfl⟩; exact h1 a ha)
    (by rintro k ⟨hk, b, d, hs, hb, hd, kb, kd⟩; exact h2 b d hs hb hd k hk kb kd)
  exact ⟨c, c1, c2, c3 u hu hum⟩

end ForcedOne
