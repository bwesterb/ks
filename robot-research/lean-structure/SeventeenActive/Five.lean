import SeventeenActive.Outside

/-! # At least five active rays outside the closure (030b, "What remains to colour") -/

open scoped InnerProductSpace
open TriangleRules FifteenActive

namespace SeventeenActive

variable {V : Type} {x : V → E} {p : E} {L : E ≃ₗᵢ[ℝ] E}

/-- There is a colouring. -/
def Colourable (x : V → E) : Prop := ∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) ∧
  ∀ t ∈ bases x, ∃ a ∈ t, a ∈ c

/-- Three pairwise orthogonal rays. -/
def B3 (x : V → E) (a b d : V) : Prop := ⟪x a, x b⟫_ℝ = 0 ∧ ⟪x a, x d⟫_ℝ = 0 ∧ ⟪x b, x d⟫_ℝ = 0

theorem B3.rot {a b d : V} (h : B3 x a b d) : B3 x b d a := ⟨h.2.2, symm0 h.1, symm0 h.2.1⟩
theorem B3.swap {a b d : V} (h : B3 x a b d) : B3 x a d b := ⟨h.2.1, h.1, symm0 h.2.2⟩

/-- A ray at a right angle to `p` whose direction is not in the closure. -/
def NewH (x : V → E) (p : E) (L : E ≃ₗᵢ[ℝ] E) (a : V) : Prop :=
  ⟪x a, p⟫_ℝ = 0 ∧ ∀ k ∈ horC, ¬Dir (x a) (L (cl k))

/-- `v` gets a 1: from the colouring `s` of the closure, or as one of the rays `T`, `M`. -/
def Hit (x : V → E) (L : E ≃ₗᵢ[ℝ] E) (s : ℕ) (T M : Set V) (v : V) : Prop :=
  v ∈ T ∨ v ∈ M ∨ ∃ i ∈ actC ∪ horC, s.testBit i = true ∧ Dir (x v) (L (cl i))

namespace Setup

/-- **Extending a colouring `s` of the closure** by at most one new active ray (`T`) and by new rays
`M` at a right angle to `p`. -/
theorem extend (h : Setup x p L) {s : ℕ} (hs : s ∈ fam) (T M : Set V) (T1 : ∀ u ∈ T, ∀ w ∈ T, u = w)
    (TN : ∀ u ∈ T, New x p L u) (TA : ∀ u ∈ T, Allowed L s (x u)) (MH : ∀ g ∈ M, NewH x p L g)
    (MT : ∀ g ∈ M, ∀ u ∈ T, ⟪x g, x u⟫_ℝ ≠ 0) (MM : ∀ g ∈ M, ∀ k ∈ M, ⟪x g, x k⟫_ℝ ≠ 0)
    (cov : ∀ a b d, New x p L b → New x p L d → B3 x a b d →
      Hit x L s T M a ∨ Hit x L s T M b ∨ Hit x L s T M d) : Colourable x := by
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
  refine ZeroV.colouring (p := p) (S := (fun i => L (cl i)) '' (famS s : Set ℕ) ∪ x '' T)
    (K := (fun i => L (cl i)) '' (famK s : Set ℕ) ∪ x '' M)
    ⟨h.hp0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ h.h0 h.hn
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

/-- One new ray that lies in every base with two new rays: fact 2 is enough. -/
theorem star (h : Setup x p L) {u : V} (hu : New x p L u)
    (hc : ∀ a b d, New x p L b → New x p L d → B3 x a b d → a = u ∨ b = u ∨ d = u) :
    Colourable x := by
  obtain ⟨s, hs, ha⟩ := h.allowed hu
  refine h.extend hs {u} ∅ (by rintro _ rfl _ rfl; rfl) (by rintro _ rfl; exact hu)
    (by rintro _ rfl; exact ha) (by simp) (by simp) (by simp) fun a b d hb hd g => ?_
  rcases hc a b d hb hd g with e | e | e
  exacts [Or.inl (Or.inl e), Or.inr (Or.inl (Or.inl e)), Or.inr (Or.inr (Or.inl e))]

/-- The third ray of a base with two new rays: new, in the closure, or a new ray at right angles to
`p`. -/
theorem cases3 (h : Setup x p L) {a b d : V} (hb : New x p L b) (g : B3 x a b d) :
    New x p L a ∨ (∃ i ∈ actC ∪ horC, Dir (x a) (L (cl i))) ∨ NewH x p L a := by
  by_cases ha : ⟪x a, p⟫_ℝ = 0
  · by_cases hk : ∃ k ∈ horC, Dir (x a) (L (cl k))
    · obtain ⟨k, hk, d⟩ := hk
      exact Or.inr (Or.inl ⟨k, Finset.mem_union_right _ hk, d⟩)
    · push Not at hk; exact Or.inr (Or.inr ⟨ha, hk⟩)
  · by_cases hac : InClosure x L a
    · obtain ⟨i, hi, d⟩ := hac
      exact Or.inr (Or.inl ⟨i, Finset.mem_union_left _ hi, d⟩)
    · exact Or.inl ⟨⟨ha, h.line_perp hb.1 (symm0 g.1)⟩, hac⟩

theorem ne_of (h : Setup x p L) {a b : V} (o : ⟪x a, x b⟫_ℝ = 0) : a ≠ b := by
  rintro rfl; exact h.h0 _ (inner_self_eq_zero.1 o)

/-- **Two disjoint pairs** `(i; v, w)`, `(j; y, z)`: the only bases with two new rays. -/
theorem disjoint_pairs (h : Setup x p L) {i j v w y z : V} (hv : New x p L v) (hw : New x p L w)
    (hy : New x p L y) (hi : ¬New x p L i) (hj : ¬New x p L j)
    (g1 : B3 x i v w) (g2 : B3 x j y z)
    (hc : ∀ a b d, New x p L b → New x p L d → B3 x a b d →
      (a = i ∧ (b = v ∧ d = w ∨ b = w ∧ d = v)) ∨ (a = j ∧ (b = y ∧ d = z ∨ b = z ∧ d = y))) :
    Colourable x := by
  have self : ∀ g, ⟪x g, x g⟫_ℝ ≠ 0 := fun g => inner_self_ne_zero.2 (h.h0 g)
  -- it is enough to hit `i` (or `v`, or `w`) and `j`
  have done : ∀ (s : ℕ) (T M : Set V), (Hit x L s T M i ∨ v ∈ T ∨ w ∈ T) → Hit x L s T M j →
      ∀ a b d, New x p L b → New x p L d → B3 x a b d →
      Hit x L s T M a ∨ Hit x L s T M b ∨ Hit x L s T M d := by
    intro s T M h1 h2 a b d hb hd g
    rcases hc a b d hb hd g with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, -⟩
    · rcases h1 with h1 | h1 | h1
      exacts [Or.inl h1, Or.inr (Or.inl (Or.inl h1)), Or.inr (Or.inr (Or.inl h1))]
    · rcases h1 with h1 | h1 | h1
      exacts [Or.inl h1, Or.inr (Or.inr (Or.inl h1)), Or.inr (Or.inl (Or.inl h1))]
    · exact Or.inl h2
  rcases (h.cases3 hv g1).resolve_left hi with ⟨k, hk, dk⟩ | hi'
  · rcases (h.cases3 hy g2).resolve_left hj with ⟨m, hm, dm⟩ | hj'
    · -- both old
      rcases h.fact4 hv hw g1.2.2 hk hm (symm0 ((dk.zero_iff _).1 g1.1))
        (symm0 ((dk.zero_iff _).1 g1.2.1)) with ⟨s, hs, s1, s2⟩ | ⟨s, hs, s1, s2⟩
      · exact h.extend hs ∅ ∅ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (done s _ _ (Or.inl (Or.inr (Or.inr ⟨k, hk, s1, dk⟩))) (Or.inr (Or.inr ⟨m, hm, s2, dm⟩)))
      · rcases s2 with s2 | s2
        · exact h.extend hs {v} ∅ (by rintro _ rfl _ rfl; rfl) (by rintro _ rfl; exact hv)
            (by rintro _ rfl; exact s2) (by simp) (by simp) (by simp)
            (done s _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr ⟨m, hm, s1, dm⟩)))
        · exact h.extend hs {w} ∅ (by rintro _ rfl _ rfl; rfl) (by rintro _ rfl; exact hw)
            (by rintro _ rfl; exact s2) (by simp) (by simp) (by simp)
            (done s _ _ (Or.inr (Or.inr rfl)) (Or.inr (Or.inr ⟨m, hm, s1, dm⟩)))
    · obtain ⟨s, hs, s1⟩ := (fam_one k hk).1
      exact h.extend hs ∅ {j} (by simp) (by simp) (by simp) (by rintro _ rfl; exact hj') (by simp)
        (by rintro _ rfl _ rfl; exact self _)
        (done s _ _ (Or.inl (Or.inr (Or.inr ⟨k, hk, s1, dk⟩))) (Or.inr (Or.inl rfl)))
  · rcases (h.cases3 hy g2).resolve_left hj with ⟨m, hm, dm⟩ | hj'
    · obtain ⟨s, hs, s1⟩ := (fam_one m hm).1
      exact h.extend hs ∅ {i} (by simp) (by simp) (by simp) (by rintro _ rfl; exact hi') (by simp)
        (by rintro _ rfl _ rfl; exact self _)
        (done s _ _ (Or.inl (Or.inr (Or.inl rfl))) (Or.inr (Or.inr ⟨m, hm, s1, dm⟩)))
    · by_cases hij : ⟪x i, x j⟫_ℝ = 0
      · -- choose `v` and `j`
        obtain ⟨s, hs, ha⟩ := h.allowed hv
        refine h.extend hs {v} {j} (by rintro _ rfl _ rfl; rfl) (by rintro _ rfl; exact hv)
          (by rintro _ rfl; exact ha) (by rintro _ rfl; exact hj') ?_
          (by rintro _ rfl _ rfl; exact self _) (done s _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)))
        rintro _ rfl _ rfl hjv
        obtain ⟨r, -, e⟩ := dir_perp (h.h0 i) (h.h0 _) hij (h.h0 _) h.hp0 (symm0 g1.1) (symm0 hjv)
          (symm0 hi'.1) (symm0 hj'.1)
        exact hv.1.2 r e
      · obtain ⟨s, hs, -⟩ := (fam_one 8 (by decide +kernel)).1
        refine h.extend hs ∅ {i, j} (by simp) (by simp) (by simp)
          (by rintro _ (rfl | rfl) <;> assumption) (by simp) ?_
          (done s _ _ (Or.inl (Or.inr (Or.inl (Or.inl rfl)))) (Or.inr (Or.inl (Or.inr rfl))))
        rintro _ (rfl | rfl) _ (rfl | rfl)
        exacts [self _, hij, fun g => hij (symm0 g), self _]

/-- **A path of three pairs** `(i; v, w)`, `(k; w, y)`, `(j; y, z)`. -/
theorem path (h : Setup x p L) {i j k v w y z : V} (hw : New x p L w)
    (hy : New x p L y) (hi : ¬New x p L i) (hj : ¬New x p L j) (hk : ¬New x p L k)
    (hvy : v ≠ y) (hwz : w ≠ z) (g1 : B3 x i v w) (g3 : B3 x k w y) (g2 : B3 x j y z)
    (hc : ∀ a b d, New x p L b → New x p L d → B3 x a b d →
      (a = i ∧ (b = v ∧ d = w ∨ b = w ∧ d = v)) ∨ (a = j ∧ (b = y ∧ d = z ∨ b = z ∧ d = y)) ∨
      (a = k ∧ (b = w ∧ d = y ∨ b = y ∧ d = w))) : Colourable x := by
  have self : ∀ g, ⟪x g, x g⟫_ℝ ≠ 0 := fun g => inner_self_ne_zero.2 (h.h0 g)
  have done : ∀ (s : ℕ) (T M : Set V), (Hit x L s T M i ∧ Hit x L s T M j ∧ Hit x L s T M k) ∨
      (Hit x L s T M i ∧ y ∈ T) ∨ (Hit x L s T M j ∧ w ∈ T) →
      ∀ a b d, New x p L b → New x p L d → B3 x a b d →
      Hit x L s T M a ∨ Hit x L s T M b ∨ Hit x L s T M d := by
    intro s T M h1 a b d hb hd g
    rcases h1 with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hc a b d hb hd g with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [Or.inl h1, Or.inl h2, Or.inl h3]
    · rcases hc a b d hb hd g with ⟨rfl, -⟩ | ⟨-, ⟨rfl, -⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, rfl⟩ | ⟨rfl, -⟩⟩
      exacts [Or.inl h1, Or.inr (Or.inl (Or.inl h2)), Or.inr (Or.inr (Or.inl h2)),
        Or.inr (Or.inr (Or.inl h2)), Or.inr (Or.inl (Or.inl h2))]
    · rcases hc a b d hb hd g with ⟨-, ⟨-, rfl⟩ | ⟨rfl, -⟩⟩ | ⟨rfl, -⟩ | ⟨-, ⟨rfl, -⟩ | ⟨-, rfl⟩⟩
      exacts [Or.inr (Or.inr (Or.inl h2)), Or.inr (Or.inl (Or.inl h2)), Or.inl h1,
        Or.inr (Or.inl (Or.inl h2)), Or.inr (Or.inr (Or.inl h2))]
  -- the centre `w` is not at a right angle to `j`, nor `y` to `i`
  have wj : ⟪x w, x j⟫_ℝ ≠ 0 := fun o => hwz
    (h.third (symm0 g2.1) g3.2.2 o (symm0 g2.2.2) (symm0 g2.2.1))
  have yi : ⟪x y, x i⟫_ℝ ≠ 0 := fun o => hvy
    (h.third (symm0 g1.2.1) g1.2.2 (symm0 g1.1) (symm0 g3.2.2) o)
  have useY : ∀ s ∈ fam, ∀ M : Set V, Allowed L s (x y) → (∀ g ∈ M, g = i ∧ NewH x p L i) →
      Hit x L s {y} M i → Colourable x := by
    intro s hs M ha hM h1
    exact h.extend hs {y} M (by rintro _ rfl _ rfl; rfl) (by rintro _ rfl; exact hy)
      (by rintro _ rfl; exact ha) (fun g hg => by obtain ⟨rfl, h2⟩ := hM g hg; exact h2)
      (by rintro g hg _ rfl; obtain ⟨rfl, -⟩ := hM g hg; exact fun o => yi (symm0 o))
      (fun g hg k hk => by obtain ⟨rfl, -⟩ := hM g hg; obtain ⟨rfl, -⟩ := hM k hk; exact self _)
      (done s _ _ (Or.inr (Or.inl ⟨h1, rfl⟩)))
  have useW : ∀ s ∈ fam, ∀ M : Set V, Allowed L s (x w) → (∀ g ∈ M, g = j ∧ NewH x p L j) →
      Hit x L s {w} M j → Colourable x := by
    intro s hs M ha hM h1
    exact h.extend hs {w} M (by rintro _ rfl _ rfl; rfl) (by rintro _ rfl; exact hw)
      (by rintro _ rfl; exact ha) (fun g hg => by obtain ⟨rfl, h2⟩ := hM g hg; exact h2)
      (by rintro g hg _ rfl; obtain ⟨rfl, -⟩ := hM g hg; exact fun o => wj (symm0 o))
      (fun g hg k hk => by obtain ⟨rfl, -⟩ := hM g hg; obtain ⟨rfl, -⟩ := hM k hk; exact self _)
      (done s _ _ (Or.inr (Or.inr ⟨h1, rfl⟩)))
  rcases (h.cases3 hw g1.swap).resolve_left hi with ⟨a, ha, da⟩ | hi'
  swap
  · obtain ⟨s, hs, h1⟩ := h.allowed hy
    exact useY s hs {i} h1 (by rintro _ rfl; exact ⟨rfl, hi'⟩) (Or.inr (Or.inl rfl))
  rcases (h.cases3 hy g2).resolve_left hj with ⟨b, hb, db⟩ | hj'
  swap
  · obtain ⟨s, hs, h1⟩ := h.allowed hw
    exact useW s hs {j} h1 (by rintro _ rfl; exact ⟨rfl, hj'⟩) (Or.inr (Or.inl rfl))
  have wa : ⟪x w, L (cl a)⟫_ℝ = 0 := symm0 ((da.zero_iff _).1 g1.2.1)
  have yb : ⟪x y, L (cl b)⟫_ℝ = 0 := symm0 ((db.zero_iff _).1 g2.1)
  have wb : ⟪x w, L (cl b)⟫_ℝ ≠ 0 := fun o => wj (symm0 ((db.zero_iff _).2 (symm0 o)))
  have ya : ⟪x y, L (cl a)⟫_ℝ ≠ 0 := fun o => yi (symm0 ((da.zero_iff _).2 (symm0 o)))
  -- `k` is an old label different from `i`, `j`, or a new direction at a right angle to `p`
  have kk := (h.cases3 hw g3).resolve_left hk
  have both : ∀ s ∈ fam, NewH x p L k → s.testBit a = true → s.testBit b = true → Colourable x := by
    intro s hs hk' s1 s2
    exact h.extend hs ∅ {k} (by simp) (by simp) (by simp) (by rintro _ rfl; exact hk') (by simp)
      (by rintro _ rfl _ rfl; exact self _)
      (done s _ _ (Or.inl ⟨Or.inr (Or.inr ⟨a, ha, s1, da⟩), Or.inr (Or.inr ⟨b, hb, s2, db⟩),
        Or.inr (Or.inl rfl)⟩))
  by_cases hbw : ∃ m ∈ actC ∪ horC, a ≠ m ∧ ⟪x w, L (cl m)⟫_ℝ = 0
  · by_cases hby : ∃ m ∈ actC ∪ horC, b ≠ m ∧ ⟪x y, L (cl m)⟫_ℝ = 0
    · obtain ⟨m, hm, m1, m2⟩ := hbw
      obtain ⟨n, hn, n1, n2⟩ := hby
      obtain ⟨s, hs, ⟨s1, s2⟩ | ⟨s1, s2⟩⟩ := h.fact3 hw hy g3.2.2 ha hb hm hn m1 n1 wa m2 yb n2 wb ya
      · exact useW s hs ∅ s2 (by simp) (Or.inr (Or.inr ⟨b, hb, s1, db⟩))
      · exact useY s hs ∅ s2 (by simp) (Or.inr (Or.inr ⟨a, ha, s1, da⟩))
    · push Not at hby
      have hk' : NewH x p L k := by
        rcases kk with ⟨m, hm, dm⟩ | hk'
        · exfalso
          have ym : ⟪x y, L (cl m)⟫_ℝ = 0 := symm0 ((dm.zero_iff _).1 g3.2.1)
          have hbm : b = m := by_contra fun g => hby m hm g ym
          subst hbm
          exact wb (symm0 ((dm.zero_iff _).1 g3.1))
        · exact hk'
      rcases h.small (v := y) ha hby with ⟨s, hs, s1, s2⟩ | ⟨s, hs, s1, s2⟩
      · exact both s hs hk' s2 s1
      · exact useY s hs ∅ s2 (by simp) (Or.inr (Or.inr ⟨a, ha, s1, da⟩))
  · push Not at hbw
    have hk' : NewH x p L k := by
      rcases kk with ⟨m, hm, dm⟩ | hk'
      · exfalso
        have wm : ⟪x w, L (cl m)⟫_ℝ = 0 := symm0 ((dm.zero_iff _).1 g3.1)
        have ham : a = m := by_contra fun g => hbw m hm g wm
        subst ham
        exact ya (symm0 ((dm.zero_iff _).1 g3.2.1))
      · exact hk'
    rcases h.small (v := w) hb hbw with ⟨s, hs, s1, s2⟩ | ⟨s, hs, s1, s2⟩
    · exact both s hs hk' s1 s2
    · exact useW s hs ∅ s2 (by simp) (Or.inr (Or.inr ⟨b, hb, s1, db⟩))

/-- No three new rays form a base. -/
def NoTri (x : V → E) (p : E) (L : E ≃ₗᵢ[ℝ] E) : Prop :=
  ∀ a b d, New x p L a → New x p L b → New x p L d → ¬B3 x a b d

/-- Four new rays `v, w, y, z` in two disjoint pairs, with a third pair `w`, `y`. -/
theorem four' (h : Setup x p L) (nt : NoTri x p L) {i j k v w y z : V} (hv : New x p L v)
    (hw : New x p L w) (hy : New x p L y) (hz : New x p L z) (g1 : B3 x i v w) (g2 : B3 x j y z)
    (g3 : B3 x k w y) (hvy : v ≠ y) (hwz : w ≠ z)
    (all : ∀ u, New x p L u → u = v ∨ u = w ∨ u = y ∨ u = z) : Colourable x := by
  refine h.path hw hy (fun g => nt _ _ _ g hv hw g1) (fun g => nt _ _ _ g hy hz g2)
    (fun g => nt _ _ _ g hw hy g3) hvy hwz g1 g3 g2 fun a b d hb hd g => ?_
  have vw := g1.2.2
  have yz := g2.2.2
  have wy := g3.2.2
  have n1 : ⟪x v, x y⟫_ℝ ≠ 0 := fun o => nt v w y hv hw hy ⟨vw, o, wy⟩
  have n2 : ⟪x w, x z⟫_ℝ ≠ 0 := fun o => nt w y z hw hy hz ⟨wy, o, yz⟩
  have n3 : ⟪x v, x z⟫_ℝ ≠ 0 := fun o => hvy (h.same (dir_perp' (h.h0 z)
    (fun r e => hwz (h.same ⟨r, by rintro rfl; exact h.h0 w (by rw [e, zero_smul]), e⟩))
    (h.h0 v) (h.h0 y) vw o (symm0 wy) yz))
  have t1 : ∀ {c}, B3 x c v w → c = i := fun g => h.third vw g.1 g.2.1 g1.1 g1.2.1
  have t2 : ∀ {c}, B3 x c y z → c = j := fun g => h.third yz g.1 g.2.1 g2.1 g2.2.1
  have t3 : ∀ {c}, B3 x c w y → c = k := fun g => h.third wy g.1 g.2.1 g3.1 g3.2.1
  rcases all b hb with rfl | rfl | rfl | rfl <;> rcases all d hd with rfl | rfl | rfl | rfl
  · exact absurd rfl (h.ne_of g.2.2)
  · exact Or.inl ⟨t1 g, Or.inl ⟨rfl, rfl⟩⟩
  · exact absurd g.2.2 n1
  · exact absurd g.2.2 n3
  · exact Or.inl ⟨t1 g.swap, Or.inr ⟨rfl, rfl⟩⟩
  · exact absurd rfl (h.ne_of g.2.2)
  · exact Or.inr (Or.inr ⟨t3 g, Or.inl ⟨rfl, rfl⟩⟩)
  · exact absurd g.2.2 n2
  · exact absurd (symm0 g.2.2) n1
  · exact Or.inr (Or.inr ⟨t3 g.swap, Or.inr ⟨rfl, rfl⟩⟩)
  · exact absurd rfl (h.ne_of g.2.2)
  · exact Or.inr (Or.inl ⟨t2 g, Or.inl ⟨rfl, rfl⟩⟩)
  · exact absurd (symm0 g.2.2) n3
  · exact absurd (symm0 g.2.2) n2
  · exact Or.inr (Or.inl ⟨t2 g.swap, Or.inr ⟨rfl, rfl⟩⟩)
  · exact absurd rfl (h.ne_of g.2.2)

/-- Four new rays in two disjoint pairs. -/
theorem four (h : Setup x p L) (nt : NoTri x p L) {i j v w y z : V} (hv : New x p L v)
    (hw : New x p L w) (hy : New x p L y) (hz : New x p L z) (g1 : B3 x i v w) (g2 : B3 x j y z)
    (vy : v ≠ y) (vz : v ≠ z) (wy : w ≠ y) (wz : w ≠ z)
    (all : ∀ u, New x p L u → u = v ∨ u = w ∨ u = y ∨ u = z) : Colourable x := by
  by_cases c1 : ∃ k, B3 x k w y
  · obtain ⟨k, g3⟩ := c1
    exact h.four' nt hv hw hy hz g1 g2 g3 vy wz all
  by_cases c2 : ∃ k, B3 x k w z
  · obtain ⟨k, g3⟩ := c2
    exact h.four' nt hv hw hz hy g1 g2.swap g3 vz wy fun u hu => by
      rcases all u hu with e | e | e | e <;> simp [e]
  by_cases c3 : ∃ k, B3 x k v y
  · obtain ⟨k, g3⟩ := c3
    exact h.four' nt hw hv hy hz g1.swap g2 g3 wy vz fun u hu => by
      rcases all u hu with e | e | e | e <;> simp [e]
  by_cases c4 : ∃ k, B3 x k v z
  · obtain ⟨k, g3⟩ := c4
    exact h.four' nt hw hv hz hy g1.swap g2.swap g3 wz vy fun u hu => by
      rcases all u hu with e | e | e | e <;> simp [e]
  push Not at c1 c2 c3 c4
  refine h.disjoint_pairs hv hw hy (fun g => nt _ _ _ g hv hw g1) (fun g => nt _ _ _ g hy hz g2) g1 g2
    fun a b d hb hd g => ?_
  have t1 : ∀ {c}, B3 x c v w → c = i := fun g => h.third g1.2.2 g.1 g.2.1 g1.1 g1.2.1
  have t2 : ∀ {c}, B3 x c y z → c = j := fun g => h.third g2.2.2 g.1 g.2.1 g2.1 g2.2.1
  rcases all b hb with rfl | rfl | rfl | rfl <;> rcases all d hd with rfl | rfl | rfl | rfl
  · exact absurd rfl (h.ne_of g.2.2)
  · exact Or.inl ⟨t1 g, Or.inl ⟨rfl, rfl⟩⟩
  · exact absurd g (c3 a)
  · exact absurd g (c4 a)
  · exact Or.inl ⟨t1 g.swap, Or.inr ⟨rfl, rfl⟩⟩
  · exact absurd rfl (h.ne_of g.2.2)
  · exact absurd g (c1 a)
  · exact absurd g (c2 a)
  · exact absurd g.swap (c3 a)
  · exact absurd g.swap (c1 a)
  · exact absurd rfl (h.ne_of g.2.2)
  · exact Or.inr ⟨t2 g, Or.inl ⟨rfl, rfl⟩⟩
  · exact absurd g.swap (c4 a)
  · exact absurd g.swap (c2 a)
  · exact Or.inr ⟨t2 g.swap, Or.inr ⟨rfl, rfl⟩⟩
  · exact absurd rfl (h.ne_of g.2.2)

/-- **At most four new rays: a colouring.** -/
theorem few (h : Setup x p L) (N : Finset V) (hN : ∀ v, New x p L v → v ∈ N) (hc : N.card ≤ 4) :
    Colourable x := by
  classical
  by_cases tri : ∃ a b d, New x p L a ∧ New x p L b ∧ New x p L d ∧ B3 x a b d
  · obtain ⟨a, b, d, ha, hb, hd, g⟩ := tri
    let t : Finset V := {a, b, d}
    have ht : ∀ u, u ∈ t ↔ u = a ∨ u = b ∨ u = d := fun u => by simp [t]
    have tN : t ⊆ N := by
      intro u hu; rcases (ht u).1 hu with rfl | rfl | rfl <;> exact hN _ ‹_›
    have t3 : t.card = 3 := Finset.card_eq_three.2 ⟨a, b, d, h.ne_of g.1, h.ne_of g.2.1, h.ne_of g.2.2, rfl⟩
    have out : ∀ u w, New x p L u → New x p L w → u ∉ t → w ∉ t → u = w := by
      intro u w hu hw ut wt
      have : (N \ t).card ≤ 1 := by rw [Finset.card_sdiff_of_subset tN]; omega
      exact Finset.card_le_one.1 this u (Finset.mem_sdiff.2 ⟨hN u hu, ut⟩) w
        (Finset.mem_sdiff.2 ⟨hN w hw, wt⟩)
    -- what is at right angles to two rays of the triple is the third
    have close : ∀ u w q, u ∈ t → w ∈ t → u ≠ w → ⟪x q, x u⟫_ℝ = 0 → ⟪x q, x w⟫_ℝ = 0 →
        q ∈ t ∧ ∀ r ∈ t, r = u ∨ r = w ∨ r = q := by
      have e1 : ∀ q, ⟪x q, x b⟫_ℝ = 0 → ⟪x q, x d⟫_ℝ = 0 → q = a :=
        fun q o o' => h.third g.2.2 o o' g.1 g.2.1
      have e2 : ∀ q, ⟪x q, x a⟫_ℝ = 0 → ⟪x q, x d⟫_ℝ = 0 → q = b :=
        fun q o o' => h.third g.2.1 o o' (symm0 g.1) g.2.2
      have e3 : ∀ q, ⟪x q, x a⟫_ℝ = 0 → ⟪x q, x b⟫_ℝ = 0 → q = d :=
        fun q o o' => h.third g.1 o o' (symm0 g.2.1) (symm0 g.2.2)
      intro u w q hu hw huw o o'
      simp only [ht] at hu hw ⊢
      rcases hu with hu | hu | hu <;> rcases hw with hw | hw | hw <;> rw [hu] at o huw ⊢ <;>
        rw [hw] at o' huw ⊢
      · exact absurd rfl huw
      · rw [e3 q o o']; exact ⟨by simp, by tauto⟩
      · rw [e2 q o o']; exact ⟨by simp, by tauto⟩
      · rw [e3 q o' o]; exact ⟨by simp, by tauto⟩
      · exact absurd rfl huw
      · rw [e1 q o o']; exact ⟨by simp, by tauto⟩
      · rw [e2 q o' o]; exact ⟨by simp, by tauto⟩
      · rw [e1 q o' o]; exact ⟨by simp, by tauto⟩
      · exact absurd rfl huw
    have newt : ∀ u ∈ t, New x p L u := by
      intro u hu; rcases (ht u).1 hu with rfl | rfl | rfl <;> assumption
    by_cases ex : ∃ a' b' d', New x p L d' ∧ b' ∈ t ∧ d' ∉ t ∧ B3 x a' b' d'
    · obtain ⟨a', b', d', hd', bt, dt, g'⟩ := ex
      have mix : ∀ u w, u ∈ t → w ∉ t → New x p L w → ⟪x u, x w⟫_ℝ = 0 → u = b' := by
        intro u w hu hw nw o
        obtain rfl := out w d' nw hd' hw dt
        by_contra hne
        exact hw (close u b' w hu bt hne (symm0 o) (symm0 g'.2.2)).1
      refine h.star (newt b' bt) fun a2 b2 d2 hb2 hd2 g2 => ?_
      by_cases h1 : b2 ∈ t <;> by_cases h2 : d2 ∈ t
      · have := (close b2 d2 a2 h1 h2 (h.ne_of g2.2.2) g2.1 g2.2.1).2 b' bt
        rcases this with e | e | e <;> simp [e]
      · exact Or.inr (Or.inl (mix b2 d2 h1 h2 hd2 g2.2.2))
      · exact Or.inr (Or.inr (mix d2 b2 h2 h1 hb2 (symm0 g2.2.2)))
      · exact absurd (out b2 d2 hb2 hd2 h1 h2) (h.ne_of g2.2.2)
    · push Not at ex
      refine h.star ha fun a2 b2 d2 hb2 hd2 g2 => ?_
      by_cases h1 : b2 ∈ t <;> by_cases h2 : d2 ∈ t
      · have := (close b2 d2 a2 h1 h2 (h.ne_of g2.2.2) g2.1 g2.2.1).2 a (by simp [t])
        rcases this with e | e | e <;> simp [e]
      · exact absurd g2 (ex a2 b2 d2 hd2 h1 h2)
      · exact absurd g2.swap (ex a2 d2 b2 hb2 h2 h1)
      · exact absurd (out b2 d2 hb2 hd2 h1 h2) (h.ne_of g2.2.2)
  have nt : NoTri x p L := fun a b d ha hb hd g => tri ⟨a, b, d, ha, hb, hd, g⟩
  by_cases edge : ∃ i v w, New x p L v ∧ New x p L w ∧ B3 x i v w
  swap
  · push Not at edge
    obtain ⟨s, hs, -⟩ := (fam_one 8 (by decide +kernel)).1
    exact h.extend hs ∅ ∅ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      fun a b d hb hd g => absurd g (edge a b d hb hd)
  obtain ⟨i, v, w, hv, hw, g⟩ := edge
  -- two disjoint pairs are enough
  have fin : ∀ i j v w y z, New x p L v → New x p L w → New x p L y → New x p L z → B3 x i v w →
      B3 x j y z → v ≠ y → v ≠ z → w ≠ y → w ≠ z → Colourable x := by
    intro i j v w y z hv hw hy hz g1 g2 vy vz wy wz
    refine h.four nt hv hw hy hz g1 g2 vy vz wy wz fun u hu => ?_
    have h4 : ({v, w, y, z} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h.ne_of g1.2.2, vy, vz]),
        Finset.card_insert_of_notMem (by simp [wy, wz]), Finset.card_pair (h.ne_of g2.2.2)]
    have hsub : ({v, w, y, z} : Finset V) ⊆ N := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> exact hN _ ‹_›
    have := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hu := hN u hu
    rw [← this] at hu
    simpa using hu
  by_cases s1 : ∀ a b d, New x p L b → New x p L d → B3 x a b d → a = v ∨ b = v ∨ d = v
  · exact h.star hv s1
  by_cases s2 : ∀ a b d, New x p L b → New x p L d → B3 x a b d → a = w ∨ b = w ∨ d = w
  · exact h.star hw s2
  push Not at s1 s2
  obtain ⟨a1, b1, d1, hb1, hd1, g1, -, n1, m1⟩ := s1
  obtain ⟨a2, b2, d2, hb2, hd2, g2, -, n2, m2⟩ := s2
  by_cases c1 : b1 = w ∨ d1 = w
  swap
  · push Not at c1
    exact fin i a1 v w b1 d1 hv hw hb1 hd1 g g1 n1.symm m1.symm c1.1.symm c1.2.symm
  by_cases c2 : b2 = v ∨ d2 = v
  swap
  · push Not at c2
    exact fin i a2 v w b2 d2 hv hw hb2 hd2 g g2 c2.1.symm c2.2.symm n2.symm m2.symm
  -- a pair at `w` and a pair at `v`
  obtain ⟨u, hu, gu, uv⟩ : ∃ u, New x p L u ∧ B3 x a1 w u ∧ u ≠ v := by
    rcases c1 with rfl | rfl
    exacts [⟨d1, hd1, g1, m1⟩, ⟨b1, hb1, g1.swap, n1⟩]
  obtain ⟨q, hq, gq, qw⟩ : ∃ q, New x p L q ∧ B3 x a2 v q ∧ q ≠ w := by
    rcases c2 with rfl | rfl
    exacts [⟨d2, hd2, g2, m2⟩, ⟨b2, hb2, g2.swap, n2⟩]
  refine fin a1 a2 w u v q hw hu hv hq gu gq (h.ne_of g.2.2).symm qw.symm uv ?_
  rintro rfl
  exact nt v w u hv hw hu ⟨g.2.2, gq.2.2, gu.2.2⟩

end Setup

/-- **Theorem of 030b** (real rays).  In a Kochen-Specker system that contains the fifteen rays of the
example, for a direction `p`, at least five active rays are outside the closure: the 26 directions
`L (cl i)`, `i ∈ actC`.  No hypothesis about an enumeration; the system may be infinite and `p` need not
be a ray of it. -/
theorem five_outside (hx : IsKS x) {l : ℕ → V} (hP : Placement (fun i => x (l i)) p) :
    ∃ L : E ≃ₗᵢ[ℝ] E, (∀ i ∈ actives, Dir (x (l i)) (L (ex i))) ∧ Dir p (L (ex 19)) ∧
      5 ≤ {v | Active x p v ∧ ¬InClosure x L v}.encard := by
  obtain ⟨L, hL, hp⟩ := hP.isExample
  refine ⟨L, hL, hp, ?_⟩
  by_contra hlt
  have hlt : {v | Active x p v ∧ ¬InClosure x L v}.encard < 4 + 1 := by
    rw [not_le] at hlt; exact lt_of_lt_of_eq hlt (by norm_num)
  have h4 : {v | Active x p v ∧ ¬InClosure x L v}.encard ≤ 4 := Order.le_of_lt_add_one hlt
  have hfin : {v | Active x p v ∧ ¬InClosure x L v}.Finite := Set.finite_of_encard_le_coe h4
  have h : Setup x p L := ⟨hx.ne_zero, hx.not_parallel, hP.state, by rw [cl_ex (by norm_num)]; exact hp⟩
  obtain ⟨c, hc, hm⟩ := h.few hfin.toFinset (fun v hv => hfin.mem_toFinset.2 hv) (by
    rw [hfin.encard_eq_coe_toFinset_card] at h4; exact_mod_cast h4)
  obtain ⟨t, ht, hn⟩ := (ghz_of_isKS hx hP.state).no_choice c hc
  obtain ⟨a, ha, hac⟩ := hm t ht
  exact hn a ha hac

/-- **Twenty active rays** in a Kochen-Specker system that contains the example. -/
theorem twenty_active [Fintype V] (hx : IsKS x) {l : ℕ → V} (hP : Placement (fun i => x (l i)) p)
    (hact : ∀ i ∈ actives, Active x p (l i)) [Fintype {w // Active x p w}] :
    20 ≤ Fintype.card {w // Active x p w} := by
  classical
  obtain ⟨L, hL, -, h5⟩ := five_outside hx hP
  have hinj : Set.InjOn l (actives : Set ℕ) := by
    intro i hi j hj e
    by_contra hne
    exact hP.not_parallel i hi j hj hne 1 (by rw [one_smul]; exact congrArg x e.symm)
  set F := Finset.univ.filter fun v => Active x p v ∧ ¬InClosure x L v with hF
  have hF5 : 5 ≤ F.card := by
    have : {v | Active x p v ∧ ¬InClosure x L v} = (F : Set V) := by ext v; simp [hF]
    rw [this, Set.encard_coe_eq_coe_finsetCard] at h5; exact_mod_cast h5
  have hd : Disjoint (actives.image l) F := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
    exact (Finset.mem_filter.1 hv').2.2 (inClosure_of hi (hL i hi))
  have h15 : (actives.image l).card = 15 := by
    rw [Finset.card_image_of_injOn hinj]; decide
  rw [Fintype.card_subtype]
  calc 20 ≤ (actives.image l).card + F.card := by omega
    _ = (actives.image l ∪ F).card := (Finset.card_union_of_disjoint hd).symm
    _ ≤ _ := Finset.card_le_card fun v hv => by
      rcases Finset.mem_union.1 hv with hv | hv
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hact i hi⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).2.1⟩

open Classical in
/-- **The degree bound of 030b**: `deg v ≤ n - 21` for a ray `v` whose active rays contain the
example. -/
theorem degree_add_21_le [Fintype V] (hx : IsKS x) (v : V) {l : ℕ → V}
    (hP : Placement (fun i => x (l i)) (x v)) (hact : ∀ i ∈ actives, Active x (x v) (l i)) :
    (orthGraph x).degree v + 21 ≤ Fintype.card V := by
  have h1 := twenty_active hx hP hact
  have h2 := card_active_add_degree hx.not_parallel v
  omega

end SeventeenActive
