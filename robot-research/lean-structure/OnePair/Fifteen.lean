import OnePair.Pairs
import OnePair.Statement

/-! # The pointed fifteen and at most two active rays more (math-model 051d, section 2A) -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive EighteenActive ForcedOne

namespace OnePair

variable {V : Type} {x : V → E} {p : E} {L : E ≃ₗᵢ[ℝ] E}

/-- A colouring in which each horizontal ray at a right angle to `m` or to `m'` is 0. -/
def Both (x : V → E) (p m m' : E) : Prop :=
  ∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) ∧ (∀ t ∈ bases x, ∃ a ∈ t, a ∈ c) ∧
    ∀ v, ⟪x v, p⟫_ℝ = 0 → ⟪x v, m⟫_ℝ = 0 ∨ ⟪x v, m'⟫_ℝ = 0 → v ∉ c

theorem TwoDir.symm {m m' : E} (h : TwoDir p m m') : TwoDir p m' m :=
  ⟨h.right_ne, h.left_ne, h.right, h.left, fun e => h.apart (symm0 e), fun d => h.lines d.symm⟩
theorem Both.symm {m m' : E} (h : Both x p m m') : Both x p m' m := by
  obtain ⟨c, c1, c2, c3⟩ := h; exact ⟨c, c1, c2, fun v hv e => c3 v hv e.symm⟩

/-- **Two rays more at 0** (after `ForcedOne.zeroV_prescribe`). -/
theorem zeroV_both {S K : Set E} (h : ZeroV x p S K) (h0 : ∀ v, x v ≠ 0) (hn : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v)
    (hK : ∀ k ∈ K, k ≠ 0) {m m' : E} (hm : TwoDir p m m') (hS : ∀ s ∈ S, ⟪m, s⟫_ℝ ≠ 0) (hS' : ∀ s ∈ S, ⟪m', s⟫_ℝ ≠ 0)
    (hK1 : ∀ k ∈ K, ⟪m, k⟫_ℝ ≠ 0) (hK2 : ∀ k ∈ K, ⟪m', k⟫_ℝ ≠ 0) : Both x p m m' := by
  have z : ZeroV x p S (insert m (insert m' K)) := by
    refine ⟨h.state, h.active, ?_, h.ss, ?_, ?_, h.blocked, ?_⟩
    · rintro k (rfl | rfl | hk); exacts [hm.left, hm.right, h.hor k hk]
    · rintro u hu k (rfl | rfl | hk); exacts [hS u hu, hS' u hu, h.sk u hu k hk]
    · rintro k (rfl | rfl | hk) l (rfl | rfl | hl) hd
      exacts [absurd (Dir.refl _) hd, hm.apart, hK1 l hl, fun e => hm.apart (symm0 e), absurd (Dir.refl _) hd, hK2 l hl,
        fun e => hK1 k hk (symm0 e), fun e => hK2 k hk (symm0 e), h.kk k hk l hl hd]
    · intro a b d hb hd h1 h2 h3
      obtain ⟨v, hv, u, hu, du⟩ := h.cover a b d hb hd h1 h2 h3
      exact ⟨v, hv, u, hu.imp_right fun h => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h), du⟩
  obtain ⟨c, c1, c2, c3⟩ := zeroV_colouring z h0 hn
    (by rintro k (rfl | rfl | hk); exacts [hm.left_ne, hm.right_ne, hK k hk])
  refine ⟨c, c1, c2, fun v hv hvm hvc => ?_⟩
  rcases hvm with e | e
  · exact c3 v hvc hv m (Set.mem_insert _ _) e
  · exact c3 v hvc hv m' (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) e

/-- `ForcedOne.extendV` for any colouring `s` of the closure (its proof, for `Cs s` in place of `s ∈ fam`). -/
theorem extendC (h : Setup x p L) {s : ℕ} (hs : Cs s) (T M : Set V) (T1 : ∀ u ∈ T, ∀ w ∈ T, u = w)
    (TN : ∀ u ∈ T, New x p L u) (TA : ∀ u ∈ T, Allowed L s (x u)) (MH : ∀ g ∈ M, NewH x p L g)
    (MT : ∀ g ∈ M, ∀ u ∈ T, ⟪x g, x u⟫_ℝ ≠ 0) (MM : ∀ g ∈ M, ∀ k ∈ M, ⟪x g, x k⟫_ℝ ≠ 0)
    (cov : ∀ a b d, New x p L b → New x p L d → B3 x a b d →
      Hit x L s T M a ∨ Hit x L s T M b ∨ Hit x L s T M d) :
    ZeroV x p ((fun i => L (cl i)) '' (famS s : Set ℕ) ∪ x '' T) ((fun i => L (cl i)) '' (famK s : Set ℕ) ∪ x '' M) := by
  have good := hs.1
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
    have hms := hK m (hs.2 i hi k hk o m hm o')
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

/-- The colouring `s` gives `m` a 1, if `m` is a label of the closure. -/
def In (L : E ≃ₗᵢ[ℝ] E) (s : ℕ) (m : E) : Prop := ∀ j ∈ horC, Dir m (L (cl j)) → s.testBit j = true

theorem lA {i : ℕ} (h : i ∈ actC) : i ∈ actC ∪ horC := Finset.mem_union_left _ h
theorem lH {i : ℕ} (h : i ∈ horC) : i ∈ actC ∪ horC := Finset.mem_union_right _ h

/-- A direction that `s` gives a 1, or that is no label, is at a right angle to no 1 of `s`. -/
theorem in_ok (h : Setup x p L) {s : ℕ} (hs : Cs s) {m : E} (hm : m ≠ 0) (hmp : ⟪m, p⟫_ℝ = 0) (hj : In L s m) :
    (∀ i ∈ famS s, ⟪m, L (cl i)⟫_ℝ ≠ 0) ∧ ∀ i ∈ famK s, ⟪m, L (cl i)⟫_ℝ ≠ 0 := by
  obtain ⟨side, mate⟩ := side_mate h
  have zz := hs.1.zero (fun i hi => h.X0 hi) (fun i hi j hj => h.XX hi hj) h.hp
  have mS : ∀ j ∈ horC, Dir m (L (cl j)) → j ∈ famK s := fun j hjh d => Finset.mem_filter.2 ⟨hjh, hj j hjh d⟩
  constructor
  · intro i hi e
    obtain ⟨k, hk, -, dk⟩ := side i (Finset.mem_filter.1 hi).1 m hm hmp e
    exact zz.sk i hi k (mS k hk dk) ((dk.zero_iff _).1 e)
  · intro i hi e
    obtain ⟨k, hk, -, dk⟩ := mate i (Finset.mem_filter.1 hi).1 m hm hmp e
    have e := (dk.zero_iff _).1 e
    by_cases hki : k = i
    · subst hki; exact zz.ne k hi (inner_self_eq_zero.1 e)
    · exact zz.kk k (mS k hk dk) i hi hki e

theorem in_of (h : Setup x p L) {s j : ℕ} (hj : j ∈ horC) {m : E} (d : Dir m (L (cl j))) (h1 : s.testBit j = true) :
    In L s m := by
  intro k hk dk
  by_cases e : j = k
  · exact e ▸ h1
  · exact absurd (d.symm.trans dk) (h.XD (lH hj) (lH hk) e)

theorem in_out {s : ℕ} {m : E} (hm : ∀ j ∈ horC, ¬Dir m (L (cl j))) : In L s m := fun j hj d => absurd d (hm j hj)

/-- Some colouring gives both a 1. -/
theorem in_both (h : Setup x p L) {m m' : E} (hm : TwoDir p m m') : ∃ s ∈ fam27, In L s m ∧ In L s m' := by
  by_cases h1 : ∃ j ∈ horC, Dir m (L (cl j)) <;> by_cases h2 : ∃ j ∈ horC, Dir m' (L (cl j))
  · obtain ⟨j, hj, dj⟩ := h1
    obtain ⟨k, hk, dk⟩ := h2
    obtain ⟨s, hs, s1, s2⟩ := both_one j hj k hk (by
      rw [← Bool.not_eq_true, ← h.XX (lab_lt (lH hj)) (lab_lt (lH hk)), ← dj.inner dk]; exact hm.apart)
    exact ⟨s, hs, in_of h hj dj s1, in_of h hk dk s2⟩
  · push Not at h2
    obtain ⟨j, hj, dj⟩ := h1
    obtain ⟨s, hs, s1⟩ := one27 j (lH hj)
    exact ⟨s, hs, in_of h hj dj s1, in_out h2⟩
  · push Not at h1
    obtain ⟨j, hj, dj⟩ := h2
    obtain ⟨s, hs, s1⟩ := one27 j (lH hj)
    exact ⟨s, hs, in_out h1, in_of h hj dj s1⟩
  · push Not at h1 h2
    obtain ⟨s, hs, -⟩ := one27 8 (by decide +kernel)
    exact ⟨s, hs, in_out h1, in_out h2⟩

/-- **How a colouring with both prescriptions is made**: a colouring `s` of the closure, new active rays `T` (at most one)
and new horizontal rays `M`. -/
theorem both_of (h : Setup x p L) {m m' : E} (hm : TwoDir p m m') {s : ℕ} (hs : s ∈ fam27) (s1 : In L s m) (s2 : In L s m')
    (T M : Set V) (T1 : ∀ u ∈ T, ∀ w ∈ T, u = w) (TN : ∀ u ∈ T, New x p L u) (TA : ∀ u ∈ T, Allowed L s (x u))
    (MH : ∀ g ∈ M, NewH x p L g) (MT : ∀ g ∈ M, ∀ u ∈ T, ⟪x g, x u⟫_ℝ ≠ 0) (MM : ∀ g ∈ M, ∀ k ∈ M, ⟪x g, x k⟫_ℝ ≠ 0)
    (cov : ∀ a b d, New x p L b → New x p L d → B3 x a b d → Hit x L s T M a ∨ Hit x L s T M b ∨ Hit x L s T M d)
    (mT : ∀ t ∈ T, ⟪m, x t⟫_ℝ ≠ 0) (mT' : ∀ t ∈ T, ⟪m', x t⟫_ℝ ≠ 0) (mM : ∀ t ∈ M, ⟪m, x t⟫_ℝ ≠ 0)
    (mM' : ∀ t ∈ M, ⟪m', x t⟫_ℝ ≠ 0) : Both x p m m' := by
  have cs := fam27_cs hs
  have z := extendC h cs T M T1 TN TA MH MT MM cov
  have zz := cs.1.zero (fun i hi => h.X0 hi) (fun i hi j hj => h.XX hi hj) h.hp
  obtain ⟨a1, a2⟩ := in_ok h cs hm.left_ne hm.left s1
  obtain ⟨b1, b2⟩ := in_ok h cs hm.right_ne hm.right s2
  refine zeroV_both z h.h0 h.hn ?_ hm ?_ ?_ ?_ ?_
  · rintro _ (⟨k, hk, rfl⟩ | ⟨t, -, rfl⟩); exacts [zz.ne k hk, h.h0 t]
  · rintro _ (⟨k, hk, rfl⟩ | ⟨t, ht, rfl⟩); exacts [a1 k hk, mT t ht]
  · rintro _ (⟨k, hk, rfl⟩ | ⟨t, ht, rfl⟩); exacts [b1 k hk, mT' t ht]
  · rintro _ (⟨k, hk, rfl⟩ | ⟨t, ht, rfl⟩); exacts [a2 k hk, mM t ht]
  · rintro _ (⟨k, hk, rfl⟩ | ⟨t, ht, rfl⟩); exacts [b2 k hk, mM' t ht]

/-- **No base with two new active rays: no exception.** -/
theorem both_of_lonely (h : Setup x p L) (hB : ∀ a b d, New x p L b → New x p L d → ¬B3 x a b d) {m m' : E}
    (hm : TwoDir p m m') : Both x p m m' := by
  obtain ⟨s, hs, s1, s2⟩ := in_both h hm
  exact both_of h hm hs s1 s2 ∅ ∅ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun a b d hb hd g => absurd g (hB a b d hb hd)) (by simp) (by simp) (by simp) (by simp)

/-- `u` is the only new neighbour of old rays: it has no old neighbour but `i`. -/
def Only (x : V → E) (L : E ≃ₗᵢ[ℝ] E) (u : V) (i : ℕ) : Prop := ∀ k ∈ actC ∪ horC, ⟪x u, L (cl k)⟫_ℝ = 0 → k = i

/-- Two horizontal directions at right angles to the same direction off the line of `p`. -/
theorem dir_of_perp (hp : p ≠ 0) {m k u : E} (hu : ∀ r : ℝ, u ≠ r • p) (hm : m ≠ 0) (hk : k ≠ 0) (mp : ⟪m, p⟫_ℝ = 0)
    (kp : ⟪k, p⟫_ℝ = 0) (mu : ⟪m, u⟫_ℝ = 0) (ku : ⟪k, u⟫_ℝ = 0) : Dir m k :=
  dir_perp' hp hu hm hk mu mp ku kp

end OnePair
