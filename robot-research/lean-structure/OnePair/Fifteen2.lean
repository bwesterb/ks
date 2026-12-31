import OnePair.Fifteen

/-! # The pointed fifteen and two active rays more in one base: at most one exceptional pair -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive EighteenActive ForcedOne

namespace OnePair

variable {V : Type} {x : V → E} {p : E} {L : E ≃ₗᵢ[ℝ] E}

theorem atMostOne_of {R : E → E → Prop} (q r : E) (H : ∀ m m', TwoDir p m m' → ¬R m m' →
    Dir m q ∧ Dir m' r ∨ Dir m r ∧ Dir m' q) : AtMostOne p R := by
  intro m m' k k' h1 h2 n1 n2
  rcases H m m' h1 n1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases H k k' h2 n2 with ⟨c, d⟩ | ⟨c, d⟩
  exacts [Or.inl ⟨a.trans c.symm, b.trans d.symm⟩, Or.inr ⟨a.trans d.symm, b.trans c.symm⟩,
    Or.inr ⟨a.trans d.symm, b.trans c.symm⟩, Or.inl ⟨a.trans c.symm, b.trans d.symm⟩]

theorem cr_ne (hp : p ≠ 0) {u : E} (hu : ∀ r : ℝ, u ≠ r • p) : cr p u ≠ 0 := by
  intro e
  obtain ⟨r, hr⟩ := par_of_cr hp e
  exact hu r hr

theorem outs_full : outs.all (fun b => Nat.beq (Nat.land b.nb full) b.nb) = true := by decide +kernel

/-- The neighbours of a listed ray are active or horizontal labels. -/
theorem nb_lab {b : Out} (hb : b ∈ outs) {i : ℕ} (h : b.nb.testBit i = true) : i ∈ actC ∪ horC := by
  have e : b.nb &&& full = b.nb := Nat.eq_of_beq_eq_true (List.all_eq_true.1 outs_full b hb)
  rw [← e, Nat.testBit_and, Bool.and_eq_true] at h
  have h := h.2
  have lt : i < 53 := by
    by_contra hn
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide +kernel : full < 2 ^ 53) (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
    exact absurd h (by decide)
  exact (by decide +kernel : ∀ i ∈ Finset.range 53, full.testBit i = true → i ∈ actC ∪ horC) i (Finset.mem_range.2 lt) h

/-- A base `a, b, d` with the new active rays `b`, `d`, and the colourings that it admits. -/
structure Two2 (x : V → E) (p : E) (L : E ≃ₗᵢ[ℝ] E) (a b d : V) : Prop where
  set : Setup x p L
  nb : New x p L b
  nd : New x p L d
  base : B3 x a b d
  /-- One of the three gets a 1: that is all. -/
  cov : ∀ (T M : Set V) (s : ℕ), Hit x L s T M a ∨ Hit x L s T M b ∨ Hit x L s T M d →
    ∀ a' b' d', New x p L b' → New x p L d' → B3 x a' b' d' → Hit x L s T M a' ∨ Hit x L s T M b' ∨ Hit x L s T M d'

namespace Two2

variable {a b d : V}

theorem swap (h : Two2 x p L a b d) : Two2 x p L a d b :=
  ⟨h.set, h.nd, h.nb, h.base.swap, fun T M s hh => h.cov T M s (hh.imp_right Or.symm)⟩

/-- `a` is an old ray at 1. -/
theorem use_old (h : Two2 x p L a b d) {i : ℕ} (hi : i ∈ actC ∪ horC) (di : Dir (x a) (L (cl i))) {m m' : E}
    (hm : TwoDir p m m') {s : ℕ} (hs : s ∈ fam27) (s1 : In L s m) (s2 : In L s m') (s3 : s.testBit i = true) : Both x p m m' :=
  both_of h.set hm hs s1 s2 ∅ ∅ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (h.cov ∅ ∅ s (Or.inl (Or.inr (Or.inr ⟨i, hi, s3, di⟩)))) (by simp) (by simp) (by simp) (by simp)

/-- `b` gets a 1. -/
theorem use_new (h : Two2 x p L a b d) {m m' : E} (hm : TwoDir p m m') {s : ℕ} (hs : s ∈ fam27) (s1 : In L s m)
    (s2 : In L s m') (s3 : Allowed L s (x b)) (h1 : ⟪m, x b⟫_ℝ ≠ 0) (h2 : ⟪m', x b⟫_ℝ ≠ 0) : Both x p m m' :=
  both_of h.set hm hs s1 s2 {b} ∅ (by rintro _ rfl _ rfl; rfl) (by rintro _ rfl; exact h.nb) (by rintro _ rfl; exact s3)
    (by simp) (by simp) (by simp) (h.cov {b} ∅ s (Or.inr (Or.inl (Or.inl rfl)))) (by rintro _ rfl; exact h1)
    (by rintro _ rfl; exact h2) (by simp) (by simp)

/-- `a` is a new horizontal ray and gets a 1. -/
theorem use_hor (h : Two2 x p L a b d) (ha : NewH x p L a) {m m' : E} (hm : TwoDir p m m') (h1 : ⟪m, x a⟫_ℝ ≠ 0)
    (h2 : ⟪m', x a⟫_ℝ ≠ 0) : Both x p m m' := by
  obtain ⟨s, hs, s1, s2⟩ := in_both h.set hm
  exact both_of h.set hm hs s1 s2 ∅ {a} (by simp) (by simp) (by simp) (by rintro _ rfl; exact ha) (by simp)
    (by rintro _ rfl _ rfl; exact inner_self_ne_zero.2 (h.set.h0 _)) (h.cov ∅ {a} s (Or.inl (Or.inr (Or.inl rfl)))) (by simp)
    (by simp) (by rintro _ rfl; exact h1) (by rintro _ rfl; exact h2)

/-- A label at 1 in a colouring that avoids the neighbours of `b` is not at a right angle to `b`. -/
theorem auto {s j : ℕ} (hj : j ∈ horC) {m : E} (dj : Dir m (L (cl j))) (h1 : s.testBit j = true) {u : E}
    (h2 : Allowed L s u) : ⟪m, u⟫_ℝ ≠ 0 := fun e => h2 j (lH hj) h1 (symm0 ((dj.zero_iff _).1 e))

/-- The label `j` is 1 in some colouring of the closure that gives `i` a 1 or avoids the neighbours of `u`. -/
def Reach (L : E ≃ₗᵢ[ℝ] E) (i : ℕ) (u : E) (j : ℕ) : Prop := ∃ s ∈ fam27, (s.testBit i = true ∨ Allowed L s u) ∧ s.testBit j = true

theorem only_or {u : V} {i : ℕ} (hu : Only x L u i) (s : ℕ) : s.testBit i = true ∨ Allowed L s (x u) := by
  by_cases h : s.testBit i = true
  · exact Or.inl h
  · exact Or.inr fun k hk hsk e => h (hu k hk e ▸ hsk)

theorem reach_only {u : V} {i : ℕ} (hu : Only x L u i) {j : ℕ} (hj : j ∈ horC) : Reach L i (x u) j := by
  obtain ⟨s, hs, h1⟩ := one27 j (lH hj); exact ⟨s, hs, only_or hu s, h1⟩

/-- A ray with an old neighbour `i` and another one is listed. -/
theorem listed (h : Setup x p L) {u : V} (hu : New x p L u) {i : ℕ} (hi : i ∈ actC ∪ horC) (ui : ⟪x u, L (cl i)⟫_ℝ = 0)
    (hn : ¬Only x L u i) : ∃ b ∈ outs, Dir (x u) (L (ray b.z)) ∧ b.nb.testBit i = true := by
  simp only [Only, not_forall] at hn
  obtain ⟨k, hk, e, ne⟩ := hn
  obtain ⟨b, hb, d⟩ := h.big hu hi hk (Ne.symm ne) ui e
  exact ⟨b, hb, d, (SeventeenActive.Setup.nb_iff hb d (lab_lt hi)).1 ui⟩

/-- At most one label is out of reach. -/
theorem reach_one (h : Setup x p L) {u : V} (hu : New x p L u) {i : ℕ} (hi : i ∈ actC ∪ horC)
    (ui : ⟪x u, L (cl i)⟫_ℝ = 0) : ∃ q, ∀ j ∈ horC, Reach L i (x u) j ∨ j = q := by
  by_cases hn : Only x L u i
  · exact ⟨0, fun j hj => Or.inl (reach_only hn hj)⟩
  obtain ⟨b, hb, du, bi⟩ := listed h hu hi ui hn
  by_cases hq : ∃ q ∈ horC, ¬Reach L i (x u) q
  · obtain ⟨q, hq, nq⟩ := hq
    refine ⟨q, fun j hj => or_iff_not_imp_left.2 fun nj => ?_⟩
    have key : ∀ {j}, ¬Reach L i (x u) j → ¬∃ s ∈ fam27, via i b.nb s = true ∧ s.testBit j = true := by
      rintro j nj ⟨s, hs, h1, h2⟩
      rw [via, Bool.or_eq_true] at h1
      exact nj ⟨s, hs, h1.imp_right fun g => SeventeenActive.Setup.allowed_of hb du (dj_spec g), h2⟩
    exact oneT_spec hb (lab_lt hi) bi hj hq (key nj) (key nq)
  · push Not at hq
    exact ⟨0, fun j hj => Or.inl (hq j hj)⟩

/-- **One old label and one direction outside the closure.** -/
theorem mixed (h : Two2 x p L a b d) {i : ℕ} (hi : i ∈ actC ∪ horC) (di : Dir (x a) (L (cl i))) {m m' : E}
    (hm : TwoDir p m m') {j : ℕ} (hj : j ∈ horC) (dj : Dir m (L (cl j))) (ho : ∀ j ∈ horC, ¬Dir m' (L (cl j)))
    (hr : Reach L i (x b) j) (hb : ⟪m', x b⟫_ℝ ≠ 0) : Both x p m m' := by
  obtain ⟨s, hs, h1 | h1, h2⟩ := hr
  · exact h.use_old hi di hm hs (in_of h.set hj dj h2) (in_out ho) h1
  · exact h.use_new hm hs (in_of h.set hj dj h2) (in_out ho) h1 (auto hj dj h2 h1) hb

/-- A direction outside the closure is at a right angle to at most one of `b`, `d`. -/
theorem one_block (h : Two2 x p L a b d) {i : ℕ} (hi : i ∈ actC ∪ horC) (di : Dir (x a) (L (cl i))) {m : E} (hm : m ≠ 0)
    (mp : ⟪m, p⟫_ℝ = 0) (ho : ∀ j ∈ horC, ¬Dir m (L (cl j))) (h1 : ⟪m, x b⟫_ℝ = 0) : ⟪m, x d⟫_ℝ ≠ 0 := by
  intro h2
  have e : Dir m (L (cl i)) := (dir_perp (h.set.h0 b) (h.set.h0 d) h.base.2.2 hm (h.set.h0 a) h1 h2 h.base.1 h.base.2.1).trans di
  rcases Finset.mem_union.1 hi with g | g
  · exact h.set.Xa g ((e.zero_iff _).1 mp)
  · exact ho i g e

/-- Two labels. -/
theorem labels (h : Two2 x p L a b d) {i : ℕ} (hi : i ∈ actC ∪ horC) (di : Dir (x a) (L (cl i))) {m m' : E}
    (hm : TwoDir p m m') {j k : ℕ} (hj : j ∈ horC) (dj : Dir m (L (cl j))) (hk : k ∈ horC) (dk : Dir m' (L (cl k)))
    (hr : ∃ s ∈ fam27, (s.testBit i = true ∨ Allowed L s (x b) ∨ Allowed L s (x d)) ∧ s.testBit j = true ∧ s.testBit k = true) :
    Both x p m m' := by
  obtain ⟨s, hs, h1 | h1 | h1, h2, h3⟩ := hr
  · exact h.use_old hi di hm hs (in_of h.set hj dj h2) (in_of h.set hk dk h3) h1
  · exact h.use_new hm hs (in_of h.set hj dj h2) (in_of h.set hk dk h3) h1 (auto hj dj h2 h1) (auto hk dk h3 h1)
  · exact h.swap.use_new hm hs (in_of h.set hj dj h2) (in_of h.set hk dk h3) h1 (auto hj dj h2 h1) (auto hk dk h3 h1)

theorem nolabels (h : Two2 x p L a b d) {i : ℕ} (hi : i ∈ actC ∪ horC) (di : Dir (x a) (L (cl i))) {m m' : E}
    (hm : TwoDir p m m') (ho : ∀ j ∈ horC, ¬Dir m (L (cl j))) (ho' : ∀ j ∈ horC, ¬Dir m' (L (cl j))) : Both x p m m' := by
  obtain ⟨s, hs, h1⟩ := one27 i hi
  exact h.use_old hi di hm hs (in_out ho) (in_out ho') h1

theorem label_ne (h : Setup x p L) {m m' : E} (hm : TwoDir p m m') {j k : ℕ} (hj : j ∈ horC) (dj : Dir m (L (cl j)))
    (hk : k ∈ horC) (dk : Dir m' (L (cl k))) : j ≠ k ∧ bit rowsC j k = false := by
  constructor
  · rintro rfl; exact hm.lines (dj.trans dk.symm)
  · rw [← Bool.not_eq_true, ← h.XX (lab_lt (lH hj)) (lab_lt (lH hk)), ← dj.inner dk]; exact hm.apart

/-- **Case 1, `b` has no old neighbour but `i`**: the only possible exception is the horizontal direction at a right angle
to `b`, with one label. -/
theorem case_small (h : Two2 x p L a b d) {i : ℕ} (hi : i ∈ actC ∪ horC) (di : Dir (x a) (L (cl i))) (hb : Only x L b i) :
    AtMostOne p (Both x p) := by
  have hdi : ⟪x d, L (cl i)⟫_ℝ = 0 := symm0 ((di.zero_iff _).1 h.base.2.1)
  obtain ⟨q, hq⟩ := reach_one h.set h.nd hi hdi
  have one : ∀ m m', TwoDir p m m' → ¬Both x p m m' → (∃ j ∈ horC, Dir m (L (cl j))) → (∀ j ∈ horC, ¬Dir m' (L (cl j))) →
      Dir m (L (cl q)) ∧ Dir m' (cr p (x b)) := by
    rintro m m' hm nb ⟨j, hj, dj⟩ ho
    have mb : ⟪m', x b⟫_ℝ = 0 := by_contra fun hn => nb (h.mixed hi di hm hj dj ho (reach_only hb hj) hn)
    have md := h.one_block hi di hm.right_ne hm.right ho mb
    refine ⟨?_, dir_of_perp h.set.hp0 (fun r e => h.nb.1.2 r e) hm.right_ne
      (cr_ne h.set.hp0 fun r e => h.nb.1.2 r e) hm.right (cr_left _ _) mb (cr_right _ _)⟩
    rcases hq j hj with g | rfl
    exacts [absurd (h.swap.mixed hi di hm hj dj ho g md) nb, dj]
  refine atMostOne_of (L (cl q)) (cr p (x b)) fun m m' hm nb => ?_
  by_cases h1 : ∃ j ∈ horC, Dir m (L (cl j)) <;> by_cases h2 : ∃ j ∈ horC, Dir m' (L (cl j))
  · obtain ⟨j, hj, dj⟩ := h1
    obtain ⟨k, hk, dk⟩ := h2
    obtain ⟨n1, n2⟩ := label_ne h.set hm hj dj hk dk
    obtain ⟨s, hs, s1, s2⟩ := both_one j hj k hk n2
    exact absurd (h.labels hi di hm hj dj hk dk ⟨s, hs, (only_or hb s).imp_right Or.inl, s1, s2⟩) nb
  · push Not at h2
    exact Or.inl (one m m' hm nb h1 h2)
  · push Not at h1
    exact Or.inr (one m' m hm.symm (fun g => nb g.symm) h2 h1).symm
  · push Not at h1 h2
    exact absurd (h.nolabels hi di hm h1 h2) nb

/-- **Case 1, both listed.** -/
theorem case_listed (h : Two2 x p L a b d) {i : ℕ} (hi : i ∈ actC ∪ horC) (di : Dir (x a) (L (cl i))) {B D : Out}
    (hB : B ∈ outs) (hD : D ∈ outs) (dB : Dir (x b) (L (ray B.z))) (dD : Dir (x d) (L (ray D.z)))
    (Bi : B.nb.testBit i = true) (Di : D.nb.testBit i = true) : AtMostOne p (Both x p) := by
  have F := fact_of hB hD (by rw [← L.inner_map_map]; exact (dB.inner dD).1 h.base.2.2)
  obtain ⟨q, r, H⟩ := F.old i Bi Di
  have one : ∀ m m', TwoDir p m m' → (∃ j ∈ horC, Dir m (L (cl j))) → (∀ j ∈ horC, ¬Dir m' (L (cl j))) → Both x p m m' := by
    rintro m m' hm ⟨j, hj, dj⟩ ho
    obtain ⟨⟨s, hs, s1, s2⟩, ⟨t, ht, t1, t2⟩⟩ := F.mixed i Bi Di j hj
    rw [via, Bool.or_eq_true] at s1 t1
    by_cases mb : ⟪m', x b⟫_ℝ = 0
    · exact h.swap.mixed hi di hm hj dj ho ⟨t, ht, t1.imp_right fun g => SeventeenActive.Setup.allowed_of hD dD (dj_spec g), t2⟩
        (h.one_block hi di hm.right_ne hm.right ho mb)
    · exact h.mixed hi di hm hj dj ho ⟨s, hs, s1.imp_right fun g => SeventeenActive.Setup.allowed_of hB dB (dj_spec g), s2⟩ mb
  refine atMostOne_of (L (cl q)) (L (cl r)) fun m m' hm nb => ?_
  by_cases h1 : ∃ j ∈ horC, Dir m (L (cl j)) <;> by_cases h2 : ∃ j ∈ horC, Dir m' (L (cl j))
  · obtain ⟨j, hj, dj⟩ := h1
    obtain ⟨k, hk, dk⟩ := h2
    obtain ⟨n1, n2⟩ := label_ne h.set hm hj dj hk dk
    rcases H j hj k hk n1 n2 with ⟨s, hs, s1, s2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine absurd (h.labels hi di hm hj dj hk dk ⟨s, hs, ?_, s2⟩) nb
      rw [via2, Bool.or_eq_true, Bool.or_eq_true] at s1
      exact s1.imp_right fun g => g.imp (fun g => SeventeenActive.Setup.allowed_of hB dB (dj_spec g)) fun g => SeventeenActive.Setup.allowed_of hD dD (dj_spec g)
    · exact Or.inl ⟨dj, dk⟩
    · exact Or.inr ⟨dj, dk⟩
  · push Not at h2; exact absurd (one m m' hm h1 h2) nb
  · push Not at h1; exact absurd (one m' m hm.symm h2 h1).symm nb
  · push Not at h1 h2; exact absurd (h.nolabels hi di hm h1 h2) nb

/-- The label `j` is 1 in a colouring that avoids the neighbours of `b` or of `d`. -/
def Reach2 (x : V → E) (L : E ≃ₗᵢ[ℝ] E) (b d : V) (j : ℕ) : Prop :=
  ∃ s ∈ fam27, (Allowed L s (x b) ∨ Allowed L s (x d)) ∧ s.testBit j = true

/-- `b` has two old neighbours, or every label is 1 in a colouring that avoids its neighbours. -/
theorem few_or (h : Two2 x p L a b d) (ha : NewH x p L a) :
    (∃ B ∈ outs, Dir (x b) (L (ray B.z))) ∨ ∀ j ∈ horC, ∃ s ∈ fam27, Allowed L s (x b) ∧ s.testBit j = true := by
  by_cases h1 : ∃ i ∈ actC ∪ horC, ⟪x b, L (cl i)⟫_ℝ = 0
  · obtain ⟨i, hi, bi⟩ := h1
    by_cases hn : Only x L b i
    · right
      intro j hj
      rcases Finset.mem_union.1 hi with g | g
      · obtain ⟨s, hs, s1, s2⟩ := zero_one i g j hj
        exact ⟨s, hs, fun k hk hsk e => by rw [hn k hk e, s1] at hsk; exact absurd hsk (by decide), s2⟩
      · exact absurd (dir_of_perp h.set.hp0 (fun r e => h.nb.1.2 r e) (h.set.h0 a) (h.set.X0 (lab_lt hi)) ha.1 (h.set.Xh g)
          h.base.1 (symm0 bi)) (ha.2 i g)
    · obtain ⟨B, hB, dB, -⟩ := listed h.set h.nb hi bi hn
      exact Or.inl ⟨B, hB, dB⟩
  · push Not at h1
    right
    intro j hj
    obtain ⟨s, hs, s1⟩ := one27 j (lH hj)
    exact ⟨s, hs, fun k hk _ => h1 k hk, s1⟩

/-- **Case 2, `a` is a new horizontal ray.** -/
theorem case_new (h : Two2 x p L a b d) (ha : NewH x p L a) : AtMostOne p (Both x p) := by
  obtain ⟨-, mate⟩ := side_mate h.set
  -- at most one label is out of reach
  obtain ⟨q, hq⟩ : ∃ q, ∀ j ∈ horC, Reach2 x L b d j ∨ j = q := by
    rcases h.few_or ha with ⟨B, hB, dB⟩ | g
    swap
    · exact ⟨0, fun j hj => Or.inl (by obtain ⟨s, hs, s1, s2⟩ := g j hj; exact ⟨s, hs, Or.inl s1, s2⟩)⟩
    rcases h.swap.few_or ha with ⟨D, hD, dD⟩ | g
    swap
    · exact ⟨0, fun j hj => Or.inl (by obtain ⟨s, hs, s1, s2⟩ := g j hj; exact ⟨s, hs, Or.inr s1, s2⟩)⟩
    have F := fact_of hB hD (by rw [← L.inner_map_map]; exact (dB.inner dD).1 h.base.2.2)
    have no : ∀ i, B.nb.testBit i = true → D.nb.testBit i = true → False := by
      intro i Bi Di
      have hi := nb_lab hB Bi
      have li := lab_lt hi
      have e : Dir (x a) (L (cl i)) := dir_perp (h.set.h0 b) (h.set.h0 d) h.base.2.2 (h.set.h0 a) (h.set.X0 li) h.base.1 h.base.2.1
        (symm0 ((SeventeenActive.Setup.nb_iff hB dB li).2 Bi)) (symm0 ((SeventeenActive.Setup.nb_iff hD dD li).2 Di))
      rcases Finset.mem_union.1 hi with g | g
      · exact h.set.Xa g ((e.zero_iff _).1 ha.1)
      · exact ha.2 i g e
    by_cases hq : ∃ q ∈ horC, ¬Reach2 x L b d q
    · obtain ⟨q, hq, nq⟩ := hq
      refine ⟨q, fun j hj => or_iff_not_imp_left.2 fun nj => ?_⟩
      have key : ∀ {j}, ¬Reach2 x L b d j → ¬∃ s ∈ fam27, (dj s B.nb || dj s D.nb) = true ∧ s.testBit j = true := by
        rintro j nj ⟨s, hs, h1, h2⟩
        rw [Bool.or_eq_true] at h1
        exact nj ⟨s, hs, h1.imp (fun g => SeventeenActive.Setup.allowed_of hB dB (dj_spec g)) fun g => SeventeenActive.Setup.allowed_of hD dD (dj_spec g), h2⟩
      exact F.new no j hj q hq (key nj) (key nq)
    · push Not at hq
      exact ⟨0, fun j hj => Or.inl (hq j hj)⟩
  -- `m` at a right angle to `a`
  have one : ∀ m m', TwoDir p m m' → ¬Both x p m m' → ⟪m, x a⟫_ℝ = 0 → Dir m (cr p (x a)) ∧ Dir m' (L (cl q)) := by
    intro m m' hm nb ma
    have ap : ∀ r : ℝ, x a ≠ r • p := fun r e => by
      have h1 := ha.1
      rw [e, real_inner_smul_left] at h1
      rcases mul_eq_zero.1 h1 with h1 | h1
      · exact h.set.h0 a (by rw [e, h1, zero_smul])
      · exact h.set.hp0 (inner_self_eq_zero.1 h1)
    have mo : ∀ j ∈ horC, ¬Dir m (L (cl j)) := by
      intro j hj dj
      obtain ⟨k, hk, -, dk⟩ := mate j hj (x a) (h.set.h0 a) ha.1 (symm0 ((dj.zero_iff _).1 ma))
      exact ha.2 k hk dk
    -- `m` is at a right angle to neither `b` nor `d`
    have mb : ⟪m, x b⟫_ℝ ≠ 0 := fun e => h.nd.1.1 (((dir_perp (h.set.h0 a) (h.set.h0 b) h.base.1 hm.left_ne (h.set.h0 d) ma e
      (symm0 h.base.2.1) (symm0 h.base.2.2)).zero_iff _).1 hm.left)
    have md : ⟪m, x d⟫_ℝ ≠ 0 := fun e => h.nb.1.1 (((dir_perp (h.set.h0 a) (h.set.h0 d) h.base.2.1 hm.left_ne (h.set.h0 b) ma e
      (symm0 h.base.1) h.base.2.2).zero_iff _).1 hm.left)
    refine ⟨dir_of_perp h.set.hp0 ap hm.left_ne (cr_ne h.set.hp0 ap) hm.left (cr_left _ _) ma (cr_right _ _), ?_⟩
    by_cases h2 : ∃ j ∈ horC, Dir m' (L (cl j))
    · obtain ⟨j, hj, dj⟩ := h2
      rcases hq j hj with ⟨s, hs, s1 | s1, s2⟩ | rfl
      · exact absurd (h.use_new hm hs (in_out mo) (in_of h.set hj dj s2) s1 mb (auto hj dj s2 s1)) nb
      · exact absurd (h.swap.use_new hm hs (in_out mo) (in_of h.set hj dj s2) s1 md (auto hj dj s2 s1)) nb
      · exact dj
    · push Not at h2
      exfalso
      by_cases mb' : ⟪m', x b⟫_ℝ = 0
      · have md' : ⟪m', x d⟫_ℝ ≠ 0 := fun e => hm.apart (((dir_perp (h.set.h0 b) (h.set.h0 d) h.base.2.2 hm.right_ne
          (h.set.h0 a) mb' e h.base.1 h.base.2.1).inner (Dir.refl m)).2 (symm0 ma) |> symm0)
        obtain ⟨s, hs, s1⟩ := h.set.allowed h.nd
        exact nb (h.swap.use_new hm (List.mem_append_left _ hs) (in_out mo) (in_out h2) s1 md md')
      · obtain ⟨s, hs, s1⟩ := h.set.allowed h.nb
        exact nb (h.use_new hm (List.mem_append_left _ hs) (in_out mo) (in_out h2) s1 mb mb')
  refine atMostOne_of (cr p (x a)) (L (cl q)) fun m m' hm nb => ?_
  by_cases h1 : ⟪m, x a⟫_ℝ = 0
  · exact Or.inl (one m m' hm nb h1)
  by_cases h2 : ⟪m', x a⟫_ℝ = 0
  · exact Or.inr (one m' m hm.symm (fun g => nb g.symm) h2).symm
  exact absurd (h.use_hor ha hm h1 h2) nb

end Two2

/-- **The pointed fifteen and at most two active rays more**: at most one exceptional pair. -/
theorem fifteen_pairs (h : Setup x p L) {v w : V} (hvw : ∀ a, New x p L a → a = v ∨ a = w) : AtMostOne p (Both x p) := by
  have ne : ∀ {a b}, ⟪x a, x b⟫_ℝ = 0 → a ≠ b := by
    rintro a b o rfl; exact h.h0 a (inner_self_eq_zero.1 o)
  by_cases hB : ∃ a b d, New x p L b ∧ New x p L d ∧ B3 x a b d
  swap
  · push Not at hB
    intro m m' _ _ hm _ nb _
    exact absurd (both_of_lonely h hB hm) nb
  obtain ⟨a, b, d, hb, hd, g⟩ := hB
  have two : ∀ e, New x p L e → e = b ∨ e = d := by
    intro e he
    have hbd := ne g.2.2
    rcases hvw b hb with rfl | rfl <;> rcases hvw d hd with rfl | rfl <;> rcases hvw e he with rfl | rfl <;>
      first | exact absurd rfl hbd | exact Or.inl rfl | exact Or.inr rfl
  have t : Two2 x p L a b d := by
    refine ⟨h, hb, hd, g, fun T M s hh a' b' d' hb' hd' g' => ?_⟩
    have hne := ne g'.2.2
    rcases two b' hb' with rfl | rfl <;> rcases two d' hd' with rfl | rfl
    · exact absurd rfl hne
    · rw [h.third g'.2.2 g'.1 g'.2.1 g.1 g.2.1]; exact hh
    · rw [h.third g'.2.2 g'.1 g'.2.1 g.2.1 g.1]
      rcases hh with hh | hh | hh
      exacts [Or.inl hh, Or.inr (Or.inr hh), Or.inr (Or.inl hh)]
    · exact absurd rfl hne
  rcases h.cases3 hb g with ha | ⟨i, hi, di⟩ | ha
  · rcases two a ha with e | e
    exacts [absurd e (ne g.1), absurd e (ne g.2.1)]
  · have bi : ⟪x b, L (cl i)⟫_ℝ = 0 := symm0 ((di.zero_iff _).1 g.1)
    have hdi : ⟪x d, L (cl i)⟫_ℝ = 0 := symm0 ((di.zero_iff _).1 g.2.1)
    by_cases h1 : Only x L b i
    · exact t.case_small hi di h1
    by_cases h2 : Only x L d i
    · exact t.swap.case_small hi di h2
    obtain ⟨B, hB, dB, Bi⟩ := Two2.listed h hb hi bi h1
    obtain ⟨D, hD, dD, Di⟩ := Two2.listed h hd hi hdi h2
    exact t.case_listed hi di hB hD dB dD Bi Di
  · exact t.case_new ha

end OnePair
