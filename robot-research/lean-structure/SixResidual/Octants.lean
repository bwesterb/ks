import SixResidual.Criterion

/-!
# The octant argument (math-model 056, section 3)

* `closed_octant`: if some axis `a` and some octant `C` are such that every base of the family has a ray in the
  closed octant `C` that is not orthogonal to `a`, then a choice passes the test (any number of bases).
* `kinds`: a base without an axis is a triple with one absent octant, or a side base with a label and a sign.
* `blockers`: in a family without a choice, for every octant `C`: `C` is absent in some triple, or for every
  label there is a side base whose sign is not the sign of `C`.
-/

open scoped InnerProductSpace
open TriangleRules TwelveInterior

namespace SixResidual

variable {κ : Type*} {c : κ → Fin 3 → Vec}

lemma sg_ne (q i) : sg q i ≠ 0 := by unfold sg; split_ifs <;> norm_num
lemma sg_sq (q i) : sg q i * sg q i = 1 := by unfold sg; split_ifs <;> norm_num

/-- **The closed octant argument.** -/
theorem closed_octant (C : Fin 4) (a : Fin 3) (h : ∀ k, ∃ j, InClosed C (c k j) ∧ c k j a ≠ 0) :
    Selectable c := by
  choose f h1 h2 using h
  refine ⟨a, f, h2, fun k l => ?_⟩
  obtain ⟨s, hs, hs'⟩ := h1 k
  obtain ⟨t, ht, ht'⟩ := h1 l
  set u := c k (f k)
  set v := c l (f l)
  have pr : ∀ i, 0 ≤ (s * t) * (u i * v i) := fun i => by
    have := mul_nonneg (hs' i) (ht' i)
    calc (0 : ℝ) ≤ _ := this
      _ = (s * t) * (u i * v i) * (sg C i * sg C i) := by ring
      _ = _ := by rw [sg_sq, mul_one]
  have pa : 0 < (s * t) * (u a * v a) :=
    lt_of_le_of_ne (pr a) (Ne.symm (mul_ne_zero (mul_ne_zero hs ht) (mul_ne_zero (h2 k) (h2 l))))
  have key : ∀ i, i ≠ a → 0 < (s * t) * (dot u v - u i * v i) := by
    intro i hi
    obtain ⟨j, k, hj, hk, hjk, hl, hd⟩ := three i
    rw [hd]
    have e : (s * t) * (u i * v i + u j * v j + u k * v k - u i * v i) =
      (s * t) * (u j * v j) + (s * t) * (u k * v k) := by ring
    rw [e]
    rcases hl a with rfl | rfl | rfl
    · exact absurd rfl hi
    · linarith [pr k]
    · linarith [pr j]
  constructor
  · intro h0
    obtain ⟨i, hi⟩ := exists_ne a
    have := key i hi
    rw [h0] at this
    linarith [pr i]
  · intro i hi h0
    have := key i hi
    rw [Opp] at h0
    rw [h0, sub_self, mul_zero] at this
    exact lt_irrefl _ this

/-! ### Interior rays and octants -/

lemma InOct.closed {q : Fin 4} {u : Vec} (h : InOct q u) : InClosed q u := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, fun e => by simpa [e] using hs 0, fun i => (hs i).le⟩

lemma InOct.ne {q : Fin 4} {u : Vec} (h : InOct q u) (i : Fin 3) : u i ≠ 0 := by
  obtain ⟨s, hs⟩ := h
  intro e; simpa [e] using hs i

/-- Every interior ray has an octant. -/
lemma exists_oct {u : Vec} (h : ∀ i, u i ≠ 0) : ∃ q, InOct q u := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have e : ∀ (q : Fin 4) (s : ℝ), 0 < s * (sg q 0 * u 0) → 0 < s * (sg q 1 * u 1) → 0 < s * (sg q 2 * u 2) →
      InOct q u := fun q s a b c => ⟨s, fun i => by fin_cases i <;> assumption⟩
  rcases lt_or_gt_of_ne h0 with a | a <;> rcases lt_or_gt_of_ne h1 with b | b <;> rcases lt_or_gt_of_ne h2 with d | d
  · exact ⟨0, e 0 (-1) (by simp [sg]; linarith) (by simp [sg]; linarith) (by simp [sg]; linarith)⟩
  · exact ⟨3, e 3 (-1) (by simp [sg]; linarith) (by simp [sg]; linarith) (by simp [sg]; linarith)⟩
  · exact ⟨2, e 2 (-1) (by simp [sg]; linarith) (by simp [sg]; linarith) (by simp [sg]; linarith)⟩
  · exact ⟨1, e 1 1 (by simp [sg]; linarith) (by simp [sg]; linarith) (by simp [sg]; linarith)⟩
  · exact ⟨1, e 1 (-1) (by simp [sg]; linarith) (by simp [sg]; linarith) (by simp [sg]; linarith)⟩
  · exact ⟨2, e 2 1 (by simp [sg]; linarith) (by simp [sg]; linarith) (by simp [sg]; linarith)⟩
  · exact ⟨3, e 3 1 (by simp [sg]; linarith) (by simp [sg]; linarith) (by simp [sg]; linarith)⟩
  · exact ⟨0, e 0 1 (by simp [sg]; linarith) (by simp [sg]; linarith) (by simp [sg]; linarith)⟩

/-- Rays of one octant are not orthogonal. -/
lemma InOct.not_perp {q : Fin 4} {u v : Vec} (hu : InOct q u) (hv : InOct q v) : dot u v ≠ 0 := by
  obtain ⟨s, hs⟩ := hu
  obtain ⟨t, ht⟩ := hv
  have pr : ∀ i, 0 < (s * t) * (u i * v i) := fun i => by
    have := mul_pos (hs i) (ht i)
    calc (0 : ℝ) < _ := this
      _ = (s * t) * (u i * v i) * (sg q i * sg q i) := by ring
      _ = _ := by rw [sg_sq, mul_one]
  intro h
  have : (s * t) * dot u v = (s * t) * (u 0 * v 0) + (s * t) * (u 1 * v 1) + (s * t) * (u 2 * v 2) := by
    rw [dot]; ring
  rw [h, mul_zero] at this
  linarith [pr 0, pr 1, pr 2]

/-- The other two coordinates of label `i`. -/
lemma oct_sign {q : Fin 4} {u : Vec} (h : InOct q u) {i j k : Fin 3} (hj : j ≠ i) (hk : k ≠ i) (hjk : j ≠ k) :
    (pos q i = true → 0 < u j * u k) ∧ (pos q i = false → u j * u k < 0) := by
  obtain ⟨s, hs⟩ := h
  have h1 := mul_pos (hs j) (hs k)
  have h2 : 0 < s * s := by
    rcases eq_or_ne s 0 with rfl | h
    · simpa using hs 0
    · exact mul_self_pos.2 h
  have h3 : s * (sg q j * u j) * (s * (sg q k * u k)) = (s * s) * ((sg q j * sg q k) * (u j * u k)) := by ring
  rw [h3] at h1
  have h4 := (mul_pos_iff_of_pos_left h2).1 h1
  have h5 : sg q j * sg q k = if pos q i then 1 else -1 := by
    clear h1 h3 h4 hs
    fin_cases q <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> first
      | exact absurd rfl hj
      | exact absurd rfl hk
      | exact absurd rfl hjk
      | simp [sg, pos]
  rw [h5] at h4
  constructor <;> intro h <;> rw [h] at h4 <;> simp at h4 <;> linarith

/-- The ray of the plane `i` orthogonal to a ray of an octant is in the closed octants of the other sign. -/
lemma plane_closed {i : Fin 3} {q C : Fin 4} {h u : Vec} (hh : Pl i h) (hu : InOct q u) (h0 : dot h u = 0)
    (hC : pos C i ≠ pos q i) : InClosed C h := by
  obtain ⟨j, k, hj, hk, hjk, hl, hd⟩ := three i
  rw [hd, hh.1, zero_mul, zero_add] at h0
  have o := oct_sign hu hj hk hjk
  have hj0 := hh.2 j hj; have hk0 := hh.2 k hk
  have uj := hu.ne j; have uk := hu.ne k
  have p : (h j * h k) * (u j * u k) < 0 := by
    have : (h j * h k) * (u j * u k) = -(h j * u j) ^ 2 := by linear_combination (h j * u j) * h0
    rw [this]; have := pow_pos (abs_pos.2 (mul_ne_zero hj0 uj)) 2; rw [sq_abs] at this; linarith
  have h5 : sg C j * sg C k = if pos C i then 1 else -1 := by
    clear h0 o p hd hl
    fin_cases C <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> first
      | exact absurd rfl hj
      | exact absurd rfl hk
      | exact absurd rfl hjk
      | simp [sg, pos]
  have h6 : 0 < (sg C j * sg C k) * (h j * h k) := by
    rw [h5]
    cases h1 : pos q i <;> cases h2 : pos C i
    · exact absurd (h2.trans h1.symm) hC
    · have := o.2 h1; simp; nlinarith
    · have := o.1 h1; simp; nlinarith
    · exact absurd (h2.trans h1.symm) hC
  refine ⟨sg C j * h j, mul_ne_zero (sg_ne _ _) hj0, fun l => ?_⟩
  rcases hl l with rfl | rfl | rfl
  · simp [hh.1]
  · exact mul_self_nonneg _
  · calc (0 : ℝ) ≤ _ := h6.le
      _ = _ := by ring

/-! ### The kinds of a base -/

/-- A base of three interior rays has exactly one absent octant; this gives the kind `inl m`; a side base has the
kind `inr (i, b)`. -/
def HasKind (t : Fin 3 → Vec) : Fin 4 ⊕ (Fin 3 × Bool) → Prop
  | .inl m => IsTriple m t
  | .inr (i, b) => IsSide i b t

lemma side_kind {t : Fin 3 → Vec} (ho : Orth t) {j k l : Fin 3} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    {i : Fin 3} (hj : Pl i (t j)) {p q : Fin 4} (hk : InOct p (t k)) (hl : InOct q (t l)) :
    ∃ b, IsSide i b t := by
  have hpq : p ≠ q := by rintro rfl; exact hk.not_perp hl (ho k l hkl)
  have s := same_of_dot hj (ho j k hjk) (ho j l hjl)
  have e : pos p i = pos q i := by
    obtain ⟨j', k', hj', hk', hjk', -, -⟩ := three i
    have o1 := oct_sign hk hj' hk' hjk'
    have o2 := oct_sign hl hj' hk' hjk'
    have s := s j' k' hj' hk'
    have e : (t k j' * t k k') * (t l j' * t l k') = (t k j' * t l k') ^ 2 := by
      linear_combination -(t k j' * t l k') * s
    have : 0 < (t k j' * t k k') * (t l j' * t l k') := by
      rw [e]; have := pow_pos (abs_pos.2 (mul_ne_zero (hk.ne j') (hl.ne k'))) 2; rwa [sq_abs] at this
    cases h1 : pos p i <;> cases h2 : pos q i <;> try rfl
    · nlinarith [o1.2 h1, o2.1 h2]
    · nlinarith [o1.1 h1, o2.2 h2]
  refine ⟨pos p i, ho, ⟨j, hj⟩, fun r hr => ?_⟩
  have : r = p ∨ r = q := by
    clear s hk hl hj
    revert p q r i; decide
  rcases this with rfl | rfl
  exacts [⟨k, hk⟩, ⟨l, hl⟩]

/-- **A base without an axis is of one of the two kinds.** -/
theorem kinds {t : Fin 3 → Vec} (ho : Orth t) (h0 : ∀ j, t j ≠ 0) (hax : ∀ j b, ¬Ax b (t j)) :
    ∃ w, HasKind t w := by
  by_cases h : ∀ j i, t j i ≠ 0
  · obtain ⟨p, hp⟩ := exists_oct (h 0)
    obtain ⟨q, hq⟩ := exists_oct (h 1)
    obtain ⟨r, hr⟩ := exists_oct (h 2)
    have pq : p ≠ q := by rintro rfl; exact hp.not_perp hq (ho 0 1 (by decide))
    have pr : p ≠ r := by rintro rfl; exact hp.not_perp hr (ho 0 2 (by decide))
    have qr : q ≠ r := by rintro rfl; exact hq.not_perp hr (ho 1 2 (by decide))
    obtain ⟨m, hm⟩ : ∃ m, ∀ s, s ≠ m → s = p ∨ s = q ∨ s = r := by
      clear hp hq hr; revert p q r; decide
    refine ⟨.inl m, ho, fun s hs => ?_⟩
    rcases hm s hs with rfl | rfl | rfl
    exacts [⟨0, hp⟩, ⟨1, hq⟩, ⟨2, hr⟩]
  · push Not at h
    obtain ⟨j, i, hji⟩ := h
    have pj : ∃ i, Pl i (t j) := by
      rcases classify (h0 j) with h | h | ⟨b, h⟩
      exacts [absurd hji (h i), h, absurd h (hax j b)]
    obtain ⟨i, pj⟩ := pj
    have rest : ∀ k, j ≠ k → ∀ l, j ≠ l → k ≠ l → ∀ m, t k m ≠ 0 := by
      intro k hk l hl hkl
      rcases pj.of_dot (ho j k hk) (h0 k) with h | h | h
      · exact h
      · exact absurd (ax_of_two (h0 l) pj h (ho j k hk) (ho j l hl) (ho k l hkl)) (hax l i)
      · exact absurd h (hax k i)
    obtain ⟨k, l, hjk, hjl, hkl⟩ : ∃ k l : Fin 3, j ≠ k ∧ j ≠ l ∧ k ≠ l :=
      (by decide : ∀ j : Fin 3, ∃ k l : Fin 3, j ≠ k ∧ j ≠ l ∧ k ≠ l) j
    obtain ⟨p, hp⟩ := exists_oct (rest k hjk l hjl hkl)
    obtain ⟨q, hq⟩ := exists_oct (rest l hjl k hjk hkl.symm)
    obtain ⟨b, hb⟩ := side_kind ho hjk hjl hkl pj hp hq
    exact ⟨.inr (i, b), hb⟩

/-- The kinds that stop the octant `C` with the axis `a`. -/
def Stops (C : Fin 4) (a : Fin 3) : Fin 4 ⊕ (Fin 3 × Bool) → Prop
  | .inl m => m = C
  | .inr (i, b) => i = a ∧ b ≠ pos C a

lemma ray_of_kind {t : Fin 3 → Vec} {w : Fin 4 ⊕ (Fin 3 × Bool)} (h : HasKind t w) {C : Fin 4} {a : Fin 3}
    (hs : ¬Stops C a w) : ∃ j, InClosed C (t j) ∧ t j a ≠ 0 := by
  rcases w with m | ⟨i, b⟩
  · obtain ⟨j, hj⟩ := h.2 C (fun e => hs e.symm)
    exact ⟨j, hj.closed, hj.ne a⟩
  · obtain ⟨ho, ⟨j, hj⟩, h2⟩ := h
    by_cases hb : pos C i = b
    · obtain ⟨j, hj⟩ := h2 C hb
      exact ⟨j, hj.closed, hj.ne a⟩
    · have hia : i ≠ a := by rintro rfl; exact hs ⟨rfl, fun e => hb e.symm⟩
      obtain ⟨q, hq⟩ : ∃ q, pos q i = b := by clear hs hb hj h2 hia; revert i b; decide
      obtain ⟨k, hk⟩ := h2 q hq
      have hjk : j ≠ k := by rintro rfl; exact hk.ne i hj.1
      exact ⟨j, plane_closed hj hk (ho j k hjk) (by rw [hq]; exact hb), hj.2 a (Ne.symm hia)⟩

/-- **Section 3, the elementary test**, any number of bases: in a family without a choice every octant `C` is absent
from some triple, or for every label `a` there is a side base with the sign opposite to `C`. -/
theorem blockers {w : κ → Fin 4 ⊕ (Fin 3 × Bool)} (hw : ∀ k, HasKind (c k) (w k)) (h : ¬Selectable c)
    (C : Fin 4) (a : Fin 3) : (∃ k, w k = .inl C) ∨ ∃ k, w k = .inr (a, !pos C a) := by
  by_contra hn
  push Not at hn
  refine h (closed_octant C a fun k => ray_of_kind (hw k) fun hs => ?_)
  rcases hk : w k with m | ⟨i, b⟩
  · rw [hk] at hs; exact hn.1 k (by rw [hk, hs])
  · rw [hk] at hs
    obtain ⟨rfl, h2⟩ := hs
    refine hn.2 k ?_
    rw [hk]; congr 2
    cases b <;> cases h3 : pos C i <;> simp_all

end SixResidual
