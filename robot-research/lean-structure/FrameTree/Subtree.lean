import FrameTree.Rays

/-!
# Subtrees of rays and points of frames
-/

namespace FrameTree
variable {K : Type*} [Field K] {v : K → ℝ}

/-- **The subtree of a ray**: the points within `v 2 / 2` of the path between its two eigenlines. -/
def S (v : K → ℝ) (I : K) (x : Fin 3 → K) : Set (Pt v) := {p | ∃ a b, HasEnds I x a b ∧ dl a b p ≤ v 2 / 2}

open Classical in
/-- `max (0, - v (c) / 2)` for `c = g ^ 2` (zero for a right angle). -/
noncomputable def gap (v : K → ℝ) (g : K) : ℝ := if g = 0 then 0 else max 0 (-v g)

theorem gap_nonneg (g : K) : 0 ≤ gap v g := by unfold gap; split_ifs; exacts [le_rfl, le_max_left _ _]
theorem gap_eq_zero {g : K} : gap v g = 0 ↔ Ge v 0 g := by
  unfold gap Ge; split_ifs with h
  · simp [h]
  · rw [max_eq_left_iff]; simp [h]

section
variable (hv : IsVal v) (two : (2 : K) ≠ 0) {I : K} (hI : I ^ 2 = -1)

omit [Field K] in
theorem same_end [Field K] {v : K → ℝ} (hv : IsVal v) {a a' b : End v} (h : det a.1 a'.1 = 0) : (∀ p : Pt v, toEnd p a = toEnd p a') ∧ (det a.1 b.1 ≠ 0 → det a'.1 b.1 ≠ 0 → ht a b = ht a' b) := by
  have h' : det a'.1 a.1 = 0 := by rw [det_comm, h, neg_zero]
  constructor
  · intro p
    refine le_antisymm (le_toEnd.2 ?_) (le_toEnd.2 ?_)
    · have k := le_toEnd.1 (le_refl (toEnd p a)); exact ⟨k.1, det_trans hv p.c.2 a.2 a'.2 k.2 (Or.inl h)⟩
    · have k := le_toEnd.1 (le_refl (toEnd p a')); exact ⟨k.1, det_trans hv p.c.2 a'.2 a.2 k.2 (Or.inl h')⟩
  · intro n n'
    exact le_antisymm ((le_ht n').2 (det_trans hv a'.2 a.2 b.2 (Or.inl h') ((le_ht n).1 le_rfl))) ((le_ht n).2 (det_trans hv a.2 a'.2 b.2 (Or.inl h) ((le_ht n').1 le_rfl)))

include hv two hI

/-- The distance from the path does not depend on the representatives. -/
theorem dl_eq {x : Fin 3 → K} (hx : ip x x = 1) {a b a' b' : End v} (h : HasEnds I x a b) (h' : HasEnds I x a' b') (p : Pt v) : dl a b p = dl a' b' p := by
  unfold ip at hx
  have da : det a.1 a'.1 = 0 := by
    refine (mul_eq_zero.1 (?_ : 2 * det a.1 a'.1 = 0)).resolve_left two
    have h1 := h.a0; have h2 := h.a1; have h3 := h'.a0; have h4 := h'.a1
    unfold det
    linear_combination -((x 0 + I * x 1) * a'.1 0 - x 2 * a'.1 1) * h1 + (x 2 * a'.1 0 + (x 0 - I * x 1) * a'.1 1) * h2 - a.1 0 * h4 + a.1 1 * h3 + (a.1 0 * a'.1 1 - a.1 1 * a'.1 0) * (x 1 ^ 2 * hI - hx)
  have db : det b.1 b'.1 = 0 := by
    refine (mul_eq_zero.1 (?_ : 2 * det b.1 b'.1 = 0)).resolve_left two
    have h1 := h.b0; have h2 := h.b1; have h3 := h'.b0; have h4 := h'.b1
    unfold det
    linear_combination -((x 0 + I * x 1) * b'.1 0 - x 2 * b'.1 1) * h1 + (x 2 * b'.1 0 + (x 0 - I * x 1) * b'.1 1) * h2 + b.1 0 * h4 - b.1 1 * h3 + (b.1 0 * b'.1 1 - b.1 1 * b'.1 0) * (x 1 ^ 2 * hI - hx)
  have n := ends_ne two h; have n' := ends_ne two h'
  have n1 : det a'.1 b.1 ≠ 0 := fun z => by
    have e : ∀ i j, a.1 i * a'.1 j = a.1 j * a'.1 i := fun i j => by unfold det at da; fin_cases i <;> fin_cases j <;> beta_reduce <;> first | rfl | (change a.1 0 * a'.1 1 = a.1 1 * a'.1 0; linear_combination da) | (change a.1 1 * a'.1 0 = a.1 0 * a'.1 1; linear_combination -da)
    obtain ⟨i, i0, -⟩ := a'.2.2
    refine n ((mul_eq_zero.1 (?_ : a'.1 i * det a.1 b.1 = 0)).resolve_left i0)
    unfold det at z ⊢; linear_combination a.1 i * z + b.1 1 * e 0 i - b.1 0 * e 1 i
  unfold dl
  rw [(same_end hv (b := b) da).1, (same_end hv (b := a) db).1, (same_end hv da).2 n n1, ht_comm hv a' b, (same_end hv db).2 (by rw [det_comm]; exact neg_ne_zero.2 n1) (by rw [det_comm]; exact neg_ne_zero.2 n'), ht_comm hv b' a']

theorem mem_S {x : Fin 3 → K} (hx : ip x x = 1) {a b : End v} (h : HasEnds I x a b) {p : Pt v} : p ∈ S v I x ↔ dl a b p ≤ v 2 / 2 :=
  ⟨fun ⟨a', b', h', l⟩ => by rwa [dl_eq hv two hI hx h h'], fun l => ⟨a, b, h, l⟩⟩

omit two hI in
/-- The subtree does not depend on the sign. -/
theorem S_neg (x : Fin 3 → K) : S v I (-x) = S v I x := by
  have key : ∀ x : Fin 3 → K, S v I x ⊆ S v I (-x) := fun x p ⟨a, b, h, l⟩ => by
    refine ⟨b, a, ⟨?_, ?_, ?_, ?_⟩, by unfold dl at *; rw [ht_comm hv b a]; linarith⟩ <;> simp only [Pi.neg_apply]
    · linear_combination -h.b0
    · linear_combination -h.b1
    · linear_combination -h.a0
    · linear_combination -h.a1
  exact Set.Subset.antisymm (by simpa using key (-x)) (key x)

/-- Subtrees are convex. -/
theorem S_convex {x : Fin 3 → K} (hx : ip x x = 1) {p q w : Pt v} (hp : p ∈ S v I x) (hq : q ∈ S v I x) (h : d p w + d w q = d p q) : w ∈ S v I x := by
  obtain ⟨a, b, e⟩ := exists_ends hv two hI hx
  rw [mem_S hv two hI hx e] at *
  exact dl_convex hv (ends_ne two e) h hp hq

/-- **Formula (5) and the gap**, in terms of the inner product. -/
theorem two_rays {x y : Fin 3 → K} {a b c e : End v} (h : HasEnds I x a b) (k : HasEnds I y c e) (ne : ip x y ^ 2 ≠ 1) :
    (det a.1 c.1 ≠ 0 ∧ det a.1 e.1 ≠ 0 ∧ det b.1 c.1 ≠ 0 ∧ det b.1 e.1 ≠ 0) ∧ max 0 (gapL a b c e - v 2) = gap v (ip x y) ∧ (ip x y = 0 → gapL a b c e = v 2) ∧
      v (1 - ip x y ^ 2) = 2 * v 2 + (ht a c + ht b e) + (ht a e + ht b c) - 2 * (ht a b + ht c e) := by
  obtain ⟨e1, e2⟩ := cross hv two hI h k
  have n := ends_ne two h; have n' := ends_ne two k
  generalize ip x y = g at *
  have g1 : 1 + g ≠ 0 := fun z => ne (by linear_combination (g - 1) * z)
  have g2 : 1 - g ≠ 0 := fun z => ne (by linear_combination (-g - 1) * z)
  have p1 := mul_ne_zero g1 (mul_ne_zero n n'); have p2 := mul_ne_zero g2 (mul_ne_zero n n')
  have q1 := p1; have q2 := p2
  rw [e1] at q1; rw [e2] at q2
  have cb := left_ne_zero_of_mul (right_ne_zero_of_mul q1); have ae := right_ne_zero_of_mul (right_ne_zero_of_mul q1)
  have eb := left_ne_zero_of_mul (right_ne_zero_of_mul q2); have ac := right_ne_zero_of_mul (right_ne_zero_of_mul q2)
  have bc : det b.1 c.1 ≠ 0 := by rw [det_comm]; exact neg_ne_zero.2 cb
  have be : det b.1 e.1 ≠ 0 := by rw [det_comm]; exact neg_ne_zero.2 eb
  have v1 := congrArg v e1; have v2 := congrArg v e2
  rw [hv.mul _ _ g1 (mul_ne_zero n n'), hv.mul _ _ n n', hv.mul _ _ two (mul_ne_zero cb ae), hv.mul _ _ cb ae, det_comm b.1 c.1, hv.neg] at v1
  rw [hv.mul _ _ g2 (mul_ne_zero n n'), hv.mul _ _ n n', hv.mul _ _ (neg_ne_zero.2 two) (mul_ne_zero eb ac), hv.mul _ _ eb ac, hv.neg, det_comm b.1 e.1, hv.neg] at v2
  have v1 : v (1 + g) = v 2 + (ht a e + ht b c) - (ht a b + ht c e) := by unfold ht; linarith
  have v2 : v (1 - g) = v 2 + (ht a c + ht b e) - (ht a b + ht c e) := by unfold ht; linarith
  have glue : gapL a b c e = v 2 - min (v (1 - g)) (v (1 + g)) := by
    unfold gapL; rw [v1, v2]; rcases le_total (ht a c + ht b e) (ht a e + ht b c) with k | k
    · rw [min_eq_left k, min_eq_left (by linarith)]; ring
    · rw [min_eq_right k, min_eq_right (by linarith)]; ring
  refine ⟨⟨ac, ae, bc, be⟩, ?_, fun z => ?_, ?_⟩
  · rw [glue]
    by_cases z : g = 0
    · subst z; unfold gap; rw [add_zero, sub_zero, hv.one]; simp
    unfold gap; rw [ite_eq_right z]
    by_cases lt : v g < 0
    · have a1 := (hv.add_eq z (y := 1) (Or.inr (by rw [hv.one]; exact lt))).2
      have a2 := (hv.add_eq (neg_ne_zero.2 z) (y := 1) (Or.inr (by rw [hv.one, hv.neg]; exact lt))).2
      rw [show 1 - g = -g + 1 by ring, add_comm 1 g, a1, a2, hv.neg, min_self]; congr 1; ring
    · have lt := not_lt.1 lt
      have b1 := hv.add 1 g one_ne_zero z g1; have b2 := hv.add 1 (-g) one_ne_zero (neg_ne_zero.2 z) (by rwa [← sub_eq_add_neg])
      rw [hv.one, min_eq_left lt] at b1; rw [hv.one, hv.neg, min_eq_left lt, ← sub_eq_add_neg] at b2
      have := le_min b2 b1
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  · rw [glue, z, add_zero, sub_zero, hv.one, min_self, sub_zero]
  · rw [show 1 - g ^ 2 = (1 + g) * (1 - g) by ring, hv.mul _ _ g1 g2, v1, v2]; ring

/-- **(1)**: the distance between two subtrees. -/
theorem dist_rays {x y : Fin 3 → K} (hx : ip x x = 1) (hy : ip y y = 1) (ne : ip x y ^ 2 ≠ 1) :
    (∃ p ∈ S v I x, ∃ q ∈ S v I y, d p q = gap v (ip x y)) ∧ ∀ p ∈ S v I x, ∀ q ∈ S v I y, gap v (ip x y) ≤ d p q := by
  obtain ⟨a, b, h⟩ := exists_ends hv two hI hx; obtain ⟨c, e, k⟩ := exists_ends hv two hI hy
  obtain ⟨⟨ac, ae, bc, be⟩, G, -, -⟩ := two_rays hv two hI h k ne
  have ab := ends_ne two h; have ce := ends_ne two k
  have t := two_nonneg hv two
  have g0 := gapL_nonneg hv ab ac ae bc be ce
  rw [← G]
  constructor
  · by_cases le : gapL a b c e ≤ v 2
    · obtain ⟨w, w1, w2⟩ := between_paths hv ab ac ae bc be ce (α := gapL a b c e / 2) (β := gapL a b c e / 2) (by linarith) (by linarith) (by ring)
      exact ⟨w, (mem_S hv two hI hx h).2 (by linarith), w, (mem_S hv two hI hy k).2 (by linarith), by rw [d_self, max_eq_left (by linarith)]⟩
    · have le := not_le.1 le
      obtain ⟨p, p1, p2⟩ := between_paths hv ab ac ae bc be ce (α := v 2 / 2) (β := gapL a b c e - v 2 / 2) (by linarith) (by linarith) (by ring)
      obtain ⟨q, q1, q2⟩ := dl_proj hv ce p
      obtain ⟨w, w1, w2⟩ := geodesic hv p q (α := gapL a b c e - v 2) (by linarith) (by linarith)
      have := dl_lip hv c e q w; rw [d_comm hv q w] at this
      exact ⟨p, (mem_S hv two hI hx h).2 p1.le, w, (mem_S hv two hI hy k).2 (by linarith), by rw [w1, max_eq_right (by linarith)]⟩
  · intro p hp q hq
    rw [mem_S hv two hI hx h] at hp; rw [mem_S hv two hI hy k] at hq
    have l := dl_lip hv c e q p; rw [d_comm hv q p] at l
    have := gapL_le hv ab ac ae bc be ce p
    exact max_le (d_nonneg _ _) (by linarith)

/-- **(6)**, in the form used for separators: two points in both subtrees. -/
theorem overlap_rays {x y : Fin 3 → K} (hx : ip x x = 1) (hy : ip y y = 1) (ne : ip x y ^ 2 ≠ 1) {p q : Pt v} (p1 : p ∈ S v I x) (p2 : p ∈ S v I y) (q1 : q ∈ S v I x) (q2 : q ∈ S v I y) :
    min (2 * d p q) (d p q + v 2) ≤ v (1 - ip x y ^ 2) := by
  obtain ⟨a, b, h⟩ := exists_ends hv two hI hx; obtain ⟨c, e, k⟩ := exists_ends hv two hI hy
  obtain ⟨⟨ac, ae, bc, be⟩, -, -, V⟩ := two_rays hv two hI h k ne
  rw [mem_S hv two hI hx h] at p1 q1; rw [mem_S hv two hI hy k] at p2 q2
  have := overlap_bound hv (ends_ne two h) ac ae bc be (ends_ne two k) p1 p2 q1 q2
  rw [V]; rcases min_le_iff.1 this with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

/-- **Perpendicular rays meet in exactly one point.** -/
theorem perp_one {x y : Fin 3 → K} (hx : ip x x = 1) (hy : ip y y = 1) (o : ip x y = 0) : (∃ p, p ∈ S v I x ∧ p ∈ S v I y) ∧ ∀ p q, p ∈ S v I x → p ∈ S v I y → q ∈ S v I x → q ∈ S v I y → d p q = 0 := by
  have ne : ip x y ^ 2 ≠ 1 := by rw [o]; simp
  constructor
  · obtain ⟨⟨p, p1, q, q1, e⟩, -⟩ := dist_rays hv two hI hx hy ne
    obtain ⟨a, b, h⟩ := exists_ends hv two hI hx; obtain ⟨c, e, k⟩ := exists_ends hv two hI hy
    obtain ⟨⟨ac, ae, bc, be⟩, -, G, -⟩ := two_rays hv two hI h k ne
    have t := two_nonneg hv two
    obtain ⟨w, w1, w2⟩ := between_paths hv (ends_ne two h) ac ae bc be (ends_ne two k) (α := v 2 / 2) (β := v 2 / 2) (by linarith) (by linarith) (by rw [G o]; ring)
    exact ⟨w, (mem_S hv two hI hx h).2 w1.le, (mem_S hv two hI hy k).2 w2.le⟩
  · intro p q p1 p2 q1 q2
    have := overlap_rays hv two hI hx hy ne p1 p2 q1 q2
    rw [o] at this; have t := two_nonneg hv two; have n := d_nonneg p q
    rw [show (1 : K) - 0 ^ 2 = 1 by ring, hv.one] at this
    rcases min_le_iff.1 this with h | h <;> linarith
end
end FrameTree
