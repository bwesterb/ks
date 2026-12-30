import FiveUntouched.Reduce

/-!
# Four untouched bases at a ray in exactly three bases: two of the three have all rays shared (math-model 024b)
-/

open scoped InnerProductSpace
open Ring

namespace FiveUntouched
namespace Shared

/-! ### The numbers -/

/-- The equations of a conflict with two projection lines (types I and II of the text). -/
def Bad (r : ℝ) : Prop := (∃ m, r ^ (m + 1) = 1 - r) ∨ ∃ m, r ^ (2 * m + 1) * (2 - r) ^ 2 = 1 - r

theorem pow_le_of {l h s : ℝ} (l0 : 0 ≤ l) (h1 : l ≤ s) (h2 : s ≤ h) (s1 : s ≤ 1) {a b : ℕ} (hab : a ≤ b) : l ^ b ≤ s ^ a ∧ s ^ b ≤ h ^ a := by
  have s0 := l0.trans h1
  exact ⟨(pow_le_pow_left₀ l0 h1 b).trans (pow_le_pow_of_le_one s0 s1 hab),
    (pow_le_pow_of_le_one s0 s1 hab).trans (pow_le_pow_left₀ s0 h2 a)⟩

/-- Neither equation holds in the bracket `[l, h]`. -/
theorem not_bad {l h s : ℝ} (l0 : 0 ≤ l) (h1 : l ≤ s) (h2 : s ≤ h) (s1 : s ≤ 1) (hh : h ≤ 1) (P Q : ℕ) (p1 : 1 - l < l ^ (P + 1)) (p2 : h ^ (P + 2) < 1 - h)
    (q1 : 1 - l < l ^ (2 * Q + 1) * (2 - h) ^ 2) (q2 : h ^ (2 * Q + 3) * (2 - l) ^ 2 < 1 - h) : ¬Bad s := by
  have s0 := l0.trans h1
  rintro (⟨m, e⟩ | ⟨m, e⟩)
  · rcases Nat.lt_or_ge P m with k | k
    · have := (pow_le_of l0 h1 h2 s1 (show P + 2 ≤ m + 1 by omega)).2; linarith
    · have := (pow_le_of l0 h1 h2 s1 (show m + 1 ≤ P + 1 by omega)).1; linarith
  · have a1 : (2 - h) ^ 2 ≤ (2 - s) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have a2 : (2 - s) ^ 2 ≤ (2 - l) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    rcases Nat.lt_or_ge Q m with k | k
    · have := (pow_le_of l0 h1 h2 s1 (show 2 * Q + 3 ≤ 2 * m + 1 by omega)).2
      have := mul_le_mul this a2 (sq_nonneg _) (pow_nonneg (l0.trans (h1.trans h2)) _); linarith
    · have := (pow_le_of l0 h1 h2 s1 (show 2 * m + 1 ≤ 2 * Q + 1 by omega)).1
      have := mul_le_mul this a1 (sq_nonneg _) (pow_nonneg s0 _); linarith

/-- The two orders cannot both have a conflict. -/
theorem not_both {r s : ℝ} (r0 : 0 < r) (r1 : r ≤ 2 / 3) (hs : s * (4 - 3 * r) = 4 * (1 - r)) (h : Bad r) : ¬Bad s := by
  have d : 0 < 4 - 3 * r := by linarith
  have s1 : s ≤ 1 := by nlinarith
  -- brackets for s from brackets for r
  have br : ∀ a b : ℝ, a ≤ r → r ≤ b → b ≤ 2 / 3 → 4 * (1 - b) / (4 - 3 * b) ≤ s ∧ s ≤ 4 * (1 - a) / (4 - 3 * a) := by
    intro a b ha hb hb1
    have hs' : s = 4 * (1 - r) / (4 - 3 * r) := by rw [eq_div_iff d.ne']; exact hs
    rw [hs']
    constructor
    · rw [div_le_div_iff₀ (by linarith) d]; nlinarith
    · rw [div_le_div_iff₀ d (by linarith)]; nlinarith
  rcases h with ⟨m, e⟩ | ⟨m, e⟩
  · rcases Nat.lt_or_ge m 2 with k | k
    · interval_cases m
      · have e : r = 1 - r := by simpa using e
        have : r = 1 / 2 := by linarith
        obtain ⟨b1, b2⟩ := br (1 / 2) (1 / 2) (by linarith) (by linarith) (by norm_num)
        norm_num at b1 b2
        exact not_bad (l := 4 / 5) (h := 4 / 5) (by norm_num) b1 b2 s1 (by norm_num) 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have e : r ^ 2 = 1 - r := e
        obtain ⟨b1, b2⟩ := br (618 / 1000) (6181 / 10000) (by nlinarith) (by nlinarith) (by norm_num)
        exact not_bad (l := 7119 / 10000) (h := 7121 / 10000) (by norm_num) (le_trans (by norm_num) b1) (b2.trans (by norm_num)) s1 (by norm_num)
          2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exfalso
      have := (pow_le_of le_rfl r0.le r1 (by linarith) (show 3 ≤ m + 1 by omega)).2
      norm_num at this; linarith
  · rcases Nat.lt_or_ge m 2 with k | k
    · interval_cases m
      · have e : r * (2 - r) ^ 2 = 1 - r := by simpa using e
        obtain ⟨b1, b2⟩ := br (2451 / 10000) (2452 / 10000) (by
            by_contra hh; push Not at hh
            have : (r - 2451 / 10000) * (r ^ 2 - (4 - 2451 / 10000) * r + 5 - 2451 / 10000 * (4 - 2451 / 10000)) < 0 :=
              mul_neg_of_neg_of_pos (by linarith) (by nlinarith)
            nlinarith) (by
            by_contra hh; push Not at hh
            have : 0 < (r - 2452 / 10000) * (r ^ 2 - (4 - 2452 / 10000) * r + 5 - 2452 / 10000 * (4 - 2452 / 10000)) :=
              mul_pos (by linarith) (by nlinarith)
            nlinarith) (by norm_num)
        exact not_bad (l := 92488 / 100000) (h := 92493 / 100000) (by norm_num) (le_trans (by norm_num) b1) (b2.trans (by norm_num)) s1 (by norm_num)
          32 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have e : r ^ 3 * (2 - r) ^ 2 = 1 - r := e
        -- the left side increases on `[0, 2/3]`
        have mono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2 / 3 → a ^ 3 * (2 - a) ^ 2 ≤ b ^ 3 * (2 - b) ^ 2 := by
          intro a b a0 ab b1
          have k1 : a * (2 - a) ≤ b * (2 - b) := by nlinarith
          have k2 : (a * (2 - a)) ^ 2 ≤ (b * (2 - b)) ^ 2 := pow_le_pow_left₀ (mul_nonneg a0 (by linarith)) k1 2
          have := mul_le_mul ab k2 (sq_nonneg _) (a0.trans ab)
          calc _ = a * (a * (2 - a)) ^ 2 := by ring
            _ ≤ _ := this
            _ = _ := by ring
        obtain ⟨b1, b2⟩ := br (5906 / 10000) (5907 / 10000) (by
            by_contra hh; push Not at hh
            have := mono r (5906 / 10000) r0.le hh.le (by norm_num)
            norm_num at this; linarith) (by
            by_contra hh; push Not at hh
            have := mono (5907 / 10000) r (by norm_num) hh.le r1
            norm_num at this; linarith) (by norm_num)
        exact not_bad (l := 7348 / 10000) (h := 7350 / 10000) (by norm_num) (le_trans (by norm_num) b1) (b2.trans (by norm_num)) s1 (by norm_num)
          3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exfalso
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le k
      have a1 := (pow_le_of le_rfl r0.le r1 (by linarith) (show 3 ≤ 2 * n + 3 by omega)).2
      have a2 : (r * (2 - r)) ^ 2 ≤ (8 / 9) ^ 2 := pow_le_pow_left₀ (mul_nonneg r0.le (by linarith)) (by nlinarith) 2
      have e' : r ^ (2 * n + 3) * (r * (2 - r)) ^ 2 = 1 - r := by rw [← e]; ring
      have h3 := mul_le_mul a1 a2 (sq_nonneg _) (by positivity)
      rw [e'] at h3
      norm_num at h3; linarith

/-! ### Words with one or two projection lines -/

/-- The equation of a word, without the costs. -/
def Ch (g : Fin 4 → ℝ) (D : Fin 4 → Fin 4 → ℝ) (z : Fin 4) : ℝ → Fin 4 → List (Fin 4) → Prop
  | X, a, [] => a ≠ z ∧ X * D a z * g z = 1
  | X, a, l :: L => a ≠ l ∧ Ch g D z (X * D a l) l L

theorem ch_of_run {g : Fin 4 → ℝ} {D : Fin 4 → Fin 4 → ℝ} {m : Fin 4 → ℝ → ℕ} {σ : Bool} {z : Fin 4} :
    ∀ (L : List (Fin 4)) (X : ℝ) (a : Fin 4) (f : Bool), Run g D m σ z X a f L → Ch g D z X a L := by
  intro L
  induction L with
  | nil => intro X a f h; exact h
  | cons l L ih => rintro X a f ⟨h1, -, h2⟩; exact ⟨h1, ih _ _ _ h2⟩

section two
variable {g : Fin 4 → ℝ} {D : Fin 4 → Fin 4 → ℝ} {A j : Fin 4} {r J : ℝ} {z : Fin 4}
  (hA1 : A ≠ 1) (hAj : A ≠ j) (hj1 : j ≠ 1) (gA : g A = 1)
  (DA : D A 1 = r) (DA' : D 1 A = r) (jA : D A j * g j = 1) (jC : D 1 j * g j = J)

/-- Weight of an end `z` whose last projection line is `t`. -/
noncomputable def wt (g : Fin 4 → ℝ) (A : Fin 4) (J : ℝ) (j z t : Fin 4) : ℝ := if t = A then 1 else if z = j then J else g 1

include hA1 hAj hj1 gA DA DA' jA jC
theorem walk (hz : z = A ∨ z = 1 ∨ z = j) : ∀ (L : List (Fin 4)) (X : ℝ) (a : Fin 4), (∀ l ∈ L, l = A ∨ l = 1) → (a = A ∨ a = 1) → Ch g D z X a L →
    ∃ n t, (t = A ∨ t = 1) ∧ (Even n ↔ t = a) ∧ (z ≠ j → t = z) ∧ X * r ^ n * wt g A J j z t = 1 := by
  intro L
  induction L with
  | nil =>
    rintro X a - ha ⟨h1, h2⟩
    rcases hz with rfl | rfl | rfl
    · rcases ha with rfl | rfl
      · exact absurd rfl h1
      · exact ⟨1, z, Or.inl rfl, by simp [hA1], fun _ => rfl, by rw [DA', gA] at h2; simpa [wt] using h2⟩
    · rcases ha with rfl | rfl
      · exact ⟨1, 1, Or.inr rfl, by simp [hA1.symm], fun _ => rfl, by rw [DA] at h2; simpa [wt, hA1.symm, hj1.symm] using h2⟩
      · exact absurd rfl h1
    · refine ⟨0, a, ha, by simp, fun h => absurd rfl h, ?_⟩
      rcases ha with rfl | rfl
      · rw [mul_assoc, jA] at h2; simpa [wt] using h2
      · rw [mul_assoc, jC] at h2; simpa [wt, hA1.symm] using h2
  | cons l L ih =>
    rintro X a hL ha ⟨h1, h2⟩
    have hl := hL l (by simp)
    obtain ⟨n, t, k1, k2, k3, k4⟩ := ih _ l (fun x hx => hL x (by simp [hx])) hl h2
    have hD : D a l = r := by
      rcases ha with rfl | rfl <;> rcases hl with rfl | rfl
      exacts [absurd rfl h1, DA, DA', absurd rfl h1]
    refine ⟨n + 1, t, k1, ?_, k3, by rw [hD] at k4; rw [← k4]; ring⟩
    rw [Nat.even_add_one, k2]
    rcases ha with rfl | rfl <;> rcases hl with rfl | rfl <;> rcases k1 with rfl | rfl <;> simp_all [eq_comm]

variable (jA' : D j A = D A j) (jC' : D j 1 = D 1 j) (r0 : 0 < r) (r1 : r < 1) (gC : g 1 = (1 - r)⁻¹) (hJ : J * r = (2 - r) ^ 2)
include jA' jC' r0 r1 gC hJ

/-- Every word with a root on line 1 gives an equation of type I or II. -/
theorem bad_of_word (hz : z = A ∨ z = 1 ∨ z = j) {a : Fin 4} (ha : a = A ∨ a = 1 ∨ a = j) (h1 : a = 1 ∨ z = 1) {L : List (Fin 4)}
    (hL : ∀ l ∈ L, l = A ∨ l = 1) (h : Ch g D z (g a) a L) : Bad r := by
  have W := walk (z := z) hA1 hAj hj1 gA DA DA' jA jC hz
  have r' : (1 - r) ≠ 0 := by linarith
  have J0 : J = (2 - r) ^ 2 / r := by rw [eq_div_iff r0.ne']; exact hJ
  have J1 : 1 < J := by rw [J0, lt_div_iff₀ r0]; nlinarith
  have C1 : 1 < (1 - r)⁻¹ := (one_lt_inv₀ (by linarith)).2 (by linarith)
  -- one end is the root on line 1; the other end has weight `w`
  have fin : ∀ (n : ℕ) (w : ℝ), (w = 1 ∧ ¬Even n) ∨ ((w = J ∨ w = (1 - r)⁻¹) ∧ Even n) → (1 - r)⁻¹ * r ^ n * w = 1 → Bad r := by
    rintro n w (⟨rfl, hn⟩ | ⟨rfl | rfl, k, rfl⟩) e
    · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.1 hn
      refine Or.inl ⟨2 * k, ?_⟩
      field_simp at e; linarith
    · cases k with
      | zero => exfalso; simp at e; nlinarith
      | succ k =>
        refine Or.inr ⟨k, ?_⟩
        rw [J0, show k + 1 + (k + 1) = 2 * k + 1 + 1 by ring, pow_succ] at e
        field_simp at e; linarith
    · cases k with
      | zero => exfalso; simp at e; nlinarith
      | succ k =>
        refine Or.inl ⟨k, ?_⟩
        have : r ^ (k + 1 + (k + 1)) = (r ^ (k + 1)) ^ 2 := by rw [← pow_mul]; congr 1; ring
        rw [this] at e
        have e : (r ^ (k + 1)) ^ 2 = (1 - r) ^ 2 := by field_simp at e; linarith
        exact (pow_left_inj₀ (by positivity) (by linarith) two_ne_zero).1 e
  -- a start on line `A` or 1
  have start : ∀ (X : ℝ) (b : Fin 4) (L : List (Fin 4)), (∀ l ∈ L, l = A ∨ l = 1) → (b = A ∨ b = 1) → Ch g D z X b L →
      (X = (1 - r)⁻¹ ∧ b = 1) ∨ (z = 1 ∧ ((X = 1 ∧ b = A) ∨ (X = J ∧ b = 1))) → Bad r := by
    intro X b L hL hb h hX
    obtain ⟨n, t, k1, k2, k3, k4⟩ := W L X b hL hb h
    rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, hX⟩
    · refine fin n _ ?_ k4
      rcases k1 with rfl | rfl
      · exact Or.inl ⟨by simp [wt], fun h => hA1 (k2.1 h)⟩
      · refine Or.inr ⟨?_, k2.2 rfl⟩
        unfold wt; rw [ite_eq_right hA1.symm, gC]; split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
    · have ht := k3 hj1.symm
      subst ht
      have hw : wt g A J j 1 1 = (1 - r)⁻¹ := by unfold wt; rw [ite_eq_right hA1.symm, ite_eq_right hj1.symm, gC]
      rw [hw] at k4
      refine fin n X ?_ ((by ring : _ = X * r ^ n * (1 - r)⁻¹).trans k4)
      rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, fun h => hA1 (k2.1 h).symm⟩
      · exact Or.inr ⟨Or.inl rfl, k2.2 rfl⟩
  rcases ha with rfl | rfl | rfl
  · exact start _ _ L hL (Or.inl rfl) h (Or.inr ⟨h1.resolve_left hA1, Or.inl ⟨gA, rfl⟩⟩)
  · exact start _ _ L hL (Or.inr rfl) h (Or.inl ⟨gC, rfl⟩)
  · have hz1 := h1.resolve_left hj1
    cases L with
    | nil =>
      obtain ⟨-, h⟩ := h
      rw [hz1, jC', mul_comm (g a), jC, gC] at h
      exfalso; nlinarith
    | cons l L =>
      obtain ⟨-, h⟩ := h
      have hl := hL l (by simp)
      refine start _ _ L (fun x hx => hL x (by simp [hx])) hl h (Or.inr ⟨hz1, ?_⟩)
      rcases hl with rfl | rfl
      · exact Or.inl ⟨by rw [jA', mul_comm, jA], rfl⟩
      · exact Or.inr ⟨by rw [jC', mul_comm, jC], rfl⟩
end two

/-! ### Squared cosines by index -/

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem dc_diff (c : Fin 3 → ℝ) (g : Fin 3) (x : ℝ) (sd : Fin 2) {o i j k : Fin 3} {a b : Fin 4} (ha : a ≠ 3) (hb : b ≠ 3) (h1 : a = 1 ∨ b = 1)
    (ia : idx o a = i) (ib : idx o b = j) (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) :
    dc c g x sd o a b = c k / ((1 - c i) * (1 - c j)) := by
  have key : ∀ (o i j k : Fin 3) (a b : Fin 4), a ≠ 3 → b ≠ 3 → (a = 1 ∨ b = 1) → idx o a = i → idx o b = j → i ≠ j → k ≠ i → k ≠ j →
      (a = 0 ∧ b = 1 ∧ i = o ∧ j = o + 1 ∧ k = o + 2) ∨ (a = 1 ∧ b = 0 ∧ i = o + 1 ∧ j = o ∧ k = o + 2) ∨
      (a = 1 ∧ b = 2 ∧ i = o + 1 ∧ j = o + 2 ∧ k = o) ∨ (a = 2 ∧ b = 1 ∧ i = o + 2 ∧ j = o + 1 ∧ k = o) := by decide +kernel
  rcases key o i j k a b ha hb h1 ia ib ij ki kj with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · unfold dc; simp
  · unfold dc; simp [mul_comm]
  · unfold dc; simp
  · unfold dc; simp [mul_comm]

theorem one_sub_pos {c : Fin 3 → ℝ} (hc : Heights c) (i : Fin 3) : 0 < 1 - c i := by
  have h0 := hc.pos 0; have h1 := hc.pos 1; have h2 := hc.pos 2; have := hc.sum
  have : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases this with rfl | rfl | rfl <;> linarith

/-- Words with one projection line `a`, for two roots of different parity (first case of the text). -/
theorem one_line {c : Fin 3 → ℝ} (hc : Heights c) {o i j k : Fin 3} {a b : Fin 4} (ha : a ≠ 3) (hb : b ≠ 3) (h1 : a = 1 ∨ b = 1)
    (ia : idx o a = i) (ib : idx o b = j) (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) (hjk : c j ≤ c k) {p z : Fin 4} (hp : p = a ∨ p = b) (hz : z = a ∨ z = b)
    {L : List (Fin 4)} (hL : ∀ l ∈ L, l = a) (h : Ch (hn c o) (dc c 0 0 0 o) z (hn c o p) p L) : False := by
  have ci := hc.pos i; have cj := hc.pos j; have ck := hc.pos k
  have mi := one_sub_pos hc i; have mj := one_sub_pos hc j
  have Dab := dc_diff c 0 0 0 ha hb h1 ia ib ij ki kj
  have Dba := dc_diff c 0 0 0 hb ha h1.symm ib ia ij.symm kj ki
  have ga : hn c o a = (1 - c i) / c i := by unfold hn; rw [ia]
  have gb : hn c o b = (1 - c j) / c j := by unfold hn; rw [ib]
  have n1 : c i * c j < c k := by nlinarith
  have n2 : c j * (1 - c i) < c k := by nlinarith
  match L, hL, h with
  | [], _, ⟨h0, h⟩ =>
    have : c k = c i * c j := by
      rcases hp with rfl | rfl <;> rcases hz with rfl | rfl
      · exact absurd rfl h0
      · rw [ga, gb, Dab] at h; field_simp at h; linarith
      · rw [ga, gb, Dba] at h; field_simp at h; linarith
      · exact absurd rfl h0
    linarith
  | [l], hL, ⟨h0, h2, h⟩ =>
    have := hL l (by simp)
    subst this
    rcases hp with rfl | rfl
    · exact h0 rfl
    rcases hz with rfl | rfl
    · exact h2 rfl
    rw [gb, Dab, Dba] at h
    have e : (c k / (c j * (1 - c i))) ^ 2 = 1 := by refine Eq.trans ?_ h; field_simp
    have : 1 < c k / (c j * (1 - c i)) := (one_lt_div (mul_pos cj mi)).2 n2
    nlinarith
  | l :: l' :: L, hL, ⟨_, h2, _⟩ => exact h2 ((hL l (by simp)).trans (hL l' (by simp)).symm)

end Shared

namespace Core
variable {V : Type} [Fintype V] {F : Flat V} {C : Core F}
open Shared

/-- One choice: its word uses only lines whose horizontal ray lies in a base with two slopes. -/
theorem word (hn : C.Nice) (hno : ∀ u u', ¬Two C u u') (o : Fin 3) (e : Fin 2) (ρ : Fin 4) (hρ : C.c 0 = 1 / 2 → (ρ = 2 ∨ ρ = 3) ∧ o ≠ 2) :
    ∃ (a z : Fin 4) (σ : Bool) (L : List (Fin 4)), Al ρ a σ ∧ Al ρ z (!σ) ∧
      (∀ l ∈ L, l ≠ 3 ∧ Busy F (C.h (idx o l) (par (turns (e4 e) l)))) ∧
      Ch (FiveUntouched.hn C.c o) (dc C.c 0 0 0 o) z (FiveUntouched.hn C.c o a) a L := by
  have x : Ext C o e False 0 F.o := ⟨False.elim, False.elim, False.elim, False.elim, False.elim,
    fun u u' h1 h2 h3 h4 h5 h6 => absurd (two_of h1 h2 h3 h4 h5 h6) (hno u u')⟩
  let c1 : C.Choice := mkChoice hn x ρ hρ
  obtain ⟨q, q', σ, L, h0, h1, h2, h3⟩ := c1.exists_run
  have on3 : ∀ l, c1.on l → l ≠ 3 := fun l h => h.elim id False.elim
  refine ⟨lam e ρ q, lam e ρ q', σ, L, al' e ρ q σ h1, al' e ρ q' (!σ) ?_, fun l hl => ⟨on3 l (h0 l hl).1, ?_⟩, ?_⟩
  · rw [← show _ ↔ q' = turns (e4 e) (lam e ρ q') from h2]; cases σ <;> simp
  · have := (h0 l hl).2
    have eG : c1.sel.G l = C.h (idx o l) (par (turns (e4 e) l)) := by
      show c1.G l = _; unfold Choice.G; rw [ite_eq_right (on3 l (h0 l hl).1)]; rfl
    rw [eG] at this; exact this
  · have hg : ∀ l : Fin 4, l ≠ 3 → c1.g l = FiveUntouched.hn C.c o l := fun l _ => C.hc _
    have := run_congr (on := c1.on) (g' := FiveUntouched.hn C.c o) (D' := dc C.c 0 0 0 o) hg
      (fun a b ha hb hab => C.dc_core c1 (on3 a ha) (on3 b hb) hab 0 0 0) (lam3' e ρ q') (Or.inl (lam3' e ρ q')) L _ _ true
      (Or.inl (lam3' e ρ q)) (fun l hl => (h0 l hl).1) h3
    rw [show c1.g (c1.lam q) = _ from hg _ (lam3' e ρ q)] at this
    exact ch_of_run _ _ _ _ this

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem comb : ∀ i j k : Fin 3, i ≠ j → k ≠ i → k ≠ j → ∀ sj sk : Fin 2, ∃ (o : Fin 3) (e : Fin 2) (ρ : Fin 4) (a b : Fin 4),
    a ≠ 3 ∧ b ≠ 3 ∧ (a = 1 ∨ b = 1) ∧ idx o a = i ∧ idx o b = j ∧ par (turns (e4 e) b) = sj ∧
    (∀ l : Fin 4, l ≠ 3 → l = a ∨ l = b ∨ (idx o l = k ∧ par (turns (e4 e) l) = sk)) ∧ ∀ (l : Fin 4) (σ : Bool), Al ρ l σ → l = a ∨ l = b := by
  decide +kernel

theorem al2 : ∀ (a z : Fin 4) (σ : Bool), Al 2 a σ → Al 2 z (!σ) → (a = 1 ∨ z = 1) ∧ a ≠ 3 ∧ z ≠ 3 := by decide
theorem le2 : ∀ l : Fin 4, l ≠ 3 → l = 0 ∨ l = 1 ∨ l = 2 := by decide

/-- If at most the pair `i0` has both horizontal rays in further bases, there is a colouring. -/
theorem two_pairs (hn : C.Nice) (hno : ∀ u u', ¬Two C u u') (i0 : Fin 3) (hb : ∀ i ≠ i0, ∃ s, ¬Busy F (C.h i s)) : False := by
  have hc := hn.heights
  have p0 := hc.pos 0; have p1 := hc.pos 1; have p2 := hc.pos 2
  have s := hc.sum; have l1 := hc.le1; have l2 := hc.le2
  by_cases hh : C.c 0 = 1 / 2
  · -- the pair at height 1/2 has both rays in further bases
    have h0 : i0 = 0 := by
      by_contra hne
      obtain ⟨s, hs⟩ := hb 0 (Ne.symm hne)
      apply hs
      have P1 : pd (C.P 0) (C.P 0) = 1 := by rw [C.hc, hh]; norm_num
      have hp : par (s.castLE (by norm_num) : Fin 4) = s := (by decide : ∀ s : Fin 2, par (s.castLE (by norm_num) : Fin 4) = s) s
      have hp2 : par (s.castLE (by norm_num) + 2 : Fin 4) = s := (by decide : ∀ s : Fin 2, par (s.castLE (by norm_num) + 2 : Fin 4) = s) s
      refine ⟨C.w (s.castLE (by norm_num)) 0, C.w (s.castLE (by norm_num) + 2) 0, C.zw _ _, C.zw _ _, ?_, ?_, ?_⟩
      · rw [C.pw]; exact (C.h_perp _ _ _).2 (by rw [hp])
      · rw [C.pw]; exact (C.h_perp _ _ _).2 (by rw [hp2])
      · rw [C.pw, C.pw, pd_rot_rot, add_sub_cancel_left]
        show pd (C.P 0) (-C.P 0) = -1; rw [pd_neg_right, P1]
    subst h0
    obtain ⟨s1, b1⟩ := hb 1 (by decide)
    obtain ⟨s2, b2⟩ := hb 2 (by decide)
    set c := C.c with hcd
    have m1 : 0 < 1 - c 1 := by linarith
    have m2 : 0 < 1 - c 2 := by linarith
    have q1 : c 1 = 1 / 2 - c 2 := by linarith
    -- the two orders
    have g00 : FiveUntouched.hn c 0 0 = 1 := by show (1 - c 0) / c 0 = 1; rw [hh]; norm_num
    have g01 : FiveUntouched.hn c 0 1 = (1 - c 1) / c 1 := rfl
    have g02 : FiveUntouched.hn c 0 2 = (1 - c 2) / c 2 := rfl
    have g10 : FiveUntouched.hn c 1 0 = (1 - c 1) / c 1 := rfl
    have g11 : FiveUntouched.hn c 1 1 = (1 - c 2) / c 2 := rfl
    have g12 : FiveUntouched.hn c 1 2 = 1 := by show (1 - c 0) / c 0 = 1; rw [hh]; norm_num
    have d01 : dc c 0 0 0 0 0 1 = 2 * c 2 / (1 - c 1) := by
      rw [dc_diff c 0 0 0 (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide), hh]; field_simp; norm_num
    have d10 : dc c 0 0 0 0 1 0 = 2 * c 2 / (1 - c 1) := by
      rw [dc_diff c 0 0 0 (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide), hh]; field_simp; norm_num
    have d12 : dc c 0 0 0 0 1 2 = 1 / 2 / ((1 - c 1) * (1 - c 2)) := by
      rw [dc_diff c 0 0 0 (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide), hh]
    have d21 : dc c 0 0 0 0 2 1 = 1 / 2 / ((1 - c 1) * (1 - c 2)) := by
      rw [dc_diff c 0 0 0 (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide), hh, mul_comm (1 - c 2)]
    have d02 : dc c 0 0 0 0 0 2 = c 2 / (1 - c 2) := by
      show c 0 * c 2 / ((1 - c 0) * (1 - c 2)) = _; rw [hh]; field_simp; norm_num
    have d20 : dc c 0 0 0 0 2 0 = c 2 / (1 - c 2) := by
      show c 0 * c 2 / ((1 - c 0) * (1 - c 2)) = _; rw [hh]; field_simp; norm_num
    have e01 : dc c 0 0 0 1 0 1 = 1 / 2 / ((1 - c 2) * (1 - c 1)) := by
      rw [dc_diff c 0 0 0 (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide), hh, mul_comm (1 - c 1)]
    have e10 : dc c 0 0 0 1 1 0 = 1 / 2 / ((1 - c 2) * (1 - c 1)) := by
      rw [dc_diff c 0 0 0 (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide), hh]
    have e12 : dc c 0 0 0 1 1 2 = 2 * c 1 / (1 - c 2) := by
      rw [dc_diff c 0 0 0 (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide), hh]; field_simp; norm_num
    have e21 : dc c 0 0 0 1 2 1 = 2 * c 1 / (1 - c 2) := by
      rw [dc_diff c 0 0 0 (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide), hh]; field_simp; norm_num
    have e02 : dc c 0 0 0 1 0 2 = c 1 / (1 - c 1) := by
      show c 1 * c 0 / ((1 - c 1) * (1 - c 0)) = _; rw [hh]; field_simp; norm_num
    have e20 : dc c 0 0 0 1 2 0 = c 1 / (1 - c 1) := by
      show c 1 * c 0 / ((1 - c 1) * (1 - c 0)) = _; rw [hh]; field_simp; norm_num
    by_cases h12 : s1 = s2
    · -- two projection lines, either order
      subst h12
      have B0 : Bad (2 * c 2 / (1 - c 1)) := by
        obtain ⟨a, z, σ, L, a1, a2, hL, h⟩ := word hn hno 0 s1 2 (fun _ => ⟨Or.inl rfl, by decide⟩)
        obtain ⟨a3, a4, a5⟩ := al2 a z σ a1 a2
        have hL' : ∀ l ∈ L, l = 0 ∨ l = 1 := by
          intro l hl
          obtain ⟨k1, k2⟩ := hL l hl
          rcases le2 l k1 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso; apply b2
            have : par (turns (e4 s1) 2) = s1 := (by decide : ∀ s : Fin 2, par (turns (e4 s) 2) = s) s1
            rw [this] at k2; exact k2
        refine bad_of_word (A := 0) (j := 2) (J := 1 / (2 * c 2 * (1 - c 1))) (by decide) (by decide) (by decide) g00 d01 d10
          (by rw [d02, g02]; field_simp) (by rw [d12, g02]; field_simp) (by rw [d20, d02]) (by rw [d21, d12]) (by positivity)
          (by rw [div_lt_one m1]; linarith) ?_ ?_ (le2 z a5) (le2 a a4) a3 hL' h
        · rw [g01, one_sub_div m1.ne', show 1 - c 1 - 2 * c 2 = c 1 by linarith, inv_div]
        · have : 2 - 2 * c 2 / (1 - c 1) = 1 / (1 - c 1) := by field_simp; linarith
          rw [this]; field_simp
      have B1 : Bad (2 * c 1 / (1 - c 2)) := by
        obtain ⟨a, z, σ, L, a1, a2, hL, h⟩ := word hn hno 1 s1 2 (fun _ => ⟨Or.inl rfl, by decide⟩)
        obtain ⟨a3, a4, a5⟩ := al2 a z σ a1 a2
        have hL' : ∀ l ∈ L, l = 2 ∨ l = 1 := by
          intro l hl
          obtain ⟨k1, k2⟩ := hL l hl
          rcases le2 l k1 with rfl | rfl | rfl
          · exfalso; apply b1
            have : par (turns (e4 s1) 0) = s1 := (by decide : ∀ s : Fin 2, par (turns (e4 s) 0) = s) s1
            rw [this] at k2; exact k2
          · exact Or.inr rfl
          · exact Or.inl rfl
        have r3 : ∀ l : Fin 4, l ≠ 3 → l = 2 ∨ l = 1 ∨ l = 0 := by decide
        refine bad_of_word (A := 2) (j := 0) (J := 1 / (2 * c 1 * (1 - c 2))) (by decide) (by decide) (by decide) g12 e21 e12
          (by rw [e20, g10]; field_simp) (by rw [e10, g10]; field_simp) (by rw [e02, e20]) (by rw [e01, e10]) (by positivity)
          (by rw [div_lt_one m2]; linarith) ?_ ?_ (r3 z a5) (r3 a a4) a3 hL' h
        · rw [g11, one_sub_div m2.ne', show 1 - c 2 - 2 * c 1 = c 2 by linarith, inv_div]
        · have : 2 - 2 * c 1 / (1 - c 2) = 1 / (1 - c 2) := by field_simp; linarith
          rw [this]; field_simp
      refine not_both (by positivity) ?_ ?_ B0 B1
      · rw [div_le_div_iff₀ m1 (by norm_num)]; linarith
      · rw [show 1 - c 1 = (1 + 2 * c 2) / 2 by linarith, show 2 * c 1 = 1 - 2 * c 2 by linarith]
        have : 1 + 2 * c 2 ≠ 0 := by positivity
        field_simp; ring
    · -- one projection line, at height 1/2
      obtain ⟨a, z, σ, L, a1, a2, hL, h⟩ := word hn hno 1 s1 2 (fun _ => ⟨Or.inl rfl, by decide⟩)
      obtain ⟨a3, a4, a5⟩ := al2 a z σ a1 a2
      have hL' : ∀ l ∈ L, l = 2 := by
        intro l hl
        obtain ⟨k1, k2⟩ := hL l hl
        rcases le2 l k1 with rfl | rfl | rfl
        · exfalso; apply b1
          have : par (turns (e4 s1) 0) = s1 := (by decide : ∀ s : Fin 2, par (turns (e4 s) 0) = s) s1
          rw [this] at k2; exact k2
        · exfalso; apply b2
          have : par (turns (e4 s1) 1) = s2 := (by decide : ∀ s t : Fin 2, s ≠ t → par (turns (e4 s) 1) = t) s1 s2 h12
          rw [this] at k2; exact k2
        · rfl
      have n1 : c 1 * c 2 < 1 / 2 := by nlinarith
      match L, hL', h with
      | [], _, ⟨h0, h⟩ =>
        rcases le2 a a4 with rfl | rfl | rfl <;> rcases le2 z a5 with rfl | rfl | rfl <;> first | exact h0 rfl | exact absurd a3 (by decide) | skip
        · rw [g10, g11, e01] at h; field_simp at h; linarith
        · rw [g10, g11, e10] at h; field_simp at h; linarith
        · rw [g11, g12, e12] at h; field_simp at h; linarith
        · rw [g11, g12, e21] at h; field_simp at h; linarith
      | [l], hL', ⟨h0, h2, h⟩ =>
        have := hL' l (by simp)
        subst this
        rcases le2 a a4 with rfl | rfl | rfl <;> rcases le2 z a5 with rfl | rfl | rfl <;>
          first | exact h0 rfl | exact h2 rfl | exact absurd a3 (by decide) | skip
        · rw [g10, g11, e02, e21] at h; field_simp at h; linarith
        · rw [g10, g11, e12, e20] at h; field_simp at h; linarith
        · rw [g11, e12, e21] at h
          have e : (2 * c 1 / c 2) ^ 2 = 1 := by refine Eq.trans ?_ h; field_simp
          have : 1 < 2 * c 1 / c 2 := (one_lt_div p2).2 (by linarith)
          nlinarith
      | l :: l' :: L, hL', ⟨_, h2, _⟩ => exact h2 ((hL' l (by simp)).trans (hL' l' (by simp)).symm)
  · -- no height is 1/2
    obtain ⟨j, k, ij, ki, kj, hjk⟩ : ∃ j k : Fin 3, i0 ≠ j ∧ k ≠ i0 ∧ k ≠ j ∧ C.c j ≤ C.c k := by
      obtain ⟨j, k, h1, h2, h3⟩ : ∃ j k : Fin 3, i0 ≠ j ∧ k ≠ i0 ∧ k ≠ j := (by decide : ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ k ≠ i ∧ k ≠ j) i0
      rcases le_total (C.c j) (C.c k) with h | h
      · exact ⟨j, k, h1, h2, h3, h⟩
      · exact ⟨k, j, h2.symm, h1.symm, h3.symm, h⟩
    obtain ⟨sj, bj⟩ := hb j ij.symm
    obtain ⟨sk, bk⟩ := hb k ki
    obtain ⟨o, e, ρ, a, b, t1, t2, t3, t4, t5, t6, t7, t8⟩ := comb i0 j k ij ki kj sj sk
    obtain ⟨p, z, σ, L, a1, a2, hL, h⟩ := word hn hno o e ρ (fun h => absurd h hh)
    refine one_line hc t1 t2 t3 t4 t5 ij ki kj hjk (t8 p σ a1) (t8 z _ a2) (fun l hl => ?_) h
    obtain ⟨k1, k2⟩ := hL l hl
    rcases t7 l k1 with h | h | ⟨h, h'⟩
    · exact h
    · exfalso; apply bj; rw [h, t5, t6] at k2; exact k2
    · exfalso; apply bk; rw [h, h'] at k2; exact k2

end Core
open Classical in
/-- **math-model 024b.** -/
theorem twoShared : TwoShared := by
  intro V _ x hx v h3 h4
  obtain ⟨F, C, hn, rfl, hor⟩ := exists_nice_core hx (h4.trans_lt (by norm_num))
  by_contra hlt
  push Not at hlt
  -- a horizontal ray in a base with two slopes is shared
  have sh : ∀ i s, Core.Busy F (C.h i s) → 2 ≤ ({t ∈ bases x | C.h i s ∈ t}).card := by
    rintro i s ⟨q, q', k⟩
    have zh := C.zh i s
    have hq : C.h i s ≠ q := fun h => by have := k.zq; rw [← h, zh] at this; norm_num at this
    have hq' : C.h i s ≠ q' := fun h => by have := k.zq'; rw [← h, zh] at this; norm_num at this
    have qq : q ≠ q' := by rintro rfl; have := k.opp; have := pd_self_nonneg (F.p q); linarith
    have oq : F.o ≠ q := by
      rintro rfl; have := k.opp; rw [F.po] at this; simp [pd] at this
    have b1 : ({C.h i s, q, q'} : Finset V) ∈ ({t ∈ bases x | C.h i s ∈ t} : Finset (Finset V)) := by
      rw [Finset.mem_filter]
      refine ⟨?_, by simp⟩
      unfold bases
      rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
      exact ⟨⟨hq, (hor _ _).2 (by rw [k.hq, zh]; simp)⟩, ⟨hq', (hor _ _).2 (by rw [k.hq', zh]; simp)⟩,
        ⟨qq, (hor _ _).2 (by rw [k.opp, k.zq, k.zq']; norm_num)⟩⟩
    have b2 : ({F.o, C.h i 0, C.h i 1} : Finset V) ∈ ({t ∈ bases x | C.h i s ∈ t} : Finset (Finset V)) := by
      have := base_through hor (C.zh i 0) (C.zh i 1) (h_perp_h C i)
      rw [Finset.mem_filter] at this ⊢
      refine ⟨this.1, ?_⟩
      have : s = 0 ∨ s = 1 := (by decide : ∀ s : Fin 2, s = 0 ∨ s = 1) s
      rcases this with rfl | rfl <;> simp
    have ne : ({C.h i s, q, q'} : Finset V) ≠ {F.o, C.h i 0, C.h i 1} := by
      intro h
      have : q ∈ ({F.o, C.h i 0, C.h i 1} : Finset V) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      have z1 := k.zq
      rcases this with h | h | h
      · exact oq h.symm
      · rw [h, C.zh] at z1; norm_num at z1
      · rw [h, C.zh] at z1; norm_num at z1
    exact Finset.one_lt_card.2 ⟨_, b1, _, b2, ne⟩
  -- a pair with both rays busy gives a base with all rays shared
  have full : ∀ i, (∀ s, Core.Busy F (C.h i s)) → ({F.o, C.h i 0, C.h i 1} : Finset V) ∈
      ({t ∈ bases x | F.o ∈ t ∧ ∀ u ∈ t, 2 ≤ ({s ∈ bases x | u ∈ s}).card} : Finset (Finset V)) := by
    intro i hi
    have := base_through hor (C.zh i 0) (C.zh i 1) (h_perp_h C i)
    rw [Finset.mem_filter] at this ⊢
    refine ⟨this.1, this.2, fun u hu => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · rw [h3]; norm_num
    · exact sh i 0 (hi 0)
    · exact sh i 1 (hi 1)
  have one : ∀ i j, (∀ s, Core.Busy F (C.h i s)) → (∀ s, Core.Busy F (C.h j s)) → i = j := by
    intro i j hi hj
    by_contra hij
    have := Finset.one_lt_card.2 ⟨_, full i hi, _, full j hj, fun h => hij (base_inj C h)⟩
    omega
  obtain ⟨i0, h0⟩ : ∃ i0, ∀ i ≠ i0, ∃ s, ¬Core.Busy F (C.h i s) := by
    by_cases h : ∃ i, ∀ s, Core.Busy F (C.h i s)
    · obtain ⟨i, hi⟩ := h
      refine ⟨i, fun j hj => ?_⟩
      by_contra hh; push Not at hh
      exact hj (one j i hh hi)
    · push Not at h; exact ⟨0, fun i _ => h i⟩
  exact Core.two_pairs hn (no_two C hor h3.le) i0 h0

end FiveUntouched
