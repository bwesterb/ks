import FourStarts.Steps

/-!
# Right angles in five steps (math-model 034f): only numbers

One step has `d` new vertices, `e` right angles inside the block, `g` to the known set, `q = d - g` vertices without
known neighbour, `a` triangles inside, `b` bases with one known ray, `h` vertices that are in no base yet.
`first`: the first step; `last`: every unknown vertex has a known neighbour.
Every block with at most eight vertices satisfies `Nums.k1` and `Nums.k2`, with at most nine `Nums.k3`;
at most one block is larger than nine, and for it the table (`Big`) is used.  `count`: the result.
-/

namespace FourStarts

open SixStarts

/-- The numbers of one step. -/
structure Nums (first last : Prop) (d e g q a b h : ℕ) : Prop where
  three : 3 ≤ d
  split : g + q = d
  off : ¬last → 1 ≤ q
  on : last → q = 0 ∧ h = 0 ∧ d ≠ 4
  edges : 3 * a + b ≤ e
  match' : 2 * b ≤ g
  holes : d ≤ 3 * a + 2 * b + h
  small : d ≤ 9 → a + b + 2 ≤ d ∧ e ≤ ff d
  base : d = 3 → a + b = 1
  loose : d = 3 → last → a = 1
  four : d = 4 → 4 ≤ e → 1 ≤ a
  five : d = 5 → 6 ≤ e → 2 ≤ a
  start : first → d ≤ 9 → g + 2 ≤ d ∨ e + 1 ≤ d
  plane : first → (q = 1 → 2 * e ≤ d + 5) ∧ (q = 2 → 2 * e ≤ d + 12) ∧ (q = 3 → 2 * e ≤ d + 21) ∧
    (q = 4 → 2 * e ≤ d + 28) ∧ (q = 5 → 2 * e ≤ d + 37)

/-- What the table gives for the large block. -/
structure Big (d e a b h : ℕ) : Prop where
  ten : (d = 10 → e ≤ 16) ∧ (d = 11 → e ≤ 18)
  twelve : d = 12 → e ≤ 21 ∧ (e = 21 → 4 ≤ a ∧ 3 ≤ 2 * b + h ∨ 5 ≤ a ∧ 1 ≤ 2 * b + h ∨ 6 ≤ a)
  thirteen : d = 13 → e ≤ 24 ∧
    (e = 23 → 3 ≤ a ∧ 4 ≤ 2 * b + h ∧ (a < 4 → 4 ≤ b + h ∨ 6 ≤ 2 * b + h) ∨ 5 ≤ a ∧ 1 ≤ 2 * b + h ∨ 6 ≤ a) ∧
    (e = 24 → 4 ≤ a ∧ 4 ≤ 2 * b + h ∧ (a < 6 → 4 ≤ b + h) ∨ 6 ≤ a ∧ 1 ≤ 2 * b + h)
  fourteen : d = 14 → e ≤ 27 ∧
    (e = 25 → 2 ≤ a ∧ 8 ≤ 2 * b + h ∨ 3 ≤ a ∧ 5 ≤ 2 * b + h ∨ 4 ≤ a ∧ 3 ≤ 2 * b + h ∨
      5 ≤ a ∧ 1 ≤ 2 * b + h ∨ 6 ≤ a) ∧
    (e = 26 → 5 ≤ a ∧ 3 ≤ 2 * b + h ∨ 6 ≤ a ∧ 1 ≤ 2 * b + h ∨ 7 ≤ a) ∧ (e = 27 → 6 ≤ a ∧ 2 ≤ 2 * b + h)
  fifteen : d = 15 → e ≤ 30 ∧
    (e = 28 → 4 ≤ a ∧ 4 ≤ 2 * b + h ∨ 5 ≤ a ∧ 2 ≤ 2 * b + h ∨ 6 ≤ a) ∧
    (e = 29 → 6 ≤ a ∧ 2 ≤ 2 * b + h ∨ 7 ≤ a) ∧ (e = 30 → 8 ≤ a)

section
variable {first last : Prop} [Decidable first] [Decidable last] {d e g q a b h : ℕ} (H : Nums first last d e g q a b h)
include H

lemma Nums.k1 (h8 : d ≤ 8) (nl : first → ¬last) : 6 * (e + g) + 23 + (if first then 6 else 0) +
    (if d = 3 ∨ last then 0 else if first then 3 else 5) ≤ 17 * d + 2 * (a + b) + 6 * if last ∧ d = 3 then 1 else 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, h10, h11, h12, h13, -⟩ := H
  have h8' := h8' (by omega)
  by_cases f : first
  · have nl := nl f; have h3 := h3 nl; have h13 := h13 f (by omega)
    clear h4 h10
    simp only [f, nl, ite_true, ite_false, or_false, false_and]
    interval_cases d <;> simp only [ff] at h8' <;> simp <;> omega
  · by_cases l : last
    · have h4 := h4 l
      simp only [f, l, ite_true, ite_false, or_true, true_and]
      interval_cases d <;> simp only [ff] at h8' <;> simp [l] at h10 ⊢ <;> omega
    · have h3 := h3 l
      simp only [f, l, ite_false, or_false, false_and]
      interval_cases d <;> simp only [ff] at h8' <;> simp <;> omega

lemma Nums.k2 (h8 : d ≤ 8) (nl : first → ¬last) : 5 * (e + g) + 2 * b + 17 + (if first then 5 else 0) +
    (if d = 3 ∨ last then 0 else 4) ≤ 12 * d + 6 * (a + b) + 2 * h + 5 * if last ∧ d = 3 then 1 else 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, h10, h11, h12, h13, -⟩ := H
  have h8' := h8' (by omega)
  by_cases f : first
  · have nl := nl f; have h3 := h3 nl; have h13 := h13 f (by omega)
    clear h4 h10
    simp only [f, nl, ite_true, ite_false, or_false, false_and]
    interval_cases d <;> simp only [ff] at h8' <;> simp <;> omega
  · by_cases l : last
    · have h4 := h4 l
      simp only [f, l, ite_true, ite_false, or_true, true_and]
      interval_cases d <;> simp only [ff] at h8' <;> simp [l] at h10 ⊢ <;> omega
    · have h3 := h3 l
      simp only [f, l, ite_false, or_false, false_and]
      interval_cases d <;> simp only [ff] at h8' <;> simp <;> omega

lemma Nums.k3 (h9 : d ≤ 9) (nl : first → ¬last) : 4 * (e + g) + 15 + (if first then 4 else 0) ≤
    11 * d + 2 * (a + b) + 4 * if last ∧ d = 3 then 1 else 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, h10, h11, h12, h13, -⟩ := H
  have h8' := h8' (by omega)
  by_cases f : first
  · have nl := nl f; have h3 := h3 nl; have h13 := h13 f (by omega)
    clear h4 h10
    simp only [f, nl, ite_true, false_and, ite_false]
    interval_cases d <;> simp only [ff] at h8' <;> omega
  · by_cases l : last
    · have h4 := h4 l
      simp only [f, l, ite_false, true_and]
      interval_cases d <;> simp only [ff] at h8' <;> simp [l] at h10 ⊢ <;> omega
    · have h3 := h3 l
      simp only [f, l, ite_false, false_and]
      interval_cases d <;> simp only [ff] at h8' <;> omega

/-- Blocks with at most five vertices. -/
lemma Nums.k6 (h5 : d ≤ 5) (ht : d = 5 → a + b ≤ 1) (nl : first → ¬last) :
    e + g + 1 + (if first then 1 else 0) ≤ 2 * d + if last ∧ d = 3 then 1 else 0 := by
  obtain ⟨h1, h2, h3, h4, h5', h6, h7, h8', h9, h10, h11, h12, h13, -⟩ := H
  have h8' := h8' (by omega)
  by_cases f : first
  · have nl := nl f; have h3 := h3 nl; have h13 := h13 f (by omega)
    clear h4 h10
    simp only [f, nl, ite_true, false_and, ite_false]
    interval_cases d <;> simp only [ff] at h8' <;> omega
  · by_cases l : last
    · have h4 := h4 l
      simp only [f, l, ite_false, true_and]
      interval_cases d <;> simp only [ff] at h8' <;> simp [l] at h10 ⊢ <;> omega
    · have h3 := h3 l
      simp only [f, l, ite_false, false_and]
      interval_cases d <;> simp only [ff] at h8' <;> omega

omit [Decidable first] [Decidable last] in
lemma Nums.k5 : b + d ≤ 3 * (a + b) + h := by have := H.holes; omega

omit [Decidable first] [Decidable last] in
lemma Nums.few (h9 : d ≤ 9) : a + b + 2 ≤ d ∧ 4 ≤ a + b + d := by
  have := (H.small h9).1; have := H.three; have := H.base; omega

end

set_option maxHeartbeats 4000000 in
/-- The large block and the sums over the other four. -/
lemma big_case {n D e g q a b h SS Sd St Sb Sh R F1 F2 F1' F3 : ℕ} {first last : Prop} (nl : first → ¬last)
    (H : Nums first last D e g q a b h) (B : Big D e a b h) (h10 : 10 ≤ D) (hn : n = 29 ∨ n = 30)
    (s1 : D + Sd + 3 = n) (s2 : a + b + St = 10) (s3 : h + Sh ≤ b + Sb)
    (k1 : 6 * SS + 92 + F1 + F2 ≤ 17 * Sd + 2 * St + 6 * R)
    (k2 : 5 * SS + 2 * Sb + 68 + F1' + F3 ≤ 12 * Sd + 6 * St + 2 * Sh + 5 * R)
    (k5 : Sb + Sd ≤ 3 * St + Sh) (f1 : St + 8 ≤ Sd) (f2 : 16 ≤ St + Sd) (sd : 12 ≤ Sd)
    (hf : first ∨ ((Sd = 14 → St = 4 → SS ≤ 23 + R) ∧ 6 ≤ F1 ∧ 5 ≤ F1' ∧ ((q ≤ 1 → 2 * e ≤ 3 * D + 5 * q) ∨ 3 ≤ F2 ∧ 4 ≤ F3 ∧ 13 ≤ Sd))) :
    (n = 29 → 3 + (e + g) + SS ≤ 60 + R) ∧ (n = 30 → 3 + (e + g) + SS ≤ 62 + R ∨
      (3 + (e + g) + SS ≤ 63 + R ∧ ((D = 14 ∧ e = 25 ∧ q = 0) ∨ (D = 15 ∧ e = 28 ∧ q ≤ 2)))) := by
  have D15 : D ≤ 15 := by clear hf nl H B k1 k2 k5 s2 s3 f1 f2; omega
  obtain ⟨-, h2, h3, h4, h5, h6, h7, -, -, -, -, -, -, h14⟩ := H
  obtain ⟨b1, b2, b3, b4, b5⟩ := B
  rcases hf with f | ⟨f6, f3, f4, f5⟩
  · obtain ⟨p1, p2, p3, p4, p5⟩ := h14 f
    have h3 := h3 (nl f)
    clear h14 h4
    interval_cases D <;> simp only [Nat.reduceEqDiff, false_imp_iff, true_imp_iff] at b1 b2 b3 b4 b5 <;>
      rcases hn with rfl | rfl <;> omega
  · clear h14
    by_cases l : last
    · obtain ⟨q0, h0, -⟩ := h4 l
      subst q0; subst h0
      clear h4 h3
      interval_cases D <;> simp only [Nat.reduceEqDiff, false_imp_iff, true_imp_iff] at b1 b2 b3 b4 b5 <;>
        rcases hn with rfl | rfl <;> omega
    · have h3 := h3 l
      clear h4
      interval_cases D <;> simp only [Nat.reduceEqDiff, false_imp_iff, true_imp_iff] at b1 b2 b3 b4 b5 <;>
        rcases hn with rfl | rfl <;> omega

/-- **The count**: at most `60 + r` right angles for 29 rays, `62 + r` for 30 rays but for two special blocks,
`r` = number of single bases in the last phase. -/
theorem count {P n : ℕ} {d e g q a b h : ℕ → ℕ} (hP : 1 ≤ P)
    (H : ∀ i < 5, Nums (i = 0) (P ≤ i) (d i) (e i) (g i) (q i) (a i) (b i) (h i))
    (B : ∀ i < 5, Big (d i) (e i) (a i) (b i) (h i)) (hn : n = 29 ∨ n = 30)
    (s1 : 3 + ∑ i ∈ Finset.range 5, d i = n) (s2 : ∑ i ∈ Finset.range 5, (a i + b i) = 10)
    (s3 : ∑ i ∈ Finset.range 5, h i ≤ ∑ i ∈ Finset.range 5, b i)
    (late : ∀ i < 5, (∀ l < i, l < P → d l = 3) → q i ≤ 1 → 2 * e i ≤ 3 * d i + 5 * q i) {M : ℕ}
    (hM : M = 3 + ∑ i ∈ Finset.range 5, (e i + g i)) {r : ℕ}
    (hr : r = ∑ i ∈ Finset.range 5, if P ≤ i ∧ d i = 3 then 1 else 0) :
    (n = 29 → M ≤ 60 + r) ∧ (n = 30 → M ≤ 62 + r ∨ (M ≤ 63 + r ∧ ∃ i < 5,
      ((d i = 14 ∧ e i = 25 ∧ q i = 0) ∨ (d i = 15 ∧ e i = 28 ∧ q i ≤ 2)))) := by
  have nl : ∀ i, i = 0 → ¬P ≤ i := fun i h => by omega
  by_cases ex : ∃ j < 5, 10 ≤ d j
  · obtain ⟨j, hj, h10⟩ := ex
    set J := (Finset.range 5).erase j with hJ
    have hj' := Finset.mem_range.2 hj
    have cJ : J.card = 4 := by rw [hJ, Finset.card_erase_of_mem hj', Finset.card_range]
    have sp : ∀ f : ℕ → ℕ, ∑ i ∈ Finset.range 5, f i = f j + ∑ i ∈ J, f i := fun f =>
      (Finset.add_sum_erase _ f hj').symm
    have mJ : ∀ i ∈ J, i < 5 := fun i hi => Finset.mem_range.1 (Finset.mem_of_mem_erase hi)
    rw [sp] at s1 s2 s3 hM hr
    rw [sp b] at s3
    have nine : ∀ i ∈ J, d i + 9 ≤ ∑ i ∈ J, d i := fun i hi => by
      have e1 := Finset.add_sum_erase J d hi
      have : ∑ l ∈ J.erase i, 3 ≤ ∑ l ∈ J.erase i, d l :=
        Finset.sum_le_sum fun l hl => (H l (mJ l (Finset.mem_of_mem_erase hl))).three
      rw [Finset.sum_const, Finset.card_erase_of_mem hi, cJ, smul_eq_mul] at this
      omega
    have d8 : ∀ i ∈ J, d i ≤ 8 := fun i hi => by have := nine i hi; omega
    have sd : 12 ≤ ∑ i ∈ J, d i := by
      have : ∑ l ∈ J, 3 ≤ ∑ l ∈ J, d l := Finset.sum_le_sum fun l hl => (H l (mJ l hl)).three
      rwa [Finset.sum_const, cJ, smul_eq_mul] at this
    have k1 := Finset.sum_le_sum fun i (hi : i ∈ J) => (H i (mJ i hi)).k1 (d8 i hi) (nl i)
    have k2 := Finset.sum_le_sum fun i (hi : i ∈ J) => (H i (mJ i hi)).k2 (d8 i hi) (nl i)
    have k5 := Finset.sum_le_sum fun i (hi : i ∈ J) => (H i (mJ i hi)).k5
    have f1 := Finset.sum_le_sum fun i (hi : i ∈ J) => ((H i (mJ i hi)).few (by have := d8 i hi; omega)).1
    have f2 := Finset.sum_le_sum fun i (hi : i ∈ J) => ((H i (mJ i hi)).few (by have := d8 i hi; omega)).2
    simp only [Finset.sum_add_distrib (s := J), Finset.sum_const, cJ, smul_eq_mul, ← Finset.mul_sum] at k1 k2 k5 f1 f2 s2 hM
    rw [ite_eq_right (c := P ≤ j ∧ d j = 3) (by omega), zero_add] at hr
    rw [← hr] at k1 k2
    have hf : j = 0 ∨ ((∑ i ∈ J, d i = 14 → ∑ i ∈ J, a i + ∑ i ∈ J, b i = 4 →
        ∑ i ∈ J, e i + ∑ i ∈ J, g i ≤ 23 + r) ∧ 6 ≤ ∑ i ∈ J, (if i = 0 then 6 else 0) ∧ 5 ≤ ∑ i ∈ J, (if i = 0 then 5 else 0) ∧
        ((q j ≤ 1 → 2 * e j ≤ 3 * d j + 5 * q j) ∨
          3 ≤ ∑ i ∈ J, (if d i = 3 ∨ P ≤ i then 0 else if i = 0 then 3 else 5) ∧
          4 ≤ ∑ i ∈ J, (if d i = 3 ∨ P ≤ i then 0 else 4) ∧ 13 ≤ ∑ i ∈ J, d i)) := by
      by_cases j0 : j = 0
      · exact Or.inl j0
      have m0 : 0 ∈ J := Finset.mem_erase.2 ⟨Ne.symm j0, by simp⟩
      refine Or.inr ⟨fun x14 x4 => ?_, ?_, ?_, ?_⟩
      · have t1 : ∀ i ∈ J, d i ≤ 5 ∧ (d i = 5 → a i + b i ≤ 1) := fun i hi => by
          refine ⟨by have := nine i hi; omega, fun h5 => ?_⟩
          have e1 := Finset.add_sum_erase J (fun l => a l + b l + d l) hi
          have : ∑ l ∈ J.erase i, 4 ≤ ∑ l ∈ J.erase i, (a l + b l + d l) := Finset.sum_le_sum fun l hl => by
            have hl := Finset.mem_of_mem_erase hl
            exact ((H l (mJ l hl)).few (by have := d8 l hl; omega)).2
          rw [Finset.sum_const, Finset.card_erase_of_mem hi, cJ, smul_eq_mul] at this
          have e2 : ∑ l ∈ J, (a l + b l + d l) = ∑ l ∈ J, a l + ∑ l ∈ J, b l + ∑ l ∈ J, d l := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          omega
        have k6 := Finset.sum_le_sum fun i (hi : i ∈ J) => (H i (mJ i hi)).k6 (t1 i hi).1 (t1 i hi).2 (nl i)
        simp only [Finset.sum_add_distrib (s := J), Finset.sum_const, cJ, smul_eq_mul, ← Finset.mul_sum] at k6
        rw [← hr] at k6
        have := Finset.single_le_sum (f := fun i => if i = 0 then 1 else 0) (fun _ _ => Nat.zero_le _) m0
        simp only [ite_true] at this
        omega
      · exact Finset.single_le_sum (f := fun i => if i = 0 then 6 else 0) (fun _ _ => Nat.zero_le _) m0
      · exact Finset.single_le_sum (f := fun i => if i = 0 then 5 else 0) (fun _ _ => Nat.zero_le _) m0
      by_cases hl : ∀ l < j, l < P → d l = 3
      · exact Or.inl (late j hj hl)
      · push Not at hl
        obtain ⟨l, lj, lP, hl⟩ := hl
        have ml : l ∈ J := Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega)⟩
        have hc : ¬(d l = 3 ∨ P ≤ l) := by omega
        refine Or.inr ⟨?_, ?_, ?_⟩
        · refine le_trans ?_ (Finset.single_le_sum
            (f := fun i => if d i = 3 ∨ P ≤ i then 0 else if i = 0 then 3 else 5) (fun _ _ => Nat.zero_le _) ml)
          simp only [hc, ite_false]; split_ifs <;> norm_num
        · refine le_trans ?_ (Finset.single_le_sum
            (f := fun i => if d i = 3 ∨ P ≤ i then 0 else 4) (fun _ _ => Nat.zero_le _) ml)
          simp only [hc, ite_false]; norm_num
        · have := nine l ml; have := (H l (by omega)).three; omega
    obtain ⟨r1, r2⟩ := big_case (n := n) (SS := ∑ i ∈ J, e i + ∑ i ∈ J, g i) (Sd := ∑ i ∈ J, d i)
      (St := ∑ i ∈ J, a i + ∑ i ∈ J, b i) (Sb := ∑ i ∈ J, b i) (Sh := ∑ i ∈ J, h i) (R := r) (nl j) (H j hj) (B j hj) h10 hn
      (by omega) (by omega) s3 (by omega) (by omega) (by omega) (by omega) (by omega) sd hf
    refine ⟨fun h => by have := r1 h; omega, fun h => ?_⟩
    rcases r2 h with h | ⟨h, h'⟩
    · left; omega
    · right; exact ⟨by omega, j, hj, h'⟩
  · push Not at ex
    have k3 := Finset.sum_le_sum fun i (hi : i ∈ Finset.range 5) =>
      (H i (Finset.mem_range.1 hi)).k3 (by have := ex i (Finset.mem_range.1 hi); omega) (nl i)
    simp only [Finset.sum_add_distrib (s := Finset.range 5), Finset.sum_const, Finset.card_range, smul_eq_mul,
      ← Finset.mul_sum] at k3 s2 hM
    rw [← hr] at k3
    have f0 : 4 ≤ ∑ i ∈ Finset.range 5, (if i = 0 then 4 else 0) :=
      Finset.single_le_sum (f := fun i => if i = 0 then 4 else 0) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by norm_num : 0 < 5))
    constructor
    · intro h; omega
    · intro h; left; omega

end FourStarts
