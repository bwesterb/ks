import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Contacts between two sets of real numbers

READ THIS.  Two numbers `a ∈ F`, `b ∈ G` are in contact if `|a - b| = s`.  `count_le`: at most two contacts for each `b`; `two_two`: at most three for two and two; `three_two`: for three and two at most four, with equality only for `F = {m-2s, m, m+2s}`, `G = {m-s, m+s}`; `shifted`: three contacts if `F` and `G` have different middles `m`, `-m`: then `m = ± s`;
`four_blocks`: the four blocks of the text together.
-/

open Finset

namespace CrossedStars

/-- The contacts. -/
noncomputable def cnt (F G : Finset ℝ) (s : ℝ) : ℕ := ((F ×ˢ G).filter fun p => |p.1 - p.2| = s).card

theorem abs_iff {a b s : ℝ} (hs : 0 < s) : |a - b| = s ↔ a = b - s ∨ a = b + s := by
  rw [abs_eq hs.le]; constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith

theorem cnt_mono {F F' G G' : Finset ℝ} {s : ℝ} (h : F ⊆ F') (h' : G ⊆ G') : cnt F G s ≤ cnt F' G' s := card_le_card (filter_subset_filter _ (product_subset_product h h'))

/-- The contacts of one `b`. -/
theorem cnt_eq (F G : Finset ℝ) (s : ℝ) : cnt F G s = ∑ b ∈ G, (F.filter fun a => |a - b| = s).card := by
  unfold cnt; rw [card_filter, sum_product_right]; exact sum_congr rfl fun b _ => (card_filter _ _).symm

theorem row_sub {F : Finset ℝ} {b s : ℝ} (hs : 0 < s) : (F.filter fun a => |a - b| = s) ⊆ {b - s, b + s} := fun a ha => by
  rw [mem_insert, mem_singleton]; exact (abs_iff hs).1 (mem_filter.1 ha).2

theorem row_le {F : Finset ℝ} {b s : ℝ} (hs : 0 < s) : (F.filter fun a => |a - b| = s).card ≤ 2 := (card_le_card (row_sub hs)).trans card_le_two

theorem row_two {F : Finset ℝ} {b s : ℝ} (hs : 0 < s) (h : 2 ≤ (F.filter fun a => |a - b| = s).card) : b - s ∈ F ∧ b + s ∈ F := by
  have e := eq_of_subset_of_card_le (row_sub (F := F) (b := b) hs) (card_le_two.trans h)
  exact ⟨(mem_filter.1 (e ▸ mem_insert_self _ _ : b - s ∈ F.filter _)).1, (mem_filter.1 (e ▸ mem_insert_of_mem (mem_singleton_self _) : b + s ∈ F.filter _)).1⟩

/-- **At most `2 |G|` contacts**, and at most `|F| |G|`. -/
theorem count_le (F G : Finset ℝ) {s : ℝ} (hs : 0 < s) : cnt F G s ≤ 2 * G.card ∧ cnt F G s ≤ F.card * G.card := by
  refine ⟨?_, (card_filter_le _ _).trans (card_product _ _).le⟩
  rw [cnt_eq, mul_comm]; exact (sum_le_card_nsmul _ _ 2 fun b _ => row_le hs).trans (by rw [smul_eq_mul])

/-- Four contacts with two numbers `b < b'`: all four numbers `b ± s`, `b' ± s` occur. -/
theorem four_mem {F G : Finset ℝ} {s : ℝ} (hs : 0 < s) (hG : G.card = 2) (h : 4 ≤ cnt F G s) : ∃ b b', b < b' ∧ G = {b, b'} ∧ b - s ∈ F ∧ b + s ∈ F ∧ b' - s ∈ F ∧ b' + s ∈ F := by
  obtain ⟨b, b', ne, rfl⟩ := card_eq_two.1 hG
  rw [cnt_eq, sum_pair ne] at h
  have a := row_le (F := F) (b := b) hs; have a' := row_le (F := F) (b := b') hs
  have r := row_two (F := F) (b := b) hs (by omega); have r' := row_two (F := F) (b := b') hs (by omega)
  rcases lt_or_gt_of_ne ne with k | k
  exacts [⟨b, b', k, rfl, r.1, r.2, r'.1, r'.2⟩, ⟨b', b, k, pair_comm _ _, r'.1, r'.2, r.1, r.2⟩]

/-- **Two and two: at most three contacts.** -/
theorem two_two {F G : Finset ℝ} {s : ℝ} (hs : 0 < s) (hF : F.card ≤ 2) (hG : G.card = 2) : cnt F G s ≤ 3 := by
  by_contra h
  obtain ⟨b, b', lt, -, h1, h2, -, h4⟩ := four_mem (F := F) hs hG (by omega)
  have : ({b - s, b + s, b' + s} : Finset ℝ).card ≤ F.card := card_le_card (by simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨h1, h2, h4⟩)
  rw [card_eq_three.2 ⟨b - s, b + s, b' + s, by intro e; linarith, by intro e; linarith, by intro e; linarith, rfl⟩] at this
  omega

/-- **Three and two: at most four contacts; four only for equally spaced numbers.** -/
theorem three_two {F G : Finset ℝ} {s : ℝ} (hs : 0 < s) (hF : F.card = 3) (hG : G.card = 2) : cnt F G s ≤ 4 ∧ (4 ≤ cnt F G s → ∃ m, F = {m - 2 * s, m, m + 2 * s} ∧ G = {m - s, m + s}) := by
  refine ⟨by have := (count_le F G hs).1; omega, fun h => ?_⟩
  obtain ⟨b, b', lt, rfl, h1, h2, h3, h4⟩ := four_mem hs hG h
  have mid : b + s = b' - s := by
    by_contra ne
    have : ({b - s, b + s, b' - s, b' + s} : Finset ℝ).card ≤ F.card := card_le_card (by simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨h1, h2, h3, h4⟩)
    rw [card_insert_of_notMem, card_eq_three.2 ⟨b + s, b' - s, b' + s, ne, by intro e; linarith, by intro e; linarith, rfl⟩] at this
    · omega
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨by intro e; linarith, by intro e; linarith, by intro e; linarith⟩
  refine ⟨b + s, ?_, by rw [show b + s - s = b by ring, show b + s + s = b' by linarith]⟩
  symm
  refine eq_of_subset_of_card_le (by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨by rwa [show b + s - 2 * s = b - s by ring], h2, by rwa [show b + s + 2 * s = b' + s by linarith]⟩) ?_
  rw [hF, card_eq_three.2 ⟨b + s - 2 * s, b + s, b + s + 2 * s, by intro e; linarith, by intro e; linarith, by intro e; linarith, rfl⟩]

/-- The middle and the step of three equally spaced numbers are determined. -/
theorem triple_eq {m m' s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') (h : ({m - 2 * s, m, m + 2 * s} : Finset ℝ) = {m' - 2 * s', m', m' + 2 * s'}) : m = m' ∧ s = s' := by
  have a : ∀ t, t = m - 2 * s ∨ t = m ∨ t = m + 2 * s ↔ t = m' - 2 * s' ∨ t = m' ∨ t = m' + 2 * s' := fun t => by simpa using Finset.ext_iff.1 h t
  have h1 := (a (m - 2 * s)).1 (by simp); have h2 := (a (m + 2 * s)).1 (by simp)
  have h3 := (a (m' - 2 * s')).2 (by simp); have h4 := (a (m' + 2 * s')).2 (by simp)
  have lo : m - 2 * s = m' - 2 * s' := by
    apply le_antisymm
    · rcases h3 with h | h | h <;> linarith
    · rcases h1 with h | h | h <;> linarith
  have hi : m + 2 * s = m' + 2 * s' := by
    apply le_antisymm
    · rcases h2 with h | h | h <;> linarith
    · rcases h4 with h | h | h <;> linarith
  constructor <;> linarith

theorem pair_eq {m m' s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') (h : ({m - s, m + s} : Finset ℝ) = {m' - s', m' + s'}) : m = m' := by
  have a : ∀ t, t = m - s ∨ t = m + s ↔ t = m' - s' ∨ t = m' + s' := fun t => by simpa using Finset.ext_iff.1 h t
  have h1 := (a (m - s)).1 (by simp); have h2 := (a (m + s)).1 (by simp)
  have h3 := (a (m' - s')).2 (by simp); have h4 := (a (m' + s')).2 (by simp)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> linarith

/-- **Middles `m` and `-m`, at least two contacts**: `m` is 0 or one step. -/
theorem shifted {m s : ℝ} (hs : 0 < s) (h : 2 ≤ cnt {m - 2 * s, m, m + 2 * s} {-m - s, -m + s} s) : m = 0 ∨ m = s ∨ m = -s := by
  by_contra hn
  push Not at hn
  obtain ⟨h0, h1, h2⟩ := hn
  have key : ∀ p ∈ (({m - 2 * s, m, m + 2 * s} : Finset ℝ) ×ˢ ({-m - s, -m + s} : Finset ℝ)).filter fun p => |p.1 - p.2| = s,
      m = 2 * s ∧ p = (m - 2 * s, -m + s) ∨ m = -(2 * s) ∧ p = (m + 2 * s, -m - s) := by
    rintro ⟨a, b⟩ hp
    obtain ⟨hp, k⟩ := mem_filter.1 hp
    obtain ⟨ha, hb⟩ := mem_product.1 hp
    simp only [mem_insert, mem_singleton] at ha hb
    rw [abs_iff hs] at k
    dsimp only at k
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl <;> rcases k with k | k <;> first
      | exact absurd (by linarith) h0
      | exact absurd (by linarith) h1
      | exact absurd (by linarith) h2
      | exact Or.inl ⟨by linarith, rfl⟩
      | exact Or.inr ⟨by linarith, rfl⟩
  have : cnt {m - 2 * s, m, m + 2 * s} {-m - s, -m + s} s ≤ 1 := card_le_one.2 fun p hp q hq => by
    rcases key p hp with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases key q hq with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> first | rfl | (exfalso; linarith)
  omega

/-- With equal middles there are four contacts. -/
theorem full {m s : ℝ} (hs : 0 < s) : 4 ≤ cnt {m - 2 * s, m, m + 2 * s} {m - s, m + s} s := by
  rw [cnt_eq, sum_pair (by intro e; linarith)]
  have r : ∀ b, b - s ∈ ({m - 2 * s, m, m + 2 * s} : Finset ℝ) → b + s ∈ ({m - 2 * s, m, m + 2 * s} : Finset ℝ) → 2 ≤ (({m - 2 * s, m, m + 2 * s} : Finset ℝ).filter fun a => |a - b| = s).card := fun b h1 h2 => by
    rw [← card_pair (show b - s ≠ b + s by intro e; linarith)]
    refine card_le_card ?_
    simp only [insert_subset_iff, singleton_subset_iff, mem_filter, abs_iff hs]
    exact ⟨⟨h1, .inl trivial⟩, h2, .inr trivial⟩
  have a := r (m - s) (by simp; left; ring) (by simp)
  have b := r (m + s) (by simp) (by simp; right; right; ring)
  omega

/-- **Three contacts with middles `m`, `-m`: `m` is one step.** -/
theorem shifted_three {m s : ℝ} (hs : 0 < s) (h : cnt {m - 2 * s, m, m + 2 * s} {-m - s, -m + s} s = 3) : m = s ∨ m = -s := by
  rcases shifted hs (by rw [h]; norm_num) with rfl | k | k
  · have := full (m := 0) hs; rw [← neg_zero, neg_zero] at this; simp only [neg_zero] at h; omega
  exacts [.inl k, .inr k]

theorem neg_pair {G : Finset ℝ} {m s : ℝ} (h : (G.image fun t => -t) = {m - s, m + s}) : G = {-m - s, -m + s} := by
  have : G = (G.image fun t => -t).image fun t => -t := by rw [image_image]; simp
  rw [this, h, image_insert, image_singleton, pair_comm]; congr 1; · ring
  · congr 1; ring

theorem neg_pair' {m s : ℝ} : (({m - s, m + s} : Finset ℝ).image fun t => -t) = {-m - s, -m + s} := by
  rw [image_insert, image_singleton, pair_comm]; congr 1; · ring
  · congr 1; ring

/-- **The four blocks** (section 1 of the text): at most 16 contacts; from 15 on the two steps are equal, all four lists are equally spaced, and the four middles are 0 (16 contacts) or, for one `w = ± step`,
one of the four sign patterns (15 contacts: the block without its fourth contact is `XD`, `XC`, `YC`, `YD` in this order). -/
theorem four_blocks {F0 F1 G2 G3 : Finset ℝ} {l m : ℝ} (hl : 0 < l) (hm : 0 < m) (c0 : F0.card = 3) (c1 : F1.card = 3) (c2 : G2.card = 2) (c3 : G3.card = 2) {S : ℕ}
    (hS : S = cnt F0 G2 l + cnt F0 (G3.image fun t => -t) m + cnt F1 G2 m + cnt F1 G3 l) :
    S ≤ 16 ∧ (15 ≤ S → l = m ∧ ∃ M : Fin 4 → ℝ, F0 = {M 0 - 2 * l, M 0, M 0 + 2 * l} ∧ F1 = {M 1 - 2 * l, M 1, M 1 + 2 * l} ∧ G2 = {M 2 - l, M 2 + l} ∧ G3 = {M 3 - l, M 3 + l} ∧
      (S = 16 → M = ![0, 0, 0, 0]) ∧ (S = 15 → ∃ w, (w = l ∨ w = -l) ∧ (M = ![w, w, w, w] ∨ M = ![-w, w, w, w] ∨ M = ![w, -w, w, -w] ∨ M = ![w, w, w, -w]))) := by
  have c3' : (G3.image fun t => -t).card = 2 := by rw [card_image_of_injective _ neg_injective, c3]
  have A := three_two hl c0 c2; have B := three_two hm c0 c3'; have C := three_two hm c1 c2; have D := three_two hl c1 c3
  refine ⟨by omega, fun h => ?_⟩
  by_cases a : 4 ≤ cnt F0 G2 l
  · by_cases b : 4 ≤ cnt F0 (G3.image fun t => -t) m
    · by_cases c : 4 ≤ cnt F1 G2 m
      · -- `X C`, `X D`, `Y C`
        obtain ⟨p, p1, p2⟩ := A.2 a; obtain ⟨q, q1, q2⟩ := B.2 b; obtain ⟨r, r1, r2⟩ := C.2 c
        obtain ⟨rfl, rfl⟩ := triple_eq hl hm (p1.symm.trans q1)
        have := pair_eq hl hl (p2.symm.trans r2); subst this
        have q3 := neg_pair q2
        refine ⟨rfl, ![p, p, p, -p], p1, r1, p2, q3, fun h16 => ?_, fun h15 => ⟨p, ?_, .inr (.inr (.inr rfl))⟩⟩
        · obtain ⟨t, t1, t2⟩ := D.2 (by omega)
          have h1 := (triple_eq hl hl (r1.symm.trans t1)).1; have h2 := pair_eq hl hl (q3.symm.trans t2)
          have : p = 0 := by linarith
          rw [this, neg_zero]
        · refine shifted_three hl ?_
          rw [← r1, ← q3]; omega
      · -- `Y C` has three
        obtain ⟨p, p1, p2⟩ := A.2 a; obtain ⟨q, q1, q2⟩ := B.2 b; obtain ⟨r, r1, r2⟩ := D.2 (by omega)
        obtain ⟨rfl, rfl⟩ := triple_eq hl hm (p1.symm.trans q1)
        have q3 := neg_pair q2
        have := pair_eq hl hl (r2.symm.trans q3); subst this
        refine ⟨rfl, ![p, -p, p, -p], p1, r1, p2, q3, fun h16 => by omega, fun h15 => ⟨p, ?_, .inr (.inr (.inl rfl))⟩⟩
        have : -p = l ∨ -p = -l := shifted_three hl (by rw [neg_neg, ← r1, ← p2]; omega)
        rcases this with k | k
        exacts [.inr (by linarith), .inl (by linarith)]
    · -- `X D` has three
      obtain ⟨p, p1, p2⟩ := A.2 a; obtain ⟨q, q1, q2⟩ := C.2 (by omega); obtain ⟨r, r1, r2⟩ := D.2 (by omega)
      obtain ⟨rfl, rfl⟩ := triple_eq hl hm (r1.symm.trans q1)
      have := pair_eq hl hl (p2.symm.trans q2); subst this
      refine ⟨rfl, ![p, p, p, p], p1, q1, p2, r2, fun h16 => by omega, fun h15 => ⟨p, shifted_three hl ?_, .inl rfl⟩⟩
      rw [← p1, ← neg_pair', ← r2]; omega
  · -- `X C` has three
    obtain ⟨p, p1, p2⟩ := B.2 (by omega); obtain ⟨q, q1, q2⟩ := C.2 (by omega); obtain ⟨r, r1, r2⟩ := D.2 (by omega)
    obtain ⟨rfl, rfl⟩ := triple_eq hl hm (r1.symm.trans q1)
    have q3 := neg_pair p2
    have := pair_eq hl hl (r2.symm.trans q3); subst this
    refine ⟨rfl, ![p, -p, -p, -p], p1, q1, q2, q3, fun h16 => by omega, fun h15 => ⟨-p, ?_, .inr (.inl (by rw [neg_neg]))⟩⟩
    have : p = l ∨ p = -l := shifted_three hl (by rw [← p1, ← q2]; omega)
    rcases this with k | k
    exacts [.inr (by linarith), .inl (by linarith)]

/-- Contacts of two families of numbers. -/
theorem cnt_image {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : Finset ι} {B : Finset κ} {f : ι → ℝ} {g : κ → ℝ} (hf : Set.InjOn f A) (hg : Set.InjOn g B) (s : ℝ) :
    ((A ×ˢ B).filter fun p => |f p.1 - g p.2| = s).card = cnt (A.image f) (B.image g) s := by
  unfold cnt
  refine card_bij (fun p _ => (f p.1, g p.2)) (fun p hp => ?_) (fun p hp q hq e => ?_) fun p hp => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hp
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_image_of_mem _ (mem_product.1 h1).1, mem_image_of_mem _ (mem_product.1 h1).2⟩, h2⟩
  · have hp := mem_product.1 (mem_filter.1 hp).1; have hq := mem_product.1 (mem_filter.1 hq).1
    injection e with e1 e2
    exact Prod.ext (hf hp.1 hq.1 e1) (hg hp.2 hq.2 e2)
  · obtain ⟨h1, h2⟩ := mem_filter.1 hp
    obtain ⟨a, ha, e1⟩ := mem_image.1 (mem_product.1 h1).1; obtain ⟨b, hb, e2⟩ := mem_image.1 (mem_product.1 h1).2
    exact ⟨(a, b), mem_filter.2 ⟨mem_product.2 ⟨ha, hb⟩, by rw [e1, e2]; exact h2⟩, Prod.ext e1 e2⟩

end CrossedStars
