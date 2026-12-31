import EveryDirection.Main
import Islands.Examples

/-!
# Controls

* `ck_noCap`, `ck_card`: the 31 rays of Conway and Kochen satisfy "no cap hits all bases" with at least 17 bases.  So
  the general rule, the island area and `throughout` speak about something.  No list with at most 14 bases is known to us
  that satisfies `NoCap`, so `everyDirectionWorks` may be empty in that range.
* `ck_works`: for these rays the **conclusion of the main theorem holds** for every direction `p`, although there are more
  than fourteen bases.  Twelve poles, the permutations of (2,1,0) and (2,-1,0), are enough.
* `noCap_needed`: without "no cap hits all" the main theorem is false: one base and `p` on one of its rays.
-/

open scoped InnerProductSpace
open Classical TriangleRules OneMistake Islands Exchange
open Exchange.Examples (ck ck_orth dot z tris vec near_vec base_iff inner_vec norm_vec)

namespace EveryDirection.Examples

theorem ck_noCap : NoCap ck (bases ck) := noCap_of_uncolourable Islands.Examples.ck_uncolourable

/-- The 17 listed bases, as sets. -/
def sets : Finset (Finset (Fin 31)) := (tris.map fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin 31))).toFinset

theorem sets_card : sets.card = 17 := by decide +kernel

theorem ck_card : 17 ≤ (bases ck).card := by
  rw [← sets_card]
  refine Finset.card_le_card fun t ht => ?_
  obtain ⟨⟨a, b, d⟩, h, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ht)
  have hg := List.all_eq_true.1 Exchange.Examples.tris_good _ h
  simp only [Exchange.Examples.good, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := hg
  exact OneMistake.Examples.ck_tri_mk ⟨k1, k2, k3, k4, k5, k6⟩

/-- The twelve poles. -/
def poles : List (ℤ × ℤ × ℤ) :=
  [(2, 1, 0), (2, -1, 0), (2, 0, 1), (2, 0, -1), (1, 2, 0), (-1, 2, 0), (0, 2, 1), (0, 2, -1), (1, 0, 2), (-1, 0, 2),
    (0, 1, 2), (0, -1, 2)]

/-- The ray `v` is not selected by the pole `q`. -/
def off (q : ℤ × ℤ × ℤ) (v : Fin 31) : Bool := !decide (dot q q * dot (z v) (z v) < 2 * dot q (z v) ^ 2)

/-- One listed base fails, and every failing base is that one. -/
def once (q : ℤ × ℤ × ℤ) : Bool := tris.any fun t => (off q t.1 && off q t.2.1 && off q t.2.2) &&
  (List.finRange 31).all fun a => !off q a || (List.finRange 31).all fun b => !(off q b && decide (a ≠ b) &&
    decide (dot (z a) (z b) = 0)) || (List.finRange 31).all fun d => !(off q d && decide (a ≠ d) && decide (b ≠ d) &&
    decide (dot (z a) (z d) = 0) && decide (dot (z b) (z d) = 0)) ||
      decide (({a, b, d} : Finset (Fin 31)) = {t.1, t.2.1, t.2.2})

theorem poles_once : poles.all once = true := by decide +kernel

theorem pole_single {q : ℤ × ℤ × ℤ} (hq : q ∈ poles) : (failing (bases ck) (cap ck (vec q))).card = 1 := by
  have h := List.all_eq_true.1 poles_once q hq
  obtain ⟨⟨a, b, d⟩, ht, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_imp_iff, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨g1, g2⟩, g3⟩, un⟩ := h
  have o : ∀ v, off q v = true ↔ ¬Near (vec q) (ck v) := fun v => by rw [near_vec]; simp [off]
  have hg := List.all_eq_true.1 Exchange.Examples.tris_good _ ht
  simp only [Exchange.Examples.good, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := hg
  rw [Finset.card_eq_one]
  refine ⟨{a, b, d}, ?_⟩
  ext t
  rw [mem_failing, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a', b', d', rfl, h1, h3, h4, h5, h6, h7⟩ := base_iff (mem_bases.1 h1)
    have ga := (o a').2 (h2 a' (by simp))
    have gb := (o b').2 (h2 b' (by simp))
    have gd := (o d').2 (h2 d' (by simp))
    have := un a'
    rw [ga] at this
    have := (this.resolve_left (by simp)) b'
    have := (this.resolve_left (by simp [gb, h1, h5])) d'
    exact this.resolve_left (by simp [gd, h3, h4, h6, h7])
  · rintro rfl
    refine ⟨OneMistake.Examples.ck_tri_mk ⟨k1, k2, k3, k4, k5, k6⟩, fun v hv => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [(o _).1 g1, (o _).1 g2, (o _).1 g3]

/-- The two larger coordinates decide. -/
lemma order {a b c : ℝ} (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) (h1 : b ^ 2 ≤ a ^ 2) (h2 : c ^ 2 ≤ b ^ 2) :
    5 * (a ^ 2 + b ^ 2 + c ^ 2) < 2 * (2 * a + b) ^ 2 ∨ 5 * (a ^ 2 + b ^ 2 + c ^ 2) < 2 * (2 * a - b) ^ 2 := by
  have m := mul_le_mul_of_nonneg_left (sq_le_sq.1 h1) (abs_nonneg b)
  rw [← sq, sq_abs, ← abs_mul] at m
  have a0 : 0 < a ^ 2 := by linarith
  rcases le_or_gt 0 (b * a) with k | k
  · rw [abs_of_nonneg k] at m; left; linarith
  · rw [abs_of_neg k] at m; right; linarith

/-- **For the rays of Conway and Kochen the conclusion holds for every direction.** -/
theorem ck_works (p : E) (hp : p ≠ 0) : ∃ q : E, q ≠ 0 ∧ Near q p ∧ (failing (bases ck) (cap ck q)).card = 1 := by
  have n : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
  have pos : 0 < p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by rw [← n]; have := norm_pos_iff.2 hp; positivity
  have key : ∀ q ∈ poles, 5 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) < 2 * (q.1 * p 0 + q.2.1 * p 1 + q.2.2 * p 2) ^ 2 →
      ∃ q : E, q ≠ 0 ∧ Near q p ∧ (failing (bases ck) (cap ck q)).card = 1 := by
    intro q hq h
    have five : dot q q = 5 := by
      have : ∀ q ∈ poles, dot q q = 5 := by decide
      exact this q hq
    have i : ⟪vec q, p⟫_ℝ = q.1 * p 0 + q.2.1 * p 1 + q.2.2 * p 2 := by rw [inner_eq]; simp [vec]
    refine ⟨vec q, fun h0 => ?_, ?_, pole_single hq⟩
    · have := norm_vec q; rw [h0, five] at this; norm_num at this
    · unfold Near; rw [norm_vec, five, i, n]; push_cast; exact h
  rcases le_total (p 1 ^ 2) (p 0 ^ 2) with h1 | h1 <;> rcases le_total (p 2 ^ 2) (p 1 ^ 2) with h2 | h2 <;>
    rcases le_total (p 2 ^ 2) (p 0 ^ 2) with h3 | h3
  · rcases order (by linarith) h1 h2 with k | k
    exacts [key (2, 1, 0) (by decide) (by push_cast; linarith), key (2, -1, 0) (by decide) (by push_cast; linarith)]
  · rcases order (by linarith) h1 h2 with k | k
    exacts [key (2, 1, 0) (by decide) (by push_cast; linarith), key (2, -1, 0) (by decide) (by push_cast; linarith)]
  · rcases order (by linarith) h3 h2 with k | k
    exacts [key (2, 0, 1) (by decide) (by push_cast; linarith), key (2, 0, -1) (by decide) (by push_cast; linarith)]
  · rcases order (by linarith) h3 h1 with k | k
    exacts [key (1, 0, 2) (by decide) (by push_cast; linarith), key (-1, 0, 2) (by decide) (by push_cast; linarith)]
  · rcases order (by linarith) h1 h3 with k | k
    exacts [key (1, 2, 0) (by decide) (by push_cast; linarith), key (-1, 2, 0) (by decide) (by push_cast; linarith)]
  · rcases order (by linarith) h2 h3 with k | k
    exacts [key (0, 2, 1) (by decide) (by push_cast; linarith), key (0, 2, -1) (by decide) (by push_cast; linarith)]
  · rcases order (by linarith) h2 h1 with k | k
    exacts [key (0, 1, 2) (by decide) (by push_cast; linarith), key (0, -1, 2) (by decide) (by push_cast; linarith)]
  · rcases order (by linarith) h2 h1 with k | k
    exacts [key (0, 1, 2) (by decide) (by push_cast; linarith), key (0, -1, 2) (by decide) (by push_cast; linarith)]

/-- One base: the coordinate axes. -/
noncomputable def one (i : Fin 3) : E := EuclideanSpace.single i 1

/-- **Without "no cap hits all" the main theorem is false.** -/
theorem noCap_needed : (∀ v, one v ≠ 0) ∧ (∀ t ∈ ({Finset.univ} : Finset (Finset (Fin 3))), (orthGraph one).IsNClique 3 t) ∧
    ¬∃ q : E, q ≠ 0 ∧ Near q (one 0) ∧ (failing {Finset.univ} (cap one q)).card = 1 := by
  refine ⟨fun v => by simp [one], fun t ht => ?_, ?_⟩
  · rw [Finset.mem_singleton.1 ht]
    refine ⟨fun v _ w _ hne => ⟨hne, ?_⟩, rfl⟩
    simp [one, EuclideanSpace.inner_single_left, hne]
  · rintro ⟨q, -, hq, h⟩
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (by rw [h]; norm_num)
    obtain ⟨h1, h2⟩ := mem_failing.1 ht
    rw [Finset.mem_singleton.1 h1] at h2
    exact h2 0 (Finset.mem_univ _) hq

end EveryDirection.Examples
