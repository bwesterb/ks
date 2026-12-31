import ActivePairs.Twelve
import CommonMate.Examples

/-!
# Controls

* `twelve_needed`: twelve bases of whole-number rays that forbid a ray at one and have FOUR low pairs: "nine" is needed in `two_low`.
* `forbid_needed`: nine bases that do not forbid the ray: six low pairs, and an active ray without any contact.
* `ck_met`: in the system on 31 rays of Conway and Kochen a ray has four low pairs: the hypotheses of `two_cost` can be met.
* `prices_refuse`: the test of the tables refuses a price `D` that is smaller by 40000 (relative change below one in 10^5).
-/

open scoped InnerProductSpace
open Classical BowTies TwoThreefold CommonMate
open TriangleRules hiding sg sg_sq sg_ne
open QuadrantSwitches.Examples (Z3 sys pt ob good full raysOK fails fails_sound sets sys_orth)
open CommonMate.Examples (TC LC okC ck_eq bases_eq)

namespace ActivePairs.Examples

section generic
variable {n : ℕ} (L : List Z3) (T : List (Fin n × Fin n × Fin n))

def mem3 (a : Fin n) (t : Fin n × Fin n × Fin n) : Bool := a == t.1 || (a == t.2.1 || a == t.2.2)
def dis3 (t s : Fin n × Fin n × Fin n) : Bool := !mem3 t.1 s && (!mem3 t.2.1 s && !mem3 t.2.2 s)
def lk (o a b : Fin n) : Bool := ob L a b && (!ob L o a && (!ob L o b && T.any fun t => mem3 a t && T.any fun s => mem3 b s && dis3 t s))
def tri (t : Fin n × Fin n × Fin n) : Finset (Fin n) := {t.1, t.2.1, t.2.2}
def degN (o a : Fin n) : ℕ := ((List.finRange n).filter fun b => lk L T o a b).length
def lowN (o : Fin n) (t : Fin n × Fin n × Fin n) : Bool := [t.1, t.2.1, t.2.2].any (fun a => ob L o a) &&
  [t.1, t.2.1, t.2.2].any fun a => !ob L o a && degN L T o a == 1

lemma mem_tri {a : Fin n} {t} : a ∈ tri t ↔ mem3 a t = true := by simp [tri, mem3]
lemma mem_sets {t : Finset (Fin n)} : t ∈ sets T ↔ ∃ s ∈ T, tri s = t := by simp [sets, tri]
lemma dis_tri {t s : Fin n × Fin n × Fin n} : Disjoint (tri t) (tri s) ↔ dis3 t s = true := by
  rw [Finset.disjoint_left]
  simp only [dis3, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, ← mem_tri]
  simp [tri]

lemma ob_iff {a b : Fin n} : ob L a b = true ↔ ⟪(sys L a : E), sys L b⟫_ℝ = 0 := by
  rw [ob, decide_eq_true_iff]; exact (sys_orth L).symm

lemma linked {o a b : Fin n} : Linked (sys L : Fin n → E) o (sets T) a b ↔ lk L T o a b = true := by
  simp only [lk, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, ob_iff, List.any_eq_true, ← mem_tri, ← dis_tri]
  constructor
  · rintro ⟨A, hA, B, hB, c⟩
    obtain ⟨t, ht, rfl⟩ := (mem_sets T).1 hA
    obtain ⟨s, hs, rfl⟩ := (mem_sets T).1 hB
    exact ⟨c.orth, c.actA, c.actB, t, ht, c.memA, s, hs, c.memB, c.disj⟩
  · rintro ⟨h1, h2, h3, t, ht, h4, s, hs, h5, h6⟩
    exact ⟨_, (mem_sets T).2 ⟨t, ht, rfl⟩, _, (mem_sets T).2 ⟨s, hs, rfl⟩, h6, h4, h5, h2, h3, h1⟩

lemma deg_eqN (o a : Fin n) : deg (sys L : Fin n → E) o (sets T) a = degN L T o a := by
  have : (rays (sets T)).filter (Linked (sys L : Fin n → E) o (sets T) a) = ((List.finRange n).filter fun b => lk L T o a b).toFinset := by
    ext b
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, linked]
    exact ⟨fun h => h.2, fun h => ⟨linked_rays (linked_symm ((linked L T).2 h)), h⟩⟩
  unfold deg degN
  rw [this, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]

lemma low_iff (o : Fin n) (t : Fin n × Fin n × Fin n) (ht : t ∈ T) : tri t ∈ lowPairs (sys L : Fin n → E) o (sets T) ↔ lowN L T o t = true := by
  have hm : ({t.1, t.2.1, t.2.2} : Finset (Fin n)) ∈ sets T := (mem_sets T).2 ⟨t, ht, rfl⟩
  simp only [mem_lowPairs, Ne, hm, true_and, NineRequired.Touched, lowN, Bool.and_eq_true, List.any_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, ob_iff, beq_iff_eq, deg_eqN, tri, Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
    List.not_mem_nil, or_false]

lemma lowPairs_eq (o : Fin n) : lowPairs (sys L : Fin n → E) o (sets T) = sets (T.filter (lowN L T o)) := by
  ext t
  rw [mem_sets]
  constructor
  · intro h
    obtain ⟨s, hs, rfl⟩ := (mem_sets T).1 (mem_lowPairs.1 h).1
    exact ⟨s, List.mem_filter.2 ⟨hs, (low_iff L T o s hs).1 h⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hs
    exact (low_iff L T o s h1).2 h2

lemma bases_ok (hg : good L T = true) {o : Fin n} (ho : T.all (fun t => !mem3 o t) = true) :
    ∀ t ∈ sets T, Exchange.IsBase (sys L : Fin n → E) t ∧ o ∉ t := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := (mem_sets T).1 ht
  have g := List.all_eq_true.1 hg s hs
  simp only [Bool.and_eq_true, ob_iff, bne_iff_ne] at g
  refine ⟨SimpleGraph.is3Clique_iff.2 ⟨s.1, s.2.1, s.2.2, ⟨g.1, g.2.2.2.1⟩, ⟨g.2.1, g.2.2.2.2.1⟩, ⟨g.2.2.1, g.2.2.2.2.2⟩, rfl⟩, ?_⟩
  rw [mem_tri]
  simpa using List.all_eq_true.1 ho s hs

/-- The list forbids `o` at one: `z` is a ray at a right angle to `o`. -/
lemma forbids {o z : Fin n} (hz : ob L o z = true) (ne : o ≠ z) (h : fails L z T [o] = true) :
    Cutting.Forces (sys L : Fin n → E) (sets T) o := by
  intro c hc ho
  have hv : z ∉ c := fun q => hc o ho z q ne ((ob_iff L).1 hz)
  obtain ⟨t, ht, h1, h2, h3⟩ := fails_sound L hv (fun i hi j hj ne e => hc i hi j hj ne ((sys_orth L).2 e)) T [o] h
    (fun i hi => by rw [List.mem_singleton.1 hi]; exact ho)
  refine ⟨tri t, (mem_sets T).2 ⟨t, ht, rfl⟩, fun u hu => ?_⟩
  simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl <;> assumption

end generic

def LW : List Z3 := [(0, -2, 0), (-2, -2, -2), (-2, -2, 0), (-2, -2, 1), (-2, -2, 2), (-2, -1, -1), (-2, -1, 0), (-2, -1, 1), (-2, 0, -2), (-2, 0, 0), (-2, 0, 2), (-2, 1, -2), (-2, 1, 0), (-2, 1, 1), (-2, 2, -2), (-2, 2, 0), (-2, 2, 2), (-1, -2, -1), (-1, -2, 0), (-1, -2, 1), (-1, 2, -1), (-1, 2, 0), (-1, 2, 1), (-1, 2, 2), (0, -2, -2), (0, -2, 2), (0, 0, -2)]
def TW : List (Fin 27 × Fin 27 × Fin 27) := [(1, 10, 20), (4, 8, 22), (8, 16, 19), (10, 14, 17), (2, 15, 26), (6, 21, 26), (12, 18, 26), (9, 24, 25), (1, 13, 25), (5, 16, 25), (7, 14, 24), (3, 11, 23)]
def TN : List (Fin 27 × Fin 27 × Fin 27) := [(1, 10, 20), (3, 11, 23), (4, 8, 22), (6, 21, 26), (7, 14, 24), (8, 16, 19), (9, 24, 25), (10, 14, 17), (12, 18, 26)]

/-- **"Nine" is needed**: twelve bases forbid a ray at one and have four low pairs. -/
theorem twelve_needed : ∃ (x : Fin 27 → E) (F : Finset (Finset (Fin 27))), Cutting.IsRays x ∧ (∀ t ∈ F, Exchange.IsBase x t ∧ 0 ∉ t) ∧
    Cutting.Forces x F 0 ∧ F.card = 12 ∧ (lowPairs x 0 F).card = 4 := by
  have r : raysOK LW 27 = true := by decide +kernel
  refine ⟨sys LW, sets TW, cut (QuadrantSwitches.Examples.isRays LW r), bases_ok LW TW (by decide +kernel) (by decide +kernel),
    forbids LW TW (z := 26) (by decide +kernel) (by decide) (by decide +kernel), by decide +kernel, ?_⟩
  rw [lowPairs_eq]; decide +kernel

/-- **"The bases forbid `v` at one" is needed**: nine bases with six low pairs, and the active ray 3 has no contact at all. -/
theorem forbid_needed : ∃ (x : Fin 27 → E) (F : Finset (Finset (Fin 27))), Cutting.IsRays x ∧ (∀ t ∈ F, Exchange.IsBase x t ∧ 0 ∉ t) ∧
    F.card = 9 ∧ (lowPairs x 0 F).card = 6 ∧ (∃ t ∈ F, 3 ∈ t) ∧ ⟪x 0, x 3⟫_ℝ ≠ 0 ∧ deg x 0 F 3 = 0 := by
  have r : raysOK LW 27 = true := by decide +kernel
  refine ⟨sys LW, sets TN, cut (QuadrantSwitches.Examples.isRays LW r), bases_ok LW TN (by decide +kernel) (by decide +kernel),
    by decide +kernel, ?_, by decide +kernel, ?_, ?_⟩
  · rw [lowPairs_eq]; decide +kernel
  · rw [Ne, ← ob_iff]; decide +kernel
  · rw [deg_eqN]; decide +kernel

/-- **Conway and Kochen**: the vertical ray has four low pairs, so the hypotheses of `two_cost` can be met, and its conclusion holds. -/
theorem ck_met : ∃ o, IsKS Exchange.Examples.ck ∧ (lowPairs Exchange.Examples.ck o (off Exchange.Examples.ck o)).card = 4 ∧
    5 ≤ (gaps Exchange.Examples.ck o).card + surplus Exchange.Examples.ck o := by
  obtain ⟨g, f, r⟩ := okC
  have ks : IsKS Exchange.Examples.ck := Exchange.Examples.ck_isKS
  have e : off Exchange.Examples.ck 0 = sets (TC.filter fun t => !mem3 0 t) := by
    rw [← ck_eq]
    ext t
    rw [mem_off, bases_eq LC TC g f, mem_sets, mem_sets]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, h⟩
      rw [mem_tri] at h
      exact ⟨s, List.mem_filter.2 ⟨hs, by simpa using h⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hs
      exact ⟨⟨s, h1, rfl⟩, by rw [mem_tri]; simpa using h2⟩
  have c : (lowPairs Exchange.Examples.ck 0 (off Exchange.Examples.ck 0)).card = 4 := by
    rw [e, ← ck_eq, lowPairs_eq]; decide +kernel
  exact ⟨0, ks, c, two_cost ks (by omega)⟩

set_option maxRecDepth 100000 in
/-- **The test refuses smaller prices.** -/
theorem prices_refuse : repOK NineRequired.table3 485674784 (5726800000 - 40000) = false ∧
    repOK NineRequired.table4 445812166 (5605600000 - 40000) = false ∧
    repOK NineRequired.table5 314758474 (5392300000 - 40000) = false := by decide +kernel

end ActivePairs.Examples
