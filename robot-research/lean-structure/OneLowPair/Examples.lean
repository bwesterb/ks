import OneLowPair.Main
import ActivePairs.Examples

/-!
# Controls

* `uncolourable_needed`: a set of 29 whole-number rays with everything that the text asks, except that it has a colouring: exactly twelve bases, `o` in
  three, the others in one or two, every ray needed, both further hypotheses.  It has TWO low pairs.  So the hypotheses other than "no colouring" can
  be met together, and the theorem is false without "no colouring".
* `twelve_needed`: the system on 31 rays of Conway and Kochen has a ray with four low pairs: "at most thirty rays, twelve bases" is needed.
* `forest_five`: a ring of five: no leaf.  "At most four" is needed in `forest`.
-/

open scoped InnerProductSpace
open Classical BowTies TwoThreefold CommonMate
open TriangleRules hiding sg sg_sq sg_ne away
open QuadrantSwitches.Examples (Z3 sys pt ob good full raysOK sets sys_orth isRays)
open CommonMate.Examples (bases_eq mul_eq adj together)
open ActivePairs ActivePairs.Examples

namespace OneLowPair.Examples

def L : List Z3 := [(0, 0, 1), (0, 1, -1), (0, 1, 0), (0, 1, 1), (1, -3, 1), (1, -2, 0), (1, -2, 2), (1, -1, 0), (1, -1, 1), (1, 0, -1), (1, 1, -1), (1, 1, 1), (1, 1, 2), (1, 2, 1), (2, -3, 0), (2, -1, -2), (2, -1, -1), (2, -1, 1), (2, 0, 3), (2, 1, -1), (2, 1, 0), (2, 2, 1), (2, 3, 0), (2, 3, 3), (3, -2, 0), (3, -1, -1), (3, 0, -2), (3, 2, 0), (3, 2, 3)]
def T : List (Fin 29 × Fin 29 × Fin 29) := [(1, 23, 25), (0, 14, 27), (8, 9, 13), (2, 18, 26), (6, 15, 21), (0, 22, 24), (0, 5, 20), (3, 8, 19), (4, 9, 28), (1, 11, 16), (3, 10, 17), (7, 10, 12)]
/-- For each ray `v` a choice of 1s without `v` that has a 1 in every base without `v`. -/
def C : List (List (Fin 29)) := [[4, 6, 8, 10, 11, 18, 25], [0, 4, 6, 8, 10, 18], [0, 4, 6, 8, 10, 11, 25], [0, 4, 6, 8, 10, 11, 18, 25], [0, 6, 8, 10, 11, 18, 25], [0, 4, 6, 8, 10, 11, 18, 25], [0, 4, 8, 10, 11, 18, 25], [0, 4, 6, 8, 10, 11, 18, 25], [0, 4, 6, 10, 11, 18, 25], [0, 6, 8, 10, 11, 18, 25], [0, 4, 6, 8, 11, 18, 25], [0, 4, 6, 8, 10, 18, 25], [0, 4, 6, 8, 10, 11, 18, 25], [0, 4, 6, 8, 10, 11, 18, 25], [4, 5, 6, 8, 10, 11, 18, 24, 25], [0, 4, 8, 10, 11, 18, 25], [0, 4, 6, 8, 10, 18, 25], [0, 4, 6, 8, 10, 11, 18, 25], [0, 4, 6, 8, 10, 11, 25], [0, 4, 6, 8, 10, 11, 18, 25], [0, 4, 6, 8, 10, 11, 18, 25], [0, 4, 8, 10, 11, 18, 25], [0, 4, 6, 8, 10, 11, 18, 25], [0, 1, 4, 6, 8, 10, 18], [0, 4, 6, 8, 10, 11, 18, 25], [0, 1, 4, 6, 8, 10, 18], [0, 4, 6, 8, 10, 11, 25], [4, 5, 6, 8, 10, 11, 18, 24, 25], [0, 6, 8, 10, 11, 18, 25]]

def cnt (v : Fin 29) : ℕ := (T.filter fun t => mem3 v t).length

def chk (v : Fin 29) (c : List (Fin 29)) : Bool := !c.contains v && (c.all (fun a => c.all fun b => a == b || !ob L a b) &&
  T.all fun t => mem3 v t || c.any fun a => mem3 a t)
def needOK : Bool := (List.finRange 29).all fun v => chk v (C.getD v.1 [])
def singleOK : Bool := T.all fun t => !mem3 0 t || (List.finRange 29).all fun y => (List.finRange 29).all fun z =>
  !(mem3 y t && (mem3 z t && (cnt y == 2 && cnt z == 2))) || y == z

theorem ok : good L T = true ∧ full L T = true ∧ raysOK L 29 = true ∧ needOK = true ∧ singleOK = true := by decide +kernel

lemma mul_cnt (v : Fin 29) : mul (orthGraph (sys L : Fin 29 → E)) v = cnt v := by
  rw [mul_eq L T ok.1 ok.2.1]
  have : ∀ v : Fin 29, ((sets T).filter fun t => v ∈ t).card = cnt v := by decide +kernel
  exact this v

lemma off_eq : off (sys L : Fin 29 → E) 0 = sets (T.filter fun t => !mem3 0 t) := by
  ext t
  rw [mem_off, bases_eq L T ok.1 ok.2.1, mem_sets, mem_sets]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, h⟩
    rw [mem_tri] at h
    exact ⟨s, List.mem_filter.2 ⟨hs, by simpa using h⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hs
    exact ⟨⟨s, h1, rfl⟩, by rw [mem_tri]; simpa using h2⟩

lemma need_of {v : Fin 29} {c : List (Fin 29)} (h : chk v c = true) : Needed (orthGraph (sys L : Fin 29 → E)) v := by
  obtain ⟨g, f, r, -⟩ := ok
  unfold chk at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.contains_eq_mem,
    decide_eq_false_iff_not] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨{a | a ∈ c}, h1, fun a ha b hb k => ?_, fun t ht vt => ?_⟩
  · rcases h2 a ha b hb with e | e
    · exact k.ne e
    · rw [(adj L r).1 k] at e; cases e
  · have ht' : t ∈ bases (orthGraph (sys L : Fin 29 → E)) := by unfold bases; convert ht
    rw [bases_eq L T g f] at ht'
    obtain ⟨s, hs, rfl⟩ := (mem_sets T).1 ht'
    rcases h3 s hs with e | ⟨a, a1, a2⟩
    exacts [absurd ((mem_tri).2 e) vt, ⟨a, mem_tri.2 a2, a1⟩]

/-- **"No colouring" is needed**, and all other hypotheses of the text can be met together with two low pairs. -/
theorem uncolourable_needed : ∃ (x : Fin 29 → E) (o : Fin 29), IsRays x ∧ (∀ v, Needed (orthGraph x) v) ∧ (bases (orthGraph x)).card = 12 ∧
    mul (orthGraph x) o = 3 ∧ (∀ v, 1 ≤ mul (orthGraph x) v ∧ (v ≠ o → mul (orthGraph x) v ≤ 2)) ∧
    (∀ y, (orthGraph x).Adj o y → mul (orthGraph x) y = 2 → Together (orthGraph x) o y) ∧
    (∀ t ∈ bases (orthGraph x), o ∈ t → ∀ y ∈ t, ∀ z ∈ t, mul (orthGraph x) y = 2 → mul (orthGraph x) z = 2 → y = z) ∧
    (lowPairs x o (off x o)).card = 2 := by
  obtain ⟨g, f, r, nd, sg⟩ := ok
  refine ⟨sys L, 0, isRays L r, fun v => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact need_of (List.all_eq_true.1 nd v (List.mem_finRange v))
  · rw [bases_eq L T g f]; decide +kernel
  · rw [mul_cnt]; decide +kernel
  · intro v; rw [mul_cnt]; revert v; decide +kernel
  · intro y a m
    rw [adj L r] at a
    rw [mul_cnt] at m
    rw [together L T g f]
    revert y; decide +kernel
  · rw [bases_eq L T g f]
    intro t ht ot y hy z hz m1 m2
    rw [mul_cnt] at m1 m2
    obtain ⟨s, hs, rfl⟩ := (mem_sets T).1 ht
    rw [mem_tri] at ot hy hz
    have h := List.all_eq_true.1 sg s hs
    rw [ot, Bool.not_true, Bool.false_or] at h
    have h := List.all_eq_true.1 (List.all_eq_true.1 h y (List.mem_finRange y)) z (List.mem_finRange z)
    rw [hy, hz, m1, m2] at h
    simpa using h
  · rw [off_eq, lowPairs_eq]; decide +kernel

/-- **"Twelve bases on at most thirty rays" is needed**: Conway and Kochen's system. -/
theorem twelve_needed : ∃ o, IsKS Exchange.Examples.ck ∧ ¬(lowPairs Exchange.Examples.ck o (off Exchange.Examples.ck o)).card ≤ 1 := by
  obtain ⟨o, h, c, -⟩ := ck_met
  exact ⟨o, h, by omega⟩

def r5 (a b : Fin 5) : Bool := b == a + 1 || a == b + 1
lemma r5_ok : (∀ a b, r5 b a = r5 a b) ∧ (∀ a, r5 a a = false) ∧
    (∀ a b c d, (a == c || (b == d || !(r5 a b && (r5 b c && (r5 c d && r5 d a))))) = true) ∧
    ∀ s, ∃ a b, r5 s a = true ∧ r5 s b = true ∧ a ≠ b ∧ r5 a b = false := by decide +kernel

/-- **"At most four" is needed in `forest`**: in a ring of five every vertex has two neighbours that are not joined. -/
theorem forest_five : ∃ H : SimpleGraph (Fin 5), TwoThreefold.NoSquare H ∧
    ∀ s, ∃ a b, H.Adj s a ∧ H.Adj s b ∧ a ≠ b ∧ ¬H.Adj a b := by
  refine ⟨⟨fun a b => r5 a b = true, ⟨fun a b (h : r5 a b = true) => show r5 b a = true from (r5_ok.1 a b).trans h⟩, ⟨fun a (h : r5 a a = true) => absurd ((r5_ok.2.1 a).symm.trans h) Bool.false_ne_true⟩⟩, ?_, ?_⟩
  · intro a b c d h1 h2 h3 h4 h5 h6
    have h3 : r5 a b = true := h3
    have h4 : r5 b c = true := h4
    have h5 : r5 c d = true := h5
    have h6 : r5 d a = true := h6
    have h := r5_ok.2.2.1 a b c d
    rw [h3, h4, h5, h6, beq_eq_false_iff_ne.2 h1, beq_eq_false_iff_ne.2 h2] at h
    exact Bool.false_ne_true h
  · intro s
    obtain ⟨a, b, h1, h2, h3, h4⟩ := r5_ok.2.2.2 s
    exact ⟨a, b, h1, h2, h3, fun h => absurd (h4.symm.trans h) Bool.false_ne_true⟩

end OneLowPair.Examples
