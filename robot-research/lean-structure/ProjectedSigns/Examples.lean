import ProjectedSigns.Main
import QuadrantSwitches.Examples

/-!
# Controls

1. Lists that the checker refutes in the kernel: the example of 056ap section 1, four binary contexts pairwise in contact, two lists with five contacts.
2. A real system (Conway and Kochen, two poles) with all its bases, right angles and two-sided blockers `Realises` its list, so no certificate refutes it.
3. The hypotheses "different rays" and "active" cannot be left out.
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches

namespace ProjectedSigns.Examples

abbrev Z3 := ℤ × ℤ × ℤ

/-! ### Refuted lists -/

/-- 056ap, section 1: `(0, 1)` is a binary context `(t, s)`, `2` and `4` are the only blockers of `t`, with partners `3`, `5`; `6` blocks `s` and is
perpendicular to both partners; `t` has blockers on both sides. -/
def twoSided : Slots :=
  ⟨7, [], [(0, 1), (2, 3), (4, 5)], [(0, 2), (0, 4), (1, 6), (6, 3), (6, 5)], [(1, 2), (1, 4), (0, 6)], [[(0, 2, true), (0, 4, true)],
  [(0, 2, false), (0, 4, false)]]⟩

def twoSidedCert : Cert :=
  [.walk 2 0 1 6, .walk 4 0 1 6, .pair 3 2 6, .pair 5 4 6].foldr .rule
    (.split 4 (.rule (.side 1 0) .stop) (.rule (.side 0 0) .stop))

/-- Four binary contexts, every two of them with a contact: up to the names the only such list without a ring of four right angles. -/
def fourPairs : Slots :=
  ⟨8, [], [(0, 1), (2, 3), (4, 5), (6, 7)], [(0, 2), (0, 4), (1, 6), (2, 7), (3, 5), (5, 6)], [(0, 5), (0, 6), (0, 7), (1, 5), (2, 4),
  (3, 4), (4, 6), (5, 7)], []⟩

def fourPairsCert : Cert :=
  ([.walk 4 0 2 7, .walk 0 1 6 5, .walk 0 4 5 3, .walk 4 5 6 7, .pair 2 3 0, .pair 4 5 0].foldr .rule .stop)

/-- Four binary contexts with only five contacts, first list. -/
def fiveContactsA : Slots :=
  ⟨8, [], [(0, 1), (2, 3), (4, 5), (6, 7)], [(0, 2), (0, 4), (1, 6), (3, 5), (3, 7)], [(0, 3), (0, 5), (0, 6), (1, 2), (1, 4), (1, 7),
  (2, 5), (2, 7), (3, 4), (3, 6), (5, 7)], []⟩

def fiveContactsACert : Cert :=
  ([.walk 2 0 1 6, .walk 4 0 1 6, .walk 0 1 6 7, .walk 0 2 3 5, .walk 0 2 3 7, .walk 7 3 5 4, .walk 2 3 7 6, .walk 5 3 7 6,
  .walk 0 4 5 3, .pair 2 3 0, .pair 4 5 0, .pair 6 7 4, .pair 5 4 6].foldr .rule .stop)

/-- Four binary contexts with five contacts, second list. -/
def fiveContactsB : Slots :=
  ⟨8, [], [(0, 1), (2, 3), (4, 5), (6, 7)], [(0, 2), (0, 4), (1, 6), (2, 7), (5, 7)], [(0, 5), (0, 6), (0, 7), (1, 4), (1, 7), (2, 4),
  (2, 5), (4, 7), (5, 6)], []⟩

def fiveContactsBCert : Cert :=
  ([.walk 4 0 1 6, .walk 2 0 4 5, .walk 0 1 6 7, .walk 0 2 7 5, .walk 0 4 5 7, .walk 4 5 7 2, .walk 4 5 7 6, .pair 4 5 0,
  .pair 5 4 2].foldr .rule .stop)

/-- A ring of four right angles. -/
def ring : Slots :=
  ⟨4, [], [], [(0, 1), (1, 2), (2, 3), (3, 0)], [(0, 2), (1, 3)], []⟩

def ringCert : Cert :=
  ([.walk 3 0 1 2].foldr .rule .stop)

theorem twoSided_refuted : check twoSided twoSidedCert = true := by decide +kernel
theorem fourPairs_refuted : check fourPairs fourPairsCert = true := by decide +kernel
theorem fiveContactsA_refuted : check fiveContactsA fiveContactsACert = true := by decide +kernel
theorem fiveContactsB_refuted : check fiveContactsB fiveContactsBCert = true := by decide +kernel
theorem ring_refuted : check ring ringCert = true := by decide +kernel

/-- No real rays, seen from any pole, have the right angles and sides of these lists. -/
theorem none_real (p : E) (y : ℕ → E) : ¬Realises twoSided p y ∧ ¬Realises fourPairs p y ∧ ¬Realises fiveContactsA p y ∧
    ¬Realises fiveContactsB p y ∧ ¬Realises ring p y :=
  ⟨check_sound twoSided_refuted p y, check_sound fourPairs_refuted p y, check_sound fiveContactsA_refuted p y,
    check_sound fiveContactsB_refuted p y, check_sound ring_refuted p y⟩

/-! ### Real systems with whole numbers -/

/-- The vector with whole coordinates. -/
noncomputable def vec (v : Z3) : E := !₂[(v.1 : ℝ), (v.2.1 : ℝ), (v.2.2 : ℝ)]
def zdot (a b : Z3) : ℤ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2
def zcross (a b : Z3) : Z3 := (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)
def zbr (p a b : Z3) : ℤ := zdot p (zcross a b)

theorem inner_vec (a b : Z3) : ⟪vec a, vec b⟫_ℝ = (zdot a b : ℝ) := by rw [inner_coord]; simp [vec, zdot]
theorem br_vec (p a b : Z3) : br (vec p) (vec a) (vec b) = (zbr p a b : ℝ) := by
  rw [br_coord]; simp [vec, zbr, zdot, zcross]

theorem off_vec {a b : Z3} (h : zcross a b ≠ (0, 0, 0)) : Off (vec a) (vec b) := by
  intro r e
  apply h
  have e0 : (b.1 : ℝ) = r * a.1 := by simpa [vec] using congrArg (fun v : E => v 0) e
  have e1 : (b.2.1 : ℝ) = r * a.2.1 := by simpa [vec] using congrArg (fun v : E => v 1) e
  have e2 : (b.2.2 : ℝ) = r * a.2.2 := by simpa [vec] using congrArg (fun v : E => v 2) e
  have g : ∀ z w : ℤ, (z : ℝ) = w → z = w := fun _ _ h => by exact_mod_cast h
  refine Prod.ext (g _ _ ?_) (Prod.ext (g _ _ ?_) (g _ _ ?_)) <;> simp only [zcross] <;> push_cast <;> simp only [e0, e1, e2] <;> ring

/-- All conditions of `Realises`, computed. -/
def real (S : Slots) (p : Z3) (Y : List Z3) : Bool :=
  let y := fun a => Y.getD a (0, 0, 0)
  (List.range S.n).all (fun a => decide (0 < zdot p (y a))) &&
  S.full.all (fun q => decide (zdot (y q.1) (y q.2.1) = 0 ∧ zdot (y q.1) (y q.2.2) = 0 ∧ zdot (y q.2.1) (y q.2.2) = 0)) &&
  S.pairs.all (fun q => decide (0 < zdot p (y q.1) ∧ 0 < zdot p (y q.2) ∧ zdot (y q.1) (y q.2) = 0 ∧ zbr p (y q.1) (y q.2) = 0)) &&
  S.contacts.all (fun q => decide (zdot (y q.1) (y q.2) = 0)) &&
  S.different.all (fun q => decide (zcross (y q.1) (y q.2) ≠ (0, 0, 0))) &&
  S.sides.all fun c => c.any fun l => decide (if l.2.2 then 0 < zbr p (y l.1) (y l.2.1) else zbr p (y l.1) (y l.2.1) < 0)

theorem realises_of_real {S : Slots} {p : Z3} {Y : List Z3} (h : real S p Y = true) :
    Realises S (vec p) (fun a => vec (Y.getD a (0, 0, 0))) := by
  unfold real at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨fun a ha => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => off_vec (h5 q hq), fun c hc => ?_⟩
  · rw [inner_vec]; exact_mod_cast h1 a ha
  · rw [inner_vec, inner_vec, inner_vec]; exact_mod_cast h2 q hq
  · obtain ⟨k1, k2, k3, k4⟩ := h3 q hq
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [inner_vec]; exact_mod_cast k1
    · rw [inner_vec]; exact_mod_cast k2
    · rw [inner_vec]; exact_mod_cast k3
    · rw [br_vec]; exact_mod_cast k4
  · rw [inner_vec]; exact_mod_cast h4 q hq
  · obtain ⟨l, hl, o⟩ := h6 c hc
    refine ⟨l, hl, ?_⟩
    unfold OnSide
    rw [br_vec]
    split_ifs at o ⊢ <;> exact_mod_cast o

def ck0Rays : List Z3 :=
  [(0, -1, 2), (0, -1, 1), (0, 1, 1), (0, 1, 2), (0, -2, 1), (0, 2, 1), (-1, 1, 2), (-1, 1, 1), (1, -1, 1), (1, -1, 2), (-1, 0, 2), (-1,
  0, 1), (1, 0, 1), (1, 0, 2), (-1, -1, 2), (-1, -1, 1), (1, 1, 1), (1, 1, 2), (-1, -2, 1), (1, 2, 1), (-2, 1, 1), (2, -1, 1), (-2, 0,
  1), (2, 0, 1)]

/-- Conway and Kochen seen from their ray `(0, 0, 1)`: all bases and right angles between active rays; both sides at every slot of a binary context
that has blockers on both sides. -/
def ck0 : Slots :=
  ⟨24, [(1, 16, 20), (2, 15, 21), (7, 12, 18), (8, 11, 19)], [(0, 5), (1, 2), (3, 4), (6, 8), (7, 9), (10, 23), (11, 12), (13, 22), (14,
  16), (15, 17)], [(0, 19), (1, 7), (2, 8), (3, 18), (4, 6), (4, 17), (5, 9), (5, 14), (6, 23), (9, 22), (10, 21), (11, 16), (12, 15),
  (13, 20), (14, 23), (17, 22)], [(0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13),
  (0, 14), (0, 15), (0, 16), (0, 17), (0, 18), (0, 20), (0, 21), (0, 22), (0, 23), (1, 3), (1, 4), (1, 5), (1, 6), (1, 8), (1, 9), (1,
  10), (1, 11), (1, 12), (1, 13), (1, 14), (1, 15), (1, 17), (1, 18), (1, 19), (1, 21), (1, 22), (1, 23), (2, 3), (2, 4), (2, 5), (2,
  6), (2, 7), (2, 9), (2, 10), (2, 11), (2, 12), (2, 13), (2, 14), (2, 16), (2, 17), (2, 18), (2, 19), (2, 20), (2, 22), (2, 23), (3,
  5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (3, 12), (3, 13), (3, 14), (3, 15), (3, 16), (3, 17), (3, 19), (3, 20), (3,
  21), (3, 22), (3, 23), (4, 5), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (4, 12), (4, 13), (4, 14), (4, 15), (4, 16), (4, 18), (4,
  19), (4, 20), (4, 21), (4, 22), (4, 23), (5, 6), (5, 7), (5, 8), (5, 10), (5, 11), (5, 12), (5, 13), (5, 15), (5, 16), (5, 17), (5,
  18), (5, 19), (5, 20), (5, 21), (5, 22), (5, 23), (6, 7), (6, 9), (6, 10), (6, 11), (6, 12), (6, 13), (6, 14), (6, 15), (6, 16), (6,
  17), (6, 18), (6, 19), (6, 20), (6, 21), (6, 22), (7, 8), (7, 10), (7, 11), (7, 13), (7, 14), (7, 15), (7, 16), (7, 17), (7, 19),
  (7, 20), (7, 21), (7, 22), (7, 23), (8, 9), (8, 10), (8, 12), (8, 13), (8, 14), (8, 15), (8, 16), (8, 17), (8, 18), (8, 20), (8,
  21), (8, 22), (8, 23), (9, 10), (9, 11), (9, 12), (9, 13), (9, 14), (9, 15), (9, 16), (9, 17), (9, 18), (9, 19), (9, 20), (9, 21),
  (9, 23), (10, 11), (10, 12), (10, 13), (10, 14), (10, 15), (10, 16), (10, 17), (10, 18), (10, 19), (10, 20), (10, 22), (11, 13),
  (11, 14), (11, 15), (11, 17), (11, 18), (11, 20), (11, 21), (11, 22), (11, 23), (12, 13), (12, 14), (12, 16), (12, 17), (12, 19),
  (12, 20), (12, 21), (12, 22), (12, 23), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (13, 19), (13, 21), (13, 23), (14, 15),
  (14, 17), (14, 18), (14, 19), (14, 20), (14, 21), (14, 22), (15, 16), (15, 18), (15, 19), (15, 20), (15, 22), (15, 23), (16, 17),
  (16, 18), (16, 19), (16, 21), (16, 22), (16, 23), (17, 18), (17, 19), (17, 20), (17, 21), (17, 23), (18, 19), (18, 20), (18, 21),
  (18, 22), (18, 23), (19, 20), (19, 21), (19, 22), (19, 23), (20, 21), (20, 22), (20, 23), (21, 22), (21, 23), (22, 23)], [[(5, 9,
  true), (5, 14, true)], [(5, 9, false), (5, 14, false)], [(1, 7, true), (1, 16, true), (1, 20, true)], [(1, 7, false), (1, 16,
  false), (1, 20, false)], [(2, 8, true), (2, 15, true), (2, 21, true)], [(2, 8, false), (2, 15, false), (2, 21, false)], [(4, 6,
  true), (4, 17, true)], [(4, 6, false), (4, 17, false)], [(6, 4, true), (6, 23, true)], [(6, 4, false), (6, 23, false)], [(8, 2,
  true), (8, 11, true), (8, 19, true)], [(8, 2, false), (8, 11, false), (8, 19, false)], [(7, 1, true), (7, 12, true), (7, 18, true)],
  [(7, 1, false), (7, 12, false), (7, 18, false)], [(9, 5, true), (9, 22, true)], [(9, 5, false), (9, 22, false)], [(23, 6, true),
  (23, 14, true)], [(23, 6, false), (23, 14, false)], [(11, 8, true), (11, 16, true), (11, 19, true)], [(11, 8, false), (11, 16,
  false), (11, 19, false)], [(12, 7, true), (12, 15, true), (12, 18, true)], [(12, 7, false), (12, 15, false), (12, 18, false)], [(22,
  9, true), (22, 17, true)], [(22, 9, false), (22, 17, false)], [(14, 5, true), (14, 23, true)], [(14, 5, false), (14, 23, false)],
  [(16, 1, true), (16, 11, true), (16, 20, true)], [(16, 1, false), (16, 11, false), (16, 20, false)], [(15, 2, true), (15, 12, true),
  (15, 21, true)], [(15, 2, false), (15, 12, false), (15, 21, false)], [(17, 4, true), (17, 22, true)], [(17, 4, false), (17, 22,
  false)]]⟩

def ck1Rays : List Z3 :=
  [(0, 0, -1), (0, 1, -2), (0, -1, 0), (0, -1, -1), (0, -1, -2), (0, -2, 1), (0, -2, -1), (1, -1, -2), (1, -1, 0), (1, -1, 1), (1, 0,
  -2), (1, 0, -1), (1, 0, 0), (-1, 0, -2), (1, 1, -2), (1, 1, -1), (-1, -1, -1), (-1, -1, -2), (-1, -2, 0), (-1, -2, -1), (2, -1, -1),
  (2, -1, 0), (2, -1, 1), (2, 0, -1), (2, 0, 1)]

/-- The same system seen from its ray `(1, -1, -1)`. -/
def ck1 : Slots :=
  ⟨25, [(0, 2, 12), (0, 18, 21), (1, 6, 12), (2, 10, 24), (2, 13, 23), (3, 15, 22), (4, 5, 12), (8, 14, 16), (8, 15, 17), (9, 11, 19)],
  [(0, 8), (2, 11), (3, 12), (7, 9), (16, 20)], [(1, 19), (3, 9), (5, 7), (5, 17), (6, 14), (7, 24), (10, 22), (11, 16), (13, 20),
  (14, 24), (17, 23), (18, 20), (18, 22), (19, 21)], [(0, 1), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 9), (0, 10), (0, 11), (0,
  13), (0, 14), (0, 15), (0, 16), (0, 17), (0, 19), (0, 20), (0, 22), (0, 23), (0, 24), (1, 2), (1, 3), (1, 4), (1, 5), (1, 7), (1,
  8), (1, 9), (1, 10), (1, 11), (1, 13), (1, 14), (1, 15), (1, 16), (1, 17), (1, 18), (1, 20), (1, 21), (1, 22), (1, 23), (1, 24), (2,
  3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 14), (2, 15), (2, 16), (2, 17), (2, 18), (2, 19), (2, 20), (2, 21), (2, 22),
  (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 10), (3, 11), (3, 13), (3, 14), (3, 16), (3, 17), (3, 18), (3, 19), (3, 20), (3, 21),
  (3, 23), (3, 24), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (4, 13), (4, 14), (4, 15), (4, 16), (4, 17), (4, 18), (4, 19),
  (4, 20), (4, 21), (4, 22), (4, 23), (4, 24), (5, 6), (5, 8), (5, 9), (5, 10), (5, 11), (5, 13), (5, 14), (5, 15), (5, 16), (5, 18),
  (5, 19), (5, 20), (5, 21), (5, 22), (5, 23), (5, 24), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (6, 13), (6, 15), (6, 16), (6, 17),
  (6, 18), (6, 19), (6, 20), (6, 21), (6, 22), (6, 23), (6, 24), (7, 8), (7, 10), (7, 11), (7, 12), (7, 13), (7, 14), (7, 15), (7,
  16), (7, 17), (7, 18), (7, 19), (7, 20), (7, 21), (7, 22), (7, 23), (8, 9), (8, 10), (8, 11), (8, 12), (8, 13), (8, 18), (8, 19),
  (8, 20), (8, 21), (8, 22), (8, 23), (8, 24), (9, 10), (9, 12), (9, 13), (9, 14), (9, 15), (9, 16), (9, 17), (9, 18), (9, 20), (9,
  21), (9, 22), (9, 23), (9, 24), (10, 11), (10, 12), (10, 13), (10, 14), (10, 15), (10, 16), (10, 17), (10, 18), (10, 19), (10, 20),
  (10, 21), (10, 23), (11, 12), (11, 13), (11, 14), (11, 15), (11, 17), (11, 18), (11, 20), (11, 21), (11, 22), (11, 23), (11, 24),
  (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (12, 20), (12, 21), (12, 22), (12, 23), (12, 24), (13, 14),
  (13, 15), (13, 16), (13, 17), (13, 18), (13, 19), (13, 21), (13, 22), (13, 24), (14, 15), (14, 17), (14, 18), (14, 19), (14, 20),
  (14, 21), (14, 22), (14, 23), (15, 16), (15, 18), (15, 19), (15, 20), (15, 21), (15, 23), (15, 24), (16, 17), (16, 18), (16, 19),
  (16, 21), (16, 22), (16, 23), (16, 24), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (17, 24), (18, 19), (18, 23), (18, 24),
  (19, 20), (19, 22), (19, 23), (19, 24), (20, 21), (20, 22), (20, 23), (20, 24), (21, 22), (21, 23), (21, 24), (22, 23), (22, 24),
  (23, 24)], [[(0, 2, true), (0, 12, true), (0, 18, true), (0, 21, true)], [(0, 2, false), (0, 12, false), (0, 18, false), (0, 21,
  false)], [(8, 14, true), (8, 15, true), (8, 16, true), (8, 17, true)], [(8, 14, false), (8, 15, false), (8, 16, false), (8, 17,
  false)], [(2, 0, true), (2, 10, true), (2, 12, true), (2, 13, true), (2, 23, true), (2, 24, true)], [(2, 0, false), (2, 10, false),
  (2, 12, false), (2, 13, false), (2, 23, false), (2, 24, false)], [(11, 9, true), (11, 16, true), (11, 19, true)], [(11, 9, false),
  (11, 16, false), (11, 19, false)], [(3, 9, true), (3, 15, true), (3, 22, true)], [(3, 9, false), (3, 15, false), (3, 22, false)],
  [(12, 0, true), (12, 1, true), (12, 2, true), (12, 4, true), (12, 5, true), (12, 6, true)], [(12, 0, false), (12, 1, false), (12, 2,
  false), (12, 4, false), (12, 5, false), (12, 6, false)], [(7, 5, true), (7, 24, true)], [(7, 5, false), (7, 24, false)], [(9, 3,
  true), (9, 11, true), (9, 19, true)], [(9, 3, false), (9, 11, false), (9, 19, false)], [(16, 8, true), (16, 11, true), (16, 14,
  true)], [(16, 8, false), (16, 11, false), (16, 14, false)], [(20, 13, true), (20, 18, true)], [(20, 13, false), (20, 18, false)]]⟩

theorem ck0_real : real ck0 (0, 0, 1) ck0Rays = true := by decide +kernel
theorem ck1_real : real ck1 (1, -1, -1) ck1Rays = true := by decide +kernel

/-- **The rules exclude nothing at Conway and Kochen's system**: seen from two of its rays, no certificate refutes the list of all its bases,
right angles and two-sided blockers. -/
theorem ck_not_refuted (c : Cert) : check ck0 c = false ∧ check ck1 c = false := by
  constructor <;> by_contra h
  · exact check_sound (Bool.eq_true_of_not_eq_false h) _ _ (realises_of_real ck0_real)
  · exact check_sound (Bool.eq_true_of_not_eq_false h) _ _ (realises_of_real ck1_real)

/-! ### What cannot be left out -/

/-- **Equal rays in two slots**: without the entry that slots 0 and 2 are different the ring of four right angles is real. -/
theorem different_needed : Realises { ring with different := [(1, 3)] } (vec (1, 1, 2))
    (fun a => vec ([(0, 0, 1), (1, 0, 0), (0, 0, 1), (0, 1, 0)].getD a (0, 0, 0))) := realises_of_real (by decide +kernel)

/-- **The middle ray must be active**: two different neighbours of a horizontal ray can have bracket zero. -/
theorem active_needed : ⟪vec (0, 0, 1), vec (1, 0, 0)⟫_ℝ = 0 ∧ ⟪vec (1, 0, 0), vec (0, 1, 1)⟫_ℝ = 0 ∧ ⟪vec (1, 0, 0), vec (0, -1, 1)⟫_ℝ = 0 ∧
    Off (vec (0, 1, 1)) (vec (0, -1, 1)) ∧ br (vec (0, 0, 1)) (vec (0, 1, 1)) (vec (0, -1, 1)) = 0 := by
  refine ⟨?_, ?_, ?_, off_vec (by decide), ?_⟩ <;> simp [inner_vec, br_vec, zdot, zbr, zcross]

/-- **Ties of azimuths with bracket zero occur between active rays**, so the formal perturbation (or the exact rules) are needed: three slots of
two binary contexts over one line. -/
theorem ties_occur : br (vec (0, 0, 1)) (vec (1, 0, 1)) (vec (2, 0, 1)) = 0 ∧ 0 < ⟪vec (0, 0, 1), vec (1, 0, 1)⟫_ℝ ∧
    0 < ⟪vec (0, 0, 1), vec (2, 0, 1)⟫_ℝ ∧ Off (vec (1, 0, 1)) (vec (2, 0, 1)) := by
  refine ⟨?_, ?_, ?_, off_vec (by decide)⟩ <;> simp [inner_vec, br_vec, zdot, zbr, zcross]

end ProjectedSigns.Examples
