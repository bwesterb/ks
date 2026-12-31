import SecondSphere.Main
import TwoHoles.Examples

/-!
# Controls

* `met`: **all hypotheses of `second_sphere_graph` except the bounds on `D` can be met together**, on 63 vertices: a generalised hexagon of order (2, 2) (63 points, 63 lines of three points; joined: on a
  common line).  It has no four-cycle and no pentagon, every vertex lies in three triangles, and no set without edges meets every line.  (The dual hexagon does have such a set; found by `num/hex.py`.)
* `uncolourable_needed`: for one triangle alone all other hypotheses hold, and `D = W = 0`.
-/

open TriangleRules OddHoles TwoHoles

set_option linter.deprecated false
set_option maxRecDepth 100000

namespace SecondSphere.Examples

/-- A search tree: `s i`: all points of line `i` are excluded; `n i a b c`: line `i`, one subtree for each of its points; `o`: this point is excluded already. -/
inductive Tree
  | o : Tree
  | s : ℕ → Tree
  | n : ℕ → Tree → Tree → Tree → Tree

/-- The lines of the hexagon. -/
def lines : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 2), (3, 4, 5), (6, 7, 8), (9, 10, 11), (12, 13, 14), (15, 16, 17), (18, 19, 20), (3, 9, 15), (3, 21, 22), (9, 23, 24), (15, 25, 26), (27,
   28, 29), (30, 31, 32), (33, 34, 35), (36, 37, 38), (0, 10, 12), (0, 39, 40), (10, 27, 33), (12, 41, 42), (23, 43, 44), (36, 45, 46), (24, 47, 48),
   (30, 49, 50), (6, 11, 18), (6, 51, 52), (11, 30, 36), (18, 53, 54), (33, 55, 56), (24, 57, 58), (27, 59, 60), (23, 61, 62), (1, 4, 7), (1, 43, 45),
   (4, 28, 31), (7, 55, 57), (21, 39, 51), (37, 40, 61), (22, 49, 59), (34, 47, 52), (5, 13, 19), (5, 34, 37), (13, 44, 50), (19, 58, 60), (31, 41,
   62), (28, 48, 53), (22, 42, 54), (21, 46, 56), (2, 16, 20), (2, 47, 49), (16, 29, 38), (20, 56, 62), (25, 45, 60), (35, 43, 54), (26, 40, 53), (32,
   39, 58), (8, 14, 17), (8, 59, 61), (14, 46, 48), (17, 32, 35), (38, 42, 57), (26, 50, 55), (25, 41, 52), (29, 44, 51)]

/-- The neighbours of each point, as binary numbers. -/
def masks : List ℕ :=
  [1649267446790, 43980465111189, 703687442890755, 6324784, 2415919274, 154619355160, 6755399441320320, 180143985094820178, 2882303761517265088,
   25201672, 8724158977, 69793482304, 6597069792257, 1143492093431840, 351843721031936, 100860424, 275415990276, 38654820608, 27021597765797952,
   1441151880759877664, 4683743612466167812, 74380312355799048, 595042498814935048, 6917555415936926208, 432767776701022720, 1157462487696703488,
   46162995725762560, 1729382266305512448, 9288677050023952, 2269667280355328, 1688925022193664, 4611688223087788048, 288230963488620544,
   108086442730718208, 4644517504352288, 18023224667406336, 105966506870784, 2305844469502574624, 144119792817733632, 290483279774089217,
   2314850895730311169, 4616194018282311680, 162132060490698752, 18067209435742210, 3386496358817792, 1153000738197078018, 72374322108317696,
   5348041754148868, 9218305772503040, 577727390776557572, 36609340299288576, 4521742108196928, 2394753538719808, 18296973333626880, 9020427758469120,
   217298690677670016, 4647785192783609856, 324263846111871104, 1297037246750785536, 3459327463912374528, 864726312995520512, 5188148007689781504,
   2377902804431798272]

/-- The neighbours of each point as lists. -/
def nbs : List (List ℕ) :=
  [[1, 2, 10, 12, 39, 40], [0, 2, 4, 7, 43, 45], [0, 1, 16, 20, 47, 49], [4, 5, 9, 15, 21, 22], [1, 3, 5, 7, 28, 31], [3, 4, 13, 19, 34, 37], [7, 8,
   11, 18, 51, 52], [1, 4, 6, 8, 55, 57], [6, 7, 14, 17, 59, 61], [3, 10, 11, 15, 23, 24], [0, 9, 11, 12, 27, 33], [6, 9, 10, 18, 30, 36], [0, 10, 13,
   14, 41, 42], [5, 12, 14, 19, 44, 50], [8, 12, 13, 17, 46, 48], [3, 9, 16, 17, 25, 26], [2, 15, 17, 20, 29, 38], [8, 14, 15, 16, 32, 35], [6, 11,
   19, 20, 53, 54], [5, 13, 18, 20, 58, 60], [2, 16, 18, 19, 56, 62], [3, 22, 39, 46, 51, 56], [3, 21, 42, 49, 54, 59], [9, 24, 43, 44, 61, 62], [9,
   23, 47, 48, 57, 58], [15, 26, 41, 45, 52, 60], [15, 25, 40, 50, 53, 55], [10, 28, 29, 33, 59, 60], [4, 27, 29, 31, 48, 53], [16, 27, 28, 38, 44,
   51], [11, 31, 32, 36, 49, 50], [4, 28, 30, 32, 41, 62], [17, 30, 31, 35, 39, 58], [10, 27, 34, 35, 55, 56], [5, 33, 35, 37, 47, 52], [17, 32, 33,
   34, 43, 54], [11, 30, 37, 38, 45, 46], [5, 34, 36, 38, 40, 61], [16, 29, 36, 37, 42, 57], [0, 21, 32, 40, 51, 58], [0, 26, 37, 39, 53, 61], [12,
   25, 31, 42, 52, 62], [12, 22, 38, 41, 54, 57], [1, 23, 35, 44, 45, 54], [13, 23, 29, 43, 50, 51], [1, 25, 36, 43, 46, 60], [14, 21, 36, 45, 48,
   56], [2, 24, 34, 48, 49, 52], [14, 24, 28, 46, 47, 53], [2, 22, 30, 47, 50, 59], [13, 26, 30, 44, 49, 55], [6, 21, 29, 39, 44, 52], [6, 25, 34, 41,
   47, 51], [18, 26, 28, 40, 48, 54], [18, 22, 35, 42, 43, 53], [7, 26, 33, 50, 56, 57], [20, 21, 33, 46, 55, 62], [7, 24, 38, 42, 55, 58], [19, 24,
   32, 39, 57, 60], [8, 22, 27, 49, 60, 61], [19, 25, 27, 45, 58, 59], [8, 23, 37, 40, 59, 62], [20, 23, 31, 41, 56, 61]]

/-- The search: 187 nodes. -/
def tree : Tree :=
  .n 0 (.n 3 (.n 1 .o (.n 2 (.n 35 (.n 4 .o (.n 6 .o .o (.n 5 .o .o (.n 12 (.n 19 .o (.s 20) .o) .o .o))) (.n 5 .o (.n 6 .o (.n 11 (.n 21 .o (.s 37)
    .o) .o .o) .o) .o)) .o .o) .o (.n 4 .o (.n 5 .o (.n 6 (.n 11 (.n 19 .o (.n 13 .o (.s 36) .o) .o) .o .o) .o .o) .o) .o)) (.n 4 .o .o (.n 5 .o (.n 6
    (.n 2 .o (.n 14 (.n 21 .o (.n 22 .o .o (.s 53)) .o) .o .o) .o) .o .o) .o))) .o (.n 2 .o (.n 1 (.n 35 .o .o (.n 4 .o (.n 6 .o .o (.n 5 .o .o (.n 12
    .o (.n 11 (.s 27) .o .o) .o))) (.n 5 .o (.n 6 .o (.n 14 .o (.n 20 .o (.n 10 .o .o (.s 41)) .o) .o) .o) .o))) .o (.n 4 .o .o (.n 6 .o .o (.n 5 (.n
    14 .o .o (.n 18 .o (.n 12 .o .o (.n 13 (.n 11 .o (.s 53) .o) .o .o)) .o)) .o .o)))) (.n 4 .o (.n 6 .o .o (.n 5 (.n 1 .o (.n 12 .o .o (.n 22 .o (.n
    8 .o (.n 20 .o (.s 42) .o) .o) .o)) .o) .o .o)) .o))) (.n 1 (.n 2 (.n 3 .o (.n 35 .o (.n 4 .o (.n 6 .o .o (.n 5 .o .o (.n 13 .o (.n 19 (.s 36) .o
    .o) .o))) (.n 5 .o (.n 6 .o (.n 11 .o (.n 12 (.s 20) .o .o) .o) .o) .o)) .o) .o) .o (.n 5 .o (.n 37 .o (.n 3 .o (.n 4 .o (.n 6 (.n 11 .o (.n 12 .o
    .o (.s 52)) .o) .o .o) .o) (.n 6 .o (.n 4 (.n 14 .o (.n 16 .o (.n 12 .o (.n 11 (.n 13 .o .o (.s 45)) .o .o) .o) .o) .o) .o .o) .o)) .o) .o)) .o
    (.n 2 (.n 6 .o .o (.n 38 .o (.n 3 (.n 5 .o .o (.n 4 (.n 13 (.n 19 .o .o (.n 11 .o (.s 43) .o)) .o .o) .o .o)) (.n 4 .o .o (.n 5 (.n 9 .o (.n 13 .o
    .o (.n 20 (.n 12 .o (.s 61) .o) .o .o)) .o) .o .o)) .o) .o)) .o (.n 4 (.n 36 .o (.n 3 (.n 5 .o (.n 6 (.n 10 .o (.n 14 (.n 19 .o .o (.s 24)) .o .o)
    .o) .o .o) .o) .o (.n 6 .o .o (.n 5 (.n 14 .o .o (.n 20 .o .o (.n 8 .o .o (.s 26)))) .o .o))) .o) .o .o))) (.n 5 (.n 1 .o (.n 2 (.n 3 .o (.n 6 .o
    (.n 4 .o .o (.n 11 .o .o (.n 21 (.n 19 .o (.s 51) .o) .o .o))) .o) .o) .o (.n 37 (.n 3 .o (.n 4 .o (.n 6 (.n 11 .o .o (.n 18 .o (.s 24) .o)) .o
    .o) .o) (.n 6 .o (.n 4 (.n 12 .o .o (.n 16 .o .o (.s 26))) .o .o) .o)) .o .o)) (.n 6 (.n 3 .o (.n 4 .o .o (.n 2 .o (.n 13 .o .o (.n 21 (.n 19 .o
    .o (.s 60)) .o .o)) .o)) .o) .o .o)) .o (.n 2 (.n 6 .o (.n 4 (.n 3 (.n 1 .o (.n 12 (.n 21 .o .o (.n 20 .o (.s 61) .o)) .o .o) .o) .o .o) .o .o)
    .o) (.n 1 (.n 37 .o .o (.n 3 .o (.n 4 .o (.n 6 (.n 13 .o (.n 22 (.n 14 .o .o (.s 45)) .o .o) .o) .o .o) .o) (.n 6 .o (.n 4 (.n 12 .o (.n 11 .o .o
    (.s 59)) .o) .o .o) .o))) .o (.n 4 (.n 6 (.n 3 (.n 13 (.n 21 .o .o (.n 11 .o .o (.s 59))) .o .o) .o .o) .o .o) .o .o)) .o))

def line (i : ℕ) : ℕ × ℕ × ℕ := lines.getD i (0, 0, 0)
def mask (v : ℕ) : ℕ := masks.getD v 0

/-- `dead`: the excluded points. -/
def ok (dead : ℕ) : Tree → Bool
  | .o => false
  | .s i => Nat.blt i 63 && dead.testBit (line i).1 && dead.testBit (line i).2.1 && dead.testBit (line i).2.2
  | .n i a b c => Nat.blt i 63 && (dead.testBit (line i).1 || ok (dead ||| mask (line i).1) a) && (dead.testBit (line i).2.1 || ok (dead ||| mask (line i).2.1) b) &&
      (dead.testBit (line i).2.2 || ok (dead ||| mask (line i).2.2) c)

/-- A search tree that passes leaves no set `A` without edges that meets every line. -/
lemma ok_sound {A : ℕ → Prop} (ind : ∀ v w, A v → A w → (mask v).testBit w = false) (hit : ∀ i < 63, A (line i).1 ∨ A (line i).2.1 ∨ A (line i).2.2) :
    ∀ (t : Tree) (dead : ℕ), (∀ w, dead.testBit w = true → ¬A w) → ok dead t = true → False
  | .o, dead, _, h => by simp [ok] at h
  | .s i, dead, hd, h => by
    simp only [ok, Bool.and_eq_true] at h
    rcases hit i (by simpa [Nat.blt_eq] using h.1.1.1) with a | a | a
    exacts [hd _ h.1.1.2 a, hd _ h.1.2 a, hd _ h.2 a]
  | .n i a b c, dead, hd, h => by
    simp only [ok, Bool.and_eq_true, Bool.or_eq_true] at h
    have step : ∀ v, A v → ∀ w, (dead ||| mask v).testBit w = true → ¬A w := fun v hv w hw aw => by
      rw [Nat.testBit_or, ind v w hv aw, Bool.or_false] at hw; exact hd w hw aw
    rcases hit i (by simpa [Nat.blt_eq] using h.1.1.1) with q | q | q
    · exact h.1.1.2.elim (fun k => hd _ k q) (ok_sound ind hit a _ (step _ q))
    · exact h.1.2.elim (fun k => hd _ k q) (ok_sound ind hit b _ (step _ q))
    · exact h.2.elim (fun k => hd _ k q) (ok_sound ind hit c _ (step _ q))

/-- The collinearity graph of the hexagon. -/
def hex : SimpleGraph (Fin 63) where
  Adj v w := (mask v).testBit w = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

lemma hex_adj {v w : Fin 63} : hex.Adj v w ↔ (mask v).testBit w = true := Iff.rfl

def nb (v : ℕ) : List ℕ := nbs.getD v []

lemma nb_eq : ∀ v w : Fin 63, (mask v).testBit w = true → (nb v).elem w.1 = true := by decide +kernel

lemma mem_nb {v w : Fin 63} (h : hex.Adj v w) : w.1 ∈ nb v := by have := nb_eq v w h; simpa using this

/-- Two neighbours of `c` have no common neighbour but `c`. -/
def four (c : ℕ) : Bool := (nb c).all fun a => (nb c).all fun b => a.beq b || Nat.beq (mask a &&& mask b ||| 2 ^ c) (2 ^ c)

/-- On a path `e, a, b, c` the ends have no common neighbour but `a` and `b`. -/
def five (a : ℕ) : Bool := (nb a).all fun b => (nb a).all fun e => b.beq e || (nb b).all fun c => c.beq a || c.beq e || Nat.beq (mask c &&& mask e ||| (2 ^ a ||| 2 ^ b)) (2 ^ a ||| 2 ^ b)

lemma table4 : ∀ c : Fin 63, four c = true := by decide +kernel
lemma table5 : ∀ c : Fin 63, five c = true := by decide +kernel

lemma hex_line : ∀ i : Fin 63, ∃ a b c : Fin 63, line i = (a.1, b.1, c.1) ∧ (mask a).testBit b = true ∧ (mask a).testBit c = true ∧ (mask b).testBit c = true := by
  have : ∀ i : Fin 63, (line i).1 < 63 ∧ (line i).2.1 < 63 ∧ (line i).2.2 < 63 ∧ (mask (line i).1).testBit (line i).2.1 = true ∧ (mask (line i).1).testBit (line i).2.2 = true ∧
    (mask (line i).2.1).testBit (line i).2.2 = true := by decide +kernel
  intro i
  obtain ⟨h1, h2, h3, h⟩ := this i
  exact ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, rfl, h⟩

open Classical

lemma hex_noFour : NoFourCycle hex := by
  intro a b ab c d h1 h2 h3 h4
  have := table4 c
  simp only [four, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq] at this
  have := (this a (mem_nb h1.symm) b (mem_nb h2.symm)).resolve_left fun e => ab (Fin.ext e)
  have t : (mask a &&& mask b ||| 2 ^ c.1).testBit d = true := by
    rw [Nat.testBit_or, Nat.testBit_and, hex_adj.1 h3, hex_adj.1 h4]; rfl
  rw [this, Nat.testBit_two_pow] at t
  exact Fin.ext (by simpa using t)

lemma hex_noFive (c : Fin 5 → Fin 63) : ¬Ring hex c := by
  intro h
  have n : ∀ i j, i ≠ j → (c i).1 ≠ (c j).1 := fun i j e q => e (h.inj (Fin.ext q))
  have := table5 (c 0)
  simp only [five, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq] at this
  have a0 : hex.Adj (c 0) (c 1) := h.adj 0
  have a1 : hex.Adj (c 1) (c 2) := h.adj 1
  have a2 : hex.Adj (c 2) (c 3) := h.adj 2
  have a3 : hex.Adj (c 4) (c 3) := (h.adj 3).symm
  have a4 : hex.Adj (c 0) (c 4) := (h.adj 4).symm
  have := (((this _ (mem_nb a0) _ (mem_nb a4)).resolve_left (n _ _ (by decide))) _ (mem_nb a1)).resolve_left fun e => e.elim (n _ _ (by decide)) (n _ _ (by decide))
  have t : (mask (c 2) &&& mask (c 4) ||| (2 ^ (c 0).1 ||| 2 ^ (c 1).1)).testBit (c 3) = true := by
    rw [Nat.testBit_or, Nat.testBit_and, hex_adj.1 a2, hex_adj.1 a3]; rfl
  rw [this, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow] at t
  simp only [Bool.or_eq_true, decide_eq_true_eq] at t
  exact t.elim (n _ _ (by decide)) (n _ _ (by decide))

lemma hex_unc : GraphUncolourable hex (bases hex) := by
  intro A hA
  by_contra hn
  push Not at hn
  refine ok_sound (A := fun v => ∃ h : v < 63, (⟨v, h⟩ : Fin 63) ∈ A) ?_ ?_ tree 0 (by simp) (by decide +kernel)
  · rintro v w ⟨hv, a⟩ ⟨hw, b⟩
    have := hA _ a _ b
    rw [hex_adj] at this; simpa using this
  · intro i hi
    obtain ⟨a, b, c, e, h1, h2, h3⟩ := hex_line ⟨i, hi⟩
    obtain ⟨v, hv, vA⟩ := hn _ (base_of (hex_adj.2 h1) (hex_adj.2 h2) (hex_adj.2 h3))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    simp only at e
    rw [e]
    rcases hv with rfl | rfl | rfl
    exacts [.inl ⟨v.2, vA⟩, .inr (.inl ⟨v.2, vA⟩), .inr (.inr ⟨v.2, vA⟩)]

/-- **All hypotheses of `second_sphere_graph` can be met together**, except the bounds on `D`. -/
theorem met : NoFourCycle hex ∧ (∀ c, ¬Ring hex c) ∧ GraphUncolourable hex (bases hex) ∧ ∀ v, ∃ t ∈ bases hex, v ∈ t := by
  refine ⟨hex_noFour, hex_noFive, hex_unc, fun v => ?_⟩
  have : ∀ v : Fin 63, ∃ i : Fin 63, v.1 = (line i).1 ∨ v.1 = (line i).2.1 ∨ v.1 = (line i).2.2 := by decide +kernel
  obtain ⟨i, hi⟩ := this v
  obtain ⟨a, b, c, e, h1, h2, h3⟩ := hex_line i
  refine ⟨_, base_of (hex_adj.2 h1) (hex_adj.2 h2) (hex_adj.2 h3), ?_⟩
  rw [e] at hi
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  exact hi

/-- **"No colouring" is needed**: one triangle has no four-cycle, no pentagon, every vertex in a triangle, and `D = W = 0` at every vertex. -/
theorem uncolourable_needed : NoFourCycle (⊤ : SimpleGraph (Fin 3)) ∧ (∀ c, ¬Ring (⊤ : SimpleGraph (Fin 3)) c) ∧
    ∀ v, (unt (⊤ : SimpleGraph (Fin 3)) v).card = 0 ∧ W (⊤ : SimpleGraph (Fin 3)) v = 0 := by
  obtain ⟨h1, h2, -, -⟩ := TwoHoles.Examples.uncolourable_needed
  have hb : ∀ v, ∀ t ∈ bases (⊤ : SimpleGraph (Fin 3)), v ∈ t := fun v t ht => by
    rw [(Finset.card_eq_iff_eq_univ t).1 (mem_bases.1 ht).card_eq]; simp
  have hsec : ∀ v u : Fin 3, u ∉ second (⊤ : SimpleGraph (Fin 3)) v := fun v u h => (mem_second.1 h).2.1 (mem_second.1 h).1.symm
  refine ⟨h1, h2, fun v => ⟨?_, ?_⟩⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun t ht => ((mem_unt.1 ht).2 v (hb v t (mem_unt.1 ht).1)).1 rfl
  · rw [W_private fun u hu => absurd hu (hsec v u)]
    exact TwoHoles.Examples.far_zero (hb v)

end SecondSphere.Examples
