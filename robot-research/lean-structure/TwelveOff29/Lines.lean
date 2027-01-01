import OrdinaryInteriors.Lists
import RootedFrames.Statement

/-!
# The 53 lines as lists of triples, and the frames (no classical decidability in this file, so that the kernel can compute)

`triples i` is line `i` of `flat12.txt` once more, as a list of triples of numbers (`RootedFrames` needs the order); `triples_line` compares it with `OrdinaryInteriors.line i`.
-/

open OrdinaryInteriors RootedFrames

namespace TwelveOff29

def allTriples : List (List (Fin 29 × Fin 29 × Fin 29)) := [
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 7, 9), (2, 10, 11), (4, 12, 13), (14, 15, 16), (17, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 7, 9), (2, 10, 11), (8, 12, 13), (14, 15, 16), (17, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 7, 9), (2, 10, 11), (10, 12, 13), (14, 15, 16), (17, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 7, 9), (2, 10, 11), (12, 13, 14), (12, 15, 16), (17, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 7, 9), (10, 11, 12), (10, 13, 14), (11, 15, 16), (17, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 7, 9), (10, 11, 12), (10, 13, 14), (15, 16, 17), (15, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 9, 10), (7, 9, 11), (2, 12, 13), (14, 15, 16), (17, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 9, 10), (7, 9, 11), (12, 13, 14), (12, 15, 16), (17, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 9, 10), (2, 11, 12), (11, 13, 14), (7, 15, 16), (17, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 9, 10), (2, 11, 12), (11, 13, 14), (15, 16, 17), (15, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 9, 10), (4, 11, 12), (2, 13, 14), (7, 15, 16), (17, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 9, 10), (4, 11, 12), (2, 13, 14), (13, 15, 16), (17, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 9, 10), (4, 11, 12), (2, 13, 14), (15, 16, 17), (15, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 9, 10), (4, 11, 12), (6, 13, 14), (2, 15, 16), (17, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 9, 10), (4, 11, 12), (6, 13, 14), (7, 15, 16), (17, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 9, 10), (4, 11, 12), (6, 13, 14), (15, 16, 17), (15, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 9, 10), (7, 11, 12), (9, 11, 13), (14, 15, 16), (17, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 9, 10), (7, 11, 12), (2, 13, 14), (9, 15, 16), (17, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 9, 10), (7, 11, 12), (2, 13, 14), (11, 15, 16), (17, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 9, 10), (7, 11, 12), (6, 13, 14), (2, 15, 16), (17, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 9, 10), (7, 11, 12), (6, 13, 14), (8, 15, 16), (17, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 9, 10), (7, 11, 12), (6, 13, 14), (11, 15, 16), (17, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 9, 10), (7, 11, 12), (6, 13, 14), (15, 16, 17), (15, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 9, 10), (7, 11, 12), (9, 13, 14), (11, 15, 16), (17, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 9, 10), (7, 11, 12), (9, 13, 14), (15, 16, 17), (15, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 9, 10), (7, 11, 12), (13, 14, 15), (13, 16, 17), (14, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 9, 10), (11, 12, 13), (11, 14, 15), (2, 16, 17), (7, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 9, 10), (11, 12, 13), (11, 14, 15), (2, 16, 17), (12, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 9, 10), (11, 12, 13), (11, 14, 15), (2, 16, 17), (18, 19, 20), (18, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 9, 10), (11, 12, 13), (11, 14, 15), (12, 16, 17), (14, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 9, 10), (11, 12, 13), (11, 14, 15), (12, 16, 17), (18, 19, 20), (18, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 9, 10), (11, 12, 13), (11, 14, 15), (16, 17, 18), (16, 19, 20), (7, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 9, 10), (11, 12, 13), (11, 14, 15), (16, 17, 18), (16, 19, 20), (21, 22, 23), (21, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (9, 10, 11), (9, 12, 13), (10, 14, 15), (2, 16, 17), (4, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (9, 10, 11), (9, 12, 13), (10, 14, 15), (2, 16, 17), (7, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (9, 10, 11), (9, 12, 13), (10, 14, 15), (2, 16, 17), (11, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (9, 10, 11), (9, 12, 13), (10, 14, 15), (11, 16, 17), (5, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (9, 10, 11), (9, 12, 13), (10, 14, 15), (11, 16, 17), (12, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (9, 10, 11), (9, 12, 13), (10, 14, 15), (11, 16, 17), (18, 19, 20), (18, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (9, 10, 11), (9, 12, 13), (10, 14, 15), (12, 16, 17), (18, 19, 20), (18, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (9, 10, 11), (9, 12, 13), (10, 14, 15), (16, 17, 18), (16, 19, 20), (17, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (9, 10, 11), (9, 12, 13), (14, 15, 16), (14, 17, 18), (2, 19, 20), (4, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (9, 10, 11), (9, 12, 13), (14, 15, 16), (14, 17, 18), (2, 19, 20), (7, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (9, 10, 11), (9, 12, 13), (14, 15, 16), (14, 17, 18), (19, 20, 21), (19, 22, 23), (10, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (9, 10, 11), (9, 12, 13), (14, 15, 16), (14, 17, 18), (19, 20, 21), (19, 22, 23), (24, 25, 26), (24, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (7, 8, 9), (7, 10, 11), (8, 12, 13), (2, 14, 15), (9, 16, 17), (18, 19, 20), (18, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (7, 8, 9), (7, 10, 11), (8, 12, 13), (14, 15, 16), (14, 17, 18), (2, 19, 20), (3, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (7, 8, 9), (7, 10, 11), (8, 12, 13), (14, 15, 16), (14, 17, 18), (2, 19, 20), (15, 21, 22), (23, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (7, 8, 9), (7, 10, 11), (8, 12, 13), (14, 15, 16), (14, 17, 18), (15, 19, 20), (21, 22, 23), (21, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (5, 6, 7), (5, 8, 9), (10, 11, 12), (10, 13, 14), (1, 15, 16), (17, 18, 19), (17, 20, 21), (2, 22, 23), (3, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (5, 6, 7), (5, 8, 9), (10, 11, 12), (10, 13, 14), (1, 15, 16), (17, 18, 19), (17, 20, 21), (2, 22, 23), (6, 24, 25), (26, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (5, 6, 7), (5, 8, 9), (10, 11, 12), (10, 13, 14), (1, 15, 16), (17, 18, 19), (17, 20, 21), (2, 22, 23), (24, 25, 26), (24, 27, 28)],
  [(0, 1, 2), (0, 3, 4), (5, 6, 7), (5, 8, 9), (10, 11, 12), (10, 13, 14), (1, 15, 16), (17, 18, 19), (17, 20, 21), (22, 23, 24), (22, 25, 26), (6, 27, 28)]]

/-- Line `i` of `flat12.txt`, counted from 1. -/
def triples (i : ℕ) : List (Fin 29 × Fin 29 × Fin 29) := allTriples.getD (i - 1) []

/-- **The sixteen lines that are searched**: maximum degree two, except line 45. -/
def searched : List ℕ := [5, 6, 8, 17, 24, 25, 26, 30, 31, 32, 33, 40, 41, 44, 49, 53]

/-- **The frame of each of them**: a base on the ring, or a middle base of the longest path, with its private ray last and, in a path of four, the ray on the side of the longer arm first. -/
def frame (i : ℕ) : Fin 3 → Fin 29 := if i ∈ [24, 26, 32, 40, 41, 44] then ![0, 3, 4] else ![0, 1, 2]

/-- 087e: the lines searched with fifteen interior rays and without extra pairs of ordinary rays; and those with the two additional tests. -/
def tightLines : List ℕ := [40, 44, 49, 53]
def matchingLines : List ℕ := [25, 26, 31, 32]

set_option maxRecDepth 100000

theorem all_line : allTriples.map (fun L => L.map trio) = flat12 := rfl

theorem triples_line (i : ℕ) : (triples i).map trio = line i := by
  unfold triples line
  rw [← all_line, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases allTriples[i - 1]? <;> rfl

/-! ### Tests with Booleans, and what they mean -/

def has (v : Fin 29) (t : Fin 29 × Fin 29 × Fin 29) : Bool := v == t.1 || v == t.2.1 || v == t.2.2
def num (i : ℕ) (v : Fin 29) : ℕ := ((triples i).filter (has v)).length

theorem has_iff (v : Fin 29) (t : Fin 29 × Fin 29 × Fin 29) : has v t = true ↔ v ∈ trio t := by simp [has, trio, or_assoc]

theorem num_eq (i : ℕ) (v : Fin 29) : num i v = count (line i) v := by
  unfold num count
  rw [← triples_line, List.filter_map, List.length_map]
  congr 2
  funext t
  rw [Bool.eq_iff_iff, has_iff]; simp

def nums (i : ℕ) : List ℕ := (List.finRange 29).map (num i)
/-- The triples are different, since each has a ray that the later ones do not have, or the two first rays tell them apart. -/
def apart (L : List (Fin 29 × Fin 29 × Fin 29)) : Bool := match L with
  | [] => true
  | t :: L => (L.all fun u => !(has t.1 u && has t.2.1 u)) && apart L

theorem nodup_of_apart : ∀ L : List (Fin 29 × Fin 29 × Fin 29), apart L = true → (L.map trio).Nodup
  | [], _ => List.nodup_nil
  | t :: L, h => by
    simp only [apart, Bool.and_eq_true, List.all_eq_true] at h
    refine List.nodup_cons.2 ⟨fun hm => ?_, nodup_of_apart L h.2⟩
    obtain ⟨u, hu, e⟩ := List.mem_map.1 hm
    have := h.1 u hu
    rw [(has_iff _ _).2 (by rw [e]; simp [trio]), (has_iff _ _).2 (by rw [e]; simp [trio])] at this
    simp at this

def shapeB (i : ℕ) : Bool := apart (triples i) && (triples i).length == 12 && (List.finRange 29).all fun v => Nat.ble 1 (num i v) && Nat.ble (num i v) 2
def starB (i : ℕ) : Bool := (triples i).any fun t => num i t.1 == 2 && num i t.2.1 == 2 && num i t.2.2 == 2
def frameB (i : ℕ) : Bool := (triples i).contains (frame i 0, frame i 1, frame i 2) && num i (frame i 0) == 2 && num i (frame i 1) == 2 && num i (frame i 2) == 1 &&
  frame i 0 != frame i 1 && frame i 0 != frame i 2 && frame i 1 != frame i 2 && Nat.ble 1 i && Nat.ble i 53

theorem shapes : (List.range' 1 53).all shapeB = true := by decide +kernel
theorem kinds : (List.range' 1 53).all (fun i => searched.contains i || i == 45 || starB i) = true := by decide +kernel
theorem flats : (45 :: searched).all (fun i => !starB i) = true := by decide +kernel
theorem frames : searched.all frameB = true := by decide +kernel

theorem line_shape (i : ℕ) (hi : i ∈ List.range' 1 53) : (line i).Nodup ∧ (line i).length = 12 ∧ ∀ v, 1 ≤ count (line i) v ∧ count (line i) v ≤ 2 := by
  have h := List.all_eq_true.1 shapes i hi
  simp only [shapeB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Nat.ble_eq] at h
  refine ⟨?_, ?_, fun v => ?_⟩
  · rw [← triples_line]; exact nodup_of_apart _ h.1.1
  · rw [← triples_line, List.length_map]; exact h.1.2
  · rw [← num_eq]; exact h.2 v (List.mem_finRange v)

/-- **Every other line but 45 has a base of three ordinary rays.**  (`flats`: the searched ones and 45 have none.) -/
theorem line_kinds (i : ℕ) (hi : i ∈ List.range' 1 53) : i ∈ searched ∨ i = 45 ∨ ∃ t ∈ line i, ∀ v ∈ t, count (line i) v = 2 := by
  have h := List.all_eq_true.1 kinds i hi
  simp only [Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq, starB, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with (h | h) | ⟨t, ht, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨trio t, by rw [← triples_line]; exact List.mem_map_of_mem ht, fun v hv => ?_⟩)
    rw [← num_eq]
    simp only [trio, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [h.1.1, h.1.2, h.2]

theorem frame_shape (i : ℕ) (hi : i ∈ searched) : i ∈ List.range' 1 53 ∧ ({frame i 0, frame i 1, frame i 2} : Finset (Fin 29)) ∈ line i ∧ frame i 0 ≠ frame i 1 ∧ frame i 0 ≠ frame i 2 ∧ frame i 1 ≠ frame i 2 ∧
    count (line i) (frame i 0) = 2 ∧ count (line i) (frame i 1) = 2 ∧ count (line i) (frame i 2) = 1 := by
  have h := List.all_eq_true.1 frames i hi
  simp only [frameB, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq, bne_iff_ne, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨m, c0⟩, c1⟩, c2⟩, n0⟩, n1⟩, n2⟩, l⟩, u⟩ := h
  rw [num_eq] at c0 c1 c2
  exact ⟨by rw [List.mem_range'_1]; omega, by rw [← triples_line]; exact List.mem_map_of_mem (f := trio) m, n0, n1, n2, c0, c1, c2⟩

/-- Six ordinary rays of line 45, no two in a common base. -/
def six45 : Finset (Fin 29) := {1, 3, 9, 14, 19, 24}
def sixL : List (Fin 29) := [1, 3, 9, 14, 19, 24]
theorem six_test : ((sixL.all fun v => num 45 v == 2) && ((triples 45).all fun t => sixL.all fun v => sixL.all fun w => !(has v t && has w t) || v == w)) = true := by decide +kernel
theorem six_mem {v : Fin 29} (h : v ∈ six45) : v ∈ sixL := by simpa [six45, sixL] using h
theorem six_shape : six45.card = 6 ∧ (∀ v ∈ six45, count (line 45) v = 2) ∧ ∀ t ∈ line 45, ∀ v ∈ six45, ∀ w ∈ six45, v ∈ t → w ∈ t → v = w := by
  have h := six_test
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  refine ⟨by decide, fun v hv => by rw [← num_eq]; exact h.1 v (six_mem hv), fun t ht v hv w hw a b => ?_⟩
  rw [← triples_line] at ht
  obtain ⟨t, ht', rfl⟩ := List.mem_map.1 ht
  have := h.2 t ht' v (six_mem hv) w (six_mem hw)
  rw [(has_iff v t).2 a, (has_iff w t).2 b] at this
  simpa using this

end TwelveOff29
