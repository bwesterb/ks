import ThreeZeros.Statement

/-! # The tests for 056bt, sections 3 and 4 -/

namespace ThreeZeros
open ThreeCentres.Check

/-! ### Section 3: at most 13 rays, all bases in the list -/

def small (L : Sys) : Bool := Nat.ble L.n 13

/-- Three different labels, the largest first. -/
def trip (n : ℕ) : List (List ℕ) := (List.range n).flatMap fun i => (List.range i).flatMap fun j => (List.range j).map fun k => [i, j, k]

/-- Two of the marks are in one base. -/
def clash (L : Sys) (m : List ℕ) : Bool := L.B.any fun b => (pairs m).any fun p => tb b p.1 && tb b p.2

def starAt (L : Sys) (m : List ℕ) : Bool := L.B.all fun b => m.any fun i => tb b i

/-- The task: marks 0, all right angles allowed that make no new base. -/
def geoJob (L : Sys) (m : List ℕ) : Job := ⟨L.n, L.B, m, [], true, true, 1000⟩

def Settled (J : Job) : Prop := ∀ y, Fits J y → Sol J y

def marksRun (L : Sys) : List (List ℕ) → List (List ℕ) → Bool
  | [], _ => true
  | m :: r, cs => bif clash L m || starAt L m then marksRun L r cs else
    match cs with
    | [] => false
    | c :: cs' => run shapes (geoJob L m) [] c && marksRun L r cs'

theorem marksRun_sound {L : Sys} : ∀ {ms : List (List ℕ)} {cs : List (List ℕ)}, marksRun L ms cs = true → ∀ m ∈ ms, clash L m = true ∨ starAt L m = true ∨ Settled (geoJob L m)
  | [], _, _, m, hm => by simp at hm
  | m' :: r, cs, h, m, hm => by
    rw [marksRun.eq_def] at h
    simp only at h
    cases hc : (clash L m' || starAt L m')
    · rw [hc, Bool.cond_false] at h
      match cs, h with
      | [], h => simp at h
      | c :: cs', h =>
        simp only [Bool.and_eq_true] at h
        rcases List.mem_cons.1 hm with rfl | hm
        · exact Or.inr (Or.inr (run_sound shapes_bad (by simp) h.1))
        · exact marksRun_sound h.2 m hm
    · rw [hc, Bool.cond_true] at h
      rcases List.mem_cons.1 hm with rfl | hm
      · rcases Bool.or_eq_true_iff.1 hc with h | h
        exacts [Or.inl h, Or.inr (Or.inl h)]
      · exact marksRun_sound h m hm

/-- All systems of the list pass. -/
def Clear (S : List Sys) : Prop := ∀ L ∈ S, ∀ m ∈ trip L.n, clash L m = true ∨ starAt L m = true ∨ Settled (geoJob L m)

theorem Clear.nil : Clear [] := by intro L hL; simp at hL

theorem Clear.cons {L : Sys} {S : List Sys} {cs : List (List ℕ)} (h : marksRun L (trip L.n) cs = true) (hS : Clear S) : Clear (L :: S) := by
  intro K hK
  rcases List.mem_cons.1 hK with rfl | hK
  exacts [marksRun_sound h, hS K hK]

/-- The markings of a list, in parts. -/
def Marked (L : Sys) (ms : List (List ℕ)) : Prop := ∀ m ∈ ms, clash L m = true ∨ starAt L m = true ∨ Settled (geoJob L m)

theorem Marked.part {L : Sys} {ms : List (List ℕ)} (a b : ℕ) {cs : List (List ℕ)} (h : marksRun L ((ms.drop a).take b) cs = true) (hr : Marked L (ms.drop (a + b))) :
    Marked L (ms.drop a) := by
  intro m hm
  rw [← List.take_append_drop b (ms.drop a), List.mem_append, List.drop_drop] at hm
  exact hm.elim (marksRun_sound h m) (hr m)

theorem Marked.last {L : Sys} {ms : List (List ℕ)} (a : ℕ) (h : ms.length ≤ a) : Marked L (ms.drop a) := by
  intro m hm; rw [List.drop_eq_nil_of_le h] at hm; simp at hm

theorem Clear.cons' {L : Sys} {S : List Sys} (h : Marked L ((trip L.n).drop 0)) (hS : Clear S) : Clear (L :: S) := by
  intro K hK
  rcases List.mem_cons.1 hK with rfl | hK
  exacts [h, hS K hK]

/-! ### Section 4: five bases on 14 or 15 rays, any list; the labels 0, 1, 2 are the terminals -/

def covers (L : Sys) (i : ℕ) : Bool := L.B.any fun b => tb b i

/-- At most 15 rays, at most one repetition so far, and at most one terminal in a base. -/
def five (L : Sys) : Bool :=
  Nat.ble L.n 15 && Nat.ble (3 * L.B.length) ((List.range L.n).countP (covers L) + 1) && L.B.all fun b => Nat.ble (b % 8) 2 || Nat.beq (b % 8) 4

/-- Some terminal is in no base, or every base contains a terminal. -/
def easy (L : Sys) : Bool := !(List.range 3).all (covers L) || L.B.all fun b => !Nat.beq (b % 8) 0

/-- The task: the terminals of `tg` are 1, the others 0; at most `u` extra pairs with (`flag`) or without (`!flag`) a terminal. -/
def fiveJob (L : Sys) (tg : List ℕ) (flag : Bool) (u : ℕ) : Job := ⟨L.n, L.B, [0, 1, 2], tg, false, flag, u⟩

/-- Every label from 3 on is in at most one base. -/
def lone (L : Sys) : Bool := (List.range L.n).all fun i => Nat.blt i 3 || Nat.ble (L.B.countP fun b => tb b i) 1

/-- What the search gives for a system that is not easy: 000 is possible; or the nonterminals are private, 000 is possible with fewer than
8 (14 rays) or 9 (15 rays) extra pairs off the terminals, and every string with two or three 1s is possible if at most one extra pair contains a terminal. -/
def Result (L : Sys) : Prop :=
  Settled (fiveJob L [] false 1000) ∨
    lone L = true ∧ (L.n = 14 ∧ Settled (fiveJob L [] false 7) ∨ L.n = 15 ∧ Settled (fiveJob L [] false 8)) ∧
      ∀ tg ∈ [[0, 1], [0, 2], [1, 2], [0, 1, 2]], Settled (fiveJob L tg true 1)

theorem strings_sound {L : Sys} {a b c d : List ℕ} (h : (run shapes (fiveJob L [0, 1] true 1) [] a && run shapes (fiveJob L [0, 2] true 1) [] b &&
    run shapes (fiveJob L [1, 2] true 1) [] c && run shapes (fiveJob L [0, 1, 2] true 1) [] d) = true) :
    ∀ tg ∈ [[0, 1], [0, 2], [1, 2], [0, 1, 2]], Settled (fiveJob L tg true 1) := by
  simp only [Bool.and_eq_true] at h
  intro tg ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  exacts [run_sound shapes_bad (by simp) h.1.1.1, run_sound shapes_bad (by simp) h.1.1.2, run_sound shapes_bad (by simp) h.1.2, run_sound shapes_bad (by simp) h.2]

/-! ### Four terminals, one in each of four bases -/

def onefour (L : Sys) : Bool :=
  L.B.all (fun b => Nat.beq (b % 16) 1 || Nat.beq (b % 16) 2 || Nat.beq (b % 16) 4 || Nat.beq (b % 16) 8)

def fourJob (L : Sys) : Job := ⟨L.n, L.B, [0, 1, 2, 3], [], false, false, 1000⟩

def fourRuns : List Sys → List (List ℕ) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | L :: r, c :: cs => (!(List.range 4).all (covers L) || run shapes (fourJob L) [] c) && fourRuns r cs

theorem fourRuns_sound : ∀ {S : List Sys} {cs : List (List ℕ)}, fourRuns S cs = true → ∀ L ∈ S, (List.range 4).all (covers L) = true → Settled (fourJob L)
  | [], _, _, L, hL, _ => by simp at hL
  | _ :: _, [], h, _, _, _ => by simp [fourRuns] at h
  | L' :: r, c :: cs, h, L, hL, h1 => by
    simp only [fourRuns, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases List.mem_cons.1 hL with rfl | hL
    · exact run_sound shapes_bad (by simp) (h.1.resolve_left (by rw [h1]; decide))
    · exact fourRuns_sound h.2 L hL h1

end ThreeZeros
