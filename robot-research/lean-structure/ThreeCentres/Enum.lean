import ThreeCentres.Systems
import ThreeCentres.Shapes

/-! # The tests for three stars -/

namespace ThreeCentres.Check

/-- At most 15 rays, and every base contains exactly one of the labels 0, 1, 2 (the centres). -/
def starry (L : Sys) : Bool :=
  Nat.ble L.n 15 && L.B.all fun b => Nat.beq (b % 8) 1 || Nat.beq (b % 8) 2 || Nat.beq (b % 8) 4

/-- Some centre lies in at most one base. -/
def lonely (L : Sys) : Bool := (List.range 3).any fun i => Nat.ble (L.B.countP fun b => b.testBit i) 1

/-- The task for a system of stars: on 15 rays at most `u` extra pairs are allowed, on fewer rays any number. -/
def starJob (u : ℕ) (L : Sys) : Job := ⟨L.n, L.B, [0, 1, 2], [], false, false, bif Nat.beq L.n 15 then u else 1000⟩

def starRuns (u : ℕ) : List Sys → List (List ℕ) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | L :: r, c :: cs => (lonely L || run shapes (starJob u L) [] c) && starRuns u r cs

theorem starRuns_sound {u : ℕ} : ∀ {S : List Sys} {cs : List (List ℕ)}, starRuns u S cs = true → ∀ L ∈ S, lonely L = true ∨ ∀ y, Fits (starJob u L) y → Sol (starJob u L) y
  | [], _, _, L, hL => by simp at hL
  | _ :: _, [], h, _, _ => by simp [starRuns] at h
  | L' :: r, c :: cs, h, L, hL => by
    simp only [starRuns, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases List.mem_cons.1 hL with rfl | hL
    · exact h.1.imp_right fun h => run_sound shapes_bad (by simp) h
    · exact starRuns_sound h.2 L hL

/-- On 15 rays two bases have only a centre in common. -/
def apart (S : List Sys) : Bool :=
  S.all fun L => !Nat.beq L.n 15 || (pairs L.B).all fun p => Nat.blt (Nat.land p.1 p.2) 8

end ThreeCentres.Check
