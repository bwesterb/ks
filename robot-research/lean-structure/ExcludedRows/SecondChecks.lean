import ExcludedRows.Line

/-!
# The finite checks for line 2
-/

namespace ExcludedRows

open Classical TriangleRules SinksCandidates BlockedCandidates TwentyFiveExtra
open NoFourfold (Covered Shared through)
open FlatBudget
open ReflectedRepairs (surplus ex)
open ElevenThrough28 (deg dec gr lv6 lv7)

set_option maxRecDepth 100000

/-- The graph of line 2 of `flat12.txt`: the pairs of bases with a common ray, as `11 i + j`. -/
def line2 : List ℕ := [50, 61, 63, 75, 87, 98, 109]
/-- The rays `x₀, …, x₄` of the ring, then the leaves; and their places in the list. -/
def xs2 : List ℕ := [61, 75, 109, 98, 63, 50, 87]
def ps2 : List ℕ := [1, 3, 6, 5, 2, 0, 4]
/-- The chains: the ray before, the ray of the ring, the leaf. -/
def cs2 : Chs := [(63, 61, 50), (109, 75, 50), (75, 109, 87), (63, 98, 87)]
def ch2 : List (ℕ × ℕ) := [(4, 0), (2, 1), (1, 2), (4, 3)]

/-- The rows of line 2 that are not worse than another one. -/
def rs2 : List Rw := [
  ⟨264584, 346272, [(180000, 0), (180000, 0), (180000, 0), (180000, 0), (0, 0)], false⟩,
  ⟨333012, 597548, [(180000, 0), (180000, 0), (180000, 0), (180000, 0), (120000, 10986)], false⟩,
  ⟨76683, 426829, [(180000, 0), (180000, 0), (180000, 0), (180000, 0), (0, 0)], false⟩,
  ⟨145111, 678105, [(180000, 0), (180000, 0), (180000, 0), (180000, 0), (120000, 10986)], false⟩,
  ⟨117309, 1173326, [(180000, 0), (180000, 0), (180000, 0), (180000, 0), (120000, 10986)], false⟩,
  ⟨48881, 922050, [(180000, 0), (180000, 0), (180000, 0), (180000, 0), (0, 0)], false⟩]

/-- `S`, `S'`, `q` for `P` private rays with `m = 1`. -/
def os2 : ℕ → List (ℕ × ℕ × List ℕ)
  | 0 => [(0, 0, [0, 0, 0, 0, 0, 0, 0])]
  | 1 => [(187901, 228887, [0, 1, 1, 0, 0, 0, 0]), (144353, 185339, [0, 0, 0, 1, 1, 0, 0]), (187901, 155626, [0, 0, 0, 0, 0, 0, 1]), (144353, 185339, [1, 0, 0, 0, 1, 0, 0]), (187901, 155626, [0, 0, 0, 0, 0, 1, 0]), (187901, 120221, [0, 0, 0, 0, 0, 0, 0])]
  | _ => [(332254, 414226, [0, 1, 1, 1, 1, 0, 0]), (375802, 384513, [0, 1, 1, 0, 0, 0, 1]), (332254, 340965, [0, 0, 0, 1, 1, 0, 1]), (215703, 279084, [0, 0, 0, 0, 0, 0, 1]), (332254, 414226, [1, 1, 1, 0, 1, 0, 0]), (288706, 370678, [1, 0, 0, 1, 2, 0, 0]), (332254, 340965, [1, 0, 0, 0, 1, 0, 1]), (375802, 384513, [0, 1, 1, 0, 0, 1, 0]), (332254, 340965, [0, 0, 0, 1, 1, 1, 0]), (375802, 311252, [0, 0, 0, 0, 0, 1, 1]), (332254, 340965, [1, 0, 0, 0, 1, 1, 0]), (215703, 279084, [0, 0, 0, 0, 0, 1, 0]), (375802, 349108, [0, 1, 1, 0, 0, 0, 0]), (332254, 305560, [0, 0, 0, 1, 1, 0, 0]), (375802, 275847, [0, 0, 0, 0, 0, 0, 1]), (332254, 305560, [1, 0, 0, 0, 1, 0, 0]), (375802, 275847, [0, 0, 0, 0, 0, 1, 0]), (375802, 240442, [0, 0, 0, 0, 0, 0, 0]), (215703, 216050, [0, 0, 0, 0, 0, 0, 0])]

theorem line2_eq : dec 7 (gr lv7 9) = line2 := by decide +kernel

theorem line2_checks : line2.length = 7 ∧ line2.Perm xs2 ∧ (∀ i < 7, line2.getD (ps2.getD i 0) 0 = xs2.getD i 0 ∧ ps2.getD i 0 < 7) ∧ evens line2 ≤ 1 ∧
    (∀ s ∈ line2.sublists.filter fun s => s.length % 2 == 1 && (List.range 11).all fun i => deg s i % 2 == 0, s.length = 5) := by decide +kernel

theorem line2_checks' : (∀ c ∈ cs2 ++ [], leafy line2 c = true) ∧ ((cs2 ++ []).map fun c : ℕ × ℕ × ℕ => (c.1, c.2.1)).Nodup ∧ ringOK line2 xs2 = true := by decide +kernel

theorem os2_ok : ∀ P < 3, ∀ ks ∈ spl (capK line2) P, sums line2 xs2 ks ∈ os2 P := by decide +kernel
theorem rows2_ok : ∀ P < 3, rowOk line2 ps2 rs2 (P + 4) 0 (fun _ _ => false) (os2 P) = true := by decide +kernel
theorem run2_0 : ∀ r ∈ (rs2.drop 0).take 2, run ch2 r 9 0 0 0 = true := by decide +kernel
theorem run2_1 : ∀ r ∈ (rs2.drop 2).take 2, run ch2 r 9 0 0 0 = true := by decide +kernel
theorem run2_2 : ∀ r ∈ (rs2.drop 4).take 2, run ch2 r 9 0 0 0 = true := by decide +kernel

theorem run2 : ∀ r ∈ rs2, run ch2 r 9 0 0 0 = true := fun r hr => by
  have : r ∈ (rs2.drop 0).take 2 ++ ((rs2.drop 2).take 2 ++ (rs2.drop 4).take 2) := hr
  rcases List.mem_append.1 this with h | h
  · exact run2_0 r h
  rcases List.mem_append.1 h with h | h
  exacts [run2_1 r h, run2_2 r h]

end ExcludedRows
