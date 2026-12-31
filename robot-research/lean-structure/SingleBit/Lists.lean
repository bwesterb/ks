import SingleBit.Tab_s25C0
import SingleBit.Tab_s25P0
import SingleBit.Tab_s25P1
import SingleBit.Tab_s25S0
import SingleBit.Tab_s25S1
import SingleBit.Tab_s25T0
import SingleBit.Tab_s26C0
import SingleBit.Tab_s26C1
import SingleBit.Tab_s26C2
import SingleBit.Tab_s26C3
import SingleBit.Tab_s26C4
import SingleBit.Tab_s26C5
import SingleBit.Tab_s26C6
import SingleBit.Tab_s26C7
import SingleBit.Tab_s26C8
import SingleBit.Tab_s26C9
import SingleBit.Tab_s26C10
import SingleBit.Tab_s26C11
import SingleBit.Tab_s26C12
import SingleBit.Tab_s26C13
import SingleBit.Tab_s26C14
import SingleBit.Tab_s26C15
import SingleBit.Tab_s26C16
import SingleBit.Tab_s26C17
import SingleBit.Tab_s26C18
import SingleBit.Tab_s26C19
import SingleBit.Tab_s26C20
import SingleBit.Tab_s26C21
import SingleBit.Tab_s26C22
import SingleBit.Tab_s26C23
import SingleBit.Tab_s26C24
import SingleBit.Tab_s26C25
import SingleBit.Tab_s26C26
import SingleBit.Tab_s26C27
import SingleBit.Tab_s26P0
import SingleBit.Tab_s26S0
import SingleBit.Tab_s26S1
import SingleBit.Tab_s26S2
import SingleBit.Tab_s26T0
import SingleBit.Tab_s26T1
import SingleBit.Tab_s26T2
import SingleBit.Tab_s26T3
import SingleBit.Tab_s26T4
import SingleBit.Tab_s26T5
import SingleBit.Tab_s26T6
import SingleBit.Tab_s26T7
import SingleBit.Tab_s26T8
import SingleBit.Tab_s26T9
import SingleBit.Statement
import ListedSigns.Main

/-!
# The hypothesis about the search of 057zzba

READ THIS.  `SingleSearch` is what is assumed of section 2: (a) for the numbers in `noGraph` there is no family; (b) the 689 graphs with 25 and the 972 with 26 vertices are all; (c) the families with 28, 29, 30 rays
(466,202 graphs) are not realised.  (a), (b) are about finite sets only.  That none of the 1,661 graphs in (b) fits in space, the three of section 3 among them, is proved here in the kernel: `no25`, `no26`.
-/

open TriangleRules
open SevenAndThree (RealRays)
open ListedSigns (frameGraph Found Part)
open ParityBlocks (Bases)

namespace SingleBit

def single25 : List (List ℕ) := [s25C0, s25P0, s25P1, s25S0, s25S1, s25T0]

def single26 : List (List ℕ) := [s26C0, s26C1, s26C2, s26C3, s26C4, s26C5, s26C6, s26C7, s26C8, s26C9, s26C10, s26C11, s26C12, s26C13, s26C14, s26C15, s26C16, s26C17, s26C18, s26C19, s26C20, s26C21, s26C22, s26C23, s26C24, s26C25, s26C26, s26C27, s26P0, s26S0, s26S1, s26S2, s26T0, s26T1, s26T2, s26T3, s26T4, s26T5, s26T6, s26T7, s26T8, s26T9]

structure SingleSearch : Prop where
  none : ∀ p ∈ noGraph, ∀ (V : Type) [DecidableEq V] (T : Finset (Finset V)), ¬LoneRow p T
  list25 : ∀ (V : Type) [DecidableEq V] (T : Finset (Finset V)), LoneRow (17, 3, 0, 25) T → Found 25 50 single25 (frameGraph T)
  list26 : ∀ (V : Type) [DecidableEq V] (T : Finset (Finset V)), LoneRow (17, 1, 0, 26) T → Found 26 55 single26 (frameGraph T)
  tested : ∀ p ∈ listed, 28 ≤ p.2.2.2 → ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)), RealRays x → Bases x T → ¬LoneRow p T

theorem no25 : ∀ l ∈ single25, Part 25 50 l := by
  simp only [single25, List.forall_mem_cons]
  exact ⟨s25C0_no, s25P0_no, s25P1_no, s25S0_no, s25S1_no, s25T0_no, fun _ h => absurd h List.not_mem_nil⟩

theorem no26 : ∀ l ∈ single26, Part 26 55 l := by
  simp only [single26, List.forall_mem_cons]
  exact ⟨s26C0_no, s26C1_no, s26C2_no, s26C3_no, s26C4_no, s26C5_no, s26C6_no, s26C7_no, s26C8_no, s26C9_no, s26C10_no, s26C11_no, s26C12_no, s26C13_no, s26C14_no, s26C15_no, s26C16_no, s26C17_no, s26C18_no, s26C19_no, s26C20_no, s26C21_no, s26C22_no, s26C23_no, s26C24_no, s26C25_no, s26C26_no, s26C27_no, s26P0_no, s26S0_no, s26S1_no, s26S2_no, s26T0_no, s26T1_no, s26T2_no, s26T3_no, s26T4_no, s26T5_no, s26T6_no, s26T7_no, s26T8_no, s26T9_no, fun _ h => absurd h List.not_mem_nil⟩

/-- The three graphs of section 3 (digits of their graph6 strings). -/
def three : List ℕ := [0x2b22882700281082004101200820004000c020400028008400009002c00004060480400040c40201280, 0x2b228827002210820041022010202200404002800108000500003000240012040022140300100002520, 0x2b22882700201082004102401020220040400a0004180220000a40002080400801000c0044140002c80]
theorem three_mem : ∀ b ∈ three, ∃ l ∈ single26, b ∈ l := by decide +kernel

/-- The numbers of graphs. -/
theorem counts : (single25.map List.length).sum = 689 ∧ (single26.map List.length).sum = 972 := by decide +kernel

theorem SingleSearch.real (S : SingleSearch) {p : ℕ × ℕ × ℕ × ℕ} (hp : p ∈ listed) {V : Type} [DecidableEq V] {x : V → E} {T : Finset (Finset V)} (hx : RealRays x) (h : Bases x T) : ¬LoneRow p T := fun l => by
  by_cases k : 28 ≤ p.2.2.2
  · exact S.tested p hp k V x T hx h l
  · simp only [listed, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ListedSigns.found_refutes (by norm_num) (fun l hl => (no25 l hl).small) (fun l hl => (no25 l hl).no) hx (ParityBlocks.frame_le h) (S.list25 V T l)
    · exact ListedSigns.found_refutes (by norm_num) (fun l hl => (no26 l hl).small) (fun l hl => (no26 l hl).no) hx (ParityBlocks.frame_le h) (S.list26 V T l)
    all_goals exact absurd (by norm_num) k

end SingleBit
