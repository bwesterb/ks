import EvenPatterns.Main
import EvenBases.Dodecahedron

/-!
# Controls

`example_family`: the 20 bases of the dodecahedron are of the kind `TwiceFamily 20`, so the hypothesis `Lists` says something; `not_lists_nil`: it is false for empty lists.
`never_all`: the checker cannot refute all graphs that `Lists` needs, whatever the certificates: some graph for thirty rays has a placement.  `rejects`: a certificate that is wrong does not pass.
-/

open TriangleRules Finset
open SevenAndThree (RealRays)
open EvenBases (mult used EvenFamily)
open ListedSigns (frameGraph Found AllRefuted)

namespace EvenPatterns

theorem example_real : ∃ (x : Fin 30 → E) (T : Finset (Finset (Fin 30))), RealRays x ∧ EvenFamily x T ∧ TwiceFamily 20 T := by
  obtain ⟨x, T, hx, h, c, -, m⟩ := EvenBases.Dodecahedron.exists_twenty
  exact ⟨x, T, hx, h, c ▸ twiceFamily hx h fun v _ => m v⟩

theorem example_family : ∃ T : Finset (Finset (Fin 30)), TwiceFamily 20 T := by obtain ⟨-, T, -, -, h⟩ := example_real; exact ⟨T, h⟩

theorem not_lists_nil : ¬Lists ⟨[], [], [], [], [], []⟩ := fun h => by
  obtain ⟨T, k⟩ := example_family
  rcases h.twenty _ T k with ⟨l, hl, -⟩ | ⟨l, hl, -⟩ <;> exact absurd hl List.not_mem_nil

/-- With complete lists not all graphs for thirty rays are refuted. -/
theorem never_all {L : Six} (h : Lists L) (small : (∀ l ∈ L.l15, ∀ b ∈ l, b < 64 ^ 18) ∧ ∀ l ∈ L.l30, ∀ b ∈ l, b < 64 ^ 73) (r15 : AllRefuted 15 18 L.l15) : ¬AllRefuted 30 73 L.l30 := fun r => by
  obtain ⟨x, T, hx, e, k⟩ := example_real
  rcases h.twenty _ T k with F | F
  · exact ListedSigns.found_refutes (by norm_num) small.2 r hx (ListedSigns.frame_le e) F
  · exact ListedSigns.found_refutes (by norm_num) small.1 r15 hx (ListedSigns.frame_le e) F

/-- Wrong certificates for a graph with 27 vertices (the pattern) fail. -/
theorem rejects : check 27 (6 * 59) 0x3c9422408440088820210118400084420080202041000403010400060000006200001c000c000000c20000138 (.parity 0) = false ∧
    check 27 (6 * 59) 0x3c9422408440088820210118400084420080202041000403010400060000006200001c000c000000c20000138 (.tree .stop) = false ∧
    check 27 (6 * 59) 0x3c9422408440088820210118400084420080202041000403010400060000006200001c000c000000c20000138 (.tree (.clause 0 0 .stop .stop .stop)) = false := by decide +kernel

end EvenPatterns
