import SevenApart.SixA
import SevenApart.SixB

/-! # The search with six forced rays: no certificate is needed (027e: "Lists 0" for `k = 6`) -/

namespace SevenApart

theorem searchSix : SearchSix := by
  have all : ∀ i < 56, part i = true := by
    intro i hi
    interval_cases i
    · exact part0
    · exact part1
    · exact part2
    · exact part3
    · exact part4
    · exact part5
    · exact part6
    · exact part7
    · exact part8
    · exact part9
    · exact part10
    · exact part11
    · exact part12
    · exact part13
    · exact part14
    · exact part15
    · exact part16
    · exact part17
    · exact part18
    · exact part19
    · exact part20
    · exact part21
    · exact part22
    · exact part23
    · exact part24
    · exact part25
    · exact part26
    · exact part27
    · exact part28
    · exact part29
    · exact part30
    · exact part31
    · exact part32
    · exact part33
    · exact part34
    · exact part35
    · exact part36
    · exact part37
    · exact part38
    · exact part39
    · exact part40
    · exact part41
    · exact part42
    · exact part43
    · exact part44
    · exact part45
    · exact part46
    · exact part47
    · exact part48
    · exact part49
    · exact part50
    · exact part51
    · exact part52
    · exact part53
    · exact part54
    · exact part55
  refine go_level 4 2 fun st hst => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hst
  have := all i (level_length ▸ hi)
  unfold part at this
  rwa [List.getD_eq_getElem _ _ hi] at this

end SevenApart
