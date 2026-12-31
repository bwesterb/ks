import Mathlib.Data.List.Basic

/-!
# A graph that the search of 056bd reaches (written by `ctl/control.py`)

The first terminal graph of `active_split` for the parts (0, 7) and two slots.  `ctlSlots`: the slots, a bit for each label.  `ctlPairs`: the partners of
each label in `F`.  `ctlOne`: for each pair of `F` a choice in which it is the only one.  `ctlEight`: for each triple a selection that meets the eight others.
-/

namespace ActiveProblem

def ctlSlots : ℕ := 278528
def ctlPairs : List ℕ := [4, 32768, 65537, 4096, 524288, 524288, 1048576, 131072, 8192, 32768, 524288, 2097152, 8200, 4352, 0, 514, 4, 128, 0, 1072, 64, 2048]
def ctlOne : List ℕ := [172069, 1576974, 107809, 13857, 172046, 108065, 106668, 172204, 1576982, 1579297, 2626881, 1579329, 2627905]
def ctlEight : List ℕ := [1576966, 1579265, 172076, 107553, 2625857, 75297, 41132, 1053985, 530753]

end ActiveProblem
