import Mathlib.Data.List.Basic

/-!
# A graph that the search of 056bf reaches (written by `ctl/control.py`)

The first terminal graph of `active_split` for the parts (3, 10) and four slots.  `ctlSlots`: the slots, a bit for each label.  `ctlY`: the slot of `Y`.
`ctlPairs`: the partners of each label in `F`.  `ctlOne`: for each pair of `F` a choice in which it is the only one.  `ctlEight`: for each triple a selection
that meets the eight others.
-/

namespace FourPairContexts

def ctlSlots : ℕ := 149568
def ctlY : ℕ := 6
def ctlPairs : List ℕ := [36864, 1310720, 0, 524288, 524288, 2097152, 0, 65536, 4194304, 8192, 65536, 0, 1, 512, 0, 1, 1152, 0, 2, 24, 2, 32, 256]
def ctlOne : List ℕ := [1380869, 1384965, 1352709, 1384585, 1385477, 2396186, 4755498, 2659090, 1610530, 2659106, 4756258]
def ctlEight : List ℕ := [2659074, 1348116, 1384457, 4756002, 1384453, 1376773, 1319941, 2134042, 561954]

end FourPairContexts
