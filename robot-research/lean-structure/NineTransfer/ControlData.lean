import Mathlib.Data.List.Basic

/-!
# A graph that the search of 056be reaches (written by `ctl/control.py`)

The first terminal graph of `active_split` for the parts (5, 7) and two slots.  `ctlSlots`: the slots, a bit for each label.  `ctlPairs`: the partners of
each label in `F`.  `ctlOne`: for each pair of `F` a choice in which it is the only one.  `ctlEight`: for each triple a selection that meets the eight others.
-/

namespace NineTransfer

def ctlSlots : ℕ := 557056
def ctlPairs : List ℕ := [1026, 2097153, 8192, 16384, 1114112, 4325376, 1050624, 8192, 4096, 65536, 262145, 65600, 16640, 132, 4104, 0, 2576, 32, 1024, 0, 80, 2, 32]
def ctlOne : List ℕ := [26627, 25921, 26945, 3346817, 25622, 27009, 25626, 29249, 214038, 3347073, 215425, 214054, 345126, 5252122, 3158593, 3477542, 5574694]
def ctlEight : List ℕ := [25618, 214022, 26881, 3346561, 24897, 149889, 82982, 2110017, 1380390]

end NineTransfer
