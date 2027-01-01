import EvenPatterns.Sound
import ListedSigns.Tables

/-!
# Glue for the tables made by `tables.py`
-/

namespace EvenPatterns

open PathSigns
export ListedSigns (Part)

theorem part_check {n m : ℕ} (hn : 0 < n) (h62 : n ≤ 62) {l : List ℕ} {cs : List Cert} (small : (l.all fun b => Nat.blt b (64 ^ m)) = true)
    (h : checkAll n (6 * m) l cs = true) : Part n m l := ⟨ListedSigns.all_small small, checkAll_sound hn h62 l cs h (ListedSigns.all_small small)⟩

end EvenPatterns
