import PentagonCut.TableSound
import PentagonCut.Run3
import PentagonCut.Run4
import PentagonCut.Run5
import PentagonCut.Run6

/-! # The table of 055, section 4, is a theorem -/

namespace PentagonCut

/-- **`TypeTable`, proved** by three runs of a checker in the kernel. -/
theorem typeTable : TypeTable := by
  intro t b b' r r' e e' S P S' P' t0 t1 rel h3 h5 hb hA hB _ _ _ hr dS dP
  have hr' := fun i => (hr i).1
  interval_cases b
  · obtain rfl : b' = 8 := by omega
    exact Tab.eleven_sound hr' dS dP (Tab.check_sound Tab.run3 hA hB t0 t1 rel hr' dS dP)
  · obtain rfl : b' = 7 := by omega
    exact Tab.eleven_sound hr' dS dP (Tab.check_sound Tab.run4 hA hB t0 t1 rel hr' dS dP)
  · obtain rfl : b' = 6 := by omega
    exact Tab.eleven_sound hr' dS dP (Tab.check_sound Tab.run5 hA hB t0 t1 rel hr' dS dP)

/-- Six and six bases (055b, section 2): not both sides have a singleton row. -/
theorem six_six {t : Fin 5 → ℝ} {r r' : Fin 5 → ℕ} {e e' S P S' P' : Fin 5 → Prop} (hA : SideRules t 6 r e S P) (hB : SideRules t 6 r' e' S' P')
    (t0 : ∀ i, 0 < t i) (t1 : ∀ i, t i < 1) (rel : ∀ i, t i = (1 - t (i + 3)) * (1 - t (i + 2))) (hr : ∀ i, 1 ≤ r i + r' i)
    (dS : ∀ i, ¬(S i ∧ S' i)) (dP : ∀ i, ¬(P i ∧ P' i)) : (∀ i, ¬S i) ∨ ∀ i, ¬S' i :=
  Tab.notBoth_sound dS (Tab.check_sound Tab.run6 hA hB t0 t1 rel hr dS dP)

end PentagonCut
