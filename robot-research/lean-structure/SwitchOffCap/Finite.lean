import SwitchOffCap.Core
import SwitchOffCap.Runs
import SwitchOffCap.RunsRef

/-! # The bound for a part that cannot be coloured (065, section 2, (1)) -/

open TriangleRules Exchange Cutting

namespace SwitchOffCap

theorem lists1 : Lists 1 1 L1 := Lists.next (n := 0) (N := 1) (L := L0) (by norm_num) (lists_zero (by norm_num)) lvl0
theorem lists2 : Lists 2 2 L2 := lists1.next (by norm_num) lvl1
theorem lists3 : Lists 3 4 L3 := lists2.next (by norm_num) lvl2
theorem lists4 : Lists 4 8 L4 := lists3.next (by norm_num) lvl3
theorem lists5 : Lists 5 18 L5 := lists4.next (by norm_num) lvl4
theorem lists6 : Lists 6 44 L6 := lists5.next (by norm_num) lvl5
theorem lists7 : Lists 7 117 L7 := lists6.next (by norm_num) lvl6
theorem lists8 : Lists 8 351 L8 := lists7.next (by norm_num) lvl7
/-- Every graph without a four-cycle on nine vertices is, up to renaming, one of the 1230 in the list. -/
theorem lists9 : Lists 9 1230 L9 := lists8.next (by norm_num) lvl8

variable {V : Type} {x : V → E} {A : Set V}

/-- **(1) of 065**: a part `W` that cannot be coloured has at least seven rays, and with its normals at least fourteen. -/
theorem bound (hx : IsRays x) (hA : Coherent x A) {W : Finset V} (h : Stuck x A W) :
    7 ≤ W.card ∧ 14 ≤ W.card + (normals x A (W : Set V)).ncard := by
  classical
  obtain ⟨U, hU, sU, mU⟩ := exists_least W h
  have fin := finite_normals (A := A) hx U
  have finW := finite_normals (A := A) hx W
  have hc := Finset.card_le_card hU
  have hn := Set.ncard_le_ncard (normals_mono (x := x) (A := A) (Finset.coe_subset.2 hU)) finW.1
  suffices k : 7 ≤ U.card ∧ 14 ≤ U.card + (normals x A (U : Set V)).ncard by omega
  by_cases b2 : (normals x A (U : Set V)).ncard ≤ 2
  · have := two_normals hx sU b2; omega
  have two := fun v hv => two_neighbours hx sU mU (v := v) hv
  have no : ∀ {L : ℕ}, (normals x A (U : Set V)).ncard ≤ L → (L = 3 → (normals x A (U : Set V)).ncard = 3) → Conf (H x A).Adj (Marked x A) U L :=
    fun h1 h2 => conf hx hA sU two h1 h2
  have sq := fin.2
  generalize (normals x A (U : Set V)).ncard = b at *
  generalize hm : U.card = m at *
  by_contra n
  have m10 : m ≤ 10 := by omega
  interval_cases m
  · omega
  · exact no_conf (n := 0) (N := 1) (l := L0) (by norm_num) (lists_zero (by norm_num)) ref1 hm (no (L := 36) (by omega) (by omega))
  · exact no_conf (by norm_num) lists1 ref2 hm (no (L := 36) (by omega) (by omega))
  · exact no_conf (by norm_num) lists2 ref3 hm (no (L := 36) (by omega) (by omega))
  · exact no_conf (by norm_num) lists3 ref4 hm (no (L := 36) (by omega) (by omega))
  · exact no_conf (by norm_num) lists4 ref5 hm (no (L := 36) (by omega) (by omega))
  · exact no_conf (by norm_num) lists5 ref6 hm (no (L := 36) (by omega) (by omega))
  · exact no_conf (by norm_num) lists6 ref7 hm (no (L := 6) (by omega) (by omega))
  · exact no_conf (by norm_num) lists7 ref8 hm (no (L := 5) (by omega) (by omega))
  · exact no_conf (by norm_num) lists8 ref9 hm (no (L := 4) (by omega) (by omega))
  · exact no_conf (by norm_num) lists9 ref10 hm (no (L := 3) (by omega) (by omega))

end SwitchOffCap
