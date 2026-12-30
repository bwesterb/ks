import EqualProducts.Finite
/-! Facts about the tables, by evaluation in the kernel. -/
namespace EqualProducts



theorem basesAt_ok : all 133 (fun i => all 440 fun b => Bool.rec (Bool.not (bit (basesAt i) b)) (bit (basesAt i) b) (cond (Nat.ble 366 b) (bit (blk b) i) false)) = true := by
  decide +kernel
theorem edgesAt_ok : all 133 (fun i => all 366 fun b => cond (bit (blk b) i) (bit (edgesAt i) b) true) = true := by
  decide +kernel
theorem edgesIn_ok : all 440 (fun j => cond (Nat.ble 366 j) (all 366 fun b => cond (bit (edgesIn j) b) (sub (blk b) (blk j)) true) true) = true := by
  decide +kernel
theorem parts_ok : all 440 (fun b => cond (cond (sub (blk b) ER) (bit EB b) false) true (cond (sub (blk b) OR) (bit OB b) false)) = true := by
  decide +kernel
theorem tfl_ok : all nT (fun t => all 440 fun b => cond (viol (tas t) b) (bit (tfl t) b) true) = true := by
  decide +kernel
/-- Some `A < 3`, `o`, `e` make the test valid. -/
theorem tas_ok : all nT (fun t => Bool.not (all 3 fun A => all 2 fun o => all 2 fun e => Bool.not (valid (tas t) A o e))) = true := by
  decide +kernel
theorem imp_ok : all 133 (fun i => cond (Nat.ble 9 i) (all 440 fun b => cond (bit (basesAt i) b)
    (cond (bit LV i) (all 366 fun e => cond (bit (blk e) i) (cond (sub (blk e) (blk b)) true (sub (imp i) (Nat.lor (blk b) (blk e)))) true)
      (sub (imp i) (blk b))) true) (Nat.beq (imp i) (Nat.shiftLeft 1 i))) = true := by
  decide +kernel
theorem clo_ok : all 440 (fun b => sub (clo b) (grow (frc (grow (blk b)) grow))) = true := by
  decide +kernel

end EqualProducts
