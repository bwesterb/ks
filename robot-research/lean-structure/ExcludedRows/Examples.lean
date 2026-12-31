import ExcludedRows.Main

/-!
# Controls

* `exception_needed`: without the exception the check of the rows `(6, 0)` of line 1 is false, so the row left over is not excluded by these rules.
* `square_can_fail`: the check on the square refuses a row whose residuals are larger.
* That `System` with 24 extra right angles can be met is not shown: no uncolourable list of twelve bases on 29 rays is known.
-/

namespace ExcludedRows.Examples

set_option maxRecDepth 100000

theorem exception_needed : rowOk line1 ps1 rs1 6 0 (fun _ _ => false) (os1 2) = false := by decide +kernel

theorem square_can_fail : run ch1 ⟨400000, 6000000, [(240000, 0), (180000, 0), (120000, 10986), (120000, 10986), (180000, 0)], true⟩ 4 0 0 0 = false := by decide +kernel

end ExcludedRows.Examples
