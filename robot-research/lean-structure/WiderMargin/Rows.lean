import WiderMargin.Count
import WiderMargin.Data.T60OK

/-!
# The rows of the table (056bp36, section 3)

The numbers `f` in `rowOK N table D s f` are the minimum of section 2 (`D B'`), computed by `num/mkrows.py` and checked by the kernel.  `row_*`: one row each, with the bound `m` on the contacts as hypothesis.
-/

open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)
open EightMargin

namespace WiderMargin

theorem two66_ok : rowOK 48 table2 66 0 5721596999544 = true := by decide +kernel

theorem two119_ok : rowOK 48 table2 119 1 10386562050296 = true := by decide +kernel

theorem four395_ok : rowOK 64 table4 395 1 34971931007194 = true := by decide +kernel

theorem four464_ok : rowOK 64 table4 464 1 41097981042016 = true := by decide +kernel

theorem sixty463_ok : rowOK 60 table60 463 1 41296017755409 = true := by decide +kernel

theorem five231_ok : rowOK 48 NineRequired.table5 231 1 20510884564083 = true := by decide +kernel

theorem five158_ok : rowOK 48 NineRequired.table5 158 1 13998053203222 = true := by decide +kernel

theorem five128_ok : rowOK 48 NineRequired.table5 128 1 11321547164512 = true := by decide +kernel

theorem five454_ok : rowOK 48 NineRequired.table5 454 1 40406246118494 = true := by decide +kernel

theorem five222_ok : rowOK 48 NineRequired.table5 222 1 19707932752470 = true := by decide +kernel

theorem five160_ok : rowOK 48 NineRequired.table5 160 1 14176486939136 = true := by decide +kernel

/-! ### One row each

`row_b` : `b` bases with a low slot. -/

section
variable {V : Type} {x : V → E} {v : E} {δ : ℝ} {F : Finset (Finset V)} (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (hc : F.card = 8) (d0 : 0 ≤ δ)
include hx hv hF hc d0

/-- `b = 0, 1`, `m ≤ 28`, `D = 66`. `b ≤ 1`: here 28, the number of pairs of bases, suffices (the text has 26 and 25; 25 is not justified for `b = 1`). -/
theorem row_0_or_1 {b : ℕ} (hb1 : b ≤ 1) (hδ : δ ≤ 1 / 66) (hb : (tou (act x v δ) F).card = b) (hm : (contacts x (act x v δ) F).card ≤ 28) : Selects x v F δ := by
  refine select (score (isGrid (by norm_num) table2_ok) (by norm_num : 48 < 66) two66_ok) (by norm_num) hx hv hF hc d0 (by push_cast; exact hδ) (by linarith) (by positivity) hb hm ?_
  rw [table2_P]
  interval_cases b <;> norm_num

/-- `b = 2`, `m ≤ 25`, `D = 119`. -/
theorem row_2 (hδ : δ ≤ 1 / 119) (hb : (tou (act x v δ) F).card = 2) (hm : (contacts x (act x v δ) F).card ≤ 25) : Selects x v F δ := by
  refine select (score (isGrid (by norm_num) table2_ok) (by norm_num : 48 < 119) two119_ok) (by norm_num) hx hv hF hc d0 (by push_cast; exact hδ) (by linarith) (by positivity) hb hm ?_
  rw [table2_P]
  norm_num

/-- `b = 3`, `m ≤ 25`, `D = 395`. -/
theorem row_3 (hδ : δ ≤ 1 / 395) (hb : (tou (act x v δ) F).card = 3) (hm : (contacts x (act x v δ) F).card ≤ 25) : Selects x v F δ := by
  refine select (score (isGrid (by norm_num) table4_ok) (by norm_num : 64 < 395) four395_ok) (by norm_num) hx hv hF hc d0 (by push_cast; exact hδ) (by linarith) (by positivity) hb hm ?_
  rw [table4_P]
  norm_num

/-- `b = 4`, `m ≤ 24`, `D = 464`. -/
theorem row_4 (hδ : δ ≤ 1 / 464) (hb : (tou (act x v δ) F).card = 4) (hm : (contacts x (act x v δ) F).card ≤ 24) : Selects x v F δ := by
  refine select (score (isGrid (by norm_num) table4_ok) (by norm_num : 64 < 464) four464_ok) (by norm_num) hx hv hF hc d0 (by push_cast; exact hδ) (by linarith) (by positivity) hb hm ?_
  rw [table4_P]
  norm_num

/-- `b = 5`, `m ≤ 24`, `D = 463`. -/
theorem row_5 (hδ : δ ≤ 1 / 463) (hb : (tou (act x v δ) F).card = 5) (hm : (contacts x (act x v δ) F).card ≤ 24) : Selects x v F δ := by
  refine select (score (isGrid (by norm_num) table60_ok) (by norm_num : 60 < 463) sixty463_ok) (by norm_num) hx hv hF hc d0 (by push_cast; exact hδ) (by linarith) (by positivity) hb hm ?_
  rw [table60_P]
  norm_num

/-- `b = 6`, `m ≤ 24`, `D = 231`. -/
theorem row_6 (hδ : δ ≤ 1 / 231) (hb : (tou (act x v δ) F).card = 6) (hm : (contacts x (act x v δ) F).card ≤ 24) : Selects x v F δ := by
  refine select (score (SevenApart.isGrid NineRequired.table5_ok) (by norm_num : 48 < 231) five231_ok) (by norm_num) hx hv hF hc d0 (by push_cast; exact hδ) (by linarith) (by positivity) hb hm ?_
  rw [NineRequired.table5_P]
  norm_num

/-- `b = 7`, `m ≤ 24`, `D = 158`. -/
theorem row_7 (hδ : δ ≤ 1 / 158) (hb : (tou (act x v δ) F).card = 7) (hm : (contacts x (act x v δ) F).card ≤ 24) : Selects x v F δ := by
  refine select (score (SevenApart.isGrid NineRequired.table5_ok) (by norm_num : 48 < 158) five158_ok) (by norm_num) hx hv hF hc d0 (by push_cast; exact hδ) (by linarith) (by positivity) hb hm ?_
  rw [NineRequired.table5_P]
  norm_num

/-- `b = 8`, `m ≤ 24`, `D = 128`. -/
theorem row_8 (hδ : δ ≤ 1 / 128) (hb : (tou (act x v δ) F).card = 8) (hm : (contacts x (act x v δ) F).card ≤ 24) : Selects x v F δ := by
  refine select (score (SevenApart.isGrid NineRequired.table5_ok) (by norm_num : 48 < 128) five128_ok) (by norm_num) hx hv hF hc d0 (by push_cast; exact hδ) (by linarith) (by positivity) hb hm ?_
  rw [NineRequired.table5_P]
  norm_num

/-- `b = 6`, `m ≤ 28`, `D = 454`. No contact hypothesis needed. -/
theorem row_6_free (hδ : δ ≤ 1 / 454) (hb : (tou (act x v δ) F).card = 6) (hm : (contacts x (act x v δ) F).card ≤ 28) : Selects x v F δ := by
  refine select (score (SevenApart.isGrid NineRequired.table5_ok) (by norm_num : 48 < 454) five454_ok) (by norm_num) hx hv hF hc d0 (by push_cast; exact hδ) (by linarith) (by positivity) hb hm ?_
  rw [NineRequired.table5_P]
  norm_num

/-- `b = 7`, `m ≤ 28`, `D = 222`. -/
theorem row_7_free (hδ : δ ≤ 1 / 222) (hb : (tou (act x v δ) F).card = 7) (hm : (contacts x (act x v δ) F).card ≤ 28) : Selects x v F δ := by
  refine select (score (SevenApart.isGrid NineRequired.table5_ok) (by norm_num : 48 < 222) five222_ok) (by norm_num) hx hv hF hc d0 (by push_cast; exact hδ) (by linarith) (by positivity) hb hm ?_
  rw [NineRequired.table5_P]
  norm_num

/-- `b = 8`, `m ≤ 28`, `D = 160`. -/
theorem row_8_free (hδ : δ ≤ 1 / 160) (hb : (tou (act x v δ) F).card = 8) (hm : (contacts x (act x v δ) F).card ≤ 28) : Selects x v F δ := by
  refine select (score (SevenApart.isGrid NineRequired.table5_ok) (by norm_num : 48 < 160) five160_ok) (by norm_num) hx hv hF hc d0 (by push_cast; exact hδ) (by linarith) (by positivity) hb hm ?_
  rw [NineRequired.table5_P]
  norm_num

end

end WiderMargin
