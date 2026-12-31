import ManyInOneCap.Variance

/-! # The three minorants of the text lie below the share of two caps -/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical TriangleRules OneMistake Islands OverlapIslands
open StarBases (sh c45 cap un norm_un)

namespace ManyInOneCap


/-! ### The minorants of the text -/

/-- `4²⁷ N Q`. -/
def ql (q0 : ℤ) (L : List (ℕ × ℤ)) : List ℤ := add [q0 * 4 ^ 27] (comb 27 (fun t => t.2) L)

/-- What the kernel checks, first part: coefficients. -/
def mok0 (L : List (ℕ × ℤ)) : Bool := L.all fun t => decide (t.1 ≤ 27) && decide (0 ≤ t.2)
/-- Second part: below the series in `√c`, for `c ≤ 1/2`. -/
def mok1 (N : ℤ) (q0 : ℤ) (L : List (ℕ × ℤ)) : Bool :=
  pos 24 5 7 (add (0 :: 0 :: 0 :: dbl (sm (N * 4 ^ 27) Rx)) (sm (-10 ^ 12) (dbl (dbl (ql q0 L)))))
/-- Third part: below the series in `√(1-c)`, for `c ≥ 1/2`. -/
def mok2 (N : ℤ) (q0 : ℤ) (L : List (ℕ × ℤ)) : Bool :=
  pos 24 5 7 (add (add [292893218813 * (N * 4 ^ 27)] (sm (-(N * 4 ^ 27)) (0 :: dbl Ry))) (sm (-10 ^ 12) (dbl (flip (dbl (ql q0 L))))))

lemma good_of_mok {N : ℕ} {q0 : ℤ} {L : List (ℕ × ℤ)} (hN : 0 < N) (h0 : mok0 L = true) (h1 : mok1 N q0 L = true)
    (h2 : mok2 N q0 L = true) : (⟨N, q0, L⟩ : Minorant).Good := by
  simp only [mok0, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h0
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  refine ⟨h0, fun v w hv hw => ?_⟩
  have := caps_ge (N := N * 4 ^ 27) (by positivity) h1 h2 hv hw
  refine le_trans (le_of_eq ?_) this
  unfold ql Minorant.Q
  simp only [add_pe, comb_pe 27 _ L (fun t ht => (h0 t ht).1), pe_cons, pe_nil]
  push_cast; field_simp; ring

/-- For `W = 10`. -/
def small : Minorant := ⟨500000, 42185, [(1, 77733), (3, 8968), (5, 2135)]⟩
/-- The minorant of 039, for `W = 17, 34, 58`. -/
def middle : Minorant := ⟨1000000000000, 85597438365, [(1, 156211796730), (2, 3515530576), (3, 19188450497), (4, 487398371),
  (5, 6932419020), (7, 3415670963), (9, 1794448789), (10, 12227960), (11, 832489689), (13, 294464270), (15, 61737654)]⟩
/-- For `W = 75, 99, 116`. -/
def large : Minorant := ⟨10000000000, 857396258, [(1, 1562057092), (2, 41358266), (3, 192908205), (4, 10986758), (5, 70296428),
  (6, 3193528), (7, 35523008), (8, 643672), (9, 21338381), (11, 14281548), (13, 10151057), (14, 16090), (15, 7357142),
  (17, 5260712), (19, 3551749), (21, 2258352), (23, 1344521), (25, 702332), (27, 254579)]⟩

theorem small_good : small.Good := good_of_mok (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ManyInOneCap
