import AngleTables.Rows
import AngleTables.Run_c0_p
import AngleTables.Run_c0_q
import AngleTables.Run_c1_p
import AngleTables.Run_c1_q
import AngleTables.Run_c0_pp
import AngleTables.Run_c0_qp
import AngleTables.Run_c0_qq
import AngleTables.Run_c1_pp
import AngleTables.Run_c1_qn

/-!
# The rows for the centres with at most two neighbours besides a centre mate
-/

namespace AngleTables

open TurnsHarmonic (cnt)
open MarkedComparisons (Nbr cnum PrivateBound CentreBound capC capP cratio RestBounds)

theorem ct {z : ℕ} {C : ℤ} {t : Task} (g : t.good) (h : ∀ a, 0 ≤ a → a < 192 → t.OK a (a + 1)) (d : t.cen = true ∧ t.z = decide (z = 1) ∧
    (∀ v ∈ t.win, v.1 = 0 ∧ v.2.1 = 768) ∧ (∀ l ∈ t.sl, l.res = 0) ∧
    (t.cap : ℤ) = 768 * C + 2772000 * (z + 2 * (t.sl.map fun l => (l.mu : ℤ)).sum)) : CT z C t :=
  ⟨g, d.1, d.2.1, h, d.2.2.1, d.2.2.2.1, d.2.2.2.2⟩

theorem c0_p_row (s : Fin 1 → Bool) (h : cnt s = 0) : CentreBound 0 s (cratio (0 + 1 + 0)) (capC 0 1 0) := by
  have := centre_rows (by norm_num) (by norm_num) (ct (z := 0) (C := 190000) c0_p_good c0_p_ok (by decide +kernel)) (q := 0) (by decide +kernel) s h
  simpa [capC] using this

theorem c0_q_row (s : Fin 1 → Bool) (h : cnt s = 1) : CentreBound 0 s (cratio (0 + 1 + 1)) (capC 0 1 1) := by
  have := centre_rows (by norm_num) (by norm_num) (ct (z := 0) (C := 247000) c0_q_good c0_q_ok (by decide +kernel)) (q := 1) (by decide +kernel) s h
  simpa [capC] using this

theorem c1_p_row (s : Fin 1 → Bool) (h : cnt s = 0) : CentreBound 1 s (cratio (1 + 1 + 0)) (capC 1 1 0) := by
  have := centre_rows (by norm_num) (by norm_num) (ct (z := 1) (C := 331000) c1_p_good c1_p_ok (by decide +kernel)) (q := 0) (by decide +kernel) s h
  simpa [capC] using this

theorem c1_q_row (s : Fin 1 → Bool) (h : cnt s = 1) : CentreBound 1 s (cratio (1 + 1 + 1)) (capC 1 1 1) := by
  have := centre_rows (by norm_num) (by norm_num) (ct (z := 1) (C := 396000) c1_q_good c1_q_ok (by decide +kernel)) (q := 1) (by decide +kernel) s h
  simpa [capC] using this

theorem c0_pp_row (s : Fin 2 → Bool) (h : cnt s = 0) : CentreBound 0 s (cratio (0 + 2 + 0)) (capC 0 2 0) := by
  have := centre_rows (by norm_num) (by norm_num) (ct (z := 0) (C := 351000) c0_pp_good c0_pp_ok (by decide +kernel)) (q := 0) (by decide +kernel) s h
  simpa [capC] using this

theorem c0_qp_row (s : Fin 2 → Bool) (h : cnt s = 1) : CentreBound 0 s (cratio (0 + 2 + 1)) (capC 0 2 1) := by
  have := centre_rows (by norm_num) (by norm_num) (ct (z := 0) (C := 406000) c0_qp_good c0_qp_ok (by decide +kernel)) (q := 1) (by decide +kernel) s h
  simpa [capC] using this

theorem c0_qq_row (s : Fin 2 → Bool) (h : cnt s = 2) : CentreBound 0 s (cratio (0 + 2 + 2)) (capC 0 2 2) := by
  have := centre_rows (by norm_num) (by norm_num) (ct (z := 0) (C := 467500) c0_qq_good c0_qq_ok (by decide +kernel)) (q := 2) (by decide +kernel) s h
  simpa [capC] using this

theorem c1_pp_row (s : Fin 2 → Bool) (h : cnt s = 0) : CentreBound 1 s (cratio (1 + 2 + 0)) (capC 1 2 0) := by
  have := centre_rows (by norm_num) (by norm_num) (ct (z := 1) (C := 444750) c1_pp_good c1_pp_ok (by decide +kernel)) (q := 0) (by decide +kernel) s h
  simpa [capC] using this

theorem c1_qn_row (s : Fin 2 → Bool) (h : cnt s = 1) : CentreBound 1 s (cratio (1 + 2 + 1)) (capC 1 2 1) := by
  have := centre_rows (by norm_num) (by norm_num) (ct (z := 1) (C := 565500) c1_qn_good c1_qn_ok (by decide +kernel)) (q := 1) (by decide +kernel) s h
  simpa [capC] using this

/-- **The rows for the centres**, from the four large ones. -/
theorem centre_table_of
    (h30 : ∀ s : Fin 3 → Bool, cnt s = 0 → CentreBound 0 s (cratio (0 + 3 + 0)) (capC 0 3 0))
    (h31 : ∀ s : Fin 3 → Bool, cnt s = 1 → CentreBound 0 s (cratio (0 + 3 + 1)) (capC 0 3 1))
    (h40 : ∀ s : Fin 4 → Bool, cnt s = 0 → CentreBound 0 s (cratio (0 + 4 + 0)) (capC 0 4 0))
    (h13 : ∀ s : Fin 3 → Bool, cnt s = 0 → CentreBound 1 s (cratio (1 + 3 + 0)) (capC 1 3 0))
    (z m : ℕ) (s : Fin m → Bool) (hm : 1 ≤ m) (hz : z ≤ 1) (h : z + m + cnt s ≤ 4) :
    CentreBound z s (cratio (z + m + cnt s)) (capC z m (cnt s)) := by
  have hc : cnt s ≤ m := by unfold cnt; exact (Finset.card_le_univ _).trans (by simp)
  obtain ⟨q, hq⟩ : ∃ q, q = cnt s := ⟨_, rfl⟩
  have hm4 : m ≤ 4 := by omega
  rw [← hq] at h hc ⊢
  have hq2 : q ≤ 2 := by omega
  interval_cases z <;> interval_cases m <;> interval_cases q <;> first
    | omega
    | exact c0_p_row s hq.symm
    | exact c0_q_row s hq.symm
    | exact c1_p_row s hq.symm
    | exact c1_q_row s hq.symm
    | exact c0_pp_row s hq.symm
    | exact c0_qp_row s hq.symm
    | exact c0_qq_row s hq.symm
    | exact c1_pp_row s hq.symm
    | exact c1_qn_row s hq.symm
    | exact h30 s hq.symm
    | exact h31 s hq.symm
    | exact h40 s hq.symm
    | exact h13 s hq.symm

end AngleTables
