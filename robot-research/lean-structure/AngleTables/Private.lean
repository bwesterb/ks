import AngleTables.Rows
import AngleTables.Run_p_nn
import AngleTables.Run_p_bn
import AngleTables.Run_p_bb
import AngleTables.Run_p_an
import AngleTables.Run_p_rn
import AngleTables.Run_p_rr
import AngleTables.Run_p_ar
import AngleTables.Run_p_br
import AngleTables.Run_p_bbn
import AngleTables.Run_q_bnn
import AngleTables.Run_q_bnr
import AngleTables.Run_q_brr
import AngleTables.Run_p_ttn
import AngleTables.Run_p_ttr
import AngleTables.Run_p_ttb
import AngleTables.Run_p_tdn
import AngleTables.Run_p_tdr
import AngleTables.Run_p_tdb
import AngleTables.Run_p_ddn
import AngleTables.Run_p_ddr
import AngleTables.Run_p_ddb
import AngleTables.Run_p_btn
import AngleTables.Run_p_btr
import AngleTables.Run_p_bdn
import AngleTables.Run_p_bdr
import AngleTables.Run_p_bnnn
import AngleTables.Run_p_tttt
import AngleTables.Run_p_dttt
import AngleTables.Run_p_ddtt
import AngleTables.Run_p_dddt
import AngleTables.Run_p_dddd
import AngleTables.Run_p_nnnnn

/-!
# The rows for the private rays
-/

namespace AngleTables

open TurnsHarmonic (cnt)
open MarkedComparisons (Nbr cnum PrivateBound CentreBound capC capP cratio RestBounds)

theorem pt {C : ℤ} {t : Task} (g : t.good) (h : t.OK 0 0) (d : t.cen = false ∧ t.z = false ∧
    (t.cap : ℤ) = 768 * (C - (t.sl.map Lab.mv).sum) + 2772000 * (t.sl.map fun l => (l.mu : ℤ)).sum) : PT C t :=
  ⟨g, d.1, d.2.1, h, d.2.2⟩

theorem done2 : ∀ t ∈ ts2, PT 289060 t := by
  simp only [ts2, List.forall_mem_cons]
  exact ⟨pt p_nn_good p_nn_ok (by decide +kernel),
    pt p_bn_good p_bn_ok (by decide +kernel),
    pt p_bb_good p_bb_ok (by decide +kernel),
    pt p_an_good p_an_ok (by decide +kernel),
    pt p_rn_good p_rn_ok (by decide +kernel),
    pt p_rr_good p_rr_ok (by decide +kernel),
    pt p_ar_good p_ar_ok (by decide +kernel),
    pt p_br_good p_br_ok (by decide +kernel), by simp⟩

theorem done3 : ∀ t ∈ ts3, PT 333980 t := by
  simp only [ts3, List.forall_mem_cons]
  exact ⟨pt q_bnn_good q_bnn_ok (by decide +kernel),
    pt q_bnr_good q_bnr_ok (by decide +kernel),
    pt q_brr_good q_brr_ok (by decide +kernel),
    pt p_ttn_good p_ttn_ok (by decide +kernel),
    pt p_ttr_good p_ttr_ok (by decide +kernel),
    pt p_ttb_good p_ttb_ok (by decide +kernel),
    pt p_tdn_good p_tdn_ok (by decide +kernel),
    pt p_tdr_good p_tdr_ok (by decide +kernel),
    pt p_tdb_good p_tdb_ok (by decide +kernel),
    pt p_ddn_good p_ddn_ok (by decide +kernel),
    pt p_ddr_good p_ddr_ok (by decide +kernel),
    pt p_ddb_good p_ddb_ok (by decide +kernel),
    pt p_btn_good p_btn_ok (by decide +kernel),
    pt p_btr_good p_btr_ok (by decide +kernel),
    pt p_bdn_good p_bdn_ok (by decide +kernel),
    pt p_bdr_good p_bdr_ok (by decide +kernel), by simp⟩

theorem done4 : ∀ t ∈ ts4, PT 378900 t := by
  simp only [ts4, List.forall_mem_cons]
  exact ⟨pt p_tttt_good p_tttt_ok (by decide +kernel),
    pt p_dttt_good p_dttt_ok (by decide +kernel),
    pt p_ddtt_good p_ddtt_ok (by decide +kernel),
    pt p_dddt_good p_dddt_ok (by decide +kernel),
    pt p_dddd_good p_dddd_ok (by decide +kernel), by simp⟩

theorem p_bbn_pt : PT 339700 p_bbn := pt p_bbn_good p_bbn_ok (by decide +kernel)
theorem p_bnnn_pt : PT 378900 p_bnnn := pt p_bnnn_good p_bnnn_ok (by decide +kernel)
theorem p_nnnnn_pt : PT 423820 p_nnnnn := pt p_nnnnn_good p_nnnnn_ok (by decide +kernel)

/-- **The rows for the private rays.** -/
theorem private_rows (m : ℕ) (k : Fin m → Nbr) (hm : 2 ≤ m) (h : m + cnum k ≤ 5) (hh' : ∀ i, k i = .high → m + cnum k ≤ 3) :
    PrivateBound k (capP m (cnum k)) := by
  have low : 4 ≤ m + cnum k → ∀ i, k i ≠ .high := fun h4 i hi => by have := hh' i hi; omega
  have hm5 : m ≤ 5 := by omega
  interval_cases m
  · exact row2 done2 k hh'
  · by_cases h2 : cnum k = 2
    · rw [h2]; exact row32 p_bbn_pt k h2 (low (by omega))
    · have e : capP 3 (cnum k) = 333980 := by
        have : cnum k = 0 ∨ cnum k = 1 := by omega
        rcases this with h | h <;> rw [h] <;> rfl
      rw [e]
      refine row3 done3 k (by omega) fun i hi => ?_
      have h1 := hh' i hi
      have h0 := privs (k := k) (by omega) i
      rw [hi] at h0; cases h0
  · have : cnum k = 0 ∨ cnum k = 1 := by omega
    rcases this with h | h
    · exact row4 done4 k h
    · exact row41 p_bnnn_pt k h (low (by omega))
  · exact row5 p_nnnnn_pt k (by omega)

end AngleTables
