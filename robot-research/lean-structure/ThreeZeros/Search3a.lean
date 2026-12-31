import ThreeZeros.Defs3

/-! Data, written by `num/data.py`: complete lists of systems of bases and search certificates.  Every table is checked by the kernel. -/

namespace ThreeZeros
open ThreeCentres.Check

def q3_0_0_l0 : List (List ℕ) := []

theorem q3_0_0 : marksRun K3_0 (((trip 9).drop 0).take 84) (q3_0_0_l0) = true := by decide +kernel

def q3_1_0_l0 : List (List ℕ) := []

theorem q3_1_0 : marksRun K3_1 (((trip 8).drop 0).take 56) (q3_1_0_l0) = true := by decide +kernel

def q3_2_0_l0 : List (List ℕ) := []

theorem q3_2_0 : marksRun K3_2 (((trip 7).drop 0).take 35) (q3_2_0_l0) = true := by decide +kernel

def q3_3_0_l0 : List (List ℕ) := []

theorem q3_3_0 : marksRun K3_3 (((trip 7).drop 0).take 35) (q3_3_0_l0) = true := by decide +kernel


end ThreeZeros
