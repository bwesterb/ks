import MarkovOrbit.Search33_0
import MarkovOrbit.Search33_1
import MarkovOrbit.Search33_2
import MarkovOrbit.Search33_3
-- written by py/gen66.py
namespace MarkovOrbit
theorem acc33 : ∀ i, 17 ≤ i → i < 11728 → Acc db33 66 i := by
  intro i h0 hi
  by_cases h0 : i < 3017
  · exact acc33_0 i (by omega) h0
  by_cases h1 : i < 6017
  · exact acc33_1 i (by omega) h1
  by_cases h2 : i < 9017
  · exact acc33_2 i (by omega) h2
  by_cases h3 : i < 11728
  · exact acc33_3 i (by omega) h3
  omega
end MarkovOrbit
