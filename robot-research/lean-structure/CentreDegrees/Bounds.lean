import CentreDegrees.Lines
import CentreDegrees.Quarter
import CentreDegrees.SingleNum

/-!
# The angular bounds for 026e that are not in 026

`share_low`: two bases, one blocker with the factor `25/26`: `189868`.  `share_mix`: two bases, blockers with the factors
`1000/1037`, `1000/1037`, `1`: `481736`.  `pair_*`: one base, two blockers in a closed quarter.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace CentreDegrees

open Classical
open TriangleRules (E)
open WeightedWinners
open StarBases PatternRule Polygon Mates SharedWinner

theorem up_E : UpTable 192 ((26 : ℕ) / (25 : ℕ)) (tab 192 upE) :=
  upTable (by norm_num) (P := 10 ^ 15) (by norm_num) (by norm_num) err192 cos_ok (by decide +kernel) (by decide +kernel)
theorem up_F : UpTable 192 ((25 : ℕ) / (26 : ℕ)) (tab 192 upF) :=
  upTable (by norm_num) (P := 10 ^ 15) (by norm_num) (by norm_num) err192 cos_ok (by decide +kernel) (by decide +kernel)
theorem full_E : Lists fullE (tab 192 upE) := lists_of (by decide +kernel)
theorem full_F : Lists fullF (tab 192 upF) := lists_of (by decide +kernel)

/-- **Two bases, one blocker with the factor `25/26`.** -/
theorem share_low {a b c : E} (h : Frame a b c) (Φ : Fin 2 → ℝ) (Θ : Fin 1 → ℝ) :
    dir.real (WLoss a b c Φ Θ fun _ => (25 : ℝ) / 26) ≤ 189868 / 10 ^ 7 := by
  have := share_two (D := fun _ : Fin 1 => fullF) (T := fun _ => upF) (K := 189868) (fun _ => full_F)
    (fun _ => by decide +kernel) (fun d hd => line_one (one_checked d hd)) (r := fun _ => (25:ℝ) / 26)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by exact_mod_cast up_F) h Φ Θ
  exact_mod_cast this

/-- **Two bases, three blockers** with the factors `1000/1037`, `1000/1037`, `1`. -/
theorem share_mix {a b c : E} (h : Frame a b c) (Φ : Fin 2 → ℝ) (Θ : Fin 3 → ℝ) :
    dir.real (WLoss a b c Φ Θ ![(1000 : ℝ) / 1037, 1000 / 1037, 1]) ≤ 481736 / 10 ^ 7 := by
  have := share_two (D := ![fullA, fullA, fullB]) (T := ![upA, upA, upB]) (K := 481736)
    (fun k => by fin_cases k; exacts [full_A, full_A, full_B])
    (fun k => by fin_cases k <;> decide +kernel) (fun d hd => by
      obtain ⟨r, hr⟩ := mix_checked d hd; exact line_mix hr) (r := ![(1000 : ℝ) / 1037, 1000 / 1037, 1])
    (fun k => by fin_cases k <;> norm_num) (fun k => by fin_cases k <;> norm_num)
    (fun k => by fin_cases k; exacts [by exact_mod_cast up_A, by exact_mod_cast up_A, by simpa using up_B]) h Φ Θ
  exact_mod_cast this

theorem okEB : quarterOK fullE fullB 96 97 216959 rowEB = true := by decide +kernel
theorem okEE : quarterOK fullE fullE 96 97 251533 rowEE = true := by decide +kernel

theorem pair_four : PairOK (26 / 25) 1 216959 := fun h φ Θ hl hu => by
  have := share_quarter okEB full_E full_B (r := ![26 / 25, 1]) (fun k => by fin_cases k <;> norm_num)
    (fun k => by fin_cases k <;> norm_num) (by simpa using up_E) (by simpa using up_B) h φ Θ hl hu
  exact_mod_cast this

theorem pair_fours : PairOK (26 / 25) (26 / 25) 251533 := fun h φ Θ hl hu => by
  have := share_quarter okEE full_E full_E (r := ![26 / 25, 26 / 25]) (fun k => by fin_cases k <;> norm_num)
    (fun k => by fin_cases k <;> norm_num) (by simpa using up_E) (by simpa using up_E) h φ Θ hl hu
  exact_mod_cast this

/-- The sharp bound for two ordinary blockers (`182032` in 026). -/
theorem pair_ord : PairOK 1 1 181764 := fun h φ Θ hl hu => by
  have := share_ordinary (n := 1) h φ Θ hl hu
  rw [show (![1, 1] : Fin 2 → ℝ) = fun _ => 1 by funext k; fin_cases k <;> rfl]
  refine this.trans (le_of_eq (by norm_num))

end CentreDegrees
