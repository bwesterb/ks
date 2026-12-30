import PromotedCentres.One
import PromotedCentres.Rows96
import PromotedCentres.Rows256
import PromotedCentres.Three
import PromotedCentres.Pair768
import PromotedCentres.AngularOne

/-!
# The angular allowances  (math-model 043, section 5)

All ten bounds of `Angular`, from the checked lists.
-/

open MeasureTheory

namespace PromotedCentres

open Finset WeightedWinners PatternRule Polygon
open TriangleRules (E)

variable {a b c : E}

/-! ### Two or three blockers, one base -/

lemma half768 : ((384 : ℕ) : ℝ) * hh 768 = Real.pi / 2 := by unfold hh; push_cast; ring
lemma half96 : ((48 : ℕ) : ℝ) * hh 96 = Real.pi / 2 ∧ ((96 : ℕ) : ℝ) * hh 96 = Real.pi := by
  unfold hh; constructor <;> push_cast <;> ring

theorem ang_wing2 (fr : Frame a b c) (Θ : Fin 2 → ℝ) (h : ∀ k, 0 ≤ Θ k ∧ Θ k ≤ Real.pi / 2) :
    dir.real (Loss a b c (200 / 189) 1 (fun _ : Fin 1 => 0) Θ fun _ => 1) ≤ 1507310 / 10 ^ 8 := by
  have lw := lowW768; have ut := upB768
  norm_num at lw ut
  have := one_const fr (n := 768) (m := 384) (K := 1507310) (by norm_num) (fun _ : Fin 2 => ut) lw (fun _ => listB768) listW768 (W := w2.2)
    (by decide +kernel) (by decide +kernel) (R := fun _ => w2.1) (lo := fun _ => 0) (s0 := fun _ => 384) (fun _ => by norm_num)
    (fun _ => by decide +kernel) (fun _ => pair) (by decide +kernel) (θ := Θ) (fun k => by simpa using (h k).1)
    (fun k => by rw [show 0 + 384 = 384 by norm_num, half768]; exact (h k).2)
  exact_mod_cast this

lemma ang_three {ρ : ℝ} {K : ℕ} {L : ℤ → ℕ} {X : List ℕ} (fr : Frame a b c) (hL : LowT 96 (glow ρ 1) L) (hX : Lists X L)
    {r : ℕ × ℕ × ℕ × List ℕ} (hW : r.2.2.2.length = 96) (hm : mok X X r.2.2.2 = true)
    (t0 : tails r.1 r.2.2.2 49 (fC96.drop 48) = true) (t1 : tails r.2.1 r.2.2.2 49 (fB96.drop 48) = true)
    (t2 : tails r.2.2.1 r.2.2.2 49 (fB96.drop 0) = true)
    (ht : r.2.2.2.sum + (r.1 + (r.2.1 + r.2.2.1)) ≤ 96 * K + msum X X r.2.2.2)
    (Θ : Fin 3 → ℝ) (a0 : 0 ≤ Θ 0) (a1 : Θ 0 ≤ Real.pi / 2) (b0 : 0 ≤ Θ 1) (b1 : Θ 1 ≤ Real.pi / 2)
    (c0 : Real.pi / 2 ≤ Θ 2) (c1 : Θ 2 ≤ Real.pi) :
    dir.real (Loss a b c ρ 1 (fun _ : Fin 1 => 0) Θ ![219 / 200, 1, 1]) ≤ K / 10 ^ 8 := by
  have ub := upB96
  norm_num at ub
  have e0 : (0 + 48 : ℕ) = 48 := by norm_num
  have e1 : (48 + 48 : ℕ) = 96 := by norm_num
  refine one_const fr (n := 96) (m := 48) (K := K) (by norm_num) (T := ![tab 96 hC96, tab 96 hB96, tab 96 hB96]) ?_ hL
    (D := ![fC96, fB96, fB96]) ?_ hX (W := r.2.2.2) hW hm (R := ![r.1, r.2.1, r.2.2.1]) (lo := ![0, 0, 48]) (s0 := ![48, 48, 0]) ?_ ?_ ?_ ?_
    ?_ ?_
  · intro k; fin_cases k; exacts [upC96, ub, ub]
  · intro k; fin_cases k; exacts [listC96, listB96, listB96]
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> decide +kernel
  · intro k; fin_cases k; exacts [t0, t1, t2]
  · rw [Fin.sum_univ_three]
    show r.2.2.2.sum + (r.1 + r.2.1 + r.2.2.1) ≤ _
    omega
  · intro k; fin_cases k
    · show ((0 : ℕ) : ℝ) * hh 96 ≤ Θ 0; simpa using a0
    · show ((0 : ℕ) : ℝ) * hh 96 ≤ Θ 1; simpa using b0
    · show ((48 : ℕ) : ℝ) * hh 96 ≤ Θ 2; rw [half96.1]; exact c0
  · intro k; fin_cases k
    · show Θ 0 ≤ ((0 + 48 : ℕ) : ℝ) * hh 96; rw [e0, half96.1]; exact a1
    · show Θ 1 ≤ ((0 + 48 : ℕ) : ℝ) * hh 96; rw [e0, half96.1]; exact b1
    · show Θ 2 ≤ ((48 + 48 : ℕ) : ℝ) * hh 96; rw [e1, half96.2]; exact c1

/-! ### Two bases -/

lemma half_M96 (j : ℤ) : tab 96 hM96 (j + (2 * 24 : ℕ)) = tab 96 hM96 j :=
  tab_half (n := 96) (m := 48) (fun k => by unfold WeightedWinners.fold; omega) (fun k => by unfold WeightedWinners.fold; omega)
    (by decide +kernel) (by decide +kernel) j

lemma half_M256 (j : ℤ) : tab 256 hM256 (j + (2 * 64 : ℕ)) = tab 256 hM256 j :=
  tab_half (n := 256) (m := 128) (fun k => by unfold WeightedWinners.fold; omega) (fun k => by unfold WeightedWinners.fold; omega)
    (by decide +kernel) (by decide +kernel) j

/-- The list of the table moved by `d`. -/
lemma moved {m d : ℕ} {f : ℤ → ℕ} {X : List ℕ} (hX : Lists X f) (per : ∀ j, f (j + m) = f j) (hd : d ≤ m) :
    Lists (X.drop (m - d)) fun j => f (j - (d : ℕ)) := by
  intro i hi
  rw [hX.drop (m - d) i hi]
  show f (i + (m - d : ℕ)) = f (i - d)
  rw [← per (i - d)]; congr 1; push_cast [Nat.cast_sub hd]; ring

theorem ang_centre2 (fr : Frame a b c) (Φ Θ : Fin 2 → ℝ) :
    dir.real (Loss a b c (189 / 200) (189 / 200) Φ Θ fun _ => 200 / 219) ≤ 3972300 / 10 ^ 8 := by
  have := two_share fr (n := 96) (K := 3972300) (by norm_num) (fun _ : Fin 2 => upA96) lowM96
    (all_bases (q := 24) (by norm_num) (by norm_num) (fun _ => tab_per 96 hA96) half_M96 fun d hd => by
      obtain ⟨r, hr⟩ := p_all d hd
      exact cert1 (by norm_num) listA96 listM96 (moved listM96 half_M96 (show d ≤ 48 by omega)) (tab_per 96 hA96) (tab_per 96 hM96)
        (fun j => by rw [show j + (96:ℕ) - (d:ℤ) = j - d + (96:ℕ) by ring]; exact tab_per 96 hM96 _) (by decide +kernel) hr) Φ Θ
  exact_mod_cast this

theorem ang_centre3 (fr : Frame a b c) (Φ : Fin 2 → ℝ) (Θ : Fin 3 → ℝ) :
    dir.real (Loss a b c (189 / 200) (189 / 200) Φ Θ fun _ => 200 / 219) ≤ 4498750 / 10 ^ 8 := by
  have := two_share fr (n := 256) (K := 4498750) (by norm_num) (fun _ : Fin 3 => upA256) lowM256
    (all_bases (q := 64) (by norm_num) (by norm_num) (fun _ => tab_per 256 hA256) half_M256 fun d hd => by
      obtain ⟨r, hr⟩ := s_all d hd
      exact cert1 (by norm_num) listA256 listM256 (moved listM256 half_M256 (show d ≤ 128 by omega)) (tab_per 256 hA256) (tab_per 256 hM256)
        (fun j => by rw [show j + (256:ℕ) - (d:ℤ) = j - d + (256:ℕ) by ring]; exact tab_per 256 hM256 _) (by decide +kernel) hr) Φ Θ
  exact_mod_cast this

/-- With a centre as the last blocker. -/
lemma ang_mixed {κ : Type} [Fintype κ] [Nonempty κ] (fr : Frame a b c) {K m : ℕ} (sel : κ → Bool)
    (hs : ∀ a b : ℕ, ∑ k, (bif sel k then b else a) = m * a + b)
    (rows : ∀ d ≤ 24, ∃ r, row2 96 K m fM96 (fM96.drop (48 - d)) fA96 fB96 r = true) (Φ : Fin 2 → ℝ) (Θ : κ → ℝ) :
    dir.real (Loss a b c (189 / 200) (189 / 200) Φ Θ fun k => bif sel k then 1 else 200 / 219) ≤ K / 10 ^ 8 := by
  have ub := upB96
  norm_num at ub
  refine two_share fr (n := 96) (K := K) (by norm_num) (T := fun k => bif sel k then tab 96 hB96 else tab 96 hA96) (fun k => ?_) lowM96
    (all_bases (q := 24) (by norm_num) (by norm_num) (fun k => ?_) half_M96 fun d hd => ?_) Φ Θ
  · cases sel k; exacts [upA96, ub]
  · cases sel k; exacts [tab_per 96 hA96, tab_per 96 hB96]
  · obtain ⟨r, hr⟩ := rows d hd
    exact cert2 (by norm_num) listA96 listB96 listM96 (moved listM96 half_M96 (show d ≤ 48 by omega)) (tab_per 96 hA96) (tab_per 96 hB96)
      (tab_per 96 hM96) (fun j => by rw [show j + (96:ℕ) - (d:ℤ) = j - d + (96:ℕ) by ring]; exact tab_per 96 hM96 _)
      (by decide +kernel) (by decide +kernel) sel hs hr

/-- **All angular allowances.** -/
theorem angular : Angular where
  wing := fun fr => ang_wing fr
  wingC := fun fr => ang_wingC fr
  looseC := fun fr => ang_looseC fr
  wing2 := fun fr => ang_wing2 fr
  wing3 := fun fr Θ a0 a1 b0 b1 c0 c1 => by
    have lw := lowW96
    norm_num at lw
    exact_mod_cast ang_three (K := 3663220) fr lw listW96 (r := w3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Θ a0 a1 b0 b1 c0 c1
  loose3 := fun fr Θ a0 a1 b0 b1 c0 c1 => by
    have lw := lowL96
    norm_num at lw
    exact_mod_cast ang_three (K := 4280060) fr lw listL96 (r := l3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Θ a0 a1 b0 b1 c0 c1
  centre2 := fun fr => ang_centre2 fr
  centre2C := fun fr Φ Θ => by
    have := ang_mixed fr (K := 5096000) (m := 1) ![false, true] (fun a b => by simp [Fin.sum_univ_two]) q_all Φ Θ
    have e : (fun k => bif (![false, true] : Fin 2 → Bool) k then (1:ℝ) else 200 / 219) = ![200 / 219, 1] := by
      funext k; fin_cases k <;> rfl
    rw [e] at this; exact_mod_cast this
  centre3 := fun fr => ang_centre3 fr
  centre3C := fun fr Φ Θ => by
    have := ang_mixed fr (K := 5682100) (m := 2) ![false, false, true] (fun a b => by simp [Fin.sum_univ_three]; ring) r_all Φ Θ
    have e : (fun k => bif (![false, false, true] : Fin 3 → Bool) k then (1:ℝ) else 200 / 219) = ![200 / 219, 200 / 219, 1] := by
      funext k; fin_cases k <;> rfl
    rw [e] at this; exact_mod_cast this

end PromotedCentres
