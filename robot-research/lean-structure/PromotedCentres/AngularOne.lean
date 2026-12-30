import PromotedCentres.One
import PromotedCentres.SingleW
import PromotedCentres.SingleC
import PromotedCentres.SingleL

/-!
# The angular allowances for one blocker  (math-model 043, section 5)
-/

open MeasureTheory

namespace PromotedCentres

open Finset WeightedWinners PatternRule Polygon
open TriangleRules (E)

variable {a b c : E}

/-! ### One blocker -/

/-- The penalty between two grid points. -/
lemma pen_between {t : ℕ} (h4 : 400 ≤ t) (h6 : t ≤ 600) {q : List ℕ} (lq : q.length = 769)
    (hq : allOK (penOK (10 ^ 15) 2000000 t) ((10 ^ 15, 10 ^ 15, 0, 0) :: cosT1536) q = true) {i : ℕ} {w : ℝ} (hi : i ≤ 768)
    (w0 : 0 ≤ w) (w1 : w ≤ 1) (h : w ≠ 0 → i + 1 ≤ 768) :
    pen 2000000 t ((i + w) * hh 1536) ≤ (1 - w) * q.getD i 0 + w * q.getD (i + 1) 0 + 5 := by
  have node : ∀ i : ℕ, i ≤ 768 → pen 2000000 t (i * hh 1536) ≤ q.getD i 0 := fun i hi => by
    obtain ⟨il, h⟩ := allOK_get hq i (by omega)
    rw [List.getD_eq_getElem _ _ (by omega)]
    have e := cos_ok1536 i il
    exact_mod_cast pen_sound (c := 2000000) (t := t) (by norm_num) h e.cl e.ch
  have c := pen_chord (c := 2000000) (t := t) (by norm_num) (by exact_mod_cast h4) (by exact_mod_cast h6) (i * hh 1536) (hh 1536) w w0 w1
  rw [show (i:ℝ) * hh 1536 + w * hh 1536 = (i + w) * hh 1536 by ring,
    show (i:ℝ) * hh 1536 + hh 1536 = ((i + 1 : ℕ) : ℝ) * hh 1536 by push_cast; ring] at c
  have n1 := mul_le_mul_of_nonneg_left (node i hi) (sub_nonneg.2 w1)
  have n2 : w * pen 2000000 t (((i + 1 : ℕ) : ℝ) * hh 1536) ≤ w * q.getD (i + 1) 0 := by
    by_cases hw : w = 0
    · rw [hw]; simp
    · exact mul_le_mul_of_nonneg_left (node _ (h hw)) w0
  have e : (2000000:ℝ) * (44 / 10) / 8 * hh 1536 ^ 2 ≤ 5 := by
    unfold hh; have := Real.pi_lt_d4; have := Real.pi_pos; norm_num; nlinarith
  linarith

theorem ang_wing (fr : Frame a b c) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    dir.real (Loss a b c (200 / 189) 1 (fun _ : Fin 1 => 0) (fun _ : Fin 1 => θ) fun _ => 1) ≤
      (1312090 - 2000000 * (Real.cos θ ^ 2 - 438 / 1000) ^ 2) / 10 ^ 8 := by
  have lw := lowW1536; have ut := upB1536
  norm_num at lw ut
  obtain ⟨i, w, hi, w0, w1, e, hw, h⟩ := one_single fr (n := 1536) (m := 768) (by norm_num) (by norm_num) ut lw listB1536 listW1536
    (by decide +kernel) (by decide +kernel) (qs := penW) (by decide +kernel) singleW h0 h1
  have p := pen_between (t := 438) (by norm_num) (by norm_num) (q := penW) (by decide +kernel) (by decide +kernel) hi w0 w1 hw
  rw [← e] at p
  refine h.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  unfold pen at p; push_cast at p ⊢; linarith

theorem ang_wingC (fr : Frame a b c) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    dir.real (Loss a b c (200 / 189) 1 (fun _ : Fin 1 => 0) (fun _ : Fin 1 => θ) fun _ => 219 / 200) ≤
      (2155910 - 2000000 * (Real.cos θ ^ 2 - 413 / 1000) ^ 2) / 10 ^ 8 := by
  have lw := lowW1536
  norm_num at lw
  obtain ⟨i, w, hi, w0, w1, e, hw, h⟩ := one_single fr (n := 1536) (m := 768) (by norm_num) (by norm_num) upC1536 lw listC1536 listW1536
    (by decide +kernel) (by decide +kernel) (qs := penC) (by decide +kernel) singleC h0 h1
  have p := pen_between (t := 413) (by norm_num) (by norm_num) (q := penC) (by decide +kernel) (by decide +kernel) hi w0 w1 hw
  rw [← e] at p
  refine h.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  unfold pen at p; push_cast at p ⊢; linarith

lemma getD_zero (n i : ℕ) : (List.replicate n 0).getD i 0 = 0 := by
  rcases lt_or_ge i n with h | h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_replicate]
  · rw [List.getD_eq_default _ _ (by simpa using h)]

theorem ang_looseC (fr : Frame a b c) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    dir.real (Loss a b c 1 1 (fun _ : Fin 1 => 0) (fun _ : Fin 1 => θ) fun _ => 219 / 200) ≤ 2462420 / 10 ^ 8 := by
  have lw := lowL1536
  norm_num at lw
  obtain ⟨i, w, hi, w0, w1, e, hw, h⟩ := one_single fr (n := 1536) (m := 768) (by norm_num) (by norm_num) upC1536 lw listC1536 listL1536
    (by decide +kernel) (by decide +kernel) (qs := List.replicate 769 0) (List.length_replicate ..) singleL h0 h1
  refine h.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  rw [getD_zero, getD_zero]; push_cast; linarith

end PromotedCentres
