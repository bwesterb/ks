import FrameCover.Rows
import FrameCover.Frames
import FrameCover.Table

/-! # The systems of Conway-Kochen and Peres in the coordinates of the checker -/

open scoped InnerProductSpace
open TriangleRules ExceptionalProducts EqualProducts

namespace FrameCover

namespace Rows

/-- The 31 rays of Conway and Kochen (whole-number coordinates; numbered as in the text). -/
noncomputable def ck : Fin 31 → E := ray ck31 0
/-- The 33 rays of Peres, numbered as in `EqualProducts` (number 0 here is number 24 of the text, the ray `(1,0,0)`). -/
noncomputable def pe : Fin 33 → E := ray pa pb

theorem ck_isKS : IsKS ck := by
  have : ck = ckRays std := by
    funext k; ext i
    have h := congrFun (co_vec std fun i => (ck31 k i : ℝ)) i
    unfold co at h; rw [std_inner] at h
    show (ck31 k i : ℝ) + ((0 : ℤ) : ℝ) * √2 = _
    rw [Int.cast_zero, zero_mul, add_zero]; exact h.symm
  rw [this]; exact ck_ks std

set_option maxRecDepth 100000 in
theorem pe_table : ∀ k : Fin 33, ∀ i : Fin 3, (cab (pn k) i = 0 ∧ pa k i = 0 ∧ pb k i = 0) ∨
    (cab (pn k) i = 1 ∧ pa k i = (bif cng (pn k) i then -1 else 1) ∧ pb k i = 0) ∨
    (cab (pn k) i = 2 ∧ pa k i = 0 ∧ pb k i = (bif cng (pn k) i then -1 else 1)) := by decide +kernel

theorem pe_isKS : IsKS pe := by
  have : pe = peres := by
    funext k; ext i
    show (pa k i : ℝ) + pb k i * √2 = gvec (pn k) i
    unfold gvec
    rcases pe_table k i with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ <;> rw [h, h1, h2] <;> cases cng (pn k) i <;> simp
  rw [this]; exact peres_isKS

theorem ck_uncol : Islands.Uncolourable ck (OneMistake.bases ck) := Islands.uncolourable_of_ks ck_isKS
theorem pe_uncol : Islands.Uncolourable pe (OneMistake.bases pe) := Islands.uncolourable_of_ks pe_isKS

end Rows

end FrameCover
