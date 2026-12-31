import FourTiesColour.All_l10
import FourTiesColour.All_l11
import FourTiesColour.All_l20
import FourTiesColour.All_l21
import FourTiesColour.All_l22
import FourTiesColour.All_l30
import FourTiesColour.All_l31
import FourTiesColour.All_l32
import FourTiesColour.All_l40
import FourTiesColour.All_l41
import FourTiesColour.All_l50
import FourTiesColour.All_w10
import FourTiesColour.All_w11
import FourTiesColour.All_w20
import FourTiesColour.All_w21
import FourTiesColour.All_w22
import FourTiesColour.All_w30
import FourTiesColour.All_w31
import FourTiesColour.All_w40
import FourTiesColour.All_c10
import FourTiesColour.All_c11
import FourTiesColour.All_c20
import FourTiesColour.All_c21
import FourTiesColour.All_c22
import FourTiesColour.All_c30
import FourTiesColour.All_c31
import FourTiesColour.All_c40
import FourTiesColour.Bounds

/-!
# The local bounds of section 2, without hypotheses
-/

open Classical

namespace FourTiesColour

theorem cnt_le {m : ℕ} (s : Fin m → Bool) : cnt s ≤ m := by
  unfold cnt; exact (Finset.card_filter_le _ _).trans (by simp)

theorem wing_bound (m : ℕ) (s : Fin m → Bool) (h1 : 1 ≤ m) (h2 : m + cnt s ≤ 4) : PrivateBound (1000 / 953) s (capW m (cnt s)) := by
  have h3 := cnt_le s
  obtain ⟨q, hq⟩ : ∃ q, cnt s = q := ⟨_, rfl⟩
  rw [hq] at h2 h3 ⊢
  have hm : m ≤ 4 := by omega
  have c : (m = 1 ∧ q = 0) ∨ (m = 1 ∧ q = 1) ∨ (m = 2 ∧ q = 0) ∨ (m = 2 ∧ q = 1) ∨ (m = 2 ∧ q = 2) ∨ (m = 3 ∧ q = 0) ∨ (m = 3 ∧ q = 1) ∨ (m = 4 ∧ q = 0) := by omega
  rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show capW 1 0 = ((133300 : ℕ) : ℤ) by norm_num [capW], Int.cast_natCast]
    exact priv (t := w10) [false] hq d_W (by decide +kernel) rfl w10_ok (by decide +kernel) rfl rfl rfl rfl rfl
  · rw [show capW 1 1 = ((223150 : ℕ) : ℤ) by norm_num [capW], Int.cast_natCast]
    exact priv (t := w11) [true] hq d_W (by decide +kernel) rfl w11_ok (by decide +kernel) rfl rfl rfl rfl rfl
  · rw [show capW 2 0 = ((256800 : ℕ) : ℤ) by norm_num [capW], Int.cast_natCast]
    exact priv (t := w20) [false] hq d_W (by decide +kernel) rfl w20_ok (by decide +kernel) rfl rfl rfl rfl rfl
  · rw [show capW 2 1 = ((346650 : ℕ) : ℤ) by norm_num [capW], Int.cast_natCast]
    exact priv (t := w21) [true, false] hq d_W (by decide +kernel) rfl w21_ok (by decide +kernel) rfl rfl rfl rfl rfl
  · rw [show capW 2 2 = ((436500 : ℕ) : ℤ) by norm_num [capW], Int.cast_natCast]
    exact priv (t := w22) [true] hq d_W (by decide +kernel) rfl w22_ok (by decide +kernel) rfl rfl rfl rfl rfl
  · rw [show capW 3 0 = ((285300 : ℕ) : ℤ) by norm_num [capW], Int.cast_natCast]
    exact priv (t := w30) [false] hq d_W (by decide +kernel) rfl w30_ok (by decide +kernel) rfl rfl rfl rfl rfl
  · rw [show capW 3 1 = ((375150 : ℕ) : ℤ) by norm_num [capW], Int.cast_natCast]
    exact priv (t := w31) [true, false] hq d_W (by decide +kernel) rfl w31_ok (by decide +kernel) rfl rfl rfl rfl rfl
  · rw [show capW 4 0 = ((313800 : ℕ) : ℤ) by norm_num [capW], Int.cast_natCast]
    exact priv (t := w40) [false] hq d_W (by decide +kernel) rfl w40_ok (by decide +kernel) rfl rfl rfl rfl rfl

theorem loose_bound (m : ℕ) (s : Fin m → Bool) (h1 : 1 ≤ m) (h2 : m + cnt s ≤ 5) : PrivateBound 1 s (capL m (cnt s)) := by
  have h3 := cnt_le s
  obtain ⟨q, hq⟩ : ∃ q, cnt s = q := ⟨_, rfl⟩
  rw [hq] at h2 h3 ⊢
  have hm : m ≤ 5 := by omega
  have c : (m = 1 ∧ q = 0) ∨ (m = 1 ∧ q = 1) ∨ (m = 2 ∧ q = 0) ∨ (m = 2 ∧ q = 1) ∨ (m = 2 ∧ q = 2) ∨ (m = 3 ∧ q = 0) ∨ (m = 3 ∧ q = 1) ∨ (m = 3 ∧ q = 2) ∨ (m = 4 ∧ q = 0) ∨ (m = 4 ∧ q = 1) ∨ (m = 5 ∧ q = 0) := by omega
  rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show capL 1 0 = ((159700 : ℕ) : ℤ) by norm_num [capL], Int.cast_natCast]
    exact priv (t := l10) [false] hq d_L (by decide +kernel) rfl l10_ok (by decide +kernel) rfl rfl rfl rfl rfl
  · rw [show capL 1 1 = ((253200 : ℕ) : ℤ) by norm_num [capL], Int.cast_natCast]
    exact priv (t := l11) [true] hq d_L (by decide +kernel) rfl l11_ok (by decide +kernel) rfl rfl rfl rfl rfl
  · rw [show capL 2 0 = ((295750 : ℕ) : ℤ) by norm_num [capL], Int.cast_natCast]
    exact priv (t := l20) [false] hq d_L (by decide +kernel) rfl l20_ok (by decide +kernel) rfl rfl rfl rfl rfl
  · rw [show capL 2 1 = ((389250 : ℕ) : ℤ) by norm_num [capL], Int.cast_natCast]
    exact priv (t := l21) [true, false] hq d_L (by decide +kernel) rfl l21_ok (by decide +kernel) rfl rfl rfl rfl rfl
  · rw [show capL 2 2 = ((482750 : ℕ) : ℤ) by norm_num [capL], Int.cast_natCast]
    exact priv (t := l22) [true] hq d_L (by decide +kernel) rfl l22_ok (by decide +kernel) rfl rfl rfl rfl rfl
  · rw [show capL 3 0 = ((336800 : ℕ) : ℤ) by norm_num [capL], Int.cast_natCast]
    exact priv (t := l30) [false] hq d_L (by decide +kernel) rfl l30_ok (by decide +kernel) rfl rfl rfl rfl rfl
  · rw [show capL 3 1 = ((430300 : ℕ) : ℤ) by norm_num [capL], Int.cast_natCast]
    exact priv (t := l31) [true, false] hq d_L (by decide +kernel) rfl l31_ok (by decide +kernel) rfl rfl rfl rfl rfl
  · rw [show capL 3 2 = ((523800 : ℕ) : ℤ) by norm_num [capL], Int.cast_natCast]
    exact priv (t := l32) [true, false] hq d_L (by decide +kernel) rfl l32_ok (by decide +kernel) rfl rfl rfl rfl rfl
  · rw [show capL 4 0 = ((377850 : ℕ) : ℤ) by norm_num [capL], Int.cast_natCast]
    exact priv (t := l40) [false] hq d_L (by decide +kernel) rfl l40_ok (by decide +kernel) rfl rfl rfl rfl rfl
  · rw [show capL 4 1 = ((471350 : ℕ) : ℤ) by norm_num [capL], Int.cast_natCast]
    exact priv (t := l41) [true, false] hq d_L (by decide +kernel) rfl l41_ok (by decide +kernel) rfl rfl rfl rfl rfl
  · rw [show capL 5 0 = ((418900 : ℕ) : ℤ) by norm_num [capL], Int.cast_natCast]
    exact priv (t := l50) [false] hq d_L (by decide +kernel) rfl l50_ok (by decide +kernel) rfl rfl rfl rfl rfl

theorem centre_bound (m : ℕ) (s : Fin m → Bool) (h1 : 1 ≤ m) (h2 : m + cnt s ≤ 4) : CentreBound s (capC m (cnt s)) := by
  have h3 := cnt_le s
  obtain ⟨q, hq⟩ : ∃ q, cnt s = q := ⟨_, rfl⟩
  rw [hq] at h2 h3 ⊢
  have hm : m ≤ 4 := by omega
  have c : (m = 1 ∧ q = 0) ∨ (m = 1 ∧ q = 1) ∨ (m = 2 ∧ q = 0) ∨ (m = 2 ∧ q = 1) ∨ (m = 2 ∧ q = 2) ∨ (m = 3 ∧ q = 0) ∨ (m = 3 ∧ q = 1) ∨ (m = 4 ∧ q = 0) := by omega
  rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show capC 1 0 = ((200000 : ℕ) : ℤ) by norm_num [capC], Int.cast_natCast]
    exact cent (t := c10) [false] hq rfl (by decide +kernel) rfl c10_ok (by decide +kernel) rfl rfl rfl rfl rfl
  · rw [show capC 1 1 = ((320000 : ℕ) : ℤ) by norm_num [capC], Int.cast_natCast]
    exact cent (t := c11) [true] hq rfl (by decide +kernel) rfl c11_ok (by decide +kernel) rfl rfl rfl rfl rfl
  · rw [show capC 2 0 = ((360000 : ℕ) : ℤ) by norm_num [capC], Int.cast_natCast]
    exact cent (t := c20) [false] hq rfl (by decide +kernel) rfl c20_ok (by decide +kernel) rfl rfl rfl rfl rfl
  · rw [show capC 2 1 = ((473900 : ℕ) : ℤ) by norm_num [capC], Int.cast_natCast]
    exact cent (t := c21) [true, false] hq rfl (by decide +kernel) rfl c21_ok (by decide +kernel) rfl rfl rfl rfl rfl
  · rw [show capC 2 2 = ((610000 : ℕ) : ℤ) by norm_num [capC], Int.cast_natCast]
    exact cent (t := c22) [true] hq rfl (by decide +kernel) rfl c22_ok (by decide +kernel) rfl rfl rfl rfl rfl
  · rw [show capC 3 0 = ((418200 : ℕ) : ℤ) by norm_num [capC], Int.cast_natCast]
    exact cent (t := c30) [false] hq rfl (by decide +kernel) rfl c30_ok (by decide +kernel) rfl rfl rfl rfl rfl
  · rw [show capC 3 1 = ((541750 : ℕ) : ℤ) by norm_num [capC], Int.cast_natCast]
    exact cent (t := c31) [true, false] hq rfl (by decide +kernel) rfl c31_ok (by decide +kernel) rfl rfl rfl rfl rfl
  · rw [show capC 4 0 = ((469500 : ℕ) : ℤ) by norm_num [capC], Int.cast_natCast]
    exact cent (t := c40) [false] hq rfl (by decide +kernel) rfl c40_ok (by decide +kernel) rfl rfl rfl rfl rfl

/-- **Every line of the table of section 2.** -/
theorem localBounds : LocalBounds := ⟨wing_bound, loose_bound, centre_bound⟩

end FourTiesColour
