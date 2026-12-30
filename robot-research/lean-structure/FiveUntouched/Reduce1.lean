import FiveUntouched.LeafB

/-! # All of case B from the boxes -/

namespace FiveUntouched
namespace Chk

theorem RI_unit {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : RI a (0, 1073741824) := by
  have hS := S_pos
  refine ⟨h0, by simp; positivity, ?_⟩
  show a * S ≤ (S : ℕ)
  nlinarith

theorem checkB_of_dead (hd : ∀ ch < 5, ∀ half, Dead ch half (0, 1073741824) (0, 1073741824) (0, 1073741824)) : CheckB := by
  intro c g x N N3 M hc x0 x1 h2 hM h
  by_contra hle
  have h0 := hc.pos 0; have h1 := hc.pos 1; have h2' := hc.pos 2
  have r0 : 0 < c 1 / c 0 := by positivity
  have r1 : c 1 / c 0 ≤ 1 := (div_le_one h0).2 hc.le1
  have t0 : 0 < c 2 / c 1 := by positivity
  have t1 : c 2 / c 1 ≤ 1 := (div_le_one h1).2 hc.le2
  set t := c 2 / c 1 with ht
  obtain ⟨half, hh⟩ : ∃ half : Bool, half = true ↔ c 0 = 1 / 2 := by
    by_cases h : c 0 = 1 / 2
    · exact ⟨true, by simpa using h⟩
    · exact ⟨false, by simpa using h⟩
  -- one chart
  have go : ∀ ch < 5, gof ch = g → ∀ y z : ℝ, 0 < y → 0 < z → y ≤ 1 → z ≤ 1 → (tx (· * ·) ch y z).1 = t → (tx (· * ·) ch y z).2 = x → False := by
    intro ch hch hg y z y0 z0 y1 z1 e1 e2
    subst hg
    exact hd ch hch half c x N N3 M y z ⟨hc, x1, h2, hM, h, by omega⟩ hh y0 z0 y1 z1 e1 e2
      (fun _ => RI_unit r0.le r1) (RI_unit y0.le y1) (RI_unit z0.le z1)
  have hg : g = 0 ∨ g = 1 ∨ g = 2 := (by decide : ∀ g : Fin 3, g = 0 ∨ g = 1 ∨ g = 2) g
  rcases hg with rfl | rfl | rfl
  · exact go 0 (by decide) rfl t x t0 x0 t1 x1.le rfl rfl
  · exact go 1 (by decide) rfl t x t0 x0 t1 x1.le rfl rfl
  · rcases le_total x t with k | k
    · refine go 2 (by decide) rfl t (x / t) t0 (by positivity) t1 ((div_le_one t0).2 k) rfl ?_
      show x / t * t = x; field_simp
    · rcases le_total (x * x) t with k' | k'
      · refine go 3 (by decide) rfl (x * x / t) (t / x) (by positivity) (by positivity) ((div_le_one t0).2 k') ((div_le_one x0).2 k) ?_ ?_
        · show t / x * (t / x * (x * x / t)) = t; field_simp
        · show t / x * (x * x / t) = x; field_simp
      · refine go 4 (by decide) rfl (t / (x * x)) x (by positivity) x0 ((div_le_one (by positivity)).2 k') x1.le ?_ rfl
        show t / (x * x) * (x * x) = t; field_simp

end Chk
end FiveUntouched
