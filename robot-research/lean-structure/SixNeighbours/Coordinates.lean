import SixNeighbours.Words
import FifthNeighbour.Main

/-! Section 1: the five bases in coordinates, with one more horizontal `s`.  Without `s` and without the other bases, the rays are those of
`FifthNeighbour.Conf`. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches FifthNeighbour

set_option linter.unusedSectionVars false

namespace SixNeighbours

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E}

/-- Two groups with one ray in each quadrant, and no horizontals besides their four, in coordinates (the second half of the proof of
`FifthNeighbour.exists_conf`: it does not use that the pole cannot be zero). -/
theorem conf_of (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (AX : Axes p a b) {h h' k k' u w : V} (hh : Horizontal x p h)
    (hh' : Horizontal x p h') (m : Orth x h h') (hk : Horizontal x p k) (hk' : Horizontal x p k') (m' : Orth x k k')
    (nm : ¬Mates x p h k) (only4 : ∀ s, Horizontal x p s → s = h ∨ s = h' ∨ s = k ∨ s = k') (au : Active x p u) (aw : Active x p w)
    (o1 : Orth x h u) (o1' : Orth x k w) (ng : ¬SameGroup x p u w) (r0 : angle p a b (x u) = 0) (hu : mult x T p u = 2)
    (hw : mult x T p w = 2) {X Y : ZMod 4 → V} (X1 : ∀ i, SameGroup x p u (X i)) (X2 : ∀ i, quadrant p a b (x (X i)) = i) (X3 : X 0 = u)
    (X4 : ∀ i, i ≠ 0 → mult x T p (X i) = 1) (X5 : ∀ t ∈ untouched x T p, ∃ i, X i ∈ t) (Y1 : ∀ i, SameGroup x p w (Y i))
    (Y2 : ∀ i, quadrant p a b (x (Y i)) = i) (Y3 : Y (quadrant p a b (x w)) = w)
    (Y4 : ∀ i, i ≠ quadrant p a b (x w) → mult x T p (Y i) = 1) (Y5 : ∀ t ∈ untouched x T p, ∃ i, Y i ∈ t) :
    ∃ a b h h' k k' X Y A g D, Conf x T p a b h h' k k' X Y A g D := by
  have hhm : Mates x p h h' := ⟨hh, hh', Or.inr m⟩
  have hkm : Mates x p k k' := ⟨hk, hk', Or.inr m'⟩
  have aX : ∀ i, Active x p (X i) := fun i => (X1 i).2.1
  have aY : ∀ i, Active x p (Y i) := fun i => (Y1 i).2.1
  set ρ := angle p a b (x w) with hρ
  -- the two groups have different angles
  have g1 := (geo_right hx hp AX hh (Or.inr au) o1).2
  have g2 := (geo_right hx hp AX hk (Or.inr aw) o1').2
  have ρ0 : 0 < ρ := by
    refine lt_of_le_of_ne (slope_form hp AX aw.1 aw.2).1 fun e => nm (mates_of_angle hx hp AX hh hk ?_)
    rw [g1, g2, r0, e]
  have fX : ∀ i, ∃ P : ℝ, 0 < P ∧ slope p a b (x (X i)) = rot i (P, 0) := by
    intro i
    obtain ⟨-, P, hP, e⟩ := slope_form hp AX (aX i).1 (aX i).2
    rw [X2, ← angle_group hx hp AX (X1 i), r0, zero_mul] at e
    exact ⟨P, hP, e⟩
  have fY : ∀ i, ∃ P : ℝ, 0 < P ∧ slope p a b (x (Y i)) = rot i (P, ρ * P) := by
    intro i
    obtain ⟨-, P, hP, e⟩ := slope_form hp AX (aY i).1 (aY i).2
    rw [Y2, ← angle_group hx hp AX (Y1 i)] at e
    exact ⟨P, hP, e⟩
  choose P P0 hP using fX
  choose G G0 hG using fY
  -- the horizontals
  have nz : ∀ {s}, Horizontal x p s → flat a b (x s) ≠ 0 := fun hs => flat_ne hx hp AX hs
  have Fh : ∃ r : ℝ, r ≠ 0 ∧ flat a b (x h) = (0, r) := by
    have e := (flat_iff hp AX hh au).1 o1
    rw [← X3, hP 0, rot0] at e
    have n := nz hh
    generalize flat a b (x h) = f at *
    obtain ⟨c, d⟩ := f
    simp only [dot, mul_zero, add_zero] at e
    have c0 := (mul_eq_zero.1 e).resolve_right (P0 0).ne'
    subst c0
    exact ⟨d, fun e => n (by rw [e]; rfl), rfl⟩
  have Fh' : ∃ r : ℝ, r ≠ 0 ∧ flat a b (x h') = (r, 0) := by
    obtain ⟨r, r0, er⟩ := Fh
    have e := (flat_flat hp AX hh).1 m
    rw [er] at e
    have n := nz hh'
    generalize flat a b (x h') = f at *
    obtain ⟨c, d⟩ := f
    simp only [dot, zero_mul, zero_add] at e
    have c0 := (mul_eq_zero.1 e).resolve_left r0
    subst c0
    exact ⟨c, fun e => n (by rw [e]; rfl), rfl⟩
  -- two forms of a horizontal ray of the second pair
  have turnE : ∀ s s', Horizontal x p s → Horizontal x p s' → Orth x s s' →
      (∃ r : ℝ, r ≠ 0 ∧ flat a b (x s) = (-r, r * (1 / ρ))) → ∃ r : ℝ, r ≠ 0 ∧ flat a b (x s') = (r * (1 / ρ), r) := by
    rintro s s' hs hs' o ⟨r, r0, er⟩
    have e := (flat_flat hp AX hs).1 o
    rw [er] at e
    have n := nz hs'
    generalize flat a b (x s') = f at *
    obtain ⟨c, d⟩ := f
    simp only [dot] at e
    have : c = d * (1 / ρ) := by apply mul_left_cancel₀ r0; linear_combination -e
    refine ⟨d, ?_, by rw [this]⟩
    rintro rfl; exact n (by rw [this, zero_mul]; rfl)
  have turnO : ∀ s s', Horizontal x p s → Horizontal x p s' → Orth x s s' →
      (∃ r : ℝ, r ≠ 0 ∧ flat a b (x s) = (r * (1 / ρ), r)) → ∃ r : ℝ, r ≠ 0 ∧ flat a b (x s') = (-r, r * (1 / ρ)) := by
    rintro s s' hs hs' o ⟨r, r0, er⟩
    have e := (flat_flat hp AX hs).1 o
    rw [er] at e
    have n := nz hs'
    generalize flat a b (x s') = f at *
    obtain ⟨c, d⟩ := f
    simp only [dot] at e
    have : d = -c * (1 / ρ) := by apply mul_left_cancel₀ r0; linear_combination e
    refine ⟨-c, ?_, by rw [this]; simp⟩
    intro e; exact n (by rw [this, neg_eq_zero.1 e]; simp)
  have Fk : (∃ r : ℝ, r ≠ 0 ∧ flat a b (x k) = (-r, r * (1 / ρ))) ∨ ∃ r : ℝ, r ≠ 0 ∧ flat a b (x k) = (r * (1 / ρ), r) := by
    have e := (flat_iff hp AX hk aw).1 o1'
    rw [← Y3, hG] at e
    have n := nz hk
    generalize flat a b (x k) = f at *
    obtain ⟨c, d⟩ := f
    generalize quadrant p a b (x w) = j at *
    have gj := (G0 j).ne'
    have E : c + d * ρ = 0 → ∃ r : ℝ, r ≠ 0 ∧ ((c, d) : ℝ × ℝ) = (-r, r * (1 / ρ)) := by
      intro e
      have : c = -(d * ρ) := by linarith
      refine ⟨d * ρ, fun e' => n ?_, by rw [this]; congr 1; field_simp⟩
      have d0 := (mul_eq_zero.1 e').resolve_right ρ0.ne'
      rw [this, d0]; simp
    have O : d = c * ρ → ∃ r : ℝ, r ≠ 0 ∧ ((c, d) : ℝ × ℝ) = (r * (1 / ρ), r) := by
      intro e
      refine ⟨d, ?_, by rw [e]; congr 1; field_simp⟩
      rintro rfl
      have c0 := (mul_eq_zero.1 e.symm).resolve_right ρ0.ne'
      exact n (by rw [c0]; rfl)
    rcases four j with rfl | rfl | rfl | rfl
    · rw [rot0] at e; simp only [dot] at e
      exact Or.inl (E (by apply mul_right_cancel₀ gj; linear_combination e))
    · rw [rot1] at e; simp only [dot] at e
      exact Or.inr (O (by apply mul_right_cancel₀ gj; linear_combination e))
    · rw [rot2] at e; simp only [dot] at e
      exact Or.inl (E (by apply mul_right_cancel₀ gj; linear_combination -e))
    · rw [rot3] at e; simp only [dot] at e
      exact Or.inr (O (by apply mul_right_cancel₀ gj; linear_combination -e))
  obtain ⟨k₁, k₂, hk1, hk2, mk, onlyk, Fk1, Fk2⟩ : ∃ k₁ k₂, Horizontal x p k₁ ∧ Horizontal x p k₂ ∧ Orth x k₁ k₂ ∧
      (∀ s, Horizontal x p s → s = h ∨ s = h' ∨ s = k₁ ∨ s = k₂) ∧
      (∃ r : ℝ, r ≠ 0 ∧ flat a b (x k₁) = (-r, r * (1 / ρ))) ∧ ∃ r : ℝ, r ≠ 0 ∧ flat a b (x k₂) = (r * (1 / ρ), r) := by
    rcases Fk with F | F
    · exact ⟨k, k', hk, hk', m', only4, F, turnE k k' hk hk' m' F⟩
    · exact ⟨k', k, hk', hk, osymm m', fun s hs => by rcases only4 s hs with e | e | e | e <;> simp [e], turnO k k' hk hk' m' F, F⟩
  have sgX : ∀ i i', SameGroup x p (X i) (X i') := fun i i' => SameGroup.trans hx hp (X1 i).symm (X1 i')
  have sgY : ∀ i i', SameGroup x p (Y i) (Y i') := fun i i' => SameGroup.trans hx hp (Y1 i).symm (Y1 i')
  refine ⟨a, b, h, h', k₁, k₂, X, Y, fun i => 1 / P i, fun j => ρ * G j, 1 / ρ, ⟨AX, ⟨hh, hh', hk1, hk2⟩, ⟨m, mk⟩, onlyk, Fh, Fh', Fk1, Fk2,
    by positivity, fun i => one_div_pos.2 (P0 i), fun j => mul_pos ρ0 (G0 j), aX, aY, ?_, ?_, ?_, ?_, ?_, ?_, X4, ?_⟩⟩
  · intro i; rw [hP, one_div_one_div]
  · intro j; rw [hG]; congr 2; field_simp
  · intro t ht i i' h1 h2
    rw [← X2 i, ← X2 i', one_per_base hx hT hp ht h1 h2 (sgX i i')]
  · intro t ht i i' h1 h2
    rw [← Y2 i, ← Y2 i', one_per_base hx hT hp ht h1 h2 (sgY i i')]
  · intro t ht
    obtain ⟨i, hi⟩ := X5 t ht
    obtain ⟨j, hj⟩ := Y5 t ht
    have ht' := hT t (mem_untouched.1 ht).1
    have nij : X i ≠ Y j := by
      intro e
      exact ng (SameGroup.trans hx hp (X1 i) (e ▸ (Y1 j).symm))
    have third : ∀ c, X i ≠ c → Y j ≠ c → c ∈ t → Lonely x p c := by
      intro c n1 n2 hc s hs o
      have ac := active_of_untouched hx hT ht hc
      have : c ∈ around x p h ∨ c ∈ around x p k := by
        rcases only4 s hs with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨ac, _, Mates.refl hs, o⟩
        · exact Or.inl ⟨ac, _, hhm, o⟩
        · exact Or.inr ⟨ac, _, Mates.refl hs, o⟩
        · exact Or.inr ⟨ac, _, hkm, o⟩
      rcases this with h | h
      · exact n1 (one_per_base hx hT hp ht hi hc (SameGroup.trans hx hp (X1 i).symm ((group_eq_around hx hp hh au o1 c).2 h)))
      · exact n2 (one_per_base hx hT hp ht hj hc (SameGroup.trans hx hp (Y1 j).symm ((group_eq_around hx hp hk aw o1' c).2 h)))
    obtain ⟨c, d, h1, h2, h3, rfl⟩ := tri_mem ht' hi
    have hj' := hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj'
    rcases hj' with e | e | e
    · exact absurd e.symm nij
    · subst e
      exact ⟨i, j, d, rfl, h1.2, h2.2, h3.2, third d h2.1 h3.1 (by simp), active_of_untouched hx hT ht (by simp)⟩
    · subst e
      exact ⟨i, j, c, by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h2.2, h1.2, osymm h3.2,
        third c h1.1 h3.1.symm (by simp), active_of_untouched hx hT ht (by simp)⟩
  · rw [X3]; exact hu
  · intro j
    by_cases c : j = quadrant p a b (x w)
    · rw [c, Y3, hw]; norm_num
    · rw [Y4 j c]; norm_num

end SixNeighbours
