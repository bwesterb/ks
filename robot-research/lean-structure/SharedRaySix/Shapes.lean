import SharedRaySix.Labels
import SharedRaySix.Steps

/-! The relation `Same`, the two symmetries of the cycle, and integer coordinates of the four arrangements. -/

open scoped InnerProductSpace
open TriangleRules SevenAndThree

namespace SharedRaySix

theorem SameLines.refl (f : Fin 3 → E) : SameLines f f := ⟨1, fun a => ⟨1, one_ne_zero, by simp⟩⟩

theorem SameLines.trans {f g k : Fin 3 → E} (h1 : SameLines f g) (h2 : SameLines g k) : SameLines f k := by
  obtain ⟨τ, h1⟩ := h1
  obtain ⟨τ', h2⟩ := h2
  refine ⟨τ.trans τ', fun a => ?_⟩
  obtain ⟨r, hr, e⟩ := h1 a
  obtain ⟨r', hr', e'⟩ := h2 (τ a)
  exact ⟨r * r', mul_ne_zero hr hr', by rw [e, e', smul_smul]; rfl⟩

theorem SameLines.symm {f g : Fin 3 → E} (h1 : SameLines f g) : SameLines g f := by
  obtain ⟨τ, h1⟩ := h1
  refine ⟨τ.symm, fun a => ?_⟩
  obtain ⟨r, hr, e⟩ := h1 (τ.symm a)
  exact ⟨r⁻¹, inv_ne_zero hr, by rw [e, smul_smul, inv_mul_cancel₀ hr, one_smul, Equiv.apply_symm_apply]⟩

theorem SameLines.map {f g : Fin 3 → E} (h1 : SameLines f g) (U : E ≃ₗᵢ[ℝ] E) :
    SameLines (fun a => U (f a)) (fun a => U (g a)) := by
  obtain ⟨τ, h1⟩ := h1
  refine ⟨τ, fun a => ?_⟩
  obtain ⟨r, hr, e⟩ := h1 a
  exact ⟨r, hr, by simp only [e, map_smul]⟩

theorem SameLines.meet {f g f' g' : Fin 3 → E} (h1 : SameLines f f') (h2 : SameLines g g')
    (h : ∃ a b, ⟪f a, g b⟫_ℝ = 0) : ∃ a b, ⟪f' a, g' b⟫_ℝ = 0 := by
  obtain ⟨τ, h1⟩ := h1
  obtain ⟨τ', h2⟩ := h2
  obtain ⟨a, b, h⟩ := h
  obtain ⟨r, hr, e⟩ := h1 a
  obtain ⟨r', hr', e'⟩ := h2 b
  rw [e, e', inner_smul_left, inner_smul_right] at h
  simp only [conj_trivial, mul_eq_zero, hr, hr', false_or] at h
  exact ⟨_, _, h⟩

theorem Same.trans {A B A' B' A'' B'' : Fin 3 → E} {C C' C'' : Fin 4 → Fin 3 → E}
    (h1 : Same A B C A' B' C') (h2 : Same A' B' C' A'' B'' C'') : Same A B C A'' B'' C'' := by
  obtain ⟨U, σ, h, hC⟩ := h1
  obtain ⟨U', σ', h', hC'⟩ := h2
  refine ⟨U'.trans U, σ.trans σ', ?_, fun i => (hC i).trans ((hC' (σ i)).map U)⟩
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h' with ⟨a', b'⟩ | ⟨a', b'⟩
  · exact Or.inl ⟨a.trans (a'.map U), b.trans (b'.map U)⟩
  · exact Or.inr ⟨a.trans (a'.map U), b.trans (b'.map U)⟩
  · exact Or.inr ⟨a.trans (b'.map U), b.trans (a'.map U)⟩
  · exact Or.inl ⟨a.trans (b'.map U), b.trans (a'.map U)⟩

theorem Same.symm {A B A' B' : Fin 3 → E} {C C' : Fin 4 → Fin 3 → E}
    (h1 : Same A B C A' B' C') : Same A' B' C' A B C := by
  obtain ⟨U, σ, h, hC⟩ := h1
  have back : ∀ {f g : Fin 3 → E}, SameLines f (fun a => U (g a)) → SameLines g (fun a => U.symm (f a)) :=
    fun {f g} h => by have := h.symm.map U.symm; simpa using this
  refine ⟨U.symm, σ.symm, ?_, fun i => ?_⟩
  · rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨back a, back b⟩
    · exact Or.inr ⟨back b, back a⟩
  · have := back (hC (σ.symm i)); simpa using this

/-- Lines given ray by ray, in the given order. -/
theorem sameLines_of {f g : Fin 3 → E} (h : ∀ a, ∃ r : ℝ, r ≠ 0 ∧ f a = r • g a) : SameLines f g := ⟨1, h⟩

@[simp] theorem vec_0 (p q r : ℝ) : vec p q r 0 = p := by simp [vec]
@[simp] theorem vec_1 (p q r : ℝ) : vec p q r 1 = q := by simp [vec]
@[simp] theorem vec_2 (p q r : ℝ) : vec p q r 2 = r := by simp [vec]

theorem vec_eta (v : E) : v = vec (v 0) (v 1) (v 2) := ext3 (by simp) (by simp) (by simp)

theorem smul_vec (c p q r : ℝ) : c • vec p q r = vec (c * p) (c * q) (c * r) := by
  apply ext3 <;> simp

theorem inner_vec (p q r p' q' r' : ℝ) : ⟪vec p q r, vec p' q' r'⟫_ℝ = p * p' + q * q' + r * r' := by
  rw [inner_eq3]; simp

theorem vec_congr {p q r p' q' r' : ℝ} (h0 : p = p') (h1 : q = q') (h2 : r = r') : vec p q r = vec p' q' r' := by
  rw [h0, h1, h2]

theorem ortho3 {u v w : E} (h0 : ⟪u, u⟫_ℝ = 1) (h1 : ⟪v, v⟫_ℝ = 1) (h2 : ⟪w, w⟫_ℝ = 1) (h01 : ⟪u, v⟫_ℝ = 0)
    (h02 : ⟪u, w⟫_ℝ = 0) (h12 : ⟪v, w⟫_ℝ = 0) : Orthonormal ℝ ![u, v, w] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · exact h0
  · exact h01
  · exact h02
  · exact (real_inner_comm _ _).trans h01
  · exact h1
  · exact h12
  · exact (real_inner_comm _ _).trans h02
  · exact (real_inner_comm _ _).trans h12
  · exact h2

/-- The rows of the quarter turn. -/
theorem exists_turn : ∃ U : E ≃ₗᵢ[ℝ] E, ∀ p q r, U (vec p q r) = vec (-q) p r := by
  obtain ⟨U, hU⟩ := of_rows ![vec 0 (-1) 0, vec 1 0 0, vec 0 0 1] (by
    apply ortho3 <;> rw [inner_vec] <;> norm_num)
  refine ⟨U, fun p q r => ?_⟩
  apply ext3 <;> rw [hU] <;> simp [inner_vec]

/-- Exchange of the first two coordinates. -/
theorem exists_flip : ∃ U : E ≃ₗᵢ[ℝ] E, ∀ v, U v 0 = v 1 ∧ U v 1 = v 0 ∧ U v 2 = v 2 := by
  obtain ⟨U, hU⟩ := of_rows ![vec 0 1 0, vec 1 0 0, vec 0 0 1] (by
    apply ortho3 <;> rw [inner_vec] <;> norm_num)
  refine ⟨U, fun v => ⟨?_, ?_, ?_⟩⟩ <;> rw [hU] <;> rw [vec_eta v] <;> simp [inner_vec]

/-- The reflection that exchanges `(1, 0)` and `(1, h) / k`, `k² = 1 + h²`. -/
theorem exists_reflect {h k : ℝ} (hk : 0 < k) (e : k ^ 2 = 1 + h ^ 2) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ p q r, U (vec p q r) = vec ((p + h * q) / k) ((h * p - q) / k) r := by
  have hk' := hk.ne'
  obtain ⟨U, hU⟩ := of_rows ![vec (1 / k) (h / k) 0, vec (h / k) (-1 / k) 0, vec 0 0 1] (by
    apply ortho3 <;> rw [inner_vec] <;> field_simp <;> linarith)
  refine ⟨U, fun p q r => ?_⟩
  apply ext3 <;> rw [hU] <;> simp [inner_vec] <;> ring

theorem perm_fin4 (f : Fin 4 → Fin 4) (h : Function.Injective f) : ∃ σ : Equiv.Perm (Fin 4), ∀ i, σ i = f i :=
  ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 h), fun _ => rfl⟩

/-- The figure with parameters `h; x, y, z, w` is arrangement `k` for some `k`. -/
def Good (h x y z w : ℝ) : Prop :=
  ∃ k, Same axes (second h) (four h x y z w) axes (second (slope k)) (further k)

theorem swap01 {f g : Fin 3 → E} (h0 : ∃ r : ℝ, r ≠ 0 ∧ f 0 = r • g 1) (h1 : ∃ r : ℝ, r ≠ 0 ∧ f 1 = r • g 0)
    (h2 : ∃ r : ℝ, r ≠ 0 ∧ f 2 = r • g 2) : SameLines f g := by
  refine ⟨Equiv.swap 0 1, fun a => ?_⟩
  fin_cases a
  · simpa using h0
  · simpa using h1
  · have : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    show ∃ r : ℝ, r ≠ 0 ∧ f 2 = r • g (Equiv.swap (0 : Fin 3) 1 2)
    rw [this]; exact h2

/-- The quarter turn. -/
theorem good_turn {h x y z w : ℝ} (g : Good h w x y z) : Good h x y z w := by
  obtain ⟨k, g⟩ := g
  refine ⟨k, Same.trans ?_ g⟩
  obtain ⟨U, hU⟩ := exists_turn
  -- `U` takes the figure `x y z w` to the figure `w x y z`
  apply Same.symm
  obtain ⟨σ, hσ⟩ := perm_fin4 ![3, 0, 1, 2] (by decide)
  refine ⟨U, σ, Or.inl ⟨swap01 ⟨-1, by norm_num, ?_⟩ ⟨1, by norm_num, ?_⟩ ⟨1, by norm_num, ?_⟩,
    swap01 ⟨-1, by norm_num, ?_⟩ ⟨1, by norm_num, ?_⟩ ⟨1, by norm_num, ?_⟩⟩, fun i => ?_⟩
  iterate 6
    · change vec _ _ _ = _ • U (vec _ _ _)
      rw [hU, smul_vec]; apply vec_congr <;> ring
  rw [hσ]
  fin_cases i <;> refine sameLines_of fun a => ?_ <;> fin_cases a
  · refine ⟨-1, by norm_num, ?_⟩
    change vec _ _ _ = _ • U (vec _ _ _)
    rw [hU, smul_vec]; apply vec_congr <;> ring
  · refine ⟨1, by norm_num, ?_⟩
    change vec _ _ _ = _ • U (vec _ _ _)
    rw [hU, smul_vec]; apply vec_congr <;> ring
  · refine ⟨-1, by norm_num, ?_⟩
    change vec _ _ _ = _ • U (vec _ _ _)
    rw [hU, smul_vec]; apply vec_congr <;> ring
  · refine ⟨1, by norm_num, ?_⟩
    change vec _ _ _ = _ • U (vec _ _ _)
    rw [hU, smul_vec]; apply vec_congr <;> ring
  · refine ⟨1, by norm_num, ?_⟩
    change vec _ _ _ = _ • U (vec _ _ _)
    rw [hU, smul_vec]; apply vec_congr <;> ring
  · refine ⟨1, by norm_num, ?_⟩
    change vec _ _ _ = _ • U (vec _ _ _)
    rw [hU, smul_vec]; apply vec_congr <;> ring
  · refine ⟨-1, by norm_num, ?_⟩
    change vec _ _ _ = _ • U (vec _ _ _)
    rw [hU, smul_vec]; apply vec_congr <;> ring
  · refine ⟨1, by norm_num, ?_⟩
    change vec _ _ _ = _ • U (vec _ _ _)
    rw [hU, smul_vec]; apply vec_congr <;> ring
  · refine ⟨-1, by norm_num, ?_⟩
    change vec _ _ _ = _ • U (vec _ _ _)
    rw [hU, smul_vec]; apply vec_congr <;> ring
  · refine ⟨1, by norm_num, ?_⟩
    change vec _ _ _ = _ • U (vec _ _ _)
    rw [hU, smul_vec]; apply vec_congr <;> ring
  · refine ⟨1, by norm_num, ?_⟩
    change vec _ _ _ = _ • U (vec _ _ _)
    rw [hU, smul_vec]; apply vec_congr <;> ring
  · refine ⟨1, by norm_num, ?_⟩
    change vec _ _ _ = _ • U (vec _ _ _)
    rw [hU, smul_vec]; apply vec_congr <;> ring

/-- The exchange of `A` and `B`: magnitudes `1 / (k x)` in the reverse order. -/
theorem good_reflect {h k x y z w : ℝ} (hk : 0 < k) (e : k ^ 2 = 1 + h ^ 2) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hw : 0 < w) (g : Good h (1 / (k * x)) (1 / (k * w)) (1 / (k * z)) (1 / (k * y))) :
    Good h x y z w := by
  obtain ⟨j, g⟩ := g
  refine ⟨j, Same.trans ?_ g⟩
  obtain ⟨U, hU⟩ := exists_reflect hk e
  have hk' := hk.ne'
  have hx' := hx.ne'
  have hy' := hy.ne'
  have hz' := hz.ne'
  have hw' := hw.ne'
  obtain ⟨σ, hσ⟩ := perm_fin4 ![0, 3, 2, 1] (by decide)
  -- the two kinds of bases, for a parameter `t` of either sign
  have b0 : ∀ t t' : ℝ, t ≠ 0 → k * t * t' = 1 → SameLines (base0 h t) (fun a => U (base0 h t' a)) := by
    intro t t' ht p
    have q : t' = 1 / (k * t) := by field_simp; linarith
    apply swap01
    · refine ⟨-t, by simpa using ht, ?_⟩
      show vec 0 1 t = -t • U (vec (-(h * t')) t' (-1))
      rw [hU, smul_vec]
      apply vec_congr
      · ring
      · field_simp; linear_combination (t * t') * e - k * p
      · ring
    · refine ⟨-(k * t), by simp [hk', ht], ?_⟩
      show vec (-(h * t)) t (-1) = -(k * t) • U (vec 0 1 t')
      rw [hU, smul_vec]
      apply vec_congr
      · field_simp; ring
      · field_simp; ring
      · linear_combination p
    · refine ⟨k * t ^ 2, by positivity, ?_⟩
      show vec (-1 - t ^ 2) (-(h * t ^ 2)) (h * t) = (k * t ^ 2) • U (vec (-1 - t' ^ 2) (-(h * t' ^ 2)) (h * t'))
      rw [hU, smul_vec]
      apply vec_congr
      · field_simp; linear_combination (k * t * t' + 1) * p - t ^ 2 * t' ^ 2 * e
      · field_simp; ring
      · linear_combination (-h * t) * p
  have b1 : ∀ t t' : ℝ, t ≠ 0 → k * t * t' = -1 → SameLines (base1 h t) (fun a => U (base1 h t' a)) := by
    intro t t' ht p
    apply swap01
    · refine ⟨-t, by simpa using ht, ?_⟩
      show vec (-1) 0 t = -t • U (vec (-t') (-(h * t')) (-1))
      rw [hU, smul_vec]
      apply vec_congr
      · field_simp; linear_combination (t * t') * e - k * p
      · ring
      · ring
    · refine ⟨k * t, by simp [hk', ht], ?_⟩
      show vec (-t) (-(h * t)) (-1) = (k * t) • U (vec (-1) 0 t')
      rw [hU, smul_vec]
      apply vec_congr
      · field_simp; ring
      · field_simp; ring
      · linear_combination -p
    · refine ⟨-(k * t ^ 2), by simp [hk', ht], ?_⟩
      show vec (h * t ^ 2) (-1 - t ^ 2) (h * t) = -(k * t ^ 2) • U (vec (h * t' ^ 2) (-1 - t' ^ 2) (h * t'))
      rw [hU, smul_vec]
      apply vec_congr
      · field_simp; ring
      · field_simp; linear_combination (k * t * t' - 1) * p - t ^ 2 * t' ^ 2 * e
      · linear_combination (h * t) * p
  refine ⟨U, σ, Or.inr ⟨sameLines_of fun a => ?_, sameLines_of fun a => ?_⟩, fun i => ?_⟩
  · fin_cases a
    · refine ⟨1 / k, by positivity, ?_⟩
      show vec 1 0 0 = (1 / k) • U (vec 1 h 0)
      rw [hU, smul_vec]
      apply vec_congr <;> field_simp <;> linarith
    · refine ⟨-1 / k, by simp [hk'], ?_⟩
      show vec 0 1 0 = (-1 / k) • U (vec (-h) 1 0)
      rw [hU, smul_vec]
      apply vec_congr <;> field_simp <;> linarith
    · refine ⟨1, one_ne_zero, ?_⟩
      show vec 0 0 1 = (1 : ℝ) • U (vec 0 0 1)
      rw [hU, smul_vec]
      apply vec_congr <;> simp
  · fin_cases a
    · refine ⟨k, hk', ?_⟩
      show vec 1 h 0 = k • U (vec 1 0 0)
      rw [hU, smul_vec]
      apply vec_congr <;> field_simp <;> ring
    · refine ⟨-k, by simp [hk'], ?_⟩
      show vec (-h) 1 0 = -k • U (vec 0 1 0)
      rw [hU, smul_vec]
      apply vec_congr <;> field_simp <;> ring
    · refine ⟨1, one_ne_zero, ?_⟩
      show vec 0 0 1 = (1 : ℝ) • U (vec 0 0 1)
      rw [hU, smul_vec]
      apply vec_congr <;> simp
  · rw [hσ]
    fin_cases i
    · exact b0 x _ hx' (by field_simp)
    · exact b1 y _ hy' (by field_simp)
    · exact b0 (-z) _ (by simp [hz']) (by field_simp)
    · exact b1 (-w) _ (by simp [hw']) (by field_simp)

end SharedRaySix
