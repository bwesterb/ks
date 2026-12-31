import SevenFrames.Statement
import BowTies.Space

/-!
# Contacts between bases, by hand (math-model 057e, introduction and section 2)

* `contact_unique`: at most one contact between two disjoint bases.
* `no_two_repetitions`: in a triangle of disjoint bases at most one uses the same slot twice.
* `no_square`: four bases in a cycle, each with one slot for both contacts, do not occur.
* `shared_equiv`: the three equivalent conditions for a base `I` and a pair of bases sharing the ray `v`.
-/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace SevenFrames

lemma OnRay.symm {u v : E} (hu : u ≠ 0) (h : OnRay u v) : OnRay v u := by
  obtain ⟨r, rfl⟩ := h
  have hr : r ≠ 0 := by rintro rfl; simp at hu
  exact ⟨r⁻¹, by rw [smul_smul, inv_mul_cancel₀ hr, one_smul]⟩

lemma OnRay.orth {u v w : E} (h : OnRay u v) (hv : ⟪v, w⟫_ℝ = 0) : ⟪u, w⟫_ℝ = 0 := by
  obtain ⟨r, rfl⟩ := h
  rw [real_inner_smul_left, hv, mul_zero]

lemma OnRay.trans {u v w : E} (h : OnRay u v) (h' : OnRay v w) : OnRay u w := by
  obtain ⟨r, rfl⟩ := h; obtain ⟨s, rfl⟩ := h'; exact ⟨r * s, smul_smul _ _ _⟩

lemma Apart.symm {A B : Fin 3 → E} (hB : IsBase B) (h : Apart A B) : Apart B A :=
  fun a b h' => h b a (h'.symm (hB.ne_zero a))

/-- **No quadrangle**: of four rays with `x ⟂ y ⟂ z ⟂ w ⟂ x`, two opposite ones are equal. -/
theorem no_quadrangle {x y z w : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (xy : ⟪x, y⟫_ℝ = 0) (yz : ⟪y, z⟫_ℝ = 0) (zw : ⟪z, w⟫_ℝ = 0) (wx : ⟪w, x⟫_ℝ = 0) : OnRay z x ∨ OnRay w y := by
  by_cases h : OnRay z x
  · exact Or.inl h
  · exact Or.inr (perp_unique hx hy (fun r hr => h ⟨r, hr⟩) (sym0 xy) yz wx (sym0 zw))

/-- A ray orthogonal to two rays of a base is the third ray. -/
lemma third_ray {A : Fin 3 → E} (hA : IsBase A) {v : E} {a b : Fin 3} (hab : a ≠ b)
    (h1 : ⟪v, A a⟫_ℝ = 0) (h2 : ⟪v, A b⟫_ℝ = 0) : ∃ c, c ≠ a ∧ c ≠ b ∧ OnRay v (A c) := by
  obtain ⟨c, hc1, hc2⟩ : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
    clear * -; revert a b; decide
  exact ⟨c, hc1, hc2, third (hA.ne_zero a) (hA.ne_zero b) (hA.ne_zero c) (hA.orth _ _ hab) (hA.orth _ _ hc1.symm)
    (hA.orth _ _ hc2.symm) h1 h2⟩

/-- **At most one contact between two disjoint bases.** -/
theorem contact_unique {A B : Fin 3 → E} (hA : IsBase A) (hB : IsBase B) (h : Apart A B) {a a' b b' : Fin 3}
    (h1 : ⟪A a, B b⟫_ℝ = 0) (h2 : ⟪A a', B b'⟫_ℝ = 0) : a = a' ∧ b = b' := by
  by_cases ha : a = a'
  · subst ha
    refine ⟨rfl, ?_⟩
    by_contra hb
    obtain ⟨c, -, -, hc⟩ := third_ray hB hb h1 h2
    exact h a c hc
  · exfalso
    by_cases hb : b = b'
    · subst hb
      obtain ⟨c, -, -, hc⟩ := third_ray hA ha (sym0 h1) (sym0 h2)
      exact h.symm hB b c hc
    · rcases no_quadrangle (hA.ne_zero a) (hB.ne_zero b) h1 (hB.orth b b' hb) (sym0 h2)
        (hA.orth a' a (Ne.symm ha)) with h3 | h3
      · exact h.symm hB b' a h3
      · exact h a' b h3

/-- **A triangle of disjoint bases**: if `A` and `B` both use one slot twice (`A a` for `B` and `C`, `B b` for `A` and `C`), then `C`
does too, and the three rays are a mixed triple. -/
theorem no_two_repetitions {A B C : Fin 3 → E} (hA : IsBase A) (hB : IsBase B) (hC : IsBase C)
    (hAC : Apart A C) (hBC : Apart B C) {a b c c' : Fin 3}
    (h1 : ⟪A a, B b⟫_ℝ = 0) (h2 : ⟪A a, C c⟫_ℝ = 0) (h3 : ⟪B b, C c'⟫_ℝ = 0) : c = c' := by
  by_contra hc
  rcases no_quadrangle (hA.ne_zero a) (hB.ne_zero b) h1 h3 (hC.orth c' c (Ne.symm hc)) (sym0 h2)
    with h | h
  · exact hAC.symm hC c' a h
  · exact hBC.symm hC c b h

/-- **A cycle of four bases**, opposite ones disjoint, cannot use a single slot at each base. -/
theorem no_square {A B C D : Fin 3 → E} (hA : IsBase A) (hB : IsBase B) (hC : IsBase C) (hD : IsBase D)
    (hAC : Apart A C) (hBD : Apart B D) {a b c d : Fin 3}
    (h1 : ⟪A a, B b⟫_ℝ = 0) (h2 : ⟪B b, C c⟫_ℝ = 0) (h3 : ⟪C c, D d⟫_ℝ = 0) (h4 : ⟪D d, A a⟫_ℝ = 0) : False := by
  rcases no_quadrangle (hA.ne_zero a) (hB.ne_zero b) h1 h2 h3 h4 with h | h
  · exact hAC.symm hC c a h
  · exact hBD.symm hD d b h

/-! ### A pair of bases that share a ray -/

/-- Two bases that share the rays `F f = G g` and are not the same base: no other ray of `F` is orthogonal to another ray of
`G`. -/
theorem mates_not_orth {F G : Fin 3 → E} (hF : IsBase F) (hG : IsBase G) (hne : ¬SameBase F G) {f g a b : Fin 3}
    (hs : OnRay (F f) (G g)) (ha : a ≠ f) (hb : b ≠ g) : ⟪F a, G b⟫_ℝ ≠ 0 := by
  intro h
  have key : ∀ {a b : Fin 3}, a ≠ f → b ≠ g → ⟪F a, G b⟫_ℝ = 0 → ∃ c, c ≠ g ∧ c ≠ b ∧ OnRay (F a) (G c) := by
    intro a b ha hb h
    have h1 : ⟪F a, G g⟫_ℝ = 0 := sym0 ((hs.symm (hF.ne_zero f)).orth (hF.orth f a (Ne.symm ha)))
    exact third_ray hG (Ne.symm hb) h1 h
  obtain ⟨c, hc1, hc2, hc⟩ := key ha hb h
  obtain ⟨a', ha1, ha2⟩ : ∃ a' : Fin 3, a' ≠ f ∧ a' ≠ a := by clear * -; revert a f; decide
  have h2 : ⟪F a', G c⟫_ℝ = 0 := sym0 ((hc.symm (hF.ne_zero a)).orth (hF.orth a a' (Ne.symm ha2)))
  obtain ⟨d, -, -, hd⟩ := key ha1 hc1 h2
  refine hne fun e => ?_
  have : e = f ∨ e = a ∨ e = a' := by clear * - ha ha1 ha2; revert e a a' f; decide
  rcases this with rfl | rfl | rfl
  · exact ⟨g, hs⟩
  · exact ⟨c, hc⟩
  · exact ⟨d, hd⟩

/-- **The equivalences of section 2.**  `F` and `G` share the ray `F f = G g` only; `I` is disjoint from both; the contacts are
`I i ⟂ F a` and `I i' ⟂ G b`.  Then: `F` contacts `I` through the shared ray iff `G` does iff `I` uses one slot for both. -/
theorem shared_equiv {F G I : Fin 3 → E} (hF : IsBase F) (hG : IsBase G) (hI : IsBase I) (hne : ¬SameBase F G)
    (hIF : Apart I F) (hIG : Apart I G) {f g a b i i' : Fin 3} (hs : OnRay (F f) (G g))
    (h1 : ⟪I i, F a⟫_ℝ = 0) (h2 : ⟪I i', G b⟫_ℝ = 0) : (a = f ↔ b = g) ∧ (a = f ↔ i = i') := by
  have hs' := hs.symm (hF.ne_zero f)
  have e1 : a = f → b = g ∧ i = i' := by
    rintro rfl
    have := contact_unique hI hG hIG (sym0 (hs'.orth (sym0 h1))) h2
    exact ⟨this.2.symm, this.1⟩
  have e2 : b = g → a = f ∧ i = i' := by
    rintro rfl
    have := contact_unique hI hF hIF h1 (sym0 (hs.orth (sym0 h2)))
    exact ⟨this.2, this.1⟩
  refine ⟨⟨fun h => (e1 h).1, fun h => (e2 h).1⟩, fun h => (e1 h).2, ?_⟩
  rintro rfl
  by_contra ha
  have hb : b ≠ g := fun h => ha (e2 h).1
  -- the ray `I i` and the shared ray are both orthogonal to the two different mates
  have h3 : ∀ r : ℝ, G b ≠ r • F a := by
    intro r hr
    have hr' : OnRay (G b) (F a) := ⟨r, hr⟩
    obtain ⟨c, hc1, hc2⟩ : ∃ c : Fin 3, c ≠ g ∧ c ≠ b := by clear * -; revert b g; decide
    exact mates_not_orth hF hG hne hs ha hc1 ((hr'.symm (hG.ne_zero b)).orth (hG.orth b c (Ne.symm hc2)))
  have h4 : ⟪F f, F a⟫_ℝ = 0 := hF.orth f a (Ne.symm ha)
  have h5 : ⟪F f, G b⟫_ℝ = 0 := hs.orth (hG.orth g b (Ne.symm hb))
  exact hIF i f (perp_unique (hF.ne_zero a) (hF.ne_zero f) h3 h4 h5 h1 h2)

end SevenFrames
