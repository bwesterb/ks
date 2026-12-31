import Cutting.Statement
import BowTies.Main

/-!
# The order lemma for a random subset (027b, "Angular selection"; from 044)

`S` is any set of rays, not assumed free of right angles.  If every base of `F` has a ray in `S` that is not orthogonal to `v`,
and `F` forces `v` to 0, then two disjoint bases of `F` have rays in `S`, not orthogonal to `v`, at a right angle.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace NineRequired

/-- A set of rays is a *contact* of the bases `A` and `B`: disjoint bases, rays `a`, `b` at a right angle and neither at a right
angle to `v`. -/
structure Contact {V : Type} (x : V → E) (v : V) (A B : Finset V) (a b : V) : Prop where
  disj : Disjoint A B
  memA : a ∈ A
  memB : b ∈ B
  actA : ⟪x v, x a⟫_ℝ ≠ 0
  actB : ⟪x v, x b⟫_ℝ ≠ 0
  orth : ⟪x a, x b⟫_ℝ = 0

theorem exists_greedy {V : Type} (r : V → V → Prop) (hr : WellFounded r) (P : V → Prop) :
    ∃ D : Set V, ∀ v, v ∈ D ↔ P v ∧ ∀ u, r u v → u ∉ D := by
  let F : ∀ v, (∀ u, r u v → Prop) → Prop := fun v ih => P v ∧ ∀ u (h : r u v), ¬ih u h
  refine ⟨{v | hr.fix F v}, fun v => ?_⟩
  change hr.fix F v ↔ _
  rw [hr.fix_eq]
  rfl

theorem bowRays {V : Type} {x : V → E} (hx : IsRays x) : BowTies.IsRays x := ⟨hx.ne_zero, hx.not_parallel⟩

/-- A ray outside a base is orthogonal to at most one ray of it. -/
theorem separate {V : Type} {x : V → E} (hx : IsRays x) {t : Finset V} (ht : IsBase x t) {y : V} (hy : y ∉ t) {a b : V}
    (ha : a ∈ t) (hb : b ∈ t) (h1 : ⟪x y, x a⟫_ℝ = 0) (h2 : ⟪x y, x b⟫_ℝ = 0) : a = b := by
  classical
  by_contra hab
  obtain ⟨w, hw, hwn⟩ : ∃ w ∈ t, w ∉ ({a, b} : Finset V) := by
    by_contra h
    push Not at h
    have := (Finset.card_le_card h).trans Finset.card_le_two
    have := ht.card_eq
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
  refine BowTies.no_ring_of_four (bowRays hx) (a := y) (b := a) (c := w) (d := b) (fun h => hy (h ▸ hw)) hab h1
    (ht.isClique ha hw (Ne.symm hwn.1)).2 (ht.isClique hw hb hwn.2).2 ?_
  rw [real_inner_comm] at h2; exact h2

theorem select {V : Type} {x : V → E} {v : V} {F : Finset (Finset V)} (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t)
    (hf : Forces x F v) (S : Set V) (hS : ∀ t ∈ F, ∃ a ∈ t, a ∈ S ∧ ⟪x v, x a⟫_ℝ ≠ 0) :
    ∃ A ∈ F, ∃ B ∈ F, ∃ a b, Contact x v A B a b ∧ a ∈ S ∧ b ∈ S := by
  classical
  let U : Finset V := F.biUnion id
  have hU : ∀ t ∈ F, ∀ a ∈ t, a ∈ U := fun t ht a ha => Finset.mem_biUnion.2 ⟨t, ht, ha⟩
  let e := U.equivFin
  let g : V → ℕ := fun a => if h : a ∈ U then (e ⟨a, h⟩ : ℕ) else 0
  have gi : ∀ a ∈ U, ∀ b ∈ U, g a = g b → a = b := by
    intro a ha b hb h
    simp only [g, dite_eq_left ha, dite_eq_left hb] at h
    exact congrArg Subtype.val (e.injective (Fin.ext h))
  have gl : ∀ a, a ∈ U → g a < U.card := fun a ha => by simp only [g, dite_eq_left ha]; exact (e _).2
  let f : V → ℕ := fun a => if a ∈ S then U.card + g a else g a
  have f1 : ∀ a ∈ S, f a = U.card + g a := fun a h => ite_eq_left h
  have f2 : ∀ a, a ∉ S → f a = g a := fun a h => ite_eq_right h
  have fi : ∀ a ∈ U, ∀ b ∈ U, f a = f b → a = b := by
    intro a ha b hb h
    have := gl a ha; have := gl b hb
    by_cases h1 : a ∈ S <;> by_cases h2 : b ∈ S
    · rw [f1 a h1, f1 b h2] at h; exact gi a ha b hb (by omega)
    · rw [f1 a h1, f2 b h2] at h; omega
    · rw [f2 a h1, f1 b h2] at h; omega
    · rw [f2 a h1, f2 b h2] at h; exact gi a ha b hb h
  let Win : Finset V → V → Prop := fun t a => a ∈ t ∧ ⟪x v, x a⟫_ℝ ≠ 0 ∧ ∀ w ∈ t, ⟪x v, x w⟫_ℝ ≠ 0 → w ≠ a → f w < f a
  have hw : ∀ t ∈ F, ∃ a, Win t a ∧ a ∈ S := by
    intro t ht
    obtain ⟨s, hs, hsS, hsv⟩ := hS t ht
    obtain ⟨a, ha, hm⟩ := Finset.exists_max_image (t.filter fun a => ⟪x v, x a⟫_ℝ ≠ 0) f ⟨s, Finset.mem_filter.2 ⟨hs, hsv⟩⟩
    rw [Finset.mem_filter] at ha
    refine ⟨a, ⟨ha.1, ha.2, fun w hw h hwa => (hm w (Finset.mem_filter.2 ⟨hw, h⟩)).lt_of_ne fun h =>
      hwa (fi w (hU t ht w hw) a (hU t ht a ha.1) h)⟩, ?_⟩
    by_contra haS
    have := hm s (Finset.mem_filter.2 ⟨hs, hsv⟩)
    rw [f1 s hsS, f2 a haS] at this
    have := gl a (hU t ht a ha.1)
    omega
  let P : V → Prop := fun a => a ∈ S ∧ ∃ t ∈ F, Win t a
  have wf : WellFounded fun a b : V => ⟪x a, x b⟫_ℝ = 0 ∧ f a < f b :=
    (InvImage.wf f Nat.lt_wfRel.wf).mono fun _ _ h => h.2
  obtain ⟨D, hD⟩ := exists_greedy _ wf P
  obtain ⟨B, hB, hm⟩ := hf (insert v D) (by
    have k : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0 := by
      intro a ha b hb hab h
      obtain ⟨⟨-, ta, hta, wa⟩, ma⟩ := (hD a).1 ha
      obtain ⟨⟨-, tb, htb, wb⟩, mb⟩ := (hD b).1 hb
      rcases lt_or_gt_of_ne (fun h => hab (fi a (hU ta hta a wa.1) b (hU tb htb b wb.1) h)) with h' | h'
      · exact mb a ⟨h, h'⟩ ha
      · exact ma b ⟨by rw [real_inner_comm]; exact h, h'⟩ hb
    have k' : ∀ a ∈ D, ⟪x v, x a⟫_ℝ ≠ 0 := by
      intro a ha
      obtain ⟨⟨-, ta, hta, wa⟩, ma⟩ := (hD a).1 ha
      exact wa.2.1
    rintro a (rfl | ha) b (rfl | hb) hab
    · exact absurd rfl hab
    · exact k' b hb
    · rw [real_inner_comm]; exact k' a ha
    · exact k a ha b hb hab) (Set.mem_insert _ _)
  obtain ⟨b, hb, hbS⟩ := hw B hB
  have hbD : b ∉ D := fun h => hm b hb.1 (Set.mem_insert_of_mem _ h)
  have := mt (hD b).2 hbD
  push Not at this
  obtain ⟨a, ⟨hab, hlt⟩, ha⟩ := this ⟨hbS, B, hB, hb⟩
  obtain ⟨haS, A, hA, wa⟩ := ((hD a).1 ha).1
  have haB : a ∉ B := fun h => hm a h (Set.mem_insert_of_mem _ ha)
  have hbA : b ∉ A := fun h => lt_asymm hlt (wa.2.2 b h hb.2.1 (by rintro rfl; exact lt_irrefl _ hlt))
  refine ⟨A, hA, B, hB, a, b, ⟨?_, wa.1, hb.1, wa.2.1, hb.2.1, hab⟩, haS, hbS⟩
  rw [Finset.disjoint_left]
  intro z zA zB
  have hbz : b ≠ z := fun h => hbA (h ▸ zA)
  have h2 : ⟪x b, x z⟫_ℝ = 0 := ((hF B hB).1.isClique hb.1 zB hbz).2
  have h1 : ⟪x b, x a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hab
  exact haB (separate hx (hF A hA).1 hbA wa.1 zA h1 h2 ▸ zB)

end NineRequired
