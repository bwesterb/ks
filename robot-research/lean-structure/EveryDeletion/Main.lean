import EveryDeletion.Second
import OneCut.Examples

/-!
# The ones of any deletion determine the field up to one square root: main theorems of 064l

READ THIS.  `x` a Kochen-Specker system; `v` any ray; `S` the ones of any colouring after deleting `v`.  `F = cosField x`, `L = partField x S`, `E = signField L x S`.
Theorems that end in `_31` are about ray-critical systems of at most 31 rays and have the one hypothesis `LeavesTwenty31` (059e).  The others hold for any number of rays (also
infinitely many) and have, in its place, the condition that `S` and `v` generate every ray; `generates` gives this condition from 059e.
-/

open scoped InnerProductSpace
open TriangleRules LinearRelations CosineField OneFailure SevenPairs SignField AnyDeletion RealEmbeddings

namespace EveryDeletion

variable {V : Type} {x : V → E} {S : Set V} {v : V}

section
variable (hx : IsKS x) (hd : DeletionColouring (orthGraph x) S v) (hr : reached x (insert v S) = Set.univ)
include hx hd hr

/-- **`S` generates: `F = E`**, and fixing `S` determines all labelled rays. -/
theorem first_case (hg : reached x S = Set.univ) : cosField x = signField (partField x S) x S ∧ ∀ y, Completion x S y → SameRays x y :=
  ⟨field_eq_sign hx (spans hx hd hr) (selection_of_indep hx hd.indep) hg, fun _ h => one_completion hx hg h⟩

/-- **`S` does not generate: `E = L`** and there is a fully blocked missed base.  For *every* fully blocked missed base and every choice of the data for `Δ`, **`F = L(√Δ)`** with
`Δ ≥ 0` in `L`; for linearly independent blockers `a, b, d` also **`F = L(√((1−p−q−r)² − 4pqr))`**; the data exist. -/
theorem second_case (hn : reached x S ≠ Set.univ) : signField (partField x S) x S = partField x S ∧ (∃ y z a b d, Blocked x S v y z a b d) ∧
    ∀ y z a b d, Blocked x S v y z a b d →
      (∃ β A C D e e', Coordinates (partField x S) x S a b d β A C D e e') ∧
      (∀ β A C D e e', Coordinates (partField x S) x S a b d β A C D e e' →
        Delta C D e e' ∈ partField x S ∧ 0 ≤ Delta C D e e' ∧ cosField x = rootsField (partField x S) {Delta C D e e'}) ∧
      (LinearIndependent ℝ ![x a, x b, x d] → cosField x = rootsField (partField x S) {IslandField.discOf x a b d}) := by
  have ex := exists_blocked hx hd hr hn
  obtain ⟨_, _, a₀, _, _, h₀⟩ := id ex
  have e := signs_of_single hx hd (L := partField x S) le_rfl h₀.first
  have sp := spans hx hd hr
  have hL : partField x S ≤ cosField x := IslandField.partField_le_cosField
  have kn : IslandField.Known (partField x S) x S := by
    have := (selection_of_indep hx hd.indep).known_sign (L := partField x S) le_rfl sp
    rwa [e] at this
  exact ⟨e, ex, fun y z a b d hB => ⟨exists_coordinates hx kn hB.mem.1.1 hB.mem.2.1.1 hB.mem.2.2.1,
    fun β A C D e e' c => ⟨c.coeffs.2.2.2, c.nonneg hx hB, c.field_eq hx hB hL hd.indep sp hr⟩, field_eq_disc hx hB kn hL hd.indep sp hr⟩⟩

/-- **`[F : L] ≤ 2`**: `F` arises from `L` by at most one square root. -/
theorem one_root : OneRoot (partField x S) (cosField x) := by
  by_cases hn : reached x S = Set.univ
  · rw [(first_case hx hd hr hn).1]; exact signs_one_root hx hd le_rfl
  · obtain ⟨-, ⟨y, z, a, b, d, hB⟩, h⟩ := second_case hx hd hr hn
    obtain ⟨⟨β, A, C, D, e, e', c⟩, h2, -⟩ := h y z a b d hB
    obtain ⟨hD, D0, eF⟩ := h2 β A C D e e' c
    refine ⟨√(Delta C D e e'), by rw [Real.sq_sqrt D0]; exact hD, eF.trans (le_antisymm (Subfield.closure_le.2 ?_) (adjoinTwo_le le_roots sqrt_mem_roots (Subfield.one_mem _)))⟩
    rintro r (hr | ⟨w, hw, rfl⟩)
    · exact le_adjoinTwo _ _ _ hr
    · rw [Set.mem_singleton_iff.1 hw]; exact left_mem

/-- **`Δ` not a square in `L`: exactly two completions**, `x` and `y`; they put `v` on different lines and have different squared cosines. -/
theorem nonsquare (hn : reached x S ≠ Set.univ) {y z a b d : V} (hB : Blocked x S v y z a b d) {β A C D e e'} (c : Coordinates (partField x S) x S a b d β A C D e e')
    (ns : ¬∃ r ∈ partField x S, r ^ 2 = Delta C D e e') :
    ∃ y, Completion x S y ∧ ¬SameRays x y ∧ (∀ r : ℝ, y v ≠ r • x v) ∧ (∃ u w, cosSq (y u) (y w) ≠ cosSq (x u) (x w)) ∧
      ∀ y', Completion x S y' → SameRays x y' ∨ SameRays y y' := by
  refine exactly_two hx hd hr hn fun k => ns ⟨√(Delta C D e e'), ?_, Real.sq_sqrt (c.nonneg hx hB)⟩
  rw [← k, ((second_case hx hd hr hn).2.2 y z a b d hB).2.1 β A C D e e' c |>.2.2]
  exact sqrt_mem_roots

/-- **Two fully blocked missed bases with quadratics that are not proportional on `A⊥`: `F = L`.** -/
theorem two_forms (hn : reached x S ≠ Set.univ) {a y₁ z₁ b₁ d₁ y₂ z₂ b₂ d₂ : V} (h₁ : Blocked x S v y₁ z₁ a b₁ d₁) (h₂ : Blocked x S v y₂ z₂ a b₂ d₂)
    (np : ¬∃ r : ℝ, r ≠ 0 ∧ ∀ p : E, ⟪x a, p⟫_ℝ = 0 → FourAngles.con (x b₂) (x d₂) p = r * FourAngles.con (x b₁) (x d₁) p) : cosField x = partField x S := by
  by_contra k; exact np (proportional hx hd hr k h₁ h₂ hn)

omit hd in
/-- **Two different neighbours of `v` in `S`: just one completion.** -/
theorem two_neighbours {a b : V} (ha : a ∈ S) (hb : b ∈ S) (ab : a ≠ b) (va : (orthGraph x).Adj v a) (vb : (orthGraph x).Adj v b) {y : V → E} (h : Completion x S y) : SameRays x y :=
  one_completion hx (all_of_two hr ⟨ha, va⟩ ⟨hb, vb⟩ ab) h

end

/-! ### At most 31 rays -/

section
variable [Fintype V] (h59 : LeavesTwenty31) (hc : OneCut.RayCritical x) (n : Fintype.card V ≤ 31) (hd : DeletionColouring (orthGraph x) S v)
include h59 hc n hd

/-- **Theorem of 064l.**  A ray-critical system of at most 31 rays, any ray `v`, the ones `S` of any colouring of the others.  1. `S` spans the space.  2. `S` and `v` generate every ray.
3. **`F` arises from `L` by at most one square root**, `[F : L]` is 1 or 2.  4. **Of three completions with the rays of `S` fixed two are the same.**  5. If `v` has two neighbours in `S`,
every completion is the given system.  6. If `S` generates, `F = E`; otherwise `E = L`. -/
theorem every_deletion_31 :
    (¬∃ n : E, n ≠ 0 ∧ ∀ w ∈ S, ⟪n, x w⟫_ℝ = 0) ∧ reached x (insert v S) = Set.univ ∧
    OneRoot (partField x S) (cosField x) ∧ ((partField x S).relfinrank (cosField x) = 1 ∨ (partField x S).relfinrank (cosField x) = 2) ∧
    (∀ y : Fin 3 → V → E, (∀ k, Completion x S (y k)) → ∃ k l, k ≠ l ∧ SameRays (y k) (y l)) ∧
    ((∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ (orthGraph x).Adj v a ∧ (orthGraph x).Adj v b) → ∀ y, Completion x S y → SameRays x y) ∧
    (reached x S = Set.univ → cosField x = signField (partField x S) x S) ∧ (reached x S ≠ Set.univ → signField (partField x S) x S = partField x S) := by
  have hr := generates h59 hc n hd
  have o := one_root hc.ks hd hr
  exact ⟨spans hc.ks hd hr, hr, o, o.degree, fun y h => two_completions hc.ks hd hr h, fun ⟨a, ha, b, hb, ab, va, vb⟩ y h => two_neighbours hc.ks hr ha hb ab va vb h,
    fun hg => (first_case hc.ks hd hr hg).1, fun hn => (second_case hc.ks hd hr hn).1⟩

/-- **`S` does not generate, at most 31 rays**: a fully blocked missed base exists, and for each of them and any data for `Δ`: `F = L(√Δ)`; if `Δ` is not a square in `L` there are exactly two
completions. -/
theorem quadratic_31 (hn : reached x S ≠ Set.univ) : ∃ y z a b d, Blocked x S v y z a b d ∧ ∃ β A C D e e', Coordinates (partField x S) x S a b d β A C D e e' ∧
    Delta C D e e' ∈ partField x S ∧ 0 ≤ Delta C D e e' ∧ cosField x = rootsField (partField x S) {Delta C D e e'} ∧
    ((¬∃ r ∈ partField x S, r ^ 2 = Delta C D e e') → ∃ y, Completion x S y ∧ ¬SameRays x y ∧ ∀ y', Completion x S y' → SameRays x y' ∨ SameRays y y') := by
  have hr := generates h59 hc n hd
  obtain ⟨-, ⟨y, z, a, b, d, hB⟩, h⟩ := second_case hc.ks hd hr hn
  obtain ⟨⟨β, A, C, D, e, e', c⟩, h2, -⟩ := h y z a b d hB
  obtain ⟨h3, h4, h5⟩ := h2 _ _ _ _ _ _ c
  exact ⟨y, z, a, b, d, hB, β, A, C, D, e, e', c, h3, h4, h5, fun ns => by
    obtain ⟨y, k1, k2, -, -, k3⟩ := nonsquare hc.ks hd hr hn hB c ns
    exact ⟨y, k1, k2, k3⟩⟩

/-- **Odd degree over the rational numbers: `F = L`** for every deletion and every colouring. -/
theorem odd_degree_31 (o : _root_.Odd (Module.finrank ℚ (cosField x))) : cosField x = partField x S :=
  (one_root hc.ks hd (generates h59 hc n hd)).eq_of_odd IslandField.partField_le_cosField (by rwa [relfinrank_bot])

/-- **Only one labelled placement up to isometry: `F = L`** for every deletion and every colouring. -/
theorem rigid_31 (hr : Rigid x) : cosField x = partField x S := odd_degree_31 h59 hc n hd (rigid_system hc.ks hr).2.2.1

/-- **Rational squared cosines inside one such `S`**: `F = ℚ(√A)` with a rational `A ≥ 0`; it is `ℚ` or a real quadratic field. -/
theorem rational_31 (hq : ∀ a ∈ S, ∀ b ∈ S, ∃ q : ℚ, cosSq (x a) (x b) = q) :
    (∃ A : ℚ, 0 ≤ A ∧ cosField x = rootsField ⊥ {(A : ℝ)}) ∧ (Module.finrank ℚ (cosField x) = 1 ∨ Module.finrank ℚ (cosField x) = 2) := by
  have e : partField x S = ⊥ := le_antisymm (Subfield.closure_le.2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨q, e⟩ := hq a ha b hb
    rw [e]; exact SubfieldClass.ratCast_mem _ q)) bot_le
  have o := one_root hc.ks hd (generates h59 hc n hd)
  rw [e] at o
  refine ⟨?_, by rw [← relfinrank_bot]; exact o.degree⟩
  obtain ⟨A, hA, A0, k⟩ := o.root
  have : (⊥ : Subfield ℝ) ≤ (algebraMap ℚ ℝ).fieldRange := bot_le
  obtain ⟨A', rfl⟩ := this hA
  exact ⟨A', (Rat.cast_nonneg (K := ℝ)).1 A0, k⟩

/-- **`S` generates and `F ≠ L`, at most 31 rays: a second labelled placement**, with `S` itself changed (same squared cosines inside `S`, no isometry takes one to the other). -/
theorem second_placement_31 (hg : reached x S = Set.univ) (hF : cosField x ≠ partField x S) :
    ∃ y, SameGraph x y ∧ (∀ s ∈ S, ∀ t ∈ S, cosSq (y s) (y t) = cosSq (x s) (x t)) ∧ (∃ u w, cosSq (y u) (y w) ≠ cosSq (x u) (x w)) ∧
      ¬∃ U : E ≃ₗᵢ[ℝ] E, ∀ s ∈ S, ∃ r : ℝ, r ≠ 0 ∧ y s = r • U (x s) := second_placement hc.ks hg hF (one_root hc.ks hd (generates h59 hc n hd))

end

/-- **A smallest real system with only one labelled placement up to isometry has `F = L`** for every deletion and every colouring (it has at most 31 rays, by Conway and Kochen). -/
theorem smallest_rigid [Fintype V] (h59 : LeavesTwenty31) (hs : IsSmallestKS x) (hr : Rigid x) (hd : DeletionColouring (orthGraph x) S v) : cosField x = partField x S :=
  rigid_31 h59 (OneCut.rayCritical_of_smallest hs) (not_lt.1 fun k => hs.least 31 k ⟨Fin 31, inferInstance, _, by simp, Exchange.Examples.ck_isKS⟩) hd hr

end EveryDeletion
