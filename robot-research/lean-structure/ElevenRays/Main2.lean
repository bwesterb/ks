import ElevenRays.Descent
import ElevenRays.Coordinates

/-!
# Section 4 of 070c: the field of the measurements

`cosField x` is `L`, the field of all squared cosines; `Fields.coordField x` is `K`, the field of all cyclic products of unit inner products.  Nothing is assumed.
-/

open scoped InnerProductSpace
open TriangleRules SignField
open CosineField hiding Congruent

namespace ElevenRays

variable {V : Type} {x : V → E} {e : Fin 3 → E}

theorem unit_of_one {y : V → E} {v : V} (h : ⟪y v, y v⟫_ℝ = 1) : unit y v = y v := by
  have : ‖y v‖ = 1 := by rw [norm_eq_sqrt_real_inner, h, Real.sqrt_one]
  rw [unit, this, inv_one, one_smul]

/-- **The descent.**  `L` contains all squared cosines.  If every placement `y` with the same squared cosines and the same values of the signed triple products that lie in `L` is congruent
to `x`, then `L` contains all cyclic products.  Seven rays are enough here. -/
theorem descent (hx : BowTies.IsRays x) (h7 : AtLeast 7 V) {L : Subfield ℝ} (hL : cosField x ≤ L)
    (H : ∀ y : V → E, (∀ v, y v ≠ 0) → SameCosines x y → (∀ a b c, tri (x a) (x b) (x c) ∈ L → tri (y a) (y b) (y c) = tri (x a) (x b) (x c)) → Congruent x y) : Fields.coordField x ≤ L := by
  refine Subfield.closure_le.2 ?_
  rintro r ⟨a, l, rfl⟩
  by_contra zL
  change Fields.invariant x a l ∉ L at zL
  rw [invariant_unit hx.ne_zero] at zL
  have sq : ∀ v w, ⟪unit x v, unit x w⟫_ℝ ^ 2 ∈ L := fun v w => hL (by rw [unit_sq]; exact cosSq_mem x v w)
  obtain ⟨M, LM, hM', zM, s, sL, sz⟩ := exists_sigma (ι := V × V) L (fun i => ⟪unit x i.1, unit x i.2⟫_ℝ) (fun i => sq _ _) (z := walk (fun v w => ⟪unit x v, unit x w⟫_ℝ) a (l ++ [a]))
    (fun M _ h => walk_mem (fun v w => h (v, w)) _ _) (walk_sq sq _ _) zL
  have hM : ∀ v w, ⟪unit x v, unit x w⟫_ℝ ∈ M := fun v w => hM' (v, w)
  have hs : ∀ v w, s ⟨⟪unit x v, unit x w⟫_ℝ, hM v w⟩ ^ 2 = ⟪unit x v, unit x w⟫_ℝ ^ 2 := fun v w => by
    rw [← map_pow]; exact sL _ (M.pow_mem (hM v w) 2) (sq v w)
  have T := two_unit hx hx.ne_zero fun _ _ => rfl
  obtain ⟨y, hy⟩ := twist hM s T.nx T.ne hs h7
  have y1 : ∀ v, ⟪y v, y v⟫_ℝ = 1 := fun v => by
    rw [hy, ← map_one s]; congr 1; exact Subtype.ext (T.nx v)
  have y0 : ∀ v, y v ≠ 0 := fun v => ne_zero_of_one (y1 v)
  have uy : unit y = y := funext fun v => unit_of_one (y1 v)
  have c := H y y0 (fun v w => by rw [← unit_sq, ← unit_sq, uy, hy, hs]) fun a b c m => by
    rw [← unit_tri, ← unit_tri] at *
    rw [uy]
    have e : pr (fun v w => ⟪y v, y w⟫_ℝ) a b c = s ⟨pr (fun v w => ⟪unit x v, unit x w⟫_ℝ) a b c, LM m⟩ := by
      simp only [pr, hy, ← map_mul]; rfl
    rw [e]; exact sL _ _ m
  have i := invariant_congruent c y0 a l
  rw [invariant_unit hx.ne_zero, invariant_unit y0, uy, walk_map hM s hy, sz] at i
  exact zL (by rw [show walk (fun v w => ⟪unit x v, unit x w⟫_ℝ) a (l ++ [a]) = 0 by linarith]; exact L.zero_mem)

/-- **Outside the exception every cyclic product is in the field of the squared cosines**: `K = L`. -/
theorem field_determined (hx : BowTies.IsRays x) (h11 : AtLeast 11 V) (ne : ¬Exceptional x) : Fields.coordField x = cosField x := by
  obtain ⟨F, hF⟩ := h11
  exact le_antisymm (descent hx ⟨F, by omega⟩ le_rfl fun y y0 s _ => determined hx ⟨F, hF⟩ ne y0 s) (cosField_le_coordField hx.ne_zero)

/-- **In the exception at most one square root**, the signed product `t` of *any* triple with one non-axis ray from each plane: `K = L(t)`, `t² ∈ L`, `[K : L]` is 1 or 2. -/
theorem field_exception (hx : BowTies.IsRays x) (h11 : AtLeast 11 V) (h : ThreePlanes e x) {a : Fin 3 → V} (ha : ∀ i, InPlane e x i (a i)) :
    let t := tri (x (a 0)) (x (a 1)) (x (a 2))
    t ^ 2 ∈ cosField x ∧ Fields.coordField x = adjoinTwo (cosField x) t 1 ∧ OneRoot (cosField x) (Fields.coordField x) ∧
      ((cosField x).relfinrank (Fields.coordField x) = 1 ∨ (cosField x).relfinrank (Fields.coordField x) = 2) := by
  intro t
  have t2 : t ^ 2 ∈ cosField x := tri_sq hx.ne_zero _ _ _
  have e1 : Fields.coordField x = adjoinTwo (cosField x) t 1 := by
    refine le_antisymm ?_ (Subfield.closure_le.2 ?_)
    · obtain ⟨F, hF⟩ := h11
      refine descent hx ⟨F, by omega⟩ (le_adjoinTwo _ _ _) fun y y0 s m => ?_
      have ty := m (a 0) (a 1) (a 2) (Subfield.subset_closure (Or.inr (Or.inl rfl)))
      obtain ⟨n, f⟩ := tri_flip hx.ne_zero h.frame (i := 0) (k := 1) (j := 2) (by decide) (by decide) (by decide) (ha 0) (ha 1) (ha 2)
      refine ((two_classes hx ⟨F, hF⟩ h (k := 1) (i := 0) (by decide) y0 s).1).resolve_right fun c => n ?_
      rw [← congruent_tri c, ty] at f
      linarith
    · rintro r (hr | hr | hr)
      · exact cosField_le_coordField hx.ne_zero hr
      · rw [hr]; exact tri_mem hx.ne_zero _ _ _
      · rw [Set.mem_singleton_iff.1 hr]; exact Subfield.one_mem _
  have o : OneRoot (cosField x) (Fields.coordField x) := ⟨t, t2, e1⟩
  exact ⟨t2, e1, o, o.degree⟩

/-- **Coordinates over `L` with a positive definite metric over `L`**, outside the exception. -/
theorem coordinates_determined (hx : BowTies.IsRays x) (h11 : AtLeast 11 V) (ne : ¬Exceptional x) :
    ∃ (M : Matrix (Fin 3) (Fin 3) (cosField x)) (y : V → Fin 3 → cosField x), Fields.HasCoordinates (cosField x).subtype M y x ∧ M.IsSymm ∧
      ∀ u, u ≠ 0 → 0 < (cosField x).subtype (Fields.bil M u u) := by
  obtain ⟨F, hF⟩ := h11
  obtain ⟨p, -, q, -, pq⟩ := Finset.one_lt_card.1 (by omega : 1 < F.card)
  obtain ⟨M, y, H⟩ := (coordinates_iff hx ⟨p, q, pq⟩ (cosField x)).2 (field_determined hx ⟨F, hF⟩ ne).le
  exact ⟨M, y, H, H.symm, H.pos⟩

/-- **The same in the exception, over `L(t)`.** -/
theorem coordinates_exception (hx : BowTies.IsRays x) (h11 : AtLeast 11 V) (h : ThreePlanes e x) {a : Fin 3 → V} (ha : ∀ i, InPlane e x i (a i)) :
    let K := adjoinTwo (cosField x) (tri (x (a 0)) (x (a 1)) (x (a 2))) 1
    ∃ (M : Matrix (Fin 3) (Fin 3) K) (y : V → Fin 3 → K), Fields.HasCoordinates K.subtype M y x ∧ M.IsSymm ∧ ∀ u, u ≠ 0 → 0 < K.subtype (Fields.bil M u u) := by
  intro K
  have f := (field_exception hx h11 h ha).2.1
  obtain ⟨F, hF⟩ := h11
  obtain ⟨p, -, q, -, pq⟩ := Finset.one_lt_card.1 (by omega : 1 < F.card)
  obtain ⟨M, y, H⟩ := (coordinates_iff hx ⟨p, q, pq⟩ K).2 f.le
  exact ⟨M, y, H, H.symm, H.pos⟩

end ElevenRays
