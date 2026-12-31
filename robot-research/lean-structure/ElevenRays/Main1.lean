import ElevenRays.Switch

/-!
# Sections 1 to 3 of 070c: eleven rays are determined by their squared cosines, up to the signs of one frame

`x : V → E` rays (nonzero vectors on different lines), at least eleven labels, finite or infinite.  Another placement is any family `y` of nonzero vectors with the same labels; its rays are
then different as well.  Nothing is assumed.
-/

open scoped InnerProductSpace
open TriangleRules
open CosineField hiding Congruent

namespace ElevenRays

variable {V : Type} {x y : V → E} {e : Fin 3 → E}

theorem unit_plane (h0 : ∀ v, x v ≠ 0) (e : Fin 3 → E) (i : Fin 3) (v : V) : ⟪e i, unit x v⟫_ℝ = 0 ↔ ⟪e i, x v⟫_ℝ = 0 := by
  rw [unit, real_inner_smul_right, mul_eq_zero, or_iff_right (inv_ne_zero (norm_ne_zero_iff.2 (h0 v)))]

theorem unit_inPlane (h0 : ∀ v, x v ≠ 0) (e : Fin 3 → E) (i : Fin 3) (v : V) : InPlane e (unit x) i v ↔ InPlane e x i v := by simp only [InPlane, ne_eq, unit_plane h0]

theorem unit_threePlanes (h0 : ∀ v, x v ≠ 0) : ThreePlanes e (unit x) ↔ ThreePlanes e x :=
  ⟨fun h => ⟨h.frame, fun v => (h.cover v).imp fun i => (unit_plane h0 e i v).1, fun i => (h.each i).imp fun v => (unit_inPlane h0 e i v).1⟩,
    fun h => ⟨h.frame, fun v => (h.cover v).imp fun i => (unit_plane h0 e i v).2, fun i => (h.each i).imp fun v => (unit_inPlane h0 e i v).2⟩⟩

theorem unit_congruent (h0 : ∀ v, x v ≠ 0) : Congruent x (unit x) :=
  ⟨LinearIsometryEquiv.refl ℝ E, fun v => ⟨‖x v‖⁻¹, inv_ne_zero (norm_ne_zero_iff.2 (h0 v)), rfl⟩⟩

theorem unit_flip (h0 : ∀ v, x v ≠ 0) (k i : Fin 3) : Congruent (flip e k i x) (flip e k i (unit x)) :=
  ⟨LinearIsometryEquiv.refl ℝ E, fun v => ⟨‖x v‖⁻¹, inv_ne_zero (norm_ne_zero_iff.2 (h0 v)), by
    by_cases p : InPlane e x i v
    · rw [flip_pos p, flip_pos ((unit_inPlane h0 e i v).2 p), unit, mirror_smul]; rfl
    · rw [flip_neg p, flip_neg fun q => p ((unit_inPlane h0 e i v).1 q)]; rfl⟩⟩

/-- Sections 1 to 3 in one statement. -/
theorem eleven (hx : BowTies.IsRays x) (h11 : AtLeast 11 V) (hy : ∀ v, y v ≠ 0) (h : SameCosines x y) :
    Congruent x y ∨ ∃ e, ThreePlanes e x ∧ Congruent (flip e 1 0 x) y := by
  rcases dichotomy (two_unit hx hy h) h11 with c | ⟨e, he, c⟩
  · exact Or.inl (c.congruent hx.ne_zero hy)
  · refine Or.inr ⟨e, (unit_threePlanes hx.ne_zero).1 he, congruent_trans (unit_flip hx.ne_zero 1 0) ?_⟩
    obtain ⟨R, k⟩ := c
    exact congruent_trans ⟨R, fun v => (k v).elim (fun e => ⟨1, one_ne_zero, by simpa using e⟩) fun e => ⟨-1, by norm_num, by simpa using e⟩⟩ (congruent_symm (unit_congruent hy))

/-- **The theorem of 070c, outside the exception.**  At least eleven different rays that are not exceptional: every placement with the same squared cosines is the image under an orthogonal
map. -/
theorem determined (hx : BowTies.IsRays x) (h11 : AtLeast 11 V) (ne : ¬Exceptional x) (hy : ∀ v, y v ≠ 0) (h : SameCosines x y) : Congruent x y :=
  (eleven hx h11 hy h).resolve_right fun ⟨e, he, _⟩ => ne ⟨e, he⟩

/-- **The exception: a second class**, for any number of rays.  Reflect the non-axis rays of one plane `i`: the squared cosines stay, the result is not congruent to `x`, the axis (`k` or
`k'`) and the plane do not matter. -/
theorem second_class (hx : BowTies.IsRays x) (h : ThreePlanes e x) {k i : Fin 3} (ki : k ≠ i) :
    BowTies.IsRays (flip e k i x) ∧ SameCosines x (flip e k i x) ∧ ¬Congruent x (flip e k i x) ∧ ∀ k' i' : Fin 3, k' ≠ i' → Congruent (flip e k i x) (flip e k' i' x) := by
  have s := h.same ki
  have n0 := h.flip_ne hx.ne_zero k i
  refine ⟨⟨n0, fun v w vw r hr => ?_⟩, s, h.not_congruent hx.ne_zero ki, fun k' i' ki' => h.all_congruent ki ki'⟩
  have := (cosSq_eq_one (n0 v) (n0 w)).2 ⟨r, hr⟩
  rw [s v w, cosSq_eq_one (hx.ne_zero v) (hx.ne_zero w)] at this
  obtain ⟨r, hr⟩ := this
  exact hx.not_parallel v w vw r hr

/-- **The exception: exactly two classes.**  At least eleven rays, `e` any frame as in the exception: every placement with the same squared cosines is congruent to `x` or to the switched
`x`, and not to both. -/
theorem two_classes (hx : BowTies.IsRays x) (h11 : AtLeast 11 V) (h : ThreePlanes e x) {k i : Fin 3} (ki : k ≠ i) (hy : ∀ v, y v ≠ 0) (s : SameCosines x y) :
    (Congruent x y ∨ Congruent (flip e k i x) y) ∧ ¬(Congruent x y ∧ Congruent (flip e k i x) y) := by
  refine ⟨?_, fun ⟨a, b⟩ => h.not_congruent hx.ne_zero ki (congruent_trans a (congruent_symm b))⟩
  rcases eleven hx h11 hy s with c | ⟨e', he', c⟩
  · exact Or.inl c
  · obtain ⟨F, hF⟩ := h11
    obtain ⟨σ, hs⟩ := h.unique hx he' ⟨F, by omega⟩
    rw [flip_perm hs] at c
    exact Or.inr (congruent_trans (h.all_congruent ki (σ.injective.ne (by decide))) c)

/-- **Exactly this exception**: at least eleven rays are determined by their squared cosines if and only if they are not exceptional. -/
theorem determined_iff (hx : BowTies.IsRays x) (h11 : AtLeast 11 V) : (∀ y : V → E, (∀ v, y v ≠ 0) → SameCosines x y → Congruent x y) ↔ ¬Exceptional x := by
  refine ⟨fun d ⟨e, he⟩ => ?_, fun ne y hy s => determined hx h11 ne hy s⟩
  obtain ⟨r, s, n, -⟩ := second_class hx he (k := 1) (i := 0) (by decide)
  exact n (d _ r.ne_zero s)

/-- The frame of the exception is unique, up to permuting and reversing its axes (ten rays are enough here). -/
theorem frame_unique (hx : BowTies.IsRays x) (h10 : AtLeast 10 V) {e e' : Fin 3 → E} (h : ThreePlanes e x) (h' : ThreePlanes e' x) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, e' i = e (σ i) ∨ e' i = -e (σ i) := h.unique hx h' h10

/-- **Section 3 by itself**: a second placement without a common coplanar triple, not congruent, exists only for at most ten rays. -/
theorem ten (hx : BowTies.IsRays x) (hy : ∀ v, y v ≠ 0) (s : SameCosines x y) (nc : ¬Congruent x y) (np : ¬CommonPlane x y) (F : Finset V) : F.card ≤ 10 := by
  refine at_most_ten (two_unit hx hy s) (fun ⟨a, b, c, ab, ac, bc, ⟨n, n0, k⟩, m, m0, l⟩ => np ⟨a, b, c, ab, ac, bc, ⟨n, n0, ?_⟩, m, m0, ?_⟩) (fun c => nc (c.congruent hx.ne_zero hy)) F
  · have := fun v => (unit_plane hx.ne_zero (fun _ => n) 0 v).1
    exact ⟨this a k.1, this b k.2.1, this c k.2.2⟩
  · have := fun v => (unit_plane hy (fun _ => m) 0 v).1
    exact ⟨this a l.1, this b l.2.1, this c l.2.2⟩

end ElevenRays
