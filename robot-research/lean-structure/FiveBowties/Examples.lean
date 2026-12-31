import FiveBowties.Main

/-! # Controls: the hypotheses can be met, and pairwise nonorthogonality of the centres is needed -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting LinkedWings

namespace FiveBowties

/-- A centre, or a mate given by its wing and side. -/
abbrev Ray := Fin 5 × Option (Fin 2 × Bool)

/-- The place in a row of the tables below. -/
def place : Option (Fin 2 × Bool) → Fin 5
  | none => 0
  | some (0, false) => 1
  | some (0, true) => 2
  | some (1, false) => 3
  | some (1, true) => 4

/-- Integer coordinates: in each row the centre and its two pairs of mates. -/
def free : Fin 5 → Fin 5 → Fin 3 → ℤ :=
  ![![![0, 2, 1], ![-1, 0, 0], ![0, -1, 2], ![-2, -1, 2], ![5, -2, 4]],
    ![![1, 2, 1], ![-1, 0, 1], ![1, -1, 1], ![-4, 1, 2], ![1, -2, 3]],
    ![![2, 2, 1], ![-2, 1, 2], ![1, -2, 2], ![-1, -1, 4], ![1, -1, 0]],
    ![![1, 2, -2], ![-2, -1, -2], ![-2, 2, 1], ![-4, 1, -1], ![0, 1, 1]],
    ![![1, 2, 0], ![-2, 1, 0], ![0, 0, 1], ![-2, 1, -2], ![-4, 2, 5]]]

/-- The same with centres 0, 1, 2, 3, 4 at right angles in a five-cycle. -/
def cycle : Fin 5 → Fin 5 → Fin 3 → ℤ :=
  ![![![0, 0, 1], ![-1, -1, 0], ![1, -1, 0], ![-2, -1, 0], ![1, -2, 0]],
    ![![0, 1, 0], ![-1, 0, -1], ![-1, 0, 1], ![-2, 0, 1], ![1, 0, 2]],
    ![![1, 0, -2], ![-2, -2, -1], ![-4, 5, -2], ![-2, -1, -1], ![-2, 5, -1]],
    ![![2, -3, 1], ![-2, -1, 1], ![-1, -2, -4], ![-1, -1, -1], ![4, 1, -5]],
    ![![3, 2, 0], ![-2, 3, -4], ![-8, 12, 13], ![-2, 3, -3], ![-6, 9, 13]]]

def dotZ (a b : Fin 3 → ℤ) : ℤ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

/-- The two vectors are proportional. -/
def along (a b : Fin 3 → ℤ) : Bool := a 1 * b 2 == a 2 * b 1 && a 2 * b 0 == a 0 * b 2 && a 0 * b 1 == a 1 * b 0

/-- The rays of a table. -/
noncomputable def ray (d : Fin 5 → Fin 5 → Fin 3 → ℤ) (a : Ray) : E := !₂[(d a.1 (place a.2) 0 : ℝ), (d a.1 (place a.2) 1 : ℝ), (d a.1 (place a.2) 2 : ℝ)]

theorem ray_inner (d) (a b : Ray) : ⟪ray d a, ray d b⟫_ℝ = (dotZ (d a.1 (place a.2)) (d b.1 (place b.2)) : ℤ) := by
  rw [dot]; simp [ray, dotZ]

theorem ray_zero (d) {a b : Ray} : ⟪ray d a, ray d b⟫_ℝ = 0 ↔ dotZ (d a.1 (place a.2)) (d b.1 (place b.2)) = 0 := by rw [ray_inner]; exact Int.cast_eq_zero

theorem ray_rays (d) (h : ∀ a : Ray, dotZ (d a.1 (place a.2)) (d a.1 (place a.2)) ≠ 0) (h' : ∀ a b : Ray, a ≠ b → along (d a.1 (place a.2)) (d b.1 (place b.2)) = false) :
    IsRays (ray d) := by
  refine ⟨fun a e => h a ((ray_zero d).1 (by rw [e]; simp)), fun a b hab r e => ?_⟩
  have c0 := congrArg (fun v : E => v 0) e; have c1 := congrArg (fun v : E => v 1) e; have c2 := congrArg (fun v : E => v 2) e
  simp only [ray, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at c0 c1 c2
  have k : along (d a.1 (place a.2)) (d b.1 (place b.2)) = true := by
    simp only [along, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> · have q : ∀ u v : ℤ, (u : ℝ) = v → u = v := fun u v h => by exact_mod_cast h
                                apply q; push_cast; simp only [c0, c1, c2]; ring
  rw [h' a b hab] at k; exact Bool.false_ne_true k

def centre (i : Fin 5) : Ray := (i, none)
def mateOf (i : Fin 5) (w : Fin 2) (s : Bool) : Ray := (i, some (w, s))

theorem mateOf_inj : Function.Injective fun q : Σ _ : Fin 5, Fin 2 × Bool => mateOf q.1 q.2.1 q.2.2 := by
  rintro ⟨i, w, s⟩ ⟨j, w', s'⟩ h
  simp only [mateOf, Prod.mk.injEq, Option.some.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h; rfl

/-- **The hypotheses can be met**: five centres, two wings each, with integer coordinates. -/
theorem example_five : Bowties (W := fun _ => Fin 2) (ray free) centre mateOf where
  rays := ray_rays _ (by decide +kernel) (by decide +kernel)
  centres := fun i j h => congrArg Prod.fst h
  apart := fun i j h => by rw [Ne, ray_zero]; revert i j; decide +kernel
  wing := fun _ => ⟨0⟩
  mate := fun i w s => by rw [ray_zero]; revert i w s; decide +kernel
  pair := fun i w => by rw [ray_zero]; revert i w; decide +kernel
  mates := mateOf_inj
  other := fun i j w s h => by simp [centre, mateOf] at h

/-- **Centres at right angles are not allowed**: with the centres at right angles in a five-cycle and all other hypotheses, no centre can be omitted in the sense of
the theorem. -/
theorem control_apart : ∃ (x : Ray → E) (p : Fin 5 → Ray) (m : Fin 5 → Fin 2 → Bool → Ray), IsRays x ∧ Function.Injective p ∧ (∀ i w s, ⟪x (p i), x (m i w s)⟫_ℝ = 0) ∧
    (∀ i w, ⟪x (m i w false), x (m i w true)⟫_ℝ = 0) ∧ (Function.Injective fun q : Σ _ : Fin 5, Fin 2 × Bool => m q.1 q.2.1 q.2.2) ∧ (∀ i j w s, p i ≠ m j w s) ∧
    ∀ i, ¬Omits (W := fun _ => Fin 2) x p m i := by
  refine ⟨ray cycle, centre, mateOf, ray_rays _ (by decide +kernel) (by decide +kernel), fun i j h => congrArg Prod.fst h,
    fun i w s => by rw [ray_zero]; revert i w s; decide +kernel, fun i w => by rw [ray_zero]; revert i w; decide +kernel, mateOf_inj,
    fun i j w s h => by simp [centre, mateOf] at h, ?_⟩
  rintro i ⟨c, hc, -, k, hk⟩
  have key : ∀ i k : Fin 5, ∃ a b, a ≠ b ∧ a ≠ i ∧ a ≠ k ∧ b ≠ i ∧ b ≠ k ∧ dotZ (cycle a 0) (cycle b 0) = 0 := by decide +kernel
  obtain ⟨a, b, hab, ai, ak, bi, bk, h⟩ := key i k
  exact hc.noRightAngle _ (hk a ai ak) _ (hk b bi bk) (fun e => hab (congrArg Prod.fst e)) ((ray_zero _).2 h)

end FiveBowties
