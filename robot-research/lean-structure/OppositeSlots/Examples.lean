import OppositeSlots.Main
import SmallCuts.Examples

/-! # Controls

The example of the text: one extra edge really occurs.  Also: no extra edge occurs; the six rays of the ring must be different; and if a third slot is not in
use, the extra edge can join `r i` and `r (i + 2)`. -/

open scoped InnerProductSpace
open TriangleRules BowTies ThreeSquares ThreeTerminals

namespace OppositeSlots.Examples

/-! ### Whole-number rays -/

theorem ring_int (r : Fin 6 → Fin 3 → ℤ) (h0 : ∀ i, ∃ a, r i a ≠ 0) (h : ∀ i, dotZ (r i) (r (i + 1)) = 0) : ClosedRing fun i => ofInt (r i) := by
  refine ⟨fun i e => ?_, fun i => by rw [inner_ofInt, h]; simp⟩
  obtain ⟨a, ha⟩ := h0 i
  have := congrArg (fun w : E => w a) e
  have e' : ofInt (r i) a = r i a := by fin_cases a <;> rfl
  simp only [e', PiLp.zero_apply] at this
  exact ha (by exact_mod_cast this)

theorem slots_int (r h : Fin 6 → Fin 3 → ℤ) (h0 : ∀ i, ∃ a, h i a ≠ 0) (h1 : ∀ i, dotZ (h i) (r i) = 0) (h2 : ∀ i, dotZ (h i) (r (i + 1)) = 0) :
    ThirdSlots (fun i => ofInt (r i)) fun i => ofInt (h i) := by
  refine ⟨fun i e => ?_, fun i => by rw [inner_ofInt, h1]; simp, fun i => by rw [inner_ofInt, h2]; simp⟩
  obtain ⟨a, ha⟩ := h0 i
  have := congrArg (fun w : E => w a) e
  have e' : ofInt (h i) a = h i a := by fin_cases a <;> rfl
  simp only [e', PiLp.zero_apply] at this
  exact ha (by exact_mod_cast this)

theorem twelve_int (r h : Fin 6 → Fin 3 → ℤ) (u : Label) : twelve (fun i => ofInt (r i)) (fun i => ofInt (h i)) u = ofInt (Sum.elim r h u) := by
  rcases u with i | i <;> rfl

theorem rays_twelve (r h : Fin 6 → Fin 3 → ℤ) (n : ∀ i, ∃ a, (Sum.elim r h (finSumFinEquiv.symm i) : Fin 3 → ℤ) a ≠ 0)
    (d : ∀ i j : Fin 12, i ≠ j → ∃ a b, (Sum.elim r h (finSumFinEquiv.symm i) : Fin 3 → ℤ) a * (Sum.elim r h (finSumFinEquiv.symm j) : Fin 3 → ℤ) b ≠
      (Sum.elim r h (finSumFinEquiv.symm i) : Fin 3 → ℤ) b * (Sum.elim r h (finSumFinEquiv.symm j) : Fin 3 → ℤ) a) :
    IsRays (twelve (fun i => ofInt (r i)) fun i => ofInt (h i)) := by
  have hx := rays_int (fun i : Fin 12 => (Sum.elim r h (finSumFinEquiv.symm i) : Fin 3 → ℤ)) d n
  refine ⟨fun u => ?_, fun u v uv c => ?_⟩
  · have := hx.ne_zero (finSumFinEquiv u)
    simp only [Equiv.symm_apply_apply] at this
    rwa [twelve_int]
  · have := hx.not_parallel (finSumFinEquiv u) (finSumFinEquiv v) (fun e => uv (finSumFinEquiv.injective e)) c
    simp only [Equiv.symm_apply_apply] at this
    rwa [twelve_int, twelve_int]

theorem orth_int (r h : Fin 6 → Fin 3 → ℤ) (u v : Label) :
    Orth (twelve (fun i => ofInt (r i)) fun i => ofInt (h i)) u v ↔ dotZ (Sum.elim r h u) (Sum.elim r h v) = 0 := by
  rw [Orth, twelve_int, twelve_int, inner_ofInt]; exact_mod_cast Iff.rfl

/-! ### The example of the text -/

/-- The six rays of the text. -/
def r₁ : Fin 6 → Fin 3 → ℤ := ![![1, -1, 0], ![1, 1, 0], ![1, -1, -1], ![1, 0, 1], ![1, 0, -1], ![1, 1, 1]]

/-- Their third slots: `h 0` and `h 3` are the third and the second axis, the others are cross products. -/
def h₁ : Fin 6 → Fin 3 → ℤ := ![![0, 0, 1], ![-1, 1, -2], ![-1, -2, 1], ![0, 1, 0], ![1, -2, 1], ![1, 1, -2]]

/-- **One extra edge really occurs**: twelve different rays, whose only right angle outside the six bases is that of the third and the second axis. -/
theorem one_occurs : ClosedRing (fun i => ofInt (r₁ i)) ∧ ThirdSlots (fun i => ofInt (r₁ i)) (fun i => ofInt (h₁ i)) ∧
    IsRays (twelve (fun i => ofInt (r₁ i)) fun i => ofInt (h₁ i)) ∧
    extraPairs (fun i => ofInt (r₁ i)) (fun i => ofInt (h₁ i)) Set.univ = {s(.inr 0, .inr 3)} := by
  refine ⟨ring_int _ (by decide +kernel) (by decide +kernel), slots_int _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel),
    rays_twelve _ _ (by decide +kernel) (by decide +kernel), ?_⟩
  ext e
  constructor
  · rintro ⟨u, v, rfl, uv, -, -, np, o⟩
    rw [orth_int] at o
    have : ∀ u v : Label, u ≠ v → ¬prescribed u v → dotZ (Sum.elim r₁ h₁ u) (Sum.elim r₁ h₁ v) = 0 → s(u, v) = s(.inr 0, .inr 3) := by decide +kernel
    exact this u v uv np o
  · rintro rfl
    exact ⟨_, _, rfl, by decide, trivial, trivial, by decide, (orth_int _ _ _ _).2 (by decide +kernel)⟩

/-- In the example the bound 1/3 for the marks `r 2`, `r 5` is attained. -/
theorem third_attained : TwoTerminals.absCos (ofInt (r₁ 2)) (ofInt (r₁ 5)) = 1 / 3 := by
  rw [SmallCuts.Examples.absCos_int _ _ (-1) 3 3 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    show ((-1 : ℤ) : ℝ) ^ 2 / (((3 : ℤ) : ℝ) * ((3 : ℤ) : ℝ)) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ### Other controls -/

def r₀ : Fin 6 → Fin 3 → ℤ := ![![0, 1, -1], ![-1, -1, -1], ![1, 0, -1], ![1, -1, 1], ![1, 1, 0], ![-1, 1, 1]]
def h₀ : Fin 6 → Fin 3 → ℤ := ![![-2, 1, 1], ![1, -2, 1], ![-1, -2, -1], ![-1, 1, 2], ![1, -1, 2], ![-2, -1, -1]]

/-- **No extra edge occurs too**: twelve different rays with only the prescribed right angles. -/
theorem none_occurs : ClosedRing (fun i => ofInt (r₀ i)) ∧ ThirdSlots (fun i => ofInt (r₀ i)) (fun i => ofInt (h₀ i)) ∧
    IsRays (twelve (fun i => ofInt (r₀ i)) fun i => ofInt (h₀ i)) ∧ extraPairs (fun i => ofInt (r₀ i)) (fun i => ofInt (h₀ i)) Set.univ = ∅ := by
  refine ⟨ring_int _ (by decide +kernel) (by decide +kernel), slots_int _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel),
    rays_twelve _ _ (by decide +kernel) (by decide +kernel), ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro _ ⟨u, v, rfl, uv, -, -, np, o⟩
  rw [orth_int] at o
  have : ∀ u v : Label, u ≠ v → ¬prescribed u v → dotZ (Sum.elim r₀ h₀ u) (Sum.elim r₀ h₀ v) ≠ 0 := by decide +kernel
  exact this u v uv np o

/-- **The six rays must be different**: with `r = e₁, e₂, e₁, e₂, e₁, e₃` two opposite pairs are at a right angle. -/
theorem different_needed : ∃ r h : Fin 6 → E, ClosedRing r ∧ ThirdSlots r h ∧ Orth h 1 4 ∧ Orth h 2 5 := by
  let r : Fin 6 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![1, 0, 0], ![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
  let h : Fin 6 → Fin 3 → ℤ := ![![0, 0, 1], ![0, 0, 1], ![0, 0, 1], ![0, 0, 1], ![0, 1, 0], ![0, 1, 0]]
  refine ⟨fun i => ofInt (r i), fun i => ofInt (h i), ring_int _ (by decide +kernel) (by decide +kernel),
    slots_int _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel), ?_, ?_⟩
  · show ⟪ofInt (h 1), ofInt (h 4)⟫_ℝ = 0
    rw [inner_ofInt, show dotZ (h 1) (h 4) = 0 by decide +kernel]; simp
  · show ⟪ofInt (h 2), ofInt (h 5)⟫_ℝ = 0
    rw [inner_ofInt, show dotZ (h 2) (h 5) = 0 by decide +kernel]; simp

/-- **Without the third slots the extra edge can lie in the ring**: six different rays with `r 0 ⟂ r 2`.  So "it must join opposite third slots" needs
that `h 0` and `h 1` are in use, or at least different from the rays of the ring. -/
theorem short_occurs : ∃ r h : Fin 6 → E, ClosedRing r ∧ ThirdSlots r h ∧ IsRays (fun u : {u // present ∅ u} => twelve r h u) ∧
    extraPairs r h ∅ = {s(.inl 0, .inl 2)} := by
  let r : Fin 6 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0], ![1, 0, 1], ![-1, -1, 1], ![0, 1, 1]]
  have hr := ring_int r (by decide +kernel) (by decide +kernel)
  have hd := rays_int r (by decide +kernel) (by decide +kernel)
  obtain ⟨h, hh⟩ := exists_slots hr
  have hp : IsRays (fun u : {u // present ∅ u} => twelve (fun i => ofInt (r i)) h u) := by
    constructor
    · rintro ⟨i | i, p⟩
      exacts [hd.ne_zero i, p.elim]
    · rintro ⟨i | i, p⟩ ⟨j | j, q⟩ ij c
      exacts [hd.not_parallel i j (fun e => ij (by simp only [e])) c, q.elim, p.elim, p.elim]
  refine ⟨_, h, hr, hh, hp, ?_⟩
  have m : s(.inl 0, .inl 2) ∈ extraPairs (fun i => ofInt (r i)) h ∅ := by
    refine ⟨_, _, rfl, by decide, trivial, trivial, by decide, ?_⟩
    show ⟪ofInt (r 0), ofInt (r 2)⟫_ℝ = 0
    rw [inner_ofInt, show dotZ (r 0) (r 2) = 0 by decide +kernel]; simp
  have one : ∀ {e e'}, e ∈ extraPairs (fun i => ofInt (r i)) h ∅ → e' ∈ extraPairs (fun i => ofInt (r i)) h ∅ → e = e' := (Set.ncard_le_one_iff (Set.toFinite _)).1 (oneExtraPartial _ h ∅ hr hh hp).1
  exact Set.eq_singleton_iff_unique_mem.2 ⟨m, fun e he => one he m⟩

end OppositeSlots.Examples
