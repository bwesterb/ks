import AngularCost.Back

/-!
# The angular cost of switching off marked rays: main theorems (math-model 065b)  READ THIS

`Capped x T A p` (in `Statement.lean`): `p` is a unit vector, the finite set `T` consists of bases of nonzero vectors, the marks `A` are less than 45 degrees
from `p`, and every member of `T` contains a mark.  No hypothesis on the number of rays, on repeated rays or on other bases of the system.

(1) `angular_cost`; its sharper form `angular_cost_heights`.  (2) `common_radius`, `radius_attained_iff`.  Section 1: `example_rings`.
Sections 3 and 4: `equality_iff`.
-/

open scoped InnerProductSpace
open Classical TriangleRules Exchange Cutting QuadrantSwitches

namespace AngularCost

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {A : Set V} {p : E}

/-- "Just one mark": two rays of a base are never both in the open cap. -/
theorem exactly_one_mark (C : Capped x T A p) {t : Finset V} (ht : t ∈ T) : ∃! s, s ∈ t ∧ s ∈ A := C.exactly_one ht

/-- **Theorem (1).**  If the marks cannot all be 0, then `∑ r(s) asin (tan² θ_s) ≥ π`; the sum is over the marks in required bases, `r(s)` is the number of
required bases through `s`, and `θ_s` the angle between the lines of `s` and `p`. -/
theorem angular_cost (C : Capped x T A p) (h : ¬CanSwitchOff x T A) :
    Real.pi ≤ ∑ s ∈ usedMarks T A, (times T s : ℝ) * Real.arcsin (Real.tan (lineAngle p (x s)) ^ 2) := C.pi_le h

/-- The sharper inequality of section 2, with the heights of the unmarked rays: `f(b_x) + f(b_y)` summed over the bases. -/
theorem angular_cost_heights (C : Capped x T A p) (h : ¬CanSwitchOff x T A) : Real.pi ≤ ∑ t ∈ T, ∑ v ∈ t with v ∉ A, tilt p (x v) := by
  rw [← Finset.sum_congr rfl fun t ht => C.loss_eq ht]
  exact spin_bound C.unit C.ne_zero C.orth h

/-- **The bound (2).**  If all used marks are within `ρ < 45°` of `p`, then there are at least three required bases, and `ρ ≥ atan √(sin (π/T))`. -/
theorem common_radius (C : Capped x T A p) (h : ¬CanSwitchOff x T A) {ρ : ℝ} (hρ : ∀ s ∈ usedMarks T A, lineAngle p (x s) ≤ ρ) (h4 : ρ < Real.pi / 4) :
    3 ≤ T.card ∧ Real.arctan (Real.sqrt (Real.sin (Real.pi / T.card))) ≤ ρ := C.radius h hρ h4

/-- **Section 1: the examples.**  For every `m = 3, 7, 11, ...` and every orthonormal frame `p, a, b` the `6 m` rays are on different lines, the `2 m` required
sets are bases with one mark each, all marks are at the angle `atan √(sin (π/(2m)))`, they cannot all be 0, and the sum in (1) is `π`. -/
theorem example_rings {a b : E} (hp : ‖p‖ = 1) (X : Axes p a b) {m : ℕ} [NeZero m] (hm : m % 4 = 3) :
    IsRays (ringRay p a b m) ∧ Capped (ringRay p a b m) (ringBases m) (ringMarks m) p ∧ (ringBases m).card = 2 * m ∧
      (∀ s ∈ ringMarks m, lineAngle p (ringRay p a b m s) = Real.arctan (Real.sqrt (Real.sin (Real.pi / (2 * m))))) ∧
      ¬CanSwitchOff (ringRay p a b m) (ringBases m) (ringMarks m) ∧
      ∑ s ∈ usedMarks (ringBases m) (ringMarks m), (times (ringBases m) s : ℝ) * Real.arcsin (Real.tan (lineAngle p (ringRay p a b m s)) ^ 2) = Real.pi :=
  ⟨ringRays hp X hm, ring_capped hp X (by omega), ringBases_card m, fun _ hs => (ringMark_cap hp X (by omega) hs).2, ring_stuck hp X hm, ring_sum hp X hm⟩

/-- **Sections 3 and 4: equality.**  The rays are on different lines.  The marks cannot all be 0 and the sum is exactly `π` if and only if the required bases whose
mark is not on the line of `p` are the bases of the example of some size `m = 4 n + 3`, in some orthonormal frame `p, a, b`. -/
theorem equality_iff (hx : IsRays x) (C : Capped x T A p) :
    (¬CanSwitchOff x T A ∧ ∑ s ∈ usedMarks T A, (times T s : ℝ) * Real.arcsin (Real.tan (lineAngle p (x s)) ^ 2) = Real.pi) ↔
      ∃ n : ℕ, ∃ a b, Axes p a b ∧ ∃ F, IsTwoRings x (T.filter fun t => ∃ s ∈ t, s ∈ A ∧ lineAngle p (x s) ≠ 0) A p a b (4 * n + 3) F := by
  constructor
  · rintro ⟨h, eq⟩
    obtain ⟨h1, h2, h3⟩ := C.tight h eq
    exact Tight.classify ⟨C, hx, h, h1, h3⟩ h2
  · rintro ⟨n, a, b, X, F, R⟩
    have hm : (4 * n + 3) % 4 = 3 := by omega
    exact ⟨R.stuck C.unit X hm (Finset.filter_subset _ _), R.sum C X hm⟩

theorem radius_ring (m : ℕ) : leastRadius (2 * m) = Real.arctan (Real.sqrt (Real.sin (Real.pi / (2 * m)))) := by
  unfold leastRadius; push_cast; rfl

theorem radius_mem {N : ℕ} (h : 3 ≤ N) : leastRadius N < Real.pi / 4 ∧ Real.arcsin (Real.tan (leastRadius N) ^ 2) = Real.pi / N := by
  have hpi := Real.pi_pos
  have hN : (3 : ℝ) ≤ N := by exact_mod_cast h
  have h0 : 0 < Real.pi / N := by positivity
  have h1 : Real.pi / N < Real.pi / 2 := by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have s0 : 0 < Real.sin (Real.pi / N) := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have s1 : Real.sin (Real.pi / N) < 1 := by rw [← Real.sin_pi_div_two]; exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl h1
  unfold leastRadius
  constructor
  · rw [← Real.arctan_one]
    exact Real.arctan_strictMono (by rw [Real.sqrt_lt' one_pos]; linarith)
  · rw [Real.tan_arctan, Real.sq_sqrt s0.le, Real.arcsin_sin (by linarith) h1.le]

/-- **The least radius (2) is attained exactly for `N ≡ 6 (mod 8)` bases.** -/
theorem radius_attained_iff (N : ℕ) (hN : 3 ≤ N) :
    (∃ (V : Type) (x : V → E) (T : Finset (Finset V)) (A : Set V) (p : E), IsRays x ∧ Capped x T A p ∧ ¬CanSwitchOff x T A ∧ T.card = N ∧
      ∀ s ∈ usedMarks T A, lineAngle p (x s) ≤ Real.arctan (Real.sqrt (Real.sin (Real.pi / N)))) ↔ N % 8 = 6 := by
  have hpi := Real.pi_pos
  constructor
  · rintro ⟨V, x, T, A, p, hx, C, h, c, hr⟩
    obtain ⟨g, hg, e⟩ := C.mark h
    obtain ⟨r1, r2⟩ := radius_mem hN
    have N0 : (0 : ℝ) < N := by have : (3 : ℝ) ≤ N := by exact_mod_cast hN
                                linarith
    have le : ∀ t ∈ T, cost p (x (g t)) ≤ Real.pi / N := fun t ht => by
      have a := (lineAngle_mem p (x (g t))).1
      have b := hr _ (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨t, ht, (hg t ht).1⟩, (hg t ht).2⟩)
      change _ ≤ leastRadius N at b
      have c : Real.tan (lineAngle p (x (g t))) ≤ Real.tan (leastRadius N) := by
        rcases b.eq_or_lt with b | b
        · rw [b]
        · exact (Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) b).le
      have d := Real.tan_nonneg_of_nonneg_of_le_pi_div_two a (by linarith)
      rw [← r2]; exact Real.arcsin_le_arcsin (by gcongr)
    have k := C.pi_le h
    have k2 := Finset.sum_le_sum le
    have k3 : ∑ _t ∈ T, Real.pi / N = Real.pi := by rw [Finset.sum_const, c, nsmul_eq_mul]; field_simp
    have eq := le_antisymm ((e fun s => cost p (x s)).le.trans (k2.trans k3.le)) k
    have each := (Finset.sum_eq_sum_iff_of_le le).1 (by rw [k3, ← e fun s => cost p (x s)]; exact eq)
    obtain ⟨n, a, b, X, F, R⟩ := (equality_iff hx C).1 ⟨h, eq⟩
    have all : (T.filter fun t => ∃ s ∈ t, s ∈ A ∧ lineAngle p (x s) ≠ 0) = T := by
      refine Finset.filter_true_of_mem fun t ht => ⟨g t, (hg t ht).1, (hg t ht).2, fun z => ?_⟩
      have := each t ht
      unfold cost at this; rw [z] at this
      have pos : 0 < Real.pi / N := by positivity
      have z0 : (0 : ℝ) = Real.pi / N := by simpa using this
      linarith
    have card := congrArg Finset.card R.bases
    rw [all, c, Finset.card_image_of_injective _ (Finset.image_injective R.inj), ringBases_card] at card
    omega
  · intro h
    obtain ⟨n, hn⟩ : ∃ n, N = 2 * (4 * n + 3) := ⟨N / 8, by omega⟩
    have hp : ‖(!₂[0, 0, 1] : E)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
    obtain ⟨a, b, X⟩ := exists_axes (unit_ne hp)
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := example_rings hp X (m := 4 * n + 3) (by omega)
    refine ⟨_, _, _, _, _, h1, h2, h5, h3.trans hn.symm, fun s hs => ?_⟩
    rw [h4 s (Finset.mem_filter.1 hs).2, hn]; push_cast; exact le_rfl

end AngularCost
