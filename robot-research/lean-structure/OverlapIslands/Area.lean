import OverlapIslands.Spread

/-!
# The area with one failure, from a certificate

`one_point`: the bound from one direction at which the most bases fail.  `two_steps`: if the bound is not reached,
the set of these directions has a positive share, and `spread` improves the bound.
-/

open scoped InnerProductSpace
open Classical TriangleRules OneMistake Islands

namespace OverlapIslands

open StarBases (sh c45 un norm_un)

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

lemma num_smul (p : E) {r : ℝ} (hr : r ≠ 0) : num x T (r • p) = num x T p := by
  have : cap x (r • p) = cap x p := by
    ext v
    have h : 0 < r ^ 2 := by positivity
    show ‖r • p‖ ^ 2 * ‖x v‖ ^ 2 < 2 * ⟪r • p, x v⟫_ℝ ^ 2 ↔ ‖p‖ ^ 2 * ‖x v‖ ^ 2 < 2 * ⟪p, x v⟫_ℝ ^ 2
    rw [norm_smul, inner_smul_left, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, conj_trivial]
    rw [show r ^ 2 * ‖p‖ ^ 2 * ‖x v‖ ^ 2 = r ^ 2 * (‖p‖ ^ 2 * ‖x v‖ ^ 2) by ring,
      show 2 * (r ^ 2 * ⟪p, x v⟫_ℝ ^ 2) = r ^ 2 * (2 * ⟪p, x v⟫_ℝ ^ 2) by ring]
    exact mul_lt_mul_iff_right₀ h
  unfold num; rw [this]

/-- The largest number of failing bases is attained at a unit vector. -/
lemma exists_max (x : V → E) (T : Finset (Finset V)) :
    ∃ M : ℕ, (∃ p : E, ‖p‖ = 1 ∧ num x T p = M) ∧ ∀ p : E, p ≠ 0 → num x T p ≤ M := by
  let P : ℕ → Prop := fun k => ∃ p : E, ‖p‖ = 1 ∧ num x T p = k
  have h0 : ∃ k, P k := ⟨_, EuclideanSpace.single 0 1, by simp, rfl⟩
  obtain ⟨k0, hk0⟩ := h0
  have b : ∀ k, P k → k ≤ T.card := by rintro k ⟨p, -, rfl⟩; exact num_le p
  refine ⟨Nat.findGreatest P T.card, Nat.findGreatest_spec (b _ hk0) hk0, fun p hp => ?_⟩
  have : P (num x T p) := ⟨un p, norm_un hp, num_smul p (inv_ne_zero (norm_ne_zero_iff.2 hp))⟩
  exact Nat.le_findGreatest (b _ this) this

/-- The lower bound for the test sum where `M` bases fail. -/
noncomputable def Cert.q (c : Cert) (T M : ℝ) : ℝ :=
  (3 * c.μ + c.lam) / 10 ^ 8 * T - (T - M) * ((c.μ - c.μ') / 10 ^ 8)

/-- The part of `E (m-1)(m-2)` that does not depend on the test; `D` = ordered pairs with the same ray. -/
noncomputable def Cert.del (c : Cert) (T D : ℝ) : ℝ :=
  T ^ 2 - 6 * T ^ 2 * (1 - c45) - 3 * T + 9 * T * (1 - c45) + 2 + 9 * T ^ 2 * (c.U / 10 ^ 11) + 3 * T ^ 2 * (c.V / 10 ^ 11)
    + D * (1 - c45 - pe c.Q 1 / (10 ^ 11 * 2 ^ 30))

/-- General form: test directions and a set `S`. -/
lemma area_test (hU : Uncolourable x T) {c : Cert} (hc : c.ok = true) {n : ℕ} (p : Fin n → E) (w : Fin n → ℝ)
    (hp : ∀ k, ‖p k‖ = 1) (w0 : ∀ k, 0 ≤ w k) (w1 : ∑ k, w k = 1) {M : ℝ} (hM : ∀ k, M ≤ num x T (p k))
    {R : ℝ} (hR : ∑ k, ∑ l, w k * w l * pe c.K (⟪p k, p l⟫_ℝ ^ 2) ≤ R * (10 ^ 17 * 2 ^ 30)) {t : ℝ} (ht : 0 ≤ t)
    {S : Set E} (mS : MeasurableSet S) (α : ℝ)
    (h : ∀ p : E, p ≠ 0 → α * (2 - num x T p) + ((num x T p : ℝ) - 1) * (num x T p - 2) ≤
      α * (single x T).indicator 1 p + α * S.indicator 1 p) :
    α * (2 - T.card + 3 * T.card * (1 - c45)) + c.del T.card (same T).card + 2 * t * c.q T.card M - t ^ 2 * R ≤
      α * (sh (single x T) + sh S) := by
  have h1 := moment hU mS α h
  have h2 := energy hU hc
  have h3 := energy_test hU hc Finset.univ p w (fun k _ => hp k) (fun k _ => w0 k) w1 (fun k _ => hM k) hR ht
  unfold Cert.del Cert.q
  linarith

/-- **One test direction**, at which `M` bases fail; nowhere more than `α + 1` fail. -/
theorem one_point (hU : Uncolourable x T) {c : Cert} (hc : c.ok = true) {M : ℕ} (hM : ∃ p : E, ‖p‖ = 1 ∧ num x T p = M)
    {α : ℕ} (hα : ∀ p : E, p ≠ 0 → num x T p ≤ α + 1) {R : ℝ} (hR : pe c.K 1 ≤ R * (10 ^ 17 * 2 ^ 30)) {t : ℝ} (ht : 0 ≤ t) :
    α * (2 - T.card + 3 * T.card * (1 - c45)) + c.del T.card (same T).card + 2 * t * c.q T.card M - t ^ 2 * R ≤
      α * sh (single x T) := by
  obtain ⟨p, np, hp⟩ := hM
  have := area_test hU hc (n := 1) (fun _ => p) (fun _ => 1) (fun _ => np) (fun _ => zero_le_one) (by simp)
    (M := M) (fun _ => by rw [hp]) (R := R) (by simpa [np] using hR) ht MeasurableSet.empty α ?_
  · have e : sh (∅ : Set E) = 0 := by simp [StarBases.sh]
    rwa [e, add_zero] at this
  · intro p hp
    have h1 := num_pos hU p
    have h2 := hα p hp
    simp only [Set.indicator_empty, mul_zero, add_zero]
    by_cases h : num x T p = 1
    · rw [Set.indicator_of_mem (show p ∈ single x T from h), h]; simp; linarith
    · rw [Set.indicator_of_notMem (show p ∉ single x T from h)]
      have a : (2:ℝ) ≤ num x T p := by exact_mod_cast (show 2 ≤ num x T p by omega)
      have b : (num x T p : ℝ) ≤ α + 1 := by exact_mod_cast h2
      nlinarith

/-- **The set where the most bases fail**: `M = α + 2`. -/
theorem big_set (hU : Uncolourable x T) {c : Cert} (hc : c.ok = true) {M : ℕ} (hM : ∃ p : E, ‖p‖ = 1 ∧ num x T p = M)
    {α : ℕ} (hMα : M = α + 2) (hα : ∀ p : E, p ≠ 0 → num x T p ≤ M) {R : ℝ} (hR : pe c.K 1 ≤ R * (10 ^ 17 * 2 ^ 30))
    {t : ℝ} (ht : 0 ≤ t) :
    α * (2 - T.card + 3 * T.card * (1 - c45)) + c.del T.card (same T).card + 2 * t * c.q T.card M - t ^ 2 * R ≤
      α * (sh (single x T) + sh {p | num x T p = M}) := by
  obtain ⟨p, np, hp⟩ := hM
  refine area_test hU hc (n := 1) (fun _ => p) (fun _ => 1) (fun _ => np) (fun _ => zero_le_one) (by simp)
    (M := M) (fun _ => by rw [hp]) (R := R) (by simpa [np] using hR) ht (measurable_num hU M) α ?_
  intro p hp
  have h1 := num_pos hU p
  have h2 := hα p hp
  have s0 : (0:ℝ) ≤ ({p | num x T p = M} : Set E).indicator 1 p := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have α0 : (0:ℝ) ≤ α := α.cast_nonneg
  by_cases h : num x T p = 1
  · rw [Set.indicator_of_mem (show p ∈ single x T from h), h]
    have := mul_nonneg α0 s0
    simp only [Pi.one_apply]; push_cast; linarith
  · rw [Set.indicator_of_notMem (show p ∉ single x T from h)]
    have a : (2:ℝ) ≤ num x T p := by exact_mod_cast (show 2 ≤ num x T p by omega)
    by_cases h' : num x T p = M
    · rw [Set.indicator_of_mem (show p ∈ {p | num x T p = M} from h'), h', hMα]
      simp only [Pi.one_apply]; push_cast; nlinarith
    · have b : (num x T p : ℝ) ≤ α + 1 := by exact_mod_cast (show num x T p ≤ α + 1 by omega)
      have := mul_nonneg α0 s0
      nlinarith

/-- **The improved bound** if that set has a share above `σ`. -/
theorem spread_bound (hU : Uncolourable x T) {c : Cert} (hc : c.ok = true) {K1 A κ ω : ℤ} (hs : c.sok K1 A κ ω = true)
    (hκ : 0 ≤ κ) {M α : ℕ} (hMα : M = α + 1) (hα : ∀ p : E, p ≠ 0 → num x T p ≤ M)
    {σ : ℝ} (s0 : 0 < σ) (s1 : σ < 1) (h : σ < sh {p | num x T p = M})
    {z0 : ℝ} (z1 : 4 / 5 ≤ z0) (z2 : z0 ^ 2 ≤ ω / 1000) {n : ℕ} {e D : ℝ}
    (hr : ∀ S' : Set E, (∃ p ∈ S', ‖p‖ = 1) → (∀ c : E, ∃ p ∈ S', ‖p‖ = 1 ∧ ⟪p, c⟫_ℝ ≤ ‖c‖ * (1 - σ)) → Reach S' n e)
    (hA : D ≤ A / 2) (hE : D ≤ κ * (1 + z0) * (1 - e ^ 2)) {R : ℝ} (hR : K1 - D ≤ R * (10 ^ 17 * 2 ^ 30)) {t : ℝ} (ht : 0 ≤ t) :
    α * (2 - T.card + 3 * T.card * (1 - c45)) + c.del T.card (same T).card + 2 * t * c.q T.card M - t ^ 2 * R ≤
      α * sh (single x T) := by
  obtain ⟨n, w, p, w0, w1, hp, hK⟩ := spread hs hκ (S := {p | num x T p = M})
    (fun r p hr hp => (num_smul p hr).trans hp) s0 s1 h z1 z2 hr hA hE
  have := area_test hU hc p w (fun k => (hp k).2) w0 w1 (M := M) (fun k => by rw [(hp k).1]) (hK.trans hR) ht
    MeasurableSet.empty α ?_
  · have e : sh (∅ : Set E) = 0 := by simp [StarBases.sh]
    rwa [e, add_zero] at this
  · intro p hp
    have h1 := num_pos hU p
    have h2 := hα p hp
    simp only [Set.indicator_empty, mul_zero, add_zero]
    by_cases h : num x T p = 1
    · rw [Set.indicator_of_mem (show p ∈ single x T from h), h]; simp; linarith
    · rw [Set.indicator_of_notMem (show p ∉ single x T from h)]
      have a : (2:ℝ) ≤ num x T p := by exact_mod_cast (show 2 ≤ num x T p by omega)
      have b : (num x T p : ℝ) ≤ α + 1 := by exact_mod_cast hMα ▸ h2
      nlinarith

lemma c45_bounds : (0.70710678118654 : ℝ) < c45 ∧ c45 < 0.70710678118655 := by
  unfold StarBases.c45
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

end OverlapIslands
