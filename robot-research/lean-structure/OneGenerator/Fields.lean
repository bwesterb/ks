import OneGenerator.Main
import CosineField.Units

/-!
# Which totally real fields occur (049, section 4)

* `two_or_sqrt_two`: `x` any Kochen-Specker system, `e` any orthogonal frame.  If all absolute
  values of ratios of nonzero coordinates are integer powers of one number, and every embedding of the
  coordinate field into the complex numbers is real, then `Γ = 2^ℤ` and the field is `ℚ`, or
  `Γ = (√2)^ℤ` and the field is `ℚ(√2)`.
-/

open scoped InnerProductSpace
open TriangleRules CosineField

namespace OneGenerator

/-! ### A number whose conjugates are real -/

/-- An algebraic number with only one conjugate is rational. -/
theorem rational_of_one_conj {K : Type*} [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K] (c : K)
    (z : ℂ) (h : ∀ f : K →ₐ[ℚ] ℂ, f c = z) : ∃ q : ℚ, algebraMap ℚ K q = c := by
  have hi : IsIntegral ℚ c := Algebra.IsIntegral.isIntegral c
  have r := Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly ℂ c (F := ℚ) (K := K)
  have s : (minpoly ℚ c).rootSet ℂ ⊆ {z} := by
    rw [← r]; rintro _ ⟨f, rfl⟩; exact h f
  have card := Polynomial.card_rootSet_eq_natDegree (K := ℂ) (minpoly.irreducible hi).separable
    (IsAlgClosed.splits _)
  have le : Fintype.card ((minpoly ℚ c).rootSet ℂ) ≤ 1 := by
    rw [Fintype.card_le_one_iff]
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    exact Subtype.ext ((s hx).trans (s hy).symm)
  have pos := minpoly.natDegree_pos hi
  exact (minpoly.natDegree_eq_one_iff).1 (by omega)

/-- `t^a + t^b` determines `|t|` if `a`, `b` have the same parity and the sum is 1. -/
theorem abs_eq {t u : ℝ} (h0 : 0 < t) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hp : a % 2 = b % 2)
    (H : t ^ a + t ^ b = 1) (hu : u ^ a + u ^ b = 1) : |u| = t := by
  have e : |u| ^ a + |u| ^ b = 1 := by
    rcases Nat.even_or_odd a with p | p
    · have q : Even b := by rw [Nat.even_iff] at p ⊢; omega
      rw [p.pow_abs, q.pow_abs]; exact hu
    · have q : Odd b := by rw [Nat.odd_iff] at p ⊢; omega
      have : 0 ≤ u := by
        by_contra hn
        have h1 := p.pow_neg (not_le.1 hn)
        have h2 := q.pow_neg (not_le.1 hn)
        linarith
      rw [abs_of_nonneg this]; exact hu
  rcases lt_trichotomy |u| t with l | l | l
  · have h1 := pow_lt_pow_left₀ l (abs_nonneg u) ha.ne'
    have h2 := pow_lt_pow_left₀ l (abs_nonneg u) hb.ne'
    linarith
  · exact l
  · have h1 := pow_lt_pow_left₀ l h0.le ha.ne'
    have h2 := pow_lt_pow_left₀ l h0.le hb.ne'
    linarith

/-- A rational number that is an algebraic integer is an integer. -/
theorem int_of_integral {q : ℚ} (h : IsIntegral ℤ (q : ℝ)) : ∃ n : ℤ, (n : ℚ) = q := by
  have : IsIntegral ℤ q := by
    have e : (q : ℝ) = algebraMap ℚ ℝ q := rfl
    rw [e] at h
    exact isIntegral_algebraMap_iff.1 h
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact ⟨n, by simpa using hn⟩

/-- `t^a + t^b = 1` with `a < b`: `t` is an algebraic integer. -/
theorem integral_of_lt {t : ℝ} {a b : ℕ} (hb : 0 < b) (l : a < b) (H : t ^ a + t ^ b = 1) :
    IsIntegral ℤ t := by
  refine ⟨Polynomial.X ^ b + (Polynomial.X ^ a - 1), Polynomial.monic_X_pow_add ?_, by
    simp; linarith⟩
  refine (Polynomial.degree_sub_le _ _).trans_lt ?_
  rw [Polynomial.degree_X_pow, Polynomial.degree_one, max_lt_iff]
  exact ⟨by exact_mod_cast l, by exact_mod_cast hb⟩

/-- All conjugates of `t` have absolute value `t`; if they are real, `t²` is rational. -/
theorem sq_rational {t : ℝ} (h0 : 0 < t) (hS : SameParity t)
    (hr : AllReal (Subfield.closure {t})) : ∃ q : ℚ, (q : ℝ) = t ^ 2 := by
  obtain ⟨a, b, ha, hb, hp, H⟩ := hS
  have ta : IsAlgebraic ℚ t := by
    refine ⟨Polynomial.X ^ a + Polynomial.X ^ b - 1, fun h => ?_, by simp [H]⟩
    have := congrArg (Polynomial.eval 0) h
    simp [ha.ne', hb.ne'] at this
  have all : ∀ z ∈ Subfield.closure {t}, IsAlgebraic ℚ z := by
    intro z hz
    refine Subfield.closure_induction (p := fun z _ => IsAlgebraic ℚ z) ?_ ?_ ?_ ?_ ?_ ?_ hz
    · rintro _ rfl; exact ta
    · exact isAlgebraic_one
    · intro x y _ _ hx hy; exact hx.add hy
    · intro x _ hx; exact hx.neg
    · intro x _ hx; exact hx.inv
    · intro x y _ _ hx hy; exact hx.mul hy
  have : Algebra.IsAlgebraic ℚ (Subfield.closure {t}) := ⟨fun z => by
    have := all z z.2
    exact (isAlgebraic_algHom_iff (algebraMap (Subfield.closure {t}) ℝ).toRatAlgHom
      (algebraMap (Subfield.closure {t}) ℝ).injective).1 this⟩
  let τ : Subfield.closure {t} := ⟨t, Subfield.subset_closure rfl⟩
  have Hτ : τ ^ a + τ ^ b = 1 := Subtype.ext H
  obtain ⟨q, hq⟩ := rational_of_one_conj (τ ^ 2) ((t ^ 2 : ℝ) : ℂ) fun f => by
    have im : (f τ).im = 0 := hr (f : Subfield.closure {t} →+* ℂ) τ
    have e : f τ = ((f τ).re : ℂ) := Complex.ext (by simp) (by simp [im])
    have h := congrArg f Hτ
    rw [map_add, map_pow, map_pow, map_one, e] at h
    have h' : (f τ).re ^ a + (f τ).re ^ b = 1 := by exact_mod_cast h
    have sq := congrArg (· ^ 2) (abs_eq h0 ha hb hp H h')
    simp only [sq_abs] at sq
    rw [map_pow, e, ← sq]; push_cast; rfl
  exact ⟨q, by simpa using congrArg Subtype.val hq⟩

/-- **The arithmetic of section 4.**  `t^a + t^b = 1` with `a`, `b` of the same parity and `ℚ(t)`
totally real: only `t = 1/2` and `t = 1/√2`. -/
theorem half_or_sqrt_half {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (hS : SameParity t)
    (hr : AllReal (Subfield.closure {t})) : t = 2⁻¹ ∨ t = (√2)⁻¹ := by
  obtain ⟨q, hq⟩ := sq_rational h0 hS hr
  obtain ⟨a, b, ha, hb, hp, H⟩ := hS
  have no : ¬IsIntegral ℤ t := by
    intro h
    have h2 := h.pow 2
    rw [← hq] at h2
    obtain ⟨n, hn⟩ := int_of_integral h2
    have e : (n : ℝ) = t ^ 2 := by rw [← hq, ← hn]; simp
    have p1 : (0 : ℝ) < n := by rw [e]; positivity
    have p2 : (n : ℝ) < 1 := by rw [e]; nlinarith
    have p1' : 0 < n := by exact_mod_cast p1
    have p2' : n < 1 := by exact_mod_cast p2
    omega
  rcases lt_trichotomy a b with l | l | l
  · exact absurd (integral_of_lt hb l H) no
  swap
  · exact absurd (integral_of_lt ha l (by linarith)) no
  subst l
  have ra : t⁻¹ ^ a = 2 := by
    have := pow_pos h0 a
    rw [inv_pow, inv_eq_iff_eq_inv]; linarith
  have ri : IsIntegral ℤ t⁻¹ := IsIntegral.of_pow ha (by rw [ra]; simpa using isIntegral_algebraMap (R := ℤ) (A := ℝ) (x := 2))
  have h2 := ri.pow 2
  have eq : ((q⁻¹ : ℚ) : ℝ) = t⁻¹ ^ 2 := by push_cast; rw [hq, inv_pow]
  rw [← eq] at h2
  obtain ⟨n, hn⟩ := int_of_integral h2
  have e : (n : ℝ) = t⁻¹ ^ 2 := by rw [← eq, ← hn]; simp
  have r1 : 1 < t⁻¹ := (one_lt_inv₀ h0).2 h1
  have n1 : (1 : ℝ) < n := by rw [e]; nlinarith
  have n1' : 1 < n := by exact_mod_cast n1
  have na : (n : ℝ) ^ a = 4 := by rw [e, ← pow_mul, mul_comm, pow_mul, ra]; norm_num
  have na' : n ^ a = 4 := by exact_mod_cast na
  have a2 : a ≤ 2 := by
    by_contra hc
    have h3 : (2 : ℤ) ^ a ≤ n ^ a := pow_le_pow_left₀ (by norm_num) (by omega) a
    have h4 : (2 : ℤ) ^ 3 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) (by omega)
    omega
  have : a = 1 ∨ a = 2 := by omega
  rcases this with rfl | rfl
  · left; rw [pow_one] at ra; rw [← ra, inv_inv]
  · right
    rw [← ra, Real.sqrt_sq (inv_pos.2 h0).le, inv_inv]

/-! ### From a Kochen-Specker system and a frame to coordinates -/

/-- The coordinates in the frame `e`. -/
noncomputable def toCoord (e : Fin 3 → E) (p : E) : E := WithLp.toLp 2 fun i => coord e p i

theorem inner_toCoord {e : Fin 3 → E} (he : IsAxes e) (p q : E) :
    ⟪toCoord e p, toCoord e q⟫_ℝ = ⟪p, q⟫_ℝ := by
  rw [he.inner p q, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [toCoord, mul_comm]

theorem isKS_toCoord {V : Type} {x : V → E} (hx : IsKS x) {e : Fin 3 → E} (he : IsAxes e) :
    IsKS (toCoord e ∘ x) := by
  refine ⟨fun v h => hx.ne_zero v ?_, fun v w hvw r h => hx.not_parallel v w hvw r ?_, ?_⟩
  · have := inner_toCoord he (x v) (x v)
    rw [show toCoord e (x v) = 0 from h, inner_zero_left] at this
    exact inner_self_eq_zero.1 this.symm
  · have h' : ∀ q, ⟪x w, q⟫_ℝ = ⟪r • x v, q⟫_ℝ := by
      intro q
      rw [← inner_toCoord he, show toCoord e (x w) = r • toCoord e (x v) from h,
        real_inner_smul_left, real_inner_smul_left, inner_toCoord he]
    exact ext_inner_right ℝ h'
  · simp only [Function.comp, inner_toCoord he]
    exact hx.uncolourable

/-- Every group of powers of `g` is the group of powers of one of its elements. -/
theorem exists_generator {V : Type} {x : V → E} {e : Fin 3 → E} {g : ℝ}
    (hg : ∀ r ∈ gamma x e, ∃ n : ℤ, r = g ^ n) :
    ∃ s ∈ gamma x e, (gamma x e : Set ℝ) = powers s := by
  have hg' : ∀ r ∈ gamma x e, ∃ n : ℤ, r = |g| ^ n := fun r hr => by
    obtain ⟨n, hn⟩ := hg r hr
    exact ⟨n, by rw [← abs_zpow, ← hn, abs_of_pos (gamma_pos hr)]⟩
  rcases (abs_nonneg g).eq_or_lt with z | pos
  · -- `g = 0`: only the number 1
    refine ⟨1, Submonoid.one_mem _, Set.ext fun r => ⟨fun hr => ⟨0, ?_⟩, ?_⟩⟩
    · obtain ⟨n, hn⟩ := hg' r hr
      rw [← z] at hn
      by_cases n0 : n = 0
      · rw [hn, n0]; simp
      · rw [zero_zpow n n0] at hn; exact absurd hn (gamma_pos hr).ne'
    · rintro ⟨n, rfl⟩; rw [one_zpow]; exact Submonoid.one_mem _
  let H : AddSubgroup ℤ :=
    { carrier := {n | |g| ^ n ∈ gamma x e}
      zero_mem' := by change |g| ^ (0 : ℤ) ∈ gamma x e; rw [zpow_zero]; exact Submonoid.one_mem _
      add_mem' := fun {a b} ha hb => by
        change |g| ^ (a + b) ∈ gamma x e; rw [zpow_add₀ pos.ne']; exact Submonoid.mul_mem _ ha hb
      neg_mem' := fun {a} ha => by
        change |g| ^ (-a) ∈ gamma x e; rw [zpow_neg]; exact gamma_inv ha }
  obtain ⟨k, hk⟩ := Int.subgroup_cyclic H
  have km : k ∈ H := by rw [hk]; exact AddSubgroup.subset_closure rfl
  refine ⟨|g| ^ k, km, Set.ext fun r => ⟨fun hr => ?_, ?_⟩⟩
  · obtain ⟨n, rfl⟩ := hg' r hr
    have : n ∈ H := hr
    rw [hk, AddSubgroup.mem_closure_singleton] at this
    obtain ⟨m, rfl⟩ := this
    exact ⟨m, by rw [← zpow_mul, smul_eq_mul, mul_comm]⟩
  · rintro ⟨n, rfl⟩
    have : n * k ∈ H := by
      have := H.zsmul_mem km n
      rwa [smul_eq_mul] at this
    rw [← zpow_mul, mul_comm]; exact this

theorem powers_inv (s : ℝ) : powers s⁻¹ = powers s := by
  ext r
  exact ⟨fun ⟨n, h⟩ => ⟨-n, by rw [h, inv_zpow, zpow_neg]⟩,
    fun ⟨n, h⟩ => ⟨-n, by rw [h, inv_zpow, zpow_neg, inv_inv]⟩⟩

/-- `Γ` a group of powers of `t`: the coordinate field is exactly `ℚ(t)`. -/
theorem coordField_eq_closure {V : Type} {x : V → E} {e : Fin 3 → E} {t : ℝ}
    (hg : (gamma x e : Set ℝ) = powers t) : coordField x e = Subfield.closure {t} := by
  apply le_antisymm
  · refine Subfield.closure_le.2 fun r hr => ?_
    have : |r| ∈ (gamma x e : Set ℝ) := Submonoid.subset_closure ⟨r, hr, rfl⟩
    rw [hg] at this
    obtain ⟨n, hn⟩ := this
    have m : t ^ n ∈ Subfield.closure {t} := zpow_mem (Subfield.subset_closure (Set.mem_singleton t)) n
    rcases abs_choice r with h | h
    · rw [h] at hn; rw [hn]; exact m
    · have : r = -t ^ n := by linarith
      rw [this]; exact Subfield.neg_mem _ m
  · refine Subfield.closure_le.2 (Set.singleton_subset_iff.2 ?_)
    have : t ∈ (gamma x e : Set ℝ) := by rw [hg]; exact ⟨1, by simp⟩
    refine Submonoid.closure_induction (motive := fun r _ => r ∈ coordField x e) ?_
      (Subfield.one_mem _) (fun _ _ _ _ => Subfield.mul_mem _) this
    rintro _ ⟨r, hr, rfl⟩
    have := Subfield.subset_closure (s := ratios x e) hr
    rcases abs_choice r with h | h <;> rw [h]
    exacts [this, Subfield.neg_mem _ this]

/-- A Kochen-Specker system whose group `Γ` in some frame consists of powers of `t`, `0 < t < 1`,
satisfies (1). -/
theorem sameParity_of_gamma {V : Type} {x : V → E} (hx : IsKS x) {e : Fin 3 → E} (he : IsAxes e)
    {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (hg : ∀ r ∈ gamma x e, ∃ n : ℤ, r = t ^ n) :
    SameParity t :=
  sameParity_of_ks h0 h1 (isKS_toCoord hx he) fun v _ i j hi hj =>
    hg _ (Submonoid.subset_closure ⟨_, ⟨v, i, j, hi, hj, rfl⟩, rfl⟩)

/-- **Field consequence (math-model 049).**  `x` a Kochen-Specker system, `e` an orthogonal frame
(not necessarily a base of the system), `Γ` the group generated by the absolute values of the ratios
of nonzero coordinates within one ray.  If `Γ` is cyclic and every embedding of the coordinate field
into `ℂ` is real, then `Γ = 2^ℤ` with field `ℚ`, or `Γ = (√2)^ℤ` with field `ℚ(√2)`. -/
theorem two_or_sqrt_two {V : Type} {x : V → E} (hx : IsKS x) {e : Fin 3 → E} (he : IsAxes e)
    {g : ℝ} (hg : ∀ r ∈ gamma x e, ∃ n : ℤ, r = g ^ n) (hr : AllReal (coordField x e)) :
    ((gamma x e : Set ℝ) = powers 2 ∧ coordField x e = ⊥) ∨
      ((gamma x e : Set ℝ) = powers √2 ∧ coordField x e = Subfield.closure {√2}) := by
  obtain ⟨s, hs, hgs⟩ := exists_generator hg
  have s0 := gamma_pos hs
  -- a generator below 1
  obtain ⟨t, t0, t1, hgt⟩ : ∃ t, 0 < t ∧ t < 1 ∧ (gamma x e : Set ℝ) = powers t := by
    rcases lt_trichotomy s 1 with l | l | l
    · exact ⟨s, s0, l, hgs⟩
    · exfalso
      obtain ⟨p, hp, q, hq, -, -, pq⟩ := gamma_sum_one hx he
      have one : ∀ r ∈ gamma x e, r = 1 := fun r hr => by
        have : r ∈ powers s := hgs ▸ hr
        obtain ⟨n, hn⟩ := this
        rw [hn, l, one_zpow]
      rw [one p hp, one q hq] at pq
      norm_num at pq
    · exact ⟨s⁻¹, inv_pos.2 s0, inv_lt_one_of_one_lt₀ l, by rw [powers_inv, hgs]⟩
  have hS := sameParity_of_gamma hx he t0 t1 fun r hr => by
    have : r ∈ powers t := hgt ▸ hr
    exact this
  rw [coordField_eq_closure hgt] at hr
  rcases half_or_sqrt_half t0 t1 hS hr with rfl | rfl
  · left
    rw [powers_inv] at hgt
    refine ⟨hgt, ?_⟩
    rw [coordField_eq_closure hgt]
    refine le_antisymm (Subfield.closure_le.2 (Set.singleton_subset_iff.2 ?_)) bot_le
    exact ofNat_mem _ 2
  · right
    rw [powers_inv] at hgt
    exact ⟨hgt, coordField_eq_closure hgt⟩

/-- **Rays without a coordinate 0 only.**  If the ratios of the interior rays of a Kochen-Specker
system are `± tⁿ` and `ℚ(t)` is totally real, then `t = 1/2` or `t = 1/√2`; nothing is asked of the
rays in the coordinate planes of the frame. -/
theorem interior_half_or_sqrt_half {V : Type} {x : V → E} (hx : IsKS x) {e : Fin 3 → E}
    (he : IsAxes e) {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (hX : ∀ v, InProgInterior t (toCoord e (x v))) (hr : AllReal (Subfield.closure {t})) :
    t = 2⁻¹ ∨ t = (√2)⁻¹ :=
  half_or_sqrt_half h0 h1 (sameParity_of_ks h0 h1 (isKS_toCoord hx he) hX) hr

/-- `Mathlib`'s totally real number fields satisfy the hypothesis. -/
theorem allReal_of_totallyReal (K : Subfield ℝ) [NumberField K] [NumberField.IsTotallyReal K] :
    AllReal K := by
  intro f z
  have hr : NumberField.ComplexEmbedding.IsReal f :=
    NumberField.InfinitePlace.isReal_mk_iff.1 (NumberField.IsTotallyReal.isReal _)
  rw [← NumberField.ComplexEmbedding.IsReal.coe_embedding_apply hr z]
  exact Complex.ofReal_im _

/-- The same with `Mathlib`'s definition of a totally real number field. -/
theorem two_or_sqrt_two' {V : Type} {x : V → E} (hx : IsKS x) {e : Fin 3 → E} (he : IsAxes e)
    {g : ℝ} (hg : ∀ r ∈ gamma x e, ∃ n : ℤ, r = g ^ n) [NumberField (coordField x e)]
    [NumberField.IsTotallyReal (coordField x e)] :
    ((gamma x e : Set ℝ) = powers 2 ∧ coordField x e = ⊥) ∨
      ((gamma x e : Set ℝ) = powers √2 ∧ coordField x e = Subfield.closure {√2}) :=
  two_or_sqrt_two hx he hg (allReal_of_totallyReal _)

end OneGenerator
