import EndpointCaps.Count

/-!
# Prices with three kinds of rays (math-model 031, "Three small certificates")

`cert`: the sum of the local values bounds the number of extra pairs, for any number of bases.
`sum_weights`: weights that are linear in `z` at the shared rays, summed base by base.
-/

namespace EndpointCaps

open Classical TriangleRules
open EndPrices
open SharedWinner (basesAt Shared)
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- A certificate: `h, α, β, γ/2, δ/2` of the text and the prices `f(a, j, k)`, `k = 1, …, 5`, in the order
`CC, CW, CL, WC, WW, WL, LC, LW, LL`. -/
structure Cert where
  (h α β γ δ : ℤ)
  (f : List (List ℤ))

/-- The price of an end at a ray of class `a` with value `k`, pointing to a ray of class `j`. -/
def Cert.price (R : Cert) (a j k : ℕ) : ℤ := (R.f.getD (3 * a + j) []).getD (k - 1) 0

/-- The expression of the text that is maximised, at a ray of class `a` with `z` shared mates and
`q, r, s` extra neighbours of the classes 0, 1, 2. -/
def Cert.value (R : Cert) (a z q r s : ℕ) : ℤ :=
  R.h * (q + r + s) - q * R.price a 0 (z + (q + r + s) + q) - r * R.price a 1 (z + (q + r + s) + q)
    - s * R.price a 2 (z + (q + r + s) + q)
    - R.α * (((z : ℤ) + q) * (z + q - 1) + if a = 0 then (q : ℤ) else 0)
    - R.β * ((2 - a : ℕ) * s) - R.γ * (if a = 2 then (s : ℤ) else 0) - R.δ * (if a = 0 then (q : ℤ) else 0)

/-- Multipliers not negative; the prices of the two ends of a pair add up to at most 0. -/
def Cert.Ok (R : Cert) (T : ℕ) : Prop :=
  0 ≤ R.α ∧ 0 ≤ R.β ∧ 0 ≤ R.γ ∧ 0 ≤ R.δ ∧
  ∀ a < 3, ∀ b < 3, ∀ k < T - 6, ∀ l < T - 6, k + l + 6 ≤ T → R.price a b (k + 1) + R.price b a (l + 1) ≤ 0

instance (R : Cert) (T : ℕ) : Decidable (R.Ok T) := by unfold Cert.Ok; infer_instance

noncomputable def valueAt (R : Cert) (G : SimpleGraph V) (v : V) : ℤ :=
  R.value (kind G v) (zz G v) (ends G 0 v) (ends G 1 v) (ends G 2 v)

theorem kk_eq (v : V) : zz G v + (ends G 0 v + ends G 1 v + ends G 2 v) + ends G 0 v = kk G v := by
  unfold kk; rw [mm_eq, ends_zero]

/-- **The price argument**, for any number `T` of bases. -/
theorem cert (hN : NoSquare G) (hf : Flat G)
    (hP : ∀ v u, Partner G v u → kk G v + kk G u + 4 ≤ (bases G).card)
    (h5 : ∀ v, kk G v + 6 ≤ (bases G).card) {R : Cert} (hR : R.Ok (bases G).card) :
    2 * R.h * numExtra G ≤ ∑ v, valueAt R G v + R.α * (numShared G * (numShared G - 1))
      + R.β * ((Lo G).card * (NL G).card) + R.γ * ((Lo G).card * ((Lo G).card - 1))
      + R.δ * ∑ v, (if IsShared G v then (qq G v : ℤ) else 0) := by
  obtain ⟨ha, hb, hc, hd, hA⟩ := hR
  have pos : ∀ v u, Partner G v u → 1 ≤ kk G v := by
    intro v u hvu
    have : 1 ≤ mm G v := Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hvu⟩⟩
    unfold kk; omega
  have h1 := price_total (G := G) (fun v u => R.price (kind G v) (kind G u) (kk G v)) fun v u hvu => by
    have a1 := pos v u hvu
    have a2 := pos u v (partner_symm hvu)
    have a3 := hP v u hvu
    have a4 := h5 v
    have a5 := h5 u
    have := hA (kind G v) (kind_lt v) (kind G u) (kind_lt u) (kk G v - 1) (by omega) (kk G u - 1) (by omega) (by omega)
    rwa [Nat.sub_add_cancel a1, Nat.sub_add_cancel a2] at this
  have h1' : ∀ v, ∑ u ∈ partners G v, R.price (kind G v) (kind G u) (kk G v) =
      ends G 0 v * R.price (kind G v) 0 (kk G v) + ends G 1 v * R.price (kind G v) 1 (kk G v)
        + ends G 2 v * R.price (kind G v) 2 (kk G v) := by
    intro v
    rw [← Finset.sum_fiberwise_of_maps_to (g := kind G) (t := Finset.range 3)
      (fun u _ => by simpa using kind_lt u)]
    have : ∀ j, ∑ u ∈ partners G v with kind G u = j, R.price (kind G v) (kind G u) (kk G v) =
        ends G j v * R.price (kind G v) j (kk G v) := fun j => by
      rw [Finset.sum_congr rfl (g := fun _ => R.price (kind G v) j (kk G v)) fun u hu => by
        rw [(Finset.mem_filter.1 hu).2], Finset.sum_const, nsmul_eq_mul]; rfl
    simp only [this, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [Finset.sum_congr rfl fun v _ => h1' v] at h1
  have h2 := paths_general hN (Finset.univ.filter (IsShared G))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
  have h2' := mul_le_mul_of_nonneg_left h2 ha
  have h3 : ∑ v, (((2 - kind G v : ℕ) : ℤ) * ends G 2 v) ≤ (Lo G).card * (NL G).card := by
    have := sum_beta hN hf; rw [mul_comm (NL G).card] at this; exact_mod_cast this
  have h4 : ∑ v, (if kind G v = 2 then (ends G 2 v : ℤ) else 0) ≤ (Lo G).card * ((Lo G).card - 1) := by
    have := sum_gamma hN hf
    have : (∑ v, (if kind G v = 2 then (ends G 2 v : ℤ) else 0)) + (Lo G).card ≤
        (Lo G).card * (Lo G).card := by exact_mod_cast this
    linarith
  have h3' := mul_le_mul_of_nonneg_left h3 hb
  have h4' := mul_le_mul_of_nonneg_left h4 hc
  have h5 : (∑ v, (mm G v : ℤ)) = 2 * numExtra G := by exact_mod_cast sum_mm (G := G)
  have key : ∑ v, valueAt R G v = R.h * ∑ v, (mm G v : ℤ)
      - ∑ v, (ends G 0 v * R.price (kind G v) 0 (kk G v) + ends G 1 v * R.price (kind G v) 1 (kk G v)
        + ends G 2 v * R.price (kind G v) 2 (kk G v))
      - R.α * ∑ v, ((({u | G.Adj v u ∧ IsShared G u} : Finset V).card : ℤ) *
          (({u | G.Adj v u ∧ IsShared G u} : Finset V).card - 1)
          + if IsShared G v then (({u ∈ partners G v | IsShared G u} : Finset V).card : ℤ) else 0)
      - R.β * ∑ v, (((2 - kind G v : ℕ) : ℤ) * ends G 2 v)
      - R.γ * ∑ v, (if kind G v = 2 then (ends G 2 v : ℤ) else 0)
      - R.δ * ∑ v, (if IsShared G v then (qq G v : ℤ) else 0) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have e1 : ({u | G.Adj v u ∧ IsShared G u} : Finset V).card = zz G v + ends G 0 v := by
      rw [ends_zero]; exact sharedNbrs_eq v
    have e4 : {u ∈ partners G v | IsShared G u}.card = ends G 0 v := (ends_zero v).symm
    unfold valueAt Cert.value
    rw [e1, e4, kk_eq, mm_eq, ← ends_zero]
    simp only [kind_zero]
    push_cast; ring
  rw [h5] at key
  change R.α * _ ≤ R.α * ((numShared G : ℤ) * (numShared G - 1)) at h2'
  linarith

/-- Shared rays with weight `A - B z`, private ones with weight `w (zz)`: the sum, base by base. -/
theorem sum_weights (hN : NoSquare G) (hf : Flat G) (A B : ℤ) (w : ℕ → ℤ) :
    ∑ v, (if IsShared G v then A - B * zz G v else w (zz G v)) =
      A * numShared G + ∑ t ∈ bases G, ((3 - dd G t) * w (dd G t) - B * (dd G t * (dd G t - 1))) := by
  let ν : V → Finset V → ℤ := fun v t => if IsShared G v then -B * (dd G t - 1) else w (dd G t)
  have a1 : ∀ v, (if IsShared G v then A - B * zz G v else w (zz G v)) =
      (if IsShared G v then A else 0) + ∑ t ∈ basesAt (bases G) v, ν v t := by
    intro v
    have hz := zz_sum hN v
    have hr := numBases_eq hf v
    by_cases hs : IsShared G v
    · rw [if_pos hs] at hr hz
      simp only [if_pos hs, ν]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have : ((zz G v : ℤ)) + numBases G v = ∑ t ∈ basesAt (bases G) v, (dd G t : ℤ) := by exact_mod_cast hz
      rw [← this]; unfold numBases; ring
    · rw [if_neg hs] at hr
      obtain ⟨t, e⟩ := Finset.card_eq_one.1 hr
      have ht : t ∈ basesAt (bases G) v := by rw [e]; simp
      rw [mem_basesAt] at ht
      simp only [if_neg hs, ν, e, Finset.sum_singleton, dd_private hN hf hs ht.1 ht.2, zero_add]
  have a2 : ∑ v, ∑ t ∈ basesAt (bases G) v, ν v t = ∑ t ∈ bases G, ∑ v ∈ t, ν v t := by
    unfold SharedWinner.basesAt
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_filter, Finset.filter_univ_mem]
  rw [Finset.sum_congr rfl fun v _ => a1 v, Finset.sum_add_distrib, a2, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have h3 : dd G t + {u ∈ t | ¬IsShared G u}.card = 3 := by
    rw [← (mem_bases.1 ht).card_eq]; exact card_not t (IsShared G)
  rw [← Finset.sum_filter_add_sum_filter_not t (IsShared G),
    Finset.sum_congr rfl (g := fun _ => -B * ((dd G t : ℤ) - 1)) fun u hu => if_pos (Finset.mem_filter.1 hu).2,
    Finset.sum_congr (s₁ := {u ∈ t | ¬IsShared G u}) rfl (g := fun _ => w (dd G t))
      fun u hu => if_neg (Finset.mem_filter.1 hu).2,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have e : (({u ∈ t | ¬IsShared G u}.card : ℕ) : ℤ) = 3 - dd G t := by omega
  rw [e]
  change (dd G t : ℤ) * _ + _ = _
  ring

/-- Sums over the bases, by the number of shared rays. -/
theorem sum_numWith {M : Type*} [CommRing M] (F : ℕ → M) :
    ∑ t ∈ bases G, F (dd G t) =
      numWith G 0 * F 0 + numWith G 1 * F 1 + numWith G 2 * F 2 + numWith G 3 * F 3 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := dd G) (t := Finset.range 4)
    (fun t ht => by have := dd_le ht; simp; omega)]
  have : ∀ j, ∑ t ∈ bases G with dd G t = j, F (dd G t) = numWith G j * F j := fun j => by
    rw [Finset.sum_congr rfl (g := fun _ => F j) fun t ht => by rw [(Finset.mem_filter.1 ht).2],
      Finset.sum_const, nsmul_eq_mul]; rfl
  simp only [this, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

end EndpointCaps
