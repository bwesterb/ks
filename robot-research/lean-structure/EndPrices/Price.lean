import EndPrices.Count
import EndPrices.Rows

/-!
# Prices, and a certificate that also shares out the weights

The text bounds the sum of the weights `w(A(x), z(x))` by going through all possible numbers of bases
with 0, 1, 2, 3 shared rays and of shared rays between them.  Here this is replaced by five more whole
numbers per row (`perBase`, `perShared`, `toBase 1 .. 3`): a shared ray hands `toBase d` to each of its two
bases, `d` the number of shared rays of that base, and keeps at most `perShared`; then each base has at
most `perBase`.  So `∑ w ≤ perBase * T + perShared * s`, and no enumeration is needed.
-/

namespace EndPrices

open Classical TriangleRules
open SharedWinner (basesAt Shared)
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- The class of a ray: `true` for shared. -/
noncomputable def cls (G : SimpleGraph V) (v : V) : Bool := decide (IsShared G v)

/-- The value of the ray `v`. -/
noncomputable def valueAt (G : SimpleGraph V) (h α β : ℤ) (f : Bool → Bool → ℕ → ℤ) (v : V) : ℤ :=
  value h α β f (cls G v) (zz G v) (mm G v) (qq G v)

/-- The number of shared rays of a base. -/
noncomputable def dd (G : SimpleGraph V) (t : Finset V) : ℕ := {u ∈ t | IsShared G u}.card

theorem qq_le (v : V) : qq G v ≤ mm G v := Finset.card_filter_le _ _

/-- Types with extra neighbours have `k + 5 ≤ T`. -/
theorem kk_le (hP : ∀ v u, Partner G v u → kk G v + kk G u + 4 ≤ (bases G).card) (v : V) :
    mm G v = 0 ∨ kk G v + 5 ≤ (bases G).card := by
  by_cases h : mm G v = 0
  · exact Or.inl h
  right
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h)
  have hvu : Partner G v u := (Finset.mem_filter.1 hu).2
  have h1 := hP v u hvu
  have : 1 ≤ mm G u := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, partner_symm hvu⟩⟩
  unfold kk at *
  omega

/-- **(4) before any maximum is taken.** -/
theorem price_exact (hN : NoSquare G) (hf : Flat G)
    (hP : ∀ v u, Partner G v u → kk G v + kk G u + 4 ≤ (bases G).card)
    {h α β : ℤ} {f : Bool → Bool → ℕ → ℤ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hA : Allowed (bases G).card f) :
    2 * h * numExtra G ≤ α * (numShared G * (numShared G - 1))
      + β * (numPrivate G * (numPrivate G - 1)) + ∑ v, valueAt G h α β f v := by
  have pos : ∀ v u, Partner G v u → 1 ≤ kk G v := by
    intro v u hvu
    have : 1 ≤ mm G v := Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hvu⟩⟩
    unfold kk; omega
  have h1 := price_total (G := G) (fun v u => f (cls G v) (cls G u) (kk G v)) fun v u hvu =>
    hA _ _ _ _ (pos v u hvu) (pos u v (partner_symm hvu)) (hP v u hvu)
  have h1' : ∀ v, ∑ u ∈ partners G v, f (cls G v) (cls G u) (kk G v) =
      ((mm G v : ℤ) - qq G v) * f (cls G v) false (kk G v) + qq G v * f (cls G v) true (kk G v) := by
    intro v
    have hc := card_not (partners G v) (IsShared G)
    rw [← Finset.sum_filter_add_sum_filter_not (partners G v) (IsShared G),
      Finset.sum_congr rfl (g := fun _ => f (cls G v) true (kk G v)) fun u hu => by
        rw [show cls G u = true from decide_eq_true (Finset.mem_filter.1 hu).2],
      Finset.sum_congr (s₁ := {u ∈ partners G v | ¬IsShared G u}) rfl
        (g := fun _ => f (cls G v) false (kk G v)) fun u hu => by
        rw [show cls G u = false from decide_eq_false (Finset.mem_filter.1 hu).2],
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have : (({u ∈ partners G v | ¬IsShared G u}.card : ℕ) : ℤ) = mm G v - qq G v := by
      unfold mm qq; omega
    rw [this]
    unfold qq
    ring
  rw [Finset.sum_congr rfl fun v _ => h1' v] at h1
  have h2 := paths_general hN (Finset.univ.filter (IsShared G))
  have h3 := paths_general hN (Finset.univ.filter fun v => ¬IsShared G v)
  have h4 : (∑ v, (mm G v : ℤ)) = 2 * numExtra G := by exact_mod_cast sum_mm (G := G)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2 h3
  have h2' := mul_le_mul_of_nonneg_left h2 ha
  have h3' := mul_le_mul_of_nonneg_left h3 hb
  have key : ∑ v, valueAt G h α β f v = h * ∑ v, (mm G v : ℤ)
      - ∑ v, (((mm G v : ℤ) - qq G v) * f (cls G v) false (kk G v)
          + qq G v * f (cls G v) true (kk G v))
      - α * ∑ v, ((({u | G.Adj v u ∧ IsShared G u} : Finset V).card : ℤ) *
          (({u | G.Adj v u ∧ IsShared G u} : Finset V).card - 1)
          + if IsShared G v then (({u ∈ partners G v | IsShared G u} : Finset V).card : ℤ) else 0)
      - β * ∑ v, ((({u | G.Adj v u ∧ ¬IsShared G u} : Finset V).card : ℤ) *
          (({u | G.Adj v u ∧ ¬IsShared G u} : Finset V).card - 1)
          + if ¬IsShared G v then (({u ∈ partners G v | ¬IsShared G u} : Finset V).card : ℤ) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have e1 : ({u | G.Adj v u ∧ IsShared G u} : Finset V).card = zz G v + qq G v := sharedNbrs_eq v
    have e2 : zz G v + qq G v + ({u | G.Adj v u ∧ ¬IsShared G u} : Finset V).card =
        2 * numBases G v + mm G v := by rw [← sharedNbrs_eq]; exact nbrs_eq hN v
    have e3 : {u ∈ partners G v | IsShared G u}.card + {u ∈ partners G v | ¬IsShared G u}.card =
        mm G v := card_not _ _
    have e4 : {u ∈ partners G v | IsShared G u}.card = qq G v := rfl
    have e5 := numBases_eq hf v
    rw [e4] at e3
    have e2' : (({u | G.Adj v u ∧ ¬IsShared G u} : Finset V).card : ℤ) =
        2 * numBases G v + mm G v - (zz G v + qq G v) := by omega
    have e3' : (({u ∈ partners G v | ¬IsShared G u} : Finset V).card : ℤ) = mm G v - qq G v := by omega
    rw [e1, e2', e3', e4, e5]
    unfold valueAt value
    by_cases hs : IsShared G v
    · have : cls G v = true := decide_eq_true hs
      simp only [this, hs, if_true, not_true_eq_false, if_false, kk]
      push_cast; ring
    · have : cls G v = false := decide_eq_false hs
      simp only [this, hs, if_true, not_false_eq_true, if_false, kk, Bool.false_eq_true]
      push_cast; ring
  rw [key, h4]
  change α * _ ≤ α * ((numShared G : ℤ) * (numShared G - 1)) at h2'
  change β * _ ≤ β * ((numPrivate G : ℤ) * (numPrivate G - 1)) at h3'
  linarith

/-! ### Where the shared mates are -/

/-- The shared mates of `v`, base by base. -/
theorem zz_sum (hN : NoSquare G) (v : V) :
    zz G v + (if IsShared G v then numBases G v else 0) = ∑ t ∈ basesAt (bases G) v, dd G t := by
  have e : {u ∈ mates G v | IsShared G u} =
      (basesAt (bases G) v).biUnion fun t => {u ∈ t.erase v | IsShared G u} := by
    ext u
    simp only [mates, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_erase, mem_basesAt]
    constructor
    · rintro ⟨⟨hvu, h⟩, hu⟩
      rw [partner_iff] at h
      by_contra hn
      exact h ⟨hvu, fun ⟨t, ht, h1, h2⟩ => hn ⟨t, ⟨ht, h1⟩, ⟨hvu.ne', h2⟩, hu⟩⟩
    · rintro ⟨t, ⟨ht, hv⟩, ⟨hne, hu⟩, hs⟩
      exact ⟨⟨adj_of ht hv hu hne.symm, fun h => (partner_iff.1 h).2 ⟨t, ht, hv, hu⟩⟩, hs⟩
  unfold zz
  rw [e, Finset.card_biUnion]
  · have : (if IsShared G v then numBases G v else 0) =
        ∑ t ∈ basesAt (bases G) v, if IsShared G v then 1 else 0 := by
      rw [Finset.sum_const]; unfold numBases; split_ifs <;> simp
    rw [this, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hv := (mem_basesAt.1 ht).2
    unfold dd
    rw [Finset.filter_erase]
    split_ifs with hs
    · exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hv, hs⟩)
    · rw [Finset.erase_eq_of_notMem fun h => hs (Finset.mem_filter.1 h).2, add_zero]
  · intro s hs t ht hst
    refine Finset.disjoint_left.2 fun u h1 h2 => ?_
    rw [Finset.mem_coe, mem_basesAt] at hs ht
    rw [Finset.mem_filter, Finset.mem_erase] at h1 h2
    exact hst (base_unique hN hs.1 ht.1 h1.1.1 h1.1.2 hs.2 h2.1.2 ht.2)

theorem dd_le {t : Finset V} (ht : t ∈ bases G) : dd G t ≤ 3 :=
  (Finset.card_filter_le _ _).trans (mem_bases.1 ht).card_eq.le

/-- Number of bases, `d` shared rays each at most `D`: what the weights add up to. -/
theorem weights_le (hN : NoSquare G) (hf : Flat G) {D : ℕ} (hD : ∀ t ∈ bases G, dd G t ≤ D)
    (w : Bool → ℕ → ℤ) (Y S : ℤ) (μ : ℕ → ℤ)
    (h1 : ∀ d ≤ D, d ≤ 3 → (3 - d) * w false d + d * μ d ≤ Y)
    (h2 : ∀ i j, 1 ≤ i → i ≤ D → i ≤ 3 → 1 ≤ j → j ≤ D → j ≤ 3 → w true (i + j - 2) ≤ S + μ i + μ j) :
    ∑ v, w (cls G v) (zz G v) ≤ Y * (bases G).card + S * numShared G := by
  let ν : V → Finset V → ℤ := fun v t => if IsShared G v then μ (dd G t) else w false (dd G t)
  have a1 : ∀ v, w (cls G v) (zz G v) ≤
      (if IsShared G v then S else 0) + ∑ t ∈ basesAt (bases G) v, ν v t := by
    intro v
    have hz := zz_sum hN v
    have hr := numBases_eq hf v
    by_cases hs : IsShared G v
    · rw [if_pos hs] at hr hz
      obtain ⟨s, t, hst, e⟩ := Finset.card_eq_two.1 hr
      have hs' : s ∈ basesAt (bases G) v := by rw [e]; simp
      have ht' : t ∈ basesAt (bases G) v := by rw [e]; simp
      rw [mem_basesAt] at hs' ht'
      rw [e, Finset.sum_pair hst, hr] at hz
      rw [e, Finset.sum_pair hst]
      have d1 : 1 ≤ dd G s := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨hs'.2, hs⟩⟩
      have d2 : 1 ≤ dd G t := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨ht'.2, hs⟩⟩
      have := h2 _ _ d1 (hD s hs'.1) (dd_le hs'.1) d2 (hD t ht'.1) (dd_le ht'.1)
      rw [show cls G v = true from decide_eq_true hs, show zz G v = dd G s + dd G t - 2 by omega]
      simp only [ν, if_pos hs]
      linarith
    · rw [if_neg hs] at hr hz
      obtain ⟨t, e⟩ := Finset.card_eq_one.1 hr
      rw [e, Finset.sum_singleton] at hz
      rw [e, Finset.sum_singleton, show cls G v = false from decide_eq_false hs,
        show zz G v = dd G t by omega]
      simp [ν, if_neg hs]
  have a2 : ∑ v, ∑ t ∈ basesAt (bases G) v, ν v t = ∑ t ∈ bases G, ∑ v ∈ t, ν v t := by
    unfold SharedWinner.basesAt
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_filter, Finset.filter_univ_mem]
  have a3 : ∀ t ∈ bases G, ∑ v ∈ t, ν v t ≤ Y := by
    intro t ht
    have h3 : dd G t + {u ∈ t | ¬IsShared G u}.card = 3 := by
      rw [← (mem_bases.1 ht).card_eq]; exact card_not t (IsShared G)
    rw [← Finset.sum_filter_add_sum_filter_not t (IsShared G),
      Finset.sum_congr rfl (g := fun _ => μ (dd G t)) fun u hu => if_pos (Finset.mem_filter.1 hu).2,
      Finset.sum_congr (s₁ := {u ∈ t | ¬IsShared G u}) rfl (g := fun _ => w false (dd G t))
        fun u hu => if_neg (Finset.mem_filter.1 hu).2,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have := h1 _ (hD t ht) (dd_le ht)
    have e : (({u ∈ t | ¬IsShared G u}.card : ℕ) : ℤ) = 3 - dd G t := by omega
    rw [e]
    change (dd G t : ℤ) * _ + _ ≤ _
    linarith
  calc ∑ v, w (cls G v) (zz G v)
      ≤ ∑ v, ((if IsShared G v then S else 0) + ∑ t ∈ basesAt (bases G) v, ν v t) :=
        Finset.sum_le_sum fun v _ => a1 v
    _ = S * numShared G + ∑ t ∈ bases G, ∑ v ∈ t, ν v t := by
        rw [Finset.sum_add_distrib, a2, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rfl
    _ ≤ S * numShared G + ∑ t ∈ bases G, Y := by
        have := Finset.sum_le_sum a3
        linarith
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem zz_le (hN : NoSquare G) (hf : Flat G) {D : ℕ} (hD : ∀ t ∈ bases G, dd G t ≤ D) (v : V) :
    zz G v ≤ maxz D (cls G v) := by
  have hz := zz_sum hN v
  have hr := numBases_eq hf v
  have hs : ∑ t ∈ basesAt (bases G) v, dd G t ≤ numBases G v * D := by
    unfold numBases
    rw [← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun t ht => hD t (mem_basesAt.1 ht).1
  by_cases h : IsShared G v
  · rw [show cls G v = true from decide_eq_true h]
    rw [if_pos h] at hr hz
    rw [hr] at hs hz
    simp only [maxz]; omega
  · rw [show cls G v = false from decide_eq_false h]
    rw [if_neg h] at hr hz
    rw [hr] at hs
    obtain ⟨t, e⟩ := Finset.card_eq_one.1 hr
    have ht : t ∈ basesAt (bases G) v := by rw [e]; simp
    rw [mem_basesAt] at ht
    rw [e, Finset.sum_singleton] at hz
    have h3 : dd G t < 3 := by
      rw [← (mem_bases.1 ht.1).card_eq]
      exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨v, ht.2, h⟩)
    have := hD t ht.1
    simp only [maxz]; omega

/-! ### Certificates -/

/-- **A valid row gives a bound.** -/
theorem row_sound (hN : NoSquare G) (hf : Flat G)
    (hP : ∀ v u, Partner G v u → kk G v + kk G u + 4 ≤ (bases G).card) {D : ℕ}
    (hD : ∀ t ∈ bases G, dd G t ≤ D) (R : Row) {T : ℕ} (hT : (bases G).card = T)
    {gain : Bool → ℕ → ℕ → ℕ → ℤ} (hR : R.Valid T D gain) :
    2 * R.h * numExtra G + ∑ v, gain (cls G v) (zz G v) (mm G v) (qq G v) ≤
      R.α * (numShared G * (numShared G - 1)) + R.β * (numPrivate G * (numPrivate G - 1))
        + R.perBase * T + R.perShared * numShared G := by
  subst hT
  obtain ⟨ha, hb, h2, hv, h3, h4⟩ := hR
  have hA : Allowed (bases G).card (R.price (bases G).card) := by
    intro A B k l hk hl hkl
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hl
    exact h2 A B k (by omega) l (by omega) (by omega)
  have e1 := price_exact hN hf hP (h := R.h) ha hb hA
  have e2 := weights_le hN hf hD R.weight R.perBase R.perShared (fun d => R.toBase.getD d 0)
    (fun d hd _ => h3 d (by omega)) (fun i j i1 iD _ j1 jD _ => by
      have := h4 (i - 1) (by omega) (j - 1) (by omega)
      rwa [show i - 1 + (j - 1) = i + j - 2 by omega, Nat.sub_add_cancel i1, Nat.sub_add_cancel j1]
        at this)
  have e3 : ∑ v, valueAt G R.h R.α R.β (R.price (bases G).card) v
      + ∑ v, gain (cls G v) (zz G v) (mm G v) (qq G v) ≤ ∑ v, R.weight (cls G v) (zz G v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have hk := kk_le hP v
    unfold kk at hk
    exact hv (cls G v) (zz G v) (Nat.lt_succ_of_le (zz_le hN hf hD v)) (mm G v) (by
      rcases hk with hk | hk
      · have : 0 < (bases G).card := by
          have := hf v
          unfold numBases at this
          exact (by omega : 0 < (basesAt (bases G) v).card).trans_le
            (Finset.card_le_card (Finset.filter_subset _ _))
        omega
      · omega) (qq G v) (Nat.lt_succ_of_le (qq_le v)) hk
  linarith

end EndPrices
