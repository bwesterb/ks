import HighMultiplicity.Numbers
import HighMultiplicity.Paid
import HighMultiplicity.Mates

/-!
# Prices of the types, and a check of certificates

A shared ray has *type* `(r, b, c)`: `r` bases, `b` of them with two and `c` with three shared rays.  For the slope `155524` (no savings) or `226524`
(savings `71000`), `pN` is twice an upper bound of its cost minus slope times `m`.

A certificate is a linear bound `pN ≤ p (r-1) + e + k (z² - 2c)` for all types.  Its sum over the shared rays needs only
`∑ (r-1) = 3N - n`, their number, and (2) of 046g.  So no list of types of a whole system (the 252,000 multisets of 046g) is needed.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace HighMultiplicity

open Classical TriangleRules
open PatternRule TakeOver FlatBudget
open NoFourfold (Covered Shared through)
open ReflectedRepairs (mass vv cm ex priv pay kk uplus)

/-- The saving at a private ray with `m = 1`. -/
def sv (s : Bool) : ℕ := cond s 71000 0
/-- The price of an extra pair at one of its ends. -/
def sl (s : Bool) : ℕ := 155524 + sv s

/-- `K_ab` of 046 for a ray in two bases, `b` of them with two, `c` with three shared rays. -/
def kN (s : Bool) : ℕ → ℕ → ℕ
  | 0, 0 => cond s 16827 158827
  | 1, 0 => cond s 155976 234937
  | 2, 0 => cond s 311048 379476
  | 0, 1 => 311048
  | 1, 1 => 466572
  | _, _ => 622096

/-- The largest number of shared mates in one base. -/
def jj (b c : ℕ) : ℕ := if 0 < c then 2 else if 0 < b then 1 else 0

/-- The largest value of `hN - 2 sl m` for `m < k`, and the value at `m = 10` of one tangent. -/
def top (s : Bool) (r b c : ℕ) : ℕ → ℕ
  | 0 => 2 * (116430 * r + 118508 * (10 + (b + 2 * c))) - 2 * sl s * 10
  | m + 1 => max (top s r b c m) (hN r (b + 2 * c) (jj b c) m - 2 * sl s * m)

/-- Twice the price of a type. -/
def pN (s : Bool) (r b c : ℕ) : ℕ := if r = 2 then 2 * kN s b c else top s r b c 10 + sv s * b

lemma top_ge (s : Bool) (r b c : ℕ) {m k : ℕ} (h : m < k) : hN r (b + 2 * c) (jj b c) m - 2 * sl s * m ≤ top s r b c k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact (ih h).trans (le_max_left _ _)
    · exact le_max_right _ _

lemma top_zero (s : Bool) (r b c k : ℕ) : 2 * (116430 * r + 118508 * (10 + (b + 2 * c))) - 2 * sl s * 10 ≤ top s r b c k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (le_max_left _ _)

lemma sl_ge (s : Bool) : 155524 ≤ sl s := by unfold sl; omega

lemma hN_le (r z j m : ℕ) : hN r z j m ≤ 2 * (116430 * r + 118508 * (m + z)) := by
  have h : hN r z j m ≤ 2 * cN r (m + z) := by
    unfold hN; dsimp only; split_ifs
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact min_le_left _ _
  have : cN r (m + z) ≤ 116430 * r + 118508 * (m + z) := min_le_left _ _
  omega

/-- The price of a high ray. -/
theorem price_high (s : Bool) {r b c : ℕ} (h : r ≠ 2) (m : ℕ) :
    hN r (b + 2 * c) (jj b c) m + sv s * b ≤ 2 * sl s * m + pN s r b c := by
  unfold pN; rw [ite_eq_right h]
  rcases Nat.lt_or_ge m 10 with hm | hm
  · have := top_ge s r b c hm; omega
  · have h1 := top_zero s r b c 10
    have h2 := hN_le r (b + 2 * c) (jj b c) m
    have h3 := sl_ge s
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h4 : 155524 * k ≤ sl s * k := Nat.mul_le_mul_right _ h3
    have h5 : 2 * sl s * (10 + k) = 2 * sl s * 10 + 2 * (sl s * k) := by ring
    omega

/-- The price of a ray in two bases. -/
theorem price_two (s : Bool) {b c m : ℕ} (h : b + c ≤ 2) (hm : b + 2 * c = 1 → 1 ≤ m) :
    2 * (uplus (jj b c) (b + 2 * c - jj b c) m : ℝ) ≤ 2 * sl s * m + pN s 2 b c := by
  have key := @ReflectedRepairs.centre_crit (sv s) (Nat.cast_nonneg _) (by cases s <;> norm_num [sv]) (jj b c) (b + 2 * c - jj b c) m
    (by unfold jj; split_ifs <;> omega) (by unfold jj; split_ifs <;> omega) (fun ⟨h1, h2⟩ => hm (by unfold jj at h1 h2; split_ifs at h1 h2 <;> omega))
  have e : kk (sv s) (jj b c) (b + 2 * c - jj b c) ≤ kN s b c := by
    have hb : b ≤ 2 := by omega
    have hc : c ≤ 2 := by omega
    interval_cases b <;> interval_cases c <;> first | omega | (cases s <;> norm_num [jj, kk, kN, sv])
  have e2 : (sl s : ℝ) = 155524 + sv s := by unfold sl; push_cast; rfl
  unfold pN; rw [ite_eq_left rfl, e2]; push_cast; linarith

section System
variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

omit [Fintype V] in
/-- The type of a shared ray. -/
lemma type_of (hT : ∀ t ∈ T, G.IsNClique 3 t) {v : V} (hv : Shared T v) : zz T v = occ T 2 v + 2 * occ T 3 v ∧
    most T v = jj (occ T 2 v) (occ T 3 v) := ⟨(zz_eq hT hv).1, most_eq hT hv⟩

/-- **(3) of 046g**, twice: for both slopes. -/
theorem budget (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) (hG : GraphUncolourable G T)
    (hA : Active G T) (s : Bool) :
    2 * 10 ^ 7 + 4 * sv s * (priv T).card ≤ 4 * sl s * numExtra G T +
      ∑ v with Shared T v, pN s (mult T v) (occ T 2 v) (occ T 3 v) := by
  -- one shared ray
  have hi : ∀ v, Shared T v → mult T v ≠ 2 → 2 * mass (Lo G T x v) + sv s * occ T 2 v ≤
      2 * sl s * ex G T v + pN s (mult T v) (occ T 2 v) (occ T 3 v) := fun v hv h => by
    have h1 := lo_high cN_bound hx hT hL hv
    rw [high_cN, (type_of hT hv).1, (type_of hT hv).2] at h1
    have h2 : ((hN _ _ _ _ + sv s * occ T 2 v : ℕ) : ℝ) ≤ ((_ : ℕ) : ℝ) :=
      Nat.cast_le.2 (price_high s (b := occ T 2 v) (c := occ T 3 v) h (ex G T v))
    push_cast at h2; linarith
  have lo : ∀ v, Shared T v → mult T v = 2 → 2 * (uplus (most T v) (zz T v - most T v) (ex G T v) : ℝ) ≤
      2 * sl s * ex G T v + pN s (mult T v) (occ T 2 v) (occ T 3 v) := fun v hv h => by
    obtain ⟨e1, e2⟩ := type_of hT hv
    have := price_two s (b := occ T 2 v) (c := occ T 3 v) (m := ex G T v) (by have := (zz_eq hT hv).2; omega)
      (fun h' => hA.2 v h (by omega))
    rw [e2, e1, h]; exact this
  -- the sum of `m`
  have e := ReflectedRepairs.sum_ex (G := G) (T := T)
  have split : ∑ v with Shared T v, ((2 * sl s * ex G T v + pN s (mult T v) (occ T 2 v) (occ T 3 v)) / 2 : ℝ) =
      sl s * ∑ v with Shared T v, (ex G T v : ℝ) + (∑ v with Shared T v, (pN s (mult T v) (occ T 2 v) (occ T 3 v) : ℝ)) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have main : (10:ℝ) ^ 7 ≤ (sl s * ∑ v ∈ priv T, (ex G T v : ℝ) - 2 * sv s * (priv T).card) +
      ∑ v with Shared T v, ((2 * sl s * ex G T v + pN s (mult T v) (occ T 2 v) (occ T 3 v)) / 2 : ℝ) := by
    cases s with
    | true =>
      have h := paid_sum hx hT hL hG fun v hv => shared_pay hx hT hL
        (C := (2 * sl true * ex G T v + pN true (mult T v) (occ T 2 v) (occ T 3 v)) / 2)
        (fun h => by have := hi v hv h; have e : ((sv true : ℕ) : ℝ) = 71000 := by norm_num [sv]
                     rw [e] at this; linarith) (fun h => by linarith [lo v hv h])
      have p : ∑ v ∈ priv T, pay (ex G T v) ≤ ∑ v ∈ priv T, ((sl true : ℝ) * ex G T v - 2 * sv true) :=
        Finset.sum_le_sum fun v hv => by
          have := ReflectedRepairs.pay_crit (r := 71000) (by norm_num) le_rfl (hA.1 v hv)
          norm_num [sl, sv] at this ⊢; linarith
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at p
      linarith
    | false =>
      have h := cover hx hT hG
      have h1 : (10 : ℝ) ^ 7 ≤ ∑ v with Covered T v, mass (Lo G T x v) := by unfold mass; rw [← Finset.mul_sum]; linarith
      rw [ReflectedRepairs.sum_split] at h1
      have p1 : ∑ v ∈ priv T, mass (Lo G T x v) ≤ ∑ v ∈ priv T, (sl false : ℝ) * ex G T v := Finset.sum_le_sum fun v hv => by
        have a1 := ReflectedRepairs.lo_private hx hT hL (ReflectedRepairs.mem_priv.1 hv)
        have a2 := ReflectedRepairs.vv_lin (ex G T v)
        have a3 : (0:ℝ) ≤ (ex G T v - 2 : ℕ) := Nat.cast_nonneg _
        change _ ≤ (vv (ex G T v) : ℝ) at a1
        norm_num [sl, sv]; linarith
      have p2 : ∑ v with Shared T v, mass (Lo G T x v) ≤ ∑ v with Shared T v,
          ((2 * sl false * ex G T v + pN false (mult T v) (occ T 2 v) (occ T 3 v)) / 2 : ℝ) := Finset.sum_le_sum fun v hv => by
        have hv := (Finset.mem_filter.1 hv).2
        by_cases h : mult T v = 2
        · have := lo v hv h
          obtain ⟨s, t, hst, e, e1, e2, hle⟩ := two_type h
          have tb := ReflectedRepairs.table ReflectedRepairs.two_centre_bounds hx hT hL hst e
          have up := ReflectedRepairs.ups_ge (cm T s v) (cm T t v) (ex G T v)
          have up' : ((ReflectedRepairs.us (cm T s v) (cm T t v) (ex G T v) : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 up
          unfold ReflectedRepairs.ups at up'
          rw [max_eq_left hle, min_eq_right hle, e1, e2] at up'
          change mass _ ≤ ((ReflectedRepairs.us (cm T s v) (cm T t v) (ex G T v) : ℕ) : ℝ) at tb
          rw [e1, e2] at tb
          linarith
        · have := hi v hv h
          have e : ((sv false : ℕ) : ℝ) = 0 := by norm_num [sv]
          rw [e] at this; linarith
      rw [← Finset.mul_sum] at p1
      have e : ((sv false : ℕ) : ℝ) = 0 := by norm_num [sv]
      rw [e]; linarith
  rw [split] at main
  have : (2 * 10 ^ 7 + 4 * sv s * (priv T).card : ℝ) ≤ 4 * sl s * numExtra G T +
      ∑ v with Shared T v, (pN s (mult T v) (occ T 2 v) (occ T 3 v) : ℝ) := by linarith [congrArg (fun y => 2 * (sl s : ℝ) * y) e]
  exact_mod_cast this

/-! ### Certificates -/

/-- `pN ≤ p (r-1) + e + k (z² - 2c)`. -/
def Fits (s : Bool) (p e k : ℤ) (r b c : ℕ) : Prop := (pN s r b c : ℤ) ≤ p * (r - 1) + e + k * ((b + 2 * c) ^ 2 - 2 * c)

instance (s : Bool) (p e k : ℤ) (r b c : ℕ) : Decidable (Fits s p e k r b c) := by unfold Fits; infer_instance

/-- **The sum of a certificate** over the shared rays: `w = 3|T| - n`, `h` shared rays. -/
theorem cert_sum (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hG : GraphUncolourable G T) (hA : Active G T)
    (s : Bool) {p e k : ℤ} (hk : 0 ≤ k) (hF : ∀ v, Shared T v → Fits s p e k (mult T v) (occ T 2 v) (occ T 3 v)) :
    2 * 10 ^ 7 + 4 * (sv s : ℤ) * (priv T).card ≤ 4 * sl s * numExtra G T + p * (3 * T.card - (T.biUnion id).card) + e * numSh T +
      k * (numSh T * (numSh T - 1)) := by
  have hL := linear_of_embedding hx hT
  have h1 : (2 * 10 ^ 7 + 4 * sv s * (priv T).card : ℤ) ≤ 4 * sl s * numExtra G T +
      ∑ v with Shared T v, (pN s (mult T v) (occ T 2 v) (occ T 3 v) : ℤ) := by
    exact_mod_cast budget (pos_of hx) hT hL hG hA s
  have h2 := Finset.sum_le_sum fun v (hv : v ∈ Finset.univ.filter (Shared T)) => hF v (Finset.mem_filter.1 hv).2
  have h3 : (∑ v with Shared T v, zz T v ^ 2 : ℤ) ≤ numSh T * (numSh T - 1) + 6 * bases T 3 := by
    have := mate_count x G T hx hT
    have e : ((numSh T * (numSh T - 1) : ℕ) : ℤ) = numSh T * (numSh T - 1) := by
      rcases Nat.eq_zero_or_pos (numSh T) with h | h
      · rw [h]; simp
      · push_cast [Nat.cast_sub h]; ring
    rw [← e]; exact_mod_cast this
  have h4 : (∑ v with Shared T v, (occ T 3 v : ℤ)) = 3 * bases T 3 := by exact_mod_cast sum_occ (T := T) 3
  have h5 : (∑ v with Shared T v, ((mult T v : ℤ) - 1)) = 3 * T.card - (T.biUnion id).card := by
    have := sum_mult hT
    have e : (∑ v with Shared T v, ((mult T v : ℤ) - 1)) = ((∑ v with Shared T v, (mult T v - 1) : ℕ) : ℤ) := by
      push_cast
      refine Finset.sum_congr rfl fun v hv => ?_
      have := shared_iff.1 (Finset.mem_filter.1 hv).2
      rw [Nat.cast_sub (by unfold mult; omega)]; rfl
    rw [e]; omega
  have h6 : ∑ v with Shared T v, (((occ T 2 v : ℤ) + 2 * occ T 3 v) ^ 2 - 2 * occ T 3 v) ≤ (numSh T : ℤ) * (numSh T - 1) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h4]
    have : ∑ v with Shared T v, ((occ T 2 v : ℤ) + 2 * occ T 3 v) ^ 2 = ∑ v with Shared T v, (zz T v ^ 2 : ℤ) :=
      Finset.sum_congr rfl fun v hv => by rw [(type_of hT (Finset.mem_filter.1 hv).2).1]; push_cast; rfl
    rw [this]; linarith
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h5, Finset.sum_const, nsmul_eq_mul] at h2
  have h7 := mul_le_mul_of_nonneg_left h6 hk
  have e : ((Finset.univ.filter (Shared T)).card : ℤ) = numSh T := rfl
  rw [e] at h2
  linarith

end System

/-- A certificate `(s, p, e, k)`. -/
abbrev Cert := Bool × ℤ × ℤ × ℤ

/-- All types with at most `R` bases. -/
def FitsAll (q : Cert) (R : ℕ) : Prop :=
  ∀ r < R + 1, ∀ b < r + 1, ∀ c < r + 1, 2 ≤ r → b + c ≤ r → Fits q.1 q.2.1 q.2.2.1 q.2.2.2 r b c

instance (q : Cert) (R : ℕ) : Decidable (FitsAll q R) := by unfold FitsAll; infer_instance

end HighMultiplicity
