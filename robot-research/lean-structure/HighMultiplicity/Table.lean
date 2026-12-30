import HighMultiplicity.Check

/-!
# One inequality for all numbers of rays and bases, and ray-critical systems
-/

namespace HighMultiplicity

open Classical TriangleRules
open FlatBudget
open NoFourfold (Covered Shared through)
open ReflectedRepairs (ex priv RayCritical)

/-! ### All numbers of rays and bases at once -/

lemma top_le (s : Bool) (r b c k : ℕ) : top s r b c k ≤ 2 * (116430 * r + 118508 * (b + 2 * c)) := by
  have h3 := sl_ge s
  induction k with
  | zero => unfold top; omega
  | succ k ih =>
    refine max_le ih ?_
    have h := hN_le r (b + 2 * c) (jj b c) k
    have h4 : 155524 * k ≤ sl s * k := Nat.mul_le_mul_right _ h3
    have h5 : 2 * sl s * k = 2 * (sl s * k) := by ring
    omega

lemma fits_small : FitsAll (true, 565064, -67356, 62207) 18 := by decide +kernel

/-- One linear bound for every type of a shared ray. -/
theorem fits_all (r b c : ℕ) (hr : 2 ≤ r) (h : b + c ≤ r) : Fits true 565064 (-67356) 62207 r b c := by
  rcases Nat.lt_or_ge r 19 with h1 | h1
  · exact fits_small r (by omega) b (by omega) c (by omega) hr h
  · have t := top_le true r b c 10
    have e : pN true r b c = top true r b c 10 + 71000 * b := by unfold pN; rw [ite_eq_right (by omega)]; rfl
    unfold Fits
    rw [e]
    have t' : (top true r b c 10 : ℤ) ≤ 2 * (116430 * r + 118508 * (b + 2 * c)) := by exact_mod_cast t
    have r' : (19:ℤ) ≤ r := by exact_mod_cast h1
    have c0 : (0:ℤ) ≤ c := Nat.cast_nonneg _
    have b0 : (0:ℤ) ≤ b := Nat.cast_nonneg _
    have h' : (b:ℤ) + c ≤ r := by exact_mod_cast h
    push_cast
    nlinarith [sq_nonneg ((b:ℤ) + 2 * c - 3)]

/-- **A lower bound without tables**, with the older distribution of the saving: any number of rays and bases, any multiplicities. -/
theorem universal : Universal := by
  intro V _ x G T hx hT hG hA
  have := cert_sum hx hT hG hA true (p := 565064) (e := -67356) (k := 62207) (by norm_num) fun v hv =>
    fits_all _ _ _ (shared_iff.1 hv) (zz_eq hT hv).2
  norm_num [sl, sv] at this
  linarith

/-! ### Ray-critical systems -/

/-- In a ray-critical system without a colouring the two conditions `Active` hold. -/
theorem active {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} (hT : ∀ t ∈ T, G.IsNClique 3 t)
    (hG : GraphUncolourable G T) (hc : RayCritical G T) : Active G T := by
  refine ⟨fun v hv => ReflectedRepairs.private_pos hG hc (ReflectedRepairs.mem_priv.1 hv), fun v h2 h1 => ?_⟩
  obtain ⟨s, t, hst, e, e1, e2, hle⟩ := two_type h2
  have z : zz T v = ReflectedRepairs.cm T s v + ReflectedRepairs.cm T t v := by unfold zz; rw [e, Finset.sum_pair hst]
  exact ReflectedRepairs.centre_pos hT hG hc ⟨s, t, hst, e, by omega, by omega⟩

end HighMultiplicity
