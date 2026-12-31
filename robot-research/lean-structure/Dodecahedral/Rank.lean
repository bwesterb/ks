import Dodecahedral.Statement

/-!
# The rank of the 20 rows (057zzal, end of section 1; 057zzau, section 1)

READ THIS.  `ranks`: over a field of characteristic two the rank is 19 (the only dependence is the sum of all 20 rows), over every other field it is 20.  In a dependence the coefficients of the two bases
at a ray are opposite; the dual is connected and has an odd cycle.
-/

open Finset
open EvenBases.Dodecahedron

namespace Dodecahedral

/-- The two bases at a ray. -/
def two : Fin 30 → Fin 2 → Fin 20 := ![![0, 1], ![0, 2], ![1, 3], ![2, 4], ![3, 4], ![5, 6], ![5, 7], ![6, 8], ![7, 9], ![8, 9], ![0, 10], ![1, 11], ![10, 12], ![11, 12], ![5, 13], ![6, 14], ![13, 15], ![14, 15], ![16, 17], ![2, 16], ![10, 17], ![18, 19], ![3, 18], ![11, 19], ![7, 16], ![13, 17], ![8, 18], ![14, 19], ![4, 9], ![12, 15]]
/-- A spanning tree of the dual: depth, parent, common ray. -/
def depth : Fin 20 → ℕ := ![0, 1, 1, 2, 2, 4, 5, 3, 4, 3, 1, 2, 2, 3, 4, 3, 2, 2, 3, 3]
def parent : Fin 20 → Fin 20 := ![0, 0, 0, 1, 2, 7, 8, 16, 18, 4, 0, 1, 10, 17, 19, 12, 2, 10, 3, 11]
def via : Fin 20 → Fin 30 := ![0, 0, 1, 2, 3, 6, 7, 24, 26, 28, 10, 11, 12, 25, 27, 29, 19, 20, 22, 23]

theorem two_ok : ∀ v k, v ∈ univ.image (face k) ↔ k = two v 0 ∨ k = two v 1 := by decide +kernel
theorem two_ne : ∀ v, two v 0 ≠ two v 1 := by decide +kernel
theorem tree : ∀ k : Fin 20, k = 0 ∨ depth k = depth (parent k) + 1 ∧ (two (via k) 0 = k ∧ two (via k) 1 = parent k ∨ two (via k) 1 = k ∧ two (via k) 0 = parent k) := by decide +kernel
theorem depth_zero : depth 0 = 0 := by decide
theorem odd_edge : (depth (two 4 0) + depth (two 4 1)) % 2 = 0 := by decide

variable {K : Type} [Field K]

theorem combo (c : Fin 20 → K) (v : Fin 30) : Fintype.linearCombination K (fun k => row K (univ.image (face k))) c v = c (two v 0) + c (two v 1) := by
  rw [Fintype.linearCombination_apply, Finset.sum_apply]
  have e : ∀ k, (c k • row K (univ.image (face k))) v = (if k = two v 0 then c k else 0) + if k = two v 1 then c k else 0 := fun k => by
    rw [Pi.smul_apply, smul_eq_mul, row]
    by_cases h0 : k = two v 0
    · have h1 : k ≠ two v 1 := fun h => two_ne v (h0.symm.trans h)
      rw [ite_eq_left ((two_ok v k).2 (Or.inl h0)), ite_eq_left h0, ite_eq_right h1]; ring
    · by_cases h1 : k = two v 1
      · rw [ite_eq_left ((two_ok v k).2 (Or.inr h1)), ite_eq_right h0, ite_eq_left h1]; ring
      · rw [ite_eq_right fun h => ((two_ok v k).1 h).elim h0 h1, ite_eq_right h0, ite_eq_right h1]; ring
  rw [sum_congr rfl fun k _ => e k, sum_add_distrib, sum_ite_eq' univ, sum_ite_eq' univ]; simp

/-- **A dependence** is determined by one coefficient. -/
theorem dependence {c : Fin 20 → K} (h : ∀ v, c (two v 0) + c (two v 1) = 0) : ∀ k, c k = (-1) ^ depth k * c 0 := by
  have : ∀ n k, depth k = n → c k = (-1) ^ depth k * c 0 := fun n => by
    induction n with
    | zero => intro k e; rcases tree k with rfl | ⟨t, -⟩
              · rw [depth_zero]; simp
              · omega
    | succ n ih =>
      intro k e; rcases tree k with rfl | ⟨t, u⟩
      · rw [depth_zero] at e; omega
      · have p := ih (parent k) (by omega)
        have z := h (via k)
        rw [t, pow_succ]
        rcases u with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;> rw [u1, u2, p] at z <;> linear_combination z
  exact fun k => this _ k rfl

/-- **The ranks.** -/
theorem ranks : Ranks := fun K _ => by
  set L := Fintype.linearCombination K fun k => row K (univ.image (face k)) with hL
  have rn := LinearMap.finrank_range_add_finrank_ker L
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hL, Fintype.range_linearCombination, ← hL] at rn
  have ker : ∀ c, c ∈ LinearMap.ker L ↔ ∀ v, c (two v 0) + c (two v 1) = 0 := fun c => by
    rw [LinearMap.mem_ker, funext_iff]; exact forall_congr' fun v => by rw [hL, combo]; rfl
  constructor
  · intro h2
    have neg : (-1 : K) = 1 := by linear_combination -h2
    have m : (fun _ => 1 : Fin 20 → K) ∈ LinearMap.ker L := (ker _).2 fun v => by linear_combination h2
    have : Module.finrank K (LinearMap.ker L) = 1 := by
      refine finrank_eq_one (⟨_, m⟩ : LinearMap.ker L) (fun e => one_ne_zero (congrFun (congrArg Subtype.val e) 0)) fun w => ⟨w.1 0, Subtype.ext (funext fun k => ?_)⟩
      have := dependence ((ker _).1 w.2) k
      rw [neg, one_pow, one_mul] at this
      change w.1 0 * 1 = w.1 k; rw [mul_one, this]
    omega
  · intro h2
    have : Module.finrank K (LinearMap.ker L) = 0 := by
      suffices bot : LinearMap.ker L = ⊥ by rw [bot, finrank_bot]
      refine (Submodule.eq_bot_iff _).2 fun c hc => ?_
      have d := dependence ((ker _).1 hc)
      have z := (ker _).1 hc 4
      rw [d (two 4 0), d (two 4 1)] at z
      have q : ((-1 : K) ^ depth (two 4 0)) * (-1) ^ depth (two 4 1) = 1 := by rw [← pow_add]; exact (Nat.even_iff.2 odd_edge).neg_one_pow
      have q' : ((-1 : K) ^ depth (two 4 0)) * (-1) ^ depth (two 4 0) = 1 := by rw [← pow_add]; exact (Even.add_self _).neg_one_pow
      have c0 : 2 * c 0 = 0 := by linear_combination ((-1 : K) ^ depth (two 4 0)) * z - c 0 * q - c 0 * q'
      have c0' := (mul_eq_zero.1 c0).resolve_left h2
      funext k; rw [d k, c0', mul_zero]; rfl
    omega

end Dodecahedral
