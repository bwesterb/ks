import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# Centered lifts modulo an odd prime (057zzaw, section 4)

`X a = a.valMinAbs`, the lift of `a` to `[-N, N]`, `p = 2 N + 1`.  Sums over all scalars of the absolute values of the lifted relations: `avg_three`, `avg_four`, `avg_five`, `seven_four`.
-/

open Finset

namespace ModularRank.Lifts

variable {p N : ℕ} [Fact p.Prime]

/-- The centered lift. -/
abbrev X (a : ZMod p) : ℤ := a.valMinAbs

theorem bound (pN : p = 2 * N + 1) (a : ZMod p) : -(N : ℤ) ≤ X a ∧ X a ≤ N := by
  have := ZMod.natAbs_valMinAbs_le a
  have : p / 2 = N := by omega
  unfold X; omega

theorem unique (pN : p = 2 * N + 1) {a : ZMod p} {z : ℤ} (e : (z : ZMod p) = a) (h1 : -(N : ℤ) ≤ z) (h2 : z ≤ N) : X a = z := by
  have b := bound pN a
  have d : (p : ℤ) ∣ X a - z := by
    refine (CharP.intCast_eq_zero_iff (ZMod p) p _).1 ?_
    rw [Int.cast_sub, e, sub_eq_zero]; exact ZMod.coe_valMinAbs a
  have := Int.eq_zero_of_abs_lt_dvd d (by rw [abs_lt]; omega)
  omega

theorem X_neg (pN : p = 2 * N + 1) (a : ZMod p) : X (-a) = -X a := by
  have b := bound pN a
  exact unique pN (by rw [Int.cast_neg]; exact congrArg Neg.neg (ZMod.coe_valMinAbs a)) (by omega) (by omega)

theorem X_inj {a b : ZMod p} (h : X a = X b) : a = b := by rw [← ZMod.coe_valMinAbs a, ← ZMod.coe_valMinAbs b]; exact congrArg _ h

theorem sum_Icc (n : ℕ) : ∑ z ∈ Icc (-(n : ℤ)) n, |z| = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ) = insert ((n + 1 : ℕ) : ℤ) (insert (-((n + 1 : ℕ) : ℤ)) (Icc (-(n : ℤ)) n)) := by
      ext z; simp only [mem_insert, mem_Icc]; omega
    rw [this, sum_insert (by simp only [mem_insert, mem_Icc]; omega), sum_insert (by simp only [mem_Icc]; omega), ih, abs_neg, abs_of_nonneg (by positivity)]
    push_cast; ring

/-- The sum of the absolute lifts of all multiples. -/
theorem sum_abs (pN : p = 2 * N + 1) {a : ZMod p} (a0 : a ≠ 0) : ∑ l : ZMod p, |X (l * a)| ≤ N * (N + 1) := by
  rw [Fintype.sum_equiv (Equiv.mulRight₀ a a0) (fun l => |X (l * a)|) (fun l => |X l|) fun l => rfl, ← sum_Icc N, ← sum_image (f := fun z : ℤ => |z|) (g := X) fun a _ b _ e => X_inj e]
  exact sum_le_sum_of_subset_of_nonneg (fun z hz => by obtain ⟨a, -, rfl⟩ := mem_image.1 hz; exact mem_Icc.2 (bound pN a)) fun _ _ _ => abs_nonneg _

/-- The scalars that give three positive lifts. -/
def pos (a b c : ZMod p) : Finset (ZMod p) := univ.filter fun l => 0 < X (l * a) ∧ 0 < X (l * b) ∧ 0 < X (l * c)

/-- **The sum-free set**: at most `(N + 1) / 2` scalars give three positive lifts. -/
theorem card_pos (pN : p = 2 * N + 1) {a b c : ZMod p} (a0 : a ≠ 0) (z : a + b + c = 0) : 2 * (pos a b c).card ≤ N + 1 := by
  -- three positive lifts add up to `p`
  have tot : ∀ l ∈ pos a b c, X (l * a) + X (l * b) + X (l * c) = p := fun l hl => by
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hl
    have b1 := bound pN (l * a); have b2 := bound pN (l * b); have b3 := bound pN (l * c)
    have d : (p : ℤ) ∣ X (l * a) + X (l * b) + X (l * c) := by
      refine (CharP.intCast_eq_zero_iff (ZMod p) p _).1 ?_
      push_cast
      rw [← mul_add, ← mul_add, z, mul_zero]
    obtain ⟨k, hk⟩ := d
    have : k = 1 := by
      have : 0 < (p : ℤ) * k := by omega
      have k0 : 0 < k := pos_of_mul_pos_right this (by positivity)
      by_contra ne
      have : (p : ℤ) * 2 ≤ p * k := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega
    rw [hk, this, mul_one]
  have inj : Function.Injective fun l : ZMod p => X (l * a) := fun l m e => mul_right_cancel₀ a0 (X_inj e)
  set S := (pos a b c).image fun l => X (l * a) with S_def
  have cS : S.card = (pos a b c).card := card_image_of_injective _ inj
  have sub : S ⊆ Icc 1 (N : ℤ) := fun s hs => by
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hs
    have := (mem_filter.1 hl).2.1; have := bound pN (l * a)
    exact mem_Icc.2 ⟨by omega, by omega⟩
  by_cases ne : S.Nonempty
  · set m := S.min' ne with m_def
    have hm : m ∈ S := min'_mem S ne
    set D := (S.erase m).image fun s => s - m with D_def
    have cD : D.card = S.card - 1 := by rw [D_def, card_image_of_injective _ (sub_left_injective), card_erase_of_mem hm]
    have dis : Disjoint S D := disjoint_left.2 fun s' h1 h2 => by
      obtain ⟨s, hs, e⟩ := mem_image.1 h2
      obtain ⟨n, hn, e1⟩ := mem_image.1 h1; obtain ⟨l, hl, e2⟩ := mem_image.1 (mem_erase.1 hs).2; obtain ⟨k, hk, e3⟩ := mem_image.1 hm
      have co : ∀ a : ZMod p, ((X a : ℤ) : ZMod p) = a := ZMod.coe_valMinAbs
      change X (n * a) = s' at e1; change X (l * a) = s at e2; change X (k * a) = m at e3; change s - m = s' at e
      have lin : l = k + n := by
        refine mul_right_cancel₀ a0 ?_
        have : X (l * a) = X (k * a) + X (n * a) := by omega
        have := congrArg (Int.cast : ℤ → ZMod p) this
        rwa [Int.cast_add, co, co, co, ← add_mul] at this
      have add : ∀ b : ZMod p, 0 < X (l * b) → 0 < X (k * b) → 0 < X (n * b) → X (l * b) = X (k * b) + X (n * b) := fun b p1 p2 p3 => by
        have b1 := bound pN (l * b); have b2 := bound pN (k * b); have b3 := bound pN (n * b)
        have d : (p : ℤ) ∣ X (l * b) - (X (k * b) + X (n * b)) := by
          refine (CharP.intCast_eq_zero_iff (ZMod p) p _).1 ?_
          rw [Int.cast_sub, Int.cast_add, co, co, co, lin, add_mul, sub_self]
        have := Int.eq_zero_of_abs_lt_dvd d (by rw [abs_lt]; omega)
        omega
      have t1 := tot l hl; have t2 := tot k hk; have t3 := tot n hn
      obtain ⟨-, l1, l2, l3⟩ := mem_filter.1 hl; obtain ⟨-, k1, k2, k3⟩ := mem_filter.1 hk; obtain ⟨-, n1, n2, n3⟩ := mem_filter.1 hn
      have := add a l1 k1 n1; have := add b l2 k2 n2; have := add c l3 k3 n3
      omega
    have sD : D ⊆ Icc 1 (N : ℤ) := fun d hd => by
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hd
      obtain ⟨h1, h2⟩ := mem_erase.1 hs
      have := min'_le S s h2; have := mem_Icc.1 (sub h2); have := mem_Icc.1 (sub hm)
      exact mem_Icc.2 ⟨by omega, by omega⟩
    have := card_le_card (union_subset sub sD)
    rw [card_union_of_disjoint dis, cD, Int.card_Icc] at this
    have := Finset.card_pos.2 ne
    omega
  · rw [not_nonempty_iff_eq_empty] at ne
    rw [ne, card_empty] at cS; omega

/-- **Three bases**: the average of `|u|` is at most 2/3, with equality only for `p = 7`. -/
theorem avg_three (pN : p = 2 * N + 1) (N2 : 2 ≤ N) {a b c : ZMod p} (a0 : a ≠ 0) (z : a + b + c = 0) {u : ZMod p → ℤ} (hu : ∀ l, X (l * a) + X (l * b) + X (l * c) = p * u l) :
    3 * ∑ l, |u l| ≤ 4 * N ∧ (3 * ∑ l, |u l| = 4 * N → N = 3) := by
  have c' := card_pos pN a0 z
  have pw : ∀ l, |u l| ≤ (if l ∈ pos a b c then 1 else 0) + (if -l ∈ pos a b c then 1 else 0) := fun l => by
    have b1 := bound pN (l * a); have b2 := bound pN (l * b); have b3 := bound pN (l * c)
    have e := hu l
    have p0 : (0 : ℤ) < p := by omega
    have hi : u l < 2 := lt_of_mul_lt_mul_left (by omega : (p : ℤ) * u l < p * 2) p0.le
    have lo : -2 < u l := lt_of_mul_lt_mul_left (by omega : (p : ℤ) * (-2) < p * u l) p0.le
    have : u l = 0 ∨ u l = 1 ∨ u l = -1 := by omega
    rcases this with k | k | k
    · rw [k, abs_zero]; positivity
    · rw [k] at e
      have m : l ∈ pos a b c := mem_filter.2 ⟨mem_univ _, by omega, by omega, by omega⟩
      rw [k, abs_one, ite_eq_left m]
      split_ifs <;> norm_num
    · rw [k] at e
      have m : -l ∈ pos a b c := mem_filter.2 ⟨mem_univ _, by rw [neg_mul, X_neg pN]; omega, by rw [neg_mul, X_neg pN]; omega, by rw [neg_mul, X_neg pN]; omega⟩
      rw [k, abs_neg, abs_one, ite_eq_left m]
      split_ifs <;> norm_num
  have s := sum_le_sum fun l (_ : l ∈ univ) => pw l
  rw [sum_add_distrib, Fintype.sum_equiv (Equiv.neg (ZMod p)) (fun l => if -l ∈ pos a b c then (1 : ℤ) else 0) (fun l => if l ∈ pos a b c then 1 else 0) fun l => rfl,
    sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one] at s
  omega

/-- **Four bases**: every `|u|` is at most one. -/
theorem avg_four (pN : p = 2 * N + 1) {a b c d : ZMod p} {u : ZMod p → ℤ} (hu : ∀ l, X (l * a) + X (l * b) + X (l * c) + X (l * d) = p * u l) : ∑ l, |u l| ≤ 2 * N := by
  have pw : ∀ l, |u l| ≤ if l = 0 then 0 else 1 := fun l => by
    have b1 := bound pN (l * a); have b2 := bound pN (l * b); have b3 := bound pN (l * c); have b4 := bound pN (l * d)
    have e := hu l
    have p0 : (0 : ℤ) < p := by omega
    split_ifs with k
    · subst k
      have : (p : ℤ) * u 0 = 0 := by rw [← e]; simp [X]
      rw [(mul_eq_zero.1 this).resolve_left p0.ne', abs_zero]
    · have hi : u l < 2 := lt_of_mul_lt_mul_left (by omega : (p : ℤ) * u l < p * 2) p0.le
      have lo : -2 < u l := lt_of_mul_lt_mul_left (by omega : (p : ℤ) * (-2) < p * u l) p0.le
      rw [abs_le]; omega
  refine (sum_le_sum fun l (_ : l ∈ univ) => pw l).trans ?_
  have : ∀ l : ZMod p, (if l = 0 then (0 : ℤ) else 1) = 1 - if l = 0 then 1 else 0 := fun l => by split_ifs <;> rfl
  rw [sum_congr rfl fun l _ => this l, sum_sub_distrib, sum_ite_eq' univ (0 : ZMod p), sum_const, card_univ, ZMod.card]
  simp; omega

/-- **Five bases**: the average of `|u|` is at most 3/2. -/
theorem avg_five (pN : p = 2 * N + 1) (N2 : 2 ≤ N) {a b c d e : ZMod p} (a0 : a ≠ 0) (b0 : b ≠ 0) (c0 : c ≠ 0) (d0 : d ≠ 0) (e0 : e ≠ 0) {u : ZMod p → ℤ}
    (hu : ∀ l, X (l * a) + X (l * b) + X (l * c) + X (l * d) + X (l * e) = p * u l) : ∑ l, |u l| ≤ 3 * N := by
  have p0 : (0 : ℤ) < p := by omega
  have pw : ∀ l, (p : ℤ) * |u l| ≤ |X (l * a)| + |X (l * b)| + |X (l * c)| + |X (l * d)| + |X (l * e)| := fun l => by
    rw [show (p : ℤ) * |u l| = |p * u l| by rw [abs_mul, abs_of_pos p0], ← hu l]
    exact (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)) _)
  have s := sum_le_sum fun l (_ : l ∈ univ) => pw l
  simp only [sum_add_distrib, ← mul_sum] at s
  have h1 := sum_abs pN a0; have h2 := sum_abs pN b0; have h3 := sum_abs pN c0; have h4 := sum_abs pN d0; have h5 := sum_abs pN e0
  have t : (p : ℤ) * ∑ l, |u l| ≤ p * (3 * N) := by
    have : (p : ℤ) = 2 * N + 1 := by omega
    have n2 : (2 : ℤ) ≤ N := by exact_mod_cast N2
    have : (5 : ℤ) * (N * (N + 1)) ≤ p * (3 * N) := by rw [this]; nlinarith
    linarith
  exact le_of_mul_le_mul_left t p0

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

set_option maxRecDepth 100000 in
/-- At `p = 7` the average for four bases is at most 2/3 (all 6³ cases). -/
theorem seven_table : ∀ a b c : ZMod 7, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b + c ≠ 0 → ∑ l : ZMod 7, |X (l * a) + X (l * b) + X (l * c) + X (l * (-(a + b + c)))| ≤ 28 := by decide +kernel

theorem seven_four {a b c d : ZMod 7} (a0 : a ≠ 0) (b0 : b ≠ 0) (c0 : c ≠ 0) (d0 : d ≠ 0) (z : a + b + c + d = 0) {u : ZMod 7 → ℤ}
    (hu : ∀ l, X (l * a) + X (l * b) + X (l * c) + X (l * d) = (7 : ℕ) * u l) : ∑ l, |u l| ≤ 4 := by
  have ed : d = -(a + b + c) := eq_neg_of_add_eq_zero_right z
  have := seven_table a b c a0 b0 c0 fun k => d0 (by rw [ed, k, neg_zero])
  rw [← ed, sum_congr rfl fun l _ => (by rw [hu l, abs_mul]; rfl : _ = (7 : ℤ) * |u l|), ← mul_sum] at this
  omega

end ModularRank.Lifts
