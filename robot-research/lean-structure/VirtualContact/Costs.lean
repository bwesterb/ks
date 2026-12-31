import VirtualContact.Budget

/-!
# The losses of one ray, in whole numbers, and two linear bounds for them

`U2 r b c m`: twice an upper bound for the losses of a ray in `r` bases, `b` of them with two and `c` with three shared rays, and `m` extra neighbours.
`charge`: what a ray costs beyond its part of the budget of the pairs of bases is at most `p (r - 1) + e + k (z² - 2 c)` for the two triples `(p, e, k)`.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace VirtualContact

open Classical TriangleRules
open FlatBudget
open SharedWinner (F)
open NoFourfold (Covered Shared through)
open ReflectedRepairs (mass ex vv)
open HighMultiplicity (mult zz most occ cN hN capped)

/-- One more tangent of the circle bound: two bases, five blockers. -/
lemma five {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty ι] {a : E} {B : ι → E × E} {U : κ → E} (h : Around a B U)
    (hi : Fintype.card ι = 2) (hk : Fintype.card κ = 5) : mass (LS a B U) ≤ 670100 := by
  have b := ls_split h q8.1 q8.2
  have n := num_eight
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  rw [hi, hk] at b
  unfold ReflectedRepairs.mass
  have : Real.pi * (10 ^ 7 * PatternRule.dir.real (LS a B U)) ≤ Real.pi * 670100 := by
    push_cast at b; norm_num at n b ⊢; linarith
  exact le_of_mul_le_mul_left this Real.pi_pos

/-- Twice the price of a ray in two bases. -/
def twoN (b c m : ℕ) : ℕ :=
  let z := b + 2 * c
  let j := if 0 < c then 2 else if 0 < b then 1 else 0
  min (min (if j = 2 then 2 * (311048 + capped (m + (z - 2))) else if m + z < 4 then 2 * ReflectedRepairs.uu j (z - j) m else 311048 * (m + z)) 1431000)
    (if m + z = 5 then 1340200 else 2 * cN 2 (m + z))

/-- Twice the price of a shared ray. -/
def U2 (r b c m : ℕ) : ℕ := if r = 2 then twoN b c m else hN r (b + 2 * c) (if 0 < c then 2 else if 0 < b then 1 else 0) m

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

theorem lo_U2 (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) {v : V} (hv : Shared T v) :
    2 * mass (Lo G T x v) ≤ U2 (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) := by
  have z := (HighMultiplicity.zz_eq hT hv).1
  have mo := HighMultiplicity.most_eq hT hv
  unfold U2
  by_cases h : mult T v = 2
  · rw [ite_eq_left h]
    unfold twoN
    simp only
    rw [← z, ← mo, Nat.cast_min, Nat.cast_min]
    have c2 := HighMultiplicity.lo_two hx hT hL h
    have cc := HighMultiplicity.lo_circle HighMultiplicity.cN_bound hx hT hL (covered_iff.2 (by unfold mult at h; omega)) (v := v)
    rw [h] at cc
    refine le_min (le_min ?_ ?_) ?_
    · unfold HighMultiplicity.costTwo at c2
      split_ifs at c2 ⊢ with h1 h2 h3 h3
      · push_cast; rw [h1] at c2; linarith
      · have hle : most T v ≤ zz T v := by
          rw [mo, z]; split_ifs <;> omega
        push_cast; linarith
      · exfalso; have hle : most T v ≤ zz T v := by
          rw [mo, z]; split_ifs <;> omega
        omega
      · exfalso; have hle : most T v ≤ zz T v := by
          rw [mo, z]; split_ifs <;> omega
        omega
      · have hle : most T v ≤ zz T v := by
          rw [mo, z]; split_ifs <;> omega
        have := c2.trans (min_le_left _ _)
        rw [Nat.cast_sub hle] at this
        push_cast; linarith
    · obtain ⟨s, t, hst, hr⟩ := Finset.card_eq_two.1 h
      obtain ⟨q, r, -, -, fr, -, k⟩ := base_frame hx hT (show s ∈ through T v by rw [hr]; simp)
      obtain ⟨q', r', -, -, fr', -, k'⟩ := base_frame hx hT (show t ∈ through T v by rw [hr]; simp)
      have e : Wn T x v = NoFourfold.Win (StarBases.un (x v)) (StarBases.un (x q)) (StarBases.un (x r)) ∪
          NoFourfold.Win (StarBases.un (x v)) (StarBases.un (x q')) (StarBases.un (x r')) := by
        ext p; unfold Wn; rw [hr]; simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
        exact or_congr (k p) (k' p)
      have E := ev hx hT v
      have m := ReflectedRepairs.mass_mono (show Lo G T x v ⊆ Low (StarBases.un (x v)) (Wn T x v) from fun p hp => ⟨E.sub hp, E.low p hp⟩)
      rw [e] at m
      have := low_two fr fr'
      push_cast; linarith
    · split_ifs with h5
      · have a := lo_all hT hL v (x := x)
        obtain ⟨B, ar, hs⟩ := lf_around hx (cl hT) (U := blk G T v (through T v)) (fun u hu => adj_blk hT subset_rfl hu)
        have : Nonempty (through T v) := (Finset.card_pos.1 (by unfold mult at h; omega)).to_subtype
        have k := five ar (by rw [Fintype.card_coe]; exact h) (by rw [Fintype.card_coe, HighMultiplicity.card_all hL, h5])
        have k2 := ReflectedRepairs.mass_mono hs
        have k3 : mass (Lo G T x v) ≤ mass (LF x v (through T v) (blk G T v (through T v))) := by
          unfold mass; exact mul_le_mul_of_nonneg_left a (by norm_num)
        push_cast; linarith
      · push_cast; push_cast at cc; linarith
  · have := HighMultiplicity.lo_high HighMultiplicity.cN_bound hx hT hL hv
    rw [HighMultiplicity.high_cN, z, mo] at this
    rw [ite_eq_right h]; linarith

/-! ### The linear bounds -/

/-- Twice the part of the budget that a ray in `r ≥ 2` bases uses. -/
def bud (r z m : ℕ) : ℤ := r * (r - 1) + (2 * r - 1) * m + (2 * r - 3) * z

/-- The linear bound. -/
def lin (p e k : ℤ) (r b c : ℕ) : ℤ := p * (r - 1) + e + k * ((b + 2 * c) ^ 2 - 2 * c)

/-- All types that fit into the budget of ten bases. -/
def okLin (p e k : ℤ) : Bool :=
  (List.range 9).all fun r => (List.range (r + 3)).all fun b => (List.range (r + 3 - b)).all fun c => (List.range 31).all fun m =>
    decide (90 < bud (r + 2) (b + 2 * c) m ∨ (U2 (r + 2) b c m : ℤ) ≤ lin p e k (r + 2) b c + 52480 * bud (r + 2) (b + 2 * c) m)

theorem ok_one : okLin (-243908) 921316 20992 = true := by decide +kernel
theorem ok_two : okLin 0 809312 10000 = true := by decide +kernel

theorem lin_of {p e k : ℤ} (h : okLin p e k = true) {r b c m : ℕ} (hr : 2 ≤ r) (hbc : b + c ≤ r) (h9 : bud r (b + 2 * c) m ≤ 90) :
    (U2 r b c m : ℤ) ≤ lin p e k r b c + 52480 * bud r (b + 2 * c) m := by
  have r10 : r ≤ 10 := by
    by_contra hn
    have : (11:ℤ) ≤ r := by exact_mod_cast (not_le.1 hn)
    unfold bud at h9
    have h1 : (0:ℤ) ≤ (2 * r - 1) * m := mul_nonneg (by linarith) (Int.natCast_nonneg _)
    have h2 : (0:ℤ) ≤ (2 * r - 3) * ((b + 2 * c : ℕ) : ℤ) := mul_nonneg (by linarith) (Int.natCast_nonneg _)
    nlinarith
  have m30 : m ≤ 30 := by
    by_contra hn
    have h0 : (31:ℤ) ≤ m := by exact_mod_cast (not_le.1 hn)
    have hr' : (2:ℤ) ≤ r := by exact_mod_cast hr
    unfold bud at h9
    have h2 : (0:ℤ) ≤ (2 * r - 3) * ((b + 2 * c : ℕ) : ℤ) := mul_nonneg (by linarith) (Int.natCast_nonneg _)
    nlinarith
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hr
  have a := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h i (List.mem_range.2 (by omega))) b (List.mem_range.2 (by omega)))
    c (List.mem_range.2 (by omega))) m (List.mem_range.2 (by omega))
  rw [decide_eq_true_eq, show i + 2 = 2 + i by omega] at a
  exact a.resolve_left (by omega)

/-- Twice the prices in two bases when no ray has more than three shared mates. -/
def price2 (b c : ℕ) : ℕ := if c = 0 then (if b = 0 then 548570 else if b = 1 then 619650 else 719392) else if b = 0 then 719392 else 824352

theorem price2_le {b c m : ℕ} (hbc : b + c ≤ 2) (hz : b + 2 * c ≤ 3) (h9 : bud 2 (b + 2 * c) m ≤ 90) :
    (U2 2 b c m : ℤ) ≤ price2 b c + 52480 * bud 2 (b + 2 * c) m := by
  have m30 : m ≤ 30 := by unfold bud at h9; push_cast at h9; omega
  have key : (List.range 3).all (fun b => (List.range 2).all fun c => (List.range 31).all fun m =>
      decide (¬(b + c ≤ 2 ∧ b + 2 * c ≤ 3) ∨ (U2 2 b c m : ℤ) ≤ price2 b c + 52480 * bud 2 (b + 2 * c) m)) = true := by decide +kernel
  have a := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 key b (List.mem_range.2 (by omega))) c (List.mem_range.2 (by omega))) m
    (List.mem_range.2 (by omega))
  rw [decide_eq_true_eq] at a
  exact a.resolve_left (by simp [hbc, hz])

end VirtualContact
