import ThreeBowTies.Numbers

/-!
# The five profiles, and the exclusion of four of them
-/

open Classical TriangleRules

namespace ThreeBowTies

open EndPrices CentreDegrees
open WeightedWinners hiding wt wt_pos cost pr
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E} {g : V → V → ℝ} {Om : V → V → Prop}

section
variable (S : Fam 3 G x) {c : Fin 3 → V} {L : Fin 5 → Finset V} (N : Num G c L)
include S N

/-- What the count leaves, with at most 32 extra pairs. -/
theorem left (H : Gains G x g Om) (h32 : numExtra G ≤ 32) :
    numExtra G = 32 ∧
    ((mm G (c 0) + mm G (c 1) + mm G (c 2) = 8 ∧ pt G (c 0) (c 1) + pt G (c 0) (c 2) + pt G (c 1) (c 2) = 1 ∧
        lack G = 0 ∧ 117600 * ZZ G g ≤ 4752) ∨
     (mm G (c 0) + mm G (c 1) + mm G (c 2) = 9 ∧ pt G (c 0) (c 1) + pt G (c 0) (c 2) + pt G (c 1) (c 2) = 0 ∧
        lack G = 0 ∧ 117600 * ZZ G g ≤ 88907) ∨
     (mm G (c 0) + mm G (c 1) + mm G (c 2) = 11 ∧ pt G (c 0) (c 1) + pt G (c 0) (c 2) + pt G (c 1) (c 2) = 0 ∧
        lack G = 1 ∧ 117600 * ZZ G g ≤ 53908) ∨
     (pt G (c 0) (c 1) + pt G (c 0) (c 2) + pt G (c 1) (c 2) = 0 ∧ lack G = 0 ∧ 117600 * ZZ G g ≤ 200692 ∧
      ((mm G (c 0) = 4 ∧ mm G (c 1) = 3 ∧ mm G (c 2) = 3) ∨ (mm G (c 0) = 3 ∧ mm G (c 1) = 4 ∧ mm G (c 2) = 3) ∨
        (mm G (c 0) = 3 ∧ mm G (c 1) = 3 ∧ mm G (c 2) = 4)))) := by
  have Z0 : 0 ≤ ZZ G g := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => H.nonneg _ _
  have ct := count S N H
  have hc := heavy_cent S N
  have h2 := S.heavy_two
  have lp := lack_pairs S N
  have ex := extra_two S N
  have mt := mm_total S N
  have q0 := qq_cent S N 0; have q1 := qq_cent S N 1; have q2 := qq_cent S N 2
  simp only [Fin.sum_univ_three, pt_self] at q0 q1 q2
  rw [pt_symm (c 1) (c 0)] at q1
  rw [pt_symm (c 2) (c 0), pt_symm (c 2) (c 1)] at q2
  have k := fun i => S.kk_shared (N.cs i)
  have z := fun i => S.zz_shared (N.cs i)
  have p := fun i j => (S.pair (v := c i) (u := c j))
  have b := fun i j => pt_le (G := G) (c i) (c j)
  have pp : ∀ i j, pt G (c i) (c j) = 1 → mm G (c i) + qq G (c i) + (mm G (c j) + qq G (c j)) ≤ 7 := fun i j h => by
    have hp : Partner G (c i) (c j) := by by_contra hn; rw [pt, if_neg hn] at h; omega
    have := p i j hp
    unfold kk at this; rw [z i, z j] at this; omega
  have k' : ∀ i, kk G (c i) = mm G (c i) + qq G (c i) := fun i => by unfold kk; rw [z i]; omega
  have k0 := k 0; have k1 := k 1; have k2 := k 2
  simp only [k'] at k0 k1 k2 lp
  have ql := fun i => S.qq_le' (c i)
  have ql0 := ql 0; have ql1 := ql 1; have ql2 := ql 2
  have p01 := pp 0 1; have p02 := pp 0 2; have p12 := pp 1 2
  have b01 := b 0 1; have b02 := b 0 2; have b12 := b 1 2
  rw [Fin.sum_univ_five] at ex
  have lk : lack G = ∑ v with ¬IsShared G v, (2 - mm G v) := rfl
  rw [← lk] at ex
  generalize pt G (c 0) (c 1) = t0 at *
  generalize pt G (c 0) (c 2) = t1 at *
  generalize pt G (c 1) (c 2) = t2 at *
  generalize qq G (c 0) = r0 at *
  generalize qq G (c 1) = r1 at *
  generalize qq G (c 2) = r2 at *
  generalize mm G (c 0) = m0 at *
  generalize mm G (c 1) = m1 at *
  generalize mm G (c 2) = m2 at *
  generalize heavy G = hv at *
  generalize lack G = l at *
  generalize numExtra G = e at *
  simp only [zero_add, add_zero] at *
  subst q0 q1 q2
  have P := profiles (show m0 < 5 by omega) (show m1 < 5 by omega) (show m2 < 5 by omega) (show t0 < 2 by omega)
    (show t1 < 2 by omega) (show t2 < 2 by omega)
    (by unfold Ok; dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)
  have n4e : n4 (m0 + (t0 + t1)) (m1 + (t0 + t2)) (m2 + (t1 + t2)) ≤ l := lp
  have n2e : hv ≤ n2 m0 m1 m2 (t0 + t1) (t0 + t2) (t1 + t2) := hc
  unfold Left VV at P
  dsimp only at P
  generalize n4 (m0 + (t0 + t1)) (m1 + (t0 + t2)) (m2 + (t1 + t2)) = A at *
  generalize n2 m0 m1 m2 (t0 + t1) (t0 + t2) (t1 + t2) = B at *
  generalize U2 m0 (t0 + t1) + U2 m1 (t0 + t2) + U2 m2 (t1 + t2) = U at *
  -- the count in integers, with `Y = ⌊117600 Z⌋`
  have fl := Int.floor_le (117600 * ZZ G g)
  have fl' := Int.lt_floor_add_one (117600 * ZZ G g)
  have Y0 : 0 ≤ ⌊117600 * ZZ G g⌋ := Int.floor_nonneg.2 (by positivity)
  have ci : 2 * (10:ℤ) ^ 7 + ⌊117600 * ZZ G g⌋ + 258569 * l ≤ 54 * 258569 + 52480 * ((2 * e : ℕ) - (m0 + m1 + m2 : ℕ)) + (U : ℕ) +
      16333 * hv := by
    have : (2 * (10:ℝ) ^ 7 + (⌊117600 * ZZ G g⌋ : ℝ) + 258569 * l) ≤ 54 * 258569 + 52480 * ((2 * e : ℕ) - (m0 + m1 + m2 : ℕ)) + (U : ℕ) +
      16333 * hv := by linarith
    exact_mod_cast this
  have res : ∀ K : ℕ, 117600 * ZZ G g ≤ (l : ℝ) * 0 + (54 * 258569 + 52480 * ((2 * e : ℕ) - (m0 + m1 + m2 : ℕ)) + (U : ℕ) +
      16333 * hv - 2 * (10:ℝ) ^ 7 - 258569 * l) := fun _ => by linarith
  have res := res 0
  have up : ∀ K : ℤ, (54 * 258569 + 52480 * ((2 * e : ℕ) - (m0 + m1 + m2 : ℕ)) + (U : ℕ) +
      16333 * hv - 2 * (10:ℤ) ^ 7 - 258569 * l) ≤ K → 117600 * ZZ G g ≤ K := fun K hK => by
    have : ((54 * 258569 + 52480 * ((2 * e : ℕ) - (m0 + m1 + m2 : ℕ)) + (U : ℕ) +
      16333 * hv - 2 * (10:ℤ) ^ 7 - 258569 * l : ℤ) : ℝ) ≤ K := by exact_mod_cast hK
    push_cast at this res ⊢; linarith
  have P := P (by push_cast at ci ⊢; omega)
  rcases P with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a2, a3, a4, a1⟩
  · have E : e = 32 := by push_cast at ci a4; omega
    exact ⟨E, Or.inl ⟨a1, a2, by push_cast at ci a4; omega, by
      have := up 4752 (by push_cast at ci a4 ⊢; omega)
      exact_mod_cast this⟩⟩
  · have E : e = 32 := by push_cast at ci a4; omega
    exact ⟨E, Or.inr (Or.inl ⟨a1, a2, by push_cast at ci a4; omega, by
      have := up 88907 (by push_cast at ci a4 ⊢; omega)
      exact_mod_cast this⟩)⟩
  · have E : e = 32 := by push_cast at ci a4; omega
    exact ⟨E, Or.inr (Or.inr (Or.inl ⟨a1, a2, by push_cast at ci a4; omega, by
      have := up 53908 (by push_cast at ci a4 ⊢; omega)
      exact_mod_cast this⟩))⟩
  · have E : e = 32 := by push_cast at ci a4; omega
    exact ⟨E, Or.inr (Or.inr (Or.inr ⟨a2, by push_cast at ci a4; omega, by
      have := up 200692 (by push_cast at ci a4 ⊢; omega)
      exact_mod_cast this, a1⟩))⟩

end

end ThreeBowTies
