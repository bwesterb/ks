import ThreeBowTies.Profiles

/-!
# Double contacts and pairs of bow-ties together: four profiles are impossible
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

omit S N in
/-- Pairs between two bow-ties: WW and CW. -/
noncomputable def uu (G : SimpleGraph V) (X Y : V) : ℕ :=
  cn G (mates G X) (mates G Y) + cn G (mates G X) {Y} + cn G (mates G Y) {X}

omit S N in
lemma cn_single (X Y : V) : cn G {X} {Y} = pt G X Y := by
  unfold cn; rw [Finset.sum_singleton, Finset.sum_singleton]

/-- **(2) of the text.** -/
theorem first (H : Gains G x g Om) :
    333 * (((uu G (c 0) (c 1) + uu G (c 0) (c 2) + uu G (c 1) (c 2) +
      2 * (pt G (c 0) (c 1) + pt G (c 0) (c 2) + pt G (c 1) (c 2)) : ℕ) : ℝ) - 6) +
      180 * (((∑ i, ∑ t, (cn G (mates G (c i)) (L t) + cn G {c i} (L t)) : ℕ) : ℝ) - 15)
      - 360 * ((∑ i, ∑ v ∈ mates G (c i), (mm G v - 2) : ℕ) : ℝ) - 180 * ((∑ t, ∑ v ∈ L t, (mm G v - 2) : ℕ) : ℝ) ≤
      1000 * ZZ G g := by
  have o0 := fun v u => oo_nonneg (Om := Om) v u
  have p : ∀ i k, i ≠ k → _ := fun i k h => pair_pay S H (N.cs i) (N.cs k) fun e => h (N.ci e)
  have p01 := p 0 1 (by decide); have p02 := p 0 2 (by decide); have p12 := p 1 2 (by decide)
  have lo := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) =>
    loose_pay S H (N.cs i) (N.lb t) fun v hv => (N.l0 t v hv).1
  have z := ZZ_ge S N H
  have w := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => oo_le S N H (mates G (c i))
  have l := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => oo_le S N H (L t)
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib] at lo w l
  have c1 : ∑ i : Fin 3, ∑ t : Fin 5, (1:ℝ) = 15 := by norm_num
  rw [c1] at lo
  have e : ∑ i, ∑ t, gs G (oo Om) (L t) (mates G (c i)) = ∑ t, ∑ i, gs G (oo Om) (L t) (mates G (c i)) := Finset.sum_comm
  rw [e] at lo
  have n := gs_nonneg (G := G) o0
  have n1 : 0 ≤ ∑ t, ∑ i, gs G (oo Om) (L t) {c i} := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => n _ _
  have n2 : 0 ≤ ∑ t, ∑ s, gs G (oo Om) (L t) (L s) := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => n _ _
  have n3 : 0 ≤ ∑ i, ∑ t, pay G g {c i} (L t) := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pay_nonneg H.nonneg _ _
  have n4 := pay_nonneg (G := G) H.nonneg
  have q0 := n (mates G (c 0)) {c 0}; have q1 := n (mates G (c 1)) {c 1}; have q2 := n (mates G (c 2)) {c 2}
  have r0 := n (mates G (c 0)) (mates G (c 0)); have r1 := n (mates G (c 1)) (mates G (c 1)); have r2 := n (mates G (c 2)) (mates G (c 2))
  have m01 := n4 (L 0) (L 1); have m02 := n4 (L 0) (L 2); have m03 := n4 (L 0) (L 3); have m04 := n4 (L 0) (L 4)
  have m12 := n4 (L 1) (L 2); have m13 := n4 (L 1) (L 3); have m14 := n4 (L 1) (L 4)
  have m23 := n4 (L 2) (L 3); have m24 := n4 (L 2) (L 4); have m34 := n4 (L 3) (L 4)
  have PO : ∀ X Y, PP G (oo Om) X Y = gs G (oo Om) (mates G X) (mates G Y) + gs G (oo Om) (mates G Y) (mates G X) +
    gs G (oo Om) (mates G X) {Y} + gs G (oo Om) (mates G Y) {X} := fun _ _ => rfl
  rw [PO] at p01 p02 p12
  simp only [cn_single] at p01 p02 p12
  have w1 : ∑ i, ∑ k, gs G (oo Om) (mates G (c i)) {c k} = gs G (oo Om) (mates G (c 0)) {c 0} + gs G (oo Om) (mates G (c 0)) {c 1} + gs G (oo Om) (mates G (c 0)) {c 2} + (gs G (oo Om) (mates G (c 1)) {c 0} + gs G (oo Om) (mates G (c 1)) {c 1} + gs G (oo Om) (mates G (c 1)) {c 2}) + (gs G (oo Om) (mates G (c 2)) {c 0} + gs G (oo Om) (mates G (c 2)) {c 1} + gs G (oo Om) (mates G (c 2)) {c 2}) := by
    simp only [Fin.sum_univ_three]
  have w2 : ∑ i, ∑ k, gs G (oo Om) (mates G (c i)) (mates G (c k)) = gs G (oo Om) (mates G (c 0)) (mates G (c 0)) + gs G (oo Om) (mates G (c 0)) (mates G (c 1)) + gs G (oo Om) (mates G (c 0)) (mates G (c 2)) + (gs G (oo Om) (mates G (c 1)) (mates G (c 0)) + gs G (oo Om) (mates G (c 1)) (mates G (c 1)) + gs G (oo Om) (mates G (c 1)) (mates G (c 2))) + (gs G (oo Om) (mates G (c 2)) (mates G (c 0)) + gs G (oo Om) (mates G (c 2)) (mates G (c 1)) + gs G (oo Om) (mates G (c 2)) (mates G (c 2))) := by
    simp only [Fin.sum_univ_three]
  rw [w1, w2] at w
  unfold uu
  push_cast [Finset.sum_add_distrib] at *
  linarith

/-- Three pairs at most between two bow-ties, none besides a CC. -/
lemma uu_le {i k : Fin 3} (h : i ≠ k) : uu G (c i) (c k) + 3 * pt G (c i) (c k) ≤ 3 := by
  obtain ⟨w, u, T⟩ := S.two (N.cs i) (N.cs k) fun e => h (N.ci e)
  unfold uu
  rw [cn_RR, cn_Arr, cn_Arr]
  by_cases J : G.Adj (c i) (c k)
  · obtain ⟨z1, z2, z3⟩ := pair_joined T J
    have := pt_le (G := G) (c i) (c k)
    omega
  · have : pt G (c i) (c k) = 0 := if_neg fun p => J p.1
    have := pair_three S.emb T
    omega

/-- The numbers in terms of the blocks. -/
lemma ends_wings : ∑ i, ∑ v ∈ mates G (c i), mm G v =
    2 * (cn G (mates G (c 0)) (mates G (c 1)) + cn G (mates G (c 0)) (mates G (c 2)) + cn G (mates G (c 1)) (mates G (c 2))) +
      ∑ i, ∑ k, cn G (mates G (c i)) {c k} + ∑ i, ∑ t, cn G (mates G (c i)) (L t) := by
  simp only [sum_mm_set S N, Finset.sum_add_distrib]
  have : ∑ i, ∑ k, cn G (mates G (c i)) (mates G (c k)) = 2 * (cn G (mates G (c 0)) (mates G (c 1)) + cn G (mates G (c 0)) (mates G (c 2)) + cn G (mates G (c 1)) (mates G (c 2))) := by
    simp only [Fin.sum_univ_three, ww_self]
    rw [cn_symm (mates G (c 1)) (mates G (c 0)), cn_symm (mates G (c 2)) (mates G (c 0)), cn_symm (mates G (c 2)) (mates G (c 1))]
    ring
  rw [this]; ring

lemma ends_cent : mm G (c 0) + mm G (c 1) + mm G (c 2) = 2 * (pt G (c 0) (c 1) + pt G (c 0) (c 2) + pt G (c 1) (c 2)) +
      ∑ i, ∑ k, cn G (mates G (c i)) {c k} + ∑ i, ∑ t, cn G {c i} (L t) := by
  rw [mm_cent S N 0, mm_cent S N 1, mm_cent S N 2]
  simp only [Fin.sum_univ_three, pt_self]
  rw [pt_symm (c 1) (c 0), pt_symm (c 2) (c 0), pt_symm (c 2) (c 1)]
  ring

/-- **At most 32 extra pairs leave only the profile 334**, with nothing omitted. -/
theorem only_334 (H : Gains G x g Om) (h32 : numExtra G ≤ 32) :
    numExtra G = 32 ∧ pt G (c 0) (c 1) + pt G (c 0) (c 2) + pt G (c 1) (c 2) = 0 ∧ lack G = 0 ∧ 117600 * ZZ G g ≤ 200692 ∧
      ((mm G (c 0) = 4 ∧ mm G (c 1) = 3 ∧ mm G (c 2) = 3) ∨ (mm G (c 0) = 3 ∧ mm G (c 1) = 4 ∧ mm G (c 2) = 3) ∨
        (mm G (c 0) = 3 ∧ mm G (c 1) = 3 ∧ mm G (c 2) = 4)) := by
  obtain ⟨e32, h⟩ := left S N H h32
  have f := first S N H
  have ew := ends_wings S N
  have ec := ends_cent S N
  have ex := extra_two S N
  have mt := mm_total S N
  have u01 := uu_le S N (show (0 : Fin 3) ≠ 1 by decide)
  have u02 := uu_le S N (show (0 : Fin 3) ≠ 2 by decide)
  have u12 := uu_le S N (show (1 : Fin 3) ≠ 2 by decide)
  have sp := sum_priv S N fun v => mm G v - 2
  have sl := sum_priv S N fun v => 2 - mm G v
  have lk : ∑ v with ¬IsShared G v, (2 - mm G v) = lack G := rfl
  have ar : ∑ i, ∑ k, cn G (mates G (c i)) {c k} = cn G (mates G (c 0)) {c 1} + cn G (mates G (c 1)) {c 0} +
      (cn G (mates G (c 0)) {c 2} + cn G (mates G (c 2)) {c 0}) + (cn G (mates G (c 1)) {c 2} + cn G (mates G (c 2)) {c 1}) := by
    simp only [Fin.sum_univ_three, wc_self]; ring
  -- the twelve wings
  have tw : ∑ i, ∑ v ∈ mates G (c i), mm G v + ∑ i, ∑ v ∈ mates G (c i), (2 - mm G v) =
      24 + ∑ i, ∑ v ∈ mates G (c i), (mm G v - 2) := by
    have : ∀ i, ∑ v ∈ mates G (c i), mm G v + ∑ v ∈ mates G (c i), (2 - mm G v) = 8 + ∑ v ∈ mates G (c i), (mm G v - 2) := fun i => by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun v _ => show mm G v + (2 - mm G v) = 2 + (mm G v - 2) by omega,
        Finset.sum_add_distrib, Finset.sum_const, S.card_mates (N.cs i), smul_eq_mul]
    have t0 := this 0; have t1 := this 1; have t2 := this 2
    simp only [Fin.sum_univ_three]; omega
  have ta : ∑ i, ∑ t, (cn G (mates G (c i)) (L t) + cn G {c i} (L t)) = ∑ i, ∑ t, cn G (mates G (c i)) (L t) + ∑ i, ∑ t, cn G {c i} (L t) := by
    simp only [Finset.sum_add_distrib]
  rw [ta] at f
  rw [lk] at ex sl
  rw [sp] at ex
  rw [Fin.sum_univ_five] at ex
  rw [e32] at mt
  rw [ar] at ew ec
  have key : ∀ Q : ℕ, 117600 * ZZ G g ≤ Q → ∀ P : ℤ, P ≤ 333 * (((uu G (c 0) (c 1) + uu G (c 0) (c 2) + uu G (c 1) (c 2) +
      2 * (pt G (c 0) (c 1) + pt G (c 0) (c 2) + pt G (c 1) (c 2)) : ℕ) : ℤ) - 6) +
      180 * (((∑ i, ∑ t, cn G (mates G (c i)) (L t) + ∑ i, ∑ t, cn G {c i} (L t) : ℕ) : ℤ) - 15)
      - 360 * ((∑ i, ∑ v ∈ mates G (c i), (mm G v - 2) : ℕ) : ℤ) - 180 * ((∑ t, ∑ v ∈ L t, (mm G v - 2) : ℕ) : ℤ) →
      (P : ℝ) * 117600 ≤ 1000 * Q := fun Q hQ P hP => by
    have hP : (P : ℝ) ≤ 333 * (((uu G (c 0) (c 1) + uu G (c 0) (c 2) + uu G (c 1) (c 2) +
      2 * (pt G (c 0) (c 1) + pt G (c 0) (c 2) + pt G (c 1) (c 2)) : ℕ) : ℝ) - 6) +
      180 * (((∑ i, ∑ t, cn G (mates G (c i)) (L t) + ∑ i, ∑ t, cn G {c i} (L t) : ℕ) : ℝ) - 15)
      - 360 * ((∑ i, ∑ v ∈ mates G (c i), (mm G v - 2) : ℕ) : ℝ) - 180 * ((∑ t, ∑ v ∈ L t, (mm G v - 2) : ℕ) : ℝ) := by
      exact_mod_cast hP
    linarith
  unfold uu at key u01 u02 u12
  have ew0 : ∑ i, ∑ v ∈ mates G (c i), mm G v =
      ∑ v ∈ mates G (c 0), mm G v + ∑ v ∈ mates G (c 1), mm G v + ∑ v ∈ mates G (c 2), mm G v := Fin.sum_univ_three _
  generalize ∑ i, ∑ v ∈ mates G (c i), mm G v = A1 at *
  generalize ∑ i, ∑ t, cn G (mates G (c i)) (L t) = A2 at *
  generalize ∑ i, ∑ t, cn G {c i} (L t) = A3 at *
  generalize ∑ i, ∑ v ∈ mates G (c i), (mm G v - 2) = A4 at *
  generalize ∑ t, ∑ v ∈ L t, (mm G v - 2) = A5 at *
  generalize ∑ i, ∑ v ∈ mates G (c i), (2 - mm G v) = A6 at *
  generalize ∑ t, ∑ v ∈ L t, (2 - mm G v) = A7 at *
  rcases h with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
  · have := key 4752 (by exact_mod_cast a4) 800 (by push_cast; omega)
    norm_num at this
  · have := key 88907 (by exact_mod_cast a4) 800 (by push_cast; omega)
    norm_num at this
  · have := key 53908 (by exact_mod_cast a4) 800 (by push_cast; omega)
    norm_num at this
  · exact ⟨e32, a1, a2, a3, a4⟩

end

end ThreeBowTies
