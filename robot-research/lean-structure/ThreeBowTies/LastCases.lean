import ThreeBowTies.Last

/-!
# The profile 334 is impossible
-/

open Classical TriangleRules

namespace ThreeBowTies

open EndPrices CentreDegrees
open WeightedWinners hiding wt wt_pos cost pr
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E} {g : V → V → ℝ} {Om : V → V → Prop}

lemma triples_ne : ∀ t ∈ triples, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by decide +kernel

lemma gs_mono (h0 : ∀ v u, 0 ≤ g v u) {A A' B B' : Finset V} (h : A ⊆ A') (h' : B ⊆ B') : gs G g A B ≤ gs G g A' B' :=
  (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg h' fun _ _ _ => by split_ifs; exacts [h0 _ _, le_rfl]).trans
    (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exacts [h0 _ _, le_rfl])

lemma pay_mono (h0 : ∀ v u, 0 ≤ g v u) {A A' B B' : Finset V} (h : A ⊆ A') (h' : B ⊆ B') : pay G g A B ≤ pay G g A' B' :=
  add_le_add (gs_mono h0 h h') (gs_mono h0 h' h)

/-- The gains between the bow-ties 1, 2 and the loose base `t`. -/
noncomputable def dt (G : SimpleGraph V) (g : V → V → ℝ) (c : Fin 3 → V) (L : Fin 5 → Finset V) (t : Fin 5) : ℝ :=
  pay G g (mates G (c 1)) (L t) + pay G g (mates G (c 2)) (L t)

section
variable (S : Fam 3 G x) {c : Fin 3 → V} {L : Fin 5 → Finset V} (N : Num G c L) (H : Gains G x g noOm) (F : Facts G c L)
  (m0 : mm G (c 0) = 4)
include S N H F

/-- The number of extra pairs between loose bases is `4 + v`. -/
lemma loose_edges : cn G (L 0) (L 1) + cn G (L 0) (L 2) + cn G (L 0) (L 3) + cn G (L 0) (L 4) + cn G (L 1) (L 2) +
    cn G (L 1) (L 3) + cn G (L 1) (L 4) + cn G (L 2) (L 3) + cn G (L 2) (L 4) + cn G (L 3) (L 4) = 4 + uu G (c 1) (c 2) := by
  have d0 := F.deg 0; have d1 := F.deg 1; have d2 := F.deg 2; have d3 := F.deg 3; have d4 := F.deg 4
  have s1 := F.s1; have s2 := F.s2; have v := F.u12
  rw [ll_self N] at d0 d1 d2 d3 d4
  rw [cn_symm (L 1) (L 0)] at d1
  rw [cn_symm (L 2) (L 0), cn_symm (L 2) (L 1)] at d2
  rw [cn_symm (L 3) (L 0), cn_symm (L 3) (L 1), cn_symm (L 3) (L 2)] at d3
  rw [cn_symm (L 4) (L 0), cn_symm (L 4) (L 1), cn_symm (L 4) (L 2), cn_symm (L 4) (L 3)] at d4
  norm_num at d0 d1 d2 d3 d4
  omega

lemma base' : 666 + 1000 * PP G g (c 1) (c 2) + 1000 * pay G g (mates G (c 0)) (L 0) +
      1000 * (pay G g {c 0} (L 1) + pay G g {c 0} (L 2) + pay G g {c 0} (L 3) + pay G g {c 0} (L 4)) +
      1000 * (dt G g c L 0 + dt G g c L 1 + dt G g c L 2 + dt G g c L 3 + dt G g c L 4) + 1000 * LS G g L ≤ 1000 * ZZ G g := by
  have := base_pay S N H F
  unfold dt; linarith

lemma dt_ge (t) : 180 * ((ss G c L 1 t + ss G c L 2 t : ℕ) - 2 : ℝ) ≤ 1000 * dt G g c L t := by
  have a := dpay S N H 1 t
  have b := dpay S N H 2 t
  unfold dt; push_cast; linarith

lemma dt_nonneg (t) : 0 ≤ dt G g c L t := add_nonneg (pay_nonneg H.nonneg _ _) (pay_nonneg H.nonneg _ _)

lemma dt_one {t} (h : 2 ≤ ss G c L 1 t ∨ 2 ≤ ss G c L 2 t) : 180 ≤ 1000 * dt G g c L t := by
  have a := dpay S N H 1 t
  have b := dpay S N H 2 t
  have a0 := pay_nonneg (G := G) H.nonneg (mates G (c 1)) (L t)
  have b0 := pay_nonneg (G := G) H.nonneg (mates G (c 2)) (L t)
  unfold dt
  rcases h with h | h
  · have : (2:ℝ) ≤ ss G c L 1 t := by exact_mod_cast h
    linarith
  · have : (2:ℝ) ≤ ss G c L 2 t := by exact_mod_cast h
    linarith

/-- All double contacts of the bow-ties 1 and 2. -/
lemma dt_all : 1080 - 360 * (uu G (c 1) (c 2) : ℝ) ≤
    1000 * (dt G g c L 0 + dt G g c L 1 + dt G g c L 2 + dt G g c L 3 + dt G g c L 4) := by
  have a := fun t => dt_ge S N H F t
  have a0 := a 0; have a1 := a 1; have a2 := a 2; have a3 := a 3; have a4 := a 4
  have s : ((ss G c L 1 0 + ss G c L 2 0 : ℕ) : ℝ) + (ss G c L 1 1 + ss G c L 2 1 : ℕ) + (ss G c L 1 2 + ss G c L 2 2 : ℕ) +
      (ss G c L 1 3 + ss G c L 2 3 : ℕ) + (ss G c L 1 4 + ss G c L 2 4 : ℕ) + 2 * uu G (c 1) (c 2) = 16 := by
    have s1 := F.s1; have s2 := F.s2
    exact_mod_cast (show (ss G c L 1 0 + ss G c L 2 0) + (ss G c L 1 1 + ss G c L 2 1) + (ss G c L 1 2 + ss G c L 2 2) +
      (ss G c L 1 3 + ss G c L 2 3) + (ss G c L 1 4 + ss G c L 2 4) + 2 * uu G (c 1) (c 2) = 16 by omega)
  linarith

/-- The double contact of the bow-tie 0 with the loose base 0. -/
lemma X0 : 180 ≤ 1000 * pay G g (mates G (c 0)) (L 0) := by
  have a := dpay S N H 0 0
  have : (2:ℝ) ≤ ss G c L 0 0 := by
    have := F.w0; unfold ss; exact_mod_cast (show 2 ≤ _ by omega)
  linarith

lemma com {i j : Fin 5} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) (e : 0 < cn G (L i) (L j)) :
    180 ≤ 1000 * (pay G g {c 0} (L i) + pay G g {c 0} (L j) + pay G g (L i) (L j)) :=
  common_blocks S H F.two (N.cs 0) (N.lb i) (N.lb j) (loose_disj N hij) (fun v h => (N.l0 i v h).1) (fun v h => (N.l0 j v h).1)
    (by rw [F.x0 i hi]; norm_num) (by rw [F.x0 j hj]; norm_num) e

lemma LS_nonneg : 0 ≤ LS G g L := by
  have n := pay_nonneg (G := G) H.nonneg
  unfold LS
  have m01 := n (L 0) (L 1); have m02 := n (L 0) (L 2); have m03 := n (L 0) (L 3); have m04 := n (L 0) (L 4)
  have m12 := n (L 1) (L 2); have m13 := n (L 1) (L 3); have m14 := n (L 1) (L 4)
  have m23 := n (L 2) (L 3); have m24 := n (L 2) (L 4); have m34 := n (L 3) (L 4)
  linarith

/-- No pair between the bow-ties 1 and 2. -/
theorem v_zero (v : uu G (c 1) (c 2) = 0) : 1707 ≤ 1000 * ZZ G g := by
  have b := base' S N H F
  have d := dt_all S N H F
  have a := X0 S N H F
  have l := LS_nonneg S N H F
  have p := PP_nonneg (G := G) H.nonneg (c 1) (c 2)
  have q := fun t => pay_nonneg (G := G) H.nonneg {c 0} (L t)
  have q1 := q 1; have q2 := q 2; have q3 := q 3; have q4 := q 4
  rw [v] at d; push_cast at d
  linarith

/-- A triangle of loose bases. -/
theorem triangle {t : Fin 5 × Fin 5 × Fin 5} (ht : t ∈ triples) (h1 : 0 < cn G (L t.1) (L t.2.1))
    (h2 : 0 < cn G (L t.2.1) (L t.2.2)) (h3 : 0 < cn G (L t.2.2) (L t.1)) : 1707 ≤ 1000 * ZZ G g := by
  have b := base' S N H F
  have d := dt_all S N H F
  have dn := fun t => dt_nonneg S N H F t
  have a := X0 S N H F
  have p := PP_nonneg (G := G) H.nonneg (c 1) (c 2)
  have q := fun t => pay_nonneg (G := G) H.nonneg {c 0} (L t)
  have q1 := q 1; have q2 := q 2; have q3 := q 3; have q4 := q 4
  have ne : t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := triples_ne t ht
  have T := tri_blocks S H F.two (N.lb t.1) (N.lb t.2.1) (N.lb t.2.2) (loose_disj N ne.1) (loose_disj N ne.2.1)
    (loose_disj N ne.2.2) subset_rfl subset_rfl subset_rfl (fun v h => (N.l0 _ v h).1) (fun v h => (N.l0 _ v h).1)
    (fun v h => (N.l0 _ v h).1) h1 h2 h3
  have l := three_edges (f := fun i j => pay G g (L i) (L j)) (fun _ _ => pay_nonneg H.nonneg _ _) (fun _ _ => pay_symm _ _) ht
  have l : _ ≤ LS G g L := l
  have pp := pair_pay S H (N.cs 1) (N.cs 2) fun e => absurd (N.ci e) (by decide)
  have o : ∀ A B, gs G (oo noOm) A B = 0 := fun A B => Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun u _ => by
    unfold oo noOm; simp
  have oP : ∀ X Y, PP G (oo noOm) X Y = 0 := fun X Y => by unfold PP pay; simp only [o]; ring
  rw [oP] at pp
  have q0 : (0:ℝ) ≤ (cn G {c 1} {c 2} : ℕ) := Nat.cast_nonneg _
  have pp : 333 * ((uu G (c 1) (c 2) : ℝ) - 2) ≤ 1000 * PP G g (c 1) (c 2) := by
    unfold uu; push_cast at pp ⊢; linarith
  have v := F.u12
  have dn0 := dn 0; have dn1 := dn 1; have dn2 := dn 2; have dn3 := dn 3; have dn4 := dn 4
  generalize uu G (c 1) (c 2) = w at *
  interval_cases w <;> push_cast at d pp <;> linarith

include m0

variable {B : Fin 3 → Fin 2 → Finset V} (hB : Halves G c B)
include hB

lemma tri_c (h : Fin 2) {i : Fin 5} (hi : i ≠ 0) (e : 0 < cn G (L 0) (L i)) :
    200 ≤ 1000 * (pay G g (B 0 h) (L 0) + pay G g (L 0) (L i) + pay G g {c 0} (L i)) := by
  have w : 0 < cn G (B 0 h) (L 0) := by
    have w := F.w0
    rw [hB.un, cn_union (hB.dj 0)] at w
    have a := half_loose_le S hB 0 0 (N.lb 0)
    have b := half_loose_le S hB 0 1 (N.lb 0)
    fin_cases h
    · change 0 < cn G (B 0 0) (L 0); omega
    · change 0 < cn G (B 0 1) (L 0); omega
  exact tri_blocks_centre S H F.two (N.cs 0) m0 (hB.ba 0 h) (N.lb 0) (N.lb i) (half_loose S N hB 0 h 0) (loose_disj N hi.symm)
    (half_loose S N hB 0 h i).symm (fun v hv => half_priv S N hB hv) (fun v h => (N.l0 _ v h).1) (fun v h => (N.l0 _ v h).1)
    w e (by rw [F.x0 i hi]; norm_num)

/-- One pair between the bow-ties 1 and 2: an edge at 0 and one disjoint from it. -/
theorem v_one (v : uu G (c 1) (c 2) = 1) (e1 : 0 < cn G (L 0) (L 1)) (e2 : 0 < cn G (L 2) (L 3)) : 1707 ≤ 1000 * ZZ G g := by
  have b := base' S N H F
  have d := dt_all S N H F
  have n := pay_nonneg (G := G) H.nonneg
  have p := PP_nonneg (G := G) H.nonneg (c 1) (c 2)
  have t := tri_c S N H F m0 hB 0 (by decide) e1
  have k := com S N H F (by decide) (by decide) (by decide) e2
  have a := pay_mono (G := G) H.nonneg (hB.sub 0 0) (subset_refl (L 0))
  have q4 := n {c 0} (L 4)
  have m02 := n (L 0) (L 2); have m03 := n (L 0) (L 3); have m04 := n (L 0) (L 4)
  have m12 := n (L 1) (L 2); have m13 := n (L 1) (L 3); have m14 := n (L 1) (L 4)
  have m24 := n (L 2) (L 4); have m34 := n (L 3) (L 4)
  rw [v] at d; push_cast at d
  unfold LS at b
  linarith

/-- Two pairs, `0` with three neighbours. -/
theorem v_two_small (v : uu G (c 1) (c 2) = 2) (e1 : 0 < cn G (L 0) (L 1)) (e2 : 0 < cn G (L 0) (L 2)) (e3 : 0 < cn G (L 0) (L 3))
    (e4 : 0 < cn G (L 3) (L 4)) : 1707 ≤ 1000 * ZZ G g := by
  have b := base' S N H F
  have n := pay_nonneg (G := G) H.nonneg
  have p := PP_nonneg (G := G) H.nonneg (c 1) (c 2)
  have t := tri_c S N H F m0 hB 0 (by decide) e1
  have t' := tri_c S N H F m0 hB 1 (by decide) e2
  have k := com S N H F (by decide) (by decide) (by decide) e4
  have a : pay G g (mates G (c 0)) (L 0) = pay G g (B 0 0) (L 0) + pay G g (B 0 1) (L 0) := by
    rw [hB.un, pay_union (hB.dj 0)]
  have a' := fun t => dt_ge S N H F t
  have a1 := a' 1; have a2 := a' 2; have a3 := a' 3; have a4 := a' 4
  have d0 := dt_nonneg S N H F 0
  have s : (11:ℝ) ≤ (ss G c L 1 1 + ss G c L 2 1 : ℕ) + (ss G c L 1 2 + ss G c L 2 2 : ℕ) +
      (ss G c L 1 3 + ss G c L 2 3 : ℕ) + (ss G c L 1 4 + ss G c L 2 4 : ℕ) := by
    have s1 := F.s1; have s2 := F.s2; have d0 := F.deg 0
    norm_num at d0
    exact_mod_cast (show 11 ≤ (ss G c L 1 1 + ss G c L 2 1) + (ss G c L 1 2 + ss G c L 2 2) +
      (ss G c L 1 3 + ss G c L 2 3) + (ss G c L 1 4 + ss G c L 2 4) by omega)
  have m03 := n (L 0) (L 3); have m04 := n (L 0) (L 4)
  have m12 := n (L 1) (L 2); have m13 := n (L 1) (L 3); have m14 := n (L 1) (L 4)
  have m23 := n (L 2) (L 3); have m24 := n (L 2) (L 4)
  unfold LS at b
  linarith

/-- A triangle of a half of a bow-tie and two loose bases. -/
lemma tri_h {i : Fin 3} {h : Fin 2} {p a : Fin 5} (hpa : p ≠ a) (h1 : 0 < cn G (B i h) (L p)) (h2 : 0 < cn G (L p) (L a))
    (h3 : 0 < cn G (B i h) (L a)) :
    530 ≤ 1000 * (pay G g (mates G (c i)) (L p) + pay G g (L p) (L a) + pay G g (mates G (c i)) (L a)) := by
  have t := tri_blocks S H F.two (hB.ba i h) (N.lb p) (N.lb a) (half_loose S N hB i h p) (loose_disj N hpa)
    (half_loose S N hB i h a).symm (Finset.subset_insert _ _) subset_rfl subset_rfl (fun v hv => half_priv S N hB hv)
    (fun v h => (N.l0 _ v h).1) (fun v h => (N.l0 _ v h).1) h1 h2 (by rwa [cn_symm])
  have w := pay_mono (G := G) H.nonneg (hB.sub i h) (subset_refl (L p))
  have w' := pay_mono (G := G) H.nonneg (hB.sub i h) (subset_refl (L a))
  rw [pay_symm (L a)] at t
  linarith

/-- A triangle of halves of the bow-ties 1 and 2 and a loose base. -/
lemma tri_hh {h k : Fin 2} {p : Fin 5} (h1 : 0 < cn G (B 1 h) (B 2 k)) (h2 : 0 < cn G (B 1 h) (L p))
    (h3 : 0 < cn G (B 2 k) (L p)) : 530 ≤ 1000 * (PP G g (c 1) (c 2) + dt G g c L p) := by
  have t := tri_blocks S H F.two (hB.ba 1 h) (hB.ba 2 k) (N.lb p) (half_half S N hB (by decide) h k) (half_loose S N hB 2 k p)
    (half_loose S N hB 1 h p).symm (Finset.subset_insert _ _) (Finset.subset_insert _ _) subset_rfl
    (fun v hv => half_priv S N hB hv) (fun v hv => half_priv S N hB hv) (fun v h => (N.l0 _ v h).1) h1 h3 (by rwa [cn_symm])
  have a := pay_mono (G := G) H.nonneg (hB.sub 1 h) (subset_refl (L p))
  have b := pay_mono (G := G) H.nonneg (hB.sub 2 k) (subset_refl (L p))
  have e := pay_mono (G := G) H.nonneg (hB.sub 1 h) (hB.sub 2 k)
  have n1 := gs_nonneg (G := G) H.nonneg (mates G (c 1)) {c 2}
  have n2 := gs_nonneg (G := G) H.nonneg (mates G (c 2)) {c 1}
  rw [pay_symm (L p)] at t
  unfold PP dt
  linarith

/-- Six edges, `0, 3, 4` against `1, 2`; the double contacts are at 3 (bow-tie 1) and at 4 (bow-tie 2). -/
theorem v_two_large' (v : uu G (c 1) (c 2) = 2) (e13 : 0 < cn G (L 1) (L 3)) (e14 : 0 < cn G (L 1) (L 4))
    (e23 : 0 < cn G (L 2) (L 3)) (e24 : 0 < cn G (L 2) (L 4)) (s11 : ss G c L 1 1 = 1) (s12 : ss G c L 1 2 = 1)
    (s21 : ss G c L 2 1 = 1) (s22 : ss G c L 2 2 = 1) (s13 : ss G c L 1 3 = 2) (s14 : ss G c L 1 4 = 1)
    (s23 : ss G c L 2 3 = 1) (s24 : ss G c L 2 4 = 2) : 1707 ≤ 1000 * ZZ G g := by
  have b := base' S N H F
  have x0 := X0 S N H F
  have n := pay_nonneg (G := G) H.nonneg
  have p := PP_nonneg (G := G) H.nonneg (c 1) (c 2)
  have dn := fun t => dt_nonneg S N H F t
  have dn0 := dn 0; have dn1 := dn 1; have dn2 := dn 2; have dn3 := dn 3; have dn4 := dn 4
  have D3 := dt_one S N H F (t := 3) (Or.inl s13.ge)
  have D4 := dt_one S N H F (t := 4) (Or.inr s24.ge)
  have P3 := dpay S N H 1 3; have P4 := dpay S N H 2 4
  rw [s13] at P3; rw [s24] at P4
  push_cast at P3 P4
  have m01 := n (L 0) (L 1); have m02 := n (L 0) (L 2); have m03 := n (L 0) (L 3); have m04 := n (L 0) (L 4)
  have m12 := n (L 1) (L 2); have m13 := n (L 1) (L 3); have m14 := n (L 1) (L 4)
  have m23 := n (L 2) (L 3); have m24 := n (L 2) (L 4); have m34 := n (L 3) (L 4)
  have k13 := com S N H F (by decide) (by decide) (by decide) e13
  have k14 := com S N H F (by decide) (by decide) (by decide) e14
  have k23 := com S N H F (by decide) (by decide) (by decide) e23
  have k24 := com S N H F (by decide) (by decide) (by decide) e24
  have r := fun i t => n (mates G (c i)) (L t)
  have r11 := r 1 1; have r12 := r 1 2; have r13 := r 1 3; have r14 := r 1 4
  have r21 := r 2 1; have r22 := r 2 2; have r23 := r 2 3; have r24 := r 2 4
  have sp : ∀ i t, cn G (mates G (c i)) (L t) = cn G (B i 0) (L t) + cn G (B i 1) (L t) := fun i t => by
    rw [hB.un, cn_union (hB.dj i)]
  have hl := fun i h t => half_loose_le S hB i h (N.lb t)
  have cw := fun i t => wl_le S (N.cs i) (N.lb t)
  unfold LS at b
  unfold ss at s11 s12 s21 s22 s13 s14 s23 s24
  -- the double contacts use both halves
  have h13 : ∀ h, 0 < cn G (B 1 h) (L 3) := fun h => by
    have := cw 1 3; have := sp 1 3; have := hl 1 0 3; have := hl 1 1 3
    fin_cases h
    · change 0 < cn G (B 1 0) (L 3); omega
    · change 0 < cn G (B 1 1) (L 3); omega
  have h24 : ∀ h, 0 < cn G (B 2 h) (L 4) := fun h => by
    have := cw 2 4; have := sp 2 4; have := hl 2 0 4; have := hl 2 1 4
    fin_cases h
    · change 0 < cn G (B 2 0) (L 4); omega
    · change 0 < cn G (B 2 1) (L 4); omega
  by_cases t11 : ∃ h, 0 < cn G (B 1 h) (L 1)
  · obtain ⟨h, h1⟩ := t11
    have T := tri_h S N H F m0 hB (p := 3) (a := 1) (by decide) (h13 h) (by rwa [cn_symm]) h1
    rw [pay_symm (L 3)] at T
    unfold dt at b dn0; linarith
  by_cases t12 : ∃ h, 0 < cn G (B 1 h) (L 2)
  · obtain ⟨h, h1⟩ := t12
    have T := tri_h S N H F m0 hB (p := 3) (a := 2) (by decide) (h13 h) (by rwa [cn_symm]) h1
    rw [pay_symm (L 3)] at T
    unfold dt at b dn0; linarith
  by_cases t21 : ∃ h, 0 < cn G (B 2 h) (L 1)
  · obtain ⟨h, h1⟩ := t21
    have T := tri_h S N H F m0 hB (p := 4) (a := 1) (by decide) (h24 h) (by rwa [cn_symm]) h1
    rw [pay_symm (L 4)] at T
    unfold dt at b dn0; linarith
  by_cases t22 : ∃ h, 0 < cn G (B 2 h) (L 2)
  · obtain ⟨h, h1⟩ := t22
    have T := tri_h S N H F m0 hB (p := 4) (a := 2) (by decide) (h24 h) (by rwa [cn_symm]) h1
    rw [pay_symm (L 4)] at T
    unfold dt at b dn0; linarith
  -- so 1 and 2 are joined to the centres, whose extra pairs are used up
  push Not at t11 t12 t21 t22
  have z11 := sp 1 1; have z12 := sp 1 2; have z21 := sp 2 1; have z22 := sp 2 2
  have y := t11 0; have y := t11 1; have y := t12 0; have y := t12 1
  have y := t21 0; have y := t21 1; have y := t22 0; have y := t22 1
  have c1 := F.c1; have c2 := F.c2
  have z14 := sp 1 4; have z23 := sp 2 3
  have RR : cn G (mates G (c 1)) (mates G (c 2)) = 2 := by unfold uu at v; omega
  have h14 : ∃ h, 0 < cn G (B 1 h) (L 4) := by
    by_contra hn; push Not at hn
    have := hn 0; have := hn 1; omega
  have h23 : ∃ h, 0 < cn G (B 2 h) (L 3) := by
    by_contra hn; push Not at hn
    have := hn 0; have := hn 1; omega
  obtain ⟨h₀, h14⟩ := h14
  obtain ⟨k₀, h23⟩ := h23
  have fin : (∃ h k, 0 < cn G (B 1 h) (B 2 k) ∧ (k = k₀ ∨ h = h₀)) := by
    by_contra hn
    push Not at hn
    have hz : ∀ h k, (k = k₀ ∨ h = h₀) → cn G (B 1 h) (B 2 k) = 0 := fun h k hk => by
      by_contra h0
      have := hn h k (Nat.pos_of_ne_zero h0)
      tauto
    have sp2 : ∀ h, cn G (B 1 h) (mates G (c 2)) = cn G (B 1 h) (B 2 0) + cn G (B 1 h) (B 2 1) := fun h => by
      rw [cn_symm, hB.un, cn_union (hB.dj 2), cn_symm (B 2 0), cn_symm (B 2 1)]
    rw [hB.un 1, cn_union (hB.dj 1), sp2, sp2] at RR
    have o := fun h k => half_half_le S hB 1 h 2 k
    have o00 := o 0 0; have o01 := o 0 1; have o10 := o 1 0; have o11 := o 1 1
    have z00 := hz 0 0; have z01 := hz 0 1; have z10 := hz 1 0; have z11 := hz 1 1
    fin_cases h₀ <;> fin_cases k₀ <;> simp at z00 z01 z10 z11 <;> omega
  obtain ⟨h, k, h1, h2 | h2⟩ := fin
  · subst h2
    have T := tri_hh S N H F m0 hB h1 (h13 h) h23
    linarith
  · subst h2
    have T := tri_hh S N H F m0 hB h1 h14 (h24 k)
    linarith

end

section
variable (S : Fam 3 G x) {c : Fin 3 → V} {L : Fin 5 → Finset V} (N : Num G c L) (H : Gains G x g noOm)
  (e32 : numExtra G = 32) (l0 : lack G = 0) (m0 : mm G (c 0) = 4) (m1 : mm G (c 1) = 3) (m2 : mm G (c 2) = 3)
  (h00 : cn G {c 0} (L 0) = 0)
include S N H e32 l0 m0 m1 m2 h00

set_option maxHeartbeats 1600000 in
/-- Six edges, `0, 3, 4` against `1, 2`. -/
theorem v_two_large (v : uu G (c 1) (c 2) = 2) (e01 : 0 < cn G (L 0) (L 1)) (e02 : 0 < cn G (L 0) (L 2))
    (e13 : 0 < cn G (L 1) (L 3)) (e14 : 0 < cn G (L 1) (L 4))
    (e23 : 0 < cn G (L 2) (L 3)) (e24 : 0 < cn G (L 2) (L 4)) : 1707 ≤ 1000 * ZZ G g := by
  have F := facts S N e32 l0 m0 m1 m2 h00
  obtain ⟨B, hB⟩ := exists_halves S N
  have b := base' S N H F
  have x0 := X0 S N H F
  have n := pay_nonneg (G := G) H.nonneg
  have p := PP_nonneg (G := G) H.nonneg (c 1) (c 2)
  have dn := fun t => dt_nonneg S N H F t
  have dn0 := dn 0; have dn1 := dn 1; have dn2 := dn 2; have dn3 := dn 3; have dn4 := dn 4
  have m01 := n (L 0) (L 1); have m02 := n (L 0) (L 2); have m03 := n (L 0) (L 3); have m04 := n (L 0) (L 4)
  have m12 := n (L 1) (L 2); have m14 := n (L 1) (L 4)
  have m23 := n (L 2) (L 3); have m34 := n (L 3) (L 4)
  have k13 := com S N H F (by decide) (by decide) (by decide) e13
  have k24 := com S N H F (by decide) (by decide) (by decide) e24
  -- degrees
  have le := loose_edges S N H F
  rw [v] at le
  have d0 := F.deg 0; have d1 := F.deg 1; have d2 := F.deg 2; have d3 := F.deg 3; have d4 := F.deg 4
  rw [ll_self N] at d0 d1 d2 d3 d4
  rw [cn_symm (L 1) (L 0)] at d1
  rw [cn_symm (L 2) (L 0), cn_symm (L 2) (L 1)] at d2
  rw [cn_symm (L 3) (L 0), cn_symm (L 3) (L 1), cn_symm (L 3) (L 2)] at d3
  rw [cn_symm (L 4) (L 0), cn_symm (L 4) (L 1), cn_symm (L 4) (L 2), cn_symm (L 4) (L 3)] at d4
  norm_num at d0 d1 d2 d3 d4
  have t1 := fun t => F.le 1 t
  have t2 := fun t => F.le 2 t
  have t13 := t1 3; have t14 := t1 4; have t23 := t2 3; have t24 := t2 4
  have s1 := F.s1; have s2 := F.s2
  rw [v] at s1 s2
  have D3 := dt_one S N H F (t := 3) (by omega)
  have D4 := dt_one S N H F (t := 4) (by omega)
  unfold LS at b
  by_cases q0 : ss G c L 1 0 = 1
  swap
  · have D0 := dt_one S N H F (t := 0) (by have := t1 0; have := t2 0; omega)
    linarith
  by_cases q1 : ss G c L 1 1 = 1
  swap
  · have D0 := dt_one S N H F (t := 1) (by have := t1 1; have := t2 1; omega)
    linarith
  by_cases q2 : ss G c L 1 2 = 1
  swap
  · have D0 := dt_one S N H F (t := 2) (by have := t1 2; have := t2 2; omega)
    linarith
  by_cases q3 : ss G c L 1 3 = 2
  · exact v_two_large' S N H F m0 hB v e13 e14 e23 e24 q1 q2 (by omega) (by omega) q3 (by omega) (by omega) (by omega)
  · -- exchange 3 and 4
    have N' := N.perm (Equiv.refl _) (Equiv.swap 3 4)
    have F' := facts S N' e32 l0 m0 m1 m2 (by exact h00)
    exact v_two_large' S N' H F' m0 (show Halves G (c ∘ (Equiv.refl _)) B from hB) v e14 e13 e24 e23 q1 q2
      (show ss G c L 2 1 = 1 by omega) (show ss G c L 2 2 = 1 by omega) (show ss G c L 1 4 = 2 by omega)
      (show ss G c L 1 3 = 1 by omega) (show ss G c L 2 4 = 1 by omega) (show ss G c L 2 3 = 2 by omega)

set_option maxHeartbeats 1600000 in
/-- **The profile 334**, with the loose base 0 as said. -/
theorem last_zero : 1707 ≤ 1000 * ZZ G g := by
  have F := facts S N e32 l0 m0 m1 m2 h00
  obtain ⟨B, hB⟩ := exists_halves S N
  have le := loose_edges S N H F
  have v3 := F.u12
  by_cases v0 : uu G (c 1) (c 2) = 0
  · exact v_zero S N H F v0
  have one : ∀ i j, cn G (L i) (L j) ≤ 1 := fun i j => bb_le S (N.lb i) (N.lb j)
  let e : Fin 10 → Bool := ![decide (0 < cn G (L 0) (L 1)), decide (0 < cn G (L 0) (L 2)), decide (0 < cn G (L 0) (L 3)),
    decide (0 < cn G (L 0) (L 4)), decide (0 < cn G (L 1) (L 2)), decide (0 < cn G (L 1) (L 3)), decide (0 < cn G (L 1) (L 4)),
    decide (0 < cn G (L 2) (L 3)), decide (0 < cn G (L 2) (L 4)), decide (0 < cn G (L 3) (L 4))]
  have tn : ∀ n : ℕ, n ≤ 1 → (decide (0 < n)).toNat = n := fun n hn => by interval_cases n <;> rfl
  have ce : cnt e = 4 + uu G (c 1) (c 2) := by
    rw [← le]
    have : cnt e = (e 0).toNat + ((e 1).toNat + ((e 2).toNat + ((e 3).toNat + ((e 4).toNat + ((e 5).toNat + ((e 6).toNat +
      ((e 7).toNat + ((e 8).toNat + ((e 9).toNat + 0))))))))) := rfl
    rw [this]
    simp only [e, Matrix.cons_val]
    rw [tn _ (one _ _), tn _ (one _ _), tn _ (one _ _), tn _ (one _ _), tn _ (one _ _), tn _ (one _ _), tn _ (one _ _),
      tn _ (one _ _), tn _ (one _ _), tn _ (one _ _)]
    ring
  have ev : ∀ i j, at2 e i j = true → 0 < cn G (L i) (L j) := fun i j h => by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd (show false = true from h) (by decide)
      | exact of_decide_eq_true h
      | (rw [cn_symm]; exact of_decide_eq_true h)
  have gr := graphs e (by omega) (by omega)
  -- relabelling
  have pe : ∀ o ∈ orders, ∃ τ : Equiv.Perm (Fin 5), τ 0 = 0 ∧ τ 1 = o.1 ∧ τ 2 = o.2.1 ∧ τ 3 = o.2.2.1 ∧ τ 4 = o.2.2.2 := fun o ho => by
    have bij : ∀ o ∈ orders, Function.Injective ![0, o.1, o.2.1, o.2.2.1, o.2.2.2] := by decide +kernel
    exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (bij o ho)), rfl, rfl, rfl, rfl, rfl⟩
  unfold cases at gr
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at gr
  rcases gr with ((⟨t, ht, ⟨h1, h2⟩, h3⟩ | ⟨c5, o, ho, h1, h2⟩) | ⟨c6, o, ho, ⟨⟨h1, h2⟩, h3⟩, h4⟩) |
    ⟨c6, o, ho, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  · exact triangle S N H F ht (ev _ _ h1) (ev _ _ h2) (ev _ _ h3)
  all_goals
    obtain ⟨τ, t0, t1, t2, t3, t4⟩ := pe o ho
    have N' := N.perm (Equiv.refl _) τ
    have h00' : cn G {(c ∘ (Equiv.refl (Fin 3))) 0} ((L ∘ τ) 0) = 0 := by
      rw [Function.comp_apply, Function.comp_apply, t0]; exact h00
  · have F' := facts S N' e32 l0 m0 m1 m2 h00'
    exact v_one S N' H F' m0 (show Halves G (c ∘ (Equiv.refl _)) B from hB) (show uu G (c 1) (c 2) = 1 by omega)
      (by simp only [Function.comp_apply, t0, t1]; exact ev _ _ h1) (by simp only [Function.comp_apply, t2, t3]; exact ev _ _ h2)
  · have F' := facts S N' e32 l0 m0 m1 m2 h00'
    exact v_two_small S N' H F' m0 (show Halves G (c ∘ (Equiv.refl _)) B from hB) (show uu G (c 1) (c 2) = 2 by omega)
      (by simp only [Function.comp_apply, t0, t1]; exact ev _ _ h1) (by simp only [Function.comp_apply, t0, t2]; exact ev _ _ h2)
      (by simp only [Function.comp_apply, t0, t3]; exact ev _ _ h4) (by simp only [Function.comp_apply, t3, t4]; exact ev _ _ h3)
  · exact v_two_large S N' H e32 l0 m0 m1 m2 h00' (show uu G (c 1) (c 2) = 2 by omega)
      (by simp only [Function.comp_apply, t0, t1]; exact ev _ _ h1) (by simp only [Function.comp_apply, t0, t2]; exact ev _ _ h2)
      (by simp only [Function.comp_apply, t1, t3]; exact ev _ _ h3) (by simp only [Function.comp_apply, t1, t4]; exact ev _ _ h4)
      (by simp only [Function.comp_apply, t2, t3]; exact ev _ _ h5) (by simp only [Function.comp_apply, t2, t4]; exact ev _ _ h6)

end

/-- **The profile 334 is impossible.** -/
theorem last_334 (S : Fam 3 G x) {c : Fin 3 → V} {L : Fin 5 → Finset V} (N : Num G c L) (H : Gains G x g Om)
    (e32 : numExtra G = 32) (l0 : lack G = 0) (m0 : mm G (c 0) = 4) (m1 : mm G (c 1) = 3) (m2 : mm G (c 2) = 3) :
    200692 < 117600 * ZZ G g := by
  have two : ∀ v, ¬IsShared G v → mm G v = 2 := by
    have ex := extra_two S N
    have mt := mm_total S N
    rw [e32, m0, m1, m2] at mt
    have lk : ∑ v with ¬IsShared G v, (2 - mm G v) = 0 := l0
    rw [lk, Fin.sum_univ_five] at ex
    have h2 : ∑ v with ¬IsShared G v, (mm G v - 2) = 0 := by omega
    intro v hv
    have a := Finset.sum_eq_zero_iff.1 lk v (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩)
    have b := Finset.sum_eq_zero_iff.1 h2 v (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩)
    omega
  have H' := gains_no S N H two
  -- a loose base without contact with the centre
  obtain ⟨t, ht⟩ : ∃ t, cn G {c 0} (L t) = 0 := by
    by_contra hn
    push Not at hn
    have e := mm_cent S N 0
    rw [m0, Fin.sum_univ_five] at e
    have n0 := hn 0; have n1 := hn 1; have n2 := hn 2; have n3 := hn 3; have n4 := hn 4
    omega
  have := last_zero S (N.perm (Equiv.refl _) (Equiv.swap 0 t)) H' e32 l0 m0 m1 m2 (by
    simp only [Function.comp_apply, Equiv.swap_apply_left]; exact ht)
  linarith

end ThreeBowTies
