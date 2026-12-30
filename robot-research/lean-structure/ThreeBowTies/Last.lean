import ThreeBowTies.Triangles
import ThreeBowTies.Graphs

/-!
# A centre of degree four and two of degree three (section 4 of the text)

Loose base 0 is the one without contact with the centre `c 0` of degree four.
-/

open Classical TriangleRules

namespace ThreeBowTies

open EndPrices CentreDegrees
open WeightedWinners hiding wt wt_pos cost pr
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E} {g : V → V → ℝ} {Om : V → V → Prop}

/-- Pairs between a bow-tie and a loose base. -/
noncomputable def ss (G : SimpleGraph V) (c : Fin 3 → V) (L : Fin 5 → Finset V) (i : Fin 3) (t : Fin 5) : ℕ :=
  cn G (mates G (c i)) (L t) + cn G {c i} (L t)

/-- The gains between loose bases. -/
noncomputable def LS (G : SimpleGraph V) (g : V → V → ℝ) (L : Fin 5 → Finset V) : ℝ :=
  pay G g (L 0) (L 1) + pay G g (L 0) (L 2) + pay G g (L 0) (L 3) + pay G g (L 0) (L 4) + pay G g (L 1) (L 2) +
    pay G g (L 1) (L 3) + pay G g (L 1) (L 4) + pay G g (L 2) (L 3) + pay G g (L 2) (L 4) + pay G g (L 3) (L 4)

/-- The numbers in the profile 334. -/
structure Facts (G : SimpleGraph V) (c : Fin 3 → V) (L : Fin 5 → Finset V) : Prop where
  two : ∀ v, ¬IsShared G v → mm G v = 2
  w0 : cn G (mates G (c 0)) (L 0) = 2
  x0 : ∀ t, t ≠ 0 → cn G {c 0} (L t) = 1
  u01 : uu G (c 0) (c 1) = 3
  u02 : uu G (c 0) (c 2) = 3
  u12 : uu G (c 1) (c 2) ≤ 3
  s1 : ss G c L 1 0 + ss G c L 1 1 + ss G c L 1 2 + ss G c L 1 3 + ss G c L 1 4 + uu G (c 1) (c 2) = 8
  s2 : ss G c L 2 0 + ss G c L 2 1 + ss G c L 2 2 + ss G c L 2 3 + ss G c L 2 4 + uu G (c 1) (c 2) = 8
  c1 : 1 + cn G (mates G (c 2)) {c 1} + (cn G {c 1} (L 0) + cn G {c 1} (L 1) + cn G {c 1} (L 2) + cn G {c 1} (L 3) +
    cn G {c 1} (L 4)) ≤ 3
  c2 : 1 + cn G (mates G (c 1)) {c 2} + (cn G {c 2} (L 0) + cn G {c 2} (L 1) + cn G {c 2} (L 2) + cn G {c 2} (L 3) +
    cn G {c 2} (L 4)) ≤ 3
  deg : ∀ t, ss G c L 1 t + ss G c L 2 t + (cn G (L t) (L 0) + cn G (L t) (L 1) + cn G (L t) (L 2) + cn G (L t) (L 3) +
    cn G (L t) (L 4)) + (if t = 0 then 2 else 1) = 6
  le : ∀ i t, ss G c L i t ≤ 2

section
variable (S : Fam 3 G x) {c : Fin 3 → V} {L : Fin 5 → Finset V} (N : Num G c L)
include S N

omit N in
/-- A wing with two extra neighbours is not joined to a centre with four. -/
lemma no_arrow (hm : ∀ v, ¬IsShared G v → mm G v = 2) {X Y : V} (hX : IsShared G X) (hY : IsShared G Y) (m0 : mm G X = 4) :
    cn G (mates G Y) {X} = 0 := cn_zero fun v hv u hu h => by
  rw [Finset.mem_singleton] at hu; subst hu
  have a := (S.wing_of hY hv).2
  have b := S.pair h
  have q : 0 < qq G v := Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨mem_partners.2 h, hX⟩⟩
  have := hm v (S.mate_private hY hv)
  unfold kk at b; omega

set_option maxHeartbeats 2000000 in
/-- **The numbers**, `c 0` without contact with `L 0`. -/
theorem facts (e32 : numExtra G = 32) (l0 : lack G = 0) (m0 : mm G (c 0) = 4) (m1 : mm G (c 1) = 3) (m2 : mm G (c 2) = 3)
    (h00 : cn G {c 0} (L 0) = 0) : Facts G c L := by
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
  have a10 := no_arrow S two (N.cs 0) (N.cs 1) m0
  have a20 := no_arrow S two (N.cs 0) (N.cs 2) m0
  have k := fun i => S.kk_shared (N.cs i)
  have z := fun i => S.zz_shared (N.cs i)
  have q0 := qq_cent S N 0
  have q1 := qq_cent S N 1
  have q2 := qq_cent S N 2
  have k0 := k 0
  unfold kk at k0
  rw [z 0, m0] at k0
  simp only [Fin.sum_univ_three, pt_self] at q0 q1 q2
  rw [pt_symm (c 1) (c 0)] at q1
  rw [pt_symm (c 2) (c 0), pt_symm (c 2) (c 1)] at q2
  have p0 : pt G (c 0) (c 1) = 0 ∧ pt G (c 0) (c 2) = 0 := by omega
  have p12 : pt G (c 1) (c 2) = 0 := by
    by_contra hn
    have hp : Partner G (c 1) (c 2) := by by_contra h; exact hn (if_neg h)
    have := S.pair hp
    unfold kk at this; rw [m1, m2] at this; omega
  have kX : kk G (c 0) = 4 := by unfold kk; rw [z 0, m0]; omega
  have touch : ∀ i : Fin 3, i ≠ 0 → cn G (mates G (c i)) {c 0} = 0 → pt G (c 0) (c i) = 0 → 1 ≤ cn G (mates G (c 0)) {c i} :=
    fun i hi h h' => by
      rcases S.four_touch (N.cs 0) (N.cs i) (fun e => hi (N.ci e).symm) kX with t | ⟨v, hv, t⟩ | ⟨v, hv, t⟩
      · rw [pt, if_pos t] at h'; omega
      · have := cn_pos.2 ⟨v, hv, _, Finset.mem_singleton_self _, t⟩; omega
      · exact cn_pos.2 ⟨v, hv, _, Finset.mem_singleton_self _, t⟩
  have t1 := touch 1 (by decide) a10 p0.1
  have t2 := touch 2 (by decide) a20 p0.2
  have sm : ∀ i, ∑ v ∈ mates G (c i), mm G v = 8 := fun i => by
    rw [Finset.sum_congr rfl fun v hv => two v (S.mate_private (N.cs i) hv), Finset.sum_const, S.card_mates (N.cs i)]; rfl
  have sl : ∀ t, ∑ v ∈ L t, mm G v = 6 := fun t => by
    rw [Finset.sum_congr rfl fun v hv => two v (N.l0 t v hv).1, Finset.sum_const, (Fam.tri _ (N.lb t)).card_eq]; rfl
  have w0 := sm 0; have w1 := sm 1; have w2 := sm 2
  rw [sum_mm_set S N] at w0 w1 w2
  simp only [Fin.sum_univ_three, Fin.sum_univ_five, ww_self, wc_self] at w0 w1 w2
  have e0 := mm_cent S N 0; have e1 := mm_cent S N 1; have e2 := mm_cent S N 2
  rw [m0] at e0; rw [m1] at e1; rw [m2] at e2
  simp only [Fin.sum_univ_three, Fin.sum_univ_five, wc_self, pt_self] at e0 e1 e2
  have le : ∀ i t, cn G (mates G (c i)) (L t) + 2 * cn G {c i} (L t) ≤ 2 := fun i t => wl_le S (N.cs i) (N.lb t)
  have u01 := uu_le S N (show (0 : Fin 3) ≠ 1 by decide)
  have u02 := uu_le S N (show (0 : Fin 3) ≠ 2 by decide)
  have u12 := uu_le S N (show (1 : Fin 3) ≠ 2 by decide)
  have y10 := cn_symm (G := G) (mates G (c 1)) (mates G (c 0))
  have y20 := cn_symm (G := G) (mates G (c 2)) (mates G (c 0))
  have y21 := cn_symm (G := G) (mates G (c 2)) (mates G (c 1))
  have le00 := le 0 0; have le01 := le 0 1; have le02 := le 0 2; have le03 := le 0 3; have le04 := le 0 4
  have pt1 := pt_symm (G := G) (c 1) (c 0); have pt2 := pt_symm (G := G) (c 2) (c 0); have pt3 := pt_symm (G := G) (c 2) (c 1)
  have F : cn G {c 0} (L 1) = 1 ∧ cn G {c 0} (L 2) = 1 ∧ cn G {c 0} (L 3) = 1 ∧ cn G {c 0} (L 4) = 1 := by omega
  obtain ⟨f1, f2, f3, f4⟩ := F
  have u01' := u01; have u02' := u02; have u12' := u12
  unfold uu at u01' u02' u12'
  have gg : cn G (mates G (c 0)) (L 0) = 2 ∧ uu G (c 0) (c 1) = 3 ∧ uu G (c 0) (c 2) = 3 := by unfold uu; omega
  have a1 : cn G (mates G (c 0)) {c 1} = 1 ∧ cn G (mates G (c 0)) {c 2} = 1 := by
    have : ∀ i, i ≠ 0 → cn G (mates G (c 0)) {c i} ≤ 1 := fun i hi => by
      obtain ⟨w, u, T⟩ := S.two (N.cs i) (N.cs 0) fun e => hi (N.ci e)
      rw [cn_Arr]
      by_contra hn
      have := (arr_two T (Finset.card_pos.1 (by omega))).1
      omega
    have g1 := this 1 (by decide); have g2 := this 2 (by decide)
    exact ⟨le_antisymm g1 t1, le_antisymm g2 t2⟩
  refine ⟨two, gg.1, fun t ht => ?_, gg.2.1, gg.2.2, by omega, ?_, ?_, by omega, by omega, fun t => ?_, fun i t => ?_⟩
  · fin_cases t
    · exact absurd rfl ht
    · exact f1
    · exact f2
    · exact f3
    · exact f4
  · have := gg.2.1; unfold uu at this; unfold ss uu; omega
  · have := gg.2.2; unfold uu at this; unfold ss uu; omega
  · have h := sl t
    rw [sum_mm_set S N] at h
    simp only [Fin.sum_univ_three, Fin.sum_univ_five] at h
    rw [cn_symm (L t) {c 0}, cn_symm (L t) {c 1}, cn_symm (L t) {c 2}, cn_symm (L t) (mates G (c 0)), cn_symm (L t) (mates G (c 1)),
      cn_symm (L t) (mates G (c 2))] at h
    unfold ss
    split_ifs with ht
    · subst ht; rw [h00, gg.1] at h; omega
    · have q : cn G {c 0} (L t) = 1 := by
        fin_cases t
        · exact absurd rfl ht
        · exact f1
        · exact f2
        · exact f3
        · exact f4
      have := le 0 t
      omega
  · have := le i t; unfold ss; omega

/-- The gains with nothing omitted. -/
lemma gains_no (H : Gains G x g Om) (hm : ∀ v, ¬IsShared G v → mm G v = 2) : Gains G x g noOm where
  nonneg := H.nonneg
  zero := H.zero
  keep v u hv hp _ := H.keep v u hv hp fun ho => by
    have a := H.few v
    rw [hm v hv] at a
    have := Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨mem_partners.2 hp, ho⟩⟩
    exact absurd (this.trans_le a) (by norm_num)
  twice := H.twice
  few v := by
    have : ({u ∈ partners G v | noOm v u}).card = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun _ _ h => h)
    omega
  cost := H.cost

/-- **The payments used in every case.** -/
theorem base_pay (H : Gains G x g noOm) (F : Facts G c L) :
    666 + 1000 * PP G g (c 1) (c 2) + 1000 * pay G g (mates G (c 0)) (L 0) +
      1000 * (pay G g {c 0} (L 1) + pay G g {c 0} (L 2) + pay G g {c 0} (L 3) + pay G g {c 0} (L 4)) +
      1000 * ((pay G g (mates G (c 1)) (L 0) + pay G g (mates G (c 1)) (L 1) + pay G g (mates G (c 1)) (L 2) +
        pay G g (mates G (c 1)) (L 3) + pay G g (mates G (c 1)) (L 4)) +
        (pay G g (mates G (c 2)) (L 0) + pay G g (mates G (c 2)) (L 1) + pay G g (mates G (c 2)) (L 2) +
        pay G g (mates G (c 2)) (L 3) + pay G g (mates G (c 2)) (L 4))) + 1000 * LS G g L ≤ 1000 * ZZ G g := by
  have z := ZZ_ge S N H
  have o : ∀ A B, gs G (oo noOm) A B = 0 := fun A B => Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun u _ => by
    unfold oo noOm; simp
  have oP : ∀ X Y, PP G (oo noOm) X Y = 0 := fun X Y => by unfold PP pay; simp only [o]; ring
  have p1 := pair_pay S H (N.cs 0) (N.cs 1) fun e => absurd (N.ci e) (by decide)
  have p2 := pair_pay S H (N.cs 0) (N.cs 2) fun e => absurd (N.ci e) (by decide)
  have u1 := F.u01; have u2 := F.u02
  unfold uu at u1 u2
  rw [u1, oP] at p1
  rw [u2, oP] at p2
  have n := pay_nonneg (G := G) H.nonneg
  have n1 := fun t => n (mates G (c 0)) (L t)
  have a1 := n1 1; have a2 := n1 2; have a3 := n1 3; have a4 := n1 4
  have b0 := n {c 0} (L 0)
  have c1 := fun t => n {c 1} (L t)
  have c10 := c1 0; have c11 := c1 1; have c12 := c1 2; have c13 := c1 3; have c14 := c1 4
  have c2 := fun t => n {c 2} (L t)
  have c20 := c2 0; have c21 := c2 1; have c22 := c2 2; have c23 := c2 3; have c24 := c2 4
  have q1 : (0:ℝ) ≤ (cn G {c 0} {c 1} : ℕ) := Nat.cast_nonneg _
  have q2 : (0:ℝ) ≤ (cn G {c 0} {c 2} : ℕ) := Nat.cast_nonneg _
  simp only [Fin.sum_univ_three, Fin.sum_univ_five] at z
  unfold LS
  push_cast at p1 p2
  linarith

/-- A bow-tie and a loose base, nothing omitted. -/
lemma dpay (H : Gains G x g noOm) (i t) : 180 * ((ss G c L i t : ℝ) - 1) ≤ 1000 * pay G g (mates G (c i)) (L t) := by
  have h := loose_pay S H (N.cs i) (N.lb t) fun v hv => (N.l0 t v hv).1
  have o : ∀ A B, gs G (oo noOm) A B = 0 := fun A B => Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun u _ => by
    unfold oo noOm; simp
  rw [o, o] at h
  unfold ss; linarith

end

/-! ### Sums over pairs of loose bases -/

lemma three_edges {f : Fin 5 → Fin 5 → ℝ} (h0 : ∀ i j, 0 ≤ f i j) (hs : ∀ i j, f i j = f j i) {t : Fin 5 × Fin 5 × Fin 5}
    (ht : t ∈ triples) : f t.1 t.2.1 + f t.2.1 t.2.2 + f t.2.2 t.1 ≤
    f 0 1 + f 0 2 + f 0 3 + f 0 4 + f 1 2 + f 1 3 + f 1 4 + f 2 3 + f 2 4 + f 3 4 := by
  have a1 := h0 0 1; have a2 := h0 0 2; have a3 := h0 0 3; have a4 := h0 0 4; have b2 := h0 1 2
  have b3 := h0 1 3; have b4 := h0 1 4; have d3 := h0 2 3; have d4 := h0 2 4; have e4 := h0 3 4
  simp only [triples, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
  · rw [hs 2 0]; linarith
  · rw [hs 3 0]; linarith
  · rw [hs 4 0]; linarith
  · rw [hs 3 0]; linarith
  · rw [hs 4 0]; linarith
  · rw [hs 4 0]; linarith
  · rw [hs 3 1]; linarith
  · rw [hs 4 1]; linarith
  · rw [hs 4 1]; linarith
  · rw [hs 4 2]; linarith

end ThreeBowTies
