import ThreeBowTies.Ends
import ThreeBowTies.Arith

/-!
# The numbers of extra pairs between blocks, and the count
-/

open Classical TriangleRules
open scoped InnerProductSpace

namespace ThreeBowTies

open EndPrices CentreDegrees
open WeightedWinners hiding wt wt_pos cost pr
open ThreeLoose (numExtra)
open SharedWinner (basesAt)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E} {g : V → V → ℝ} {Om : V → V → Prop}

/-! ### Rule V -/

namespace Fam
variable {s : ℕ} (S : Fam s G x)
include S

/-- **Rule V at a centre with `m + q = 4`**: every other centre is joined to it, or one of the two is joined to a wing of
the other. -/
theorem four_touch {X Y : V} (hX : IsShared G X) (hY : IsShared G Y) (hne : X ≠ Y) (hk : kk G X = 4) :
    Partner G X Y ∨ (∃ z ∈ mates G Y, Partner G z X) ∨ ∃ z ∈ mates G X, Partner G z Y := by
  by_contra hn
  push Not at hn
  obtain ⟨n1, n2, n3⟩ := hn
  have pr : ∀ {A B z : V}, IsShared G A → IsShared G B → A ≠ B → z ∈ mates G A → G.Adj z B → Partner G z B :=
    fun {A B z} hA hB hAB hz h => partner_iff.2 ⟨h, fun ⟨t, ht, a, b⟩ => hAB (S.mate_unique hA hB hz
      (mem_mates.2 ⟨h.symm, t, ht, b, a⟩))⟩
  rcases ruleV G x S.emb S.unc X Y hne with h | ⟨z, q, h1, h2, h3, h4⟩
  · have h1 := touched_flat S.flat S.sq X
    have e : (touched G X).card + {t ∈ bases G | ∀ u ∈ t, ¬G.Adj X u}.card = (bases G).card := by
      rw [← card_not (bases G) (fun t => ∃ u ∈ t, G.Adj X u)]
      congr 2
      · ext t; simp [touched]
      · ext t; simp
    have b2 : numBases G X = 2 := S.num_shared hX
    have c2 := S.num_shared hY
    rw [S.eleven, h1, b2, hk] at e
    have sub : basesAt (bases G) Y ⊆ {t ∈ bases G | ∀ u ∈ t, ¬G.Adj X u} := fun t ht => by
      obtain ⟨ht, hYt⟩ := EndPrices.mem_basesAt.1 ht
      refine Finset.mem_filter.2 ⟨ht, fun u hu ha => ?_⟩
      by_cases e : u = Y
      · subst e
        exact n1 (partner_iff.2 ⟨ha, fun ⟨r, hr, a, b⟩ => hne (S.shared_eq hr a b hX hY)⟩)
      · have m : u ∈ mates G Y := mem_mates.2 ⟨tri_adj ht hYt hu (Ne.symm e), t, ht, hYt, hu⟩
        exact n2 u m (pr hY hX hne.symm m ha.symm)
    have c3 := Finset.card_sdiff_of_subset sub
    have le : ({t ∈ G.cliqueFinset 3 | ∀ u ∈ t, u ≠ X ∧ u ≠ Y ∧ ¬G.Adj X u}).card ≤
        ({t ∈ bases G | ∀ u ∈ t, ¬G.Adj X u} \ basesAt (bases G) Y).card := by
      refine Finset.card_le_card fun t ht => ?_
      obtain ⟨a, b⟩ := Finset.mem_filter.1 ht
      exact Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨a, fun u hu => (b u hu).2.2⟩, fun h =>
        (b Y (EndPrices.mem_basesAt.1 h).2).2.1 rfl⟩
    omega
  · have m : z ∈ mates G X := mem_mates.2 ⟨h1, _, base_of h1 h2 h3, by simp, by simp⟩
    have nz : Y ≠ z := fun e => S.mate_private hX m (e ▸ hY)
    exact n3 z m (pr hX hY hne m (S.full _ _ nz h4).symm)

/-- A wing at a right angle to a centre with `m + q = 4` has no other extra neighbour. -/
lemma wing_one {X Y z : V} (hY : IsShared G Y) (hX : IsShared G X) (hk : kk G X = 4) (hz : z ∈ mates G Y)
    (h : Partner G z X) : mm G z = 1 := by
  have a := (S.wing_of hY hz).2
  have b := S.pair h
  have q : 0 < qq G z := Finset.card_pos.2 ⟨X, Finset.mem_filter.2 ⟨mem_partners.2 h, hX⟩⟩
  have := S.qq_le' z
  unfold kk at b hk
  omega

/-- `heavy` counts centres with two extra neighbours, none a centre. -/
lemma heavy_le : heavy G ≤ ∑ v with IsShared G v, if mm G v = 2 ∧ qq G v = 0 then 2 else 0 := by
  unfold heavy
  have : (Finset.univ.filter (Str4 G)) ⊆ Finset.univ.filter (IsShared G) := fun v hv =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).2.1⟩
  refine (Finset.sum_le_sum fun u hu => ?_).trans (Finset.sum_le_sum_of_subset this)
  have hu := (Finset.mem_filter.1 hu).2
  split_ifs with h
  · exact (Finset.card_filter_le _ _).trans h.1.le
  · refine le_of_eq (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun v hv ⟨_, h4⟩ => h ⟨hu.2.1, ?_⟩))
    have p := mem_partners.1 hv
    have k := S.pair p
    have q : 0 < qq G v := Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨mem_partners.2 (partner_symm p), hu.1⟩⟩
    have := hu.2.1
    unfold kk at k; omega

lemma heavy_two : 2 * heavy G ≤ ∑ v with ¬IsShared G v, (mm G v - 2) := by
  have h : ∑ v with ¬IsShared G v ∧ 4 ≤ mm G v, {u ∈ partners G v | Str4 G u}.card = heavy G := by
    unfold heavy
    convert sum_ends (G := G) (fun v => ¬IsShared G v ∧ 4 ≤ mm G v) (Str4 G)
  rw [← h, Finset.mul_sum, ← Finset.filter_filter, Finset.sum_filter (fun v => 4 ≤ mm G v)]
  refine Finset.sum_le_sum fun v _ => ?_
  split_ifs with h4
  · by_cases e : {u ∈ partners G v | Str4 G u} = ∅
    · rw [e]; simp
    obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.2 e
    obtain ⟨p, hs⟩ := Finset.mem_filter.1 hu
    have k := S.pair (mem_partners.1 p)
    have : {u ∈ partners G v | Str4 G u}.card ≤ qq G v := Finset.card_le_card fun w hw =>
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2.1⟩
    have := hs.2.1
    unfold kk at k; omega
  · exact Nat.zero_le _

end Fam

/-! ### The numbers -/

section
variable (S : Fam 3 G x) {c : Fin 3 → V} {L : Fin 5 → Finset V} (N : Num G c L)
include S N

lemma mm_cent (i : Fin 3) : mm G (c i) = ∑ k, pt G (c i) (c k) + (∑ k, cn G (mates G (c k)) {c i} + ∑ t, cn G {c i} (L t)) := by
  rw [mm_split S N]
  congr 2
  · refine Finset.sum_congr rfl fun k _ => ?_
    unfold cn; exact Finset.sum_congr rfl fun u _ => by rw [Finset.sum_singleton, pt_symm]

lemma qq_cent (i : Fin 3) : qq G (c i) = ∑ k, pt G (c i) (c k) := by
  have : qq G (c i) = ∑ u with IsShared G u, pt G (c i) u := by
    unfold qq pt partners
    rw [← Finset.card_filter]
    congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [this, sum_cent S N]

omit S N in
lemma pt_self (v : V) : pt G v v = 0 := if_neg fun h => h.1.ne rfl

lemma extra_two : ∑ v ∈ mates G (c 0), mm G v + ∑ v ∈ mates G (c 1), mm G v + ∑ v ∈ mates G (c 2), mm G v +
    ∑ t, ∑ v ∈ L t, mm G v + ∑ v with ¬IsShared G v, (2 - mm G v) = 54 + ∑ v with ¬IsShared G v, (mm G v - 2) := by
  have h := sum_priv S N (fun v => mm G v)
  rw [Fin.sum_univ_three] at h
  rw [← h, ← Finset.sum_add_distrib]
  have c := S.card_private
  have : ∑ v with ¬IsShared G v, (mm G v + (2 - mm G v)) = ∑ v with ¬IsShared G v, (2 + (mm G v - 2)) :=
    Finset.sum_congr rfl fun v _ => by omega
  rw [this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]; omega

/-- **Forced deficiencies**: one for each pair of centres with `m + q = 4`. -/
lemma lack_pairs : (if kk G (c 0) = 4 ∧ kk G (c 1) = 4 then 1 else 0) + (if kk G (c 0) = 4 ∧ kk G (c 2) = 4 then 1 else 0) +
    (if kk G (c 1) = 4 ∧ kk G (c 2) = 4 then 1 else 0) ≤ lack G := by
  let lw : Fin 3 → Fin 3 → ℕ := fun i j => ∑ v ∈ mates G (c i), if mm G v = 1 then pt G v (c j) else 0
  have le : ∀ i, ∑ j, lw i j ≤ ∑ v ∈ mates G (c i), (2 - mm G v) := fun i => by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases h : mm G v = 1
    · simp only [if_pos h]
      have := mm_split S N v
      omega
    · simp only [if_neg h]; simp
  have pos : ∀ i j, i ≠ j → kk G (c i) = 4 → kk G (c j) = 4 → 1 ≤ lw i j + lw j i := fun i j hij hi hj => by
    have one : ∀ {i j z}, kk G (c j) = 4 → z ∈ mates G (c i) → Partner G z (c j) → 1 ≤ lw i j := fun {i j z} hj hz hp => by
      have := Finset.single_le_sum (f := fun v => if mm G v = 1 then pt G v (c j) else 0) (fun _ _ => Nat.zero_le _) hz
      simp only [if_pos (S.wing_one (N.cs i) (N.cs j) hj hz hp)] at this
      rwa [pt, if_pos hp] at this
    rcases S.four_touch (N.cs i) (N.cs j) (fun e => hij (N.ci e)) hi with h | ⟨z, hz, h⟩ | ⟨z, hz, h⟩
    · have := S.pair h; omega
    · exact (one hi hz h).trans (Nat.le_add_left _ _)
    · exact (one hj hz h).trans (Nat.le_add_right _ _)
  have tot : ∑ i, ∑ v ∈ mates G (c i), (2 - mm G v) ≤ lack G := by
    unfold lack; rw [sum_priv S N]; exact Nat.le_add_right _ _
  have l0 := le 0; have l1 := le 1; have l2 := le 2
  have p01 := pos 0 1 (by decide); have p02 := pos 0 2 (by decide); have p12 := pos 1 2 (by decide)
  simp only [Fin.sum_univ_three] at l0 l1 l2 tot
  split_ifs with h1 h2 h3 h3 h2 h3 h3
  all_goals first
    | (have := p01 h1.1 h1.2; have := p02 h2.1 h2.2; have := p12 h3.1 h3.2; omega)
    | (have := p01 h1.1 h1.2; have := p02 h2.1 h2.2; omega)
    | (have := p01 h1.1 h1.2; have := p12 h3.1 h3.2; omega)
    | (have := p02 h2.1 h2.2; have := p12 h3.1 h3.2; omega)
    | (have := p01 h1.1 h1.2; omega)
    | (have := p02 h2.1 h2.2; omega)
    | (have := p12 h3.1 h3.2; omega)
    | omega

/-- All gains together. -/
noncomputable def ZZ (G : SimpleGraph V) (g : V → V → ℝ) : ℝ := ∑ v with ¬IsShared G v, ∑ u ∈ partners G v, g v u

/-- **The count**: twice the sum of the allowances is at least twice the whole. -/
theorem count (H : Gains G x g Om) : 2 * (10:ℝ) ^ 7 + 117600 * ZZ G g + 258569 * lack G ≤ 54 * 258569 +
    52480 * ((2 * numExtra G : ℕ) - (mm G (c 0) + mm G (c 1) + mm G (c 2) : ℕ)) +
      (U2 (mm G (c 0)) (qq G (c 0)) + U2 (mm G (c 1)) (qq G (c 1)) + U2 (mm G (c 2)) (qq G (c 2)) : ℕ) +
        16333 * heavy G := by
  have t := Fam.total S noTr_treat (g := fun v => 58800 * ∑ u ∈ partners G v, g v u) fun v hv => H.cost v hv
  have e0 : ∑ v with ¬IsShared G v, chosenBy G noTr v = 0 := Finset.sum_eq_zero fun v _ => chosen0 v
  have e1 : ({v | ¬IsShared G v ∧ Treated noTr v} : Finset V).card = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun v _ h => h.2.elim fun _ k => k)
  have u := Fam.classes S (R := ℕ) U2
  rw [sum_cent S N, Fin.sum_univ_three] at u
  simp only [U2] at u
  norm_num at u
  have mt := sum_cent S N (mm G)
  rw [Fin.sum_univ_three] at mt
  rw [e0, e1, mt, ← Finset.mul_sum] at t
  have u' := congrArg (Nat.cast : ℕ → ℝ) u
  unfold ZZ
  simp only [U2]
  rw [u']
  push_cast at t ⊢
  linarith

lemma heavy_cent : heavy G ≤ (if mm G (c 0) = 2 ∧ qq G (c 0) = 0 then 2 else 0) + (if mm G (c 1) = 2 ∧ qq G (c 1) = 0 then 2 else 0) +
    (if mm G (c 2) = 2 ∧ qq G (c 2) = 0 then 2 else 0) := by
  have := S.heavy_le
  rwa [sum_cent S N, Fin.sum_univ_three] at this

end

/-! ### All gains as a sum over pairs of blocks -/

section
variable (S : Fam 3 G x) {c : Fin 3 → V} {L : Fin 5 → Finset V} (N : Num G c L)
include S N

lemma gs_all (f : V → V → ℝ) (A : Finset V) : ∑ v ∈ A, ∑ u ∈ partners G v, f v u =
    ∑ i, gs G f A {c i} + (∑ i, gs G f A (mates G (c i)) + ∑ t, gs G f A (L t)) := by
  have : ∀ v, ∑ u ∈ partners G v, f v u = ∑ u, if Partner G v u then f v u else 0 := fun v => by
    unfold partners; rw [Finset.sum_filter]
  simp only [this, sum_all S N, Finset.sum_add_distrib, gs, Finset.sum_singleton]
  rw [Finset.sum_comm, Finset.sum_comm (t := (Finset.univ : Finset (Fin 3))), Finset.sum_comm (t := (Finset.univ : Finset (Fin 5)))]

/-- Omitted ends in a set of private rays. -/
lemma oo_le (H : Gains G x g Om) (A : Finset V) : ∑ i, gs G (oo Om) A {c i} + (∑ i, gs G (oo Om) A (mates G (c i)) +
    ∑ t, gs G (oo Om) A (L t)) ≤ 2 * ((∑ v ∈ A, (mm G v - 2) : ℕ) : ℝ) := by
  rw [← gs_all S N, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have h := H.few v
  have : ∑ u ∈ partners G v, oo Om v u = ({u ∈ partners G v | Om v u}.card : ℝ) := by unfold oo; rw [Finset.sum_boole]
  rw [this]; exact_mod_cast h

/-- **All gains.** -/
theorem ZZ_ge (H : Gains G x g Om) : PP G g (c 0) (c 1) + PP G g (c 0) (c 2) + PP G g (c 1) (c 2) +
    ∑ i, ∑ t, pay G g (mates G (c i)) (L t) + ∑ i, ∑ t, pay G g {c i} (L t) +
      (pay G g (L 0) (L 1) + pay G g (L 0) (L 2) + pay G g (L 0) (L 3) + pay G g (L 0) (L 4) + pay G g (L 1) (L 2) +
        pay G g (L 1) (L 3) + pay G g (L 1) (L 4) + pay G g (L 2) (L 3) + pay G g (L 2) (L 4) + pay G g (L 3) (L 4)) ≤ ZZ G g := by
  unfold ZZ
  rw [sum_priv S N]
  simp only [gs_all S N]
  have z : ∀ i A, gs G g {c i} A = 0 := fun i A => by
    unfold gs; rw [Finset.sum_singleton]
    exact Finset.sum_eq_zero fun u _ => by rw [H.zero _ _ (N.cs i)]; split_ifs <;> rfl
  have n := gs_nonneg (G := G) H.nonneg
  have a := fun i => n (mates G (c i)) {c i}
  have b := fun i => n (mates G (c i)) (mates G (c i))
  have d := fun t => n (L t) (L t)
  have a0 := a 0; have a1 := a 1; have a2 := a 2
  have b0 := b 0; have b1 := b 1; have b2 := b 2
  have d0 := d 0; have d1 := d 1; have d2 := d 2; have d3 := d 3; have d4 := d 4
  unfold PP pay
  simp only [z, Fin.sum_univ_three, Fin.sum_univ_five]
  linarith

end

end ThreeBowTies
