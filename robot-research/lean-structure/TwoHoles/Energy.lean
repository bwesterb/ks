import TwoHoles.Trees
import HighMultiplicity.Joint
import HighMultiplicity.Table

/-!
# The two averages of 046f and 046g for a system with all its bases, in whole numbers

`energy_one`, `energy_two`: (1) and (2) of 046f with the savings (`71000` for a private ray with one extra neighbour), from the proofs in the library
`HighMultiplicity`; the prices are `prN`, twice the prices of 046f with `F(r,k)` bounded by three tangents.  `rings_none`: without a pentagon an odd cycle of
bases needs seven shared rays and seven bases with two of them.
-/

open Classical TriangleRules OddHoles
open HighMultiplicity (occ candCost hN jj)
open ReflectedRepairs (priv surplus pOne RayCritical)
open NoFourfold (Covered Shared through)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace TwoHoles
variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E}

lemma covered_iff {G : SimpleGraph V} {v : V} : (∃ t ∈ bases G, v ∈ t) ↔ 1 ≤ r G v := by
  unfold r mult
  rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
  constructor
  · rintro ⟨t, h1, h2⟩; exact ⟨t, Finset.mem_filter.2 ⟨h1, h2⟩⟩
  · rintro ⟨t, ht⟩; rw [Finset.mem_filter] at ht; exact ⟨t, ht⟩

lemma thr_eq {G : SimpleGraph V} (v : V) : (NoFourfold.through (bases G) v) = {t ∈ bases G | v ∈ t} := rfl

lemma qq_shared {G : SimpleGraph V} (u : V) : NoFourfold.Shared (bases G) u ↔ 2 ≤ r G u := FlatBudget.shared_iff

/-- Ray criticality gives an extra neighbour at a ray in two bases with one shared mate (046f, checked in `HighMultiplicity`). -/
lemma active_of {G : SimpleGraph V} (h4 : NoFourCycle G) (hG : GraphUncolourable G (bases G)) (hc : ReflectedRepairs.RayCritical G (bases G)) :
    ∀ v, r G v = 2 → zz G v = 1 → 1 ≤ ex G v := by
  intro v h2 h1
  have h := (HighMultiplicity.active (fun t ht => mem_bases.1 ht) hG hc).2 v h2 (by
    rw [← h1, zz_eq h4]
    unfold HighMultiplicity.zz
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold ReflectedRepairs.cm qe
    congr 1; ext u
    simp only [FlatBudget.sharedIn, Finset.mem_erase, Finset.mem_filter, qq_shared]; tauto)
  refine h.trans (Finset.card_le_card fun u hu => ?_)
  have hu := (Finset.mem_filter.1 hu).2
  have a := hu.1
  refine mem_extra.2 ⟨a.1, ?_⟩
  by_contra hn
  obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.2 hn
  rw [mem_cn] at hw
  exact a.2 _ (base_of a.1 hw.1.symm hw.2.symm) (by simp) (by simp)

/-- The number of bases through `v` with exactly two shared rays. -/
noncomputable def c2 (G : SimpleGraph V) (v : V) : ℕ := {t ∈ bases G | v ∈ t ∧ qq G t = 2}.card

lemma qq_sharedIn (t : Finset V) : (FlatBudget.sharedIn (bases G) t).card = qq G t := by
  unfold FlatBudget.sharedIn qq; congr 1; ext u; simp only [Finset.mem_filter, qq_shared]

lemma occ_two (v : V) : occ (bases G) 2 v = c2 G v := by
  unfold occ c2; congr 1; ext t; rw [Finset.mem_filter, FlatBudget.mem_through, Finset.mem_filter, qq_sharedIn]; tauto
lemma occ_three (v : V) : occ (bases G) 3 v = cc G v := by
  unfold occ cc; congr 1; ext t; rw [Finset.mem_filter, FlatBudget.mem_through, Finset.mem_filter, qq_sharedIn]; tauto

lemma mult_r (v : V) : HighMultiplicity.mult (bases G) v = r G v := rfl

lemma ex_same (cov : ∀ v, 1 ≤ r G v) (v : V) : ReflectedRepairs.ex G (bases G) v = ex G v := by
  unfold ReflectedRepairs.ex ex; congr 1; ext u
  rw [Finset.mem_filter, mem_extra]
  have cv : ∀ v, Covered (bases G) v := fun v => covered_iff.2 (cov v)
  constructor
  · rintro ⟨-, a, -⟩
    refine ⟨a.1, ?_⟩
    by_contra hn
    obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.2 hn
    rw [mem_cn] at hw
    exact a.2 _ (base_of a.1 hw.1.symm hw.2.symm) (by simp) (by simp)
  · rintro ⟨a, h⟩
    refine ⟨Finset.mem_univ _, ⟨a, fun t ht hv hu => ?_⟩, cv v, cv u⟩
    obtain ⟨w, hw, -⟩ := third_of ht hv hu a.ne
    rw [h] at hw; simp at hw

lemma mem_priv' {v : V} : v ∈ priv (bases G) ↔ r G v = 1 := ReflectedRepairs.mem_priv

lemma zz_val (h4 : NoFourCycle G) {v : V} (hv : 2 ≤ r G v) : zz G v = c2 G v + 2 * cc G v ∧ c2 G v + cc G v ≤ r G v := by
  have h := HighMultiplicity.zz_eq (T := bases G) (fun t ht => mem_bases.1 ht) (qq_shared v |>.2 hv)
  rw [occ_two, occ_three] at h
  refine ⟨?_, h.2⟩
  rw [← h.1, zz_eq h4]
  unfold HighMultiplicity.zz
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold ReflectedRepairs.cm qe
  congr 1; ext u
  simp only [FlatBudget.sharedIn, Finset.mem_erase, Finset.mem_filter, qq_shared]; tauto

/-- **Twice the price** of a shared ray: `r` bases, `b` of them with two and `c` with three shared rays, `m` extra neighbours. -/
def prN (r b c m : ℕ) : ℕ := if r = 2 then 2 * ReflectedRepairs.uplus (jj b c) (b + 2 * c - jj b c) m else hN r (b + 2 * c) (jj b c) m + 71000 * b

/-- The candidate cost. -/
def cdN (r b c m : ℕ) : ℕ := 446582 * m + (if r = 2 then 122963 else 446582) * (b + 2 * c)

/-- The extra neighbours of the private rays, counted at the private rays. -/
noncomputable def dd (G : SimpleGraph V) : ℕ := ∑ v with r G v = 1, ex G v
/-- The number of private rays. -/
noncomputable def np (G : SimpleGraph V) : ℕ := ({v | r G v = 1} : Finset V).card
/-- The number of private rays with exactly one extra neighbour. -/
noncomputable def jo (G : SimpleGraph V) : ℕ := ({v | r G v = 1 ∧ ex G v = 1} : Finset V).card

section Rays
variable (h : IsKS x) (hc : RayCritical (orthGraph x) (bases (orthGraph x))) (cov : ∀ v, 1 ≤ r (orthGraph x) v)
include h hc cov

lemma priv_pos {v : V} (hv : r (orthGraph x) v = 1) : 1 ≤ ex (orthGraph x) v := by
  rw [← ex_same cov]
  exact ReflectedRepairs.private_pos (unc h) hc (ReflectedRepairs.mem_priv.1 (mem_priv'.2 hv))

/-- `∑ (m - 2)₊ + 2 p = d + j`. -/
lemma surplus_eq : surplus (orthGraph x) (bases (orthGraph x)) + 2 * np (orthGraph x) = dd (orthGraph x) + jo (orthGraph x) := by
  have e : priv (bases (orthGraph x)) = ({v | r (orthGraph x) v = 1} : Finset V) := by ext v; simp [mem_priv']
  unfold surplus np dd jo
  rw [e, mul_comm, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib, ← Finset.filter_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v hv => ?_
  have := priv_pos h hc cov (Finset.mem_filter.1 hv).2
  rw [ex_same cov]
  split_ifs <;> omega

lemma one_eq : pOne (orthGraph x) (bases (orthGraph x)) = jo (orthGraph x) := by
  unfold pOne jo; congr 1; ext v
  rw [Finset.mem_filter, mem_priv', ex_same cov]; simp

lemma dd_eq : ∑ v ∈ priv (bases (orthGraph x)), (ReflectedRepairs.ex (orthGraph x) (bases (orthGraph x)) v : ℝ) = dd (orthGraph x) := by
  have e : priv (bases (orthGraph x)) = ({v | r (orthGraph x) v = 1} : Finset V) := by ext v; simp [mem_priv']
  unfold dd; rw [e]; push_cast; exact Finset.sum_congr rfl fun v _ => by rw [ex_same cov]

/-- What a shared ray pays, with its share of the savings. -/
lemma pays (v : V) (hv : Shared (bases (orthGraph x)) v) :
    ReflectedRepairs.mass (ReflectedRepairs.Star (orthGraph x) (bases (orthGraph x)) x v) +
      ∑ s ∈ through (bases (orthGraph x)) v, ReflectedRepairs.need (orthGraph x) (bases (orthGraph x)) x s / 2 ≤
      (prN (r (orthGraph x) v) (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v) : ℝ) / 2 := by
  have hx := embedding h
  have hT : ∀ t ∈ bases (orthGraph x), (orthGraph x).IsNClique 3 t := fun t ht => mem_bases.1 ht
  have hL := FlatBudget.linear_of_embedding hx hT
  have hP := FlatBudget.pos_of hx
  have ty := HighMultiplicity.type_of hT hv
  rw [occ_two, occ_three] at ty
  refine HighMultiplicity.shared_pay hP hT hL (fun h => ?_) fun h => ?_
  · have h1 := HighMultiplicity.lo_high HighMultiplicity.cN_bound hP hT hL hv
    rw [HighMultiplicity.high_cN, ty.1, ty.2, ex_same cov, mult_r] at h1
    rw [mult_r] at h
    unfold prN; rw [if_neg h, occ_two]; push_cast; linarith
  · rw [mult_r] at h
    unfold prN; rw [if_pos h, ty.1, ty.2, ex_same cov]; push_cast; linarith

/-- **(1) of 046f**, twice. -/
theorem energy_one : 2 * 10 ^ 7 + 258568 * (dd (orthGraph x) + jo (orthGraph x)) + 142000 * jo (orthGraph x) ≤ 311048 * dd (orthGraph x) +
    517136 * np (orthGraph x) + ∑ v ∈ sh (orthGraph x), prN (r (orthGraph x) v) (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v) := by
  have hx := embedding h
  have hT : ∀ t ∈ bases (orthGraph x), (orthGraph x).IsNClique 3 t := fun t ht => mem_bases.1 ht
  have k := HighMultiplicity.paid_sum (FlatBudget.pos_of hx) hT (FlatBudget.linear_of_embedding hx hT) (unc h) (pays h hc cov)
  rw [ReflectedRepairs.sum_pay, HighMultiplicity.sum_vv, one_eq h hc cov, dd_eq h hc cov, ← Finset.sum_div] at k
  have s : ((surplus (orthGraph x) (bases (orthGraph x)) : ℕ) : ℝ) + 2 * np (orthGraph x) = dd (orthGraph x) + jo (orthGraph x) := by
    exact_mod_cast surplus_eq h hc cov
  have e : (Finset.univ.filter (Shared (bases (orthGraph x)))) = sh (orthGraph x) := by ext v; simp [sh, qq_shared]
  rw [e] at k
  have : ((2 * 10 ^ 7 + 258568 * (dd (orthGraph x) + jo (orthGraph x)) + 142000 * jo (orthGraph x) : ℕ) : ℝ) ≤ ((311048 * dd (orthGraph x) +
    517136 * np (orthGraph x) + ∑ v ∈ sh (orthGraph x), prN (r (orthGraph x) v) (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v) : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast this

/-- **(2) of 046f**, twice, if there is no odd cycle of bases. -/
theorem energy_two (hR : OddCycles.oddRings (bases (orthGraph x)) = ∅) :
    50 * 10 ^ 7 + 127000 * (dd (orthGraph x) + jo (orthGraph x)) + 2414000 * jo (orthGraph x) ≤ 7272500 * dd (orthGraph x) +
    254000 * np (orthGraph x) + ∑ v ∈ sh (orthGraph x), (17 * prN (r (orthGraph x) v) (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v) +
      16 * cdN (r (orthGraph x) v) (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v)) := by
  have hx := embedding h
  have hT : ∀ t ∈ bases (orthGraph x), (orthGraph x).IsNClique 3 t := fun t ht => mem_bases.1 ht
  have k := HighMultiplicity.joint_total hx hT (unc h) (pt := fun _ s => ReflectedRepairs.need (orthGraph x) (bases (orthGraph x)) x s / 2)
    (fun t ht => ReflectedRepairs.need_two hT ht) (pays h hc cov)
  rw [one_eq h hc cov, dd_eq h hc cov, hR, Finset.card_empty] at k
  have s : ((surplus (orthGraph x) (bases (orthGraph x)) : ℕ) : ℝ) + 2 * np (orthGraph x) = dd (orthGraph x) + jo (orthGraph x) := by
    exact_mod_cast surplus_eq h hc cov
  have e : (Finset.univ.filter (Shared (bases (orthGraph x)))) = sh (orthGraph x) := by ext v; simp [sh, qq_shared]
  rw [e] at k
  have c : ∑ v ∈ sh (orthGraph x), (17 * ((prN (r (orthGraph x) v) (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v) : ℝ) / 2) +
      8 * candCost (HighMultiplicity.mult (bases (orthGraph x)) v) (HighMultiplicity.zz (bases (orthGraph x)) v)
        (ReflectedRepairs.ex (orthGraph x) (bases (orthGraph x)) v)) =
      ((∑ v ∈ sh (orthGraph x), (17 * prN (r (orthGraph x) v) (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v) +
      16 * cdN (r (orthGraph x) v) (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v)) : ℕ) : ℝ) / 2 := by
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v hv => ?_
    have ty := HighMultiplicity.type_of hT ((qq_shared v).2 (Finset.mem_filter.1 hv).2)
    rw [occ_two, occ_three] at ty
    rw [ty.1, ex_same cov, mult_r]
    unfold candCost cdN; push_cast; split_ifs <;> ring
  rw [c] at k
  have : ((50 * 10 ^ 7 + 127000 * (dd (orthGraph x) + jo (orthGraph x)) + 2414000 * jo (orthGraph x) : ℕ) : ℝ) ≤ ((7272500 * dd (orthGraph x) +
    254000 * np (orthGraph x) + ∑ v ∈ sh (orthGraph x), (17 * prN (r (orthGraph x) v) (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v) +
      16 * cdN (r (orthGraph x) v) (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v)) : ℕ) : ℝ) := by
    push_cast at k ⊢; linarith
  exact_mod_cast this

end Rays

/-! ### Odd cycles of bases -/

/-- Without a pentagon the odd cycles of bases have length at least seven: seven shared rays, and seven bases with two or three of them. -/
lemma rings_none (h4 : NoFourCycle G) (nr : ∀ c, ¬Ring G c) (hs : (sh G).card ≤ 6 ∨ numQ G 2 + numQ G 3 ≤ 6) : OddCycles.oddRings (bases G) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro R hR
  obtain ⟨-, k, B, v, hB, -⟩ := Finset.mem_filter.1 hR
  have k1 := hB.one_lt
  have : NeZero k := ⟨by omega⟩
  have : Fact (1 < k) := ⟨k1⟩
  have one_ne : ∀ i : ZMod k, i ≠ i + 1 := fun i e => one_ne_zero (α := ZMod k) (by simpa using e.symm)
  have adj : ∀ i, G.Adj (v i) (v (i + 1)) := fun i => adj_of (hB.mem i) (hB.left i) (hB.right i) (hB.rays_inj.ne (one_ne i))
  have k7 : 7 ≤ k := by
    by_contra hk
    have ho := hB.odd
    have : k = 3 ∨ k = 5 := by obtain ⟨m, rfl⟩ := ho; omega
    rcases this with rfl | rfl
    · have a0 := adj 0; have a1 := adj 1; have a2 := adj 2
      have t : ({v 0, v 1, v 2} : Finset V) ∈ bases G := base_of a0 (a2.symm : G.Adj (v 0) (v 2)) a1
      have e0 := base_unique h4 (hB.mem 0) t a0.ne (hB.left 0) (hB.right 0) (by simp) (by simp)
      have e1 := base_unique h4 (hB.mem 1) t a1.ne (hB.left 1) (hB.right 1) (by simp) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      exact one_ne 0 (hB.bases_inj (e0.trans e1.symm))
    · exact nr v ⟨hB.rays_inj, adj⟩
  have shv : ∀ i, 2 ≤ r G (v i) := fun i => by
    have h1 : v i ∈ B (i - 1) := by have := hB.right (i - 1); rwa [sub_add_cancel] at this
    have h2 : B (i - 1) ≠ B i := hB.bases_inj.ne fun e => one_ne (i - 1) (by rw [sub_add_cancel]; exact e)
    have : ({B (i - 1), B i} : Finset (Finset V)) ⊆ {t ∈ bases G | v i ∈ t} := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      exacts [Finset.mem_filter.2 ⟨hB.mem _, h1⟩, Finset.mem_filter.2 ⟨hB.mem _, hB.left i⟩]
    have := Finset.card_le_card this
    rwa [Finset.card_pair h2] at this
  rcases hs with hs | hs
  · have : (Finset.univ.image v).card ≤ (sh G).card := Finset.card_le_card fun u hu => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, shv i⟩
    rw [Finset.card_image_of_injective _ hB.rays_inj, Finset.card_univ, ZMod.card] at this
    omega
  · have : (Finset.univ.image B).card ≤ ({t ∈ bases G | qq G t = 2} ∪ {t ∈ bases G | qq G t = 3} : Finset (Finset V)).card := Finset.card_le_card fun t ht => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
      have h2 : 2 ≤ qq G (B i) := by
        have : ({v i, v (i + 1)} : Finset V) ⊆ (B i).filter fun u => 2 ≤ r G u := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          exacts [Finset.mem_filter.2 ⟨hB.left i, shv _⟩, Finset.mem_filter.2 ⟨hB.right i, shv _⟩]
        have := Finset.card_le_card this
        rwa [Finset.card_pair (hB.rays_inj.ne (one_ne i))] at this
      have h3 : qq G (B i) ≤ 3 := (Finset.card_filter_le _ _).trans (mem_bases.1 (hB.mem i)).card_eq.le
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases (by omega : qq G (B i) = 2 ∨ qq G (B i) = 3) with e | e
      exacts [.inl ⟨hB.mem i, e⟩, .inr ⟨hB.mem i, e⟩]
    rw [Finset.card_image_of_injective _ hB.bases_inj, Finset.card_univ, ZMod.card] at this
    have := this.trans (Finset.card_union_le _ _)
    unfold numQ at hs; omega

/-! ### Ray criticality at a shared ray without shared mates -/

/-- A ray without shared mates has an extra neighbour in a ray-critical system (046f; also for more than two bases). -/
lemma zero_pos (h4 : NoFourCycle G) (hG : GraphUncolourable G (bases G)) (hc : RayCritical G (bases G)) (cov : ∀ v, 1 ≤ r G v) {v : V} (z : zz G v = 0) :
    1 ≤ ex G v := by
  by_contra h0
  have e0 : extra G v = ∅ := Finset.card_eq_zero.1 (by unfold ex at h0; omega)
  obtain ⟨c, c1, c2⟩ := hc v (covered_iff.2 (cov v))
  obtain ⟨t, ht, hm⟩ := hG {a | a = v ∨ (a ∈ c ∧ a ≠ v ∧ ¬G.Adj v a)} (by
    rintro a (rfl | ⟨a1, a2, a3⟩) b (rfl | ⟨b1, b2, b3⟩) hab
    exacts [G.loopless.irrefl _ hab, b3 hab, a3 hab.symm, c1 a a1 b b1 a2 b2 hab])
  have vt : v ∉ t := fun h => hm v h (.inl rfl)
  obtain ⟨a, at', ac⟩ := c2 t ht vt
  by_cases hva : G.Adj v a
  · have hmate : a ∈ mates G v := mem_mates.2 ⟨hva, by
      rw [Finset.nonempty_iff_ne_empty]; intro h
      have : a ∈ extra G v := mem_extra.2 ⟨hva, h⟩
      rw [e0] at this; simp at this⟩
    have pa : ¬2 ≤ r G a := fun h => by
      have : a ∈ ({u ∈ mates G v | 2 ≤ r G u} : Finset V) := Finset.mem_filter.2 ⟨hmate, h⟩
      rw [Finset.card_eq_zero.1 z] at this; simp at this
    obtain ⟨w, hw⟩ := (mem_mates.1 hmate).2
    rw [mem_cn] at hw
    have hb := base_of hva hw.1.symm hw.2.symm
    refine pa ?_
    have : ({t, {v, a, w}} : Finset (Finset V)) ⊆ {t ∈ bases G | a ∈ t} := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      exacts [Finset.mem_filter.2 ⟨ht, at'⟩, Finset.mem_filter.2 ⟨hb, by simp⟩]
    have := Finset.card_le_card this
    rwa [Finset.card_pair (fun e => vt (by rw [e]; simp))] at this
  · exact hm a at' (.inr ⟨ac, fun e => vt (e ▸ at'), hva⟩)

end TwoHoles
