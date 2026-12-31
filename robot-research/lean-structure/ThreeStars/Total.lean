import ThreeStars.Stars
import ThreeStars.Costs
import ThreeStars.Pairs

/-!
# Section 4 of 056q: the inequality (3), the bound (4), and the contradiction
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace ThreeStars

open TurnsHarmonic hiding cost cost_private cost_centre CentreBound PrivateBound capC capP CentreTable PrivateTable
  LocalEstimates total_raw bound capP_le total_count contacts_at untouched_eq matching_of blocker_eligible
open MarkedComparisons hiding cost_private cost_centre CentreBound CentreTable total_raw exists_marks wt
  wt_pos cnum_eq
open Turns hiding mates
open SharedWinner (basesAt Shared)
open WeightedWinners EndPrices
open EndpointCaps (Sh mem_Sh)
open ThreeLoose (numExtra)

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

theorem mate_adj {v u : V} (h : u ∈ mates 𝔾 v) : (𝔾).Adj v u := (Finset.mem_filter.1 h).2.1

/-- The kinds of the extra neighbours: every centre is compared with the factor 1.05. -/
noncomputable def kind (x : V → E) (u : V) : Nbr := if IsShared (orthGraph x) u then .low else .priv

theorem kind_eq {u : V} : kind x u = .priv ↔ ¬IsShared 𝔾 u := by unfold kind; split_ifs with h <;> simp [h]

theorem cnum_kind {v : V} {m : ℕ} (g : Fin m ≃ {u // u ∈ partners 𝔾 v}) : cnum (fun i => kind x (g i).1) = qq 𝔾 v := by
  unfold cnum qq
  refine Finset.card_bij (fun i _ => (g i).1) ?_ ?_ ?_
  · intro i hi
    refine Finset.mem_filter.2 ⟨(g i).2, ?_⟩
    by_contra hn
    exact (Finset.mem_filter.1 hi).2 (kind_eq.2 hn)
  · intro i _ j _ h; exact g.injective (Subtype.ext h)
  · intro u hu
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    exact ⟨g.symm ⟨u, h1⟩, by simpa [kind_eq] using h2, by simp⟩

/-- The comparison weights: 1.05 for a centre against a private ray, otherwise as in 042c. -/
noncomputable def wt (x : V → E) (Q : V → V → Bool) (v u : V) : ℝ :=
  if IsShared (orthGraph x) v then (if IsShared (orthGraph x) u then 1 else 21 / 20)
  else if Q v u = true ∧ Q u v = false then 39 / 40 else 1

theorem wt_pos (Q : V → V → Bool) (v u : V) : 0 < wt x Q v u := by unfold wt; split_ifs <;> norm_num

/-- The cap for a private ray: that of 042c, 7875 for each centre among the extra neighbours, and `2 (20644 + 5700)` if `m = 5`. -/
noncomputable def capQ (m q : ℕ) : ℝ := capP m q + 7875 * q + if m = 5 then 52688 else 0

/-- The cap for a centre. -/
noncomputable def capM (c₂ c₃ : ℝ) (m : ℕ) : ℝ := if m = 2 then c₂ else c₃

namespace Stars
variable (S : Stars x)
include S

/-- **The marks**: `Q v u`, the private ray `v` marks the comparison with the private ray `u`. -/
theorem exists_marks (H : PrivateTable) : ∃ Q : V → V → Bool,
    (∀ v u, Q v u = true → ¬IsShared 𝔾 v ∧ ¬IsShared 𝔾 u ∧ Partner 𝔾 v u ∧ 3 ≤ mm 𝔾 v + qq 𝔾 v) ∧
    ∀ v, ¬IsShared 𝔾 v → ∀ (R : V → Bool) (ω r : V → V → ℝ),
      (∀ u, Partner 𝔾 v u → R u = true → ¬IsShared 𝔾 u ∧ 3 ≤ mm 𝔾 u + qq 𝔾 u) →
      (∀ a b, 0 < ω a b) → (∀ u, Partner 𝔾 v u → ω u v / ω v u = lratio (kind x u) (Q v u) (R u)) →
      (∀ u, Partner 𝔾 v u → r v u = lres (kind x u) (Q v u) (R u)) →
      ∃ M, GoodM x v M ∧ cost x ω r v M + ∑ u ∈ partners 𝔾 v, lmove (mm 𝔾 v) (kind x u) (Q v u) (R u) ≤
        capQ (mm 𝔾 v) (qq 𝔾 v) := by
  have one : ∀ v, ∃ Q : V → Bool, (∀ u, Q u = true → ¬IsShared 𝔾 v ∧ ¬IsShared 𝔾 u ∧ Partner 𝔾 v u ∧
      3 ≤ mm 𝔾 v + qq 𝔾 v) ∧ (¬IsShared 𝔾 v → ∀ (R : V → Bool) (ω r : V → V → ℝ),
      (∀ u, Partner 𝔾 v u → R u = true → ¬IsShared 𝔾 u ∧ 3 ≤ mm 𝔾 u + qq 𝔾 u) →
      (∀ a b, 0 < ω a b) → (∀ u, Partner 𝔾 v u → ω u v / ω v u = lratio (kind x u) (Q u) (R u)) →
      (∀ u, Partner 𝔾 v u → r v u = lres (kind x u) (Q u) (R u)) →
      ∃ M, GoodM x v M ∧ cost x ω r v M + ∑ u ∈ partners 𝔾 v, lmove (mm 𝔾 v) (kind x u) (Q u) (R u) ≤
        capQ (mm 𝔾 v) (qq 𝔾 v)) := by
    intro v
    by_cases hv : IsShared 𝔾 v
    · exact ⟨fun _ => false, by simp, fun h => absurd hv h⟩
    obtain ⟨g⟩ := TurnsHarmonic.listing (x := x) v
    have hr := S.range hv
    have h := H (mm 𝔾 v) (fun i => kind x (g i).1) (by rw [cnum_kind]; omega) (fun i hi => by
      simp only [kind] at hi; split_ifs at hi)
    obtain ⟨Q, h1, h2⟩ := cost_private S.rays S.covered (S.priv_iff.1 hv) g (kind x) (fun u _ => by
      unfold kind; split_ifs with hs
      · rw [S.shared_iff.1 hs]; norm_num [lmult]
      · rw [S.priv_iff.1 hs]; norm_num [lmult]) h
    rw [cnum_kind] at h1 h2
    refine ⟨Q, fun u hu => ?_, fun _ R ω r hR hω hr' hs => ?_⟩
    · obtain ⟨a, b, c⟩ := h1 u hu; exact ⟨hv, kind_eq.1 b, a, c⟩
    · obtain ⟨M, a1, a2⟩ := h2 R ω r (fun u hu hRu => kind_eq.2 (hR u hu hRu).1) hω hr' hs
      refine ⟨M, a1, a2.trans ?_⟩
      have e : ∑ u ∈ partners 𝔾 v, ((numBases 𝔾 u : ℝ) - lmult (kind x u)) = qq 𝔾 v := by
        unfold qq
        rw [Finset.card_filter]; push_cast
        refine Finset.sum_congr rfl fun u _ => ?_
        unfold kind; split_ifs with hs
        · rw [S.shared_iff.1 hs]; norm_num [lmult]
        · rw [S.priv_iff.1 hs]; norm_num [lmult]
      rw [e]
      unfold capQ
      rcases hr with ⟨b1, b2⟩ | ⟨b1, b2, -, -, b5⟩
      · rw [if_pos b1]; have : (0 : ℝ) ≤ if mm 𝔾 v = 5 then 52688 else 0 := by positivity
        linarith
      · rw [if_neg (by omega), if_pos b1]
        have : ((partners 𝔾 v).filter fun u => R u = true).card ≤ 2 :=
          (Finset.card_le_card fun u hu => by
            obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hu
            exact Finset.mem_filter.2 ⟨c1, (hR u (mem_par.1 c1) c2).2⟩).trans b5
        have : (((partners 𝔾 v).filter fun u => R u = true).card : ℝ) ≤ 2 := by exact_mod_cast this
        linarith
  choose Q h1 h2 using one
  exact ⟨Q, h1, h2⟩

/-- **(3) with the tables**: `10⁷ ≤ 15850 U + 94500 + ∑ Ĉ`. -/
theorem total_raw {c₂ c₃ : ℝ} (H : PrivateTable) (h2 : CentreBound 2 c₂) (h3 : CentreBound 3 c₃) :
    10 ^ 7 ≤ ∑ v ∈ Sh 𝔾, capM c₂ c₃ (mm 𝔾 v) + ∑ v with ¬IsShared 𝔾 v, capQ (mm 𝔾 v) (qq 𝔾 v)
      + 15850 * (untouched x (bases 𝔾) : ℝ) + 94500 := by
  obtain ⟨Q, hQ, hpriv⟩ := S.exists_marks H
  have qf : ∀ v u, IsShared 𝔾 v ∨ IsShared 𝔾 u → Q v u = false := by
    intro v u h
    by_contra hn
    obtain ⟨h1, h2, -⟩ := hQ v u (by simpa using hn)
    exact h.elim h1 h2
  let f : V → V → ℝ := fun v u =>
    if Q v u = true ∧ Q u v = false then 20644 else if Q v u = false ∧ Q u v = true then -20644 else 0
  -- every ray
  have key : ∀ v, ∃ M, GoodM x v M ∧ cost x (wt x Q) (rs Q) v M ≤
      if IsShared 𝔾 v then capM c₂ c₃ (mm 𝔾 v) - 43400 * mm 𝔾 v
      else capQ (mm 𝔾 v) (qq 𝔾 v) + 43400 * qq 𝔾 v + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then 0 else f v u) := by
    intro v
    split_ifs with hv
    · obtain ⟨g⟩ := TurnsHarmonic.listing (x := x) v
      have pr : ∀ u, (𝔾).Adj v u → ¬IsShared 𝔾 u := fun u h hu => S.apart' hv hu h
      obtain ⟨a, b, c, φ, θ, hF, h⟩ := centre_angles S.rays S.covered (S.shared_iff.1 hv)
        (fun u hu => S.priv_iff.1 (pr u (mate_adj hu))) g
      have B : CentreBound (mm 𝔾 v) (capM c₂ c₃ (mm 𝔾 v)) := by
        have := S.centre_ge hv; have := S.centre_le3 hv
        rcases (by omega : mm 𝔾 v = 2 ∨ mm 𝔾 v = 3) with e | e
        · rw [e, capM, if_pos rfl]; exact h2
        · rw [e, capM, if_neg (by norm_num)]; exact h3
      obtain ⟨M, hM, hle⟩ := B a b c hF φ θ
      obtain ⟨M', m1, m2⟩ := h (wt x Q) (rs Q) (wt_pos Q) (fun u => by simp [rs, qf v u (Or.inl hv)]) M hM
      refine ⟨M', m1, m2.trans ?_⟩
      have pg : ∀ i, ¬IsShared 𝔾 (g i).1 := fun i => pr _ (mem_par.1 (g i).2).1
      have e1 : (fun i => wt x Q (g i).1 v / wt x Q v (g i).1) = fun _ => 1 / (21 / 20) := by
        funext i; simp [wt, pg i, hv, qf (g i).1 v (Or.inr hv)]
      rw [e1]
      simp only [S.priv_iff.1 (pg _), Nat.cast_one, mul_one]
      unfold centreCost at hle
      simp only [add_assoc] at hle
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
      simp only [add_assoc]
      linarith
    · have hr : ∀ u, Partner 𝔾 v u → wt x Q u v / wt x Q v u = lratio (kind x u) (Q v u) (Q u v) := by
        intro u hu
        by_cases hs : IsShared 𝔾 u
        · simp [wt, hs, hv, kind, lratio, qf v u (Or.inr hs)]
        · rw [kind_eq.2 hs]
          rcases h1 : Q v u <;> rcases h2 : Q u v <;> norm_num [wt, hs, hv, h1, h2, lratio]
      have hs : ∀ u, Partner 𝔾 v u → rs Q v u = lres (kind x u) (Q v u) (Q u v) := by
        intro u hu
        by_cases hs : IsShared 𝔾 u
        · simp [rs, hs, kind, lres, qf v u (Or.inr hs)]
        · rw [kind_eq.2 hs]
          rcases h1 : Q v u <;> rcases h2 : Q u v <;> simp [rs, h1, h2, lres]
      obtain ⟨M, h1, h2⟩ := hpriv v hv (fun u => Q u v) (wt x Q) (rs Q)
        (fun u _ hq => ⟨(hQ u v hq).1, (hQ u v hq).2.2.2⟩) (wt_pos Q) hr hs
      refine ⟨M, h1, ?_⟩
      have h5 : ∑ u ∈ partners 𝔾 v, -lmove (mm 𝔾 v) (kind x u) (Q v u) (Q u v) =
          43400 * qq 𝔾 v + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then 0 else f v u) := by
        have : (qq 𝔾 v : ℝ) = ∑ u ∈ partners 𝔾 v, if IsShared 𝔾 u then 1 else 0 := by
          unfold qq; rw [Finset.card_filter]; push_cast; rfl
        rw [this, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hs : IsShared 𝔾 u
        · simp [kind, hs, lmove]
        · rw [kind_eq.2 hs]
          rcases h1 : Q v u <;> rcases h2 : Q u v <;> simp [f, h1, h2, hs, lmove]
      rw [Finset.sum_neg_distrib] at h5
      linarith
  choose M hM hle using key
  have h1 := shares_ge_one_b (G := 𝔾) (T := bases 𝔾) (wt_pos (x := x) Q)
    ⟨S.ks.ne_zero, fun _ _ h => h.2⟩ S.ks.uncol fun t ht => mem_bases.1 ht
  have h2 := reserve_scaled (K := 18000) (by norm_num) bound_042c (by norm_num) S.rays bases_ok (Nb x) (fun v y => by
    rw [mem_Nb, mem_Nb]; exact ⟨Blocks.symm, Blocks.symm⟩) (rs Q)
    (fun v y => by unfold rs; exact if_congr and_comm rfl rfl) M (fun v => (hM v).1) (fun v => (hM v).2)
  have h3 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hle v
  rw [S.card_bases] at h2
  have e : ∑ v, cost x (wt x Q) (rs Q) v (M v) =
      10 ^ 7 * ∑ v, PatternRule.dir.real (BeatB 𝔾 (bases 𝔾) x (wt x Q) v)
      - ∑ v, (∑ p ∈ M v, max 0 (18000 * rw' x p.1 p.2 - rs Q v p.1 - rs Q v p.2)
        - ∑ y ∈ Nb x v, max 0 (18000 * pD x (bases 𝔾) v y - rs Q v y)
        - 18000 * (1 / 6) * (con x (bases 𝔾) v + sh x (bases 𝔾) v)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold cost; ring
  have h4 : ∑ v, (if IsShared 𝔾 v then capM c₂ c₃ (mm 𝔾 v) - 43400 * mm 𝔾 v
      else capQ (mm 𝔾 v) (qq 𝔾 v) + 43400 * qq 𝔾 v + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then 0 else f v u)) =
      (∑ v ∈ Sh 𝔾, capM c₂ c₃ (mm 𝔾 v) - 43400 * ∑ v ∈ Sh 𝔾, (mm 𝔾 v : ℝ))
      + (∑ v with ¬IsShared 𝔾 v, capQ (mm 𝔾 v) (qq 𝔾 v) + 43400 * ∑ v with ¬IsShared 𝔾 v, (qq 𝔾 v : ℝ)
        + ∑ v with ¬IsShared 𝔾 v, ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then 0 else f v u)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (IsShared 𝔾), Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact congrArg₂ _ (Finset.sum_congr rfl fun v hv => if_pos (Finset.mem_filter.1 hv).2)
      (Finset.sum_congr rfl fun v hv => if_neg (Finset.mem_filter.1 hv).2)
  have hc := moves_cancel (x := x) f (by
    intro v u; rcases h1 : Q v u <;> rcases h2 : Q u v <;> simp [f, h1, h2])
  have h5 : ∑ v with ¬IsShared 𝔾 v, (qq 𝔾 v : ℝ) = ∑ v ∈ Sh 𝔾, (mm 𝔾 v : ℝ) := by exact_mod_cast S.private_qq
  rw [e, h4, hc, h5] at h3
  push_cast at h2
  linarith

/-- **The pairs of bases without a contact**: `U = 57 - E - 2 M`. -/
theorem U_eq : (untouched x (bases 𝔾) : ℝ) = 57 - numExtra 𝔾 - 2 * ∑ c ∈ Sh 𝔾, (mm 𝔾 c : ℝ) := by
  have h1 := untouched_eq S.rays
  have c : ((12 : ℕ).choose 2 : ℝ) = 66 := by norm_num [Nat.choose]
  rw [S.card_bases, c] at h1
  have split : ∀ F : V → ℝ, ∑ v, F v = ∑ v ∈ Sh 𝔾, F v + ∑ v with ¬IsShared 𝔾 v, F v := fun F =>
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have h2 : ∑ v, ((numBases 𝔾 v).choose 2 : ℝ) = 9 := by
    rw [split, Finset.sum_congr rfl (g := fun _ => (3 : ℝ)) fun v hv => by
        rw [S.shared_iff.1 (mem_Sh.1 hv)]; norm_num [Nat.choose],
      Finset.sum_eq_zero (s := Finset.univ.filter fun v => ¬IsShared 𝔾 v) fun v hv => by
        rw [S.priv_iff.1 (Finset.mem_filter.1 hv).2]; norm_num [Nat.choose],
      Finset.sum_const, S.card_Sh]
    norm_num
  have h3 : ∑ v, conG x (bases 𝔾) (fun _ _ _ => 1) v =
      3 * ∑ c ∈ Sh 𝔾, (mm 𝔾 c : ℝ) + ∑ v with ¬IsShared 𝔾 v, ((mm 𝔾 v : ℝ) + 2 * qq 𝔾 v) := by
    rw [split, Finset.mul_sum]
    refine congrArg₂ _ (Finset.sum_congr rfl fun v hv => ?_) (Finset.sum_congr rfl fun v hv => ?_)
    · have hv := mem_Sh.1 hv
      have pr : ∀ u, (𝔾).Adj v u → (numBases 𝔾 u : ℝ) = 1 := fun u h => by
        rw [S.priv_iff.1 fun hu => S.apart' hv hu h]; norm_num
      rw [contacts_at S.rays, S.shared_iff.1 hv, Finset.sum_congr rfl fun u hu => pr u (mem_par.1 hu).1,
        Finset.sum_eq_zero (s := mates 𝔾 v) fun u hu => by rw [pr u (mate_adj hu), sub_self], Finset.sum_const]
      simp [mm]
    · have hv := (Finset.mem_filter.1 hv).2
      rw [contacts_at S.rays, S.priv_iff.1 hv]
      have : (qq 𝔾 v : ℝ) = ∑ u ∈ partners 𝔾 v, if IsShared 𝔾 u then 1 else 0 := by
        unfold qq; rw [Finset.card_filter]; push_cast; rfl
      have h' : (mm 𝔾 v : ℝ) = ∑ u ∈ partners 𝔾 v, 1 := by simp [mm]
      rw [this, h', Nat.cast_one, sub_self, zero_mul, add_zero, one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs with hs
      · rw [S.shared_iff.1 hs]; norm_num
      · rw [S.priv_iff.1 hs]; norm_num
  have h4 : ∑ v, (mm 𝔾 v : ℝ) = 2 * numExtra 𝔾 := by exact_mod_cast sum_mm (G := 𝔾)
  rw [split] at h4
  have h5 : ∑ v with ¬IsShared 𝔾 v, (qq 𝔾 v : ℝ) = ∑ v ∈ Sh 𝔾, (mm 𝔾 v : ℝ) := by exact_mod_cast S.private_qq
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h5] at h3
  linarith

/-- **(4)**: `∑_private Ĉ ≤ 27 · 289060 + 44920 (2 E - M - 54) + 7875 M - 92040 A`. -/
theorem private_total : ∑ v with ¬IsShared 𝔾 v, capQ (mm 𝔾 v) (qq 𝔾 v) ≤
    27 * 289060 + 44920 * (2 * numExtra 𝔾 - ∑ c ∈ Sh 𝔾, (mm 𝔾 c : ℝ) - 54) + 7875 * ∑ c ∈ Sh 𝔾, (mm 𝔾 c : ℝ)
      - 92040 * (arrows x).card := by
  have h1 : ∀ v ∈ Finset.univ.filter (fun v => ¬IsShared 𝔾 v), capQ (mm 𝔾 v) (qq 𝔾 v) ≤
      289060 + 44920 * ((mm 𝔾 v : ℝ) - 2) + 7875 * qq 𝔾 v - 92040 * (if mm 𝔾 v = 1 then 1 else 0)
        + 52688 * (if mm 𝔾 v = 5 then 1 else 0) := by
    intro v hv
    have hv := (Finset.mem_filter.1 hv).2
    have hr := S.range hv
    have h1 := S.mm_ge hv
    have hq := qq_le (G := 𝔾) v
    have a : mm 𝔾 v ≤ 5 := by omega
    have b : qq 𝔾 v ≤ 2 := by omega
    have c : ¬(mm 𝔾 v = 3 ∧ qq 𝔾 v = 2) := by omega
    clear hr hq
    unfold capQ
    generalize mm 𝔾 v = m at *
    generalize qq 𝔾 v = q at *
    interval_cases m <;> interval_cases q <;> first | (exact absurd ⟨rfl, rfl⟩ c) | norm_num [capP]
  refine (Finset.sum_le_sum h1).trans ?_
  have split : ∀ F : V → ℝ, ∑ v, F v = ∑ v ∈ Sh 𝔾, F v + ∑ v with ¬IsShared 𝔾 v, F v := fun F =>
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have h4 : ∑ v, (mm 𝔾 v : ℝ) = 2 * numExtra 𝔾 := by exact_mod_cast sum_mm (G := 𝔾)
  rw [split] at h4
  have h5 : ∑ v with ¬IsShared 𝔾 v, (qq 𝔾 v : ℝ) = ∑ v ∈ Sh 𝔾, (mm 𝔾 v : ℝ) := by exact_mod_cast S.private_qq
  have h6 : ((arrows x).card : ℝ) + 3 * ((Finset.univ.filter fun v => ¬IsShared 𝔾 v ∧ mm 𝔾 v = 5).card : ℝ) ≤
    ((Finset.univ.filter fun v => ¬IsShared 𝔾 v ∧ mm 𝔾 v = 1).card : ℝ) := by exact_mod_cast S.ones_ge
  have h7 : (0 : ℝ) ≤ ((Finset.univ.filter fun v => ¬IsShared 𝔾 v ∧ mm 𝔾 v = 5).card : ℝ) := Nat.cast_nonneg _
  have h8 : ((Finset.univ.filter fun v => ¬IsShared 𝔾 v).card : ℝ) = 27 := by exact_mod_cast S.card_private
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, h5, h8,
    Finset.sum_boole, Finset.filter_filter]
  linarith

theorem centres_total (c₂ c₃ : ℝ) : ∑ v ∈ Sh 𝔾, capM c₂ c₃ (mm 𝔾 v) =
    3 * c₂ + (c₃ - c₂) * (∑ c ∈ Sh 𝔾, (mm 𝔾 c : ℝ) - 6) := by
  have h : ∀ v ∈ Sh 𝔾, capM c₂ c₃ (mm 𝔾 v) = c₂ + (c₃ - c₂) * ((mm 𝔾 v : ℝ) - 2) := fun v hv => by
    have := S.centre_ge (mem_Sh.1 hv); have := S.centre_le3 (mem_Sh.1 hv)
    rcases (by omega : mm 𝔾 v = 2 ∨ mm 𝔾 v = 3) with e | e <;> rw [e] <;> norm_num [capM]
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_const, S.card_Sh]
  norm_num

/-- **The contradiction, for any centre costs** `c₂ < 530000 + 3910/3`, `c₃ ≤ c₂ + 215830`; in the text `c₃ = c₂ + 185000`. -/
theorem absurd_caps {c₂ c₃ : ℝ} (H : PrivateTable) (h2 : CentreBound 2 c₂) (h3 : CentreBound 3 c₃) (b2 : 3 * c₂ < 1593910)
    (b3 : c₃ ≤ c₂ + 215830) : False := by
  have a := S.total_raw H h2 h3
  have b := S.private_total
  rw [S.centres_total, S.U_eq] at a
  have c : 2 * (numExtra 𝔾 : ℝ) + ∑ c ∈ Sh 𝔾, (mm 𝔾 c : ℝ) ≤ 72 + (arrows x).card := by exact_mod_cast S.ineq_two
  have d : 2 * ∑ c ∈ Sh 𝔾, (mm 𝔾 c : ℝ) ≤ (arrows x).card + 12 := by exact_mod_cast S.ineq_one
  have e : 6 ≤ ∑ c ∈ Sh 𝔾, (mm 𝔾 c : ℝ) := by exact_mod_cast S.M_ge
  have f := mul_le_mul_of_nonneg_right b3 (sub_nonneg.2 e)
  nlinarith

/-- **The contradiction**: three rays in three bases are impossible. -/
theorem absurd (H : PrivateTable) (h2 : CentreBound 2 530000) (h3 : CentreBound 3 715000) : False :=
  S.absurd_caps H h2 h3 (by norm_num) (by norm_num)

end Stars
end ThreeStars
