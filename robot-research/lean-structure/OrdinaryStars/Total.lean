import OrdinaryStars.CostStars
import ThreeStars.Total

/-!
# Sections 5 and 6 of 056s: the inequality `10⁷ ≤ 15850 U + 94500 + ∑ Ĉ`, its terms, and the contradiction
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace OrdinaryStars

open TurnsHarmonic hiding cost cost_private cost_centre CentreBound PrivateBound capC capP CentreTable PrivateTable
  LocalEstimates total_raw bound capP_le total_count contacts_at untouched_eq matching_of blocker_eligible ratio
open MarkedComparisons hiding cost_private cost_centre CentreBound total_raw exists_marks wt
  wt_pos cnum_eq
open Turns hiding mates
open SharedWinner (basesAt Shared)
open WeightedWinners hiding cost wt wt_pos
open EndPrices
open EndpointCaps (Sh mem_Sh)
open ThreeLoose (numExtra)
open ThreeStars (kind kind_eq cnum_kind wt wt_pos cost_private contacts_at untouched_eq)

variable {V : Type} [Fintype V] {x : V → E} {h : V}

local notation "𝔾" => orthGraph x

/-- The cap for a private ray: that of 042c, 7875 for each high centre among the extra neighbours, and `20644 + 5700` if `m + q = 5`. -/
noncomputable def capQ (x : V → E) (h v : V) : ℝ :=
  capP (mm (orthGraph x) v) (pp x v + oo x h v) + 7875 * pp x v + if mq x h v = 5 then 26344 else 0

/-- The cap for a high centre; `c₂`, `c₃` the bounds of 056q. -/
noncomputable def capHi (x : V → E) (h : V) (c₂ c₃ : ℝ) (v : V) : ℝ :=
  (if mm (orthGraph x) v + zh x h v = 2 then c₂ else c₃) + 44725 * zh x h v + 76225 * oo x h v

/-- **The cap for `h`**, 43400 for each private extra neighbour included; `s` high mates, `b` extra neighbours, `p` of them high.
In the text 233400, 437800, 543800, 813600 at `s = 0`; 382275, 539425 at `s = 1`, `p = 0`; 420000 at `s = p = 1` (here 419625). -/
noncomputable def capH (s b p : ℕ) : ℝ := capC s b p + 7875 * s + 15750 * p + 43400 * ((b : ℝ) - p)

namespace Stars
variable (S : Stars x h)
include S

theorem qq_split (v : V) : qq 𝔾 v = pp x v + oo x h v := by
  have h2 := S.two
  unfold oo
  split_ifs with hh
  · have : {u ∈ partners 𝔾 v | IsShared 𝔾 u} = insert h {u ∈ partners 𝔾 v | numBases 𝔾 u = 3} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_insert, S.shared_iff]
      constructor
      · rintro ⟨a, b | b⟩
        exacts [Or.inl b, Or.inr ⟨a, b⟩]
      · rintro (rfl | ⟨a, b⟩)
        exacts [⟨hh, Or.inl rfl⟩, ⟨a, Or.inr b⟩]
    unfold qq pp
    rw [this, Finset.card_insert_of_notMem (by simp [h2])]
  · unfold qq pp
    congr 1; ext u; simp only [Finset.mem_filter, S.shared_iff]
    refine and_congr_right fun hu => or_iff_right ?_
    rintro rfl; exact hh hu

/-- **The marks**, as in 056q. -/
theorem exists_marks (H : PrivateTable) : ∃ Q : V → V → Bool,
    (∀ v u, Q v u = true → ¬IsShared 𝔾 v ∧ ¬IsShared 𝔾 u ∧ Partner 𝔾 v u ∧ 3 ≤ mm 𝔾 v + qq 𝔾 v) ∧
    ∀ v, ¬IsShared 𝔾 v → ∀ (R : V → Bool) (ω r : V → V → ℝ),
      (∀ u, Partner 𝔾 v u → R u = true → ¬IsShared 𝔾 u ∧ 3 ≤ mm 𝔾 u + qq 𝔾 u) →
      (∀ a b, 0 < ω a b) → (∀ u, Partner 𝔾 v u → ω u v / ω v u = lratio (kind x u) (Q v u) (R u)) →
      (∀ u, Partner 𝔾 v u → r v u = lres (kind x u) (Q v u) (R u)) →
      ∃ M, GoodM x v M ∧ MarkedComparisons.cost x ω r v M + ∑ u ∈ partners 𝔾 v, lmove (mm 𝔾 v) (kind x u) (Q v u) (R u) ≤
        capQ x h v := by
  have h2 := S.two
  have one : ∀ v, ∃ Q : V → Bool, (∀ u, Q u = true → ¬IsShared 𝔾 v ∧ ¬IsShared 𝔾 u ∧ Partner 𝔾 v u ∧
      3 ≤ mm 𝔾 v + qq 𝔾 v) ∧ (¬IsShared 𝔾 v → ∀ (R : V → Bool) (ω r : V → V → ℝ),
      (∀ u, Partner 𝔾 v u → R u = true → ¬IsShared 𝔾 u ∧ 3 ≤ mm 𝔾 u + qq 𝔾 u) →
      (∀ a b, 0 < ω a b) → (∀ u, Partner 𝔾 v u → ω u v / ω v u = lratio (kind x u) (Q u) (R u)) →
      (∀ u, Partner 𝔾 v u → r v u = lres (kind x u) (Q u) (R u)) →
      ∃ M, GoodM x v M ∧ MarkedComparisons.cost x ω r v M + ∑ u ∈ partners 𝔾 v, lmove (mm 𝔾 v) (kind x u) (Q u) (R u) ≤
        capQ x h v) := by
    intro v
    by_cases hv : IsShared 𝔾 v
    · exact ⟨fun _ => false, by simp, fun h => absurd hv h⟩
    obtain ⟨g⟩ := TurnsHarmonic.listing (x := x) v
    have hr := S.range (S.priv_iff.1 hv)
    have e5 : mm 𝔾 v + qq 𝔾 v = mq x h v := by rw [S.qq_split]; unfold mq; omega
    have h := H (mm 𝔾 v) (fun i => kind x (g i).1) (by rw [cnum_kind]; omega) (fun i hi => by
      simp only [kind] at hi; split_ifs at hi)
    have lm : ∀ u, (numBases 𝔾 u : ℝ) - lmult (kind x u) = if numBases 𝔾 u = 3 then 1 else 0 := fun u => by
      unfold kind
      by_cases hs : IsShared 𝔾 u
      · rw [if_pos hs]
        rcases S.shared_iff.1 hs with rfl | e
        · rw [h2]; norm_num [lmult]
        · rw [e]; norm_num [lmult]
      · rw [if_neg hs, S.priv_iff.1 hs]; norm_num [lmult]
    obtain ⟨Q, h1, h2⟩ := cost_private S.rays S.covered (S.priv_iff.1 hv) g (kind x) (fun u _ => by
      have := lm u; split_ifs at this <;> linarith) h
    rw [cnum_kind] at h1 h2
    refine ⟨Q, fun u hu => ?_, fun _ R ω r hR hω hr' hs => ?_⟩
    · obtain ⟨a, b, c⟩ := h1 u hu; exact ⟨hv, kind_eq.1 b, a, c⟩
    · obtain ⟨M, a1, a2⟩ := h2 R ω r (fun u hu hRu => kind_eq.2 (hR u hu hRu).1) hω hr' hs
      refine ⟨M, a1, a2.trans ?_⟩
      have e : ∑ u ∈ partners 𝔾 v, ((numBases 𝔾 u : ℝ) - lmult (kind x u)) = pp x v := by
        unfold pp
        rw [Finset.card_filter]; push_cast
        exact Finset.sum_congr rfl fun u _ => lm u
      rw [e, S.qq_split]
      unfold capQ
      rcases hr with ⟨b1, -⟩ | ⟨b1, -, -, -, b5⟩
      · rw [← S.qq_split, e5, if_pos b1, if_neg (by omega)]
      · rw [← S.qq_split, e5, if_neg (by omega), if_pos b1]
        have : ((partners 𝔾 v).filter fun u => R u = true).card ≤ 1 :=
          (Finset.card_le_card fun u hu => by
            obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hu
            obtain ⟨c3, c4⟩ := hR u (mem_par.1 c1) c2
            refine Finset.mem_filter.2 ⟨c1, S.priv_iff.1 c3, ?_⟩
            rw [S.qq_split] at c4; unfold mq; omega).trans b5
        have : (((partners 𝔾 v).filter fun u => R u = true).card : ℝ) ≤ 1 := by exact_mod_cast this
        linarith
  choose Q h1 h2 using one
  exact ⟨Q, h1, h2⟩

/-! ### Sums over the three kinds -/

theorem split3 {M : Type} [AddCommMonoid M] (f : V → M) : ∑ v, f v = f h + ∑ v ∈ hi x, f v + ∑ v with numBases 𝔾 v = 1, f v := by
  have h1 : ∀ v, f v = (if v = h then f v else 0) + (if v ∈ hi x then f v else 0) + (if v ∈ Finset.univ.filter (fun v => numBases 𝔾 v = 1)
      then f v else 0) := by
    intro u
    have h2 := S.two
    rcases S.rest u with rfl | e | e
    · simp [mem_hi, h2]
    · simp [mem_hi, e, S.priv_ne e]
    · simp [mem_hi, e, S.h_ne e]
  rw [Finset.sum_congr rfl fun v _ => h1 v]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_mem, Finset.univ_inter]

omit S in
theorem sum_oo_all : ∑ v, oo x h v = mm 𝔾 h := by
  unfold oo mm
  rw [← Finset.card_filter]
  congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_par]
  exact ⟨partner_symm, partner_symm⟩

theorem priv_pp : ∑ v with numBases 𝔾 v = 1, pp x v + pp x h = MM x := by
  have := sum_pp_all (x := x)
  rw [S.split3, Finset.sum_eq_zero fun v hv => S.pp_hi (mem_hi.1 hv)] at this; omega

theorem priv_oo : ∑ v with numBases 𝔾 v = 1, oo x h v + pp x h = mm 𝔾 h := by
  have := sum_oo_all (x := x) (h := h)
  rw [S.split3, oo_self, S.sum_oo] at this; omega

theorem priv_mm : ∑ v with numBases 𝔾 v = 1, mm 𝔾 v + MM x + mm 𝔾 h = 2 * numExtra 𝔾 := by
  have := sum_mm (G := 𝔾)
  rw [S.split3] at this; unfold MM; omega

theorem card_priv (h29 : Fintype.card V = 29) : (Finset.univ.filter fun v => numBases 𝔾 v = 1).card = 25 := by
  have := S.split3 fun _ => 1
  rw [Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.card_univ, h29, S.three] at this
  simp only [smul_eq_mul] at this; omega

/-! ### The inequality -/

/-- **`10⁷ ≤ 15850 U + 94500 + ∑ Ĉ`.** -/
theorem total_raw {c₂ c₃ : ℝ} (L : LocalBounds) (h2 : ThreeStars.CentreBound 2 c₂) (h3 : ThreeStars.CentreBound 3 c₃) :
    10 ^ 7 ≤ ∑ v ∈ hi x, capHi x h c₂ c₃ v + capH (zc x h) (mm 𝔾 h) (pp x h) + ∑ v with numBases 𝔾 v = 1, capQ x h v
      + 15850 * (untouched x (bases 𝔾) : ℝ) + 94500 := by
  obtain ⟨Q, hQ, hpriv⟩ := S.exists_marks L.priv
  have qf : ∀ v u, IsShared 𝔾 v ∨ IsShared 𝔾 u → Q v u = false := by
    intro v u h
    by_contra hn
    obtain ⟨h1, h2, -⟩ := hQ v u (by simpa using hn)
    exact h.elim h1 h2
  let f : V → V → ℝ := fun v u =>
    if Q v u = true ∧ Q u v = false then 20644 else if Q v u = false ∧ Q u v = true then -20644 else 0
  have wc : ∀ v, IsShared 𝔾 v → Weighted x v (wt x Q) := fun v hv => ⟨wt_pos Q, fun u => by
    by_cases hu : IsShared 𝔾 u
    · simp [wt, hu, hv]
    · simp [wt, hu, hv, qf u v (Or.inr hv)]⟩
  have rc : ∀ v, IsShared 𝔾 v → ∀ u, rs Q v u = 0 := fun v hv u => by simp [rs, qf v u (Or.inl hv)]
  -- every ray
  let bd : V → ℝ := fun v => if v = h then capH (zc x h) (mm 𝔾 h) (pp x h) - 43400 * ((mm 𝔾 h : ℝ) - pp x h)
      else if numBases 𝔾 v = 3 then capHi x h c₂ c₃ v - 43400 * ((mm 𝔾 v : ℝ) - oo x h v)
      else capQ x h v + 43400 * qq 𝔾 v + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then 0 else f v u)
  have key : ∀ v, ∃ M, GoodM x v M ∧ MarkedComparisons.cost x (wt x Q) (rs Q) v M ≤ bd v := by
    intro v
    rcases S.rest v with rfl | e | e
    · have hs : IsShared 𝔾 v := S.shared_iff.2 (Or.inl rfl)
      have sp := S.sp
      have b0 := S.case_zero
      have b1 := S.case_one
      have k4 : zc x v + mm 𝔾 v + pp x v ≤ 4 := by
        rcases sp with k | k | k
        · have := (b0 k.1).1; omega
        · have := (b1 k.1 k.2.1).1; omega
        · omega
      obtain ⟨M, m1, m2⟩ := S.cost_two (ρ := cratio (zc x v + mm 𝔾 v + pp x v)) (cap := capC (zc x v) (mm 𝔾 v) (pp x v)) (by
        unfold cratio; split_ifs <;> norm_num) (by omega) (fun s hs => by
          have := L.centre (zc x v) (mm 𝔾 v) s (by omega) (by omega); rwa [hs] at this) (wc v hs) (rc v hs)
      refine ⟨M, m1, m2.trans ?_⟩
      simp only [bd, if_true, capH]; linarith
    · have hv := S.priv_iff.2 e
      have hr : ∀ u, Partner 𝔾 v u → wt x Q u v / wt x Q v u = lratio (kind x u) (Q v u) (Q u v) := by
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
      simp only [bd, S.priv_ne e, e, if_false, show ¬(1 = 3) by norm_num]
      linarith
    · have hs : IsShared 𝔾 v := S.shared_iff.2 (Or.inr e)
      have a1 := S.hi_ge e
      have a2 := S.hi_le e
      have a3 := S.load_hi e
      have B : ThreeStars.CentreBound (mm 𝔾 v + zh x h v) (if mm 𝔾 v + zh x h v = 2 then c₂ else c₃) := by
        rcases (by omega : mm 𝔾 v + zh x h v = 2 ∨ mm 𝔾 v + zh x h v = 3) with e | e
        · rw [if_pos e, e]; exact h2
        · rw [if_neg (by omega), e]; exact h3
      obtain ⟨M, m1, m2⟩ := S.cost_high e B (wc v hs) (rc v hs)
      refine ⟨M, m1, ?_⟩
      simp only [bd, S.h_ne e, e, if_false, if_true, capHi]
      linarith
  choose M hM hle using key
  have h1 := shares_ge_one_b (G := 𝔾) (T := bases 𝔾) (wt_pos (x := x) Q)
    ⟨S.ks.ne_zero, fun _ _ h => h.2⟩ S.ks.uncol fun t ht => mem_bases.1 ht
  have h2 := reserve_scaled (K := 18000) (by norm_num) bound_042c (by norm_num) S.rays bases_ok (Nb x) (fun v y => by
    rw [mem_Nb, mem_Nb]; exact ⟨Blocks.symm, Blocks.symm⟩) (rs Q)
    (fun v y => by unfold rs; exact if_congr and_comm rfl rfl) M (fun v => (hM v).1) (fun v => (hM v).2)
  have h3 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hle v
  rw [S.card_bases] at h2
  have e : ∑ v, MarkedComparisons.cost x (wt x Q) (rs Q) v (M v) =
      10 ^ 7 * ∑ v, PatternRule.dir.real (BeatB 𝔾 (bases 𝔾) x (wt x Q) v)
      - ∑ v, (∑ p ∈ M v, max 0 (18000 * rw' x p.1 p.2 - rs Q v p.1 - rs Q v p.2)
        - ∑ y ∈ Nb x v, max 0 (18000 * pD x (bases 𝔾) v y - rs Q v y)
        - 18000 * (1 / 6) * (con x (bases 𝔾) v + sh x (bases 𝔾) v)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold MarkedComparisons.cost; ring
  have hpr : (Finset.univ.filter fun v => ¬IsShared 𝔾 v) = Finset.univ.filter fun v => numBases 𝔾 v = 1 := by
    ext v; simp only [Finset.mem_filter, S.priv_iff]
  have hc := moves_cancel (x := x) f (by
    intro v u; rcases h1 : Q v u <;> rcases h2 : Q u v <;> simp [f, h1, h2])
  rw [hpr] at hc
  have h4 : ∑ v, bd v = (capH (zc x h) (mm 𝔾 h) (pp x h) - 43400 * ((mm 𝔾 h : ℝ) - pp x h))
      + (∑ v ∈ hi x, capHi x h c₂ c₃ v - 43400 * ((MM x : ℝ) - pp x h))
      + (∑ v with numBases 𝔾 v = 1, capQ x h v + 43400 * ((MM x : ℝ) + mm 𝔾 h - 2 * pp x h)) := by
    rw [S.split3]
    refine congrArg₂ _ (congrArg₂ _ (by simp [bd]) ?_) ?_
    · have e1 : (∑ v ∈ hi x, (oo x h v : ℝ)) = pp x h := by exact_mod_cast S.sum_oo
      have e2 : (∑ v ∈ hi x, (mm 𝔾 v : ℝ)) = MM x := by unfold MM; push_cast; rfl
      rw [← e1, ← e2, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv := mem_hi.1 hv
      simp only [bd, S.h_ne hv, hv, if_false, if_true]
    · have e1 : (∑ v with numBases 𝔾 v = 1, (pp x v : ℝ)) + pp x h = MM x := by exact_mod_cast S.priv_pp
      have e2 : (∑ v with numBases 𝔾 v = 1, (oo x h v : ℝ)) + pp x h = mm 𝔾 h := by exact_mod_cast S.priv_oo
      have e3 : ∀ v ∈ Finset.univ.filter (fun v => numBases 𝔾 v = 1), bd v = capQ x h v + 43400 * ((pp x v : ℝ) + oo x h v)
          + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then 0 else f v u) := fun v hv => by
        have hv := (Finset.mem_filter.1 hv).2
        simp only [bd, S.priv_ne hv, hv, if_false, show ¬(1 = 3) by norm_num]
        rw [S.qq_split]; push_cast; ring
      rw [Finset.sum_congr rfl e3, Finset.sum_add_distrib, hc, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
      linarith
  rw [e, h4] at h3
  push_cast at h2
  linarith

/-! ### The terms -/

/-- **The pairs of bases without a contact**: `U = 56 - 2 s - E - 2 M - b - 2 p`. -/
theorem U_eq : (untouched x (bases 𝔾) : ℝ) = 56 - 2 * zc x h - numExtra 𝔾 - 2 * MM x - mm 𝔾 h - 2 * pp x h := by
  have h1 := untouched_eq S.rays
  have c : ((12 : ℕ).choose 2 : ℝ) = 66 := by norm_num [Nat.choose]
  rw [S.card_bases, c] at h1
  have h2 : ∑ v, ((numBases 𝔾 v).choose 2 : ℝ) = 10 := by
    rw [S.split3, S.two, Finset.sum_congr rfl (g := fun _ => (3 : ℝ)) fun v hv => by
        rw [mem_hi.1 hv]; norm_num [Nat.choose],
      Finset.sum_eq_zero (s := Finset.univ.filter fun v => numBases 𝔾 v = 1) fun v hv => by
        rw [(Finset.mem_filter.1 hv).2]; norm_num [Nat.choose],
      Finset.sum_const, S.three]
    norm_num [Nat.choose]
  have t1 : ∀ v, ∑ u ∈ partners 𝔾 v, (numBases 𝔾 u : ℝ) = mm 𝔾 v + 2 * pp x v + oo x h v := fun v => by
    have : ∑ u ∈ partners 𝔾 v, numBases 𝔾 u = mm 𝔾 v + 2 * pp x v + oo x h v := by
      rw [Finset.sum_congr rfl fun u _ => S.num_eq u]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.sum_ite_eq']
      unfold mm pp oo; ring
    exact_mod_cast this
  have t2 : ∀ v, ∑ u ∈ mates 𝔾 v, ((numBases 𝔾 u : ℝ) - 1) = 2 * zc x v + zh x h v := fun v => by
    have : ∑ u ∈ mates 𝔾 v, (2 * (if numBases 𝔾 u = 3 then 1 else 0) + if u = h then 1 else 0) = 2 * zc x v + zh x h v := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, Finset.sum_ite_eq']
      unfold zc zh; ring
    have := congrArg (Nat.cast (R := ℝ)) this
    push_cast at this
    rw [← this]
    refine Finset.sum_congr rfl fun u _ => ?_
    have := congrArg (Nat.cast (R := ℝ)) (S.num_eq u)
    push_cast at this
    rw [this]; ring
  have h3 : ∑ v, conG x (bases 𝔾) (fun _ _ _ => 1) v =
      ∑ v, ((mm 𝔾 v : ℝ) + 2 * pp x v + oo x h v) + (mm 𝔾 h + 2 * pp x h + 2 * zc x h) + (2 * MM x + 2 * pp x h + 2 * zc x h) := by
    rw [S.split3, S.split3 fun v => (mm 𝔾 v : ℝ) + 2 * pp x v + oo x h v]
    have e0 : conG x (bases 𝔾) (fun _ _ _ => 1) h = ((mm 𝔾 h : ℝ) + 2 * pp x h + oo x h h) + (mm 𝔾 h + 2 * pp x h + 2 * zc x h) := by
      rw [contacts_at S.rays, S.two, t1, t2, oo_self, zh_self]; push_cast; ring
    have e1 : ∑ v ∈ hi x, conG x (bases 𝔾) (fun _ _ _ => 1) v = ∑ v ∈ hi x, ((mm 𝔾 v : ℝ) + 2 * pp x v + oo x h v)
        + (2 * MM x + 2 * pp x h + 2 * zc x h) := by
      have a1 : (∑ v ∈ hi x, (oo x h v : ℝ)) = pp x h := by exact_mod_cast S.sum_oo
      have a2 : (∑ v ∈ hi x, (mm 𝔾 v : ℝ)) = MM x := by unfold MM; push_cast; rfl
      have a3 : (∑ v ∈ hi x, (zh x h v : ℝ)) = zc x h := by exact_mod_cast S.sum_zh
      rw [← a1, ← a2, ← a3, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv := mem_hi.1 hv
      rw [contacts_at S.rays, hv, t1, t2, S.pp_hi hv, S.zc_hi hv]; push_cast; ring
    have e2 : ∑ v with numBases 𝔾 v = 1, conG x (bases 𝔾) (fun _ _ _ => 1) v =
        ∑ v with numBases 𝔾 v = 1, ((mm 𝔾 v : ℝ) + 2 * pp x v + oo x h v) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [contacts_at S.rays, (Finset.mem_filter.1 hv).2, t1, t2]; push_cast; ring
    rw [e0, e1, e2]; ring
  have h4 : ∑ v, (mm 𝔾 v : ℝ) = 2 * numExtra 𝔾 := by exact_mod_cast sum_mm (G := 𝔾)
  have h5 : ∑ v, (pp x v : ℝ) = MM x := by exact_mod_cast sum_pp_all (x := x)
  have h6 : ∑ v, (oo x h v : ℝ) = mm 𝔾 h := by exact_mod_cast sum_oo_all (x := x) (h := h)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h4, h5, h6] at h3
  linarith

/-- **The costs of the private rays**: `25 · 289060 + 44920 (2 E - M - b - 50) + 7875 (M - p) - 92040 (A + F)`, `F` forced rays. -/
theorem private_total (h29 : Fintype.card V = 29) : ∑ v with numBases 𝔾 v = 1, capQ x h v ≤
    25 * 289060 + 44920 * (2 * numExtra 𝔾 - MM x - mm 𝔾 h - 50) + 7875 * ((MM x : ℝ) - pp x h)
      - 92040 * ((arrows x).card + (forced x h).card) := by
  have h1 : ∀ v ∈ Finset.univ.filter (fun v => numBases 𝔾 v = 1), capQ x h v ≤
      289060 + 44920 * ((mm 𝔾 v : ℝ) - 2) + 7875 * pp x v - 92040 * (if mm 𝔾 v = 1 then 1 else 0)
        + 26344 * (if mq x h v = 5 then 1 else 0) := by
    intro v hv
    have hv := (Finset.mem_filter.1 hv).2
    have hr := S.range hv
    have h1 := S.mm_ge hv
    have hq := pp_oo_le S.two (x := x) v
    unfold capQ
    have e : (if mq x h v = 5 then (26344:ℝ) else 0) = 26344 * if mq x h v = 5 then 1 else 0 := by split_ifs <;> norm_num
    rw [e]
    have : capP (mm 𝔾 v) (pp x v + oo x h v) ≤ 289060 + 44920 * ((mm 𝔾 v : ℝ) - 2) - 92040 * (if mm 𝔾 v = 1 then 1 else 0) := by
      have c : 1 ≤ mm 𝔾 v ∧ mm 𝔾 v ≤ 5 ∧ pp x v + oo x h v ≤ 2 ∧ (pp x v + oo x h v = 2 → mm 𝔾 v = 2) := by
        unfold mq at hr
        rcases hr with ⟨a, b, c⟩ | ⟨a, b, -⟩
        · exact ⟨h1, by omega, c, b⟩
        · have := oo_le (x := x) (h := h) v
          exact ⟨h1, by omega, by omega, by omega⟩
      obtain ⟨c1, c2, c3, c4⟩ := c
      generalize mm 𝔾 v = m at *
      generalize pp x v + oo x h v = q at *
      interval_cases m <;> interval_cases q <;> first | (norm_num [capP]; done) | omega
    linarith
  refine (Finset.sum_le_sum h1).trans ?_
  have a1 : (∑ v with numBases 𝔾 v = 1, (mm 𝔾 v : ℝ)) + MM x + mm 𝔾 h = 2 * numExtra 𝔾 := by exact_mod_cast S.priv_mm
  have a2 : (∑ v with numBases 𝔾 v = 1, (pp x v : ℝ)) + pp x h = MM x := by exact_mod_cast S.priv_pp
  have a3 : ((arrows x).card : ℝ) + (forced x h).card + (special x h).card ≤ (ones x).card := by exact_mod_cast S.ones_ge
  have a4 : (0 : ℝ) ≤ (special x h).card := Nat.cast_nonneg _
  have a5 : ((Finset.univ.filter fun v => numBases 𝔾 v = 1).card : ℝ) = 25 := by exact_mod_cast S.card_priv h29
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, a5,
    Finset.sum_boole, Finset.filter_filter]
  unfold special ones at *
  linarith

/-- **The costs of the high centres**: `3 c₂ + (c₃ - c₂) (T - p) + 44725 s + 76225 p`. -/
theorem high_total (c₂ c₃ : ℝ) : ∑ v ∈ hi x, capHi x h c₂ c₃ v =
    3 * c₂ + (c₃ - c₂) * ((TT x : ℝ) - pp x h) + 44725 * zc x h + 76225 * pp x h := by
  have h1 : ∀ v ∈ hi x, capHi x h c₂ c₃ v = c₂ + (c₃ - c₂) * ((mm 𝔾 v : ℝ) + zh x h v - 2) + 44725 * zh x h v + 76225 * oo x h v :=
    fun v hv => by
      have hv := mem_hi.1 hv
      have a1 := S.hi_ge hv
      have a2 := S.hi_le hv
      have a3 := S.load_hi hv
      unfold capHi
      rcases (by omega : mm 𝔾 v + zh x h v = 2 ∨ mm 𝔾 v + zh x h v = 3) with e | e
      · have e' : (mm 𝔾 v : ℝ) + zh x h v = 2 := by exact_mod_cast e
        rw [if_pos e, e']; ring
      · have e' : (mm 𝔾 v : ℝ) + zh x h v = 3 := by exact_mod_cast e
        rw [if_neg (by omega), e']; ring
  have a1 : (∑ v ∈ hi x, (oo x h v : ℝ)) = pp x h := by exact_mod_cast S.sum_oo
  have a2 : (∑ v ∈ hi x, (mm 𝔾 v : ℝ)) = MM x := by unfold MM; push_cast; rfl
  have a3 : (∑ v ∈ hi x, (zh x h v : ℝ)) = zc x h := by exact_mod_cast S.sum_zh
  have a4 : (MM x : ℝ) + zc x h + pp x h = 6 + TT x := by exact_mod_cast S.M_eq
  rw [Finset.sum_congr rfl h1]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, a1, a2, a3, S.three]
  rw [show (MM x : ℝ) = 6 + TT x - zc x h - pp x h by linarith]
  push_cast; ring

/-- **Everything together**: the right side is increasing in `E` with the slope 73990. -/
theorem bound (h29 : Fintype.card V = 29) {c₂ c₃ : ℝ} (L : LocalBounds) (h2 : ThreeStars.CentreBound 2 c₂)
    (h3 : ThreeStars.CentreBound 3 c₃) : 10 ^ 7 ≤
      3 * c₂ + (c₃ - c₂) * ((TT x : ℝ) - pp x h) + 44725 * zc x h + 76225 * pp x h
      + capH (zc x h) (mm 𝔾 h) (pp x h)
      + (25 * 289060 + 44920 * (2 * numExtra 𝔾 - MM x - mm 𝔾 h - 50) + 7875 * ((MM x : ℝ) - pp x h)
        - 92040 * ((arrows x).card + (forced x h).card))
      + 15850 * (56 - 2 * zc x h - numExtra 𝔾 - 2 * MM x - mm 𝔾 h - 2 * pp x h) + 94500 := by
  have a := S.total_raw L h2 h3
  rw [S.high_total, S.U_eq] at a
  linarith [S.private_total h29]

/-- The possible values of the numbers (section 3), and (1). -/
theorem values : (zc x h = 0 ∧ pp x h = 0 ∧ 1 ≤ mm 𝔾 h ∧ mm 𝔾 h ≤ 4 ∧ 2 * TT x ≤ (arrows x).card ∧
      (mm 𝔾 h = 4 → 3 ≤ (forced x h).card)) ∨
    (zc x h = 1 ∧ pp x h = 0 ∧ 1 ≤ mm 𝔾 h ∧ mm 𝔾 h ≤ 2 ∧ 2 * TT x ≤ (arrows x).card ∧ (mm 𝔾 h = 2 → 1 ≤ (forced x h).card)) ∨
    (zc x h = 1 ∧ pp x h = 1 ∧ mm 𝔾 h = 1 ∧ TT x = 1 ∧ 1 ≤ (arrows x).card ∧ 1 ≤ (forced x h).card) := by
  rcases S.sp with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact Or.inl ⟨a, b, c, (S.case_zero a).1, S.T_le b, (S.case_zero a).2⟩
  · exact Or.inr (Or.inl ⟨a, b, c, (S.case_one a b).1, S.T_le b, (S.case_one a b).2⟩)
  · have := S.case_link a b; exact Or.inr (Or.inr ⟨a, b, c, this.1, this.2.1, this.2.2.1⟩)

/-- **The contradiction** (section 6: the 39 rows of `ordinary_star.py`), for any bounds `c₂`, `c₃` of the high centres with
`3 c₂ < 1674575` and `2 c₂ + c₃ < 1853410`; the text has 530000 and 715000, so `1590000` and `1775000`. -/
theorem absurd_caps (h29 : Fintype.card V = 29) {c₂ c₃ : ℝ} (L : LocalBounds) (h2 : ThreeStars.CentreBound 2 c₂)
    (h3 : ThreeStars.CentreBound 3 c₃) (b2 : 3 * c₂ < 1674575) (b3 : 2 * c₂ + c₃ < 1853410) : False := by
  have a := S.bound h29 L h2 h3
  have e1 := S.ineq_text
  have e2 := S.M_eq
  have e3 := S.arrows_le
  have v := S.values
  have F0 : (0 : ℝ) ≤ (forced x h).card := Nat.cast_nonneg _
  have m : (MM x : ℝ) = 6 + TT x - zc x h - pp x h := by
    have : (MM x : ℝ) + zc x h + pp x h = 6 + TT x := by exact_mod_cast e2
    linarith
  rw [m] at a
  unfold QQ at e1
  clear e2 m
  generalize (arrows x).card = A at *
  generalize numExtra 𝔾 = E at *
  generalize TT x = T at *
  generalize (forced x h).card = F at *
  generalize mm 𝔾 h = b at *
  rcases v with ⟨s0, p0, b1, b2, t, f⟩ | ⟨s0, p0, b1, b2, t, f⟩ | ⟨s0, p0, rfl, rfl, a1, f⟩
  · rw [s0, p0] at a e1
    have hT : T ≤ 1 := by omega
    rw [if_neg (show ¬((0:ℕ) = 1 ∧ (0:ℕ) = 0 ∧ 2 ≤ A) by omega)] at e1
    interval_cases b
    · have hE : (E : ℝ) ≤ 31 := by exact_mod_cast (by omega : E ≤ 31)
      interval_cases T <;> interval_cases A <;> first | omega | (norm_num [capH, capC] at a; linarith)
    · have hE : (E : ℝ) ≤ 31 := by exact_mod_cast (by omega : E ≤ 31)
      interval_cases T <;> interval_cases A <;> first | omega | (norm_num [capH, capC] at a; linarith)
    · have hE : (E : ℝ) ≤ 32 := by exact_mod_cast (by omega : E ≤ 32)
      interval_cases T <;> interval_cases A <;> first | omega | (norm_num [capH, capC] at a; linarith)
    · have hE : (E : ℝ) ≤ 32 := by exact_mod_cast (by omega : E ≤ 32)
      have hF : (3 : ℝ) ≤ F := by exact_mod_cast f rfl
      interval_cases T <;> interval_cases A <;> first | omega | (norm_num [capH, capC] at a; linarith)
  · rw [s0, p0] at a e1
    have hT : T ≤ 1 := by omega
    by_cases hA : 2 ≤ A
    · simp only [hA, and_self, if_true] at e1
      have hE : (E : ℝ) ≤ 33 := by exact_mod_cast (by omega : E ≤ 33)
      interval_cases b
      · interval_cases T <;> interval_cases A <;> first | omega | (norm_num [capH, capC] at a; linarith)
      · have hF : (1 : ℝ) ≤ F := by exact_mod_cast f rfl
        interval_cases T <;> interval_cases A <;> first | omega | (norm_num [capH, capC] at a; linarith)
    · simp only [hA, and_false, if_false] at e1
      obtain rfl : T = 0 := by omega
      interval_cases b
      · have hE : (E : ℝ) ≤ 31 := by exact_mod_cast (by omega : E ≤ 31)
        interval_cases A <;> first | omega | (norm_num [capH, capC] at a; linarith)
      · have hE : (E : ℝ) ≤ 32 := by exact_mod_cast (by omega : E ≤ 32)
        have hF : (1 : ℝ) ≤ F := by exact_mod_cast f rfl
        interval_cases A <;> first | omega | (norm_num [capH, capC] at a; linarith)
  · rw [s0, p0] at a e1
    rw [if_neg (show ¬((1:ℕ) = 1 ∧ (1:ℕ) = 0 ∧ 2 ≤ A) by omega)] at e1
    have hE : (E : ℝ) ≤ 32 := by exact_mod_cast (by omega : E ≤ 32)
    have hF : (1 : ℝ) ≤ F := by exact_mod_cast f
    have hA : (1 : ℝ) ≤ A := by exact_mod_cast a1
    norm_num [capH, capC] at a; linarith

/-- **The contradiction**: three rays in three bases and one in two are impossible for 29 rays. -/
theorem absurd (h29 : Fintype.card V = 29) (L : LocalBounds) (h2 : ThreeStars.CentreBound 2 530000)
    (h3 : ThreeStars.CentreBound 3 715000) : False := S.absurd_caps h29 L h2 h3 (by norm_num) (by norm_num)

end Stars
end OrdinaryStars
