import LimitedExceptional.Main
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# One ordinary cap generates through seventeen bases (math-model 064fb)
-/

open scoped InnerProductSpace
open Classical Finset TriangleRules MeasureTheory
open TwoThreefold (bases mul mem_bases)
open FifteenOff (Indep)
open OneCut (RayCritical)
open SevenPairs (reached)
open ManyMisses
open LimitedExceptional (Theorem107zzk AtMost)

namespace GeneratingCap

/-- The poles: unit vectors. -/
abbrev Pole := Metric.sphere (0 : E) 1

/-- **The uniform share of the sphere** covered by a set of poles. -/
noncomputable def area (A : Set Pole) : ℝ := (volume : Measure E).toSphere.real A / (volume : Measure E).toSphere.real Set.univ

theorem area_nonneg (A : Set Pole) : 0 ≤ area A := div_nonneg measureReal_nonneg measureReal_nonneg
theorem area_mono {A B : Set Pole} (h : A ⊆ B) : area A ≤ area B := div_le_div_of_nonneg_right (measureReal_mono h) measureReal_nonneg
theorem area_union (A B : Set Pole) : area (A ∪ B) ≤ area A + area B := by
  unfold area; rw [← add_div]; exact div_le_div_of_nonneg_right (measureReal_union_le _ _) measureReal_nonneg
theorem area_biUnion {ι : Type*} (s : Finset ι) (f : ι → Set Pole) : area (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, area (f i) := by
  unfold area; rw [← sum_div]; exact div_le_div_of_nonneg_right (measureReal_biUnion_finset_le _ _) measureReal_nonneg

variable {V : Type} [Fintype V] {x : V → E}

/-- **The selection of the cap** of 45 degrees: `|p·x| > 1/√2` for the unit vector on the ray. -/
noncomputable def cap (x : V → E) (p : Pole) : Finset V := {v | ‖x v‖ / √2 < |⟪(p : E), x v⟫_ℝ|}

/-- The cap at `p` misses the base `t` and no other. -/
def Only (x : V → E) (t : Finset V) : Set Pole := {p | (∀ a ∈ t, a ∉ cap x p) ∧ ∀ s ∈ bases (orthGraph x), s ≠ t → ∃ a ∈ s, a ∈ cap x p}
/-- The cap at `p` misses exactly one base. -/
def One (x : V → E) : Set Pole := {p | ∃ t ∈ bases (orthGraph x), p ∈ Only x t}
/-- The cap at `p` misses exactly one base and generates all rays. -/
def Good (x : V → E) : Set Pole := {p | p ∈ One x ∧ reached x (cap x p : Set V) = Set.univ}

/-- Two rays of a cap are not at a right angle (Bessel). -/
theorem cap_indep (ne : ∀ v, x v ≠ 0) (p : Pole) : Indep x (cap x p) := fun a ha b hb ab o => by
  have ha := (mem_filter.1 ha).2; have hb := (mem_filter.1 hb).2
  have na := norm_pos_iff.2 (ne a); have nb := norm_pos_iff.2 (ne b)
  have np : ‖(p : E)‖ = 1 := by simpa using p.2
  have s2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have sp : 0 < √2 := by positivity
  have sqr : ∀ {v}, ‖x v‖ / √2 < |⟪(p : E), x v⟫_ℝ| → ‖x v‖ ^ 2 < 2 * ⟪(p : E), x v⟫_ℝ ^ 2 := fun {v} h => by
    rw [div_lt_iff₀ sp] at h
    have := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
    rw [mul_pow, sq_abs, s2] at this; linarith
  have qa := sqr ha; have qb := sqr hb
  -- the rest of `p` after the two projections
  set r := ⟪(p : E), x a⟫_ℝ with hr
  set s := ⟪(p : E), x b⟫_ℝ with hs
  have key := real_inner_self_nonneg (x := (p : E) - (r / ‖x a‖ ^ 2) • x a - (s / ‖x b‖ ^ 2) • x b)
  have e : ⟪(p : E) - (r / ‖x a‖ ^ 2) • x a - (s / ‖x b‖ ^ 2) • x b, (p : E) - (r / ‖x a‖ ^ 2) • x a - (s / ‖x b‖ ^ 2) • x b⟫_ℝ = 1 - r ^ 2 / ‖x a‖ ^ 2 - s ^ 2 / ‖x b‖ ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, np, o, real_inner_comm (x a) (x b), real_inner_comm (p : E) (x a), real_inner_comm (p : E) (x b), ← hr, ← hs]
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp; ring
  rw [e] at key
  have h1 : 1 / 2 < r ^ 2 / ‖x a‖ ^ 2 := by rw [lt_div_iff₀ (by positivity)]; linarith
  have h2 : 1 / 2 < s ^ 2 / ‖x b‖ ^ 2 := by rw [lt_div_iff₀ (by positivity)]; linarith
  linarith

/-- `F`: the largest area of an island with one fixed ray selected at each axis of the missed base (038), rounded up. -/
noncomputable def F : ℝ := 20529465 / 1000000000

/-- **The areas used**, for a family `x` with `T` bases. -/
structure Areas (x : V → E) (a : ℝ) : Prop where
  /-- 039b, 039i: caps that miss exactly one base -/
  one : a < area (One x)
  /-- 038 with the sector argument of 064fa section 1: caps that miss only a given exceptional base -/
  exceptional : ∀ t, Exceptional x t → area (Only x t) ≤ F
  /-- 038: caps with one fixed selection that misses exactly one base -/
  selection : ∀ S : Finset V, area {p | p ∈ One x ∧ cap x p = S} ≤ F
  /-- the caps that miss a given base have area `3/√2 - 2` -/
  miss : ∀ t ∈ bases (orthGraph x), area {p | ∀ a ∈ t, a ∉ cap x p} ≤ 3 / √2 - 2

/-- The one-miss bound of 039b (twelve to sixteen bases) and 039i (seventeen). -/
noncomputable def lower (T : ℕ) : ℝ := if T = 12 then 574874 / 1000000 else if T = 13 then 462477 / 1000000 else if T = 14 then 351253 / 1000000 else if T = 15 then 240898 / 1000000 else
  if T = 16 then 131203 / 1000000 else 419 / 10000

/-- Selections of caps that generate, and the bases they miss. -/
noncomputable def selections (x : V → E) : Finset (Finset V) := {S | ∃ p ∈ Good x, cap x p = S}
noncomputable def misses (x : V → E) : Finset (Finset V) := {t ∈ bases (orthGraph x) | ∃ p ∈ Good x, p ∈ Only x t}

/-- As `LimitedExceptional.generated`, for the selection itself: it generates if the missed base is not exceptional. -/
theorem self (O : Theorem107zzk) (rc : RayCritical x) (n30 : Fintype.card V ≤ 30) {t : Finset V} (nex : ¬Exceptional x t) (tB : t ∈ bases (orthGraph x)) {S : Finset V} (ind : Indep x S) (hit : ∀ s ∈ bases (orthGraph x), s ≠ t → ∃ a ∈ s, a ∈ S) : reached x (S : Set V) = Set.univ := by
  have miss := PrescribedRay.missed rc.ks ind hit
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := card_eq_three.1 (mem_bases.1 tB).2
  have d := (mem_bases.1 tB).1
  have f : OneFailure.IsOneFailure (orthGraph x) (S : Set V) ![a, b, c] := by
    refine ⟨fun i j ij => ?_, fun p hp q hq => not_adj ind hp hq, fun i => ?_, fun p q r h => ?_⟩
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | (refine d _ ?_ _ ?_ ?_ <;> simp [ab, ac, bc, ab.symm, ac.symm, bc.symm])
    · fin_cases i
      exacts [miss a (by simp), miss b (by simp), miss c (by simp)]
    · have B := base_mk h.1 h.2.1 h.2.2
      by_cases e : ({p, q, r} : Finset V) = {a, b, c}
      · refine Or.inr (Or.inr (Or.inr fun i => ?_))
        have : (![a, b, c] : Fin 3 → V) i ∈ ({p, q, r} : Finset V) := by rw [e]; fin_cases i <;> simp
        simpa using this
      · obtain ⟨z, h1, h2⟩ := hit _ B e
        simp only [mem_insert, mem_singleton] at h1
        rcases h1 with rfl | rfl | rfl
        exacts [Or.inl h2, Or.inr (Or.inl h2), Or.inr (Or.inr (Or.inl h2))]
  refine (O V x (S : Set V) _ rc n30 f).resolve_right fun k => ?_
  obtain ⟨-, one, three, -⟩ := k
  refine nex ⟨tB, fun z hz => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, (![a, b, c] : Fin 3 → V) i = z := by
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  refine ⟨?_, ?_⟩
  · have h : mul (orthGraph x) ((![a, b, c] : Fin 3 → V) i) = OneFailure.mult (orthGraph x) ((![a, b, c] : Fin 3 → V) i) := by
      unfold OneFailure.mult mul SixResidual.times
      rw [← Set.ncard_coe_finset]
      exact congrArg Set.ncard (by ext t; simp [TwoThreefold.bases, SimpleGraph.mem_cliqueFinset_iff])
    rw [h]; exact one i
  · have h := three i
    rw [← h, ← Set.ncard_coe_finset]; exact congrArg Set.ncard (by ext w; simp)

/-- A cap that misses only `t`, not exceptional, generates. -/
theorem good_of (O : Theorem107zzk) (rc : RayCritical x) (n30 : Fintype.card V ≤ 30) {t : Finset V} (ht : t ∈ bases (orthGraph x)) (nex : ¬Exceptional x t) {p : Pole} (hp : p ∈ Only x t) : p ∈ Good x := by
  refine ⟨⟨t, ht, hp⟩, ?_⟩
  have ind := cap_indep rc.ks.ne_zero p
  exact self O rc n30 nex ht ind hp.2

/-- **The area of the generating caps**, and the numbers of selections and of missed bases. -/
theorem good_area (O : Theorem107zzk) (rc : RayCritical x) (n30 : Fintype.card V ≤ 30) {a : ℝ} (A : Areas x a) {e : ℕ} (he : #{t ∈ bases (orthGraph x) | Exceptional x t} ≤ e) :
    a - e * F < area (Good x) ∧ area (Good x) ≤ #(selections x) * F ∧ area (Good x) ≤ #(misses x) * (3 / √2 - 2) := by
  refine ⟨?_, ?_, ?_⟩
  · have sub : One x ⊆ Good x ∪ ⋃ t ∈ ({t ∈ bases (orthGraph x) | Exceptional x t} : Finset (Finset V)), Only x t := fun p ⟨t, ht, hp⟩ => by
      by_cases ex : Exceptional x t
      · exact Or.inr (Set.mem_biUnion (x := t) (mem_coe.2 (mem_filter.2 ⟨ht, ex⟩)) hp)
      · exact Or.inl (good_of O rc n30 ht ex hp)
    have h1 := (area_mono sub).trans ((area_union _ _).trans (add_le_add_right (area_biUnion _ _) _))
    have h2 : ∑ t ∈ bases (orthGraph x) with Exceptional x t, area (Only x t) ≤ e * F := by
      refine (sum_le_sum fun t ht => A.exceptional t (mem_filter.1 ht).2).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (by unfold F; norm_num)
    have := A.one; linarith
  · have sub : Good x ⊆ ⋃ S ∈ selections x, {p | p ∈ One x ∧ cap x p = S} := fun p hp =>
      Set.mem_biUnion (x := cap x p) (mem_coe.2 (mem_filter.2 ⟨mem_univ _, p, hp, rfl⟩)) ⟨hp.1, rfl⟩
    refine (area_mono sub).trans ((area_biUnion _ _).trans ((sum_le_sum fun S _ => A.selection S).trans ?_))
    rw [sum_const, nsmul_eq_mul]
  · have sub : Good x ⊆ ⋃ t ∈ misses x, {p | ∀ a ∈ t, a ∉ cap x p} := fun p hp => by
      obtain ⟨t, ht, k⟩ := hp.1
      exact Set.mem_biUnion (x := t) (mem_coe.2 (mem_filter.2 ⟨ht, p, hp, k⟩)) k.1
    refine (area_mono sub).trans ((area_biUnion _ _).trans ((sum_le_sum fun t ht => A.miss t (mem_filter.1 ht).1).trans ?_))
    rw [sum_const, nsmul_eq_mul]
    exact le_rfl

/-- The table: bases, area, selections, possible misses. -/
def table : List (ℕ × ℚ × ℕ × ℕ) := [(12, 513285 / 1000000, 26, 5), (13, 400888 / 1000000, 20, 4), (14, 289664 / 1000000, 15, 3), (15, 199839 / 1000000, 10, 2), (16, 90144 / 1000000, 5, 1), (17, 841 / 1000000, 1, 1)]

/-- **The theorem of 064fb, with its table.** -/
theorem rows (O : Theorem107zzk) (M : AtMost) (rc : RayCritical x) (n30 : Fintype.card V ≤ 30) (A : Areas x (lower #(bases (orthGraph x)))) :
    ∀ r ∈ table, #(bases (orthGraph x)) = r.1 → (r.2.1 : ℝ) < area (Good x) ∧ r.2.2.1 ≤ #(selections x) ∧ r.2.2.2 ≤ #(misses x) := by
  obtain ⟨m3, m2⟩ := M V x rc n30
  have s1 : 1.41421 < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have d0 : 3 / √2 - 2 < 0.12133 := by
    have : 3 / √2 < 2.12133 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  intro r hr T
  have fin : ∀ {e : ℕ} {g : ℚ} {s m : ℕ}, #{t ∈ bases (orthGraph x) | Exceptional x t} ≤ e → (g : ℝ) ≤ lower #(bases (orthGraph x)) - e * F → ((s : ℝ) - 1) * F ≤ g → ((m : ℝ) - 1) * 0.12133 ≤ g →
      (g : ℝ) < area (Good x) ∧ s ≤ #(selections x) ∧ m ≤ #(misses x) := fun {e g s m} he h1 h2 h3 => by
    obtain ⟨g1, g2, g3⟩ := good_area O rc n30 A he
    have F0 : 0 < F := by unfold F; norm_num
    refine ⟨by linarith, ?_, ?_⟩
    · have : ((s : ℝ) - 1) * F < #(selections x) * F := by linarith
      have := lt_of_mul_lt_mul_right this F0.le
      have : (s : ℝ) < #(selections x) + 1 := by linarith
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    · have q : (#(misses x) : ℝ) * (3 / √2 - 2) ≤ #(misses x) * 0.12133 := mul_le_mul_of_nonneg_left d0.le (Nat.cast_nonneg _)
      have : ((m : ℝ) - 1) * 0.12133 < #(misses x) * 0.12133 := by linarith
      have := lt_of_mul_lt_mul_right this (by norm_num)
      have : (m : ℝ) < #(misses x) + 1 := by linarith
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at T ⊢
  · exact fin m3 (by rw [T]; unfold lower F; norm_num) (by unfold F; norm_num) (by norm_num)
  · exact fin m3 (by rw [T]; unfold lower F; norm_num) (by unfold F; norm_num) (by norm_num)
  · exact fin m3 (by rw [T]; unfold lower F; norm_num) (by unfold F; norm_num) (by norm_num)
  · exact fin (m2 (by omega)) (by rw [T]; unfold lower F; norm_num) (by unfold F; norm_num) (by norm_num)
  · exact fin (m2 (by omega)) (by rw [T]; unfold lower F; norm_num) (by unfold F; norm_num) (by norm_num)
  · exact fin (m2 (by omega)) (by rw [T]; unfold lower F; norm_num) (by unfold F; norm_num) (by norm_num)

/-- **Through seventeen bases** one ordinary cap misses exactly one base and generates every ray. -/
theorem generates (O : Theorem107zzk) (M : AtMost) (T12 : TwoInteriors.TwelveBases) (rc : RayCritical x) (n30 : Fintype.card V ≤ 30) (T17 : #(bases (orthGraph x)) ≤ 17) (A : Areas x (lower #(bases (orthGraph x)))) : (Good x).Nonempty := by
  have T := T12 V x rc.ks n30
  have R := rows O M rc n30 A
  have pos : 0 < area (Good x) := by
    have : ∃ r ∈ table, #(bases (orthGraph x)) = r.1 ∧ (0 : ℚ) < r.2.1 := by
      generalize #(bases (orthGraph x)) = n at T T17
      interval_cases n <;> decide +kernel
    obtain ⟨r, h1, h2, h3⟩ := this
    have := (R r h1 h2).1
    have : (0 : ℝ) < r.2.1 := by exact_mod_cast h3
    linarith
  by_contra k
  rw [Set.not_nonempty_iff_eq_empty] at k
  rw [k, area] at pos; simp at pos
end GeneratingCap
