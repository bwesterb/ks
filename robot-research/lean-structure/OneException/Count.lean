import OneException.Repair
import TenRequired.Plug
import ThreeSquares.Main

/-!
# Counting rays when the exposed bases are independent (math-model 041b, sections 2 and 3)

`K` is a set of bases closed under `G`; `K = T` gives the theorem, smaller `K` the statement on components.
Equation (2) of the text enters only through its trace (a count) and its value at `h` (the sum of squared cosines over a base).
-/

open Classical
open TriangleRules Exchange Cutting SharedDegree
open scoped InnerProductSpace

namespace OneException
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {h : V}

/-! ### Sums over rays -/

/-- Two bases of the family share at most the ray `h`. -/
def Away (F : Finset (Finset V)) (h : V) : Prop := ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∀ v ∈ A, v ∈ B → v = h

theorem sum_away {F : Finset (Finset V)} (hF : Away F h) (f : V → ℝ) :
    ∑ A ∈ F, ∑ v ∈ A, f v = ∑ v ∈ (Partial.raysOf F).erase h, f v + (marked F h).card * f h := by
  have h1 : ∀ A ∈ F, ∑ v ∈ A, f v = ∑ v ∈ A.erase h, f v + if h ∈ A then f h else 0 := fun A _ => by
    split_ifs with e
    · rw [Finset.sum_erase_add _ _ e]
    · rw [Finset.erase_eq_of_notMem e, add_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v; simp only [Finset.mem_biUnion, Finset.mem_erase, mem_rays]
    exact ⟨fun ⟨A, hA, n, hv⟩ => ⟨n, A, hA, hv⟩, fun ⟨n, A, hA, hv⟩ => ⟨A, hA, n, hv⟩⟩
  · intro A hA B hB n
    refine Finset.disjoint_left.2 fun v hv hv' => (Finset.mem_erase.1 hv).1 ?_
    exact hF A hA B hB n v (Finset.mem_erase.1 hv).2 (Finset.mem_erase.1 hv').2

/-- The rays of `Z` other than `h` that are not in `Y`, minus the rays of `Y` that are not in `Z`. -/
theorem sum_diff {Z Y : Finset (Finset V)} (hZ : Away Z h) (hY : Away Y h) (hh : ∀ A ∈ Y, h ∉ A) (f : V → ℝ) :
    ∑ v ∈ (Partial.raysOf Z).erase h \ Partial.raysOf Y, f v - ∑ v ∈ Partial.raysOf Y \ Partial.raysOf Z, f v +
      (marked Z h).card * f h = ∑ A ∈ Z, ∑ v ∈ A, f v - ∑ A ∈ Y, ∑ v ∈ A, f v := by
  have hY0 : marked Y h = ∅ := Finset.filter_eq_empty_iff.2 fun A hA => hh A hA
  have hhY : h ∉ Partial.raysOf Y := fun e => by obtain ⟨A, hA, h1⟩ := mem_rays.1 e; exact hh A hA h1
  rw [sum_away hZ, sum_away hY, hY0, Finset.erase_eq_of_notMem hhY]
  have e1 := Finset.sum_sdiff_eq_sub (f := f) (Finset.inter_subset_left (s₁ := (Partial.raysOf Z).erase h) (s₂ := Partial.raysOf Y))
  have e2 := Finset.sum_sdiff_eq_sub (f := f) (Finset.inter_subset_left (s₁ := Partial.raysOf Y) (s₂ := Partial.raysOf Z))
  rw [Finset.sdiff_inter_self_left] at e1 e2
  have e3 : (Partial.raysOf Z).erase h ∩ Partial.raysOf Y = Partial.raysOf Y ∩ Partial.raysOf Z := by
    ext v; simp only [Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun H => ⟨H.2, H.1.2⟩, fun H => ⟨⟨fun e => hhY (e ▸ H.1), H.2⟩, H.1⟩⟩
  rw [e1, e2, e3]; simp; ring

/-! ### Squared cosines -/

theorem cosSq_nonneg (v : V) : 0 ≤ cosSq x h v := by unfold cosSq; positivity

theorem cosSq_self (hx : IsRays x) (v : V) : cosSq x v v = 1 := by
  unfold cosSq
  have := norm_ne_zero_iff.2 (hx.ne_zero v)
  rw [real_inner_self_eq_norm_sq]; field_simp

theorem cosSq_eq_zero (hx : IsRays x) {v : V} : cosSq x h v = 0 ↔ ⟪x h, x v⟫_ℝ = 0 := by
  unfold cosSq
  have h1 := norm_ne_zero_iff.2 (hx.ne_zero v)
  have h2 := norm_ne_zero_iff.2 (hx.ne_zero h)
  rw [div_eq_zero_iff]
  constructor
  · rintro (e | e)
    · exact pow_eq_zero_iff two_ne_zero |>.1 e
    · exact absurd e (by positivity)
  · intro e; left; rw [e]; norm_num

theorem cosSq_lt_one (hx : IsRays x) {v : V} (n : v ≠ h) : cosSq x h v < 1 := by
  unfold cosSq
  have h1 := norm_pos_iff.2 (hx.ne_zero v)
  have h2 := norm_pos_iff.2 (hx.ne_zero h)
  rw [div_lt_one (by positivity), ← mul_pow]
  refine sq_lt_sq.2 ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ ‖x h‖ * ‖x v‖)]
  refine lt_of_le_of_ne (abs_real_inner_le_norm _ _) fun e => ?_
  have := (abs_real_inner_div_norm_mul_norm_eq_one_iff (x h) (x v)).1 (by
    rw [abs_div, e, abs_of_nonneg (by positivity : 0 ≤ ‖x h‖ * ‖x v‖), div_self (by positivity)])
  obtain ⟨-, r, -, hr⟩ := this
  exact hx.not_parallel h v n.symm r hr

theorem cosSq_base (hx : IsRays x) {A : Finset V} (hA : IsBase x A) : ∑ v ∈ A, cosSq x h v = 1 := by
  obtain ⟨a, b, c, ⟨n1, o1⟩, ⟨n2, o2⟩, ⟨n3, o3⟩, rfl⟩ := SimpleGraph.is3Clique_iff.1 hA
  rw [Finset.sum_insert (by simp [n1, n2]), Finset.sum_pair n3, ← add_assoc]
  exact ThreeSquares.baseSum _ _ _ _ ⟨hx.ne_zero a, hx.ne_zero b, hx.ne_zero c, o1, o2, o3⟩ (hx.ne_zero h)

/-! ### The two sides -/

/-- The two independence hypotheses, without a bound on the number of rays. -/
structure Indep (x : V → E) (T : Finset (Finset V)) (h : V) : Prop extends Setup x T h where
  indep : ExposedIndependent (ordGraph h) T
  indep' : ExposedIndependent (ordGraph h) (unmarked T h)

theorem Tight.toIndep (S : Tight x T h) : Indep x T h := ⟨S.toSetup, S.indep, S.indep'⟩

theorem mem_free {A : Finset V} : A ∈ free T h ↔ A ∈ T ∧ Exposed (ordGraph h) (unmarked T h) A := by simp [free]
theorem mem_Y {A : Finset V} : A ∈ sideY T h ↔ A ∈ free T h ∧ ∃ B ∈ T, (ordGraph h).Adj A B := by simp [sideY]
theorem mem_Z {A : Finset V} : A ∈ sideZ T h ↔ A ∈ T ∧ A ∉ free T h := by simp [sideZ]
theorem free_unmarked {A : Finset V} (hA : A ∈ free T h) : A ∈ unmarked T h := (mem_free.1 hA).2.1
theorem Y_sub : sideY T h ⊆ free T h := Finset.filter_subset _ _

/-- `K` is a union of components of `G`. -/
def Closed (T K : Finset (Finset V)) (h : V) : Prop := K ⊆ T ∧ ∀ A ∈ K, ∀ B ∈ T, (ordGraph h).Adj A B → B ∈ K

theorem closed_self : Closed T T h := ⟨subset_rfl, fun _ _ _ hB _ => hB⟩

namespace Indep
variable (S : Indep x T h)
include S

theorem Z_exposed {A : Finset V} (hA : A ∈ sideZ T h) : Exposed (ordGraph h) T A := by
  obtain ⟨h1, h2⟩ := mem_Z.1 hA
  by_cases e : h ∈ A
  · exact S.exposed_marked h1 e
  · exact (S.exposed_unmarked h1 e).resolve_right fun e' => h2 (mem_free.2 ⟨h1, e'⟩)

theorem Z_away : Away (sideZ T h) h := fun A hA B hB n v hv hv' => by
  by_contra e
  exact S.indep A B (S.Z_exposed hA) (S.Z_exposed hB) ⟨n, v, e, hv, hv'⟩

theorem free_disj {A B : Finset V} (hA : A ∈ free T h) (hB : B ∈ free T h) (n : A ≠ B) {v : V} (hv : v ∈ A) : v ∉ B := fun hv' =>
  S.indep' A B (mem_free.1 hA).2 (mem_free.1 hB).2 ⟨n, v, fun e => (mem_unmarked.1 (free_unmarked hA)).2 (e ▸ hv), hv, hv'⟩

theorem Y_away : Away (sideY T h) h := fun _ hA _ hB n _ hv hv' => absurd hv' (S.free_disj (Y_sub hA) (Y_sub hB) n hv)

theorem Z_nbr {A B : Finset V} (hA : A ∈ sideZ T h) (hB : B ∈ T) (e : (ordGraph h).Adj A B) : B ∈ sideY T h := by
  have : B ∈ free T h := by
    by_contra h1; exact S.indep A B (S.Z_exposed hA) (S.Z_exposed (mem_Z.2 ⟨hB, h1⟩)) e
  exact mem_Y.2 ⟨this, A, (mem_Z.1 hA).1, e.symm⟩

theorem free_nbr {A B : Finset V} (hA : A ∈ free T h) (hB : B ∈ T) (e : (ordGraph h).Adj A B) : B ∈ sideZ T h :=
  mem_Z.2 ⟨hB, fun h1 => S.indep' A B (mem_free.1 hA).2 (mem_free.1 h1).2 e⟩

theorem Y_not_exposed {A : Finset V} (hA : A ∈ sideY T h) : ¬Exposed (ordGraph h) T A := fun h1 => by
  obtain ⟨h2, B, hB, e⟩ := mem_Y.1 hA
  exact S.indep A B h1 (S.Z_exposed (S.free_nbr h2 hB e)) e

/-- A maximum matching of `G` sends `Y` into the matched part of `Z`. -/
theorem Y_le {K M : Finset (Finset V)} (hK : Closed T K h) (hM : IsMax (ordGraph h) T M) :
    (sideY T h ∩ K).card ≤ ((sideZ T h ∩ K).filter fun A => A ∈ M).card := by
  obtain ⟨m, hm⟩ := hM.2.1
  have hYM : ∀ A ∈ sideY T h ∩ K, A ∈ M := fun A hA =>
    mem_of_not_exposed (mem_free.1 (Y_sub (Finset.mem_inter.1 hA).1)).1 (S.Y_not_exposed (Finset.mem_inter.1 hA).1) hM
  refine Finset.card_le_card_of_injOn m (fun A hA => ?_) fun A hA B hB e => ?_
  · obtain ⟨h1, h2, -⟩ := hm A (hYM A hA)
    obtain ⟨h3, h4⟩ := Finset.mem_inter.1 hA
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_inter.2 ⟨S.free_nbr (Y_sub h3) (hM.1 h1) h2, hK.2 A h4 _ (hM.1 h1) h2⟩, h1⟩)
  · rw [← (hm A (hYM A hA)).2.2, e, (hm B (hYM B hB)).2.2]

/-- A maximum matching of `G'` sends the unmarked part of `Z` into the matched part of `Y`. -/
theorem X_le {K M : Finset (Finset V)} (hK : Closed T K h) (hM : IsMax (ordGraph h) (unmarked T h) M) :
    ((sideZ T h ∩ K).filter fun A => h ∉ A).card ≤ ((sideY T h ∩ K).filter fun A => A ∈ M).card := by
  obtain ⟨m, hm⟩ := hM.2.1
  have hYM : ∀ A ∈ (sideZ T h ∩ K).filter fun A => h ∉ A, A ∈ M := fun A hA => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hA
    obtain ⟨h3, h4⟩ := mem_Z.1 (Finset.mem_inter.1 h1).1
    exact mem_of_not_exposed (mem_unmarked.2 ⟨h3, h2⟩) (fun e => h4 (mem_free.2 ⟨h3, e⟩)) hM
  refine Finset.card_le_card_of_injOn m (fun A hA => ?_) fun A hA B hB e => ?_
  · obtain ⟨h1, h2, -⟩ := hm A (hYM A hA)
    obtain ⟨h3, h4⟩ := Finset.mem_inter.1 (Finset.mem_filter.1 hA).1
    have h5 := unmarked_sub (hM.1 h1)
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_inter.2 ⟨S.Z_nbr h3 h5 h2, hK.2 A h4 _ h5 h2⟩, h1⟩)
  · rw [← (hm A (hYM A hA)).2.2, e, (hm B (hYM B hB)).2.2]

/-- `δ ≥ 1`. -/
theorem Y_lt {K : Finset (Finset V)} (hK : Closed T K h) (hne : (sideZ T h ∩ K).Nonempty) :
    (sideY T h ∩ K).card + 1 ≤ (sideZ T h ∩ K).card := by
  obtain ⟨A, hA⟩ := hne
  obtain ⟨-, M, hM, hAM⟩ := S.Z_exposed (Finset.mem_inter.1 hA).1
  exact (S.Y_le hK hM).trans_lt (Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h1 => hAM (Finset.mem_filter.1 (h1 hA)).2⟩)

/-- `g ≥ 1`. -/
theorem X_lt {K : Finset (Finset V)} (hK : Closed T K h) (hne : (sideY T h ∩ K).Nonempty) :
    ((sideZ T h ∩ K).filter fun A => h ∉ A).card + 1 ≤ (sideY T h ∩ K).card := by
  obtain ⟨A, hA⟩ := hne
  obtain ⟨-, -, M, hM, hAM⟩ := mem_free.1 (Y_sub (Finset.mem_inter.1 hA).1)
  exact (S.X_le hK hM).trans_lt (Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h1 => hAM (Finset.mem_filter.1 (h1 hA)).2⟩)

theorem Z_of_Y {K : Finset (Finset V)} (hK : Closed T K h) (hne : (sideY T h ∩ K).Nonempty) : (sideZ T h ∩ K).Nonempty := by
  obtain ⟨A, hA⟩ := hne
  obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hA
  obtain ⟨h3, B, hB, e⟩ := mem_Y.1 h1
  exact ⟨B, Finset.mem_inter.2 ⟨S.free_nbr h3 hB e, hK.2 A h2 B hB e⟩⟩

omit S in
theorem Z_split (K : Finset (Finset V)) :
    ((sideZ T h ∩ K).filter fun A => h ∉ A).card + (marked (sideZ T h ∩ K) h).card = (sideZ T h ∩ K).card := by
  unfold marked; rw [add_comm]; exact Finset.card_filter_add_card_filter_not _

/-- The trace of equation (2) of the text, and its value at `h`. -/
theorem frame {K : Finset (Finset V)} (hK : Closed T K h) :
    let P := (Partial.raysOf (sideZ T h ∩ K)).erase h \ Partial.raysOf (sideY T h ∩ K)
    let Q := Partial.raysOf (sideY T h ∩ K) \ Partial.raysOf (sideZ T h ∩ K)
    (P.card : ℝ) - Q.card + (marked (sideZ T h ∩ K) h).card = 3 * ((sideZ T h ∩ K).card - (sideY T h ∩ K).card) ∧
    ∑ p ∈ P, cosSq x h p - ∑ q ∈ Q, cosSq x h q + (marked (sideZ T h ∩ K) h).card = (sideZ T h ∩ K).card - (sideY T h ∩ K).card := by
  have hZ : Away (sideZ T h ∩ K) h := fun A hA B hB => S.Z_away A (Finset.mem_inter.1 hA).1 B (Finset.mem_inter.1 hB).1
  have hY : Away (sideY T h ∩ K) h := fun A hA B hB => S.Y_away A (Finset.mem_inter.1 hA).1 B (Finset.mem_inter.1 hB).1
  have hh : ∀ A ∈ sideY T h ∩ K, h ∉ A := fun A hA => (mem_unmarked.1 (free_unmarked (Y_sub (Finset.mem_inter.1 hA).1))).2
  have KT : ∀ {F}, ∀ A ∈ F ∩ K, A ∈ T := fun A hA => hK.1 (Finset.mem_inter.1 hA).2
  constructor
  · have := sum_diff hZ hY hh fun _ => (1 : ℝ)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    have h3 : ∀ {F}, ∀ A ∈ F ∩ K, (A.card : ℝ) = 3 := fun A hA => by rw [S.three (KT A hA)]; norm_num
    rw [this, Finset.sum_congr rfl h3, Finset.sum_congr rfl h3]
    simp only [Finset.sum_const, nsmul_eq_mul]; ring
  · have := sum_diff hZ hY hh (cosSq x h)
    rw [cosSq_self S.rays, mul_one] at this
    rw [this, Finset.sum_congr rfl fun A hA => cosSq_base S.rays (S.base A (KT A hA)),
      Finset.sum_congr rfl fun A hA => cosSq_base S.rays (S.base A (KT A hA))]
    simp

/-- **Inequality (3)**: `|P| > 2 δ`. -/
theorem P_card {K : Finset (Finset V)} (hK : Closed T K h) (hne : (sideY T h ∩ K).Nonempty) :
    2 * (sideZ T h ∩ K).card + 1 ≤
      ((Partial.raysOf (sideZ T h ∩ K)).erase h \ Partial.raysOf (sideY T h ∩ K)).card + 2 * (sideY T h ∩ K).card := by
  obtain ⟨e1, e2⟩ := S.frame hK
  set P := (Partial.raysOf (sideZ T h ∩ K)).erase h \ Partial.raysOf (sideY T h ∩ K)
  set Q := Partial.raysOf (sideY T h ∩ K) \ Partial.raysOf (sideZ T h ∩ K) with hQ
  have h1 := S.X_lt hK hne
  have h2 := Z_split (T := T) (h := h) K
  have hP : 0 ≤ ∑ p ∈ P, cosSq x h p := Finset.sum_nonneg fun _ _ => cosSq_nonneg _
  have h3 : ((sideZ T h ∩ K).card : ℝ) + 1 ≤ (sideY T h ∩ K).card + (marked (sideZ T h ∩ K) h).card := by exact_mod_cast (by omega)
  have hQne : Q.Nonempty := by
    by_contra h4
    rw [Finset.not_nonempty_iff_eq_empty] at h4
    rw [h4, Finset.sum_empty] at e2
    linarith
  have h5 : ∑ q ∈ Q, cosSq x h q < Q.card := by
    have := Finset.sum_lt_sum_of_nonempty hQne fun q hq => cosSq_lt_one (h := h) S.rays (v := q) fun e => by
      obtain ⟨A, hA, hqA⟩ := mem_rays.1 (Finset.mem_sdiff.1 hq).1
      exact (mem_unmarked.1 (free_unmarked (Y_sub (Finset.mem_inter.1 hA).1))).2 (e ▸ hqA)
    simpa using this
  have : (2 * (sideZ T h ∩ K).card : ℝ) < P.card + 2 * (sideY T h ∩ K).card := by linarith
  have : 2 * (sideZ T h ∩ K).card < P.card + 2 * (sideY T h ∩ K).card := by exact_mod_cast this
  omega

omit S in
theorem Z_T : sideZ T h ∩ T = sideZ T h := Finset.inter_eq_left.2 Finset.sdiff_subset
omit S in
theorem Y_T : sideY T h ∩ T = sideY T h := Finset.inter_eq_left.2 fun _ hA => (mem_free.1 (Y_sub hA)).1

omit S in
theorem marked_Z : marked (sideZ T h) h = marked T h := by
  ext A; simp only [mem_marked, mem_Z]
  exact ⟨fun H => ⟨H.1.1, H.2⟩, fun H => ⟨⟨H.1, fun e => (mem_unmarked.1 (free_unmarked e)).2 H.2⟩, H.2⟩⟩

omit S in
theorem mem_P {p : V} : p ∈ sideP T h ↔ p ≠ h ∧ (∃ A ∈ sideZ T h, p ∈ A) ∧ ∀ A ∈ sideY T h, p ∉ A := by
  simp [sideP, mem_rays, and_assoc]
omit S in
theorem mem_Q {q : V} : q ∈ sideQ T h ↔ (∃ A ∈ sideY T h, q ∈ A) ∧ ∀ A ∈ sideZ T h, q ∉ A := by
  simp [sideQ, mem_rays]

/-- A ray of `P` lies in no base exposed in `G'`. -/
theorem P_free {p : V} (hp : p ∈ sideP T h) {A : Finset V} (hA : A ∈ free T h) : p ∉ A := fun hpA => by
  obtain ⟨h1, ⟨B, hB, hpB⟩, h2⟩ := mem_P.1 hp
  have n : B ≠ A := fun e => (mem_Z.1 hB).2 (e ▸ hA)
  exact h2 A (S.Z_nbr hB (mem_free.1 hA).1 ⟨n, p, h1, hpB, hpA⟩) hpA

theorem P_private {p : V} (hp : p ∈ sideP T h) {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) (h1 : p ∈ A) (h2 : p ∈ B) : A = B := by
  by_contra n
  have h3 := (mem_P.1 hp).1
  have hZ : ∀ C ∈ T, p ∈ C → C ∈ sideZ T h := fun C hC hpC => mem_Z.2 ⟨hC, fun e => S.P_free hp e hpC⟩
  exact h3 (S.Z_away A (hZ A hA h1) B (hZ B hB h2) n p h1 h2)

/-- **The count (4)** without a bound. -/
theorem rays_ge (hne : (sideY T h).Nonempty) : 1 + 3 * (free T h).card + (sideP T h).card ≤ (Partial.raysOf T).card := by
  have h1 := S.X_lt closed_self (K := T) (by rwa [Y_T])
  have h2 := S.Y_lt closed_self (K := T) (S.Z_of_Y closed_self (by rwa [Y_T]))
  have h3 := Z_split (T := T) (h := h) T
  rw [Z_T, Y_T] at *
  rw [marked_Z] at h3
  have hh : h ∈ Partial.raysOf T := by
    obtain ⟨A, hA⟩ := Finset.card_pos.1 (by omega : 0 < (marked T h).card)
    exact mem_rays.2 ⟨A, (mem_marked.1 hA).1, (mem_marked.1 hA).2⟩
  have hhf : h ∉ Partial.raysOf (free T h) := fun e => by
    obtain ⟨A, hA, h4⟩ := mem_rays.1 e; exact (mem_unmarked.1 (free_unmarked hA)).2 h4
  have hf : (Partial.raysOf (free T h)).card = 3 * (free T h).card := by
    unfold Partial.raysOf
    rw [Finset.card_biUnion (t := id) fun A hA B hB n => Finset.disjoint_left.2 fun v hv => S.free_disj hA hB n hv,
      Finset.sum_congr rfl fun A hA => (S.three (mem_free.1 hA).1 : (id A).card = 3)]
    simp [mul_comm]
  have hd : Disjoint (Partial.raysOf (free T h)) (sideP T h) := Finset.disjoint_left.2 fun v hv hv' => by
    obtain ⟨A, hA, h4⟩ := mem_rays.1 hv; exact S.P_free hv' hA h4
  have hd' : h ∉ Partial.raysOf (free T h) ∪ sideP T h := fun e =>
    (Finset.mem_union.1 e).elim hhf fun e => (mem_P.1 e).1 rfl
  rw [← hf, add_assoc, ← Finset.card_union_of_disjoint hd, add_comm, ← Finset.card_insert_of_notMem hd']
  refine Finset.card_le_card (Finset.insert_subset hh (Finset.union_subset (fun v hv => ?_) fun v hv => ?_))
  · obtain ⟨A, hA, h4⟩ := mem_rays.1 hv; exact mem_rays.2 ⟨A, (mem_free.1 hA).1, h4⟩
  · obtain ⟨-, ⟨A, hA, h4⟩, -⟩ := mem_P.1 hv; exact mem_rays.2 ⟨A, (mem_Z.1 hA).1, h4⟩

/-- No two bases share a ray other than `h`: at least 31 rays (math-model 036). -/
theorem no_edge (h0 : sideY T h = ∅) : 31 ≤ (Partial.raysOf T).card := by
  have hno : ∀ A ∈ T, ∀ B ∈ T, ¬(ordGraph h).Adj A B := fun A hA B hB e => by
    by_cases h1 : A ∈ free T h
    · have : A ∈ sideY T h := mem_Y.2 ⟨h1, B, hB, e⟩
      rw [h0] at this; simp at this
    · have := S.Z_nbr (mem_Z.2 ⟨hA, h1⟩) hB e
      rw [h0] at this; simp at this
  have hT : Away T h := fun A hA B hB n v hv hv' => by
    by_contra e; exact hno A hA B hB ⟨n, v, e, hv, hv'⟩
  have h11 : 11 ≤ T.card := by
    by_contra hlt
    obtain ⟨c, hc, h1⟩ := TenRequired.colourPrice x T S.rays S.base (by omega)
    obtain ⟨A, hA, h2⟩ := S.minimal.1 c hc
    obtain ⟨v, hv, h3⟩ := h1 A hA
    exact h2 v hv h3
  have h1 := sum_away hT fun _ => (1 : ℝ)
  rw [Finset.sum_congr rfl fun A hA => by rw [Finset.sum_const, S.three hA]] at h1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  have h2 : 3 * T.card = ((Partial.raysOf T).erase h).card + (marked T h).card := by
    have : ((3 * T.card : ℕ) : ℝ) = (((Partial.raysOf T).erase h).card + (marked T h).card : ℕ) := by push_cast; push_cast at h1; linarith
    exact_mod_cast this
  have h3 : (marked T h).card + (free T h).card ≤ T.card := by
    rw [← marked_Z, ← Finset.card_sdiff_add_card_eq_card (s := free T h) (t := T) (Finset.filter_subset _ _)]
    exact Nat.add_le_add_right (Finset.card_le_card (Finset.filter_subset _ _)) _
  have h4 := S.eight_free
  by_cases e : h ∈ Partial.raysOf T
  · have := Finset.card_erase_add_one e; omega
  · have h5 : (marked T h).card = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun A hA h6 => e (mem_rays.2 ⟨A, hA, h6⟩))
    rw [Finset.erase_eq_of_notMem e] at h2; omega

/-- **A private ray as the only remaining choice.**  `M` a maximum matching of `G`; the bases it leaves are one with the private
ray `p` and at most seven that share only `h`; then a colouring exists. -/
theorem finish {M L : Finset (Finset V)} (hM : IsMax (ordGraph h) T M) {p : V} (hp : p ∈ sideP T h) (hLT : L ⊆ T)
    (hL7 : L.card ≤ 7) (hL : ∀ A ∈ L, p ∉ A ∧ (∀ B ∈ T, ¬(ordGraph h).Adj A B) ∧ (h ∈ A → ⟪x p, x h⟫_ℝ = 0))
    (hrest : ∀ A ∈ T, A ∉ M → p ∈ A ∨ A ∈ L) : False := by
  have hph := (mem_P.1 hp).1
  obtain ⟨c, hc, hpc, h1⟩ := fixed S.rays S.base L hLT p (fun A hA => (hL A hA).1) hL7
  obtain ⟨c', hc', h3, -⟩ := S.repair (c := {v | v ∈ c ∧ v ≠ h}) subset_rfl hM.1 hM.2.1 (fun a ha b hb => hc a ha.1 b hb.1)
    (fun e => absurd rfl e.2) fun A hA hAM => by
      rcases hrest A hA hAM with h4 | h4
      · exact ⟨p, h4, ⟨hpc, hph⟩, fun C hC hpC => hAM (S.P_private hp hA (hM.1 hC) h4 hpC ▸ hC)⟩
      · obtain ⟨v, hv, hvc⟩ := h1 A h4
        have hvh : v ≠ h := fun e => by
          subst e; exact hc p hpc v hvc ⟨hph, (hL A h4).2.2 hv⟩
        refine ⟨v, hv, ⟨hvc, hvh⟩, fun C hC hvC => (hL A h4).2.1 C (hM.1 hC) ⟨fun e => hAM (e ▸ hC), v, hvh, hv, hvC⟩⟩
  obtain ⟨B, hB, h4⟩ := S.nocol hc'
  obtain ⟨v, hv, hvc⟩ := h3 B hB
  exact h4 v hv hvc

theorem Y_M {M : Finset (Finset V)} (hM : IsMax (ordGraph h) T M) {A : Finset V} (hA : A ∈ sideY T h) : A ∈ M :=
  mem_of_not_exposed (mem_free.1 (Y_sub hA)).1 (S.Y_not_exposed hA) hM

/-- `δ + b ≠ 1`. -/
theorem not_one (hne : (sideY T h).Nonempty) (h8 : (free T h).card ≤ 8) : (sideZ T h).card ≠ (sideY T h).card + 1 := fun h1 => by
  have h2 := S.P_card closed_self (K := T) (by rwa [Y_T])
  rw [Z_T, Y_T] at h2
  change _ ≤ (sideP T h).card + _ at h2
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < (sideP T h).card)
  obtain ⟨-, ⟨A, hA, hpA⟩, -⟩ := mem_P.1 hp
  obtain ⟨-, M, hM, hAM⟩ := S.Z_exposed hA
  have h3 := S.Y_le closed_self hM
  rw [Z_T, Y_T] at h3
  have h4 : (sideZ T h).erase A = (sideZ T h).filter fun A => A ∈ M := (Finset.eq_of_subset_of_card_le (fun B hB => by
    obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hB
    exact Finset.mem_erase.2 ⟨fun e => hAM (e ▸ h6), h5⟩) (by rw [Finset.card_erase_of_mem hA]; omega)).symm
  refine S.finish hM hp (L := free T h \ sideY T h) (fun B hB => (mem_free.1 (Finset.mem_sdiff.1 hB).1).1) ?_ (fun B hB => ?_)
    fun B hB hBM => ?_
  · have := Finset.card_sdiff_add_card_eq_card (Y_sub (T := T) (h := h))
    have := Finset.card_pos.2 hne
    omega
  · obtain ⟨h5, h6⟩ := Finset.mem_sdiff.1 hB
    exact ⟨S.P_free hp h5, fun C hC e => h6 (mem_Y.2 ⟨h5, C, hC, e⟩), fun e => absurd e (mem_unmarked.1 (free_unmarked h5)).2⟩
  · by_cases h5 : B ∈ free T h
    · exact Or.inr (Finset.mem_sdiff.2 ⟨h5, fun h6 => hBM (S.Y_M hM h6)⟩)
    · left
      by_cases e : B = A
      · exact e ▸ hpA
      · have : B ∈ (sideZ T h).erase A := Finset.mem_erase.2 ⟨e, mem_Z.2 ⟨hB, h5⟩⟩
        rw [h4] at this
        exact absurd (Finset.mem_filter.1 this).2 hBM

/-- Everything at 30 rays that is a number. -/
theorem numbers (hn : (Partial.raysOf T).card ≤ 30) : (sideY T h).Nonempty ∧ (Partial.raysOf T).card = 30 ∧ (free T h).card = 8 ∧
    (sideP T h).card = 5 ∧ (sideZ T h).card = (sideY T h).card + 2 ∧
    ((sideZ T h).filter fun A => h ∉ A).card + (marked T h).card = (sideZ T h).card ∧
    ((sideZ T h).filter fun A => h ∉ A).card + 1 ≤ (sideY T h).card := by
  have hne : (sideY T h).Nonempty := by
    by_contra e
    have := S.no_edge (Finset.not_nonempty_iff_eq_empty.1 e)
    omega
  have h1 := S.X_lt closed_self (K := T) (by rwa [Y_T])
  have h2 := S.Y_lt closed_self (K := T) (S.Z_of_Y closed_self (by rwa [Y_T]))
  have h3 := Z_split (T := T) (h := h) T
  have h4 := S.P_card closed_self (K := T) (by rwa [Y_T])
  rw [Z_T, Y_T] at h1 h2 h4
  rw [Z_T, marked_Z] at h3
  change _ ≤ (sideP T h).card + _ at h4
  have h5 := S.rays_ge hne
  have h6 := S.eight_free
  have h7 := S.not_one hne (by omega)
  refine ⟨hne, ?_, ?_, ?_, ?_, h3, h1⟩ <;> omega

end Indep

/-- **The main theorem.** -/
theorem thirtyRays : ThirtyRays := fun x T h S i1 i2 hn => by
  obtain ⟨-, h1, -, -, h2, h3, h4⟩ := Indep.numbers ⟨S, i1, i2⟩ hn
  exact ⟨h1, by omega⟩

end OneException
