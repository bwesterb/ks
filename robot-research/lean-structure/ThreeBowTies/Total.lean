import ThreeBowTies.Costs

/-!
# The whole count

From `CentreDegrees.Count`, for `Fam s G x`.
-/

open Classical TriangleRules

namespace ThreeBowTies

open EndPrices CentreDegrees
open WeightedWinners hiding wt wt_pos cost pr
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E}

/-- The number of centres with `m = a` and `q = b`. -/
noncomputable def cl (G : SimpleGraph V) (a b : ℕ) : ℕ :=
  ({v | IsShared G v ∧ mm G v = a ∧ qq G v = b} : Finset V).card

/-- Pairs of a centre of degree two with at most one CC and a private neighbour with four or more. -/
noncomputable def heavy (G : SimpleGraph V) : ℕ :=
  ∑ u with Str4 G u, {v ∈ partners G u | ¬IsShared G v ∧ 4 ≤ mm G v}.card

namespace Fam
variable {s : ℕ} (S : Fam s G x)
include S

/-- A sum over the centres of a function of `m` and `q`: nine classes. -/
lemma classes {R : Type} [CommSemiring R] (F : ℕ → ℕ → R) : ∑ v with IsShared G v, F (mm G v) (qq G v) =
    cl G 0 0 * F 0 0 + cl G 1 0 * F 1 0 + cl G 1 1 * F 1 1 + cl G 2 0 * F 2 0 + cl G 2 1 * F 2 1 + cl G 2 2 * F 2 2 +
      cl G 3 0 * F 3 0 + cl G 3 1 * F 3 1 + cl G 4 0 * F 4 0 := by
  have e : ∀ a b, (cl G a b : R) * F a b =
      ∑ v with IsShared G v, if mm G v = a ∧ qq G v = b then F a b else 0 := fun a b => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]; rfl
  simp only [e, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v hv => ?_
  have k := Fam.kk_shared S (Finset.mem_filter.1 hv).2
  have q := Fam.qq_le' S v
  have m4 : mm G v ≤ 4 := by unfold kk at k; omega
  have q2 : qq G v ≤ 2 := by unfold kk at k; omega
  have sum : mm G v + qq G v ≤ 4 := by unfold kk at k; omega
  generalize mm G v = m at *
  generalize qq G v = r at *
  interval_cases m <;> interval_cases r <;> first | omega | simp

/-- The ends at the strong centres. -/
lemma sum_j7 : ∑ v with ¬IsShared G v, j7 G v = 3 * cl G 3 0 + 2 * cl G 3 1 := by
  have h : ∑ v with ¬IsShared G v, {u ∈ partners G v | Str7 G u}.card =
      ∑ u with Str7 G u, {v ∈ partners G u | ¬IsShared G v}.card := by
    convert sum_ends (G := G) (fun v => ¬IsShared G v) (Str7 G)
  have h2 : ∑ u with Str7 G u, {v ∈ partners G u | ¬IsShared G v}.card =
      ∑ v with IsShared G v, if mm G v = 3 then 3 - qq G v else 0 := by
    rw [← Finset.sum_filter, Finset.filter_filter]
    refine Finset.sum_congr (by ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl) fun u hu => ?_
    have hu : Str7 G u := (Finset.mem_filter.1 hu).2
    have h := card_not (partners G u) (IsShared G)
    have e2 : (partners G u).card = 3 := hu.2
    have e1 : {v ∈ partners G u | IsShared G v}.card = qq G u := rfl
    omega
  unfold j7
  rw [h, h2]
  have := classes S (R := ℕ) (fun m q => if m = 3 then 3 - q else 0)
  simp at this; rw [this]; ring

lemma sum_j4 : ∑ v with ¬IsShared G v, j4 G v = ∑ u with Str4 G u, lt G u := by
  have h : ∑ v with ¬IsShared G v ∧ mm G v ≤ 3, {u ∈ partners G v | Str4 G u}.card =
      ∑ u with Str4 G u, {v ∈ partners G u | ¬IsShared G v ∧ mm G v ≤ 3}.card := by
    convert sum_ends (G := G) (fun v => ¬IsShared G v ∧ mm G v ≤ 3) (Str4 G)
  unfold lt
  rw [← h, ← Finset.filter_filter, Finset.sum_filter (fun v => mm G v ≤ 3)]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold j4
  split_ifs with h3 <;> simp [h3]

/-- The ends at the centres of degree two. -/
lemma sum_lt : ∑ u with Str4 G u, lt G u + heavy G = 2 * cl G 2 0 + cl G 2 1 := by
  unfold heavy
  rw [← Finset.sum_add_distrib]
  have h2 : ∑ u with Str4 G u, (lt G u + {v ∈ partners G u | ¬IsShared G v ∧ 4 ≤ mm G v}.card) =
      ∑ v with IsShared G v, if mm G v = 2 ∧ qq G v ≤ 1 then 2 - qq G v else 0 := by
    rw [← Finset.sum_filter, Finset.filter_filter]
    refine Finset.sum_congr (by ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl) fun u hu => ?_
    have hu : Str4 G u := (Finset.mem_filter.1 hu).2
    have h := card_not (partners G u) (IsShared G)
    have e2 : (partners G u).card = 2 := hu.2.1
    have e1 : {v ∈ partners G u | IsShared G v}.card = qq G u := rfl
    have e3 : {v ∈ partners G u | ¬IsShared G v ∧ mm G v ≤ 3}.card + {v ∈ partners G u | ¬IsShared G v ∧ 4 ≤ mm G v}.card =
        {v ∈ partners G u | ¬IsShared G v}.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun v h1 h2 => by
        have := (Finset.mem_filter.1 h1).2.2; have := (Finset.mem_filter.1 h2).2.2; omega)]
      congr 1; ext v
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact ⟨h.1, h.2.1⟩
      · intro h
        rcases Nat.lt_or_ge (mm G v) 4 with h' | h'
        · exact Or.inl ⟨h.1, h.2, by omega⟩
        · exact Or.inr ⟨h.1, h.2, h'⟩
    change {v ∈ partners G u | ¬IsShared G v ∧ mm G v ≤ 3}.card + _ = _
    omega
  rw [h2]
  have := classes S (R := ℕ) (fun m q => if m = 2 ∧ q ≤ 1 then 2 - q else 0)
  simp at this; rw [this]; ring

/-- **The whole count**, with gains `g` at the private rays. -/
theorem total {Tr : V → V → Prop} (hT : IsTreat G x Tr) {g : V → ℝ}
    (hg : ∀ v, ¬IsShared G v → cost G x Tr v ≤ bnd G Tr v - g v) :
    (10:ℝ) ^ 7 + ∑ v with ¬IsShared G v, g v ≤ (33 - 2 * s) * (311049 - 2 * 26240) +
      26240 * ((2 * numExtra G : ℕ) - (∑ v with IsShared G v, mm G v : ℕ)) - 258569 / 2 * (lack G : ℝ)
      + 68151 / 2 * (3 * cl G 3 0 + 2 * cl G 3 1 : ℕ) - 16333 / 2 * (2 * cl G 2 0 + cl G 2 1 : ℕ) + 16333 / 2 * (heavy G : ℝ)
      - 43649 / 2 * (∑ v with ¬IsShared G v, chosenBy G Tr v : ℕ)
      + 64285 / 2 * (({v | ¬IsShared G v ∧ Treated Tr v} : Finset V).card : ℝ)
      + (234944 * (cl G 1 0 + cl G 1 1) + 469888 * (cl G 2 0 + cl G 2 1 + cl G 2 2) + 437737 * cl G 3 0 +
        481736 * cl G 3 1 + 622096 * cl G 4 0) := by
  have h0 := cost_total S Tr
  have h1 := Finset.sum_le_sum (s := Finset.univ.filter (IsShared G)) fun v hv =>
    cost_shared S hT (Finset.mem_filter.1 hv).2
  have h2 := Finset.sum_le_sum (s := Finset.univ.filter fun v => ¬IsShared G v) fun v hv => hg v (Finset.mem_filter.1 hv).2
  have c25 : ((Finset.univ.filter fun v => ¬IsShared G v).card : ℝ) = 33 - 2 * s := by
    have : (Finset.univ.filter fun v => ¬IsShared G v).card + 2 * s = 33 := by
      convert Fam.card_private S
    rw [eq_sub_iff_add_eq]; exact_mod_cast this
  have s1 : ∑ v with IsShared G v, bndS G v = (234944 * (cl G 1 0 + cl G 1 1) + 469888 * (cl G 2 0 + cl G 2 1 + cl G 2 2) +
      437737 * cl G 3 0 + 481736 * cl G 3 1 + 622096 * cl G 4 0) - 45076 * (∑ u with Str4 G u, lt G u : ℕ) := by
    unfold bndS
    rw [Finset.sum_sub_distrib]
    congr 1
    · have := classes S (R := ℝ) (fun m q => if m = 1 then (234944 : ℝ) else if m = 2 then (469888 : ℝ) else
        if m = 3 then (if q = 0 then (437737 : ℝ) else 481736) else if m = 4 then (622096 : ℝ) else 0)
      simp at this; rw [this]; ring
    · rw [← Finset.sum_filter, Finset.filter_filter, ← Finset.mul_sum]
      push_cast
      congr 2
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have e2 : (∑ v with ¬IsShared G v, (mm G v : ℝ)) =
      ((2 * numExtra G : ℕ) : ℝ) - ((∑ v with IsShared G v, mm G v : ℕ) : ℝ) := by
    have h := Fam.sum_mm_split S
    rw [eq_sub_iff_add_eq, add_comm]
    exact_mod_cast h
  have s2 : ∑ v with ¬IsShared G v, bnd G Tr v = (33 - 2 * s) * (311049 - 2 * 26240) +
      26240 * ((2 * numExtra G : ℕ) - (∑ v with IsShared G v, mm G v : ℕ)) - 258569 / 2 * (lack G : ℝ)
      + 68151 / 2 * (∑ v with ¬IsShared G v, j7 G v : ℕ) + 73819 / 2 * (∑ v with ¬IsShared G v, j4 G v : ℕ)
      - 43649 / 2 * (∑ v with ¬IsShared G v, chosenBy G Tr v : ℕ)
      + 64285 / 2 * (({v | ¬IsShared G v ∧ Treated Tr v} : Finset V).card : ℝ) := by
    unfold bnd lack
    have ct : (({v | ¬IsShared G v ∧ Treated Tr v} : Finset V).card : ℝ) =
        ∑ v with ¬IsShared G v, if Treated Tr v then (1:ℝ) else 0 := by
      rw [← Finset.filter_filter, Finset.sum_boole]
    rw [← e2, ← c25, ct]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
      nsmul_eq_mul]
    push_cast; ring
  have s3 := sum_lt S
  have s3 : ((∑ u with Str4 G u, lt G u : ℕ) : ℝ) + heavy G = (2 * cl G 2 0 + cl G 2 1 : ℕ) := by exact_mod_cast s3
  rw [Finset.sum_sub_distrib, s2, sum_j7 S, sum_j4 S] at h2
  rw [s1] at h1
  linarith

end Fam

end ThreeBowTies
