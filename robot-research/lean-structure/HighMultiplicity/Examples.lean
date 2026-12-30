import HighMultiplicity.Main
import Exchange.Examples
import FlatBudget.Examples

/-!
# Controls

The 31 rays of Conway and Kochen with all their 17 bases (`L = 7`, `E = 20`).

* `critical_met`: all hypotheses of the main theorems can be met except the numbers `n`, `N`, with 31 different rays, ray critical, a ray in three or
  more bases.  (Systems on 29 or 30 rays are not known, so for the table itself this cannot be shown.)
* `uncolourable_needed`, `uncolourable_needed_two`: inequalities (1) and (2) are false for one base, which has a colouring.
-/

open scoped InnerProductSpace

namespace HighMultiplicity.Examples

section
open Exchange.Examples

/-- For every ray a colouring without it. -/
def cols : List (List (Fin 31)) :=
  [[1, 2, 3, 6, 10, 11, 12, 23, 28], [0, 4, 5, 8, 12, 13, 16, 17, 21, 22, 25], [0, 1, 4, 5, 8, 9, 13, 14, 17, 18, 22], [0, 1, 2, 6, 11, 12, 18, 19, 23],
   [0, 1, 2, 5, 11, 12, 13, 16, 17, 18, 22], [0, 1, 2, 8, 12, 13, 14, 17, 18, 19, 23], [0, 1, 2, 8, 12, 13, 14, 17, 18, 19, 23], [0, 4, 5, 8, 12, 13, 16, 17, 21, 22, 25],
   [0, 1, 2, 6, 12, 13, 14, 17, 18, 19, 23], [0, 1, 2, 5, 8, 13, 14, 17, 18, 19], [0, 1, 2, 5, 11, 12, 16, 17, 28, 30], [0, 1, 2, 6, 12, 13, 14, 17, 18, 19, 23],
   [0, 4, 5, 7, 8, 13, 16, 17, 21, 22, 25], [0, 1, 2, 5, 11, 12, 16, 17, 18, 22, 28], [0, 1, 2, 6, 11, 12, 13, 17, 18, 19, 23], [0, 2, 8, 12, 13, 14, 17, 18, 19, 23],
   [0, 1, 2, 5, 8, 12, 13, 14, 17, 18, 19], [0, 1, 4, 5, 8, 9, 13, 14, 18, 22, 26], [0, 1, 2, 5, 11, 12, 16, 17, 22, 28, 30], [0, 1, 2, 5, 11, 12, 13, 16, 17, 18],
   [0, 1, 2, 6, 13, 14, 17, 18, 19, 23], [0, 1, 2, 5, 11, 12, 16, 17, 22, 28, 30], [0, 1, 4, 5, 8, 9, 13, 14, 18, 26, 29], [0, 1, 2, 5, 8, 12, 13, 14, 17, 18, 19],
   [1, 2, 3, 6, 10, 11, 12, 23, 28], [0, 1, 4, 5, 8, 12, 13, 16, 17, 21, 22], [0, 1, 4, 5, 8, 9, 13, 14, 17, 18, 22], [1, 2, 3, 6, 10, 11, 12, 23, 28],
   [0, 1, 2, 5, 11, 12, 13, 16, 17, 18, 22], [0, 1, 4, 5, 8, 9, 13, 14, 18, 22, 26], [0, 1, 2, 5, 11, 12, 16, 17, 18, 22, 28]]

/-- The list `l` is a colouring without `v`. -/
def colOk (v : Fin 31) (l : List (Fin 31)) : Bool :=
  l.all (fun a => l.all fun b => decide (a = v) || decide (b = v) || decide (a = b) || decide (dot (z a) (z b) ≠ 0)) &&
  tris.all fun q => decide (v = q.1) || decide (v = q.2.1) || decide (v = q.2.2) || l.contains q.1 || l.contains q.2.1 || l.contains q.2.2

lemma cols_ok : ∀ v : Fin 31, colOk v (cols.getD v.1 []) = true := by decide +kernel

lemma cols_good (v : Fin 31) :
    (∀ a ∈ cols.getD v.1 [], ∀ b ∈ cols.getD v.1 [], a ≠ v → b ≠ v → a ≠ b → dot (z a) (z b) ≠ 0) ∧
    ∀ q ∈ tris, v ≠ q.1 → v ≠ q.2.1 → v ≠ q.2.2 → q.1 ∈ cols.getD v.1 [] ∨ q.2.1 ∈ cols.getD v.1 [] ∨ q.2.2 ∈ cols.getD v.1 [] := by
  have h := cols_ok v
  unfold colOk at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  constructor
  · intro a ha b hb h1 h2 h3
    have := List.all_eq_true.1 (h.1 a ha) b hb
    simp only [Bool.or_eq_true, decide_eq_true_eq, h1, h2, h3, false_or] at this
    exact this
  · intro q hq h1 h2 h3
    have := h.2 q hq
    simp only [Bool.or_eq_true, decide_eq_true_eq, h1, h2, h3, false_or, List.contains_iff_mem] at this
    tauto

end

open Classical TriangleRules
open NoFourfold (Covered Shared through)
open FlatBudget (Linear numExtra sharedIn)
open ReflectedRepairs (ex cm priv pOne surplus RayCritical)
open TakeOver (Position)
open Exchange.Examples PatternRule
open TakeOver.Examples (axes_position)

/-- The 17 bases. -/
def bs : Finset (Finset (Fin 31)) := (tris.map fun t => {t.1, t.2.1, t.2.2}).toFinset

lemma mem_bs {t : Finset (Fin 31)} : t ∈ bs ↔ ∃ q ∈ tris, {q.1, q.2.1, q.2.2} = t := by simp [bs]

lemma bs_clique : ∀ t ∈ bs, (orthGraph ck).IsNClique 3 t := by
  intro t ht
  obtain ⟨⟨a, b, d⟩, hq, rfl⟩ := mem_bs.1 ht
  have hg := List.all_eq_true.1 tris_good _ hq
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := hg
  exact SimpleGraph.is3Clique_triple_iff.2
    ⟨orthGraph_adj.2 ⟨k1, ck_orth.2 k4⟩, orthGraph_adj.2 ⟨k2, ck_orth.2 k5⟩, orthGraph_adj.2 ⟨k3, ck_orth.2 k6⟩⟩

lemma bs_uncolourable : GraphUncolourable (orthGraph ck) bs := by
  intro c hc
  obtain ⟨q, hq, h1, h2, h3⟩ := fails_sound (c := c) (fun v hv w hw hne h => hc v hv w hw (orthGraph_adj.2 ⟨hne, ck_orth.2 h⟩)) tris [] fails_tris
    (fun i hi => absurd hi List.not_mem_nil)
  refine ⟨_, mem_bs.2 ⟨q, hq, rfl⟩, fun y hy => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl <;> assumption

lemma bs_critical : RayCritical (orthGraph ck) bs := by
  intro v _
  obtain ⟨h1, h2⟩ := cols_good v
  refine ⟨{a | a ∈ cols.getD v.1 []}, fun a ha b hb hav hbv h => ?_, fun t ht hv => ?_⟩
  · exact h1 a ha b hb hav hbv (orthGraph_adj.1 h).1 (ck_orth.1 (orthGraph_adj.1 h).2)
  · obtain ⟨q, hq, rfl⟩ := mem_bs.1 ht
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    rcases h2 q hq hv.1 hv.2.1 hv.2.2 with h | h | h
    exacts [⟨_, by simp, h⟩, ⟨_, by simp, h⟩, ⟨_, by simp, h⟩]

/-- The ray `0` lies in three bases. -/
lemma bs_high : 1 ≤ excess bs := by
  have h3 : 3 ≤ mult bs 0 := by
    have c : ({{0, 3, 15}, {0, 10, 20}, {0, 24, 27}} : Finset (Finset (Fin 31))).card = 3 := by decide +kernel
    unfold mult; rw [← c]
    refine Finset.card_le_card fun t ht => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    refine FlatBudget.mem_through.2 ?_
    rcases ht with rfl | rfl | rfl
    exacts [⟨mem_bs.2 ⟨(0, 3, 15), by decide, rfl⟩, by simp⟩, ⟨mem_bs.2 ⟨(0, 10, 20), by decide, rfl⟩, by simp⟩,
      ⟨mem_bs.2 ⟨(0, 24, 27), by decide, rfl⟩, by simp⟩]
  have hs : Shared bs (0 : Fin 31) := FlatBudget.shared_iff.2 (by unfold mult at h3; omega)
  have := Finset.single_le_sum (f := fun v => mult bs v - 2) (fun _ _ => Nat.zero_le _)
    (show (0 : Fin 31) ∈ Finset.univ.filter (Shared bs) by simpa using hs)
  change mult bs 0 - 2 ≤ excess bs at this
  omega

/-- **All hypotheses of the main theorems except the numbers of rays and bases**, for 31 different rays with a ray in three bases. -/
theorem critical_met : ∃ (x : Fin 31 → E) (G : SimpleGraph (Fin 31)) (T : Finset (Finset (Fin 31))), IsEmbedding G x ∧
    (∀ t ∈ T, G.IsNClique 3 t) ∧ GraphUncolourable G T ∧ RayCritical G T ∧ Active G T ∧ 1 ≤ excess T :=
  ⟨ck, orthGraph ck, bs, ck_isKS.embedding, bs_clique, bs_uncolourable, bs_critical, active bs_clique bs_uncolourable bs_critical, bs_high⟩

/-- **Without "no colouring" inequality (1) is false**: one base alone. -/
theorem uncolourable_needed : ∃ (x : Fin 3 → E) (G : SimpleGraph (Fin 3)) (T : Finset (Finset (Fin 3))),
    Position G x ∧ (∀ t ∈ T, G.IsNClique 3 t) ∧ Linear T ∧
    ¬(10 ^ 7 + 129284 * (surplus G T : ℝ) ≤ 155524 * ∑ v ∈ priv T, (ex G T v : ℝ) +
      ∑ v with Shared T v, cost (mult T v) (zz T v) (most T v) (ex G T v)) := by
  have dis : ∀ v, ¬Shared ({Finset.univ} : Finset (Finset (Fin 3))) v := by
    rintro v ⟨s, hs, t, ht, hst, -⟩
    exact hst ((Finset.mem_singleton.1 hs).trans (Finset.mem_singleton.1 ht).symm)
  refine ⟨ax, ⊤, {Finset.univ}, axes_position, ?_, (FlatBudget.flat_of_disjoint dis).1, ?_⟩
  · intro t ht
    rw [Finset.mem_singleton.1 ht]
    exact ⟨fun _ _ _ _ h => h, by simp⟩
  · have e : ∀ v, ex (⊤ : SimpleGraph (Fin 3)) {Finset.univ} v = 0 := fun v => by
      unfold ex
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u _ h => ?_)
      simp [FlatBudget.extraGraph, NoFourfold.Extra] at h
    simp only [e, dis]
    have : (0:ℝ) ≤ surplus (⊤ : SimpleGraph (Fin 3)) {Finset.univ} := Nat.cast_nonneg _
    simp; linarith

/-- **Without "no colouring" inequality (2) is false**: one base alone. -/
theorem uncolourable_needed_two : ∃ (x : Fin 3 → E) (G : SimpleGraph (Fin 3)) (T : Finset (Finset (Fin 3))),
    IsEmbedding G x ∧ (∀ t ∈ T, G.IsNClique 3 t) ∧
    ¬(25 * 10 ^ 7 + 63500 * (surplus G T : ℝ) ≤ 25 * 145450 * ∑ v ∈ priv T, (ex G T v : ℝ) +
      ∑ v with Shared T v, (17 * cost (mult T v) (zz T v) (most T v) (ex G T v) + 8 * candCost (mult T v) (zz T v) (ex G T v)) +
      25 * 48530 * (OddCycles.oddCycles T).card) := by
  have dis : ∀ v, ¬Shared ({Finset.univ} : Finset (Finset (Fin 3))) v := by
    rintro v ⟨s, hs, t, ht, hst, -⟩
    exact hst ((Finset.mem_singleton.1 hs).trans (Finset.mem_singleton.1 ht).symm)
  have emb : IsEmbedding (⊤ : SimpleGraph (Fin 3)) ax := by
    refine ⟨axes_position.ne_zero, fun i j hij c h => ?_, axes_position.orth⟩
    have o := axes_position.orth i j hij
    rw [h, real_inner_smul_right, mul_eq_zero, inner_self_eq_zero] at o
    rcases o with o | o
    · exact axes_position.ne_zero j (by rw [h, o, zero_smul])
    · exact axes_position.ne_zero i o
  refine ⟨ax, ⊤, {Finset.univ}, emb, ?_, ?_⟩
  · intro t ht
    rw [Finset.mem_singleton.1 ht]
    exact ⟨fun _ _ _ _ h => h, by simp⟩
  · have e : ∀ v, ex (⊤ : SimpleGraph (Fin 3)) {Finset.univ} v = 0 := fun v => by
      unfold ex
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u _ h => ?_)
      simp [FlatBudget.extraGraph, NoFourfold.Extra] at h
    have o : (OddCycles.oddCycles ({Finset.univ} : Finset (Finset (Fin 3)))).card = 0 := by
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 ?_)
      rintro C - ⟨k, B, v, h, -⟩
      have : Fact (1 < k) := ⟨h.one_lt⟩
      exact zero_ne_one (h.bases_inj ((Finset.mem_singleton.1 (h.mem 0)).trans (Finset.mem_singleton.1 (h.mem 1)).symm))
    simp only [e, dis, o]
    have : (0:ℝ) ≤ surplus (⊤ : SimpleGraph (Fin 3)) {Finset.univ} := Nat.cast_nonneg _
    simp; linarith

end HighMultiplicity.Examples
