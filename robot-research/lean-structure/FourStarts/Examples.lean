import FourStarts.Main
import FiveStarts.Examples

/-!
# Controls

`critical_needed`: 29 rays with exactly eleven bases (ten of them through one ray of `B`) that need ten starts: without
`RayCritical` the theorem is false.  `critical_met`: `RayCritical` can be met by rays of real space (36 rays).
`lists_not_empty`, `test_rejects`: the test accepts a graph of the last list and rejects a number that is no graph.
-/

open scoped InnerProductSpace

namespace FourStarts

open TriangleRules SevenStarts Fields

/-- The frame, ten pairs `(1, k, 0)`, `(-k, 1, 0)`, `k = 1, …, 10`, and six rays `(1, m, m)`, `m = 11, …, 16`. -/
def fan (v : Fin 29) : Fin 3 → ℤ :=
  if (v:ℕ) < 3 then fun i => if (i:ℕ) = v then 1 else 0
  else if (v:ℕ) < 23 then
    if (v:ℕ) % 2 = 1 then ![1, ((v:ℕ) - 1) / 2, 0] else ![-(((v:ℕ) - 2) / 2), 1, 0]
  else ![1, (v:ℕ) - 12, (v:ℕ) - 12]

def dot (v w : Fin 29) : ℤ := fan v 0 * fan w 0 + fan v 1 * fan w 1 + fan v 2 * fan w 2
def jn (v w : Fin 29) : Bool := decide (v ≠ w) && decide (dot v w = 0)
/-- The base `B` and the ten others. -/
def tri (c : Fin 11) : Finset (Fin 29) :=
  if h : (c:ℕ) = 0 then {0, 1, 2} else {2, ⟨2 * c + 1, by omega⟩, ⟨2 * c + 2, by omega⟩}

noncomputable abbrev Fan : SimpleGraph (Fin 29) := orthGraph fun v => intRay (fan v)

lemma fan_adj (v w : Fin 29) : Fan.Adj v w ↔ jn v w = true := by
  rw [orthGraph_adj, inner_intRay, Fin.sum_univ_three, jn, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, dot]
  exact and_congr_right fun _ => by norm_cast

lemma fan_tri : ∀ a b : Fin 29, jn a b = true → ∀ c, jn a c = true → jn b c = true → ∃ i, {a, b, c} = tri i := by
  decide +kernel

lemma tri_card : ∀ i, (tri i).card = 3 ∧ ∀ v ∈ tri i, ∀ w ∈ tri i, v ≠ w → jn v w = true := by decide +kernel

open Classical in
lemma fan_bases (t : Finset (Fin 29)) : Fan.IsNClique 3 t ↔ ∃ i, t = tri i := by
  constructor
  · intro h
    obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := SimpleGraph.is3Clique_iff.1 h
    obtain ⟨i, hi⟩ := fan_tri a b ((fan_adj _ _).1 ab) c ((fan_adj _ _).1 ac) ((fan_adj _ _).1 bc)
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨h1, h2⟩ := tri_card i
    exact ⟨fun v hv w hw vw => (fan_adj v w).2 (h2 v hv w hw vw), h1⟩

lemma fan_count : FiveStarts.baseCount (fun v => intRay (fan v)) = 11 := by
  unfold FiveStarts.baseCount
  have e : {t : Finset (Fin 29) | (orthGraph fun v => intRay (fan v)).IsNClique 3 t} =
      ((Finset.univ.image tri : Finset (Finset (Fin 29))) : Set (Finset (Fin 29))) := by
    ext t; rw [Set.mem_ofPred_eq, fan_bases]; simp [eq_comm]
  rw [e, Set.ncard_coe_finset]
  decide +kernel

lemma fan_cross : ∀ v w : Fin 29, v ≠ w → crossSq (fan v) (fan w) ≠ 0 := by decide +kernel

lemma fan_rays : BowTies.IsRays fun v => intRay (fan v) := by
  have hc : ∀ v w, v ≠ w → crossSq (fun i => (fan v i : ℝ)) (fun i => (fan w i : ℝ)) ≠ 0 := by
    intro v w h
    have := fan_cross v w h
    unfold crossSq at this ⊢; beta_reduce; exact_mod_cast this
  refine ⟨fun v => ?_, fun v w h => not_parallel_of_cross (hc v w h)⟩
  have : v ≠ v + 1 := by revert v; decide
  exact ne_zero_of_cross (hc v _ this)

/-- The two rays of a pair are joined only to each other and to the third ray of the frame. -/
lemma fan_closed : ∀ c : Fin 10, ∀ a : Fin 29,
    (jn ⟨2 * c + 3, by omega⟩ a = true ∨ jn ⟨2 * c + 4, by omega⟩ a = true) →
    a = 2 ∨ (a = ⟨2 * c + 3, by omega⟩ ∨ a = ⟨2 * c + 4, by omega⟩) := by
  decide +kernel

open Classical in
/-- **Criticality is needed** in `FourTheorem`: 29 rays with exactly eleven bases that need ten starts. -/
theorem critical_needed : ∃ (x : Fin 29 → E) (B : Finset (Fin 29)), BowTies.IsRays x ∧
    FiveStarts.baseCount x = 11 ∧ (orthGraph x).IsNClique 3 B ∧
    ∀ D : Finset (Fin 29), (∀ v, Built (orthGraph x) (B ∪ D : Set (Fin 29)) v) → 10 ≤ D.card := by
  refine ⟨_, tri 0, fan_rays, fan_count, (fan_bases _).2 ⟨0, rfl⟩, fun D h => ?_⟩
  -- every pair contains a start
  have hit : ∀ c : Fin 10, ∃ v ∈ D, v = (⟨2 * c + 3, by omega⟩ : Fin 29) ∨ v = (⟨2 * c + 4, by omega⟩ : Fin 29) := by
    intro c
    by_contra hn
    push Not at hn
    set p : Fin 29 := ⟨2 * c + 3, by omega⟩ with hp
    set q : Fin 29 := ⟨2 * c + 4, by omega⟩ with hq
    have cl : Closed Fan (Finset.univ.filter fun v => ¬(v = p ∨ v = q)) := by
      intro a ha b hb v ab va vb
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hv => ?_⟩
      have key : ∀ a, Fan.Adj v a → a ∈ Finset.univ.filter (fun v => ¬(v = p ∨ v = q)) → a = 2 := fun a va ha => by
        have va := (fan_adj _ _).1 va
        have hh : jn p a = true ∨ jn q a = true := by
          rcases hv with e | e
          · left; rwa [e] at va
          · right; rwa [e] at va
        exact (fan_closed c a hh).resolve_right (Finset.mem_filter.1 ha).2
      exact ab ((key a va ha).trans (key b vb hb).symm)
    have b3 : ∀ w ∈ tri 0, (w : ℕ) < 3 := by decide
    have := cl.built ((h p).mono fun w hw => .known (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)))
    · exact (Finset.mem_filter.1 this).2 (Or.inl rfl)
    · rcases hw with hw | hw
      · have := b3 w hw
        rintro (rfl | rfl)
        · simp only [hp] at this; omega
        · simp only [hq] at this; omega
      · rintro (e | e)
        · exact (hn w hw).1 e
        · exact (hn w hw).2 e
  choose f hf hf' using hit
  have inj : Function.Injective f := by
    intro c c' e
    have h1 := hf' c
    have h2 := hf' c'
    rw [← e] at h2
    apply Fin.ext
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    · have := congrArg Fin.val (h1.symm.trans h2)
      simp only at this; omega
  have := Finset.card_le_card (Finset.image_subset_iff.2 fun c _ => hf c : Finset.univ.image f ⊆ D)
  rwa [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] at this

open Classical in
/-- **The hypothesis `RayCritical` can be met by rays of real space** (36 rays; none with at most 30 is known). -/
theorem critical_met : ∃ (x : Fin 36 → E) (T : Finset (Finset (Fin 36))), BowTies.IsRays x ∧
    RayCritical (orthGraph x) T := FiveStarts.critical_met

/-- The last lists are not empty: a graph with 15 vertices and 30 right angles passes the tests. -/
theorem lists_not_empty : ∃ i < 876, gr N15 i >>> 240 = 60 ∧ facts 15 (gr N15 i) = true := by decide +kernel

/-- The test can fail: the number that claims 28 right angles but has no edges is rejected. -/
theorem test_rejects : facts 15 (56 <<< 240) = false := by decide +kernel

end FourStarts
