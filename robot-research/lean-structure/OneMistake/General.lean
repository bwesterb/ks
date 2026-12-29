import OneMistake.Rules

/-!
# General forms

1. `least_exchange`: the least set that has to be exchanged to move the mistake from `A` to `B`.
2. `free_count` (`Mistake.lean`): several free rays, at least `j` failures instead of 1.
   `just_outside_general`: any real inner product space, any angle with `cos² = s ≥ 1/2`, `j` failures.
   Islands in this generality: `component_eq_cell`, `cell_convex`, `cell_union_neg`, `same_caps`, `touch`
   (`Caps.lean`).
3. `count_star`, `successive_star`: charges 1/(r+1) for `r` repairs in a row.
-/

open scoped InnerProductSpace symmDiff Topology
open Classical TriangleRules

namespace OneMistake

section Graph
variable {V : Type*} {G : SimpleGraph V} {T : Finset (Finset V)} {I J : Set V} {A B : Finset V}

/-! ### 1. The least exchange -/

/-- What is forced when the 1 of `J` in `A` is put in: a 1 of `J` pushes out the 1s of `I` next to it; a
base other than `B` that loses its 1 of `I` gets its 1 of `J`. -/
inductive Forced (G : SimpleGraph V) (T : Finset (Finset V)) (I J : Set V) (A B : Finset V) : V → Prop
  | start {j : V} : j ∈ A → j ∈ J → Forced G T I J A B j
  | out {j i : V} : Forced G T I J A B j → j ∈ J → i ∈ I → G.Adj j i → Forced G T I J A B i
  | refill {i j : V} {t : Finset V} : Forced G T I J A B i → i ∈ I → t ∈ T → t ≠ B → i ∈ t → j ∈ t →
      j ∈ J → Forced G T I J A B j

/-- **The least exchange.**  Exchanging only the forced rays also moves the mistake from `A` to `B`,
and every exchange (inside the difference of `I` and `J`) that does so contains them. -/
theorem least_exchange (h : GraphUncolourable G T) (hT : Cliques G T) (hI : OneMistakeAt G T I A)
    (hJ : OneMistakeAt G T J B) (hAB : A ≠ B) :
    OneMistakeAt G T (I ∆ {v | Forced G T I J A B v}) B ∧
      ∀ S ⊆ I ∆ J, OneMistakeAt G T (I ∆ S) B → {v | Forced G T I J A B v} ⊆ S := by
  have sub : ∀ v, Forced G T I J A B v → (v ∈ J ∧ v ∉ I) ∨ (v ∈ I ∧ v ∉ J) := by
    intro v hv
    induction hv with
    | start h1 h2 => exact Or.inl ⟨h2, hI.mem.2 _ h1⟩
    | out _ h2 h3 e _ => exact Or.inr ⟨h3, fun h4 => hJ.indep _ h2 _ h4 e⟩
    | @refill i j t _ h2 ht _ hit hjt hj ih =>
      have hiJ : i ∉ J := by tauto
      refine Or.inl ⟨hj, fun hjI => ?_⟩
      exact hI.indep i h2 j hjI (hT t ht i hit j hjt (by rintro rfl; exact hiJ hj))
  constructor
  · refine swap_closed h hI hJ (fun v hv => by
      have := sub v hv; rw [Set.mem_symmDiff]; tauto) ?_ ?_ ?_
    · intro hne
      obtain ⟨j, hj, hjJ⟩ := hJ.other hI.mem.1 hne
      exact ⟨j, hj, hjJ, Forced.start hj hjJ⟩
    · intro j hj hjJ i hi e
      exact Forced.out hj hjJ hi e
    · intro i hi hiI t ht hne hit
      obtain ⟨j, hj, hjJ⟩ := hJ.other ht hne
      exact ⟨j, hj, hjJ, Forced.refill hi hiI ht hne hit hj hjJ⟩
  · intro S hS hSB v hv
    have uniq : ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, v ∈ J → w ∈ J → v = w := by
      intro t ht v hv w hw hvJ hwJ
      by_contra hne
      exact hJ.indep v hvJ w hwJ (hT t ht v hv w hw hne)
    induction hv with
    | @start j h1 h2 =>
      obtain ⟨w, hw, hwS⟩ := hSB.other hI.mem.1 hAB
      have hwI := hI.mem.2 w hw
      have hwS' : w ∈ S := by rw [Set.mem_symmDiff] at hwS; tauto
      have hwJ : w ∈ J := by have := hS hwS'; rw [Set.mem_symmDiff] at this; tauto
      rwa [uniq A hI.mem.1 j h1 w hw h2 hwJ]
    | @out j i hj h2 h3 e ih =>
      by_contra hiS
      have hjI : j ∉ I := by have := sub j hj; tauto
      exact hSB.indep j (by rw [Set.mem_symmDiff]; tauto) i (by rw [Set.mem_symmDiff]; tauto) e
    | @refill i j t hi h2 ht hne hit hjt hj ih =>
      obtain ⟨w, hw, hwS⟩ := hSB.other ht hne
      have hwI : w ∉ I := by
        intro hwI
        have hwi : w = i := by
          by_contra hn
          exact hI.indep w hwI i h2 (hT t ht w hw i hit hn)
        subst hwi
        rw [Set.mem_symmDiff] at hwS; tauto
      have hwS' : w ∈ S := by rw [Set.mem_symmDiff] at hwS; tauto
      have hwJ : w ∈ J := by have := hS hwS'; rw [Set.mem_symmDiff] at this; tauto
      rwa [uniq t ht j hjt w hw hj hwJ]

/-! ### 3. Several repairs in a row -/

/-- Charge `1/m` to a base that can prove "at least `m` bases fail". -/
theorem count_star (h : GraphUncolourable G T) (m : Finset V → Set V → ℕ)
    (hm : ∀ D, Indep G D → ∀ t ∈ failing T D, 1 ≤ m t D ∧ m t D ≤ (failing T D).card) :
    Star G T fun t D => 1 / (m t D : ℝ) := by
  refine ⟨fun t D => by positivity, fun D hD => ?_⟩
  have hc : (0 : ℝ) < (failing T D).card := by
    exact_mod_cast Finset.card_pos.2 (failing_nonempty h hD)
  calc (1 : ℝ) = ∑ _t ∈ failing T D, 1 / ((failing T D).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; field_simp
    _ ≤ _ := Finset.sum_le_sum fun t ht => by
        obtain ⟨h1, h2⟩ := hm D hD t ht
        have h1' : (0 : ℝ) < m t D := by exact_mod_cast h1
        exact one_div_le_one_div_of_le h1' (by exact_mod_cast h2)

/-- **`r` repairs in a row**: `D = E 0, E 1, ..., E r` without right angles, each with fewer failing bases
than the one before (none new).  Then at least `r + 1` bases fail for `D`. -/
theorem successive (h : GraphUncolourable G T) {r : ℕ} {E : ℕ → Set V} (hE : ∀ i ≤ r, Indep G (E i))
    (hs : ∀ i < r, failing T (E (i + 1)) ⊂ failing T (E i)) : r + 1 ≤ (failing T (E 0)).card := by
  have key : ∀ i ≤ r, (failing T (E i)).card + i ≤ (failing T (E 0)).card := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro hi
      have := Finset.card_lt_card (hs i hi)
      have := ih (by omega)
      omega
  have := key r le_rfl
  have := Finset.card_pos.2 (failing_nonempty h (hE r le_rfl))
  omega

/-- **Theorem 7 for several repairs in a row**: if a search from `t` finds `r t D` repairs in a row, charge
`1 / (r t D + 1)`.  (`r = 0` or 1: Theorem 7.) -/
theorem successive_star (h : GraphUncolourable G T) (r : Finset V → Set V → ℕ)
    (hr : ∀ D, Indep G D → ∀ t ∈ failing T D, ∃ E : ℕ → Set V, E 0 = D ∧
      (∀ i ≤ r t D, Indep G (E i)) ∧ ∀ i < r t D, failing T (E (i + 1)) ⊂ failing T (E i)) :
    Star G T fun t D => 1 / ((r t D : ℝ) + 1) := by
  have := count_star h (fun t D => r t D + 1) fun D hD t ht => by
    obtain ⟨E, h0, h1, h2⟩ := hr D hD t ht
    exact ⟨by omega, by have := successive h h1 h2; rwa [h0] at this⟩
  simpa using this

/-- A repair of a failing base is such a step. -/
theorem repair_step {D R Z : Set V} {t : Finset V} (ht : t ∈ failing T D) (hR : IsRepair G T D t R Z) :
    failing T ((D \ R) ∪ Z) ⊂ failing T D := by
  refine Finset.ssubset_iff_subset_ne.2 ⟨fun s hs => ?_, fun e => ?_⟩
  · obtain ⟨h1, h2⟩ := mem_failing.1 hs
    refine mem_failing.2 ⟨h1, fun v hv hvD => ?_⟩
    obtain ⟨w, hw, hw'⟩ := hR.keeps s h1 ⟨v, hv, hvD⟩
    exact h2 w hw hw'
  · rw [← e] at ht
    obtain ⟨w, hw, hw'⟩ := hR.meets
    exact (mem_failing.1 ht).2 w hw hw'

end Graph

/-! ### 2. Just outside a circle, any dimension and angle -/

section Space
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {V : Type*} {G : SimpleGraph V}
  {T : Finset (Finset V)} {y : V → H} {s : ℝ}

/-- **Just outside a circle, general.**  Any real inner product space, circles with `cos² = s ≥ 1/2`, a
finite list of bases (of any size, partial ones too), at least `j` of which fail for every set without
a right angle.  Just outside the circle of `v` at least `j` more bases fail than contain `v`.  For `s > 1/2`
there is no exception; for `s = 1/2` the directions also on the circle of a neighbour of `v` are left
out. -/
theorem just_outside_general [Finite V] (hs : 1 / 2 ≤ s) (hG : Orthogonal G y) (hT : Cliques G T)
    {j : ℕ} (hj : ∀ I, Indep G I → j ≤ (failing T I).card) (hy : ∀ v, y v ≠ 0) {v : V} {p₀ : H}
    (hp : p₀ ≠ 0) (hv : ⟪p₀, y v⟫_ℝ ^ 2 = s * (‖p₀‖ ^ 2 * ‖y v‖ ^ 2))
    (hn : s = 1 / 2 → ∀ u, G.Adj v u → 2 * ⟪p₀, y u⟫_ℝ ^ 2 ≠ ‖p₀‖ ^ 2 * ‖y u‖ ^ 2) :
    ∀ᶠ p in 𝓝 p₀, ¬Cap s p (y v) →
      (through T v).card + j ≤ (failing T (capSet s y p)).card := by
  have key : ∀ᶠ p in 𝓝 p₀, ∀ u, G.Adj v u → ¬Cap s p (y u) := by
    rw [Filter.eventually_all]
    intro u
    by_cases hu : G.Adj v u
    · have hb := bessel_two (p := p₀) (hG v u hu)
      have hV : 0 < ‖y v‖ ^ 2 := by have := hy v; positivity
      have hU : 0 < ‖p₀‖ ^ 2 * ‖y u‖ ^ 2 := by have := hy u; positivity
      have h1 : ⟪p₀, y u⟫_ℝ ^ 2 ≤ (1 - s) * (‖p₀‖ ^ 2 * ‖y u‖ ^ 2) := by
        refine le_of_mul_le_mul_right ?_ hV
        rw [hv] at hb
        nlinarith
      have hlt : ⟪p₀, y u⟫_ℝ ^ 2 < s * (‖p₀‖ ^ 2 * ‖y u‖ ^ 2) := by
        rcases hs.eq_or_lt with e | e
        · refine lt_of_le_of_ne (by rw [← e] at h1 ⊢; linarith) fun h2 => hn e.symm u hu ?_
          rw [h2, ← e]; ring
        · nlinarith
      have ho : IsOpen {p : H | ⟪p, y u⟫_ℝ ^ 2 < s * (‖p‖ ^ 2 * ‖y u‖ ^ 2)} :=
        isOpen_lt (by fun_prop) (by fun_prop)
      filter_upwards [ho.mem_nhds hlt] with p hpu _ hN
      exact absurd hN (not_lt.2 (le_of_lt hpu))
    · exact Filter.Eventually.of_forall fun p h1 => absurd h1 hu
  filter_upwards [key] with p hp hN
  have := free_count (F := {v}) hT hj (capSet_indep hs hG p)
    (by rintro w rfl; exact ⟨hN, fun u hu e => hp u e hu⟩)
    (by rintro w rfl u rfl; exact G.loopless.irrefl _)
  rw [add_comm] at this
  convert this using 3
  ext t; simp [through]

end Space

end OneMistake
