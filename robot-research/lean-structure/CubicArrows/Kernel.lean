import CubicArrows.Main
import CubicArrows.Data
import Exchange.Examples

/-! # Systems of whole-number rays, checked by the kernel (for `Examples.lean`)

`L` lists the vectors, `nb` for each ray its neighbours as a number (bit `j` of `nb i`), `T` the bases. -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts SeparatedTargets Classical
open Exchange.Examples (dot vec inner_vec)

namespace CubicArrows.Examples

variable {n : ℕ} {L : List (ℤ × ℤ × ℤ)} {nb : List ℕ} {T : List (Fin n × Fin n × Fin n)}

/-- The rays. -/
noncomputable def ray (n : ℕ) (L : List (ℤ × ℤ × ℤ)) (i : Fin n) : E := vec (L.getD i (0, 0, 0))

/-- The vectors are nonzero and on different lines, `nb` lists exactly the right angles, `T` exactly the bases. -/
structure Good (n : ℕ) (L : List (ℤ × ℤ × ℤ)) (nb : List ℕ) (T : List (Fin n × Fin n × Fin n)) : Prop where
  self : ∀ i : Fin n, dot (L.getD i (0, 0, 0)) (L.getD i (0, 0, 0)) ≠ 0
  lines : ∀ i j : Fin n, i ≠ j → dot (L.getD i (0, 0, 0)) (L.getD i (0, 0, 0)) * dot (L.getD j (0, 0, 0)) (L.getD j (0, 0, 0)) ≠
    dot (L.getD i (0, 0, 0)) (L.getD j (0, 0, 0)) * dot (L.getD i (0, 0, 0)) (L.getD j (0, 0, 0))
  nbs : ∀ i j : Fin n, (nb.getD i 0).testBit j = decide (dot (L.getD i (0, 0, 0)) (L.getD j (0, 0, 0)) = 0)
  sound : ∀ t ∈ T, (nb.getD t.1 0).testBit t.2.1 = true ∧ (nb.getD t.1 0).testBit t.2.2 = true ∧ (nb.getD t.2.1 0).testBit t.2.2 = true
  all : ∀ i j : Fin n, (nb.getD i 0).testBit j = true → ∀ k : Fin n, (nb.getD i 0).testBit k = true → (nb.getD j 0).testBit k = true →
    ∃ t ∈ T, (t.1 = i ∨ t.2.1 = i ∨ t.2.2 = i) ∧ (t.1 = j ∨ t.2.1 = j ∨ t.2.2 = j) ∧ (t.1 = k ∨ t.2.1 = k ∨ t.2.2 = k)

/-- The field `sound` from a computation. -/
theorem sound_of (h : (T.all fun t => (nb.getD t.1 0).testBit t.2.1 && ((nb.getD t.1 0).testBit t.2.2 && (nb.getD t.2.1 0).testBit t.2.2)) = true) :
    ∀ t ∈ T, (nb.getD t.1 0).testBit t.2.1 = true ∧ (nb.getD t.1 0).testBit t.2.2 = true ∧ (nb.getD t.2.1 0).testBit t.2.2 = true := fun t ht => by
  have := List.all_eq_true.1 h t ht
  simp only [Bool.and_eq_true] at this
  exact this

/-- The bases as sets. -/
def sets (T : List (Fin n × Fin n × Fin n)) : Finset (Finset (Fin n)) := (T.map fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin n))).toFinset

theorem mem_sets {s : Finset (Fin n)} : s ∈ sets T ↔ ∃ t ∈ T, ({t.1, t.2.1, t.2.2} : Finset (Fin n)) = s := by
  unfold sets; rw [List.mem_toFinset, List.mem_map]

section
variable (g : Good n L nb T)
include g

theorem Good.orth {i j : Fin n} : ⟪ray n L i, ray n L j⟫_ℝ = 0 ↔ (nb.getD i 0).testBit j = true := by
  rw [g.nbs, decide_eq_true_eq]; unfold ray; rw [inner_vec]; exact_mod_cast Iff.rfl

theorem Good.isRays : Cutting.IsRays (ray n L) := by
  refine ⟨fun v h => g.self v ?_, fun v w hvw r h => ?_⟩
  · have e : ⟪ray n L v, ray n L v⟫_ℝ = 0 := by rw [h]; simp
    unfold ray at e; rw [inner_vec] at e; exact_mod_cast e
  · have e : ⟪ray n L v, ray n L v⟫_ℝ * ⟪ray n L w, ray n L w⟫_ℝ = ⟪ray n L v, ray n L w⟫_ℝ * ⟪ray n L v, ray n L w⟫_ℝ := by
      rw [h]; simp only [real_inner_smul_left, real_inner_smul_right]; ring
    unfold ray at e
    rw [inner_vec, inner_vec, inner_vec] at e
    exact g.lines v w hvw (by exact_mod_cast e)

theorem Good.adj {i j : Fin n} : (orthGraph (ray n L)).Adj i j ↔ (nb.getD i 0).testBit j = true := by
  rw [← g.orth]
  refine ⟨fun k => k.2, fun k => ⟨?_, k⟩⟩
  rintro rfl; exact g.isRays.ne_zero _ (inner_self_eq_zero.1 k)

theorem Good.isBase {s : Finset (Fin n)} : IsBase (ray n L) s ↔ s ∈ sets T := by
  rw [mem_sets]
  constructor
  · intro h
    obtain ⟨a, b, d, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 h
    obtain ⟨t, ht, ha, hb, hd⟩ := g.all a b (g.adj.1 h1) d (g.adj.1 h2) (g.adj.1 h3)
    refine ⟨t, ht, (Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_).symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl
      exacts [ha.imp Eq.symm (Or.imp Eq.symm Eq.symm), hb.imp Eq.symm (Or.imp Eq.symm Eq.symm), hd.imp Eq.symm (Or.imp Eq.symm Eq.symm)]
    · exact Finset.card_le_three.trans h.card_eq.ge
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨h1, h2, h3⟩ := g.sound t ht
    exact SimpleGraph.is3Clique_triple_iff.2 ⟨g.adj.2 h1, g.adj.2 h2, g.adj.2 h3⟩

theorem Good.bases_eq : bases (ray n L) = sets T := by ext s; rw [Cutting.mem_bases, g.isBase]

/-! ### No colouring -/

omit g in
/-- `off` lists rays that are 0. -/
def check (nb : List ℕ) (T : List (Fin n × Fin n × Fin n)) : Cert → ℕ → Bool
  | .off, _ => false
  | .node a b d p q r, off => (T.any fun t => t.1.1 == a && (t.2.1.1 == b && t.2.2.1 == d)) &&
      ((off.testBit a || check nb T p (off ||| nb.getD a 0)) && ((off.testBit b || check nb T q (off ||| nb.getD b 0)) &&
        (off.testBit d || check nb T r (off ||| nb.getD d 0))))

theorem Good.check_sound {c : Set (Fin n)} (hc : Colours (orthGraph (ray n L)) (sets T) c) :
    ∀ (C : Cert) (off : ℕ), (∀ i ∈ c, off.testBit i = false) → check nb T C off = false := by
  intro C
  induction C with
  | off => intros; rfl
  | node a b d p q r hp hq hr =>
    intro off h0
    by_contra k
    simp only [check, Bool.not_eq_false, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, Bool.or_eq_true] at k
    obtain ⟨⟨t, ht, rfl, rfl, rfl⟩, k1, k2, k3⟩ := k
    have step : ∀ i ∈ c, ∀ j ∈ c, (off ||| nb.getD i 0).testBit j = false := fun i hi j hj => by
      rw [Nat.testBit_or, h0 j hj, Bool.false_or, ← Bool.not_eq_true]
      exact fun m => hc.indep i hi j hj (g.adj.2 m)
    obtain ⟨w, hw, hwc⟩ := hc.meets _ (mem_sets.2 ⟨t, ht, rfl⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · rw [h0 _ hwc, hp _ (step _ hwc)] at k1; simp at k1
    · rw [h0 _ hwc, hq _ (step _ hwc)] at k2; simp at k2
    · rw [h0 _ hwc, hr _ (step _ hwc)] at k3; simp at k3

theorem Good.isKS {C : Cert} (hC : check nb T C 0 = true) : IsKS (ray n L) := by
  refine ⟨g.isRays.ne_zero, g.isRays.not_parallel, fun c hc => ?_⟩
  by_contra hno
  push Not at hno
  have : Colours (orthGraph (ray n L)) (sets T) c := by
    refine ⟨indep_iff.2 hc, fun t ht => ?_⟩
    by_contra k
    push Not at k
    obtain ⟨a, b, d, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 (g.isBase.2 ht)
    exact k d (by simp) (hno a b d h1.1 h2.1 h3.1 h1.2 h2.2 h3.2 (k a (by simp)) (k b (by simp)))
  rw [g.check_sound this C 0 (by simp)] at hC
  exact absurd hC (by simp)

/-! ### Colourings from numbers -/

omit g in
/-- The number `S` colours the bases of `U`. -/
def colOK (n : ℕ) (nb : List ℕ) (U : List (Fin n × Fin n × Fin n)) (S : ℕ) : Bool :=
  ((List.finRange n).all fun a => !S.testBit a || S &&& nb.getD a 0 == 0) && U.all fun t => S.testBit t.1 || (S.testBit t.2.1 || S.testBit t.2.2)

theorem Good.colours {U : List (Fin n × Fin n × Fin n)} {S : ℕ} (h : colOK n nb U S = true) :
    Colours (orthGraph (ray n L)) (sets U) {i | S.testBit i = true} := by
  simp only [colOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  refine ⟨fun a ha b hb k => ?_, fun t ht => ?_⟩
  · have h1 := (h.1 a (List.mem_finRange a)).resolve_left (by simpa using ha)
    have h2 := congrArg (fun m => m.testBit b) h1
    simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at h2
    have hb' : S.testBit b = true := hb
    rcases h2 with h2 | h2
    · rw [hb'] at h2; exact absurd h2 (by simp)
    · rw [g.adj.1 k] at h2; exact absurd h2 (by simp)
  · obtain ⟨t, ht', rfl⟩ := mem_sets.1 ht
    rcases h.2 t ht' with k | k | k
    exacts [⟨t.1, by simp, k⟩, ⟨t.2.1, by simp, k⟩, ⟨t.2.2, by simp, k⟩]

theorem Good.critical {C : Cert} (hC : check nb T C 0 = true) {cols : List ℕ} (hcol : ∀ q : Fin n, (cols.getD q 0).testBit q = false ∧
    colOK n nb (T.filter fun t => !(t.1 == q || (t.2.1 == q || t.2.2 == q))) (cols.getD q 0) = true) : OneCut.RayCritical (ray n L) := by
  refine ⟨g.isKS hC, fun q => ?_⟩
  obtain ⟨h1, h2⟩ := hcol q
  have hc := g.colours h2
  refine ⟨_, fun k => absurd (h1.symm.trans k) (by simp), hc.indep, fun t ht hq => hc.meets t ?_⟩
  obtain ⟨s, hs, rfl⟩ := mem_sets.1 (g.isBase.1 ((@SimpleGraph.mem_cliqueFinset_iff _ _ _ (_) (_) _ _).1 ht))
  refine mem_sets.2 ⟨s, List.mem_filter.2 ⟨hs, ?_⟩, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
  simp [Ne.symm hq.1, Ne.symm hq.2.1, Ne.symm hq.2.2]

/-! ### Arrows -/

omit g in
/-- The arrow `a → v` from the base `{a, b, d}`. -/
def arrowOK (n : ℕ) (nb : List ℕ) (T : List (Fin n × Fin n × Fin n)) (a b d v : Fin n) : Bool :=
  decide (({a, b, d} : Finset (Fin n)) ∈ T.map fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin n))) &&
  (T.all fun t => !(t.1 == a || (t.2.1 == a || t.2.2 == a)) || decide (({t.1, t.2.1, t.2.2} : Finset (Fin n)) = {a, b, d})) &&
  ((nb.getD a 0).testBit v && decide (v ≠ a ∧ v ≠ b ∧ v ≠ d)) && nb.getD a 0 == 2 ^ b.1 ||| 2 ^ d.1 ||| 2 ^ v.1

theorem Good.arrow {a b d v : Fin n} (h : arrowOK n nb T a b d v = true) : Source (ray n L) (bases (ray n L)) {a, b, d} a v := by
  simp only [arrowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := h
  rw [g.bases_eq]
  refine ⟨by unfold sets; rwa [List.mem_toFinset], by simp, fun t ht hat => ?_, g.adj.2 h3, by simpa using h4, fun w hw => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := mem_sets.1 ht
    refine (h2 s hs).resolve_left ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hat
    rcases hat with rfl | rfl | rfl <;> simp
  · have k := g.adj.1 hw
    rw [h5, Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow] at k
    simp only [Bool.or_eq_true, decide_eq_true_eq] at k
    rcases k with (k | k) | k
    · exact Or.inl (by simp [Fin.ext k])
    · exact Or.inl (by simp [Fin.ext k])
    · exact Or.inr (Fin.ext k).symm

end

end CubicArrows.Examples
