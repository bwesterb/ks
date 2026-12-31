import TwoMoreLines.Main

/-!
# Controls

* `line3_colourable`, `line5_colourable`: both incidence lists occur for 29 real rays, all bases counted, with a colouring.  So the
  theorems need "uncolourable", and the geometry alone does not exclude the lists.
* `disjoint_met`: the conditions `DisjointBases` can be met with a contact; `contactBound_two`: `ContactBound 2 0` is false;
  `contactBound_nine`: nine bases have at most 36 contacts without any input.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace TwoMoreLines.Examples

open EndPrices

/-- The vectors of a list of whole numbers. -/
noncomputable def vec (L : List (ℤ × ℤ × ℤ)) (i : Fin 29) : E := !₂[((L.getD i 0).1 : ℝ), ((L.getD i 0).2.1 : ℝ), ((L.getD i 0).2.2 : ℝ)]

def dt (a b : ℤ × ℤ × ℤ) : ℤ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2
def cr (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

theorem inner_vec (L : List (ℤ × ℤ × ℤ)) (i j : Fin 29) : ⟪vec L i, vec L j⟫_ℝ = 0 ↔ dt (L.getD i 0) (L.getD j 0) = 0 := by
  have : ⟪vec L i, vec L j⟫_ℝ = ((dt (L.getD i 0) (L.getD j 0) : ℤ) : ℝ) := by
    simp only [vec, dt, PiLp.inner_apply, Fin.sum_univ_three]
    simp; ring
  rw [this]; norm_cast

/-- What the kernel checks. -/
structure Good (L : List (ℤ × ℤ × ℤ)) (T : List (ℕ × ℕ × ℕ)) (c : Finset (Fin 29)) : Prop where
  ne : ∀ i j : Fin 29, i ≠ j → cr (L.getD i 0) (L.getD j 0) ≠ 0
  tri : ∀ i j : Fin 29, dt (L.getD i 0) (L.getD j 0) = 0 → ∀ k : Fin 29, dt (L.getD i 0) (L.getD k 0) = 0 → dt (L.getD j 0) (L.getD k 0) = 0 →
    ({i, j, k} : Finset (Fin 29)) ∈ FlatFits.triples 29 T
  base : ∀ t ∈ T, (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) ∧ (t.1 < 29 ∧ t.2.1 < 29 ∧ t.2.2 < 29) ∧
    dt (L.getD t.1 0) (L.getD t.2.1 0) = 0 ∧ dt (L.getD t.1 0) (L.getD t.2.2 0) = 0 ∧ dt (L.getD t.2.1 0) (L.getD t.2.2 0) = 0
  free : ∀ i ∈ c, ∀ j ∈ c, i ≠ j → dt (L.getD i 0) (L.getD j 0) ≠ 0
  meets : ∀ t ∈ T, Fin.ofNat 29 t.1 ∈ c ∨ Fin.ofNat 29 t.2.1 ∈ c ∨ Fin.ofNat 29 t.2.2 ∈ c

theorem of_good {l : ℕ} {L : List (ℤ × ℤ × ℤ)} {c : Finset (Fin 29)} (g : Good L (EndpointCaps.lines.getD l []) c) :
    Cutting.IsRays (vec L) ∧ FlatFits.IsCopyOf (bases (orthGraph (vec L))) 29 (EndpointCaps.lines.getD l []) ∧
      ∃ c : Set (Fin 29), Cutting.NoRightAngle (vec L) c ∧ ∀ t ∈ bases (orthGraph (vec L)), ∃ a ∈ t, a ∈ c := by
  have adj : ∀ i j, (orthGraph (vec L)).Adj i j ↔ i ≠ j ∧ dt (L.getD i 0) (L.getD j 0) = 0 := fun i j => by
    rw [← inner_vec]; rfl
  have mt : ∀ t ∈ FlatFits.triples 29 (EndpointCaps.lines.getD l []), ∃ p ∈ EndpointCaps.lines.getD l [],
      ({Fin.ofNat 29 p.1, Fin.ofNat 29 p.2.1, Fin.ofNat 29 p.2.2} : Finset (Fin 29)) = t := fun t ht => by simpa [FlatFits.triples] using ht
  have hb : bases (orthGraph (vec L)) = FlatFits.triples 29 (EndpointCaps.lines.getD l []) := by
    ext t
    rw [mem_bases]
    constructor
    · intro ht
      obtain ⟨i, j, k, ij, ik, jk, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
      exact g.tri i j ((adj _ _).1 ij).2 k ((adj _ _).1 ik).2 ((adj _ _).1 jk).2
    · intro ht
      obtain ⟨p, hp, rfl⟩ := mt t ht
      obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, d1, d2, d3⟩ := g.base p hp
      have v : ∀ n < 29, ((Fin.ofNat 29 n : Fin 29) : ℕ) = n := fun n hn => Nat.mod_eq_of_lt hn
      refine SimpleGraph.is3Clique_iff.2 ⟨_, _, _, (adj _ _).2 ⟨fun e => a1 ?_, by rwa [v _ b1, v _ b2]⟩, (adj _ _).2 ⟨fun e => a2 ?_, by rwa [v _ b1, v _ b3]⟩,
        (adj _ _).2 ⟨fun e => a3 ?_, by rwa [v _ b2, v _ b3]⟩, rfl⟩
      · rw [← v _ b1, e, v _ b2]
      · rw [← v _ b1, e, v _ b3]
      · rw [← v _ b2, e, v _ b3]
  have par : ∀ v w : Fin 29, v ≠ w → ∀ r : ℝ, vec L w ≠ r • vec L v := fun v w hvw r e => by
    have e0 : ((L.getD w 0).1 : ℝ) = r * (L.getD v 0).1 := by simpa [vec] using congrFun (congrArg WithLp.ofLp e) 0
    have e1 : ((L.getD w 0).2.1 : ℝ) = r * (L.getD v 0).2.1 := by simpa [vec] using congrFun (congrArg WithLp.ofLp e) 1
    have e2 : ((L.getD w 0).2.2 : ℝ) = r * (L.getD v 0).2.2 := by simpa [vec] using congrFun (congrArg WithLp.ofLp e) 2
    refine g.ne v w hvw ?_
    unfold cr
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_zero, Prod.snd_zero]
    · have : (((L.getD v 0).2.1 * (L.getD w 0).2.2 - (L.getD v 0).2.2 * (L.getD w 0).2.1 : ℤ) : ℝ) = 0 := by push_cast; rw [e1, e2]; ring
      exact_mod_cast this
    · have : (((L.getD v 0).2.2 * (L.getD w 0).1 - (L.getD v 0).1 * (L.getD w 0).2.2 : ℤ) : ℝ) = 0 := by push_cast; rw [e0, e2]; ring
      exact_mod_cast this
    · have : (((L.getD v 0).1 * (L.getD w 0).2.1 - (L.getD v 0).2.1 * (L.getD w 0).1 : ℤ) : ℝ) = 0 := by push_cast; rw [e0, e1]; ring
      exact_mod_cast this
  refine ⟨⟨fun v h => ?_, par⟩, ⟨inferInstance, Function.Embedding.refl _, ?_⟩, ↑c, fun i hi j hj hij h => ?_, fun t ht => ?_⟩
  · obtain ⟨w, hw⟩ : ∃ w : Fin 29, w ≠ v := exists_ne v
    exact par w v hw 0 (by rw [h, zero_smul])
  · rw [hb]
    ext t; simp [Finset.mapEmbedding_apply]
  · exact g.free i hi j hj hij ((inner_vec L i j).1 h)
  · obtain ⟨p, hp, rfl⟩ := mt t (hb ▸ ht)
    rcases g.meets p hp with h | h | h
    exacts [⟨_, by simp, Finset.mem_coe.2 h⟩, ⟨_, by simp, Finset.mem_coe.2 h⟩, ⟨_, by simp, Finset.mem_coe.2 h⟩]

/-- 29 rays with the bases of line 3 and 13 more right angles. -/
def L3 : List (ℤ × ℤ × ℤ) := [(3, -1, 0), (1, 3, -3), (3, 9, 10), (-1, -3, -2), (1, 3, -5), (3, 1, 2), (9, -11, -8), (1, -3, 4), (-9, 1, 3), (-1, 3, 0), (-3, -1, 5), (1, 0, 1), (-1, 1, 1), (-1, -2, 1),
  (1, 3, -1), (-2, 1, 1), (4, 1, 7), (2, -3, -3), (0, -1, 1), (-3, -1, -1), (-1, -2, 2), (2, -3, -2), (10, 2, 7), (-1, 0, -2), (-6, 5, 3), (2, 3, -1), (0, 1, 0), (-3, 0, 2), (2, 0, 3)]

/-- 29 rays with the bases of line 5 and 16 more right angles. -/
def L5 : List (ℤ × ℤ × ℤ) := [(1, 0, 1), (-1, 1, 1), (-1, -2, 1), (-3, -2, 3), (1, -3, -1), (1, 1, 0), (-1, 1, -2), (-2, 1, 0), (1, 2, 1), (1, 2, -5), (1, 2, 3), (3, 6, -5), (-3, 1, 1), (1, -4, 7), (1, -1, -2),
  (3, 1, 1), (1, -7, 4), (2, -1, 3), (-4, 1, 3), (-3, -9, -1), (1, 0, -3), (0, 1, 0), (3, 0, 1), (-1, -1, -2), (1, -1, 0), (-1, -1, 1), (-1, 0, 0), (0, 1, 2), (0, 2, -1)]

set_option maxRecDepth 100000

theorem good3 : Good L3 (EndpointCaps.lines.getD 2 []) {0, 5, 7, 11, 15, 17, 20, 24, 27} :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem good5 : Good L5 (EndpointCaps.lines.getD 4 []) {0, 5, 7, 13, 15, 17, 22, 23, 26} :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Line 3 occurs for 29 real rays, with a colouring.** -/
theorem line3_colourable : ∃ x : Fin 29 → E, Cutting.IsRays x ∧ FlatFits.IsCopyOf (bases (orthGraph x)) 29 (EndpointCaps.lines.getD 2 []) ∧
    ∃ c : Set (Fin 29), Cutting.NoRightAngle x c ∧ ∀ t ∈ bases (orthGraph x), ∃ a ∈ t, a ∈ c := ⟨_, of_good good3⟩

/-- **Line 5 occurs for 29 real rays, with a colouring.** -/
theorem line5_colourable : ∃ x : Fin 29 → E, Cutting.IsRays x ∧ FlatFits.IsCopyOf (bases (orthGraph x)) 29 (EndpointCaps.lines.getD 4 []) ∧
    ∃ c : Set (Fin 29), Cutting.NoRightAngle x c ∧ ∀ t ∈ bases (orthGraph x), ∃ a ∈ t, a ∈ c := ⟨_, of_good good5⟩

/-! ### The hypothesis on contacts -/

/-- Two bases with one contact: the axes, and `(0,1,2), (1,2,-1), (-5,2,-1)`. -/
noncomputable def two : Fin 2 → Fin 3 → E :=
  ![![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]], ![!₂[0, 1, 2], !₂[1, 2, -1], !₂[-5, 2, -1]]]

theorem disjoint_met : DisjointBases two := by
  refine ⟨fun i a h => ?_, fun i a b hab => ?_, fun i j hij a b r h => ?_, fun i j l h1 h2 h3 => by omega⟩
  · have h0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    have h2 := congrFun (congrArg WithLp.ofLp h) 2
    fin_cases i <;> fin_cases a <;> simp [two] at h0 h1 h2
  · fin_cases i <;> fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hab | (simp [two, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  · have h0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    have h2 := congrFun (congrArg WithLp.ofLp h) 2
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    all_goals fin_cases a <;> fin_cases b <;> simp [two] at h0 h1 h2 <;> linarith

theorem contactBound_two : ¬ContactBound 2 0 := fun h => by
  have h1 := Finset.card_eq_zero.1 (Nat.le_zero.1 (h two disjoint_met))
  have : ((0, 1) : Fin 2 × Fin 2) ∈ ({p | p.1 < p.2 ∧ ∃ a b, ⟪two p.1 a, two p.2 b⟫_ℝ = 0} : Finset (Fin 2 × Fin 2)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by decide, 0, 0, by simp [two, PiLp.inner_apply, Fin.sum_univ_three]⟩
  rw [h1] at this
  simp at this

/-- Without any input nine bases have at most 36 contacts. -/
theorem contactBound_nine : ContactBound 9 36 := fun e _ => by
  refine (Finset.card_le_card (t := Finset.univ.filter fun p : Fin 9 × Fin 9 => p.1 < p.2) fun p hp => ?_).trans (by decide +kernel)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact hp.1

end TwoMoreLines.Examples
