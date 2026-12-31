import AveragedFrames.Main

/-!
# Controls

`needs_missed`: twelve bases on seven vectors (three times `e₀`, twice `e₁`, twice `e₂`) satisfy everything except "every cap misses a base", and no pole is good: that hypothesis cannot be dropped.
`table_*`, `triangle_*`: the kernel checks refuse changed data.
-/

open Set
open scoped InnerProductSpace
open Classical TriangleRules OneMistake
open ThreePoles (covered GoodFrame)

namespace AveragedFrames

/-! ### The hypothesis on caps is needed -/

/-- Which axis. -/
def ax7 : Fin 7 → Fin 3 := ![0, 0, 0, 1, 1, 2, 2]
/-- Seven vectors on three lines. -/
noncomputable def x7 (v : Fin 7) : E := EuclideanSpace.single (ax7 v) 1
/-- The twelve choices of one vector on each line. -/
def T7 : Finset (Finset (Fin 7)) := ((Finset.univ : Finset (Fin 7 × Fin 7 × Fin 7)).filter fun q => ax7 q.1 = 0 ∧ ax7 q.2.1 = 1 ∧ ax7 q.2.2 = 2).image fun q => {q.1, q.2.1, q.2.2}

lemma T7_mem : ∀ t ∈ T7, t.card = 3 ∧ (∀ i, ∃ v ∈ t, ax7 v = i) ∧ ∀ v ∈ t, ∀ w ∈ t, v ≠ w → ax7 v ≠ ax7 w := by decide +kernel

lemma mem_fail {V : Type} {T : Finset (Finset V)} {D : Set V} {t : Finset V} : t ∈ failing T D ↔ t ∈ T ∧ ∀ v ∈ t, v ∉ D := by unfold failing; exact Finset.mem_filter

theorem needs_missed : (∀ v, x7 v ≠ 0) ∧ (∀ t ∈ T7, (orthGraph x7).IsNClique 3 t) ∧ T7.card = 12 ∧ 44 ≤ diag T7 ∧ (covered T7).card ≤ 32 ∧
    ∀ p : E, (failing T7 (cap x7 p)).card ≠ 1 := by
  have c12 : T7.card = 12 := by decide +kernel
  have cl : ∀ t ∈ T7, (orthGraph x7).IsNClique 3 t := fun t ht => by
    obtain ⟨h1, -, h3⟩ := T7_mem t ht
    refine ⟨fun v hv w hw hvw => ⟨hvw, ?_⟩, h1⟩
    unfold x7; rw [EuclideanSpace.inner_single_left]; simp [h3 v hv w hw hvw]
  have cv : (covered T7).card ≤ 32 := (Finset.card_le_univ _).trans (by decide)
  refine ⟨fun v h => ?_, cl, c12, ?_, cv, fun p h => ?_⟩
  · have := congrArg (fun z : E => ‖z‖) h
    simp [x7] at this
  · have g := diag_ge fun t ht => (cl t ht).card_eq
    have k : (covered T7).card ≤ 7 := (Finset.card_le_univ _).trans (by decide)
    omega
  · obtain ⟨t, ht⟩ := Finset.card_eq_one.1 h
    have m : t ∈ failing T7 (cap x7 p) := by rw [ht]; exact Finset.mem_singleton_self t
    obtain ⟨m1, m2⟩ := mem_fail.1 m
    have all : failing T7 (cap x7 p) = T7 := by
      refine Finset.ext fun s => ⟨fun h => (mem_fail.1 h).1, fun hs => mem_fail.2 ⟨hs, fun v hv hn => ?_⟩⟩
      obtain ⟨w, hw, e⟩ := (T7_mem t m1).2.1 (ax7 v)
      refine m2 w hw ?_
      have : x7 w = x7 v := by unfold x7; rw [e]
      change StarBases.Near p (x7 w); rw [this]; exact hn
    rw [all, c12] at h; omega

/-! ### The checks refuse changed data -/

/-- Degree 2: the row of the table passes, with `U` larger by `10⁻⁶` it does not. -/
theorem table_two : psd (Flow 2) (16533187187, -33066374375, 16533186187) = true ∧ psd (Flow 2) (16533187187, -33066374375 + 100000, 16533186187) = false := by decide +kernel

/-- Degree 6: with `F₆` smaller by `0.01` the row of the table fails. -/
theorem table_six : psd (Flow 6) (row 3) = true ∧ psd (Flow 6 - 10 ^ 29) (row 3) = false := by decide +kernel

/-- `4 ∑ zᵢ²` on the triangle `∑ zᵢ = 1` is at least 1 (the minimum is 4/3), not at least 2. -/
theorem triangle_ok : chk3 2 4 (tri3 (2, 0, 0) (0, 2, 0) (0, 0, 2) 1 [0, 0, 4]) = true ∧ chk3 2 4 (tri3 (2, 0, 0) (0, 2, 0) (0, 0, 2) 2 [0, 0, 4]) = false := by decide +kernel

end AveragedFrames
