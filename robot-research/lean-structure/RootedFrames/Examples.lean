import RootedFrames.Forms
import SixResidual.Peres

/-!
# Controls

READ THIS.  `bad_only_repair`, `bad_discarded`, `bad_coloured`: a form of line 33 (087) that satisfies every other condition and that the repair test discards, by the kernel; `good_passes`: another form of line 33 passes.
`peres`: the test is met by a real system without a colouring (Peres' 33 rays with 13 bases).  `four_turned`: five real bases that pass the test and have a colouring: the test is necessary, not sufficient.
-/

open scoped InnerProductSpace
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual TwoThreefold SevenApart30
open TwelveInterior hiding pos

namespace RootedFrames

open Place

set_option maxRecDepth 100000

/-! ### Line 33 -/

/-- The twelve bases of line 33 in the numbering of `FivePath`: `F = 0 1 2`, `U = 0 3 4`, `V = 1 5 6`, `A = 3 7 8`, `B = 5 9 10`, three pairs of bases, one isolated base. -/
def list33 : List (Fin 29 × Fin 29 × Fin 29) := [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 7, 8), (5, 9, 10), (11, 12, 13), (11, 14, 15), (16, 17, 18), (16, 19, 20), (21, 22, 23), (21, 24, 25), (26, 27, 28)]

/-- `F` as the frame. -/
def F33 : Fin 3 → Fin 29 := ![0, 1, 2]

/-- Words 01, 02 at `A`, `B`; the pairs 012 - 012, 03 - 03 with a common normal, 012 - 012; the isolated base 012.  The octant 0 is in every word. -/
def bad : Fin 29 → Place := ![.axis 0, .axis 1, .axis 2, .plane 0 true, .plane 0 false, .plane 1 true, .plane 1 false, .inner 0, .inner 1, .inner 0, .inner 2, .inner 0, .inner 1, .inner 2, .inner 1, .inner 2,
  .plane 2 true, .inner 0, .inner 3, .inner 0, .inner 3, .inner 0, .inner 1, .inner 2, .inner 1, .inner 2, .inner 0, .inner 1, .inner 2]

/-- The same with the words 012 - 013, 03 - 03, 023 - 123 and 012. -/
def good : Fin 29 → Place := ![.axis 0, .axis 1, .axis 2, .plane 0 true, .plane 0 false, .plane 1 true, .plane 1 false, .inner 0, .inner 1, .inner 0, .inner 2, .inner 0, .inner 1, .inner 2, .inner 1, .inner 3,
  .plane 2 true, .inner 0, .inner 3, .inner 0, .inner 3, .inner 3, .inner 0, .inner 2, .inner 1, .inner 2, .inner 0, .inner 1, .inner 2]

/-- Everything but the repair test holds: the frame, the labels in each base, the common interior rays. -/
theorem bad_only_repair : (∀ v i, bad v = axis i ↔ v = F33 i) ∧ (list33.all fun t => May (bad t.1) (bad t.2.1) && May (bad t.1) (bad t.2.2) && May (bad t.2.1) (bad t.2.2)) = true ∧
    (list33.all fun t => list33.all fun u => [0, 1, 2].all fun i => !(sideB bad i t && sideB bad i u && commonB bad t u) || decide (trio t = trio u)) = true := by decide +kernel

/-- **Discarded by the kernel.** -/
theorem bad_discarded : passes bad F33 list33 = false := by decide +kernel
theorem good_passes : passes good F33 list33 = true := by decide +kernel

/-- **No system without a colouring has this form**: 29 real rays with the bases of line 33 and these labels have a colouring, whatever other right angles there are. -/
theorem bad_coloured {x : Fin 29 → E} {e : Fin 3 → E} (hx : Cutting.IsRays x) (he : Orthonormal ℝ e) (hT : ∀ t ∈ basesOf list33, (orthGraph x).IsNClique 3 t) (h : ∀ v, placeOf x e v = bad v) : Coloured x (basesOf list33) := by
  have k : placeOf x e = bad := funext h
  exact discard hx he (F := F33) (fun i => (label_axis hx.ne_zero he).1 ((h _).trans ((bad_only_repair.1 _ i).2 rfl))) hT (by rw [k]; exact bad_discarded)

/-- **A symmetry of line 33**: the two halves of the path exchanged, the axes 0 and 1 exchanged. -/
def sw : Fin 29 → Fin 29 := ![1, 0, 2, 5, 6, 3, 4, 9, 10, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]
theorem sw_sw : ∀ v, sw (sw v) = v := by decide +kernel
def swap33 : Equiv.Perm (Fin 29) := ⟨sw, sw, sw_sw, sw_sw⟩
theorem swap33_symm : IsSymm F33 list33 swap33 (Equiv.swap 0 1) := by
  have k : (list33.all fun t => list33.any fun u => u == (sw t.1, sw t.2.1, sw t.2.2) || u == (sw t.2.1, sw t.1, sw t.2.2)) = true := by decide +kernel
  have a : ∀ t ∈ list33, ∃ u ∈ list33, u = (sw t.1, sw t.2.1, sw t.2.2) ∨ u = (sw t.2.1, sw t.1, sw t.2.2) := fun t ht => by
    obtain ⟨u, hu, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 k t ht)
    exact ⟨u, hu, by simpa only [Bool.or_eq_true, beq_iff_eq] using e⟩
  refine ⟨fun t ht => ?_, fun i => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := mem_basesOf.1 ht
    obtain ⟨v, hv, e⟩ := a u hu
    refine mem_basesOf.2 ⟨v, hv, ?_⟩
    rcases e with rfl | rfl
    · simp [trio, Finset.map_insert, swap33]
    · simp [trio, Finset.map_insert, swap33, Finset.insert_comm]
  · change sw (F33 (Equiv.swap 0 1 i)) = F33 i
    revert i; decide +kernel
/-- The exchanged form passes the test too, and is a different form. -/
theorem swapped_passes : passes (act swap33 (Equiv.swap 0 1) 0 good) F33 list33 = true ∧ act swap33 (Equiv.swap 0 1) 0 good 12 ≠ good 12 := by decide +kernel

/-! ### A real system without a colouring -/

/-- **The hypotheses can be met, and then the test is passed**: the 33 rays of Peres with thirteen bases and the coordinate frame. -/
theorem peres : Cutting.IsRays Peres.ray ∧ (∀ t ∈ Peres.T13, (orthGraph Peres.ray).IsNClique 3 t) ∧ ¬Coloured Peres.ray Peres.T13 ∧
    ∃ e : Fin 3 → E, Orthonormal ℝ e ∧ (∀ i, OnLine Peres.ray (e i) (Peres.axis i)) ∧ passes (placeOf Peres.ray e) Peres.axis Peres.required = true := by
  have r : Cutting.IsRays Peres.ray := ⟨Peres.isKS.ne_zero, Peres.isKS.not_parallel⟩
  have c : ∀ t ∈ Peres.T13, (orthGraph Peres.ray).IsNClique 3 t := fun t ht => mem_allBases.1 (Peres.sharp_thirteen.1 ht)
  have u : ¬Coloured Peres.ray Peres.T13 := by
    rintro ⟨s, hs, m⟩
    obtain ⟨t, ht, k⟩ := Peres.sharp_thirteen.2.2.1 s fun v hv w hw n o => hs v hv w hw ⟨n, o⟩
    obtain ⟨v, hv, l⟩ := m t ht
    exact k v hv l
  exact ⟨r, c, u, exists_passes (L := Peres.required) r c u fun i j ij => Peres.frame_orthonormal.2 ij⟩

/-! ### The converse fails -/

/-- The axes, and the base `(1,2,2), (2,1,-2), (2,-2,1)` with four choices of signs of the coordinates. -/
def w4 : Fin 15 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 2, 2], ![2, 1, -2], ![2, -2, 1], ![-1, 2, 2], ![-2, 1, -2], ![-2, -2, 1], ![1, -2, 2], ![2, -1, -2], ![2, 2, 1], ![1, 2, -2], ![2, 1, 2],
  ![2, -2, -1]]
noncomputable def x4 (v : Fin 15) : E := WithLp.toLp 2 fun i => (w4 v i : ℝ)
def T4 : List (Fin 15 × Fin 15 × Fin 15) := [(0, 1, 2), (3, 4, 5), (6, 7, 8), (9, 10, 11), (12, 13, 14)]
def lab4 : Fin 15 → Place := ![.axis 0, .axis 1, .axis 2, .inner 0, .inner 3, .inner 2, .inner 1, .inner 2, .inner 3, .inner 2, .inner 1, .inner 0, .inner 3, .inner 0, .inner 1]
noncomputable def e4 (i : Fin 3) : E := EuclideanSpace.single i (1 : ℝ)

def dot4 (v w : Fin 15) : ℤ := w4 v 0 * w4 w 0 + w4 v 1 * w4 w 1 + w4 v 2 * w4 w 2

theorem inner4 (v w : Fin 15) : ⟪x4 v, x4 w⟫_ℝ = (dot4 v w : ℝ) := by
  simp only [x4, dot4, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; push_cast; ring

theorem adj4 (v w : Fin 15) : (orthGraph x4).Adj v w ↔ v ≠ w ∧ dot4 v w = 0 := by
  rw [orthGraph_adj, inner4]; norm_cast

theorem e4_orthonormal : Orthonormal ℝ e4 := EuclideanSpace.orthonormal_single

theorem at4 (v : Fin 15) (i : Fin 3) : at_ x4 e4 v i = (w4 v i : ℝ) := by
  change ⟪EuclideanSpace.single i (1 : ℝ), x4 v⟫_ℝ = _
  rw [EuclideanSpace.inner_single_left]; simp [x4]

theorem place4 (v : Fin 15) : placeOf x4 e4 v = lab4 v := by
  have k : ∀ v, (∃ i, lab4 v = axis i ∧ w4 v i ≠ 0 ∧ ∀ j, j ≠ i → w4 v j = 0) ∨ ∃ q, lab4 v = inner q ∧ ∃ b : Bool, ∀ i, 0 < (if b then 1 else -1) * ((if q = i.succ then -1 else 1) * w4 v i) := by decide +kernel
  rcases k v with ⟨i, h, a, b⟩ | ⟨q, h, b, a⟩
  · rw [h]; exact place_of_ax ⟨by rw [at4]; exact_mod_cast a, fun j hj => by rw [at4]; exact_mod_cast b j hj⟩
  · rw [h]
    refine place_of_oct ⟨if b then 1 else -1, fun i => ?_⟩
    rw [at4]; unfold SixResidual.sg
    exact_mod_cast a i

/-- **The test is not sufficient**: five real bases (fifteen rays on different lines) whose labels for the first base pass, with a colouring. -/
theorem four_turned : Cutting.IsRays x4 ∧ (∀ t ∈ basesOf T4, (orthGraph x4).IsNClique 3 t) ∧ passes (placeOf x4 e4) ![0, 1, 2] T4 = true ∧ Coloured x4 (basesOf T4) := by
  refine ⟨⟨fun v h => ?_, fun v w n r h => ?_⟩, fun t ht => ?_, ?_, {v | v ∈ ([0, 3, 6, 9, 12] : List (Fin 15))}, fun v hv w hw a => ?_, ?_⟩
  · have k : ∀ v, dot4 v v ≠ 0 := by decide +kernel
    have := inner4 v v; rw [h, inner_zero_left] at this; exact k v (by exact_mod_cast this.symm)
  · -- equality in Cauchy-Schwarz fails
    have k : ∀ v w, v ≠ w → dot4 v w * dot4 v w ≠ dot4 v v * dot4 w w := by decide +kernel
    refine k v w n ?_
    have a := inner4 v w; have b := inner4 w w; have c := inner4 v v
    rw [h, inner_smul_right, c] at a; rw [h, inner_smul_left, inner_smul_right, c] at b
    simp only [conj_trivial] at b
    have : ((dot4 v w * dot4 v w : ℤ) : ℝ) = ((dot4 v v * dot4 w w : ℤ) : ℝ) := by push_cast; rw [← a, ← b]; ring
    exact_mod_cast this
  · have k : ∀ t ∈ T4, (t.1 ≠ t.2.1 ∧ dot4 t.1 t.2.1 = 0) ∧ (t.1 ≠ t.2.2 ∧ dot4 t.1 t.2.2 = 0) ∧ t.2.1 ≠ t.2.2 ∧ dot4 t.2.1 t.2.2 = 0 := by decide +kernel
    obtain ⟨u, hu, rfl⟩ := mem_basesOf.1 ht
    obtain ⟨a, b, c⟩ := k u hu
    exact SimpleGraph.is3Clique_iff.2 ⟨u.1, u.2.1, u.2.2, (adj4 _ _).2 a, (adj4 _ _).2 b, (adj4 _ _).2 c, rfl⟩
  · rw [show placeOf x4 e4 = lab4 from funext place4]; decide +kernel
  · have k : ∀ v w, v ∈ ([0, 3, 6, 9, 12] : List (Fin 15)) → w ∈ ([0, 3, 6, 9, 12] : List (Fin 15)) → v ≠ w → dot4 v w ≠ 0 := by decide +kernel
    exact k v w hv hw ((adj4 v w).1 a).1 ((adj4 v w).1 a).2
  · have k : ∀ t ∈ T4, t.1 ∈ ([0, 3, 6, 9, 12] : List (Fin 15)) := by decide +kernel
    intro t ht
    obtain ⟨u, hu, rfl⟩ := mem_basesOf.1 ht
    exact ⟨u.1, by simp [trio], k u hu⟩

end RootedFrames
