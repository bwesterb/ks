import RingsOfTransfers.Pentagon

/-!
# Returning to the starting island: the main theorems (math-model 038c)

Definitions: `Statement.lean`.  In all theorems `T` is any finite list of bases without a colouring.
-/

open scoped InnerProductSpace
open Classical TriangleRules OneMistake TouchingIslands

namespace RingsOfTransfers
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {m : ℕ} {S : ZMod m → Set V} {F : ZMod m → Finset V} {r w : ZMod m → V} {e : ZMod m → E}

/-! ### Section 1 -/

/-- **A closed walk of transfers comes from one induced odd cycle** of `m ≥ 5` vertices, all in exactly two bases; every missed base contains one
edge of it; the failure moves by two steps around the cycle; the selection on the cycle is the window (1).  For any graph without a four-cycle and
any list of triangles without a colouring; no geometry. -/
theorem ring_of_walk {G : SimpleGraph V} (hG : Sys G T) (W : ClosedWalk G T m S F) : ∃ r w, IsRingOf G T m S F r w := by
  obtain ⟨b, C⟩ := exists_core hG W
  obtain ⟨w, hw⟩ := C.ring hG W
  exact ⟨_, w, hw⟩

/-- The steps themselves: every step is a transfer in the sense of `TouchingIslands`, so the exchanged vertices are joined, and the bases missed
before and after are disjoint. -/
theorem steps {G : SimpleGraph V} (hG : Sys G T) (W : ClosedWalk G T m S F) (k : ZMod m) :
    Disjoint (F k) (F (k + 1)) := by
  have m3 := W.three
  obtain ⟨u, hu, y, hy, e⟩ := W.step k
  have hyS : y ∈ S (k + 1) := by rw [e]; exact Set.mem_insert _ _
  have ne : F k ≠ F (k + 1) := fun q => cast_ne (m := m) 1 one_pos (by omega) (by push_cast; linear_combination -W.inj q)
  obtain ⟨y', h1, h2⟩ := (W.single (k + 1)).met (W.single k).miss.1 ne
  obtain ⟨u', h3, h4⟩ := (W.single k).met (W.single (k + 1)).miss.1 (Ne.symm ne)
  have yF : y ∈ F k := by
    rw [e] at h2; rcases h2 with q | q
    · rwa [← q]
    · exact absurd q.1 ((W.single k).miss.2 _ h1)
  have uF : u ∈ F (k + 1) := by
    by_contra c
    have : u' ≠ u := by rintro rfl; exact c h3
    exact (W.single (k + 1)).miss.2 _ h3 (by rw [e]; exact Set.mem_insert_of_mem _ ⟨h4, this⟩)
  have uS : u ∉ S (k + 1) := fun q => (W.single (k + 1)).miss.2 _ uF q
  obtain ⟨z, hz, a⟩ := (W.single k).blocked hG ((W.single (k + 1)).sub hyS) hy
  have : z = u := by
    by_contra c
    exact (W.single (k + 1)).one.indep y hyS z (by rw [e]; exact Set.mem_insert_of_mem _ ⟨hz, c⟩) a
  subst this
  exact disjoint_of hG (W.single k) (W.single (k + 1)) yF uF a.symm hu hyS

/-! ### Sections 2 and 3 -/

/-- **A closed walk through islands.**  The ring of the walk has representatives `e` with all products of nonconsecutive rays positive; every ray
selected all the time has products of one sign with all `e i`; the third rays `w i` are different; each `w i` is orthogonal to a ray that is
selected all the time, at least three such rays occur, they lie on no missed base and no two of them in one base.  Hence at least
`2m + 3` rays in bases and `m + 3` bases.  Consecutive islands need not touch. -/
theorem ring_of_islands (hU : RaySystem x T) (W : IslandWalk x T m S F) : ∃ (r w : ZMod m → V) (e : ZMod m → E),
    IsRingOf (orthGraph x) T m S F r w ∧ PositiveRing x m r e ∧ (∀ a ∈ fixedSet S, ∀ i j, 0 < ⟪ray x a, e i⟫_ℝ * ⟪ray x a, e j⟫_ℝ) ∧
    Function.Injective w ∧
    (∃ A : Finset V, 3 ≤ A.card ∧ (∀ a ∈ A, a ∈ fixedSet S ∧ ∃ i, (orthGraph x).Adj (w i) a) ∧ ∀ i, ∃ a ∈ A, (orthGraph x).Adj (w i) a) ∧
    (∀ a ∈ fixedSet S, (∀ k, a ∉ F k) ∧ ∀ a' ∈ fixedSet S, ∀ t ∈ T, a ∈ t → a' ∈ t → a' = a) ∧
    2 * m + 3 ≤ (used T).ncard ∧ m + 3 ≤ T.card := by
  obtain ⟨r, w, e, R, P, h⟩ := exists_ring hU W
  exact ⟨r, w, e, R, P, h, third_inj hU W.walk R P, three_blockers hU W.walk R P, fun a ha => fixed_bases hU.sys W.walk ha,
    ring_count hU W.walk R P⟩

/-- So a closed walk of transfers through islands needs at least 13 rays in bases and 8 bases. -/
theorem thirteen_rays (hU : RaySystem x T) (W : IslandWalk x T m S F) : 13 ≤ (used T).ncard ∧ 8 ≤ T.card := by
  obtain ⟨r, w, e, R, -, -, -, -, -, h1, h2⟩ := ring_of_islands hU W
  have := R.five
  omega

/-- **The turning cost** (math-model 060d): the turns along the ring sum to more than `π √2`. -/
theorem turning_cost (hU : RaySystem x T) (W : IslandWalk x T m S F) (R : IsRingOf (orthGraph x) T m S F r w) (P : PositiveRing x m r e) :
    haveI : NeZero m := ⟨by have := R.five; omega⟩
    Real.pi * √2 < ∑ i, turnAt e i := by
  have h : OddRings.IsRing m e := ⟨R.odd, P.unit hU, P.next⟩
  have t := OddRings.total_gt h
  have q : ∀ i, OddRings.turn e i = turnAt e i := fun i => by
    unfold OddRings.turn OddRings.diag turnAt
    rw [abs_of_pos (turn_cos hU W R P i).1]
  simp only [q] at t
  exact t

/-! ### Section 4: see also `touch_iff`, for any two islands that differ by one exchange -/

/-- **The touch test (2)** for the islands at times `k` and `k+1`, which exchange the ring rays at the places `i = -2k-1` and `i+1`. -/
theorem touch_test_ring (hU : RaySystem x T) (W : IslandWalk x T m S F) (R : IsRingOf (orthGraph x) T m S F r w) (P : PositiveRing x m r e)
    (hfix : ∀ a ∈ fixedSet S, ∀ i j, 0 < ⟪ray x a, e i⟫_ℝ * ⟪ray x a, e j⟫_ℝ) (k : ZMod m) :
    Touch (openCaps x (S k)) (openCaps x (S (k + 1))) ↔
      (∀ a ∈ fixedSet S, 1 ≤ |⟪ray x a, e (-2 * k - 1) + e (-2 * k)⟫_ℝ|) ∧
      ∀ s : ℕ, s + 1 < (m - 1) / 2 → 1 ≤ ⟪e (-2 * k - 1 + 3 + 2 * s), e (-2 * k - 1) + e (-2 * k)⟫_ℝ := touch_test hU W R P hfix k

/-- **A full circuit of touches**: the turn conditions (3); and for a pentagon every turn is at least `arccos (1 - ρ²)`, `ρ` the root in (0,1) of
`3ρ + ρ² - ρ³ = 1`, which is more than 25 degrees. -/
theorem circuit (hU : RaySystem x T) (W : IslandWalk x T m S F) (R : IsRingOf (orthGraph x) T m S F r w) (P : PositiveRing x m r e)
    (hfix : ∀ a ∈ fixedSet S, ∀ i j, 0 < ⟪ray x a, e i⟫_ℝ * ⟪ray x a, e j⟫_ℝ)
    (ht : ∀ k, Touch (openCaps x (S k)) (openCaps x (S (k + 1)))) (i : ZMod m) :
    (0 < turnAt e i ∧ turnAt e i < Real.pi / 2) ∧
    Real.tan (turnAt e i / 2) ≤ Real.sin (turnAt e (i + 1)) ∧ Real.tan (turnAt e (i + 1) / 2) ≤ Real.sin (turnAt e i) ∧
    (m = 5 → ∀ ρ : ℝ, 0 < ρ → ρ < 1 → 3 * ρ + ρ ^ 2 - ρ ^ 3 = 1 →
      Real.arccos (1 - ρ ^ 2) ≤ turnAt e i ∧ 25 * (Real.pi / 180) < turnAt e i) := by
  have c := turn_cos hU W R P i
  refine ⟨⟨Real.arccos_pos.2 c.2, Real.arccos_lt_pi_div_two.2 c.1⟩, (turn_conditions hU W R P hfix ht i).1, (turn_conditions hU W R P hfix ht i).2, ?_⟩
  rintro rfl ρ r0 r1 hr
  have := pentagon hU W R P hfix ht r0 r1 hr i
  exact ⟨this, (more_than_25 r0 r1 hr).2.2.trans_le this⟩

end RingsOfTransfers
