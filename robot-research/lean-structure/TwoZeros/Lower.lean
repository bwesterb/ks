import TwoZeros.Unique
import OneCut.Small

/-! # The lower bound: the pairs of the 57 graphs, and forbidding 00 on nineteen rays -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive EighteenActive OneCut

namespace TwoZeros

/-! ### Three pairs with three different third rays, in each of the 57 graphs -/

/-- The kept pairs `i` and `j` of the graph with the table `rows` clash: some ray of `i` and some ray of `j` are at a
right angle, or have a common neighbour among the seventeen. -/
def clash (rows : List ℕ) (i j : ℕ) : Bool :=
  decide (∃ a ∈ ({2 * i, 2 * i + 1} : Finset ℕ), ∃ b ∈ ({2 * j, 2 * j + 1} : Finset ℕ),
    bit rows a b = true ∨ ∃ z ∈ Finset.range 17, bit rows z a = true ∧ bit rows z b = true)

/-- **In each of the 57 graphs some three of the kept pairs clash, any two of them.**  No interval test. -/
theorem three_clash : ∀ g ∈ graphs17, g.k ≤ 8 ∧ (∀ i ∈ Finset.range g.k, bit g.rows (2 * i) (2 * i + 1) = true) ∧
    ∃ i ∈ Finset.range g.k, ∃ j ∈ Finset.range g.k, ∃ m ∈ Finset.range g.k, i ≠ j ∧ i ≠ m ∧ j ≠ m ∧
      clash g.rows i j = true ∧ clash g.rows i m = true ∧ clash g.rows j m = true := by decide +kernel

variable {g : Case} {z : ℕ → E} {p : E}

/-- Two pairs that clash have different third rays: a common third ray `h` is at a right angle to the state.  A
common neighbour of two rays would be on the line of `h`; two rays at a right angle, both at a right angle to `h`,
would be partners. -/
theorem apart (h : Placement17 g z p) (hk : g.k ≤ 8)
    (hb : ∀ i ∈ Finset.range g.k, bit g.rows (2 * i) (2 * i + 1) = true) {i j : ℕ} (hi : i < g.k) (hj : j < g.k)
    (hij : i ≠ j) (hc : clash g.rows i j = true) {u : E} (hu : u ≠ 0) (i0 : ⟪u, z (2 * i)⟫_ℝ = 0)
    (i1 : ⟪u, z (2 * i + 1)⟫_ℝ = 0) (j0 : ⟪u, z (2 * j)⟫_ℝ = 0) (j1 : ⟪u, z (2 * j + 1)⟫_ℝ = 0) : False := by
  have hup : ⟪u, p⟫_ℝ = 0 := by
    obtain ⟨r, s, e⟩ := Submodule.mem_span_pair.1 (h.spans i hi)
    rw [← e, inner_add_right, real_inner_smul_right, real_inner_smul_right, i0, i1]; simp
  have hp := h.orth (2 * i) (by omega) (2 * i + 1) (by omega) (hb i (Finset.mem_range.2 hi))
  obtain ⟨a, ha, b, hb', hc⟩ := of_decide_eq_true hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb'
  have la : a < 17 := by omega
  have lb : b < 17 := by omega
  have hab : a ≠ b := by omega
  have ua : ⟪u, z a⟫_ℝ = 0 := by rcases ha with rfl | rfl <;> assumption
  have ub : ⟪u, z b⟫_ℝ = 0 := by rcases hb' with rfl | rfl <;> assumption
  rcases hc with hc | ⟨m, hm, m1, m2⟩
  · have ob := h.orth a la b lb hc
    obtain ⟨a', la', na, oa', ua'⟩ : ∃ a' < 17, a' ≠ b ∧ ⟪z a, z a'⟫_ℝ = 0 ∧ ⟪u, z a'⟫_ℝ = 0 := by
      rcases ha with rfl | rfl
      · exact ⟨2 * i + 1, by omega, by omega, hp, i1⟩
      · exact ⟨2 * i, by omega, by omega, symm0 hp, i0⟩
    obtain ⟨r, e⟩ := FifteenActive.perp_unique hu (h.ne_zero a la) ua (h.ne_zero a' la') (symm0 ub) (symm0 ob)
      (symm0 ua') (symm0 oa')
    exact h.not_parallel a' la' b lb na r e
  · have lm := Finset.mem_range.1 hm
    obtain ⟨r, e⟩ := BowTies.perp_unique (h.ne_zero a la) hu (h.not_parallel a la b lb hab) ua ub
      (h.orth m lm a la m1) (h.orth m lm b lb m2)
    exact (h.active m lm).1 (by rw [e, real_inner_smul_left, hup, mul_zero])

/-- **The check at 17 follows from the search at 17**: no interval test is needed for it. -/
theorem noTwoThirds17_of (h : Search17With graphs17) : NoTwoThirds17 := by
  classical
  intro W _ y p C hm u w hu hw
  obtain ⟨g, hg, l, hl, hP, hk⟩ := h W y p C hm
  obtain ⟨k8, hb, i, hi, j, hj, m, hm', ij, im, jm, c1, c2, c3⟩ := three_clash g hg
  rw [Finset.mem_range] at hi hj hm'
  by_contra hno
  push Not at hno
  -- every kept pair is completed by `u` or by `w`
  have key : ∀ i < g.k, (⟪u, y (l (2 * i))⟫_ℝ = 0 ∧ ⟪u, y (l (2 * i + 1))⟫_ℝ = 0) ∨
      (⟪w, y (l (2 * i))⟫_ℝ = 0 ∧ ⟪w, y (l (2 * i + 1))⟫_ℝ = 0) := by
    intro i hi
    obtain ⟨t, ht, ht'⟩ := hk i hi
    have et : t = {l (2 * i), l (2 * i + 1)} := by ext w; simpa using ht' w
    have hne : l (2 * i) ≠ l (2 * i + 1) := fun e => by
      have := hl.injOn (show 2 * i ∈ Set.Iio 17 from by simp; omega) (show 2 * i + 1 ∈ Set.Iio 17 from by simp; omega) e
      omega
    by_cases hA : ∃ a ∈ t, ⟪u, y a⟫_ℝ ≠ 0
    · have := hno t ht (by rw [et]; exact Finset.card_pair hne) hA
      exact Or.inr ⟨this _ (by simp [et]), this _ (by simp [et])⟩
    · push Not at hA
      exact Or.inl ⟨hA _ (by simp [et]), hA _ (by simp [et])⟩
  have ap := fun {i j : ℕ} (hi : i < g.k) (hj : j < g.k) (hij : i ≠ j) (hc : clash g.rows i j = true) {u : E}
    (hu : u ≠ 0) => apart hP k8 hb hi hj hij hc hu
  rcases key i hi with a | a <;> rcases key j hj with b | b <;> rcases key m hm' with c | c
  exacts [ap hi hj ij c1 hu a.1 a.2 b.1 b.2, ap hi hj ij c1 hu a.1 a.2 b.1 b.2, ap hi hm' im c2 hu a.1 a.2 c.1 c.2,
    ap hj hm' jm c3 hw b.1 b.2 c.1 c.2, ap hj hm' jm c3 hu b.1 b.2 c.1 c.2, ap hi hm' im c2 hw a.1 a.2 c.1 c.2,
    ap hi hj ij c1 hw a.1 a.2 b.1 b.2, ap hi hj ij c1 hw a.1 a.2 b.1 b.2]

/-- The new search statement contains the old one. -/
theorem Search17With.search17 {L : List Case} (h : Search17With L) : Search17 L := fun W _ y p C hm => by
  obtain ⟨g, hg, l, hl, hP, -⟩ := h W y p C hm
  exact ⟨g, hg, l, hl, hP⟩

/-! ### Forbidding 00 -/

variable {Y : Type} {y : Y → E} {a b : Y}

/-- **Adding the common perpendicular.**  If 00 is forbidden on `a`, `b`, then a ray `v` at right angles to both is
forced to 0: a ray of the set, or one more ray `q`. -/
theorem add_perp (hy : IsRays y) (hab : a ≠ b) (hf : ForbidsZeroZero y a b) :
    (∃ v, Orth y v a ∧ Orth y v b ∧ Forced y v) ∨
      ∃ q : E, IsRays (fun o : Option Y => o.elim q y) ∧ Orth (fun o : Option Y => o.elim q y) none (some a) ∧
        Orth (fun o : Option Y => o.elim q y) none (some b) ∧ Forced (fun o : Option Y => o.elim q y) none := by
  obtain ⟨q, q0, qa, qb⟩ := exists_perp2 (hy.ne_zero a) (hy.not_parallel a b hab)
  by_cases hp : ∃ j, ∃ r : ℝ, y j = r • q
  · obtain ⟨j, r, hj⟩ := hp
    have ja : Orth y j a := by rw [Orth, hj, inner_smul_left, qa, mul_zero]
    have jb : Orth y j b := by rw [Orth, hj, inner_smul_left, qb, mul_zero]
    refine Or.inl ⟨j, ja, jb, fun c hc hjc => ?_⟩
    rcases hf c hc with k | k
    exacts [hc.not_orth j hjc a k (hy.ne_of_orth ja) ja, hc.not_orth j hjc b k (hy.ne_of_orth jb) jb]
  · push Not at hp
    refine Or.inr ⟨q, ⟨fun o => ?_, fun o o' hne r => ?_⟩, qa, qb, fun c hc hpc => ?_⟩
    · cases o
      exacts [q0, hy.ne_zero _]
    · cases o <;> cases o'
      · exact absurd rfl hne
      · exact hp _ r
      · rename_i j
        intro e
        have e : q = r • y j := e
        have r0 : r ≠ 0 := by rintro rfl; exact q0 (by rw [e, zero_smul])
        exact hp j r⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ r0, one_smul])
      · exact hy.not_parallel _ _ (fun e => hne (congrArg some e)) r
    · rcases hf _ (isColouring_some hc) with k | k
      exacts [hc.not_orth none hpc (some a) k (by simp) qa, hc.not_orth none hpc (some b) k (by simp) qb]
where
  /-- A colouring with one more ray gives one of the old rays. -/
  isColouring_some {q : E} {c : Set (Option Y)} (hc : IsColouring (fun o : Option Y => o.elim q y) Set.univ c) :
      IsColouring y Set.univ (some ⁻¹' c) :=
    ⟨fun _ _ => trivial, fun v hv w hw hvw => hc.not_orth (some v) hv (some w) hw (by simpa using hvw),
      fun T hT _ => hc.meets (fun i => some (T i)) hT fun _ => trivial⟩

/-- **Forbidding 00 on two rays needs twenty rays**, given the searches at 15 and 16 active rays and the check at
17. -/
theorem zeroZeroNeeds_of_check (h : Enumeration) (h16 : OnlyOne16) (h17 : NoTwoThirds17) : ZeroZeroNeeds 20 := by
  classical
  intro Y _ y a b hy hab hf
  have h20 := zeroNeeds_twenty h h16
  rcases add_perp hy hab hf with ⟨v, -, -, hv⟩ | ⟨q, hz, qa, qb, hv⟩
  · exact h20 Y y v hy hv
  · have h1 := h20 _ _ _ hz hv
    by_contra hlt
    rw [Fintype.card_option] at h1
    obtain ⟨c, hc, ca, cb⟩ := (isTwenty_of_forced h h16 h17 hz hv (by rw [Fintype.card_option]; omega)).zero_zero hz
      qa qb
    rcases hf _ (add_perp.isColouring_some hc) with k | k
    exacts [ca k, cb k]

end TwoZeros
