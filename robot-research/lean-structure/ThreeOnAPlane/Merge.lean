import ThreeOnAPlane.Certs
import ThreeOnAPlane.Rigid

/-! # Seventeen active rays and three rays in the plane: only A and B (math-model 053, section 3)

The text starts from the 1386 graphs before the last filter, has 955 ways to give the kept pairs three third rays, and
an interval test leaves two.  Here: the 57 graphs after the last filter have 24 ways, and 22 of them are excluded by
interval certificates that the kernel checks. -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive EighteenActive TwoZeros

namespace ThreeOnAPlane

/-! ### Giving a third ray to each kept pair -/

/-- All lists of `k` third rays (0, 1, 2) for the pairs 0, ..., k-1 such that pairs that clash differ. -/
def lists (rows : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (lists rows k).flatMap fun a =>
      ([0, 1, 2].filter fun c => (List.range k).all fun j => !(a.getD j 3 == c && clash rows j k)).map fun c => a ++ [c]

theorem mem_lists {rows : List ℕ} {f : ℕ → ℕ} : ∀ k, (∀ i < k, f i < 3) →
    (∀ i < k, ∀ j < i, f j = f i → clash rows j i = false) → (List.range k).map f ∈ lists rows k := by
  intro k
  induction k with
  | zero => intro _ _; simp [lists]
  | succ k ih =>
    intro h1 h2
    rw [lists, List.mem_flatMap]
    refine ⟨_, ih (fun i hi => h1 i (by omega)) (fun i hi => h2 i (by omega)), ?_⟩
    rw [List.mem_map]
    refine ⟨f k, List.mem_filter.2 ⟨?_, ?_⟩, by rw [List.range_succ, List.map_append]; rfl⟩
    · have := h1 k (by omega); interval_cases f k <;> simp
    · rw [List.all_eq_true]
      intro j hj
      have hj := List.mem_range.1 hj
      by_cases e : f j = f k
      · rw [h2 k (by omega) j hj e]; simp
      · simp [hj, e]

/-- The orders of the three third rays. -/
def perms : List (List ℕ) := [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

/-- **Up to the order of the three third rays there are 24 ways.** -/
theorem lists_ways : ∀ i ∈ Finset.range 57, ∀ a ∈ lists (graph17 i).rows (graph17 i).k,
    ∃ π ∈ perms, ∃ q ∈ ways, q.1 = i ∧ a = q.2.map fun x => π.getD x 0 := by decide +kernel

/-! ### The graph with 21 labels -/

/-- The right angles: the graph `g` on 0 to 16, the third ray `17 + a i` of the pair `i`, and the pole 20. -/
def joined (g : Case) (a : List ℕ) : ℕ :=
  put (put (put ((List.range g.k).foldl
      (fun M i => put (put M (17 + a.getD i 0) (2 * i)) (17 + a.getD i 0) (2 * i + 1))
      (pairs17.foldl (fun M q => bif bit g.rows q.1 q.2 then put M q.1 q.2 else M) 0)) 17 20) 18 20) 19 20

/-- The vectors: `z` on 0 to 16, the third rays `s 0`, `s 1`, `s 2` on 17, 18, 19, and `p`. -/
noncomputable def joinVec (z s : ℕ → E) (p : E) (i : ℕ) : E :=
  if i < 17 then z i else if i < 20 then s (i - 17) else p

variable {g : Case} {z s : ℕ → E} {p : E}

theorem joinVec_lt {i : ℕ} (hi : i < 17) : joinVec z s p i = z i := by simp [joinVec, hi]
theorem joinVec_side {i : ℕ} (hi : i < 3) : joinVec z s p (17 + i) = s i := by
  have : 17 + i < 20 := by omega
  simp [joinVec, this]
theorem joinVec_pole {i : ℕ} (hi : 20 ≤ i) : joinVec z s p i = p := by
  have h1 : ¬i < 17 := by omega
  have h2 : ¬i < 20 := by omega
  simp [joinVec, h1, h2]

theorem joined_model (h : Placement17 g z p) (hk : g.k ≤ 8) {a : List ℕ} (ha : ∀ i < g.k, a.getD i 0 < 3)
    (s0 : ∀ i < 3, s i ≠ 0) (sp : ∀ i < 3, ⟪s i, p⟫_ℝ = 0)
    (hs : ∀ i < g.k, ⟪s (a.getD i 0), z (2 * i)⟫_ℝ = 0 ∧ ⟪s (a.getD i 0), z (2 * i + 1)⟫_ℝ = 0) :
    Model (joined g a) (joinVec z s p) := by
  have m0 : Model 0 (joinVec z s p) := by
    refine ⟨fun i => ?_, fun i _ j _ h => by rw [edge_eq, Nat.zero_testBit] at h; exact absurd h (by decide)⟩
    by_cases h1 : i < 17
    · rw [joinVec_lt h1]; exact h.ne_zero i h1
    by_cases h2 : i < 20
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 17 ≤ i by omega)
      rw [joinVec_side (by omega)]; exact s0 j (by omega)
    · rw [joinVec_pole (by omega)]; exact h.state
  have m1 := foldl_model (fun M q => bif bit g.rows q.1 q.2 then put M q.1 q.2 else M) pairs17
    (fun q hq M hM => by
      obtain ⟨q1, q2⟩ : q.1 < 17 ∧ q.2 < 17 := by
        simp only [pairs17, List.mem_flatMap, List.mem_map, List.mem_range] at hq
        obtain ⟨i, hi, j, hj, rfl⟩ := hq; exact ⟨hi, hj⟩
      cases e : bit g.rows q.1 q.2
      · exact hM
      · exact hM.put (by omega) (by omega) (by rw [joinVec_lt q1, joinVec_lt q2]; exact h.orth _ q1 _ q2 e)) 0 m0
  have m2 := foldl_model (fun M i => put (put M (17 + a.getD i 0) (2 * i)) (17 + a.getD i 0) (2 * i + 1))
    (List.range g.k) (fun i hi M hM => by
      have hi := List.mem_range.1 hi
      have := ha i hi
      exact (hM.put (by omega) (by omega) (by rw [joinVec_side this, joinVec_lt (by omega)]; exact (hs i hi).1)).put
        (by omega) (by omega) (by rw [joinVec_side this, joinVec_lt (by omega)]; exact (hs i hi).2)) _ m1
  have e : ∀ i < 3, ⟪joinVec z s p (17 + i), joinVec z s p 20⟫_ℝ = 0 := fun i hi => by
    rw [joinVec_side hi, joinVec_pole le_rfl]; exact sp i hi
  exact ((m2.put (by omega) (by omega) (e 0 (by omega))).put (by omega) (by omega) (e 1 (by omega))).put (by omega)
    (by omega) (e 2 (by omega))

/-- **22 ways are excluded**; what is left has the right angles of A or of B. -/
theorem ways_cases : (∀ q ∈ ways, q.1 < 57 ∧ (graph17 q.1).k ≤ 8 ∧ q.2.length = (graph17 q.1).k ∧ (∀ x ∈ q.2, x < 3) ∧
      (q = (0, [0, 1, 2]) ∨ q = (1, [0, 1, 2]) ∨ joined (graph17 q.1) q.2 ∈ excluded)) ∧
    (∀ i ∈ Finset.range 21, ∀ j ∈ Finset.range 21, bit graphA i j = true →
      edge (joined (graph17 0) [0, 1, 2]) i j = true) ∧
    ∀ i ∈ Finset.range 21, ∀ j ∈ Finset.range 21, bit graphB i j = true →
      edge (joined (graph17 1) [0, 1, 2]) i j = true := by decide +kernel

theorem perms_facts : ∀ π ∈ perms, (∀ i ∈ Finset.range 3, π.getD i 0 < 3) ∧
    ∀ i ∈ Finset.range 3, ∀ j ∈ Finset.range 3, π.getD i 0 = π.getD j 0 → i = j := by decide +kernel

/-- **Only A and B** (section 3).  A placement of one of the 57 graphs in which every kept pair is at a right angle to one
of three vectors `s 0`, `s 1`, `s 2` on different lines, all at a right angle to `p`: after a change of their order the
21 vectors have the right angles of A or of B. -/
theorem only_two (hg : g ∈ graphs17) (h : Placement17 g z p) (s0 : ∀ i < 3, s i ≠ 0) (sp : ∀ i < 3, ⟪s i, p⟫_ℝ = 0)
    (sn : ∀ i < 3, ∀ j < 3, i ≠ j → ∀ r : ℝ, s j ≠ r • s i)
    (hs : ∀ i < g.k, ∃ j < 3, ⟪s j, z (2 * i)⟫_ℝ = 0 ∧ ⟪s j, z (2 * i + 1)⟫_ℝ = 0) :
    ∃ π ∈ perms, Fits graphA 21 (joinVec z (fun i => s (π.getD i 0)) p) ∨
      Fits graphB 21 (joinVec z (fun i => s (π.getD i 0)) p) := by
  obtain ⟨n, hn, rfl⟩ : ∃ n < 57, graph17 n = g := by
    obtain ⟨n, hn, e⟩ := List.getElem_of_mem hg
    have : graphs17.length = 57 := by decide
    exact ⟨n, by omega, by rw [graph17, List.getD_eq_getElem _ _ hn, e]⟩
  obtain ⟨k8, hb, -⟩ := three_clash _ hg
  choose! f hf hf' using hs
  have hm : (List.range (graph17 n).k).map f ∈ lists (graph17 n).rows (graph17 n).k :=
    mem_lists _ hf fun i hi j hj e => by
      by_contra hc
      rw [Bool.not_eq_false] at hc
      have h1 := hf' j (by omega)
      rw [e] at h1
      exact apart h k8 hb (by omega) hi hj.ne hc (s0 _ (hf i hi)) h1.1 h1.2 (hf' i hi).1 (hf' i hi).2
  obtain ⟨π, hπ, q, hq, rfl, e⟩ := lists_ways n (Finset.mem_range.2 hn) _ hm
  obtain ⟨-, -, len, lt, hcase⟩ := ways_cases.1 q hq
  obtain ⟨p1, p2⟩ := perms_facts π hπ
  have p1 : ∀ i < 3, π.getD i 0 < 3 := fun i hi => p1 i (Finset.mem_range.2 hi)
  have ha : ∀ i < (graph17 q.1).k, q.2.getD i 0 < 3 := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact lt _ (List.getElem_mem _)
  have fe : ∀ i < (graph17 q.1).k, f i = π.getD (q.2.getD i 0) 0 := fun i hi => by
    have h1 : ((List.range (graph17 q.1).k).map f)[i]? = some (f i) := by simp [hi]
    rw [e, List.getElem?_map, List.getElem?_eq_getElem (by omega)] at h1
    rw [List.getD_eq_getElem _ _ (by omega : i < q.2.length)]
    simpa using h1.symm
  have M := joined_model (s := fun i => s (π.getD i 0)) h k8 ha (fun i hi => s0 _ (p1 i hi)) (fun i hi => sp _ (p1 i hi))
    (fun i hi => by simp only [← fe i hi]; exact hf' i hi)
  refine ⟨π, hπ, ?_⟩
  -- the 21 vectors are on different lines
  have np : ∀ i < 21, ∀ j < 21, i ≠ j → ∀ r : ℝ, joinVec z (fun i => s (π.getD i 0)) p j ≠
      r • joinVec z (fun i => s (π.getD i 0)) p i := by
    intro i hi j hj hij r e
    have r0 : r ≠ 0 := by rintro rfl; exact M.ne j (by rw [e, zero_smul])
    -- it is enough to look at `i < j`
    have key : ∀ i < 21, ∀ j < 21, i < j → ∀ r : ℝ, r ≠ 0 → joinVec z (fun i => s (π.getD i 0)) p j ≠
        r • joinVec z (fun i => s (π.getD i 0)) p i := by
      intro i hi j hj hij r r0 e
      have hpp : ⟪p, p⟫_ℝ ≠ 0 := inner_self_ne_zero.2 h.state
      by_cases h1 : i < 17
      · have ai := (h.active i h1).1
        rw [joinVec_lt h1] at e
        by_cases h2 : j < 17
        · rw [joinVec_lt h2] at e; exact h.not_parallel i h1 j h2 hij.ne r e
        by_cases h3 : j < 20
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 17 ≤ j by omega)
          have := sp _ (p1 m (by omega))
          rw [joinVec_side (by omega)] at e
          rw [e, real_inner_smul_left] at this
          exact ai ((mul_eq_zero.1 this).resolve_left r0)
        · rw [joinVec_pole (by omega)] at e
          exact (h.active i h1).2 r⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ r0, one_smul])
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 17 ≤ i by omega)
        rw [joinVec_side (by omega)] at e
        by_cases h3 : j < 20
        · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le (show 17 ≤ j by omega)
          rw [joinVec_side (by omega)] at e
          exact sn _ (p1 m (by omega)) _ (p1 m' (by omega)) (fun e' => by
            have := p2 m (Finset.mem_range.2 (by omega)) m' (Finset.mem_range.2 (by omega)) e'
            omega) r e
        · rw [joinVec_pole (by omega)] at e
          have := sp _ (p1 m (by omega))
          apply hpp
          conv_lhs => rw [e]
          rw [real_inner_smul_left, ← e, this, mul_zero]
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact key i hi j hj h1 r r0 e
    · exact key j hj i hi h1 r⁻¹ (inv_ne_zero r0) (by rw [e, smul_smul, inv_mul_cancel₀ r0, one_smul])
  rcases hcase with rfl | rfl | hx
  · exact Or.inl ⟨fun i _ => M.ne i, np, fun i hi j hj hb =>
      M.orth i (by omega) j (by omega) (ways_cases.2.1 i (Finset.mem_range.2 hi) j (Finset.mem_range.2 hj) hb)⟩
  · exact Or.inr ⟨fun i _ => M.ne i, np, fun i hi j hj hb =>
      M.orth i (by omega) j (by omega) (ways_cases.2.2 i (Finset.mem_range.2 hi) j (Finset.mem_range.2 hj) hb)⟩
  · exact (excluded_ref _ hx _ M).elim

end ThreeOnAPlane
