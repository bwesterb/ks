import ExceptionalProducts.Results
import EqualProducts.Examples
/-!
# Controls (math-model 050b, section 5, and more)

* `ck_table`: the table of section 5, computed by the kernel for all 17 bases; `exc_eq` and `ck_k` say that the last column is `k = (Exc b x).ncard`.
* `ck_ranks`: full column rank, for these 17 frames and for *every* frame (from `ck_stiff`).
* `ck_quarter`: frame on rays 0, 10, 20: the relation `(1/4)⁻¹ = 2²`, and what (4) gives.
* `stiff_needed`: with one superfluous ray the homogeneous system has a nonzero solution: section 3 is false for arbitrary systems.
* `connected_met`, `connected_needed`: the field statement: the hypotheses are met in the frame 1, 7, 15; false for the 33 rays of Peres (interior
  graph without an odd closed walk or not connected).
-/

open scoped InnerProductSpace
open TriangleRules EqualProducts

namespace ExceptionalProducts

/-! ### Frames on three of the 31 rays -/

/-- The 31 rays in the standard frame. -/
noncomputable def ck : Fin 31 → E := ckRays std

theorem ck_inner (k l : Fin 31) : ⟪ck k, ck l⟫_ℝ = ckd k l := by
  have h : ∀ k i, co std (ck k) i = ck31 k i := co_ckRays std
  rw [← co_dot std]; unfold dot ckd; rw [h, h, h, h, h, h]; push_cast; rfl

/-- The system is a Kochen-Specker system. -/
theorem ck_ks (b : OrthonormalBasis (Fin 3) ℝ E) : IsKS (ckRays b) := by
  have e : ∀ v i, zf v i = ck31 v i := by decide +kernel
  have o : ∀ v w, ⟪Exchange.Examples.ck v, Exchange.Examples.ck w⟫_ℝ = 0 ↔ ⟪ckRays b v, ckRays b w⟫_ℝ = 0 := by
    intro v w
    rw [orth_iff std, orth_iff b]
    have : ∀ v i, co std (Exchange.Examples.ck v) i = ck31 v i := fun v i => by unfold co; rw [std_inner, ck_apply, e]
    have k : ∀ v i, co b (ckRays b v) i = ck31 v i := co_ckRays b
    unfold dot; simp only [this, k]
  refine ⟨(ck_stiff b).ne_zero, fun v w ne r => (ck_stiff b).not_par ne r, fun c hc => ?_⟩
  obtain ⟨u, v, w, uv, uw, vw, p1, p2, p3, n⟩ := Exchange.Examples.ck_isKS.uncolourable c fun v hv w hw ne h => hc v hv w hw ne ((o v w).1 h)
  exact ⟨u, v, w, uv, uw, vw, (o _ _).1 p1, (o _ _).1 p2, (o _ _).1 p3, n⟩

/-- Three rays, pairwise orthogonal. -/
def IsB (e : Fin 3 → Fin 31) : Prop := ∀ i j, i ≠ j → ckd (e i) (e j) = 0
instance (e : Fin 3 → Fin 31) : Decidable (IsB e) := inferInstanceAs (Decidable (∀ i j, i ≠ j → ckd (e i) (e j) = 0))

theorem ckd_self_pos (k : Fin 31) : 0 < ckd k k := by revert k; decide +kernel

theorem exists_frame {e : Fin 3 → Fin 31} (he : IsB e) : ∃ b : OrthonormalBasis (Fin 3) ℝ E, ∀ i, b i = ‖ck (e i)‖⁻¹ • ck (e i) := by
  have n0 : ∀ k, ‖ck k‖ ≠ 0 := fun k => norm_ne_zero_iff.2 ((ck_stiff std).ne_zero k)
  apply frame_of
  refine ⟨fun i => ?_, fun i j ne => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (n0 _)]
  · show ⟪‖ck (e i)‖⁻¹ • ck (e i), ‖ck (e j)‖⁻¹ • ck (e j)⟫_ℝ = 0
    rw [real_inner_smul_left, real_inner_smul_right, ck_inner, he i j ne]; simp

/-- The frame on the rays `e 0`, `e 1`, `e 2`. -/
noncomputable def fr {e : Fin 3 → Fin 31} (he : IsB e) : OrthonormalBasis (Fin 3) ℝ E := (exists_frame he).choose

variable {e : Fin 3 → Fin 31} (he : IsB e)

theorem fr_eq (i : Fin 3) : fr he i = ‖ck (e i)‖⁻¹ • ck (e i) := (exists_frame he).choose_spec i

theorem co_fr (k : Fin 31) (i : Fin 3) : co (fr he) (ck k) i = ‖ck (e i)‖⁻¹ * ckd (e i) k := by
  unfold co; rw [fr_eq, real_inner_smul_left, ck_inner]

theorem co_fr_ne (k : Fin 31) (i : Fin 3) : co (fr he) (ck k) i ≠ 0 ↔ ckd (e i) k ≠ 0 := by
  have n0 : ‖ck (e i)‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 ((ck_stiff std).ne_zero _))
  rw [co_fr]; simp [n0]

/-- `|xᵢ yᵢ|`, a rational number. -/
def absQ (e : Fin 3 → Fin 31) (k l : Fin 31) (i : Fin 3) : ℚ := |(ckd (e i) k * ckd (e i) l : ℤ)| / (ckd (e i) (e i) : ℤ)

theorem absProd_fr (k l : Fin 31) (i : Fin 3) : absProd (fr he) (ck k) (ck l) i = absQ e k l i := by
  have n : ‖ck (e i)‖ ^ 2 = ckd (e i) (e i) := by rw [← real_inner_self_eq_norm_sq, ck_inner]
  have p : (0 : ℝ) < ckd (e i) (e i) := by exact_mod_cast ckd_self_pos _
  have n0 : ‖ck (e i)‖ ≠ 0 := norm_ne_zero_iff.2 ((ck_stiff std).ne_zero _)
  rw [absProd_co, co_fr, co_fr]; unfold absQ; push_cast; rw [← n]
  simp only [abs_mul, abs_inv, abs_norm]; field_simp

def splitQ (e : Fin 3 → Fin 31) (k l : Fin 31) : ℚ :=
  min (min (absQ e k l 0) (absQ e k l 1)) (absQ e k l 2) / max (max (absQ e k l 0) (absQ e k l 1)) (absQ e k l 2)

theorem split_fr (k l : Fin 31) : split (fr he) (ck k) (ck l) = splitQ e k l := by
  unfold split splitQ; simp only [absProd_fr]; push_cast; rfl

/-- Interior in the frame. -/
def inQ (e : Fin 3 → Fin 31) (k : Fin 31) : Bool := decide (ckd (e 0) k ≠ 0 ∧ ckd (e 1) k ≠ 0 ∧ ckd (e 2) k ≠ 0)

theorem interior_fr (k : Fin 31) : Interior (fr he) (ck k) ↔ inQ e k = true := by
  unfold inQ; rw [decide_eq_true_eq, ← co_fr_ne he, ← co_fr_ne he, ← co_fr_ne he]
  exact ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h i => by fin_cases i; exacts [h.1, h.2.1, h.2.2]⟩

/-- The interior edges. -/
def edgesQ (e : Fin 3 → Fin 31) : List (Fin 31 × Fin 31) :=
  (List.finRange 31).flatMap fun k => ((List.finRange 31).filter fun l => decide (k < l) && inQ e k && inQ e l && decide (ckd k l = 0)).map fun l => (k, l)

/-- The splits different from 1/2, one for each uneven edge. -/
def unevenQ (e : Fin 3 → Fin 31) : List ℚ := ((edgesQ e).map fun p => splitQ e p.1 p.2).filter fun a => decide (a ≠ 1 / 2)

/-- The number of columns `∑ (number of nonzero coordinates - 1)`. -/
def colsQ (e : Fin 3 → Fin 31) : ℕ := ((List.finRange 31).map fun k => ((List.finRange 3).filter fun i => decide (ckd (e i) k ≠ 0)).length - 1).sum

/-- **The last column is `k`**: the exceptional values in the frame are the numbers in `unevenQ`. -/
theorem exc_eq : Exc (fr he) ck = ((unevenQ e).toFinset.image ((↑) : ℚ → ℝ) : Finset ℝ) := by
  ext a
  rw [Finset.mem_coe, Finset.mem_image]
  have half : ∀ q : ℚ, (q : ℝ) = 1 / 2 ↔ q = 1 / 2 := fun q => by
    constructor
    · intro h; have : (q : ℝ) = ((1 / 2 : ℚ) : ℝ) := by rw [h]; norm_num
      exact_mod_cast this
    · rintro rfl; norm_num
  constructor
  · rintro ⟨ne, k, l, hk, hl, o, rfl⟩
    rw [interior_fr] at hk hl
    rw [ck_inner] at o
    have o : ckd k l = 0 := by exact_mod_cast o
    rw [split_fr] at ne ⊢
    refine ⟨_, ?_, rfl⟩
    have kl : k ≠ l := by rintro rfl; exact (ckd_self_pos k).ne' o
    have main : ∀ k l : Fin 31, k < l → inQ e k = true → inQ e l = true → ckd k l = 0 → splitQ e k l ≠ 1 / 2 → splitQ e k l ∈ (unevenQ e).toFinset := by
      intro k l lt hk hl o ne
      rw [List.mem_toFinset]; unfold unevenQ
      rw [List.mem_filter, List.mem_map]
      refine ⟨⟨(k, l), ?_, rfl⟩, by simpa using ne⟩
      unfold edgesQ
      rw [List.mem_flatMap]
      exact ⟨k, List.mem_finRange _, List.mem_map.2 ⟨l, List.mem_filter.2 ⟨List.mem_finRange _, by simp [lt, hk, hl, o]⟩, rfl⟩⟩
    have ne : splitQ e k l ≠ 1 / 2 := fun h => ne ((half _).2 h)
    rcases lt_or_gt_of_ne kl with lt | lt
    · exact main k l lt hk hl o ne
    · have c : splitQ e k l = splitQ e l k := by
        have := split_comm (fr he) (ck k) (ck l); rw [split_fr, split_fr] at this; exact_mod_cast this
      rw [c] at ne ⊢; exact main l k lt hl hk (by rw [ckd_comm]; exact o) ne
  · rintro ⟨q, hq, rfl⟩
    rw [List.mem_toFinset] at hq; unfold unevenQ at hq
    rw [List.mem_filter, List.mem_map] at hq
    obtain ⟨⟨⟨k, l⟩, hm, rfl⟩, ne⟩ := hq
    unfold edgesQ at hm
    rw [List.mem_flatMap] at hm
    obtain ⟨k', -, hm⟩ := hm
    obtain ⟨l', hm', e'⟩ := List.mem_map.1 hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    have := (List.mem_filter.1 hm').2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨⟨-, hk⟩, hl⟩, o⟩ := this
    refine ⟨fun h => ?_, k', l', (interior_fr he _).2 hk, (interior_fr he _).2 hl, by rw [ck_inner, o]; simp, (split_fr he _ _).symm⟩
    simp only [decide_eq_true_eq] at ne
    exact ne ((half _).1 h)

/-- The table of section 5, one line for each base: three rays, columns, interior edges, uneven edges, exceptional values. -/
def table : List (Fin 31 × Fin 31 × Fin 31 × ℕ × ℕ × ℕ × ℕ) := [(0,3,15,40,8,0,0),(0,10,20,44,14,8,2),(0,24,27,48,26,26,4),(1,7,15,47,28,28,6),(2,4,15,44,17,12,2),(2,21,26,48,30,28,7),(3,13,30,47,28,28,6),(3,14,16,44,17,12,2),(3,17,29,47,28,28,6),(4,19,28,48,30,28,7),(5,6,15,47,28,28,6),(8,11,20,47,28,24,7),(9,12,20,47,28,24,7),(9,16,23,48,30,28,7),(10,18,21,47,28,24,7),(10,19,22,47,28,24,7),(11,14,25,48,30,28,7)]

/-- **Section 5**: all 17 bases; the numbers agree with the text (sums of the copies: 1, 1, 2, 4, 4, 1, 4). -/
theorem ck_table : ∀ t ∈ table, IsB ![t.1, t.2.1, t.2.2.1] ∧ colsQ ![t.1, t.2.1, t.2.2.1] = t.2.2.2.1 ∧ (edgesQ ![t.1, t.2.1, t.2.2.1]).length = t.2.2.2.2.1 ∧
    (unevenQ ![t.1, t.2.1, t.2.2.1]).length = t.2.2.2.2.2.1 ∧ (unevenQ ![t.1, t.2.1, t.2.2.1]).toFinset.card = t.2.2.2.2.2.2 := by decide +kernel

theorem table_bases : table.map (fun t => (t.1.val, t.2.1.val, t.2.2.1.val)) = ckBases := by decide +kernel

theorem ck_k : (Exc (fr he) ck).ncard = (unevenQ e).toFinset.card := by
  rw [exc_eq, Set.ncard_coe_finset, Finset.card_image_of_injective _ Rat.cast_injective]

/-- **Full column rank** for the 31 rays in every frame, with the largest products or any other choice of `h`. -/
theorem ck_ranks (b b₀ : OrthonormalBasis (Fin 3) ℝ E) (h : Fin 31 → Fin 31 → Fin 3) {ν : Fin 31 → Fin 3} (hν : ∀ v, co b (ckRays b₀ v) (ν v) ≠ 0) :
    ((mat b (ckRays b₀) h ν).map (Int.cast : ℤ → ℚ)).rank = Fintype.card (Col b (ckRays b₀) ν) := rank_mat b (ck_stiff b₀) hν

/-! ### The frame on rays 0, 10, 20 -/

theorem quarterB : IsB ![0, 10, 20] := by decide +kernel

/-- `1/4` is exceptional, `(1/4)⁻¹ = 2²` is a relation (1) with `s + p = 1`, and (4) with `P = 1` gives an exceptional value `≤ 1/4`. -/
theorem ck_quarter : (1 / 4 : ℝ) ∈ Exc (fr quarterB) ck ∧ Relation (Exc (fr quarterB) ck) ∧ (1 / 2 : ℝ) * 2 ^ (-(|(1 : ℝ)| / 1)) = 1 / 4 := by
  classical
  have m : (1 / 4 : ℝ) ∈ Exc (fr quarterB) ck := by
    rw [exc_eq, Finset.mem_coe, Finset.mem_image]
    exact ⟨1 / 4, by decide +kernel, by norm_num⟩
  refine ⟨m, ⟨exc_finite _, fun a => if a = 1 / 4 then -1 else 0, fun _ => 0, 2, ?_, ?_⟩, ?_⟩
  · rw [Finset.prod_eq_single (1 / 4)]
    · norm_num
    · intro a _ ne; simp only [ite_eq_right ne]; norm_num
    · intro h; exact absurd ((exc_finite _).mem_toFinset.2 m) h
  · rw [Finset.sum_eq_single (1 / 4)]
    · norm_num
    · intro a _ ne; simp only [ite_eq_right ne]; norm_num
    · intro h; exact absurd ((exc_finite _).mem_toFinset.2 m) h
  · rw [abs_one, div_one, Real.rpow_neg_one]; norm_num

/-! ### Section 3 needs a hypothesis -/

/-- The 31 rays and one more ray `(3, 5, 11)` without right angles. -/
noncomputable def ckPlus : Option (Fin 31) → E
  | none => vec std ![3, 5, 11]
  | some k => ck k

theorem co_plus (i : Fin 3) : co std (ckPlus none) i = ((![3, 5, 11] : Fin 3 → ℤ) i : ℝ) := by
  unfold ckPlus; rw [co_vec]; fin_cases i <;> simp

/-- **A system with a superfluous ray can move**: `ckPlus` is a Kochen-Specker system, and its homogeneous system has a solution with different
weights on the coordinates of one ray. -/
theorem stiff_needed : IsKS ckPlus ∧ ∃ H, Homog std ckPlus H ∧ (∀ i, co std (ckPlus none) i ≠ 0) ∧ H none 0 ≠ H none 1 := by
  have no : ∀ k, 3 * ck31 k 0 + 5 * ck31 k 1 + 11 * ck31 k 2 ≠ 0 := by decide +kernel
  have np : ∀ k, ck31 k 0 * 5 ≠ ck31 k 1 * 3 ∨ ck31 k 0 * 11 ≠ ck31 k 2 * 3 := by decide +kernel
  have cs : ∀ k i, co std (ckPlus (some k)) i = ck31 k i := fun k i => co_ckRays std k i
  have ni : ∀ i, co std (ckPlus none) i ≠ 0 := fun i => by rw [co_plus]; fin_cases i <;> simp
  have o1 : ∀ k, ⟪ckPlus none, ckPlus (some k)⟫_ℝ ≠ 0 := by
    intro k h
    rw [orth_iff std] at h; unfold dot at h; rw [co_plus, co_plus, co_plus, cs, cs, cs] at h
    apply no k; simp at h
    have h : ((3 * ck31 k 0 + 5 * ck31 k 1 + 11 * ck31 k 2 : ℤ) : ℝ) = 0 := by push_cast; exact h
    exact_mod_cast h
  have o2 : ∀ k, ⟪ckPlus (some k), ckPlus none⟫_ℝ ≠ 0 := fun k h => o1 k (by rw [real_inner_comm]; exact h)
  have nn : ckPlus none ≠ 0 := fun h => ni 0 (by rw [h]; simp [co])
  have par : ∀ k r, (∀ i, co std (ckPlus none) i = r * ck31 k i) → False := by
    intro k r h
    have a := h 0; have c := h 1; have d := h 2
    rw [co_plus] at a c d
    simp at a c d
    have e1 : (ck31 k 0 : ℝ) * 5 = ck31 k 1 * 3 := by rw [a, c]; ring
    have e2 : (ck31 k 0 : ℝ) * 11 = ck31 k 2 * 3 := by rw [a, d]; ring
    rcases np k with h | h
    · exact h (by exact_mod_cast e1)
    · exact h (by exact_mod_cast e2)
  have K := ck_ks std
  refine ⟨⟨?_, ?_, ?_⟩, fun v i => match v with | none => (i.val : ℝ) | some _ => 0, ?_, ni, by simp⟩
  · rintro (_ | k)
    · exact nn
    · exact K.ne_zero k
  · rintro (_ | k) (_ | l) ne r h
    · exact ne rfl
    · have r0 : r ≠ 0 := by rintro rfl; rw [zero_smul] at h; exact K.ne_zero l h
      refine par l r⁻¹ fun i => ?_
      rw [← cs, h, co_smul, inv_mul_cancel_left₀ r0]
    · exact par k r fun i => by rw [h, co_smul, cs]
    · exact K.not_parallel k l (fun e => ne (congrArg some e)) r h
  · intro c hc
    obtain ⟨u, v, w, uv, uw, vw, p⟩ := K.uncolourable {k | some k ∈ c} fun v hv w hw ne h => hc _ hv _ hw (fun e => ne (Option.some.inj e)) h
    exact ⟨some u, some v, some w, fun e => uv (Option.some.inj e), fun e => uw (Option.some.inj e), fun e => vw (Option.some.inj e), p⟩
  · rintro (_ | k) (_ | l) h i j pi pj
    · exact absurd (by rw [real_inner_self_eq_norm_sq] at h; simpa using h) nn
    · exact absurd h (o1 l)
    · exact absurd h (o2 k)
    · rfl

/-! ### The field of the splits -/

theorem ck_thick (b : OrthonormalBasis (Fin 3) ℝ E) : Thick (ckRays b) :=
  ⟨(ck_stiff b).ne_zero, fun _ _ ne r => (ck_stiff b).not_par ne r, (ck_stiff b).third⟩

theorem fr_actual : ActualBasis (fr he) ck := fun i => by
  have n : ‖ck (e i)‖ ≠ 0 := norm_ne_zero_iff.2 ((ck_stiff std).ne_zero _)
  exact ⟨e i, ‖ck (e i)‖, n, by rw [fr_eq, smul_smul, mul_inv_cancel₀ n, one_smul]⟩

theorem connB : IsB ![1, 7, 15] := by decide +kernel

/-- A spanning tree of the interior graph: the next ray on the way to the root, and the distance. -/
def par : Fin 31 → Fin 31 := ![0, 0, 0, 0, 0, 0, 0, 0, 8, 20, 20, 8, 0, 30, 11, 0, 14, 26, 0, 10, 8, 14, 10, 9, 28, 0, 21, 23, 13, 22, 8]
def dep : Fin 31 → ℕ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 0, 2, 2, 0, 3, 5, 0, 3, 1, 3, 3, 3, 4, 0, 4, 4, 3, 4, 1]
theorem par_ok : ∀ k, inQ ![1, 7, 15] k = true → k = 8 ∨ (inQ ![1, 7, 15] (par k) = true ∧ ckd k (par k) = 0 ∧ dep (par k) < dep k) := by decide +kernel

/-- **The hypotheses of the connected case are met** in the frame on rays 1, 7, 15: 19 interior rays, connected, with a triangle; six
exceptional values. -/
theorem connected_met : (interiorGraph (fr connB) ck).Preconnected ∧ (∃ c, ∃ p : (interiorGraph (fr connB) ck).Walk c c, Odd p.length) ∧
    CosineField.cosField ck = splitField (Exc (fr connB) ck) := by
  have adj : ∀ {k l : Fin 31} (hk : Interior (fr connB) (ck k)) (hl : Interior (fr connB) (ck l)), ckd k l = 0 →
      (interiorGraph (fr connB) ck).Adj ⟨k, hk⟩ ⟨l, hl⟩ := fun {k l} hk hl h =>
    ⟨fun e => (ckd_self_pos k).ne' (by have : k = l := congrArg Subtype.val e; rw [← this] at h; exact h), by rw [ck_inner, h]; simp⟩
  have r0 : Interior (fr connB) (ck 8) := (interior_fr connB _).2 (by decide +kernel)
  have r1 : Interior (fr connB) (ck 11) := (interior_fr connB _).2 (by decide +kernel)
  have r2 : Interior (fr connB) (ck 20) := (interior_fr connB _).2 (by decide +kernel)
  have reach : ∀ n k (hk : Interior (fr connB) (ck k)), dep k ≤ n → (interiorGraph (fr connB) ck).Reachable ⟨k, hk⟩ ⟨_, r0⟩ := by
    intro n
    induction n with
    | zero =>
      intro k hk hn
      rcases par_ok k ((interior_fr connB _).1 hk) with rfl | ⟨-, -, h⟩
      · exact SimpleGraph.Reachable.refl _
      · omega
    | succ n ih =>
      intro k hk hn
      rcases par_ok k ((interior_fr connB _).1 hk) with rfl | ⟨h1, h2, h3⟩
      · exact SimpleGraph.Reachable.refl _
      · have hp := (interior_fr connB _).2 h1
        exact (adj hk hp h2).reachable.trans (ih _ hp (by omega))
  have pc : (interiorGraph (fr connB) ck).Preconnected := fun v w => (reach _ v.1 v.2 le_rfl).trans (reach _ w.1 w.2 le_rfl).symm
  let p : (interiorGraph (fr connB) ck).Walk ⟨_, r0⟩ ⟨_, r0⟩ :=
    .cons (adj r0 r1 (by decide +kernel)) (.cons (adj r1 r2 (by decide +kernel)) (.cons (adj r2 r0 (by decide +kernel)) .nil))
  have o : Odd p.length := ⟨1, rfl⟩
  exact ⟨pc, ⟨_, p, o⟩, cosField_eq_thick _ (ck_thick std) (fr_actual connB) pc p o⟩

/-- Three neighbours of each of the 33 rays of Peres. -/
def nbP : Fin 33 → Fin 33 × Fin 33 × Fin 33 := ![(1, 2, 3), (0, 2, 5), (0, 1, 7), (0, 4, 22), (0, 3, 21), (1, 6, 25), (1, 5, 26), (2, 8, 29), (2, 7, 31), (0, 10, 30), (0, 9, 25), (0, 12, 29), (0, 11, 26), (1, 14, 21), (1, 13, 30), (1, 16, 22), (1, 15, 29), (2, 18, 25), (2, 17, 23), (2, 20, 27), (2, 19, 21), (4, 13, 20), (3, 15, 20), (3, 13, 18), (4, 15, 18), (5, 10, 17), (6, 12, 17), (5, 12, 19), (6, 10, 19), (7, 11, 16), (7, 9, 14), (8, 9, 16), (8, 11, 14)]
theorem nbP_ok : ∀ v, odp v (nbP v).1 = true ∧ odp v (nbP v).2.1 = true ∧ odp v (nbP v).2.2 = true ∧ (nbP v).1 ≠ (nbP v).2.1 ∧ (nbP v).1 ≠ (nbP v).2.2 ∧
    (nbP v).2.1 ≠ (nbP v).2.2 := by decide +kernel

/-- **The connected case is false without its hypothesis on the interior graph**: the 33 rays of Peres, standard frame, an actual basis, every ray with
three neighbours, no exceptional value; but a squared cosine is `(3+2√2)/6`, so the field of squared cosines is not `ℚ`. -/
theorem connected_needed : IsKS peres ∧ Thick peres ∧ ActualBasis std peres ∧ Exc std peres = ∅ ∧
    CosineField.cosField peres ≠ splitField (Exc std peres) := by
  have ex := (twoEqual_iff std).1 bound_32_sharp.2.1
  refine ⟨peres_isKS, ⟨peres_isKS.ne_zero, peres_isKS.not_parallel, fun v a c => ?_⟩, ?_, ex, ?_⟩
  · obtain ⟨h1, h2, h3, n1, n2, n3⟩ := nbP_ok v
    have o : ∀ {w}, odp v w = true → ⟪peres v, peres w⟫_ℝ = 0 := fun h => peres_orth.2 (by rw [← odp_eq]; exact h)
    have : ∃ u, (u = (nbP v).1 ∨ u = (nbP v).2.1 ∨ u = (nbP v).2.2) ∧ u ≠ a ∧ u ≠ c := by
      by_contra no
      push Not at no
      have k1 := no _ (.inl rfl); have k2 := no _ (.inr (.inl rfl)); have k3 := no _ (.inr (.inr rfl))
      grind
    obtain ⟨u, rfl | rfl | rfl, h⟩ := this
    · exact ⟨_, o h1, h⟩
    · exact ⟨_, o h2, h⟩
    · exact ⟨_, o h3, h⟩
  · have key : ∀ i : Fin 3, ∃ v : Fin 33, ∀ j, cab (pn v) j = if j = i then 1 else 0 := by decide +kernel
    have sg : ∀ v : Fin 33, v < 3 → ∀ j, cng (pn v) j = false := by decide +kernel
    intro i
    obtain ⟨v, hv⟩ : ∃ v : Fin 33, v < 3 ∧ ∀ j, cab (pn v) j = if j = i then 1 else 0 := by revert i; decide +kernel
    refine ⟨v, 1, one_ne_zero, co_eq std (funext fun j => ?_)⟩
    rw [co_smul]
    unfold co
    rw [std_inner, peres_apply, std.inner_eq_ite]
    unfold gvec
    rw [sg v hv.1, hv.2]
    by_cases h : j = i <;> simp [h]
  · intro e
    have c0 : ∀ k i, co std (peres k) i = gvec (pn k) i := fun k i => by unfold co; rw [std_inner]; rfl
    have a0 : gvec (pn 3) 0 = 0 := gvec_zero.2 (by decide +kernel)
    have b0 : gvec (pn 12) 0 = 0 := gvec_zero.2 (by decide +kernel)
    have a1 : gvec (pn 3) 1 = 1 := by unfold gvec; rw [show cab (pn 3) 1 = 1 by decide +kernel, show cng (pn 3) 1 = false by decide +kernel]; simp
    have a2 : gvec (pn 3) 2 = 1 := by unfold gvec; rw [show cab (pn 3) 2 = 1 by decide +kernel, show cng (pn 3) 2 = false by decide +kernel]; simp
    have b1 : gvec (pn 12) 1 = 1 := by unfold gvec; rw [show cab (pn 12) 1 = 1 by decide +kernel, show cng (pn 12) 1 = false by decide +kernel]; simp
    have b2 : gvec (pn 12) 2 = √2 := by unfold gvec; rw [show cab (pn 12) 2 = 2 by decide +kernel, show cng (pn 12) 2 = false by decide +kernel]; simp
    have s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have c : CosineField.cosSq (peres 3) (peres 12) = (3 + 2 * √2) / 6 := by
      unfold CosineField.cosSq
      rw [norm_sq_co std, norm_sq_co std, ← co_dot std]; unfold dot
      simp only [c0, a0, a1, a2, b0, b1, b2]
      rw [s2]; norm_num; ring_nf; rw [s2]; ring
    have m : (3 + 2 * √2) / 6 ∈ splitField (Exc std peres) := by
      rw [← e, ← c]; exact Subfield.subset_closure ⟨3, 12, rfl⟩
    have le : splitField (Exc std peres) ≤ (algebraMap ℚ ℝ).fieldRange := by
      rw [ex]; exact Subfield.closure_le.2 (Set.empty_subset _)
    obtain ⟨q, hq⟩ := le m
    have hq : (q : ℝ) = (3 + 2 * √2) / 6 := hq
    exact irrational_sqrt_two ⟨(6 * q - 3) / 2, by push_cast; rw [hq]; ring⟩

end ExceptionalProducts
