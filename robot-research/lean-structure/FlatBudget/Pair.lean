import FlatBudget.Share

/-!
# One pair at a right angle (math-model 013, last section; Claim 2 of round 15)

Two rays `a ⊥ b` in different bases.  Both win their bases for at most the share `0.0311048` of the
directions (`both_win`).  When the mates of each bisect the other ray and the common normal, the share is
exactly `2 (f(π/2) - 2 f(π/4))` (`both_win_eq`; numerically `0.03110477…`, so the bound is sharp to
all digits given).
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace FlatBudget

open TriangleRules (E)
open StarBases PatternRule Polygon Mates SharedWinner TakeOver

/-- The directions at which `a` is stronger than `a₁, a₂`, and `b` than `b₁, b₂`. -/
def BothWin (a a₁ a₂ b b₁ b₂ : E) : Set E :=
  {p | (share p a₁ < share p a ∧ share p a₂ < share p a) ∧ share p b₁ < share p b ∧ share p b₂ < share p b}

/-- **Both win: at most `2 A`.**  `a, a₁, a₂` and `b, b₁, b₂` bases, `a ⊥ b`. -/
theorem both_win {a a₁ a₂ b b₁ b₂ : E} (ha : a ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb : b ≠ 0)
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (h1 : ⟪a, a₁⟫_ℝ = 0) (h2 : ⟪a, a₂⟫_ℝ = 0) (h3 : ⟪a₁, a₂⟫_ℝ = 0)
    (h4 : ⟪b, b₁⟫_ℝ = 0) (h5 : ⟪b, b₂⟫_ℝ = 0) (h6 : ⟪b₁, b₂⟫_ℝ = 0) (hab : ⟪a, b⟫_ℝ = 0) :
    dir.real (BothWin a a₁ a₂ b b₁ b₂) ≤ 311048 / 10 ^ 7 := by
  have hba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hab
  have u1 := one_one (ι := Unit) (κ := Unit) (a := a) (B := fun _ => (a₁, a₂)) (U := fun _ => b)
    ⟨ha, fun _ => ha₁, fun _ => ha₂, fun _ => h1, fun _ => h2, fun _ => h3, fun _ => hb, fun _ => hab⟩ rfl
  have u2 := one_one (ι := Unit) (κ := Unit) (a := b) (B := fun _ => (b₁, b₂)) (U := fun _ => a)
    ⟨hb, fun _ => hb₁, fun _ => hb₂, fun _ => h4, fun _ => h5, fun _ => h6, fun _ => ha, fun _ => hba⟩ rfl
  have t : dir.real {p | share p a = share p b} = 0 := by
    rw [measureReal_def, dir_ac (ties_null ha hb hab)]; rfl
  have hs : BothWin a a₁ a₂ b b₁ b₂ ⊆ (LS a (fun _ : Unit => (a₁, a₂)) (fun _ : Unit => b) ∪
      LS b (fun _ : Unit => (b₁, b₂)) (fun _ : Unit => a)) ∪ {p | share p a = share p b} := by
    rintro p ⟨h, h'⟩
    rcases lt_trichotomy (share p a) (share p b) with g | g | g
    · exact Or.inl (Or.inl ⟨⟨(), h⟩, (), g⟩)
    · exact Or.inr g
    · exact Or.inl (Or.inr ⟨⟨(), h'⟩, (), g⟩)
  have := (measureReal_mono hs (μ := dir)).trans (measureReal_union_le _ _)
  have := measureReal_union_le (μ := dir) (LS a (fun _ : Unit => (a₁, a₂)) (fun _ : Unit => b))
    (LS b (fun _ : Unit => (b₁, b₂)) (fun _ : Unit => a))
  linarith

/-! ### The extreme position -/

variable {a b c : E}

lemma at_q (p : E) : ⟪p, at' b c (Real.pi / 4)⟫_ℝ ^ 2 = (⟪p, b⟫_ℝ + ⟪p, c⟫_ℝ) ^ 2 / 2 := by
  rw [inner_at, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  linear_combination (⟪p, b⟫_ℝ + ⟪p, c⟫_ℝ) ^ 2 / 4 * this

lemma at_3q (p : E) : ⟪p, at' b c (3 * Real.pi / 4)⟫_ℝ ^ 2 = (⟪p, b⟫_ℝ - ⟪p, c⟫_ℝ) ^ 2 / 2 := by
  rw [inner_at, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  linear_combination (⟪p, b⟫_ℝ - ⟪p, c⟫_ℝ) ^ 2 / 4 * this

/-- `a` wins against its two mates and loses to `b`. -/
def Half1 (a b c : E) : Set E :=
  {p | (⟪p, b⟫_ℝ + ⟪p, c⟫_ℝ) ^ 2 / 2 < ⟪p, a⟫_ℝ ^ 2 ∧ (⟪p, b⟫_ℝ - ⟪p, c⟫_ℝ) ^ 2 / 2 < ⟪p, a⟫_ℝ ^ 2 ∧
    ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, b⟫_ℝ ^ 2}

/-- Three lines: `b` and the two mates. -/
noncomputable def th : ℕ → ℝ
  | 0 => 0
  | 1 => Real.pi / 4
  | 2 => 3 * Real.pi / 4
  | n + 3 => Real.pi + n

/-- Two lines: the mates. -/
noncomputable def th' (n : ℕ) : ℝ := Real.pi / 4 + n * (Real.pi / 2)

lemma half_share (h : Frame a b c) : sh (Half1 a b c) = f (Real.pi / 2) - 2 * f (Real.pi / 4) := by
  have hπ := Real.pi_pos
  have m : StrictMono th := strictMono_nat_of_lt_succ fun n => by
    match n with
    | 0 => simp only [th]; positivity
    | 1 => simp only [th]; linarith
    | 2 => simp only [th]; push_cast; linarith
    | n + 3 => simp only [th]; push_cast; linarith
  have m' : StrictMono th' := strictMono_nat_of_lt_succ fun n => by
    simp only [th']; push_cast; linarith
  have e3 := polygon_eq h (n := 3) (by norm_num) m (by simp [th])
  have e2 := polygon_eq h (n := 2) (by norm_num) m' (by simp [th']; ring)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    show th (0 + 1) - th 0 = Real.pi / 4 by simp [th],
    show th (1 + 1) - th 1 = Real.pi / 2 by simp only [th]; ring,
    show th (2 + 1) - th 2 = Real.pi / 4 by simp only [th]; push_cast; ring] at e3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    show th' (0 + 1) - th' 0 = Real.pi / 2 by simp only [th']; push_cast; ring,
    show th' (1 + 1) - th' 1 = Real.pi / 2 by simp only [th']; push_cast; ring] at e2
  set P3 := Poly a fun i : Fin 3 => at' b c (th i)
  set P2 := Poly a fun i : Fin 2 => at' b c (th' i)
  have x3 : ∀ p, p ∈ P3 ↔ ⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ (⟪p, b⟫_ℝ + ⟪p, c⟫_ℝ) ^ 2 / 2 < ⟪p, a⟫_ℝ ^ 2 ∧
      (⟪p, b⟫_ℝ - ⟪p, c⟫_ℝ) ^ 2 / 2 < ⟪p, a⟫_ℝ ^ 2 := fun p => by
    simp only [P3, Polygon.Poly, mem_ofPred_eq, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
    show ⟪p, at' b c 0⟫_ℝ ^ 2 < _ ∧ ⟪p, at' b c (Real.pi / 4)⟫_ℝ ^ 2 < _ ∧
      ⟪p, at' b c (3 * Real.pi / 4)⟫_ℝ ^ 2 < _ ↔ _
    rw [at_q, at_3q, show at' b c 0 = b by simp [at']]
  have x2 : ∀ p, p ∈ P2 ↔ (⟪p, b⟫_ℝ + ⟪p, c⟫_ℝ) ^ 2 / 2 < ⟪p, a⟫_ℝ ^ 2 ∧
      (⟪p, b⟫_ℝ - ⟪p, c⟫_ℝ) ^ 2 / 2 < ⟪p, a⟫_ℝ ^ 2 := fun p => by
    simp only [P2, Polygon.Poly, mem_ofPred_eq, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
    show ⟪p, at' b c (th' 0)⟫_ℝ ^ 2 < _ ∧ ⟪p, at' b c (th' 1)⟫_ℝ ^ 2 < _ ↔ _
    rw [show th' 0 = Real.pi / 4 by simp [th'], show th' 1 = 3 * Real.pi / 4 by simp [th']; ring, at_q, at_3q]
  have d : Disjoint (Half1 a b c) P3 := disjoint_left.2 fun p h1 h2 => not_lt.2 h1.2.2 ((x3 p).1 h2).1
  have u := sh_union d (measurable_Poly _ _)
  have e : Half1 a b c ∪ P3 = P2 := by
    ext p; rw [mem_union, x3, x2]
    constructor
    · rintro (h | h)
      · exact ⟨h.1, h.2.1⟩
      · exact h.2
    · intro h
      rcases le_or_gt (⟪p, a⟫_ℝ ^ 2) (⟪p, b⟫_ℝ ^ 2) with g | g
      · exact Or.inl ⟨h.1, h.2, g⟩
      · exact Or.inr ⟨g, h⟩
  rw [e, e2, e3] at u; linarith

lemma Half1_wins (p : E) (hp : p ∈ Half1 a b c) :
    (⟪p, a⟫_ℝ + ⟪p, c⟫_ℝ) ^ 2 / 2 < ⟪p, b⟫_ℝ ^ 2 ∧ (⟪p, a⟫_ℝ - ⟪p, c⟫_ℝ) ^ 2 / 2 < ⟪p, b⟫_ℝ ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := hp
  set X := ⟪p, a⟫_ℝ
  set Y := ⟪p, b⟫_ℝ
  set W := ⟪p, c⟫_ℝ
  have ab := sq_le_sq.1 h3
  have key : (|Y| + |W|) ^ 2 / 2 < X ^ 2 := by
    rcases abs_cases Y with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases abs_cases W with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e, e'] <;>
      nlinarith
  have k2 : (|X| + |W|) ^ 2 ≤ (|Y| + |W|) ^ 2 := by gcongr
  have k3 : (X + W) ^ 2 ≤ (|X| + |W|) ^ 2 := sq_le_sq.2 (by
    rw [abs_of_nonneg (by positivity : 0 ≤ |X| + |W|)]; exact abs_add_le _ _)
  have k4 : (X - W) ^ 2 ≤ (|X| + |W|) ^ 2 := sq_le_sq.2 (by
    rw [abs_of_nonneg (by positivity : 0 ≤ |X| + |W|)]; exact abs_sub _ _)
  constructor <;> linarith

/-- **The extreme position**: `a, b, c` orthonormal, the mates of `a` at 45 degrees to `b` and `c`, those of
`b` at 45 degrees to `a` and `c`: both bounds of `both_win` are attained together. -/
theorem both_win_eq (h : Frame a b c) :
    dir.real (BothWin a (at' b c (Real.pi / 4)) (at' b c (3 * Real.pi / 4))
      b (at' a c (Real.pi / 4)) (at' a c (3 * Real.pi / 4))) =
      2 * (f (Real.pi / 2) - 2 * f (Real.pi / 4)) := by
  have h' : Frame b a c := ⟨h.nb, h.na, h.nc, by rw [real_inner_comm]; exact h.ab, h.bc, h.ac⟩
  have un1 : ∀ {v : E}, ‖v‖ = 1 → ∀ p, share p v = ⟪p, v⟫_ℝ ^ 2 := fun hv p => by simp [share, hv]
  have nt : ∀ t, ‖at' b c t‖ = 1 := fun t => (h.turn t).nb
  have nt' : ∀ t, ‖at' a c t‖ = 1 := fun t => (h'.turn t).nb
  have e : BothWin a (at' b c (Real.pi / 4)) (at' b c (3 * Real.pi / 4))
      b (at' a c (Real.pi / 4)) (at' a c (3 * Real.pi / 4)) = Half1 a b c ∪ Half1 b a c := by
    ext p
    simp only [BothWin, mem_ofPred_eq, un1 h.na, un1 h.nb, un1 (nt _), un1 (nt' _), at_q, at_3q, mem_union]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      rcases le_total (⟪p, a⟫_ℝ ^ 2) (⟪p, b⟫_ℝ ^ 2) with g | g
      · exact Or.inl ⟨h1, h2, g⟩
      · exact Or.inr ⟨h3, h4, g⟩
    · rintro (g | g)
      · exact ⟨⟨g.1, g.2.1⟩, Half1_wins p g⟩
      · exact ⟨Half1_wins p g, g.1, g.2.1⟩
  have t : sh {p | share p a = share p b} = 0 := by
    rw [← dir_real, measureReal_def, dir_ac (ties_null (ne_zero_of_one h.na) (ne_zero_of_one h.nb) h.ab)]; rfl
  have mb : MeasurableSet (Half1 b a c \ {p | share p a = share p b}) := by
    refine MeasurableSet.diff ?_ (measurableSet_eq_fun (by unfold share; fun_prop) (by unfold share; fun_prop))
    unfold Half1
    rw [ofPred_and, ofPred_and]
    exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
      ((measurableSet_lt (by fun_prop) (by fun_prop)).inter (measurableSet_le (by fun_prop) (by fun_prop)))
  have d : Disjoint (Half1 a b c) (Half1 b a c \ {p | share p a = share p b}) :=
    disjoint_left.2 fun p g1 g2 => g2.2 (by
      show share p a = share p b
      rw [un1 h.na, un1 h.nb]; exact le_antisymm g1.2.2 g2.1.2.2)
  have u := sh_union d mb
  have s1 := half_share h
  have s2 := half_share h'
  have l1 : sh (Half1 b a c) ≤ sh (Half1 b a c \ {p | share p a = share p b}) := by
    have := (sh_mono (A := Half1 b a c) (B := (Half1 b a c \ {p | share p a = share p b}) ∪
      {p | share p a = share p b}) fun p hp => by
        by_cases g : share p a = share p b
        · exact Or.inr g
        · exact Or.inl ⟨hp, g⟩).trans (sh_union_le _ _)
    linarith
  have l2 := sh_mono (A := Half1 a b c ∪ (Half1 b a c \ {p | share p a = share p b}))
    (B := Half1 a b c ∪ Half1 b a c) (union_subset_union_right _ sdiff_subset)
  have l3 := sh_union_le (Half1 a b c) (Half1 b a c)
  rw [dir_real, e]; linarith

end FlatBudget
