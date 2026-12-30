import Partial.Graph
import Partial.Selection
import Partial.Sharper
import Fields.Moving

/-! Controls for 012 and 018. -/

open scoped InnerProductSpace

namespace Partial

open TriangleRules Interval Exchange Cutting

/-! ### 018 -/

/-- the rational numbers inside the real numbers -/
noncomputable def QR : Subfield ℝ := (algebraMap ℚ ℝ).fieldRange

theorem mem_QR (q : ℚ) : (q : ℝ) ∈ QR := ⟨q, rfl⟩

theorem not_same {a b : ℚ} (hb : b ≠ 0) (h : ¬IsSquare (a / b)) : ¬SameClass QR a b := by
  rintro ⟨_, ⟨k, rfl⟩, -, e⟩
  refine h ⟨k, ?_⟩
  have e : (a : ℝ) = b * (k : ℝ) ^ 2 := e
  have : a = b * k ^ 2 := by exact_mod_cast e
  rw [this]; field_simp

/-- **The test at work.**  A row on a ring of five right angles that keeps every edge rule `X + Y < 1`, but no
ring of five has it: its labels 8, 8, 5, 7, 11 are in different classes of ℚ. -/
theorem bad_row (p : E) (r : Fin 5 → E) (hp : p ≠ 0) (h0 : ∀ i, r i ≠ 0) (ho : ∀ i, ⟪r i, r (i + 1)⟫_ℝ = 0) :
    ¬∀ i, csq p (r i) = ![1 / 4, 1 / 4, 1 / 4, 1 / 3, 1 / 5] i := by
  intro h
  have row : IsRow QR p r := ⟨hp, h0, ho, fun i => by rw [h]; fin_cases i <;> norm_num, fun i => by
    rw [h]
    have : (![1 / 4, 1 / 4, 1 / 4, 1 / 3, 1 / 5] i : ℝ) = ((![1 / 4, 1 / 4, 1 / 4, 1 / 3, 1 / 5] i : ℚ) : ℝ) := by
      fin_cases i <;> norm_num
    rw [this]; exact mem_QR _⟩
  have L : ∀ i, stepLab p r i = ((![8, 8, 5, 7, 11] i : ℚ) : ℝ) := fun i => by
    unfold stepLab lab; rw [h, h]; fin_cases i <;> simp <;> norm_num
  obtain ⟨i, hi, -, hc⟩ := (rowTest QR p r row 4 (by
    unfold StepLabelled Labelled; rw [h, h]; norm_num)).1
  rw [L, L] at hc
  revert hc
  fin_cases i
  · exact not_same (by norm_num) (by decide +kernel)
  · exact not_same (by norm_num) (by decide +kernel)
  · exact not_same (by norm_num) (by decide +kernel)
  · exact not_same (by norm_num) (by decide +kernel)
  · exact absurd rfl hi

/-- The hypotheses can be met: a base seen from its diagonal, all numbers `1/3`, all three labels 3. -/
theorem good_row : ∃ (p : E) (r : Fin 3 → E), IsRow QR p r ∧ ∀ i, StepLabelled p r i ∧ stepLab p r i = 3 := by
  have c : ∀ i, csq (!₂[1, 1, 1] : E) ((![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1] ] : Fin 3 → E) i) = 1 / 3 := by
    intro i
    rw [csq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq, inner_eq, inner_eq]
    fin_cases i <;> simp <;> norm_num
  refine ⟨!₂[1, 1, 1], ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1] ], ⟨?_, ?_, ?_, ?_, ?_⟩, fun i => ?_⟩
  · intro h; have := congrArg (fun v : E => v 0) h; simp at this
  · intro i h
    have h0 := congrArg (fun v : E => v 0) h
    have h1 := congrArg (fun v : E => v 1) h
    have h2 := congrArg (fun v : E => v 2) h
    fin_cases i <;> simp at h0 h1 h2
  · intro i; rw [inner_eq]; fin_cases i <;> simp
  · intro i; rw [c]; norm_num
  · intro i; rw [c]; have := mem_QR (1 / 3); push_cast at this; exact this
  · unfold StepLabelled stepLab Labelled lab; rw [c, c]; norm_num

/-- **The distance-two data cannot be left out** of the field propagation: a path of two right angles with
rational numbers `1/4, 1/4, 1/3` whose ends have an irrational `cos²`. -/
theorem distance_two_needed : ∃ (p a b c : E), ⟪a, b⟫_ℝ = 0 ∧ ⟪b, c⟫_ℝ = 0 ∧
    csq p a = 1 / 4 ∧ csq p b = 1 / 4 ∧ csq p c = 1 / 3 ∧ csq a c ∉ QR := by
  have s3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have s8 : √8 * √8 = (8 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have s5 : √5 * √5 = (5 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have irr : Irrational √((40 : ℕ) : ℝ) := by
    rw [irrational_sqrt_natCast_iff]; decide +kernel
  have s40 : √8 * √5 = √((40 : ℕ) : ℝ) := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have cc : ∀ v w : E, csq v w = (v 0 * w 0 + v 1 * w 1 + v 2 * w 2) ^ 2 /
      ((v 0 * v 0 + v 1 * v 1 + v 2 * v 2) * (w 0 * w 0 + w 1 * w 1 + w 2 * w 2)) := fun v w => by
    rw [csq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq, inner_eq, inner_eq]
  refine ⟨!₂[0, 0, 1], !₂[-1, √8, √3], !₂[√3, 0, 1], !₂[-1, √5, √3], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inner_eq]; simp
  · rw [inner_eq]; simp
  · rw [cc]; simp [s3, s8, pow_two]; norm_num
  · rw [cc]; simp [s3]; norm_num
  · rw [cc]; simp [s3, s5, pow_two]; norm_num
  · rintro ⟨q, hq⟩
    have e : csq (!₂[-1, √8, √3] : E) !₂[-1, √5, √3] = (4 + √((40 : ℕ) : ℝ)) ^ 2 / 108 := by
      rw [cc, ← s40]; simp [s3, s5, s8]; ring
    have s : √((40 : ℕ) : ℝ) ^ 2 = 40 := by rw [Real.sq_sqrt (by positivity)]; norm_num
    have hq : (q : ℝ) = _ := hq
    rw [e] at hq
    generalize √((40 : ℕ) : ℝ) = w at *
    refine irr ⟨(108 * q - 56) / 8, ?_⟩
    push_cast; rw [hq]; linear_combination s / 8

/-! ### 012 -/

/-- **012 for every ray of every system.**  `v` any ray of a KS system, `S` any set of rays with `v` and without a
right angle that leaves at most six of the bases that miss `v` without a 1: three independent rays are blocked. -/
theorem system_blocked {V : Type} [Fintype V] {x : V → E} (h : IsKS x) (h20 : RayPrice 20) (v : V) (S : Set V)
    (hv : v ∈ S) (hS : NoRightAngle x S) (F : Finset (Finset V)) (hF : ∀ t, t ∈ F ↔ IsBase x t ∧ v ∉ t)
    (h6 : (leftOver F S).card ≤ 6) :
    ∃ z : Fin 3 → V, (∀ i, z i ∈ blocked x (leftOver F S) S) ∧ LinearIndependent ℝ fun i => x (z i) :=
  threeBlocked (k := 6) h20 (by norm_num) x v F S (IsKS.isRays' h) (fun t ht => ((hF t).1 ht).1)
    ((forces_basesOff h v).mono fun t ht => (hF t).2 ht) hv hS h6

/-- The list form is needed: in the statement for a list, `ColourPrice k` fails for large `k`, as KS systems exist. -/
theorem colourPrice_fails {V : Type} [Fintype V] {x : V → E} (h : IsKS x) : ¬ColourPrice ((bases x).card + 1) := by
  intro hk
  obtain ⟨c, hc, hm⟩ := hk x (bases x) (IsKS.isRays' h) (fun t ht => mem_bases.1 ht) (Nat.lt_succ_self _)
  obtain ⟨t, ht, hn⟩ := ks_miss h c hc
  obtain ⟨a, ha, hac⟩ := hm t (mem_bases.2 ht)
  exact hn a ha hac

/-- The same for the system on 36 rays in whole numbers of the library `Fields`. -/
theorem colourPrice_fails36 : ¬∀ k, ColourPrice k := fun h => colourPrice_fails Fields.moving36_isKS (h _)

end Partial
