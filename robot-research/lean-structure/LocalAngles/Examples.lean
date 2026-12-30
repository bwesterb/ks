import LocalAngles.Main
import Exchange.Examples

/-! # Controls, and the cycle of length eight (049f, section 4) -/

open scoped InnerProductSpace Matrix
open TriangleRules CosineField CriticalFields

namespace LocalAngles.Examples

/-- The eight rays of the text, with `r` for `√2`; `r = -√2` gives the conjugate position. -/
def ring8 (r : ℝ) : Fin 8 → R3 :=
  ![![1, 0, 0], ![0, 1, 0], ![1, 0, r], ![-r, r, 1], ![1, 1, 0], ![1, -1, 0], ![1, 1, 2], ![0, 2, -1]]

/-- As vectors of `E`. -/
noncomputable def x8 (r : ℝ) (v : Fin 8) : E := Fields.toE (ring8 r v)

theorem bounds {r : ℝ} (hr : r ^ 2 = 2) : (141 / 100 < r ∧ r < 142 / 100) ∨ (-(142 / 100) < r ∧ r < -(141 / 100)) := by
  rcases le_total 0 r with h | h
  · left; constructor <;> nlinarith
  · right; constructor <;> nlinarith

theorem ring8_adj {r : ℝ} (hr : r ^ 2 = 2) (v w : Fin 8) (h : v ≠ w) :
    ring8 r v ⬝ᵥ ring8 r w = 0 ↔ w = v + 1 ∨ v = w + 1 := by
  have b := bounds hr
  fin_cases v <;> fin_cases w <;> first
    | exact absurd rfl h
    | (refine iff_of_true ?_ (by decide); simp [ring8, dotProduct, Fin.sum_univ_three])
    | (refine iff_of_false ?_ (by decide); intro e
       simp [ring8, dotProduct, Fin.sum_univ_three] at e; done)
    | (refine iff_of_false ?_ (by decide); intro e
       simp [ring8, dotProduct, Fin.sum_univ_three] at e
       rcases b with b | b <;> linarith [b.1, b.2])

theorem ring8_cross {r : ℝ} (hr : r ^ 2 = 2) (v w : Fin 8) (h : v ≠ w) : ring8 r v ⨯₃ ring8 r w ≠ 0 := by
  have b := bounds hr
  have r3 : r ^ 3 = 2 * r := by rw [pow_succ, hr]
  have r4 : r ^ 4 = 4 := by rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr]; norm_num
  rw [Ne, cross_zero_iff]
  fin_cases v <;> fin_cases w <;> first
    | exact absurd rfl h
    | (intro e
       simp only [ring8, dotProduct, Fin.sum_univ_three, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk, Matrix.cons_val,
         Matrix.cons_val_zero, Matrix.cons_val_one] at e
       ring_nf at e
       rcases b with b | b <;> linarith [b.1, b.2])

theorem x8_rays {r : ℝ} (hr : r ^ 2 = 2) : Rays (x8 r) := by
  have np : ∀ v w, v ≠ w → ∀ s : ℝ, x8 r w ≠ s • x8 r v := fun v w h s => toE_not_parallel (ring8_cross hr v w h) s
  refine ⟨fun v h => ?_, np⟩
  obtain ⟨w, hw⟩ := exists_ne v
  exact np w v hw 0 (by rw [h, zero_smul])

theorem x8_adj {r : ℝ} (hr : r ^ 2 = 2) (v w : Fin 8) : (orthGraph (x8 r)).Adj v w ↔ w = v + 1 ∨ v = w + 1 := by
  rw [orthGraph_adj, x8, x8, inner_toE']
  constructor
  · exact fun h => (ring8_adj hr v w h.1).1 h.2
  · intro h
    have hne : v ≠ w := by revert h; revert v w; decide
    exact ⟨hne, (ring8_adj hr v w hne).2 h⟩

/-- The local squared cosines, the same rational numbers for `√2` and `-√2`. -/
theorem x8_local {r : ℝ} (hr : r ^ 2 = 2) (v : Fin 8) : cosSq (x8 r v) (x8 r (v + 1 + 1)) =
    ((![1/3, 2/5, 1/6, 4/5, 1/3, 2/5, 1/6, 4/5] : Fin 8 → ℚ) v : ℝ) := by
  rw [x8, x8, cosSq_toE]
  have h4 : r * r = 2 := by rw [← sq, hr]
  fin_cases v
  all_goals
    simp [cs, ring8, dotProduct, Fin.sum_univ_three, h4]
    try ring_nf
    try rw [hr]
    try norm_num

/-- **Eight can fail** (section 4): an induced eight-cycle whose local squared cosines are rational while
`c(3,7) = (1+2√2)²/18`; every ray has two neighbours that are not orthogonal, and `F ≠ L`. -/
theorem eight_fails : Rays (x8 √2) ∧ IsInducedCycle (orthGraph (x8 √2)) (id : Fin 8 → Fin 8) ∧
    TwoNeighbours (orthGraph (x8 √2)) ∧ localField (x8 √2) = ⊥ ∧
    cosSq (x8 √2 2) (x8 √2 6) = (1 + 2 * √2) ^ 2 / 18 ∧ cosField (x8 √2) ≠ localField (x8 √2) := by
  have hr : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have c37 : cosSq (x8 √2 2) (x8 √2 6) = (1 + 2 * √2) ^ 2 / 18 := by
    rw [x8, x8, cosSq_toE]
    have h3 : (1 : ℝ) + √2 * √2 = 3 := by rw [← sq, hr]; norm_num
    simp only [cs, ring8, dotProduct, Fin.sum_univ_three, Matrix.cons_val]
    rw [show (1 : ℝ) * 1 + 0 * 0 + √2 * √2 = 3 by linarith]
    congr 1 <;> ring
  have loc : localField (x8 √2) = ⊥ := by
    refine le_antisymm (Subfield.closure_le.2 ?_) bot_le
    rintro _ ⟨u, v, w, uv, uw, rfl⟩
    rw [x8_adj hr] at uv uw
    have cc : ∀ y z : E, cosSq y z = cosSq z y := fun y z => by unfold cosSq; rw [real_inner_comm, mul_comm]
    have cases8 : ∀ u v w : Fin 8, (v = u + 1 ∨ u = v + 1) → (w = u + 1 ∨ u = w + 1) →
        v = w ∨ w = v + 1 + 1 ∨ v = w + 1 + 1 := by decide
    have rat : ∀ q : ℚ, (q : ℝ) ∈ (⊥ : Subfield ℝ) := fun q => SubfieldClass.ratCast_mem _ q
    rcases cases8 u v w uv uw with rfl | rfl | rfl
    · rw [x8, cosSq_toE, cs_self (by
        obtain ⟨w, hw⟩ := exists_ne v
        exact (ne_of_cross (ring8_cross hr v w hw.symm)).1)]
      exact one_mem _
    · rw [x8_local hr]; exact rat _
    · rw [cc, x8_local hr]; exact rat _
  refine ⟨x8_rays hr, ⟨Function.injective_id, fun i j => x8_adj hr i j⟩, fun v => ?_, loc, c37, fun e => ?_⟩
  · refine ⟨v + 1, v - 1, by revert v; decide, (x8_adj hr _ _).2 (Or.inl rfl), (x8_adj hr _ _).2 (Or.inr (by simp)), ?_⟩
    rw [x8_adj hr]; revert v; decide
  · have m : cosSq (x8 √2 2) (x8 √2 6) ∈ cosField (x8 √2) := cosSq_mem _ _ _
    rw [e, loc, c37] at m
    obtain ⟨q, hq⟩ : ∃ q : ℚ, (q : ℝ) = (1 + 2 * √2) ^ 2 / 18 :=
      (bot_le : (⊥ : Subfield ℝ) ≤ (algebraMap ℚ ℝ).fieldRange) m
    refine irrational_sqrt_two ⟨(18 * q - 9) / 4, ?_⟩
    push_cast; rw [hq]; linear_combination hr

/-- The conjugate position has the same graph and the same local squared cosines, and no rotation (or
reflection) takes one to the other: `c(3,7)` differs. -/
theorem eight_conjugate : (orthGraph (x8 (-√2)) = orthGraph (x8 √2)) ∧
    (∀ u v w, (orthGraph (x8 √2)).Adj u v → (orthGraph (x8 √2)).Adj u w →
      cosSq (x8 (-√2) v) (x8 (-√2) w) = cosSq (x8 √2 v) (x8 √2 w)) ∧
    cosSq (x8 (-√2) 2) (x8 (-√2) 6) ≠ cosSq (x8 √2 2) (x8 √2 6) := by
  have hr : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hr' : (-√2) ^ 2 = (2 : ℝ) := by rw [neg_sq, hr]
  have cc : ∀ y z : E, cosSq y z = cosSq z y := fun y z => by unfold cosSq; rw [real_inner_comm, mul_comm]
  refine ⟨by ext v w; rw [x8_adj hr, x8_adj hr'], fun u v w uv uw => ?_, fun e => ?_⟩
  · rw [x8_adj hr] at uv uw
    have cases8 : ∀ u v w : Fin 8, (v = u + 1 ∨ u = v + 1) → (w = u + 1 ∨ u = w + 1) →
        v = w ∨ w = v + 1 + 1 ∨ v = w + 1 + 1 := by decide
    rcases cases8 u v w uv uw with rfl | rfl | rfl
    · have s : ∀ {r : ℝ}, r ^ 2 = 2 → cosSq (x8 r v) (x8 r v) = 1 := fun {r} hr => by
        rw [x8, cosSq_toE, cs_self (by
          obtain ⟨w, hw⟩ := exists_ne v
          exact (ne_of_cross (ring8_cross hr v w hw.symm)).1)]
      rw [s hr, s hr']
    · rw [x8_local hr, x8_local hr']
    · rw [cc, x8_local hr', cc, x8_local hr]
  · rw [eight_fails.2.2.2.2.1, x8, x8, cosSq_toE] at e
    simp only [cs, ring8, dotProduct, Fin.sum_univ_three, Matrix.cons_val] at e
    rw [show (1 : ℝ) * 1 + 0 * 0 + -√2 * -√2 = 3 by linear_combination hr] at e
    have p : 0 < √2 := by positivity
    have : (1 * 1 + 0 * 1 + -√2 * 2) ^ 2 / (3 * (1 * 1 + 1 * 1 + 2 * 2)) = (1 - 2 * √2) ^ 2 / 18 := by congr 1 <;> ring
    rw [this] at e
    linarith

/-- `F = L` is no general fact: a Kochen-Specker system in which every ray is needed can have `F ≠ L`. -/
theorem critical_not_local : ∃ x : Fin 50 → E, IsCriticalKS x ∧ cosField x ≠ localField x := by
  obtain ⟨x, a, -, c⟩ := fifty_rays
  refine ⟨x, a, fun e => ?_⟩
  rw [e, Subfield.relfinrank_self] at c
  omega

/-! ### The hypotheses can be met: the 31 rays of Conway and Kochen -/

open Exchange.Examples in
theorem ck_adj {i j : Fin 31} : (orthGraph ck).Adj i j ↔ i ≠ j ∧ dot (z i) (z j) = 0 := by
  rw [orthGraph_adj, ck_orth]

/-- The order in which the closure of an edge with two starts reaches all rays. -/
def steps : List (Fin 31 × Fin 31 × Fin 31) :=
  [(15, 0, 3), (20, 0, 10), (30, 3, 13), (8, 20, 30), (11, 20, 8), (14, 3, 11), (16, 3, 14), (18, 10, 30), (19, 10, 16), (21, 10, 14), (22, 10, 19), (25, 11, 14), (27, 0, 25), (28, 13, 19), (29, 3, 22), (1, 15, 25), (2, 15, 21), (4, 15, 11), (6, 15, 8), (7, 15, 18), (9, 20, 16), (12, 20, 29), (17, 3, 29), (23, 16, 27), (24, 0, 27), (26, 21, 2), (5, 15, 6)]

/-- Three neighbours of each ray. -/
def three : List (Fin 31 × Fin 31 × Fin 31) :=
  [(3, 10, 15), (7, 15, 25), (4, 9, 15), (0, 13, 14), (2, 11, 15), (6, 15, 23), (5, 8, 15), (1, 12, 15), (6, 11, 20), (2, 12, 16), (0, 18, 19), (4, 8, 14), (7, 9, 20), (3, 28, 30), (3, 11, 16), (0, 1, 2), (3, 9, 14), (3, 26, 29), (7, 10, 21), (4, 10, 16), (0, 8, 9), (2, 10, 14), (6, 10, 19), (5, 9, 16), (0, 26, 27), (1, 11, 14), (2, 17, 21), (0, 23, 24), (4, 13, 19), (3, 12, 17), (3, 8, 13)]

open Exchange.Examples in
theorem three_ok : ∀ v : Fin 31, let t := three.getD v.1 (0, 0, 0)
    (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) ∧ (v ≠ t.1 ∧ dot (z v) (z t.1) = 0) ∧
    (v ≠ t.2.1 ∧ dot (z v) (z t.2.1) = 0) ∧ v ≠ t.2.2 ∧ dot (z v) (z t.2.2) = 0 := by decide +kernel

open Exchange.Examples in
theorem steps_ok : (steps.all fun s => s.2.1 != s.2.2 && ((s.1 != s.2.1 && dot (z s.1) (z s.2.1) == 0) &&
    (s.1 != s.2.2 && dot (z s.1) (z s.2.2) == 0))) = true := by decide +kernel

/-- Each step uses only the starts and earlier steps. -/
def order (S : List (Fin 31)) : List (Fin 31 × Fin 31 × Fin 31) → Bool
  | [] => (List.finRange 31).all fun v => S.contains v
  | s :: T => S.contains s.2.1 && (S.contains s.2.2 && order (s.1 :: S) T)

theorem order_sound {G : SimpleGraph (Fin 31)} {S₀ : Set (Fin 31)} : ∀ (T : List (Fin 31 × Fin 31 × Fin 31))
    (S : List (Fin 31)), (∀ v ∈ S, Known G S₀ v) →
    (∀ s ∈ T, s.2.1 ≠ s.2.2 ∧ G.Adj s.1 s.2.1 ∧ G.Adj s.1 s.2.2) → order S T = true → Generates G S₀ := by
  intro T
  induction T with
  | nil =>
    intro S hS _ h v
    exact hS v (by simpa using List.all_eq_true.1 h v (List.mem_finRange v))
  | cons s T ih =>
    intro S hS hT h
    simp only [order, Bool.and_eq_true, List.contains_iff_mem] at h
    obtain ⟨a, b, c⟩ := hT s List.mem_cons_self
    refine ih _ (fun v hv => ?_) (fun t ht => hT t (List.mem_cons_of_mem _ ht)) h.2.2
    rcases List.mem_cons.1 hv with rfl | hv
    · exact .step (hS _ h.1) (hS _ h.2.1) a b c
    · exact hS v hv

open Exchange.Examples in
/-- **Positive control**: a Kochen-Specker system that satisfies the hypotheses of `two_starts`, of
`generators_tfae` and of the criterion `field_eq`. -/
theorem ck_generates : IsKS ck ∧ Rays ck ∧ MinDegThree (orthGraph ck) ∧ EdgeAndTwoStarts (orthGraph ck) ∧
    (∃ e, Generates (orthGraph ck) (classNbhd (orthGraph ck) e)) ∧ cosField ck = localField ck := by
  have hr : Rays ck := ⟨ck_isKS.ne_zero, ck_isKS.not_parallel⟩
  have hd : MinDegThree (orthGraph ck) := by
    intro v
    obtain ⟨h1, h2, h3, h4⟩ := three_ok v
    exact ⟨_, _, _, h1.1, h1.2.1, h1.2.2, ck_adj.2 h2, ck_adj.2 h3, ck_adj.2 h4⟩
  have h2 : EdgeAndTwoStarts (orthGraph ck) := by
    refine ⟨0, 3, 10, 13, ck_adj.2 (by decide +kernel), ?_, ?_, order_sound steps [0, 3, 10, 13] ?_ ?_ (by decide +kernel)⟩
    · simp only [SideStart, ck_adj]; decide +kernel
    · simp only [SideStart, ck_adj]; decide +kernel
    · intro v hv; exact .start (by simpa using hv)
    · intro s hs
      have := List.all_eq_true.1 steps_ok s hs
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
      exact ⟨this.1, ck_adj.2 this.2.1, ck_adj.2 this.2.2⟩
  have hp : Pentagon (orthGraph ck) := ((generators_tfae hr.squareFree hd).out 2 3).1 h2
  obtain ⟨e, he⟩ := criterion_of_pentagon hr.squareFree hp
  exact ⟨ck_isKS, hr, hd, h2, ⟨e, he⟩, field_eq hr hd e he⟩

end LocalAngles.Examples
