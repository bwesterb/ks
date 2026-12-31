import SwitchOffCap.Main
import SwitchOffCap.Integer

/-!
# Sharp examples and controls (065, section 3)

`X3`, …, `X7`: the integer examples of the text, 14 rays each, the marked rays last (`X7` is the ring of seven with its normals); `P`: their right angles,
`B`: their bases.  `X0`: the ring of five of math-model 056bv with its five normals.
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open Exchange Cutting

set_option maxRecDepth 100000

namespace SwitchOffCap

def X3 : List Z3 := [(1, 0, 0), (1, 0, -2), (1, 1, 0), (1, 0, 1), (0, 1, -1), (2, -1, 1), (1, -1, 0), (0, 1, 0), (1, -1, -1), (1, 1, -1), (0, 0, 1), (0, 1, 1), (2, 0, 1), (1, 2, -1)]
def P3 : List (ℕ × ℕ) := [(0, 4), (0, 7), (0, 10), (0, 11), (1, 5), (1, 7), (1, 12), (2, 6), (2, 8), (2, 10), (3, 7), (3, 8), (3, 9), (3, 13), (4, 8), (4, 11), (5, 9), (5, 11), (6, 9), (6, 10), (7, 10), (7, 12), (8, 13), (9, 11)]
def B3 : List (ℕ × ℕ × ℕ) := [(0, 4, 11), (0, 7, 10), (1, 7, 12), (2, 6, 10), (3, 8, 13), (5, 9, 11)]
def S3 : List ℕ := [2496, 4141, 7176, 8372, 10372, 12325, 15360]
def X4 : List Z3 := [(1, 0, 1), (1, -2, 2), (1, 0, 0), (1, 2, 0), (1, 1, -1), (2, 1, 0), (0, 1, 0), (2, -1, -2), (0, 1, 1), (0, 0, 1), (2, -4, -5), (1, 4, -1), (2, -1, 1), (2, -1, 0)]
def P4 : List (ℕ × ℕ) := [(0, 4), (0, 6), (0, 7), (0, 11), (1, 5), (1, 7), (1, 8), (1, 10), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (3, 12), (3, 13), (4, 8), (4, 12), (5, 9), (5, 10), (6, 9), (7, 11), (8, 12), (9, 13)]
def B4 : List (ℕ × ℕ × ℕ) := [(0, 7, 11), (1, 5, 10), (2, 6, 9), (3, 9, 13), (4, 8, 12)]
def S4 : List ℕ := [1680, 2078, 3100, 4611, 5633, 6658, 7680, 8372, 9364, 10262, 11284, 12295, 13317, 14342, 15364]
def X5 : List Z3 := [(1, 0, 1), (1, 1, 0), (2, -1, 0), (2, 0, -1), (2, 1, -2), (1, -1, -1), (0, 0, 1), (1, 2, 2), (0, 1, 0), (1, 2, -1), (1, -1, 0), (2, 4, -5), (2, -2, 1), (1, 0, 2)]
def P5 : List (ℕ × ℕ) := [(0, 4), (0, 5), (0, 8), (0, 9), (1, 5), (1, 6), (1, 10), (1, 12), (2, 6), (2, 7), (2, 9), (2, 11), (3, 7), (3, 8), (3, 13), (4, 7), (4, 12), (5, 9), (6, 8), (6, 10), (7, 11), (7, 12), (8, 13)]
def B5 : List (ℕ × ℕ × ℕ) := [(0, 5, 9), (1, 6, 10), (2, 7, 11), (3, 8, 13), (4, 7, 12)]
def X6 : List Z3 := [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (0, 3, 4), (3, 0, 4), (4, -4, 3), (4, -4, -3), (0, 4, -3), (25, 16, -12), (3, -3, -8), (3, -3, 8), (16, 25, -12), (4, 0, -3)]
def P6 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 4), (0, 8), (1, 2), (1, 5), (1, 13), (2, 3), (3, 6), (3, 7), (3, 10), (3, 11), (4, 6), (4, 8), (4, 9), (5, 7), (5, 12), (5, 13), (6, 9), (6, 10), (7, 11), (7, 12)]
def B6 : List (ℕ × ℕ × ℕ) := [(0, 1, 2), (0, 4, 8), (1, 5, 13), (3, 6, 10), (3, 7, 11), (4, 6, 9), (5, 7, 12)]
def X7 : List Z3 := [(2, 0, 1), (-1, 4, 2), (-2, -1, 1), (4, -5, 3), (4, 5, 3), (-2, 1, 1), (-1, -4, 2), (4, 5, -8), (2, -1, 3), (1, 5, 7), (3, 0, -4), (1, -5, 7), (2, 1, 3), (4, -5, -8)]
def P7 : List (ℕ × ℕ) := [(0, 1), (0, 6), (0, 7), (0, 13), (1, 2), (1, 7), (1, 8), (2, 3), (2, 8), (2, 9), (3, 4), (3, 9), (3, 10), (4, 5), (4, 10), (4, 11), (5, 6), (5, 11), (5, 12), (6, 12), (6, 13)]
def B7 : List (ℕ × ℕ × ℕ) := [(0, 1, 7), (0, 6, 13), (1, 2, 8), (2, 3, 9), (3, 4, 10), (4, 5, 11), (5, 6, 12)]
def X0 : List Z3 := [(1, 0, 0), (0, 1, 0), (1, 0, 1), (-1, -1, 1), (0, 1, 1), (0, 0, 1), (1, 0, -1), (1, -2, -1), (-2, 1, -1), (0, 1, -1)]
def P0 : List (ℕ × ℕ) := [(0, 1), (0, 4), (0, 5), (0, 9), (1, 2), (1, 5), (1, 6), (2, 3), (2, 6), (2, 7), (3, 4), (3, 7), (3, 8), (4, 8), (4, 9)]
def B0 : List (ℕ × ℕ × ℕ) := [(0, 1, 5), (0, 4, 9), (1, 2, 6), (2, 3, 7), (3, 4, 8)]

/-- Counts of the text: `t` bases, and `e` right angles in no base. -/
def countB (n : ℕ) (X : List Z3) (P : List (ℕ × ℕ)) (B : List (ℕ × ℕ × ℕ)) (e : ℕ) : Bool :=
  (List.range n).all (fun j => (List.range j).all fun i => (decide (dot (at' X i) (at' X j) = 0)) == P.contains (i, j)) &&
    P.length == 3 * B.length + e && decide B.Nodup && decide P.Nodup

theorem rays3 : raysB 14 X3 = true := by decide +kernel
theorem orth3 : orthB 14 X3 P3 B3 = true := by decide +kernel
theorem none3 : noneB 11 P3 B3 = true := by decide +kernel
theorem cap3 : ∀ i < 14, 11 ≤ i → capB (19, 21, 9) (at' X3 i) = true := by decide +kernel
/-- 6 bases, 6 further right angles, and no others. -/
theorem count3 : countB 14 X3 P3 B3 6 = true ∧ B3.length = 6 := by decide +kernel

theorem rays4 : raysB 14 X4 = true := by decide +kernel
theorem orth4 : orthB 14 X4 P4 B4 = true := by decide +kernel
theorem none4 : noneB 10 P4 B4 = true := by decide +kernel
theorem cap4 : ∀ i < 14, 10 ≤ i → capB (13, -25, -2) (at' X4 i) = true := by decide +kernel
/-- 5 bases, 8 further right angles, and no others. -/
theorem count4 : countB 14 X4 P4 B4 8 = true ∧ B4.length = 5 := by decide +kernel

theorem rays5 : raysB 14 X5 = true := by decide +kernel
theorem orth5 : orthB 14 X5 P5 B5 = true := by decide +kernel
theorem none5 : noneB 9 P5 B5 = true := by decide +kernel
theorem cap5 : ∀ i < 14, 9 ≤ i → capB (9, -21, 19) (at' X5 i) = true := by decide +kernel
/-- 5 bases, 8 further right angles, and no others. -/
theorem count5 : countB 14 X5 P5 B5 8 = true ∧ B5.length = 5 := by decide +kernel

theorem rays6 : raysB 14 X6 = true := by decide +kernel
theorem orth6 : orthB 14 X6 P6 B6 = true := by decide +kernel
theorem none6 : noneB 8 P6 B6 = true := by decide +kernel
theorem cap6 : ∀ i < 14, 8 ≤ i → capB (1, 1, -2) (at' X6 i) = true := by decide +kernel
/-- 7 bases, 1 further right angles, and no others. -/
theorem count6 : countB 14 X6 P6 B6 1 = true ∧ B6.length = 7 := by decide +kernel

theorem rays7 : raysB 14 X7 = true := by decide +kernel
theorem orth7 : orthB 14 X7 P7 B7 = true := by decide +kernel
theorem none7 : noneB 7 P7 B7 = true := by decide +kernel
theorem cap7 : ∀ i < 14, 7 ≤ i → capB (0, 0, 1) (at' X7 i) = true := by decide +kernel
/-- 7 bases, 0 further right angles, and no others. -/
theorem count7 : countB 14 X7 P7 B7 0 = true ∧ B7.length = 7 := by decide +kernel

/-- All marked rays in one open cap. -/
abbrev Cap (V : Type) (x : V → E) (A : Set V) : Prop := ∃ p, InCap x p A

abbrev Coh (V : Type) (x : V → E) (A : Set V) : Prop := Coherent x A

theorem example_order {r m : ℕ} {X : List Z3} {P : List (ℕ × ℕ)} {B : List (ℕ × ℕ × ℕ)} {p : Z3} (hr : m + r = 14) (h1 : raysB 14 X = true)
    (h2 : orthB 14 X P B = true) (h3 : noneB m P B = true) (h4 : ∀ i < 14, m ≤ i → capB p (at' X i) = true) : 14 ∈ orders Cap r := by
  have e : ((Finset.univ.filter fun i : Fin 14 => m ≤ i.val : Finset (Fin 14)) : Set (Fin 14)) = {i | m ≤ i.val} := by ext i; simp
  refine ⟨Fin 14, inferInstance, rays X, Finset.univ.filter fun i => m ≤ i.val, by simp, ?_, isRays h1, ⟨vec p, ?_⟩, ?_⟩
  · have k : m ≤ 14 := by omega
    obtain rfl : r = 14 - m := by omega
    clear hr h3 h4 e
    interval_cases m <;> decide
  · rw [e]; exact fun i hi => near_vec.2 (h4 i.val i.2 hi)
  · rw [e]; exact not_off h2 h3

/-- For `r ≥ 7`: the ring of seven, and the further marked rays `(1, 0, k + 2)`. -/
noncomputable def bigX (s : ℕ) : Fin 14 ⊕ Fin s → E := Sum.elim (rays X7) fun k => vec (1, 0, (k.val : ℤ) + 2)

theorem big_rays (s : ℕ) : IsRays (bigX s) := by
  have h7 := isRays rays7
  have cross7 : ∀ i : Fin 14, ∀ k : ℕ, par (at' X7 i) (1, 0, (k : ℤ) + 2) = false := by
    intro i k
    have hy : ∀ i : Fin 14, (at' X7 i).2.1 ≠ 0 ∨ at' X7 i = (2, 0, 1) ∨ at' X7 i = (3, 0, -4) := by decide +kernel
    rw [← Bool.not_eq_true, par, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
    rintro ⟨⟨h1, h2⟩, -⟩
    rcases hy i with h | h | h
    · exact h (by simpa using h1.symm)
    · rw [h] at h2; simp only at h2; omega
    · rw [h] at h2; simp only at h2; omega
  refine ⟨fun v => ?_, fun v w ne r => ?_⟩
  · rcases v with i | k
    · exact h7.ne_zero i
    · refine vec_ne ?_
      simp only [dot]; nlinarith [sq_nonneg ((k.val : ℤ) + 2)]
  · rcases v with i | k <;> rcases w with j | l
    · exact h7.not_parallel i j (fun e => ne (by rw [e])) r
    · exact vec_par (cross7 i l) r
    · exact vec_par (by rw [par_symm]; exact cross7 j k) r
    · refine vec_par ?_ r
      rw [← Bool.not_eq_true, par, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
      rintro ⟨⟨-, h2⟩, -⟩
      simp only at h2
      exact ne (by rw [show k = l from Fin.ext (by omega)])

theorem big_order (s : ℕ) : 14 + s ∈ orders Cap (7 + s) := by
  classical
  have e : (((Finset.univ.filter fun i : Fin 14 => 7 ≤ i.val).disjSum Finset.univ : Finset (Fin 14 ⊕ Fin s)) : Set (Fin 14 ⊕ Fin s)) =
      {v | ∀ i, v = Sum.inl i → 7 ≤ i.val} := by
    ext v; rcases v with i | k <;> simp
  refine ⟨Fin 14 ⊕ Fin s, inferInstance, bigX s, (Finset.univ.filter fun i : Fin 14 => 7 ≤ i.val).disjSum Finset.univ, by simp, ?_, big_rays s,
    ⟨vec (0, 0, 1), ?_⟩, ?_⟩
  · rw [Finset.card_disjSum, Finset.card_univ, Fintype.card_fin]; congr 1
  · rw [e]
    rintro (i | k) h
    · exact near_vec.2 (cap7 i.val i.2 (h i rfl))
    · refine near_vec.2 (decide_eq_true ?_)
      simp only [dot]; nlinarith [(Nat.cast_nonneg k.val : (0 : ℤ) ≤ k.val)]
  · rw [e]
    rintro ⟨c, h1, h2, h3⟩
    refine not_off orth7 none7 ⟨{i | Sum.inl i ∈ c}, fun a ha b hb ne => h1 _ ha _ hb fun e => ne (Sum.inl.inj e),
      fun i hi hc => h2 (Sum.inl i) (fun j hj => by rw [← Sum.inl.inj hj]; exact hi) hc, fun t ht => ?_⟩
    have base : IsBase (bigX s) (t.map Function.Embedding.inl) := by
      refine ⟨?_, by rw [Finset.card_map]; exact ht.2⟩
      intro a ha b hb ne
      obtain ⟨a, ha', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha)
      obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb)
      exact ⟨ne, (ht.1 ha' hb' fun e => ne (by rw [e])).2⟩
    obtain ⟨a, ha, ac⟩ := h3 _ base
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
    exact ⟨b, hb, ac⟩

theorem attained {r : ℕ} (hr : 3 ≤ r) : max 14 (r + 7) ∈ orders Cap r := by
  rcases Nat.lt_or_ge r 7 with h | h
  · rw [max_eq_left (by omega)]
    interval_cases r
    exacts [example_order (by norm_num) rays3 orth3 none3 cap3, example_order (by norm_num) rays4 orth4 none4 cap4,
      example_order (by norm_num) rays5 orth5 none5 cap5, example_order (by norm_num) rays6 orth6 none6 cap6]
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [max_eq_right (by omega), show 7 + s + 7 = 14 + s by ring]
    exact big_order s

/-- **The theorem of 065, for one open cap of 45 degrees.**  For `r ≥ 3` the least number of rays of a family in which `r` marked rays, all in one open cap of
45 degrees, cannot be 0 together is `max(14, r + 7)`. -/
theorem cost_cap {r : ℕ} (hr : 3 ≤ r) : IsLeast (orders Cap r) (max 14 (r + 7)) := by
  refine ⟨attained hr, ?_⟩
  rintro n ⟨V, _, x, A, rfl, rfl, hx, ⟨p, hp⟩, h⟩
  exact lower_bound hx hp.coherent (fun t ht => ht) h

/-- **The theorem of 065, for coherent marks**: the same least number. -/
theorem cost {r : ℕ} (hr : 3 ≤ r) : IsLeast (orders Coh r) (max 14 (r + 7)) := by
  constructor
  · obtain ⟨V, i, x, A, h1, h2, h3, ⟨p, hp⟩, h4⟩ := attained hr
    exact ⟨V, i, x, A, h1, h2, h3, hp.coherent, h4⟩
  · rintro n ⟨V, _, x, A, rfl, rfl, hx, hA, h⟩
    exact lower_bound hx hA (fun t ht => ht) h

/-! ### For three and four marks every other word extends -/

theorem words_of {r m : ℕ} {X : List Z3} {S : List ℕ} (hr : m + r = 14) (h : ∀ w < 2 ^ r, w ≠ 0 → someB 14 X (nth S (w - 1)) = true ∧
    ∀ i < r, (nth S (w - 1)).testBit (m + i) = w.testBit i) (Q : ℕ → Prop) (hQ : ∃ i < r, Q i) :
    ∃ c : Set (Fin 14), NoRightAngle (rays X) c ∧ (∀ t, IsBase (rays X) t → ∃ i ∈ t, i ∈ c) ∧ ∀ i : Fin 14, m ≤ i.val → (i ∈ c ↔ Q (i.val - m)) := by
  obtain ⟨w, hw, hb⟩ := exists_number Q r
  have w0 : w ≠ 0 := by rintro rfl; obtain ⟨i, hi, q⟩ := hQ; have := (hb i hi).2 q; simp at this
  obtain ⟨h1, h2⟩ := h w hw w0
  obtain ⟨k1, k2⟩ := some_on h1
  refine ⟨_, k1, k2, fun i hi => ?_⟩
  have := h2 (i.val - m) (by omega)
  rw [Nat.add_sub_cancel' hi] at this
  rw [Set.mem_ofPred_eq, this]
  exact hb _ (by omega)

/-- `r = 3`: every word but 000 extends.  (`Q i`: the marked ray number `i` has the value 1.) -/
theorem words3 (Q : ℕ → Prop) (hQ : ∃ i < 3, Q i) : ∃ c : Set (Fin 14), NoRightAngle (rays X3) c ∧ (∀ t, IsBase (rays X3) t → ∃ i ∈ t, i ∈ c) ∧
    ∀ i : Fin 14, 11 ≤ i.val → (i ∈ c ↔ Q (i.val - 11)) := words_of (r := 3) (S := S3) (by norm_num) (by decide +kernel) Q hQ

/-- `r = 4`: every word but 0000 extends. -/
theorem words4 (Q : ℕ → Prop) (hQ : ∃ i < 4, Q i) : ∃ c : Set (Fin 14), NoRightAngle (rays X4) c ∧ (∀ t, IsBase (rays X4) t → ∃ i ∈ t, i ∈ c) ∧
    ∀ i : Fin 14, 10 ≤ i.val → (i ∈ c ↔ Q (i.val - 10)) := words_of (r := 4) (S := S4) (by norm_num) (by decide +kernel) Q hQ

/-! ### Controls -/

/-- **Without coherence the bound is false** (math-model 056bv): ten rays, five marked ones, no two of them at a right angle, that cannot be 0 together. -/
theorem without_coherence : IsRays (rays X0 : Fin 10 → E) ∧ (∀ i j : Fin 10, 5 ≤ i.val → 5 ≤ j.val → i ≠ j → ⟪(rays X0 : Fin 10 → E) i, rays X0 j⟫_ℝ ≠ 0) ∧
    ¬CanSwitchOff (rays X0 : Fin 10 → E) (allBases (rays X0)) {i | 5 ≤ i.val} ∧ ¬Coherent (rays X0 : Fin 10 → E) {i | 5 ≤ i.val} := by
  have r0 : raysB 10 X0 = true := by decide +kernel
  have o0 : ¬CanSwitchOff (rays X0 : Fin 10 → E) (allBases (rays X0)) {i | 5 ≤ i.val} := not_off (P := P0) (B := B0) (by decide +kernel) (by decide +kernel)
  refine ⟨isRays r0, fun i j hi hj ne => ?_, o0, fun h => ?_⟩
  · have : ∀ i j : Fin 10, 5 ≤ i.val → 5 ≤ j.val → i ≠ j → dot (at' X0 i) (at' X0 j) ≠ 0 := by decide +kernel
    change ⟪vec _, vec _⟫_ℝ ≠ 0
    rw [inner_vec]; exact_mod_cast this i j hi hj ne
  · have e : ((Finset.univ.filter fun i : Fin 10 => 5 ≤ i.val : Finset (Fin 10)) : Set (Fin 10)) = {i | 5 ≤ i.val} := by ext i; simp
    have := lower_bound (isRays r0) (A := Finset.univ.filter fun i : Fin 10 => 5 ≤ i.val) (by rw [e]; exact h) (fun t ht => ht) (by rw [e]; exact o0)
    rw [Fintype.card_fin] at this
    have := (le_max_left _ _).trans this
    omega

/-- **The cap must not be much wider**: in the same ten rays the five marked ones lie in one open cap of 61.3 degrees (`cos² > 0.231`). -/
theorem wide_cap : ∀ i : Fin 10, 5 ≤ i.val → 231 * (‖vec (1, 1, 4)‖ ^ 2 * ‖(rays X0 : Fin 10 → E) i‖ ^ 2) < 1000 * ⟪vec (1, 1, 4), rays X0 i⟫_ℝ ^ 2 := by
  intro i hi
  have : ∀ i : Fin 10, 5 ≤ i.val → 231 * (dot (1, 1, 4) (1, 1, 4) * dot (at' X0 i) (at' X0 i)) < 1000 * dot (1, 1, 4) (at' X0 i) ^ 2 := by decide +kernel
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  change 231 * (⟪vec _, vec _⟫_ℝ * ⟪vec _, vec _⟫_ℝ) < 1000 * ⟪vec _, vec _⟫_ℝ ^ 2
  rw [inner_vec, inner_vec, inner_vec]; exact_mod_cast this i hi

/-- A ring of five right angles (rays `(1,0,0), (0,1,0), (1,0,60), (-3600,-1,60), (0,60,1)`). -/
def Y5 : List Z3 := [(1, 0, 0), (0, 1, 0), (1, 0, 60), (-3600, -1, 60), (0, 60, 1)]

theorem ring5 : Ring 5 (ringY Y5) (ringN Y5) := ring_of (by decide +kernel) (by decide +kernel)

/-- **45 degrees is the right radius in the pentagon rule**: four of the five normals lie less than 45.0003 degrees from `(0,-1,1)`
(`cos² > 0.49999`), but by the rule never four in an open cap of 45 degrees. -/
theorem four_just_outside : ∀ i : ZMod 5, i ≠ 1 →
    49999 * (‖vec (0, -1, 1)‖ ^ 2 * ‖(ringN Y5 i : E)‖ ^ 2) < 100000 * ⟪vec (0, -1, 1), ringN Y5 i⟫_ℝ ^ 2 := by
  intro i hi
  have : ∀ i : ZMod 5, i ≠ 1 → 49999 * (dot (0, -1, 1) (0, -1, 1) * dot (nZ Y5 i) (nZ Y5 i)) < 100000 * dot (0, -1, 1) (nZ Y5 i) ^ 2 := by decide +kernel
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ringN, inner_vec, inner_vec, inner_vec]
  exact_mod_cast this i hi

/-- **Three consecutive normals do occur** (in the ring of 056bv). -/
theorem three_occur : Coherent (rays X0 : Fin 10 → E) {i | i.val = 6 ∨ i.val = 7 ∨ i.val = 8} := by
  refine ⟨fun i => if i.val = 8 then -1 else 1, fun i _ => by dsimp only; split_ifs <;> simp, fun i hi j hj ne => ?_⟩
  have : ∀ i j : Fin 10, (i.val = 6 ∨ i.val = 7 ∨ i.val = 8) → (j.val = 6 ∨ j.val = 7 ∨ j.val = 8) → i ≠ j →
      0 < (if i.val = 8 then (-1 : ℤ) else 1) * ((if j.val = 8 then (-1 : ℤ) else 1) * dot (at' X0 i) (at' X0 j)) := by decide +kernel
  have := this i j hi hj ne
  rw [real_inner_smul_left, real_inner_smul_right]
  change 0 < _ * (_ * ⟪vec _, vec _⟫_ℝ)
  rw [inner_vec]
  have : (0 : ℝ) < (((if i.val = 8 then (-1 : ℤ) else 1) * ((if j.val = 8 then (-1 : ℤ) else 1) * dot (at' X0 i) (at' X0 j)) : ℤ) : ℝ) := by
    exact_mod_cast this
  push_cast at this
  exact this

end SwitchOffCap
