import TwoOmitted.Geometry
import TwoOmitted.Move

/-!
# Controls

All rows occur, for rays in space; the hypotheses of sections 3 and 4 can be met; the criterion needs the bound on `r`.
-/

namespace TwoOmitted

open TriangleRules (IsEmbedding GraphUncolourable E)
open scoped InnerProductSpace

/-- **The row `R` occurs in space, with (`a`) or without a right angle between the holes**: different rays, `G` ALL their right angles,
a proper labelling off `p`, `q`, both in at most two bases, which survives the test and is the row `R`. -/
def Occurs (R : Row) (a : Prop) : Prop :=
  ∃ (n : ℕ) (x : Fin n → E) (G : SimpleGraph (Fin n)) (B : Finset (Finset (Fin n))) (c : Fin n → Fin 3) (p q : Fin n),
    IsEmbedding G x ∧ (∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ = 0 → G.Adj i j) ∧ (∀ t ∈ B, G.IsNClique 3 t) ∧ p ≠ q ∧ mult B p ≤ 2 ∧ mult B q ≤ 2 ∧
    Proper G c p q ∧ Survives G B c p q ∧ Fits B c p q R 1 ∧ (G.Adj p q ↔ a)

abbrev Z3 := ℤ × ℤ × ℤ
def dotZ (a b : Z3) : ℤ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2
def crossZ (a b : Z3) : Z3 := (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)
def vl {n : ℕ} (l : List Z3) : Fin n → Z3 := fun i => l.getD i 0
noncomputable def real (a : Z3) : E := !₂[(a.1 : ℝ), (a.2.1 : ℝ), (a.2.2 : ℝ)]

lemma inner_real (a b : Z3) : ⟪real a, real b⟫_ℝ = (dotZ a b : ℝ) := by
  rw [TriangleRules.inner_eq]; simp [real, dotZ]

lemma not_par {a b : Z3} (h : crossZ a b ≠ 0) (r : ℝ) : real b ≠ r • real a := by
  intro e
  have e0 := congrArg (fun v : E => v 0) e
  have e1 := congrArg (fun v : E => v 1) e
  have e2 := congrArg (fun v : E => v 2) e
  simp [real] at e0 e1 e2
  refine h (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [crossZ, Prod.fst_zero, Prod.snd_zero] <;>
    (rw [← Int.cast_inj (α := ℝ)]; push_cast; simp only [e0, e1, e2]; ring)

/-- All right angles between the rays `v`. -/
def rightAngles {n : ℕ} (v : Fin n → Z3) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ dotZ (v i) (v j) = 0
  symm := ⟨fun i j ⟨h, e⟩ => ⟨h.symm, by rw [← e]; unfold dotZ; ring⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
instance {n : ℕ} (v : Fin n → Z3) : DecidableRel (rightAngles v).Adj := fun i j => inferInstanceAs (Decidable (i ≠ j ∧ dotZ (v i) (v j) = 0))

section comp
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Finset (Finset (Fin n))) (c : Fin n → Fin 3) (x y : Fin n)

abbrev failsC (t : Finset (Fin n)) (i : Fin 3) : Prop := ∀ v ∈ t, ¬(v ≠ x ∧ v ≠ y ∧ c v = i)
def wingsC : Multiset (Fin 3) := (B.filter fun t => x ∈ t ∧ y ∉ t).val.bind fun t => (Finset.univ.filter fun i => failsC c x y t i).val
def thirdC : Multiset (Fin 3) := (B.filter fun t => x ∈ t ∧ y ∈ t).val.bind fun t => (Finset.univ.filter fun i => ¬failsC c x y t i).val

lemma wingsC_eq : wings B c x y = wingsC B c x y := by unfold wings wingsC; congr!
lemma thirdC_eq : third B c x y = thirdC B c x y := by unfold third thirdC; congr!
lemma mult_eqC (u : Fin n) : mult B u = (B.filter fun t => u ∈ t).card := by unfold mult; congr!
omit [DecidableRel G.Adj] in
lemma seen_univ (u : Fin n) (h : ∀ i, ∃ v, (v ≠ x ∧ v ≠ y ∧ c v = i) ∧ G.Adj u v) : seen G c x y u = Finset.univ := by
  ext i; simp only [seen, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact h i
end comp

/-- What is computed. -/
abbrev Chk {n : ℕ} (v : Fin n → Z3) (B : Finset (Finset (Fin n))) (c : Fin n → Fin 3) (x y : Fin n) (R : Row) (a : Prop) : Prop :=
  (∀ i, v i ≠ 0) ∧ (∀ i j, i ≠ j → crossZ (v i) (v j) ≠ 0) ∧ (∀ t ∈ B, t.card = 3 ∧ ∀ i ∈ t, ∀ j ∈ t, i ≠ j → (rightAngles v).Adj i j) ∧ x ≠ y ∧
  (B.filter fun t => x ∈ t).card ≤ 2 ∧ (B.filter fun t => y ∈ t).card ≤ 2 ∧
  (∀ i j, i ≠ x → i ≠ y → j ≠ x → j ≠ y → (rightAngles v).Adj i j → c i ≠ c j) ∧ (∀ i, ∃ t ∈ B, failsC c x y t i) ∧
  (∀ i, ∃ w, (w ≠ x ∧ w ≠ y ∧ c w = i) ∧ (rightAngles v).Adj x w) ∧ (∀ i, ∃ w, (w ≠ x ∧ w ≠ y ∧ c w = i) ∧ (rightAngles v).Adj y w) ∧
  thirdC B c x y = ↑R.common ∧ wingsC B c x y = ↑R.wingsX ∧ wingsC B c y x = ↑R.wingsY ∧ ((rightAngles v).Adj x y ↔ a)

theorem occurs {n : ℕ} (v : Fin n → Z3) (B : Finset (Finset (Fin n))) (c : Fin n → Fin 3) (x y : Fin n) (R : Row) (a : Prop)
    (h : Chk v B c x y R a) : Occurs R a := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  refine ⟨n, fun i => real (v i), rightAngles v, B, c, x, y, ⟨fun i e => ?_, fun i j ij => not_par (h2 i j ij), fun i j k => ?_⟩, fun i j ij k => ⟨ij, ?_⟩,
    fun t ht => ⟨fun i hi j hj ij => (h3 t ht).2 i hi j hj ij, (h3 t ht).1⟩, h4, by rwa [mult_eqC], by rwa [mult_eqC], h7,
    ⟨h8, seen_univ _ c x y x h9, seen_univ _ c x y y h10⟩, ⟨?_, ?_, ?_⟩, h14⟩
  · have : ⟪real (v i), real (v i)⟫_ℝ = 0 := by rw [show real (v i) = 0 from e]; simp
    rw [inner_real] at this
    have : dotZ (v i) (v i) = 0 := by exact_mod_cast this
    unfold dotZ at this
    refine h1 i (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [Prod.fst_zero, Prod.snd_zero] <;>
      nlinarith [mul_self_nonneg (v i).1, mul_self_nonneg (v i).2.1, mul_self_nonneg (v i).2.2]
  · rw [inner_real, k.2]; simp
  · have k : ⟪real (v i), real (v j)⟫_ℝ = 0 := k
    rw [inner_real] at k; exact_mod_cast k
  · rw [thirdC_eq, h11]; simp
  · rw [wingsC_eq, h12]; simp
  · rw [wingsC_eq, h13]; simp

theorem row0_joined : Occurs (rows[0]) True :=
  occurs (n := 9) (vl [(1, 1, -1), (1, -1, 0), (2, -1, 1), (0, 1, 1), (0, 0, 1), (1, 1, 0), (1, 1, -2), (1, 1, 1), (1, 0, 1)]) {{0, 2, 3}, {1, 4, 5}, {1, 6, 7}} (fun i => [0, 0, 1, 2, 0, 2, 0, 1, 0].getD i 0) 0 1 _ _
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem row0_apart : Occurs (rows[0]) False :=
  occurs (n := 8) (vl [(1, 0, 2), (0, 1, -1), (0, 1, 0), (2, 0, -1), (1, 1, 1), (2, -1, -1), (0, 1, 1), (1, 0, 0)]) {{0, 2, 3}, {1, 4, 5}, {1, 6, 7}} (fun i => [0, 0, 2, 1, 2, 0, 0, 1].getD i 0) 0 1 _ _
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem row1_joined : Occurs (rows[1]) True :=
  occurs (n := 11) (vl [(1, -1, 0), (0, 0, 1), (1, 1, 2), (1, 1, -1), (1, 1, 3), (3, 3, -2), (3, -2, 0), (2, 3, 0), (2, 1, 0), (1, -2, 0), (3, 3, -1)]) {{0, 2, 3}, {0, 4, 5}, {1, 6, 7}, {1, 8, 9}} (fun i => [0, 0, 2, 1, 1, 2, 2, 0, 0, 1, 0].getD i 0) 0 1 _ _
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem row1_apart : Occurs (rows[1]) False :=
  occurs (n := 10) (vl [(0, 0, 1), (0, 1, 1), (1, 2, 0), (2, -1, 0), (1, -2, 0), (2, 1, 0), (1, 0, 0), (0, 1, -1), (2, -1, 1), (1, 1, -1)]) {{0, 2, 3}, {0, 4, 5}, {1, 6, 7}, {1, 8, 9}} (fun i => [0, 0, 2, 1, 1, 2, 0, 2, 1, 0].getD i 0) 0 1 _ _
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem row2_joined : Occurs (rows[2]) True :=
  occurs (n := 10) (vl [(0, 1, 0), (1, 0, 0), (1, 0, -1), (1, 0, 1), (2, 0, 1), (1, 0, -2), (0, 1, -1), (0, 1, 1), (0, 1, 2), (0, 2, -1)]) {{0, 2, 3}, {0, 4, 5}, {1, 6, 7}, {1, 8, 9}} (fun i => [0, 0, 2, 1, 2, 0, 1, 2, 0, 1].getD i 0) 0 1 _ _
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem row2_apart : Occurs (rows[2]) False :=
  occurs (n := 10) (vl [(1, -1, 0), (0, 1, -1), (1, 1, -1), (1, 1, 2), (3, 3, 2), (1, 1, -3), (1, 1, 1), (2, -1, -1), (2, 3, 3), (3, -1, -1)]) {{0, 2, 3}, {0, 4, 5}, {1, 6, 7}, {1, 8, 9}} (fun i => [0, 0, 2, 1, 0, 2, 1, 2, 1, 0].getD i 0) 0 1 _ _
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem row3_joined : Occurs (rows[3]) True :=
  occurs (n := 7) (vl [(1, 0, 1), (1, 0, -1), (0, 1, 0), (1, 2, 1), (1, -1, 1), (2, -1, -2), (1, -2, -1)]) {{0, 1, 2}, {1, 3, 4}} (fun i => [0, 0, 0, 2, 1, 1, 2].getD i 0) 0 1 _ _
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem row4_joined : Occurs (rows[4]) True :=
  occurs (n := 7) (vl [(1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, -1), (0, 1, 1), (1, 0, -1), (1, 0, 1)]) {{0, 1, 2}, {0, 3, 4}, {1, 5, 6}} (fun i => [0, 0, 0, 1, 2, 2, 1].getD i 0) 0 1 _ _
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem row5_joined : Occurs (rows[5]) True :=
  occurs (n := 8) (vl [(0, 1, 0), (1, 0, 1), (1, 0, -1), (0, 0, 1), (1, 0, 0), (1, 1, -1), (1, -2, -1), (2, -1, -2)]) {{0, 1, 2}, {0, 3, 4}, {1, 5, 6}} (fun i => [0, 0, 0, 2, 1, 2, 0, 1].getD i 0) 0 1 _ _
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

/-- **All six rows occur**: without a common basis both with and without a right angle between the holes. -/
theorem all_rows_occur : ∀ R ∈ rows, Occurs R True ∧ (R.common = [] → Occurs R False) := by
  intro R hR
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨row0_joined, fun _ => row0_apart⟩, ⟨row1_joined, fun _ => row1_apart⟩, ⟨row2_joined, fun _ => row2_apart⟩,
    ⟨row3_joined, fun h => by simp at h⟩, ⟨row4_joined, fun h => by simp at h⟩, ⟨row5_joined, fun h => by simp at h⟩]

/-! ### Sections 3 and 4: the hypotheses can be met -/

def pairs {n : ℕ} (l : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i, j) ∈ l ∨ (j, i) ∈ l)
  symm := ⟨fun _ _ ⟨h, e⟩ => ⟨h.symm, e.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
instance {n : ℕ} (l : List (Fin n × Fin n)) : DecidableRel (pairs l).Adj := fun i j => inferInstanceAs (Decidable (i ≠ j ∧ ((i, j) ∈ l ∨ (j, i) ∈ l)))

/-- Search for a ray in every listed basis, no two joined. -/
def search {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List (List (Fin n)) → List (Fin n) → Bool
  | [], _ => true
  | t :: ts, ch => t.any fun v => (ch.all fun w => !decide (G.Adj v w)) && search G ts (v :: ch)

lemma search_complete {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Set (Fin n)) (hS : ∀ v ∈ S, ∀ w ∈ S, ¬G.Adj v w) :
    ∀ (ts : List (List (Fin n))) (ch : List (Fin n)), (∀ w ∈ ch, w ∈ S) → (∀ t ∈ ts, ∃ v ∈ t, v ∈ S) → search G ts ch = true := by
  intro ts
  induction ts with
  | nil => intros; rfl
  | cons t ts ih =>
    intro ch h1 h2
    obtain ⟨v, vt, vS⟩ := h2 t (by simp)
    unfold search
    rw [List.any_eq_true]
    refine ⟨v, vt, ?_⟩
    rw [Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun w hw => by simpa using hS v vS w (h1 w hw), ih _ (fun w hw => ?_) fun s hs => h2 s (by simp [hs])⟩
    rcases List.mem_cons.1 hw with rfl | hw
    exacts [vS, h1 w hw]

lemma uncolourable_of {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : List (List (Fin n))) (h : search G L [] = false) :
    GraphUncolourable G (L.map List.toFinset).toFinset := by
  intro S hS
  by_contra k; push Not at k
  rw [search_complete G S hS L [] (by simp) fun t ht => ?_] at h
  · exact absurd h (by simp)
  · obtain ⟨v, a, b⟩ := k t.toFinset (by simp only [List.mem_toFinset, List.mem_map]; exact ⟨t, ht, rfl⟩)
    exact ⟨v, List.mem_toFinset.1 a, b⟩

abbrev ChkA {n : ℕ} (l : List (Fin n × Fin n)) (L : List (List (Fin n))) (c : Fin n → Fin 3) (p h : Fin n) : Prop :=
  (∀ t ∈ L, t.toFinset.card = 3 ∧ ∀ i ∈ t, ∀ j ∈ t, i ≠ j → (pairs l).Adj i j) ∧
  (∀ u v, (pairs l).Adj u v → ∀ w, (pairs l).Adj u w → (pairs l).Adj v w → ∀ w', (pairs l).Adj u w' → (pairs l).Adj v w' → w = w') ∧
  search (pairs l) L [] = false ∧ (((L.map List.toFinset).toFinset).filter fun t => p ∈ t).card = 1 ∧
  (∀ v, (((L.map List.toFinset).toFinset).filter fun t => v ∈ t).card ≤ 2) ∧ (((L.map List.toFinset).toFinset).filter fun t => h ∈ t).card = 2 ∧
  (∀ i j, i ≠ p → i ≠ h → j ≠ p → j ≠ h → (pairs l).Adj i j → c i ≠ c j) ∧
  ∀ v, (pairs l).Adj h v → v ≠ p → ∃ t ∈ (L.map List.toFinset).toFinset, h ∈ t ∧ v ∈ t

theorem abstract_ok {n : ℕ} (l : List (Fin n × Fin n)) (L : List (List (Fin n))) (c : Fin n → Fin 3) (p h : Fin n) (k : ChkA l L c p h) :
    Family (pairs l) (L.map List.toFinset).toFinset ∧ GraphUncolourable (pairs l) (L.map List.toFinset).toFinset ∧ mult (L.map List.toFinset).toFinset p = 1 ∧
    (∀ v, mult (L.map List.toFinset).toFinset v ≤ 2) ∧ h ∈ CC (pairs l) (L.map List.toFinset).toFinset p ∧ extra (pairs l) (L.map List.toFinset).toFinset p h = 0 := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := k
  refine ⟨⟨fun t ht => ?_, fun u v w w' a b d e f => k2 u v a w b d w' e f⟩, uncolourable_of _ L k3, by rwa [mult_eqC], fun v => by rw [mult_eqC]; exact k5 v, ?_, ?_⟩
  · simp only [List.mem_toFinset, List.mem_map] at ht
    obtain ⟨t, ht, rfl⟩ := ht
    exact ⟨fun i hi j hj ij => (k1 t ht).2 i (List.mem_toFinset.1 hi) j (List.mem_toFinset.1 hj) ij, (k1 t ht).1⟩
  · simp only [CC, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨by rwa [mult_eqC], c, k7⟩
  · exact extra_zero k8

/-- **The hypotheses of sections 3 and 4 can be met together**, `p` and `h` without a common basis: 14 vertices, 9 bases.  An abstract graph; NOT
claimed to be embeddable. -/
theorem hypotheses_apart : ∃ (G : SimpleGraph (Fin 14)) (B : Finset (Finset (Fin 14))) (p h : Fin 14), (Family G B ∧ GraphUncolourable G B ∧ mult B p = 1 ∧
    (∀ v, mult B v ≤ 2) ∧ h ∈ CC G B p ∧ extra G B p h = 0) ∧ ¬Common B p h :=
  ⟨_, _, 13, 11, abstract_ok [(0, 3), (0, 4), (0, 5), (0, 6), (0, 9), (1, 5), (1, 12), (1, 13), (1, 6), (2, 3), (2, 4), (2, 8), (2, 10), (2, 12), (3, 8), (3, 6), (4, 9), (4, 10), (4, 13), (5, 10), (5, 11), (5, 12), (6, 13), (7, 8), (7, 9), (7, 11), (7, 12), (8, 11), (8, 13), (9, 12), (10, 11)]
    [[0, 3, 6], [0, 4, 9], [2, 4, 10], [1, 6, 13], [2, 3, 8], [7, 8, 11], [5, 10, 11], [7, 9, 12], [1, 5, 12]] (fun i => [1, 0, 2, 0, 0, 2, 2, 0, 1, 2, 1, 0, 1, 0].getD i 0) 13 11
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel), by unfold Common; decide +kernel⟩

/-- The same with a common basis of `p` and `h`: 14 vertices, 8 bases. -/
theorem hypotheses_common : ∃ (G : SimpleGraph (Fin 14)) (B : Finset (Finset (Fin 14))) (p h : Fin 14), (Family G B ∧ GraphUncolourable G B ∧ mult B p = 1 ∧
    (∀ v, mult B v ≤ 2) ∧ h ∈ CC G B p ∧ extra G B p h = 0) ∧ Common B p h :=
  ⟨_, _, 10, 1, abstract_ok [(0, 8), (0, 4), (0, 6), (0, 7), (1, 10), (1, 3), (1, 5), (1, 7), (2, 4), (2, 5), (2, 8), (2, 9), (2, 10), (3, 5), (3, 9), (3, 6), (4, 7), (4, 9), (4, 12), (5, 8), (5, 12), (6, 8), (6, 9), (6, 10), (7, 10), (8, 11), (9, 11), (10, 13), (11, 12), (11, 13), (12, 13)]
    [[0, 4, 7], [1, 3, 5], [1, 7, 10], [2, 4, 9], [2, 5, 8], [3, 6, 9], [11, 12, 13], [0, 6, 8]] (fun i => [0, 0, 0, 0, 2, 2, 2, 1, 1, 1, 0, 0, 1, 2].getD i 0) 10 1
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel), by unfold Common; decide +kernel⟩

/-! ### The bound on `r` is needed in the criterion -/

/-- **The criterion fails for a hole in three bases**: `x = 0` is alone and sees no label, `y = 1` has three bases missing the labels `0`, `1`, `2`; no class extends. -/
theorem criterion_needs_bound : ∃ (G : SimpleGraph (Fin 8)) (B : Finset (Finset (Fin 8))) (c : Fin 8 → Fin 3), Family G B ∧ Proper G c 0 1 ∧ mult B 0 ≤ 2 ∧
    mult B 1 = 3 ∧ (seen G c 0 1 0).card < 3 ∧ ¬Extends G B c 0 1 := by
  let l : List (Fin 8 × Fin 8) := [(1, 2), (1, 3), (2, 3), (1, 4), (1, 5), (4, 5), (1, 6), (1, 7), (6, 7)]
  let B : Finset (Finset (Fin 8)) := {{1, 2, 3}, {1, 4, 5}, {1, 6, 7}}
  let c : Fin 8 → Fin 3 := fun i => [0, 0, 1, 2, 0, 2, 0, 1].getD i 0
  have q1 : ∀ t ∈ B, t.card = 3 ∧ ∀ i ∈ t, ∀ j ∈ t, i ≠ j → (pairs l).Adj i j := by decide +kernel
  have q2 : ∀ u v, (pairs l).Adj u v → ∀ w, (pairs l).Adj u w → (pairs l).Adj v w → ∀ w', (pairs l).Adj u w' → (pairs l).Adj v w' → w = w' := by decide +kernel
  have q3 : ∀ i, ∃ v, (v ≠ 0 ∧ v ≠ 1 ∧ c v = i) ∧ (pairs l).Adj 1 v := by decide +kernel
  have q4 : ∀ i, ∃ t ∈ B, 0 ∉ t ∧ failsC c 0 1 t i := by decide +kernel
  have q5 : ∀ v, ¬(pairs l).Adj 0 v := by decide +kernel
  refine ⟨pairs l, B, c, ⟨fun t ht => ⟨fun i hi j hj ij => (q1 t ht).2 i hi j hj ij, (q1 t ht).1⟩, fun u v w w' a b d e f => q2 u v a w b d w' e f⟩, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Proper; decide +kernel
  · rw [mult_eqC]; decide +kernel
  · rw [mult_eqC]; decide +kernel
  · rw [lt_three]; exact ⟨0, by simp only [seen, Finset.mem_filter, not_and, not_exists]; exact fun _ v _ => q5 v⟩
  · rintro ⟨i, A, hA, h1, h2⟩
    by_cases k : (1 : Fin 8) ∈ A
    · obtain ⟨v, a, b⟩ := q3 i
      exact h1 1 (Or.inr k) v (Or.inl a) b
    · obtain ⟨t, ht, t0, f⟩ := q4 i
      obtain ⟨v, ⟨vt, hv | hv⟩, -⟩ := h2 t ht
      · exact f v vt hv
      · rcases hA hv with rfl | rfl
        exacts [t0 vt, k hv]

end TwoOmitted
