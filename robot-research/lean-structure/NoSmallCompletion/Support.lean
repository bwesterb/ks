import NoSmallCompletion.PairsR
import NoSmallCompletion.PairsS
import NoSmallCompletion.Conf

/-! # The old neighbours of outside rays (056ao4, section 1)

Only what can happen is bounded: which old rays can be orthogonal to an outside ray, and which pairs of outside rays with two old neighbours each can be orthogonal. -/

open scoped InnerProductSpace
open TriangleRules NineTriples

namespace NoSmallCompletion

set_option maxRecDepth 100000

def pairsT (κ : Bool) (t : ℕ) : Prop := ∀ a ∈ npl, ∀ b ∈ npl,
  (decide (|gg t a.1 b.1| + |gg t a.2 b.2| + |gg t a.1 b.2| + |gg t a.2 b.1| + 2 < |gg t a.1 b.1 * gg t a.2 b.2 - gg t a.1 b.2 * gg t a.2 b.1|) ||
    listed κ a.1 a.2 b.1 b.2) = true

lemma pairs_all {κ : Bool} {t : ℕ} (h0 : pairsC κ t 0) (h1 : pairsC κ t 1) (h2 : pairsC κ t 2) (h3 : pairsC κ t 3) : pairsT κ t := by
  intro a ha b hb
  have e : npl = (npl.drop (46 * 0)).take 46 ++ ((npl.drop (46 * 1)).take 46 ++ ((npl.drop (46 * 2)).take 46 ++ (npl.drop (46 * 3)).take 46)) := by decide +kernel
  rw [e, List.mem_append, List.mem_append, List.mem_append] at ha
  rcases ha with ha | ha | ha | ha
  exacts [List.all_eq_true.1 (List.all_eq_true.1 h0 a ha) b hb, List.all_eq_true.1 (List.all_eq_true.1 h1 a ha) b hb,
    List.all_eq_true.1 (List.all_eq_true.1 h2 a ha) b hb, List.all_eq_true.1 (List.all_eq_true.1 h3 a ha) b hb]

theorem pairsR : pairsT true tableR := pairs_all pairsR0 pairsR1 pairsR2 pairsR3
theorem pairsS : pairsT false tableS := pairs_all pairsS0 pairsS1 pairsS2 pairsS3

/-! ### Rounding -/

lemma round2 {X Y x y : ℝ} (h1 : |X - x| < 1) (h2 : |Y - y| < 1) : |X * Y - x * y| < |x| + |y| + 1 := by
  have e : X * Y - x * y = (X - x) * (Y - y) + x * (Y - y) + y * (X - x) := by ring
  have a : |(X - x) * (Y - y)| < 1 := by rw [abs_mul]; nlinarith [abs_nonneg (X - x), abs_nonneg (Y - y)]
  have b : |x * (Y - y)| ≤ |x| := by rw [abs_mul]; nlinarith [abs_nonneg x]
  have c : |y * (X - x)| ≤ |y| := by rw [abs_mul]; nlinarith [abs_nonneg y]
  rw [e]
  have := abs_add_le ((X - x) * (Y - y) + x * (Y - y)) (y * (X - x))
  have := abs_add_le ((X - x) * (Y - y)) (x * (Y - y))
  linarith

lemma round3 {X Y Z x y z : ℝ} (h1 : |X - x| < 1) (h2 : |Y - y| < 1) (h3 : |Z - z| < 1) :
    |X * Y * Z - x * y * z| ≤ (|x| + 1) * (|y| + 1) * (|z| + 1) - |x| * |y| * |z| := by
  have a := round2 h1 h2
  have e : X * Y * Z - x * y * z = (X * Y - x * y) * (Z - z) + (X * Y - x * y) * z + x * y * (Z - z) := by ring
  have b : |(X * Y - x * y) * (Z - z)| ≤ |x| + |y| + 1 := by rw [abs_mul]; nlinarith [abs_nonneg (X * Y - x * y), abs_nonneg (Z - z)]
  have c : |(X * Y - x * y) * z| ≤ (|x| + |y| + 1) * |z| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right a.le (abs_nonneg z)
  have d : |x * y * (Z - z)| ≤ |x| * |y| := by rw [abs_mul, abs_mul]; exact mul_le_of_le_one_right (by positivity) h3.le
  rw [e]
  have := abs_add_le ((X * Y - x * y) * (Z - z) + (X * Y - x * y) * z) (x * y * (Z - z))
  have := abs_add_le ((X * Y - x * y) * (Z - z)) ((X * Y - x * y) * z)
  linarith

/-! ### Vectors -/

/-- Three vectors orthogonal to a nonzero one, two of them orthogonal: Gram's determinant is 0. -/
lemma coplanar {w p q b : E} (w0 : w ≠ 0) (h1 : ⟪w, p⟫_ℝ = 0) (h2 : ⟪w, q⟫_ℝ = 0) (h3 : ⟪w, b⟫_ℝ = 0) (pq : ⟪p, q⟫_ℝ = 0) :
    ⟪b, b⟫_ℝ * ⟪p, p⟫_ℝ * ⟪q, q⟫_ℝ - ⟪b, p⟫_ℝ * ⟪b, p⟫_ℝ * ⟪q, q⟫_ℝ - ⟪b, q⟫_ℝ * ⟪b, q⟫_ℝ * ⟪p, p⟫_ℝ = 0 := by
  rw [ip_coord] at h1 h2 h3 pq
  set D := p 0 * (q 1 * b 2 - q 2 * b 1) - p 1 * (q 0 * b 2 - q 2 * b 0) + p 2 * (q 0 * b 1 - q 1 * b 0) with hD
  have D0 : D = 0 := by
    by_contra n
    refine w0 (ext3 ?_ ?_ ?_) <;> refine mul_left_cancel₀ n ?_
    · change D * w 0 = D * 0; rw [hD]
      linear_combination (q 1 * b 2 - q 2 * b 1) * h1 + (p 2 * b 1 - p 1 * b 2) * h2 + (p 1 * q 2 - p 2 * q 1) * h3
    · change D * w 1 = D * 0; rw [hD]
      linear_combination (q 2 * b 0 - q 0 * b 2) * h1 + (p 0 * b 2 - p 2 * b 0) * h2 + (p 2 * q 0 - p 0 * q 2) * h3
    · change D * w 2 = D * 0; rw [hD]
      linear_combination (q 0 * b 1 - q 1 * b 0) * h1 + (p 1 * b 0 - p 0 * b 1) * h2 + (p 0 * q 1 - p 1 * q 0) * h3
  have k : ⟪b, b⟫_ℝ * ⟪p, p⟫_ℝ * ⟪q, q⟫_ℝ - ⟪b, p⟫_ℝ * ⟪b, p⟫_ℝ * ⟪q, q⟫_ℝ - ⟪b, q⟫_ℝ * ⟪b, q⟫_ℝ * ⟪p, p⟫_ℝ =
      D ^ 2 + (p 0 * q 0 + p 1 * q 1 + p 2 * q 2) * ((p 0 * q 0 + p 1 * q 1 + p 2 * q 2) * ⟪b, b⟫_ℝ - 2 * ⟪b, p⟫_ℝ * ⟪b, q⟫_ℝ) := by
    simp only [ip_coord]; rw [hD]; ring
  rw [k, D0, pq]; ring

lemma cr_ne {p q : E} (p0 : p ≠ 0) (h : ∀ r : ℝ, q ≠ r • p) : cr p q ≠ 0 := by
  intro e
  have c : ∀ i, cr p q i = 0 := fun i => by rw [e]; rfl
  have c0 : p 1 * q 2 - p 2 * q 1 = 0 := by simpa [cr] using c 0
  have c1 : p 2 * q 0 - p 0 * q 2 = 0 := by simpa [cr] using c 1
  have c2 : p 0 * q 1 - p 1 * q 0 = 0 := by simpa [cr] using c 2
  have pp : ⟪p, p⟫_ℝ ≠ 0 := (real_inner_self_pos.2 p0).ne'
  refine h (⟪p, q⟫_ℝ / ⟪p, p⟫_ℝ) ?_
  have k : ∀ i, ⟪p, p⟫_ℝ * q i = ⟪p, q⟫_ℝ * p i := by
    intro i
    simp only [ip_coord]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · linear_combination p 2 * c1 - p 1 * c2
    · linear_combination p 0 * c2 - p 2 * c0
    · linear_combination p 1 * c0 - p 0 * c1
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff pp, mul_comm]; exact k i

/-- Two orthogonal vectors, each orthogonal to two vectors on different lines. -/
lemma normals {u v p q r s : E} (u0 : u ≠ 0) (v0 : v ≠ 0) (uv : ⟪u, v⟫_ℝ = 0) (p0 : p ≠ 0) (r0 : r ≠ 0) (pq : ∀ t : ℝ, q ≠ t • p) (rs : ∀ t : ℝ, s ≠ t • r)
    (h1 : ⟪u, p⟫_ℝ = 0) (h2 : ⟪u, q⟫_ℝ = 0) (h3 : ⟪v, r⟫_ℝ = 0) (h4 : ⟪v, s⟫_ℝ = 0) :
    ⟪p, r⟫_ℝ * ⟪q, s⟫_ℝ - ⟪p, s⟫_ℝ * ⟪q, r⟫_ℝ = 0 := by
  have a := par_cr (ip_zero_comm h1) (ip_zero_comm h2) u0 (cr_ne p0 pq)
  have b := par_cr (ip_zero_comm h3) (ip_zero_comm h4) v0 (cr_ne r0 rs)
  have := (a.orth b).1 uv
  rw [ip_coord] at this
  simp only [ip_coord]
  rw [← this]; simp [cr]; ring

/-! ### The table of section 1 for a placement -/

/-- What is needed about a placement `x`. -/
structure Table (x : Fin 26 → E) (κ : Bool) : Prop where
  third : ∀ e b w, w ≠ 0 → ⟪w, x (ae e)⟫_ℝ = 0 → ⟪w, x (be e)⟫_ℝ = 0 → ⟪w, x b⟫_ℝ = 0 → b = ae e ∨ b = be e ∨ (e = 3 ∧ b = 21)
  pairs : ∀ u v p q r s, u ≠ 0 → v ≠ 0 → ⟪u, v⟫_ℝ = 0 → ⟪u, x p⟫_ℝ = 0 → ⟪u, x q⟫_ℝ = 0 → p ≠ q → ⟪v, x r⟫_ℝ = 0 → ⟪v, x s⟫_ℝ = 0 → r ≠ s →
    (∃ k, G26.Adj k p ∧ G26.Adj k q) ∨ (∃ k, G26.Adj k r ∧ G26.Adj k s) ∨
      ∃ i, kind i = κ ∧ (∃ k, bA i k = p) ∧ (∃ k, bA i k = q) ∧ (∃ k, bB i k = r) ∧ ∃ k, bB i k = s

theorem table_of {C : Case} {v : ℝ} (hC : C.Good) (h : C.IsRoot v) {t : ℕ} {κ : Bool} (ct : close C t) (h3 : ∀ e b, thirdT t e b = true) (h4 : pairsT κ t) :
    Table (C.ray v) κ := by
  have ex := Case.exact hC h
  have d0 : (0 : ℝ) < C.d := by exact_mod_cast hC.1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 ^ 20 * C.d := ⟨_, rfl⟩
  have K0 : K ≠ 0 := by rw [hK]; positivity
  have rd : ∀ i j, |K * ⟪C.ray v i, C.ray v j⟫_ℝ - (gg t i j : ℝ)| < 1 := by
    intro i j
    have k := Bool.and_eq_true_iff.1 (List.all_eq_true.1 (List.all_eq_true.1 ct i (List.mem_finRange i)) j (List.mem_finRange j))
    have a := Quint.val_pos h.lower h.upper k.1
    have b := Quint.val_pos h.lower h.upper k.2
    rw [Quint.val_add, Quint.val_scale, Case.ip_spec hC h] at a b
    simp only [Quint.val] at a b
    push_cast at a b
    rw [abs_lt, hK]; constructor <;> linarith
  constructor
  · intro e b w w0 h1 h2 hb
    have k := h3 e b
    simp only [thirdT, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at k
    rcases k with ((k | k) | k) | k
    · exact Or.inl k
    · exact Or.inr (Or.inl k)
    · exact Or.inr (Or.inr k)
    exfalso
    have z := coplanar w0 h1 h2 hb ((ex.orth _ _).2 (Conf.edge_adj e))
    have r1 := round3 (rd b b) (rd (ae e) (ae e)) (rd (be e) (be e))
    have r2 := round3 (rd b (ae e)) (rd b (ae e)) (rd (be e) (be e))
    have r3 := round3 (rd b (be e)) (rd b (be e)) (rd (ae e) (ae e))
    have k' := (Int.cast_lt (R := ℝ)).2 k
    simp only [er3] at k'
    push_cast at k'
    generalize (gg t b b : ℝ) = g1 at *; generalize (gg t (ae e) (ae e) : ℝ) = g2 at *; generalize (gg t (be e) (be e) : ℝ) = g3 at *
    generalize (gg t b (ae e) : ℝ) = g4 at *; generalize (gg t b (be e) : ℝ) = g5 at *
    have z' : K * ⟪C.ray v b, C.ray v b⟫_ℝ * (K * ⟪C.ray v (ae e), C.ray v (ae e)⟫_ℝ) * (K * ⟪C.ray v (be e), C.ray v (be e)⟫_ℝ) -
        K * ⟪C.ray v b, C.ray v (ae e)⟫_ℝ * (K * ⟪C.ray v b, C.ray v (ae e)⟫_ℝ) * (K * ⟪C.ray v (be e), C.ray v (be e)⟫_ℝ) -
        K * ⟪C.ray v b, C.ray v (be e)⟫_ℝ * (K * ⟪C.ray v b, C.ray v (be e)⟫_ℝ) * (K * ⟪C.ray v (ae e), C.ray v (ae e)⟫_ℝ) = 0 := by
      linear_combination K ^ 3 * z
    rw [abs_le] at r1 r2 r3
    rcases lt_abs.1 k' with k' | k' <;> linarith [r1.1, r1.2, r2.1, r2.2, r3.1, r3.2]
  · -- first for pairs of the list
    have core : ∀ u v' p q r s, u ≠ 0 → v' ≠ 0 → ⟪u, v'⟫_ℝ = 0 → ⟪u, C.ray v p⟫_ℝ = 0 → ⟪u, C.ray v q⟫_ℝ = 0 → p < q → ⟪v', C.ray v r⟫_ℝ = 0 → ⟪v', C.ray v s⟫_ℝ = 0 →
        r < s → (∃ k, G26.Adj k p ∧ G26.Adj k q) ∨ (∃ k, G26.Adj k r ∧ G26.Adj k s) ∨
        ∃ i, kind i = κ ∧ (∃ k, bA i k = p) ∧ (∃ k, bA i k = q) ∧ (∃ k, bB i k = r) ∧ ∃ k, bB i k = s := by
      intro u v' p q r s u0 v0 uv h1 h2 pq h5 h6 rs
      rcases npl_spec p q pq with k | m1
      · exact Or.inl k
      rcases npl_spec r s rs with k | m2
      · exact Or.inr (Or.inl k)
      refine Or.inr (Or.inr ?_)
      have k := h4 (p, q) (by simpa using m1) (r, s) (by simpa using m2)
      rw [Bool.or_eq_true, decide_eq_true_eq] at k
      rcases k with k | k
      · exfalso
        have z := normals u0 v0 uv (ex.ne_zero p) (ex.ne_zero r) (ex.not_parallel p q pq.ne) (ex.not_parallel r s rs.ne) h1 h2 h5 h6
        have r1 := round2 (rd p r) (rd q s); have r2 := round2 (rd p s) (rd q r)
        have k' := (Int.cast_lt (R := ℝ)).2 k
        push_cast at k'
        have z' : K * ⟪C.ray v p, C.ray v r⟫_ℝ * (K * ⟪C.ray v q, C.ray v s⟫_ℝ) - K * ⟪C.ray v p, C.ray v s⟫_ℝ * (K * ⟪C.ray v q, C.ray v r⟫_ℝ) = 0 := by
          linear_combination K ^ 2 * z
        rw [abs_lt] at r1 r2
        rcases lt_abs.1 k' with k' | k' <;> linarith [r1.1, r1.2, r2.1, r2.2]
      · obtain ⟨i, -, k⟩ := List.any_eq_true.1 k
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at k
        have f : ∀ {g : Fin 3 → Fin 26} {a : Fin 26}, (g 0 = a ∨ g 1 = a) ∨ g 2 = a → ∃ k, g k = a := by
          rintro g a ((h | h) | h); exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
        exact ⟨i, k.1, f k.2.1, f k.2.2.1, f k.2.2.2.1, f k.2.2.2.2⟩
    intro u v' p q r s u0 v0 uv h1 h2 pq h5 h6 rs
    have sw : ∀ {p q : Fin 26}, (∃ k, G26.Adj k p ∧ G26.Adj k q) → ∃ k, G26.Adj k q ∧ G26.Adj k p := fun ⟨k, a, b⟩ => ⟨k, b, a⟩
    rcases lt_or_gt_of_ne pq with a | a <;> rcases lt_or_gt_of_ne rs with b | b
    · exact core u v' p q r s u0 v0 uv h1 h2 a h5 h6 b
    · rcases core u v' p q s r u0 v0 uv h1 h2 a h6 h5 b with k | k | ⟨i, k, k1, k2, k3, k4⟩
      exacts [Or.inl k, Or.inr (Or.inl (sw k)), Or.inr (Or.inr ⟨i, k, k1, k2, k4, k3⟩)]
    · rcases core u v' q p r s u0 v0 uv h2 h1 a h5 h6 b with k | k | ⟨i, k, k1, k2, k3, k4⟩
      exacts [Or.inl (sw k), Or.inr (Or.inl k), Or.inr (Or.inr ⟨i, k, k2, k1, k3, k4⟩)]
    · rcases core u v' q p s r u0 v0 uv h2 h1 a h6 h5 b with k | k | ⟨i, k, k1, k2, k3, k4⟩
      exacts [Or.inl (sw k), Or.inr (Or.inl (sw k)), Or.inr (Or.inr ⟨i, k, k2, k1, k4, k3⟩)]

lemma Table.congr {x y : Fin 26 → E} {κ : Bool} (T : Table x κ) (h : NineTriples.Congruent y x) : Table y κ := by
  obtain ⟨g, hg⟩ := h
  have o : ∀ {w : E} {a}, ⟪w, y a⟫_ℝ = 0 → ⟪g w, x a⟫_ℝ = 0 := fun {w a} h =>
    (NineTriples.Par.orth (u := g w) (u' := g w) ⟨1, one_ne_zero, (one_smul _ _).symm⟩ (hg a)).2 (by rw [g.inner_map_map]; exact h)
  have nz : ∀ {w : E}, w ≠ 0 → g w ≠ 0 := fun h e => h (by simpa using e)
  exact ⟨fun e b w w0 h1 h2 h3 => T.third e b (g w) (nz w0) (o h1) (o h2) (o h3),
    fun u v p q r s u0 v0 uv h1 h2 pq h3 h4 rs => T.pairs (g u) (g v) p q r s (nz u0) (nz v0) (by rw [g.inner_map_map]; exact uv) (o h1) (o h2) pq (o h3) (o h4) rs⟩

/-- **Both placements**, hence every placement of the graph, have the table. -/
theorem table {y : Fin 26 → E} (hy : IsEmbedding G26 y) : ∃ κ, Table y κ := by
  obtain ⟨v, hv⟩ := rootR
  obtain ⟨w, hw⟩ := rootS
  have ex := Case.exact goodR hv; have es := Case.exact goodS hw
  have dif : ¬NineTriples.Congruent (caseR.ray v) (caseS.ray w) := fun h => by
    have c := h.cosSq X 12
    have a := (cos_XD.1 v hv).2; have b := (cos_XD.2 w hw).1
    rw [c] at a; norm_num at a b; linarith
  rcases at_most_two ex.isEmbedding es.isEmbedding hy dif with h | h
  · exact ⟨true, (table_of goodR hv closeR thirdR pairsR).congr h⟩
  · exact ⟨false, (table_of goodS hw closeS thirdS pairsS).congr h⟩

end NoSmallCompletion
