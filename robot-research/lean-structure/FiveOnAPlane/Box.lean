import FiveOnAPlane.Statement

/-! # Existence of vectors with given right angles from a rational approximation (math-model 053d, "Exact existence")

`N` vectors are given approximately, in units of `10⁻¹²`, with a table of right angles.  The equations "length 1", "right
angle" for every entry of the table, and "coordinates 1, 2, 5 are 0" (which fixes the frame) are `3 N` equations for `3 N`
coordinates.  With an approximate inverse `M` of the matrix of derivatives, in units of `10⁻⁴`, the coordinates are written
as `x = z + M t`, and `t ↦ t - F(z + M t)` is a contraction of a small box.  (The text has the exact inverse and the
contraction in the coordinates themselves.)  All finite conditions are one test `boxOk`, evaluated by the kernel. -/

open scoped InnerProductSpace
open TriangleRules FifteenActive SeventeenActive ThreeOnAPlane

namespace FiveOnAPlane

/-- An equation: a right angle or the length 1 (`dot i i`), or a coordinate that is 0. -/
inductive Eqn
  | dot (i j : ℕ)
  | zer (u : ℕ)
  deriving DecidableEq

/-- The equations of a table: right angles and lengths for `i ≤ j`, and three coordinates that are 0. -/
def eqns (rows : List ℕ) (N : ℕ) : List Eqn :=
  [.zer 1, .zer 2, .zer 5] ++ (List.range N).flatMap fun i =>
    ((List.range N).filter fun j => Nat.beq i j || (Nat.blt i j && bit rows i j)).map fun j => .dot i j

/-- Entry of a list of lists. -/
def ent (L : List (List ℤ)) (i j : ℕ) : ℤ := (L.getD i []).getD j 0

/-- A matrix from one number for each row: digits in base `2²⁴`, each moved by `2²⁰`. -/
def unpack (n : ℕ) (L : List ℕ) : List (List ℤ) :=
  L.map fun r => (List.range n).map fun c => Int.subNatNat (Nat.mod (Nat.shiftRight r (24 * c)) 16777216) 1048576

/-- The derivative of an equation: coefficients (in units of `10⁻¹²`) and coordinates. -/
def Eqn.terms (Z : List (List ℤ)) : Eqn → List (ℤ × ℕ)
  | .dot i j => [(ent Z j 0, 3 * i), (ent Z j 1, 3 * i + 1), (ent Z j 2, 3 * i + 2), (ent Z i 0, 3 * j),
      (ent Z i 1, 3 * j + 1), (ent Z i 2, 3 * j + 2)]
  | .zer u => [(1000000000000, u)]

/-- The left side of an equation. -/
noncomputable def Eqn.F (x : ℕ → ℝ) : Eqn → ℝ
  | .dot i j => x (3 * i) * x (3 * j) + x (3 * i + 1) * x (3 * j + 1) + x (3 * i + 2) * x (3 * j + 2) - if i = j then 1 else 0
  | .zer u => x u

/-- The left side at the given point, in units of `10⁻²⁴`, is at most `5·10⁻¹²`. -/
def Eqn.start (Z : List (List ℤ)) : Eqn → Bool
  | .dot i j => (ent Z i 0 * ent Z j 0 + ent Z i 1 * ent Z j 1 + ent Z i 2 * ent Z j 2 -
      bif Nat.beq i j then 1000000000000000000000000 else 0).natAbs.ble 5000000000000
  | .zer u => (ent Z (u / 3) (u % 3)).natAbs.beq 0

/-- `Σ a_u M_u - (unit vector k)` as a list. -/
def comb (M : List (List ℤ)) (n k : ℕ) : List (ℤ × ℕ) → List ℤ
  | [] => (List.range n).map fun c => bif Nat.beq c k then -10000000000000000 else 0
  | t :: T => List.zipWith (fun m s => t.1 * m + s) (M.getD t.2 []) (comb M n k T)

/-- The sum of the absolute values. -/
def absSum : List ℤ → ℕ
  | [] => 0
  | a :: L => a.natAbs + absSum L

/-- **All finite conditions.** -/
def boxOk (rows : List ℕ) (N : ℕ) (Z M : List (List ℤ)) : Bool :=
  (eqns rows N).length.beq (3 * N) && M.length.beq (3 * N) && (M.all fun r => r.length.beq (3 * N)) &&
  (M.all fun r => (absSum r).ble 2000000) &&
  ((List.range (3 * N)).all fun k => ((eqns rows N).getD k (.zer 0)).start Z &&
    (absSum (comb M (3 * N) k (((eqns rows N).getD k (.zer 0)).terms Z))).ble 2500000000000000) &&
  (Z.all fun r => r.all fun a => a.natAbs.ble 1000000000000) &&
  (List.range N).all fun i => (List.range N).all fun j => bif bit rows i j then bit rows j i && !Nat.beq i j else
    Nat.beq i j || Nat.ble 100000000000000000 (ent Z i 0 * ent Z j 0 + ent Z i 1 * ent Z j 1 + ent Z i 2 * ent Z j 2).natAbs

/-! ### Lists -/

theorem getD_zipWith {f : ℤ → ℤ → ℤ} {A B : List ℤ} {n c : ℕ} (hA : A.length = n) (hB : B.length = n) (hc : c < n) :
    (List.zipWith f A B).getD c 0 = f (A.getD c 0) (B.getD c 0) := by
  rw [List.getD_eq_getElem _ _ (by simp [hA, hB, hc]), List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
    List.getElem_zipWith]

theorem comb_spec {M : List (List ℤ)} {n k : ℕ} (hM : ∀ u < n, (M.getD u []).length = n) : ∀ T : List (ℤ × ℕ),
    (∀ t ∈ T, t.2 < n) → (comb M n k T).length = n ∧ ∀ c < n, (comb M n k T).getD c 0 =
      (T.map fun t => t.1 * ent M t.2 c).sum - if c = k then 10000000000000000 else 0 := by
  intro T
  induction T with
  | nil =>
    intro _
    refine ⟨by simp [comb], fun c hc => ?_⟩
    rw [comb, List.getD_eq_getElem _ _ (by simpa using hc)]
    simp only [List.getElem_map, List.getElem_range, List.map_nil, List.sum_nil]
    by_cases h : c = k
    · subst h; simp
    · have : Nat.beq c k = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h
      simp [this, h]
  | cons t T ih =>
    intro hT
    obtain ⟨h1, h2⟩ := ih fun t ht => hT t (List.mem_cons_of_mem _ ht)
    have ht := hM t.2 (hT t List.mem_cons_self)
    refine ⟨by rw [comb, List.length_zipWith, ht, h1, min_self], fun c hc => ?_⟩
    rw [comb, getD_zipWith ht h1 hc, h2 c hc, List.map_cons, List.sum_cons, ent]
    ring

theorem absSum_eq : ∀ L : List ℤ, ((absSum L : ℕ) : ℝ) = ∑ c : Fin L.length, |((L.getD c 0 : ℤ) : ℝ)| := by
  intro L
  induction L with
  | nil => simp [absSum]
  | cons a L ih =>
    simp only [absSum, List.length_cons]
    rw [Fin.sum_univ_succ, Nat.cast_add, ih, Nat.cast_natAbs]
    simp

theorem absSum_n {L : List ℤ} {n : ℕ} (h : L.length = n) : ((absSum L : ℕ) : ℝ) = ∑ c : Fin n, |((L.getD c 0 : ℤ) : ℝ)| := by
  subst h; exact absSum_eq L

/-! ### The contraction -/

/-- The coordinates of the given point. -/
noncomputable def pt (Z : List (List ℤ)) (u : ℕ) : ℝ := (ent Z (u / 3) (u % 3) : ℝ) / 1000000000000

/-- The move `M t`. -/
noncomputable def mv (M : List (List ℤ)) {n : ℕ} (t : Fin n → ℝ) (u : ℕ) : ℝ := ∑ c : Fin n, (ent M u c : ℝ) / 10000 * t c

/-- The derivative in the direction `d`. -/
noncomputable def lin (Z : List (List ℤ)) (e : Eqn) (d : ℕ → ℝ) : ℝ :=
  ((e.terms Z).map fun t => (t.1 : ℝ) / 1000000000000 * d t.2).sum

theorem pt_3 (Z : List (List ℤ)) (i l : ℕ) (hl : l < 3) : pt Z (3 * i + l) = (ent Z i l : ℝ) / 1000000000000 := by
  rw [pt, show (3 * i + l) / 3 = i by omega, show (3 * i + l) % 3 = l by omega]

theorem quad_bound (Z : List (List ℤ)) (e : Eqn) {a b : ℕ → ℝ} {r d : ℝ} (ha : ∀ u, |a u| ≤ r) (hb : ∀ u, |b u| ≤ r)
    (hd : ∀ u, |a u - b u| ≤ d) :
    |e.F (fun u => pt Z u + a u) - e.F (fun u => pt Z u + b u) - lin Z e fun u => a u - b u| ≤ 6 * r * d := by
  have r0 : 0 ≤ r := (abs_nonneg _).trans (ha 0)
  have d0 : 0 ≤ d := (abs_nonneg _).trans (hd 0)
  cases e with
  | zer u =>
    have : (Eqn.zer u).F (fun u => pt Z u + a u) - (Eqn.zer u).F (fun u => pt Z u + b u) -
        lin Z (.zer u) (fun u => a u - b u) = 0 := by
      simp [Eqn.F, lin, Eqn.terms]
    rw [this, abs_zero]; positivity
  | dot i j =>
    have p : ∀ u v, |a u * (a v - b v)| ≤ r * d := fun u v => by
      rw [abs_mul]; exact mul_le_mul (ha u) (hd v) (abs_nonneg _) r0
    have q : ∀ u v, |(a u - b u) * b v| ≤ r * d := fun u v => by
      rw [abs_mul, mul_comm r]; exact mul_le_mul (hd u) (hb v) (abs_nonneg _) d0
    have e : (Eqn.dot i j).F (fun u => pt Z u + a u) - (Eqn.dot i j).F (fun u => pt Z u + b u) -
        lin Z (.dot i j) (fun u => a u - b u) =
        (a (3 * i) * (a (3 * j) - b (3 * j)) + (a (3 * i) - b (3 * i)) * b (3 * j)) +
        (a (3 * i + 1) * (a (3 * j + 1) - b (3 * j + 1)) + (a (3 * i + 1) - b (3 * i + 1)) * b (3 * j + 1)) +
        (a (3 * i + 2) * (a (3 * j + 2) - b (3 * j + 2)) + (a (3 * i + 2) - b (3 * i + 2)) * b (3 * j + 2)) := by
      simp only [Eqn.F, lin, Eqn.terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [← pt_3 Z j 0 (by norm_num), ← pt_3 Z j 1 (by norm_num), ← pt_3 Z j 2 (by norm_num), ← pt_3 Z i 0 (by norm_num),
        ← pt_3 Z i 1 (by norm_num), ← pt_3 Z i 2 (by norm_num), add_zero, add_zero]
      ring
    rw [e]
    have := p (3 * i) (3 * j); have := q (3 * i) (3 * j)
    have := p (3 * i + 1) (3 * j + 1); have := q (3 * i + 1) (3 * j + 1)
    have := p (3 * i + 2) (3 * j + 2); have := q (3 * i + 2) (3 * j + 2)
    simp only [abs_le] at *
    constructor <;> linarith

theorem terms_lt {rows : List ℕ} {N : ℕ} (hN : 2 ≤ N) (Z : List (List ℤ)) {e : Eqn} (he : e ∈ eqns rows N) :
    ∀ t ∈ e.terms Z, t.2 < 3 * N := by
  rw [eqns, List.mem_append] at he
  rcases he with he | he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp [Eqn.terms] <;> omega
  · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at he
    obtain ⟨i, hi, j, ⟨hj, -⟩, rfl⟩ := he
    simp only [Eqn.terms, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only <;> omega

/-- **Existence.** -/
theorem box_exists {rows : List ℕ} {N : ℕ} {Z M : List (List ℤ)} (hN : 2 ≤ N) (h : boxOk rows N Z M = true) :
    ∃ x : ℕ → ℝ, (∀ u, |x u - pt Z u| ≤ 1 / 500000000) ∧ ∀ e ∈ eqns rows N, e.F x = 0 := by
  simp only [boxOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hE, hM⟩, hMl⟩, hMs⟩, hk⟩, -⟩, -⟩ := h
  generalize hn : 3 * N = n at *
  have rowM : ∀ u < n, M.getD u [] ∈ M := fun u hu => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hMl' : ∀ u < n, (M.getD u []).length = n := fun u hu => hMl _ (rowM u hu)
  let e : Fin n → Eqn := fun k => (eqns rows N).getD k (.zer 0)
  have he : ∀ k, e k ∈ eqns rows N := fun k => by
    simp only [e]; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  -- the size of a move
  have mv_le : ∀ (t : Fin n → ℝ) (d : ℝ), (∀ c, |t c| ≤ d) → ∀ u, |mv M t u| ≤ 200 * d := by
    intro t d ht u
    by_cases h0 : n = 0
    · omega
    have d0 : 0 ≤ d := (abs_nonneg _).trans (ht ⟨0, by omega⟩)
    by_cases hu : u < n
    · have h1 := hMs _ (rowM u hu)
      have h2 : ((absSum (M.getD u []) : ℕ) : ℝ) ≤ 2000000 := by exact_mod_cast h1
      rw [absSum_n (hMl' u hu)] at h2
      calc |mv M t u| ≤ ∑ c : Fin n, |(ent M u c : ℝ) / 10000 * t c| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ c : Fin n, |((M.getD u []).getD c 0 : ℝ)| * (d / 10000) := Finset.sum_le_sum fun c _ => by
            rw [abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < 10000 by norm_num), ent]
            have := mul_le_mul_of_nonneg_left (ht c) (div_nonneg (abs_nonneg ((M.getD u []).getD c 0 : ℝ))
              (show (0 : ℝ) ≤ 10000 by norm_num))
            calc _ ≤ _ := this
              _ = _ := by ring
        _ = (∑ c : Fin n, |((M.getD u []).getD c 0 : ℝ)|) * (d / 10000) := by rw [Finset.sum_mul]
        _ ≤ 2000000 * (d / 10000) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = 200 * d := by ring
    · have : mv M t u = 0 := by
        have h0 : M.getD u [] = [] := List.getD_eq_default _ _ (by omega)
        simp only [mv, ent, h0]; simp
      rw [this, abs_zero]; positivity
  have mv_sub : ∀ (t t' : Fin n → ℝ) u, mv M t u - mv M t' u = mv M (fun c => t c - t' c) u := fun t t' u => by
    simp only [mv]; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun c _ => by ring
  -- the derivative of the composed map is close to 1
  have near : ∀ (k : Fin n) (t : Fin n → ℝ) (d : ℝ), (∀ c, |t c| ≤ d) → |t k - lin Z (e k) (mv M t)| ≤ 1 / 4 * d := by
    intro k t d ht
    have d0 : 0 ≤ d := (abs_nonneg _).trans (ht k)
    obtain ⟨c1, c2⟩ := comb_spec (k := (k : ℕ)) hMl' ((e k).terms Z) (by rw [← hn]; exact terms_lt hN Z (he k))
    have h1 := (hk k k.2).2
    have h2 : ((absSum (comb M n k ((e k).terms Z)) : ℕ) : ℝ) ≤ 2500000000000000 := by exact_mod_cast h1
    rw [absSum_n c1] at h2
    have sw : ∀ T : List (ℤ × ℕ), (T.map fun s => (s.1 : ℝ) / 1000000000000 * mv M t s.2).sum =
        ∑ c : Fin n, (((T.map fun s => s.1 * ent M s.2 c).sum : ℤ) : ℝ) / 10000000000000000 * t c := by
      intro T
      induction T with
      | nil => simp
      | cons s T ih =>
        rw [List.map_cons, List.sum_cons, ih]
        simp only [mv, List.map_cons, List.sum_cons]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => by push_cast; ring
    have eq : t k - lin Z (e k) (mv M t) =
        -∑ c : Fin n, ((comb M n k ((e k).terms Z)).getD c 0 : ℝ) / 10000000000000000 * t c := by
      rw [lin, sw]
      have : t k = ∑ c : Fin n, (if (c : ℕ) = k then (1 : ℝ) else 0) * t c := by
        simp [← Fin.ext_iff]
      conv_lhs => rw [this]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [c2 c c.2]
      split_ifs <;> push_cast <;> ring
    rw [eq, abs_neg]
    calc _ ≤ ∑ c : Fin n, |((comb M n k ((e k).terms Z)).getD c 0 : ℝ) / 10000000000000000 * t c| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c : Fin n, |((comb M n k ((e k).terms Z)).getD c 0 : ℝ)| * (d / 10000000000000000) :=
          Finset.sum_le_sum fun c _ => by
            rw [abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < 10000000000000000 by norm_num)]
            have := mul_le_mul_of_nonneg_left (ht c) (div_nonneg (abs_nonneg ((comb M n k ((e k).terms Z)).getD c 0 : ℝ))
              (show (0 : ℝ) ≤ 10000000000000000 by norm_num))
            calc _ ≤ _ := this
              _ = _ := by ring
      _ = (∑ c : Fin n, |((comb M n k ((e k).terms Z)).getD c 0 : ℝ)|) * (d / 10000000000000000) := by rw [Finset.sum_mul]
      _ ≤ 2500000000000000 * (d / 10000000000000000) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 1 / 4 * d := by ring
  -- the map and its box
  let Φ : (Fin n → ℝ) → Fin n → ℝ := fun t k => t k - (e k).F fun u => pt Z u + mv M t u
  let ρ : ℝ := 1 / 100000000000
  have hρ : (0 : ℝ) ≤ ρ := by norm_num [ρ]
  have small : ∀ t ∈ Metric.closedBall (0 : Fin n → ℝ) ρ, ∀ u, |mv M t u| ≤ 1 / 500000000 := fun t ht u => by
    have h1 : ∀ c, |t c| ≤ ρ := fun c => by
      rw [mem_closedBall_zero_iff] at ht
      exact (norm_le_pi_norm t c).trans ht
    have := mv_le t ρ h1 u
    norm_num [ρ] at this ⊢; linarith
  have lip : ∀ t ∈ Metric.closedBall (0 : Fin n → ℝ) ρ, ∀ t' ∈ Metric.closedBall (0 : Fin n → ℝ) ρ,
      ‖Φ t - Φ t'‖ ≤ 1 / 2 * ‖t - t'‖ := by
    intro t ht t' ht'
    have hd : ∀ c, |t c - t' c| ≤ ‖t - t'‖ := fun c => norm_le_pi_norm (t - t') c
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    have h1 := near k (fun c => t c - t' c) _ hd
    have h2 := quad_bound Z (e k) (small t ht) (small t' ht') (d := 200 * ‖t - t'‖) fun u => by
      rw [mv_sub]; exact mv_le _ _ hd u
    have h3 : (fun u => mv M t u - mv M t' u) = mv M fun c => t c - t' c := funext fun u => mv_sub t t' u
    rw [h3] at h2
    have h4 : (Φ t - Φ t') k = ((t k - t' k) - lin Z (e k) (mv M fun c => t c - t' c)) -
        ((e k).F (fun u => pt Z u + mv M t u) - (e k).F (fun u => pt Z u + mv M t' u) -
          lin Z (e k) (mv M fun c => t c - t' c)) := by
      simp only [Φ, Pi.sub_apply]; ring
    rw [h4, Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    have := norm_nonneg (t - t')
    simp only [one_div] at h1 h2 ⊢
    norm_num at h1 h2 ⊢
    linarith
  have start : ‖Φ 0‖ ≤ 1 / 2 * ρ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    have h1 := (hk k k.2).1
    have hz : ∀ u, mv M (0 : Fin n → ℝ) u = 0 := fun u => by simp [mv]
    change |(0 : ℝ) - (e k).F fun u => pt Z u + mv M (0 : Fin n → ℝ) u| ≤ _
    simp only [hz, add_zero, zero_sub, abs_neg]
    change (e k).start Z = true at h1
    revert h1
    cases e k with
    | zer u =>
      intro h1
      have h1 : (ent Z (u / 3) (u % 3)).natAbs = 0 := by simpa [Eqn.start] using h1
      rw [Int.natAbs_eq_zero] at h1
      simp [Eqn.F, pt, h1, hρ]
    | dot i j =>
      intro h1
      simp only [Eqn.start, Nat.ble_eq] at h1
      have h2 : (((ent Z i 0 * ent Z j 0 + ent Z i 1 * ent Z j 1 + ent Z i 2 * ent Z j 2 -
          bif Nat.beq i j then 1000000000000000000000000 else 0 : ℤ).natAbs : ℕ) : ℝ) ≤ 5000000000000 := by exact_mod_cast h1
      rw [Nat.cast_natAbs, Int.cast_abs] at h2
      have h3 : (Eqn.dot i j).F (fun u => pt Z u) = ((ent Z i 0 * ent Z j 0 + ent Z i 1 * ent Z j 1 + ent Z i 2 * ent Z j 2 -
          bif Nat.beq i j then 1000000000000000000000000 else 0 : ℤ) : ℝ) / 1000000000000000000000000 := by
        have q0 := fun i => pt_3 Z i 0 (by norm_num)
        simp only [add_zero] at q0
        simp only [Eqn.F, q0, pt_3 Z _ 1 (by norm_num), pt_3 Z _ 2 (by norm_num)]
        by_cases hij : i = j
        · subst hij; simp; ring
        · have : Nat.beq i j = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact hij
          simp [this, hij]; ring
      rw [h3, abs_div, abs_of_pos (show (0 : ℝ) < 1000000000000000000000000 by norm_num)]
      norm_num [ρ]
      rw [div_le_iff₀ (by norm_num)]
      push_cast at h2
      norm_num at h2 ⊢
      linarith
  have maps : Set.MapsTo Φ (Metric.closedBall 0 ρ) (Metric.closedBall 0 ρ) := fun t ht => by
    have h1 := lip t ht 0 (Metric.mem_closedBall_self hρ)
    rw [mem_closedBall_zero_iff] at ht ⊢
    rw [sub_zero] at h1
    calc ‖Φ t‖ = ‖(Φ t - Φ 0) + Φ 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖Φ t - Φ 0‖ + ‖Φ 0‖ := norm_add_le _ _
      _ ≤ 1 / 2 * ρ + 1 / 2 * ρ := add_le_add (h1.trans (mul_le_mul_of_nonneg_left ht (by norm_num))) start
      _ = ρ := by ring
  have contr : ContractingWith (1 / 2) (maps.restrict Φ (Metric.closedBall 0 ρ) (Metric.closedBall 0 ρ)) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simpa using lip a a.2 b b.2
  obtain ⟨t, ht, hf, -⟩ := contr.exists_fixedPoint' (Metric.isClosed_closedBall.isComplete) maps
    (Metric.mem_closedBall_self hρ) (edist_ne_top _ _)
  refine ⟨fun u => pt Z u + mv M t u, fun u => by simpa using small t ht u, fun q hq => ?_⟩
  obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hq
  have h1 : t ⟨k, by omega⟩ - (e ⟨k, by omega⟩).F (fun u => pt Z u + mv M t u) = t ⟨k, by omega⟩ :=
    congrFun hf ⟨k, by omega⟩
  have h2 : e ⟨k, by omega⟩ = (eqns rows N)[k] := by simp only [e]; rw [List.getD_eq_getElem _ _ hk']
  rw [h2] at h1
  linarith

/-- **Vectors with exactly the right angles of the table**, of length 1, near the given ones. -/
theorem box_table {rows : List ℕ} {N : ℕ} {Z M : List (List ℤ)} (hN : 2 ≤ N) (h : boxOk rows N Z M = true) :
    ∃ X : ℕ → E, IsTable rows N X ∧ (∀ i < N, ⟪X i, X i⟫_ℝ = 1) ∧
      ∀ i, ∀ l : Fin 3, |X i l - (ent Z i l : ℝ) / 1000000000000| ≤ 1 / 500000000 := by
  obtain ⟨x, hx, hF⟩ := box_exists hN h
  simp only [boxOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨⟨-, hZ⟩, hb⟩ := h
  have in1 : ∀ i j, ⟪vec (x (3 * i)) (x (3 * i + 1)) (x (3 * i + 2)), vec (x (3 * j)) (x (3 * j + 1)) (x (3 * j + 2))⟫_ℝ =
      x (3 * i) * x (3 * j) + x (3 * i + 1) * x (3 * j + 1) + x (3 * i + 2) * x (3 * j + 2) := fun i j => by
    rw [inner_vec]
  have mem : ∀ i < N, ∀ j < N, (i = j ∨ i < j ∧ bit rows i j = true) → Eqn.dot i j ∈ eqns rows N := by
    intro i hi j hj h
    rw [eqns, List.mem_append]
    refine Or.inr ?_
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
    exact ⟨i, hi, j, ⟨hj, by simpa using h⟩, rfl⟩
  have near : ∀ i, ∀ l < 3, |x (3 * i + l) - (ent Z i l : ℝ) / 1000000000000| ≤ 1 / 500000000 := fun i l hl => by
    rw [← pt_3 Z i l hl]; exact hx _
  have ele : ∀ i l, |(ent Z i l : ℝ) / 1000000000000| ≤ 1 := by
    intro i l
    have : (ent Z i l).natAbs ≤ 1000000000000 := by
      rw [ent]
      by_cases h1 : i < Z.length
      · by_cases h2 : l < (Z.getD i []).length
        · refine hZ (Z.getD i []) ?_ _ ?_
          · rw [List.getD_eq_getElem _ _ h1]; exact List.getElem_mem _
          · rw [List.getD_eq_getElem _ _ h2]; exact List.getElem_mem _
        · rw [List.getD_eq_default _ _ (by omega)]; simp
      · rw [List.getD_eq_default Z _ (by omega)]; simp
    have : (((ent Z i l).natAbs : ℕ) : ℝ) ≤ 1000000000000 := by exact_mod_cast this
    rw [Nat.cast_natAbs, Int.cast_abs] at this
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 1000000000000 by norm_num), div_le_one (by norm_num)]; exact this
  have one : ∀ i < N, x (3 * i) * x (3 * i) + x (3 * i + 1) * x (3 * i + 1) + x (3 * i + 2) * x (3 * i + 2) = 1 := by
    intro i hi
    have := hF _ (mem i hi i hi (Or.inl rfl))
    simp only [Eqn.F, ite_true] at this; linarith
  have orth : ∀ i < N, ∀ j < N, i < j → bit rows i j = true →
      x (3 * i) * x (3 * j) + x (3 * i + 1) * x (3 * j + 1) + x (3 * i + 2) * x (3 * j + 2) = 0 := by
    intro i hi j hj hij hb
    have := hF _ (mem i hi j hj (Or.inr ⟨hij, hb⟩))
    simp only [Eqn.F, hij.ne, ite_false] at this; linarith
  refine ⟨fun i => vec (x (3 * i)) (x (3 * i + 1)) (x (3 * i + 2)), fun i hi j hj => ?_, fun i hi => ?_, fun i l => ?_⟩
  · have b := hb i hi j hj
    simp only [in1]
    by_cases hij : i = j
    · subst hij
      rw [one i hi]
      constructor
      · intro h; norm_num at h
      · intro h; rw [h] at b; simp at b
    · cases hc : bit rows i j with
      | true =>
        simp only [iff_true]
        rw [hc] at b
        rcases lt_or_gt_of_ne hij with h1 | h1
        · exact orth i hi j hj h1 hc
        · have := orth j hj i hi h1 (by simpa using (Bool.and_eq_true_iff.1 b).1)
          linarith
      | false =>
        simp only [Bool.false_eq_true, iff_false]
        rw [hc] at b
        have hq : Nat.beq i j = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact hij
        rw [hq] at b
        have b : 100000000000000000 ≤ (ent Z i 0 * ent Z j 0 + ent Z i 1 * ent Z j 1 + ent Z i 2 * ent Z j 2).natAbs := by
          simpa using b
        have b' : (100000000000000000 : ℝ) ≤
            (((ent Z i 0 * ent Z j 0 + ent Z i 1 * ent Z j 1 + ent Z i 2 * ent Z j 2).natAbs : ℕ) : ℝ) := by exact_mod_cast b
        rw [Nat.cast_natAbs, Int.cast_abs] at b'
        push_cast at b'
        intro h0
        have pr : ∀ l < 3, |x (3 * i + l) * x (3 * j + l) - (ent Z i l : ℝ) / 1000000000000 * ((ent Z j l : ℝ) / 1000000000000)| ≤
            1 / 200000000 := by
          intro l hl
          have a1 := near i l hl
          have a2 := near j l hl
          have a3 := ele i l
          have a4 := ele j l
          generalize (ent Z i l : ℝ) / 1000000000000 = p at *
          generalize (ent Z j l : ℝ) / 1000000000000 = q at *
          have e : x (3 * i + l) * x (3 * j + l) - p * q = (x (3 * i + l) - p) * (x (3 * j + l) - q) +
            (p * (x (3 * j + l) - q) + (x (3 * i + l) - p) * q) := by ring
          rw [e]
          refine (abs_add_le _ _).trans ?_
          have := abs_add_le (p * (x (3 * j + l) - q)) ((x (3 * i + l) - p) * q)
          have k1 := mul_le_mul a1 a2 (abs_nonneg _) (by norm_num)
          have k2 := mul_le_mul a3 a2 (abs_nonneg _) (by norm_num)
          have k3 := mul_le_mul a1 a4 (abs_nonneg _) (by norm_num)
          norm_num at k1 k2 k3
          rw [← abs_mul] at k1 k2 k3
          linarith
        have p0 := pr 0 (by norm_num)
        have p1 := pr 1 (by norm_num)
        have p2 := pr 2 (by norm_num)
        rw [abs_le] at p0 p1 p2
        rw [add_zero, add_zero] at p0
        rcases le_abs.1 b' with b' | b' <;> linarith [p0.1, p0.2, p1.1, p1.2, p2.1, p2.2]
  · rw [in1]; exact one i hi
  · fin_cases l
    exacts [near i 0 (by norm_num), near i 1 (by norm_num), near i 2 (by norm_num)]

end FiveOnAPlane
