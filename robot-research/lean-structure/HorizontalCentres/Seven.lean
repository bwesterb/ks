import HorizontalCentres.Main
import ThreeBases.Sharp

/-! # Seven centres are enough (091r, section 2) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles MissedAngles StarsAndBases ThreeBases

namespace HorizontalCentres

/-- The equations (2) of the text, with `t = 4/5`, `u = 5/2`. -/
theorem exists_s : ∃ s r d : ℝ, 0.19 ≤ s ∧ s ≤ 0.2 ∧ 0 < r ∧ 0 < d ∧ r * ((1 + s ^ 2) * (1 + (4 / 5) ^ 2) * (1 + (5 / 2) ^ 2)) = (1 + s * (4 / 5)) * (1 + 4 / 5 * (5 / 2)) * (5 / 2) ∧
    r ^ 2 * d ^ 2 = r ^ 2 + 1 ∧ r ^ 4 * (1 - s ^ 2) * (1 + 4 / 5 * d) * (1 + 5 / 2 * d) = 1 + 4 / 5 * (5 / 2) := by
  let R : ℝ → ℝ := fun s => (1 + s * (4 / 5)) * (1 + 4 / 5 * (5 / 2)) * (5 / 2) / ((1 + s ^ 2) * (1 + (4 / 5) ^ 2) * (1 + (5 / 2) ^ 2))
  let Δ : ℝ → ℝ := fun s => √(1 + 1 / R s ^ 2)
  let g : ℝ → ℝ := fun s => R s ^ 4 * (1 - s ^ 2) * (1 + 4 / 5 * Δ s) * (1 + 5 / 2 * Δ s)
  have cR : Continuous R := Continuous.div (by fun_prop) (by fun_prop) fun s => by positivity
  have R0 : ∀ s, 0 ≤ s → 0 < R s := fun s hs => by dsimp only [R]; positivity
  have cΔ : ContinuousOn Δ (Set.Icc 0.19 0.2) := by
    refine ContinuousOn.sqrt (continuousOn_const.add (ContinuousOn.div continuousOn_const (cR.continuousOn.pow 2) fun s hs => ?_))
    have := R0 s (le_trans (by norm_num) hs.1); positivity
  have cg : ContinuousOn g (Set.Icc 0.19 0.2) := by
    have := cR.continuousOn (s := Set.Icc (0.19 : ℝ) 0.2)
    dsimp only [g]; fun_prop
  have lo : g 0.19 ≤ 3 := by
    have d1 : Δ 0.19 ≤ 1.742 := (Real.sqrt_le_left (by norm_num)).2 (by dsimp only [R]; norm_num)
    have d0 : 0 ≤ Δ 0.19 := Real.sqrt_nonneg _
    have a : R 0.19 ^ 4 * (1 - 0.19 ^ 2) ≤ 0.2334 := by dsimp only [R]; norm_num
    have a0 : 0 ≤ R 0.19 ^ 4 * (1 - 0.19 ^ 2) := by dsimp only [R]; norm_num
    have b : (1 + 4 / 5 * Δ 0.19) * (1 + 5 / 2 * Δ 0.19) ≤ (1 + 4 / 5 * 1.742) * (1 + 5 / 2 * 1.742) := mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    have := mul_le_mul a b (by positivity) (by norm_num)
    dsimp only [g]; rw [mul_assoc]; exact this.trans (by norm_num)
  have hi : 3 ≤ g 0.2 := by
    have d1 : 1.7378 ≤ Δ 0.2 := Real.le_sqrt_of_sq_le (by dsimp only [R]; norm_num)
    have a : 0.2352 ≤ R 0.2 ^ 4 * (1 - 0.2 ^ 2) := by dsimp only [R]; norm_num
    have b : (1 + 4 / 5 * 1.7378) * (1 + 5 / 2 * 1.7378) ≤ (1 + 4 / 5 * Δ 0.2) * (1 + 5 / 2 * Δ 0.2) := mul_le_mul (by linarith) (by linarith) (by norm_num) (by norm_num at d1; linarith)
    have := mul_le_mul a b (by norm_num) (le_trans (by norm_num) a)
    dsimp only [g]; rw [mul_assoc (R 0.2 ^ 4 * (1 - 0.2 ^ 2))]; exact le_trans (by norm_num) this
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc (by norm_num) cg ⟨lo, hi⟩
  have r0 := R0 s (le_trans (by norm_num) hs.1)
  refine ⟨s, R s, Δ s, hs.1, hs.2, r0, Real.sqrt_pos.2 (by positivity), ?_, ?_, ?_⟩
  · dsimp only [R]; rw [div_mul_cancel₀]; positivity
  · dsimp only [Δ]; rw [Real.sq_sqrt (by positivity)]; field_simp
  · rw [show R s ^ 4 * (1 - s ^ 2) * (1 + 4 / 5 * Δ s) * (1 + 5 / 2 * Δ s) = g s from rfl, e]; norm_num

/-! ### A family from three chains of projections -/

/-- The product of two planar vectors. -/
def dot (a b : ℝ × ℝ) : ℝ := a.1 * b.1 + a.2 * b.2

/-- The factors `λ` of the successive projections `λ w` of the root `r` to the lines `w 0, w 1, …`. -/
noncomputable def lam (r : ℝ × ℝ) (w : ℕ → ℝ × ℝ) : ℕ → ℝ
  | 0 => dot r (w 0) / dot (w 0) (w 0)
  | n + 1 => lam r w n * dot (w n) (w (n + 1)) / dot (w (n + 1)) (w (n + 1))

theorem lam_prod (r : ℝ × ℝ) (w : ℕ → ℝ × ℝ) (h : ∀ n, dot (w n) (w n) ≠ 0) (n : ℕ) :
    lam r w n * ∏ m ∈ Finset.range (n + 1), dot (w m) (w m) = dot r (w 0) * ∏ m ∈ Finset.range n, dot (w m) (w (m + 1)) := by
  induction n with
  | zero => simp [lam, div_mul_cancel₀ _ (h 0)]
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ (fun m => dot (w m) (w (m + 1))) n, ← mul_assoc (dot r (w 0)), ← ih, lam]
    have := h (n + 1)
    field_simp

/-- The ray with slope `v`. -/
noncomputable def ray (v : ℝ × ℝ) : E := nz !₂[v.1, v.2, 1]

/-- The pair context with the centre perpendicular to `w` and the leaves with slopes `l w` and its partner. -/
noncomputable def ctx (w : ℝ × ℝ) (l : ℝ) : Fin 3 → E := ![nz !₂[-w.2, w.1, 0], ray (l * w.1, l * w.2), nz !₂[-w.1, -w.2, l * dot w w]]

theorem ctx_on {w : ℝ × ℝ} (l : ℝ) (h : 0 < dot w w) : Orthonormal ℝ (ctx w l) := by
  have n : w.1 ≠ 0 ∨ w.2 ≠ 0 := by
    by_contra k; push Not at k; unfold dot at h; rw [k.1, k.2] at h; norm_num at h
  refine base_of ?_ (Or.inr (Or.inr one_ne_zero)) ?_ (by ring) (by ring) (by unfold dot; ring)
  · rcases n with n | n
    · exact Or.inr (Or.inl n)
    · exact Or.inl (neg_ne_zero.2 n)
  · rcases n with n | n
    · exact Or.inl (neg_ne_zero.2 n)
    · exact Or.inr (Or.inl (neg_ne_zero.2 n))

/-- The lines of the text, in cyclic order. -/
noncomputable def W (s : ℝ) : Fin 7 → ℝ × ℝ := ![(1, s), (1, 4 / 5), (1, 5 / 2), (0, 1), (1, -(5 / 2)), (1, -(4 / 5)), (1, -s)]

/-- The roots. -/
noncomputable def root (r d : ℝ) : Fin 3 → ℝ × ℝ := ![(1 / r, 0), (-r, -(r * d)), (-r, r * d)]

/-- The first line of each chain. -/
def start : Fin 3 → Fin 7 := ![0, 2, 5]

/-- The chain of the root `i`: the lines in cyclic order from `start i`. -/
noncomputable def chain (s : ℝ) (i : Fin 3) (n : ℕ) : ℝ × ℝ := W s (start i + (Fin.ofNat 7 n))

/-- The family: the full base of the roots, and for each root and each line one pair context. -/
noncomputable def family (s r d : ℝ) : Option (Fin 3 × Fin 7) → Fin 3 → E
  | none => fun i => ray (root r d i)
  | some (i, j) => ctx (W s j) (lam (root r d i) (chain s i) (j - start i).val)

theorem W_pos (s : ℝ) (j : Fin 7) : 0 < dot (W s j) (W s j) := by
  fin_cases j <;> simp [W, dot] <;> nlinarith [sq_nonneg s]

/-- **The chains close up**: the last projection conflicts with its root. -/
theorem closes {s r d : ℝ} (r0 : 0 < r) (e1 : r * ((1 + s ^ 2) * (1 + (4 / 5) ^ 2) * (1 + (5 / 2) ^ 2)) = (1 + s * (4 / 5)) * (1 + 4 / 5 * (5 / 2)) * (5 / 2))
    (e3 : r ^ 4 * (1 - s ^ 2) * (1 + 4 / 5 * d) * (1 + 5 / 2 * d) = 1 + 4 / 5 * (5 / 2)) (i : Fin 3) :
    lam (root r d i) (chain s i) 6 * dot (chain s i 6) (root r d i) = -1 := by
  have N : ∀ n, dot (chain s i n) (chain s i n) ≠ 0 := fun n => (W_pos s _).ne'
  have P := lam_prod (root r d i) (chain s i) N 6
  have P0 : ∏ m ∈ Finset.range (6 + 1), dot (chain s i m) (chain s i m) ≠ 0 := Finset.prod_ne_zero_iff.2 fun n _ => N n
  refine mul_right_cancel₀ P0 ?_
  rw [mul_right_comm, P]
  have r1 : r ≠ 0 := r0.ne'
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  fin_cases i
  · have c0 : chain s 0 0 = (1, s) := rfl
    have c1 : chain s 0 1 = (1, 4 / 5) := rfl
    have c2 : chain s 0 2 = (1, 5 / 2) := rfl
    have c3 : chain s 0 3 = (0, 1) := rfl
    have c4 : chain s 0 4 = (1, -(5 / 2)) := rfl
    have c5 : chain s 0 5 = (1, -(4 / 5)) := rfl
    have c6 : chain s 0 6 = (1, -s) := rfl
    have cr : root r d 0 = (1 / r, 0) := rfl
    simp only [Fin.zero_eta, Nat.reduceAdd, zero_add, c0, c1, c2, c3, c4, c5, c6, cr, dot]
    have hi : 1 / r * r = 1 := div_mul_cancel₀ 1 r1
    generalize 1 / r = j at *
    refine mul_left_cancel₀ (pow_ne_zero 2 r1) ?_
    linear_combination (r * ((1 + s ^ 2) * (1 + (4 / 5) ^ 2) * (1 + (5 / 2) ^ 2)) + ((1 + s * (4 / 5)) * (1 + 4 / 5 * (5 / 2)) * (5 / 2))) * e1 - ((1 + s * (4 / 5)) * (1 + 4 / 5 * (5 / 2)) * (5 / 2)) ^ 2 * (j * r + 1) * hi
  · have c0 : chain s 1 0 = (1, 5 / 2) := rfl
    have c1 : chain s 1 1 = (0, 1) := rfl
    have c2 : chain s 1 2 = (1, -(5 / 2)) := rfl
    have c3 : chain s 1 3 = (1, -(4 / 5)) := rfl
    have c4 : chain s 1 4 = (1, -s) := rfl
    have c5 : chain s 1 5 = (1, s) := rfl
    have c6 : chain s 1 6 = (1, 4 / 5) := rfl
    have cr : root r d 1 = (-r, -(r * d)) := rfl
    simp only [Fin.mk_one, Nat.reduceAdd, zero_add, c0, c1, c2, c3, c4, c5, c6, cr, dot]
    refine mul_left_cancel₀ (pow_ne_zero 2 r1) ?_
    linear_combination (r * ((1 + s ^ 2) * (1 + (4 / 5) ^ 2) * (1 + (5 / 2) ^ 2)) + ((1 + s * (4 / 5)) * (1 + 4 / 5 * (5 / 2)) * (5 / 2))) * e1 - (5 / 2) ^ 2 * (1 + 4 / 5 * (5 / 2)) * (1 + s * (4 / 5)) ^ 2 * e3
  · have c0 : chain s 2 0 = (1, -(4 / 5)) := rfl
    have c1 : chain s 2 1 = (1, -s) := rfl
    have c2 : chain s 2 2 = (1, s) := rfl
    have c3 : chain s 2 3 = (1, 4 / 5) := rfl
    have c4 : chain s 2 4 = (1, 5 / 2) := rfl
    have c5 : chain s 2 5 = (0, 1) := rfl
    have c6 : chain s 2 6 = (1, -(5 / 2)) := rfl
    have cr : root r d 2 = (-r, r * d) := rfl
    simp only [Fin.reduceFinMk, Nat.reduceAdd, zero_add, c0, c1, c2, c3, c4, c5, c6, cr, dot]
    refine mul_left_cancel₀ (pow_ne_zero 2 r1) ?_
    linear_combination (r * ((1 + s ^ 2) * (1 + (4 / 5) ^ 2) * (1 + (5 / 2) ^ 2)) + ((1 + s * (4 / 5)) * (1 + 4 / 5 * (5 / 2)) * (5 / 2))) * e1 - (5 / 2) ^ 2 * (1 + 4 / 5 * (5 / 2)) * (1 + s * (4 / 5)) ^ 2 * e3

/-- The ray `X`. -/
noncomputable def X0 : E := nz !₂[0, 0, 1]

/-- **The family forces `X` to zero.** -/
theorem not_selectable {s r d : ℝ} (close : ∀ i, lam (root r d i) (chain s i) 6 * dot (chain s i 6) (root r d i) = -1) : ¬Selectable X0 (family s r d) := by
  rintro ⟨c, c1, c2⟩
  obtain ⟨i, hi⟩ : ∃ i, i = c none := ⟨_, rfl⟩
  have third : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have pos : ∀ i : Fin 3, ∀ n : Fin 7, (start i + Fin.ofNat 7 n.val - start i).val = n.val := by decide
  have pos' : ∀ n : ℕ, n < 7 → (start i + Fin.ofNat 7 n - start i).val = n := fun n hn => pos i ⟨n, hn⟩
  have mem : ∀ n : ℕ, n < 7 → family s r d (some (i, start i + Fin.ofNat 7 n)) = ctx (chain s i n) (lam (root r d i) (chain s i) n) := fun n hn => by
    change ctx (W s (start i + Fin.ofNat 7 n)) (lam (root r d i) (chain s i) (start i + Fin.ofNat 7 n - start i).val) = _
    rw [pos' n hn]; rfl
  have N : ∀ n, dot (chain s i n) (chain s i n) ≠ 0 := fun n => (W_pos s _).ne'
  -- the partner is at a right angle to the previous choice
  have part : ∀ (v w : ℝ × ℝ) (l : ℝ), dot v w = l * dot w w → ⟪ray v, ctx w l 2⟫_ℝ = 0 := fun v w l e => by
    refine inner_nz_zero ?_
    rw [in3]; unfold dot at *; linear_combination -e
  -- so the other leaf is selected
  have only : ∀ (v : ℝ × ℝ) (n : ℕ) (hn : n < 7) (k : Option (Fin 3 × Fin 7)), family s r d k (c k) = ray v → dot v (chain s i n) = lam (root r d i) (chain s i) n * dot (chain s i n) (chain s i n) →
      c (some (i, start i + Fin.ofNat 7 n)) = 1 := by
    intro v n hn k hk e
    rcases third (c (some (i, start i + Fin.ofNat 7 n))) with h | h | h
    · refine absurd ?_ (c1 (some (i, start i + Fin.ofNat 7 n)))
      rw [h, mem n hn]
      exact inner_nz_zero (by rw [in3]; ring)
    · exact h
    · refine absurd ?_ (c2 k (some (i, start i + Fin.ofNat 7 n)))
      rw [h, hk, mem n hn]; exact part _ _ _ e
  have root' : family s r d none (c none) = ray (root r d i) := by rw [hi]; rfl
  have all : ∀ n : ℕ, n < 7 → c (some (i, start i + Fin.ofNat 7 n)) = 1 := by
    intro n
    induction n with
    | zero => exact fun hn => only _ 0 hn none root' (by rw [lam, div_mul_cancel₀ _ (N 0)])
    | succ n ih =>
      intro hn
      have h := ih (by omega)
      refine only (lam (root r d i) (chain s i) n * (chain s i n).1, lam (root r d i) (chain s i) n * (chain s i n).2) (n + 1) hn (some (i, start i + Fin.ofNat 7 n)) (by rw [h, mem n (by omega)]; rfl) ?_
      rw [lam, div_mul_cancel₀ _ (N (n + 1))]
      unfold dot; ring
  refine c2 (some (i, start i + Fin.ofNat 7 6)) none ?_
  rw [all 6 (by omega), mem 6 (by omega), root']
  refine inner_nz_zero (u := !₂[lam (root r d i) (chain s i) 6 * (chain s i 6).1, lam (root r d i) (chain s i) 6 * (chain s i 6).2, 1]) (v := !₂[(root r d i).1, (root r d i).2, 1]) ?_
  rw [in3]
  have := close i
  unfold dot at this; linear_combination this

/-- The seven centres. -/
noncomputable def centre (s : ℝ) (j : Fin 7) : E := nz !₂[-(W s j).2, (W s j).1, 0]

/-- **Seven centres suffice** (091r, section 2): one full base and 21 pair contexts, three at each of seven horizontal centres, and `X` cannot be selected. -/
theorem seven_enough : ∃ (X : E) (H : Fin 7 → E) (F : Option (Fin 3 × Fin 7) → Fin 3 → E), ‖X‖ = 1 ∧ (∀ j, ‖H j‖ = 1) ∧ (∀ j, ⟪X, H j⟫_ℝ = 0) ∧ (∀ k, Orthonormal ℝ (F k)) ∧
    (∀ i j, F (some (i, j)) 0 = H j) ∧ ¬Selectable X F := by
  obtain ⟨s, r, d, -, -, r0, d0, e1, e2, e3⟩ := exists_s
  have r1 : r ≠ 0 := r0.ne'
  have on : ∀ k, Orthonormal ℝ (family s r d k) := by
    rintro (_ | ⟨i, j⟩)
    · have e : family s r d none = ![nz !₂[1 / r, 0, 1], nz !₂[-r, -(r * d), 1], nz !₂[-r, r * d, 1]] := by
        funext i; fin_cases i <;> rfl
      have hi : 1 / r * r = 1 := div_mul_cancel₀ 1 r1
      rw [e]
      exact base_of (Or.inr (Or.inr one_ne_zero)) (Or.inr (Or.inr one_ne_zero)) (Or.inr (Or.inr one_ne_zero)) (by linear_combination -hi) (by linear_combination -hi) (by linear_combination -e2)
    · exact ctx_on _ (W_pos s j)
  refine ⟨X0, centre s, family s r d, norm_nz (fun h => ?_), fun j => ?_, fun j => inner_nz_zero (by rw [in3]; ring), on, fun _ _ => rfl, not_selectable (closes r0 e1 e3)⟩
  · have := congrArg (fun v : E => v 2) h; simp at this
  · exact (on (some (0, j))).1 0

end HorizontalCentres
