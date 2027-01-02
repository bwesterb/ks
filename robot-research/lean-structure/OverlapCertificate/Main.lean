import OverlapCertificate.Sector
import OverlapCertificate.Chance

/-!
# The certificate: two rays at a right angle are taken together with chance at most `0.000527`
-/

open Finset Real
namespace OverlapCertificate

attribute [local irreducible] ent mass qt sumTo allTo

/-- Row `i` at a corner of the grid. -/
noncomputable def corner (i : ℕ) (t u : ℤ) : ℝ :=
  if -((i + 1 : ℕ) : ℤ) ≤ t ∧ -((i + 1 : ℕ) : ℤ) ≤ u then loss ((ent (i + 1) (t + (i + 1 : ℕ)).toNat : ℝ) / mass (i + 1) + (ent (i + 1) (u + (i + 1 : ℕ)).toNat : ℝ) / mass (i + 1)) ((qt (-(t + u)).toNat : ℝ) / 1000000000000) else 0

theorem corner_nonneg (i : ℕ) (t u : ℤ) : 0 ≤ corner i t u := by unfold corner; split_ifs; exacts [loss_nonneg _ _, le_rfl]

theorem corner_comm (i : ℕ) (t u : ℤ) : corner i t u = corner i u t := by
  unfold corner; rw [add_comm t u]
  by_cases h : -((i + 1 : ℕ) : ℤ) ≤ t <;> by_cases k : -((i + 1 : ℕ) : ℤ) ≤ u
  · rw [ite_eq_left ⟨h, k⟩, ite_eq_left ⟨k, h⟩, add_comm]
  all_goals rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]

theorem term_b (b m q : ℕ) : (2 * (b : ℤ) - 2 * m) * 1000000000000 ≤ term b m q := by
    unfold term; generalize m * q = R
    have : ∀ P Q : ℕ, Q ≤ P + (Q - P) := fun P Q => by omega
    have := this (b * 1000000000000 - R) ((2 * b - 2 * m) * 1000000000000)
    have := (Nat.cast_le (α := ℤ)).2 this
    refine le_trans ?_ this
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by omega) (by norm_num)
theorem term_a (b m q : ℕ) : (b : ℤ) * 1000000000000 - m * q ≤ term b m q := by
    unfold term; have : ((m * q : ℕ) : ℤ) = m * q := Nat.cast_mul _ _
    rw [← this]; generalize m * q = R
    have : ∀ P Q : ℕ, P ≤ P + (Q - P) := fun P Q => by omega
    have := this (b * 1000000000000 - R) ((2 * b - 2 * m) * 1000000000000)
    have := (Nat.cast_le (α := ℤ)).2 this
    refine le_trans ?_ this
    have h : ((b * 1000000000000 : ℕ) : ℤ) = b * 1000000000000 := Nat.cast_mul _ _
    rw [← h]; generalize b * 1000000000000 = S
    omega

attribute [local irreducible] term

theorem term_ge (b m q : ℕ) (m0 : 0 < m) : (m : ℝ) * loss ((b : ℝ) / m) ((q : ℝ) / 1000000000000) ≤ (term b m q : ℝ) / 2000000000000 := by
  have a := term_a b m q
  have c := term_b b m q
  generalize term b m q = X at *
  have a := (Int.cast_le (R := ℝ)).2 a
  have c := (Int.cast_le (R := ℝ)).2 c
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at a c
  have z : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 m0
  have h : max 0 (max ((b : ℝ) / m - (q : ℝ) / 1000000000000) (2 * ((b : ℝ) / m) - 2)) ≤ (X : ℝ) / (1000000000000 * m) := by
    refine max_le (by positivity) (max_le ?_ ?_) <;> rw [le_div_iff₀ (by positivity)]
    · refine le_trans (le_of_eq ?_) a; field_simp
    · refine le_trans (le_of_eq ?_) c; field_simp
  rw [le_div_iff₀ (by positivity)] at h
  unfold loss; linarith

theorem corner_sum {t u : ℤ} (h : t + u ≤ 0) : ∑ i ∈ range 60, wgt i * corner i t u ≤ 527 / 1000000 := by
  wlog tu : t ≤ u generalizing t u
  · rw [sum_congr rfl fun i _ => by rw [corner_comm]]; exact this (by omega) (by omega)
  by_cases a : t < -60
  · rw [sum_eq_zero fun i hi => ?_]
    · norm_num
    · have := mem_range.1 hi
      unfold corner; rw [ite_eq_right (by omega), mul_zero]
  obtain ⟨T, rfl⟩ : ∃ T : ℕ, t = (T : ℤ) - 60 := ⟨(t + 60).toNat, by omega⟩
  obtain ⟨U, rfl⟩ : ∃ U : ℕ, u = (U : ℤ) - 60 := ⟨(u + 60).toNat, by omega⟩
  have k := allTo_spec (allTo_spec pairs_ok T (by omega)) U (by omega)
  rw [ble_iff.2 (show T ≤ U by omega), ble_iff.2 (show T + U ≤ 120 by omega), Bool.and_self, cond_true] at k
  have k : sumTo (cell T U) 60 ≤ bound := ble_iff.1 k
  rw [sumTo_eq] at k
  have k : ∑ i ∈ range 60, (cell T U i : ℝ) ≤ 105400000029512000000 := by exact_mod_cast k
  have le : ∀ i ∈ range 60, wgt i * corner i ((T : ℤ) - 60) ((U : ℤ) - 60) ≤ (cell T U i : ℝ) / 200000000056000000000000 := fun i hi => by
    have hi := mem_range.1 hi
    unfold corner
    split_ifs with c
    · have g := term_ge (ent (i + 1) (T + (i + 1) - 60) + ent (i + 1) (U + (i + 1) - 60)) (mass (i + 1)) (qt (120 - (T + U))) (row hi).1
      have e : cell T U i = term (ent (i + 1) (T + (i + 1) - 60) + ent (i + 1) (U + (i + 1) - 60)) (mass (i + 1)) (qt (120 - (T + U))) := by
        unfold cell; rw [ble_iff.2 (show 60 ≤ T + (i + 1) by omega), ble_iff.2 (show 60 ≤ U + (i + 1) by omega), Bool.and_self, cond_true]
      rw [← e] at g
      rw [show ((T : ℤ) - 60 + ((i + 1 : ℕ) : ℤ)).toNat = T + (i + 1) - 60 by omega, show ((U : ℤ) - 60 + ((i + 1 : ℕ) : ℤ)).toNat = U + (i + 1) - 60 by omega,
        show (-((T : ℤ) - 60 + ((U : ℤ) - 60))).toNat = 120 - (T + U) by omega, ← add_div, ← Nat.cast_add, wgt]
      linarith
    · rw [mul_zero]; positivity
  refine (sum_le_sum le).trans ?_
  rw [← sum_div, div_le_iff₀ (by norm_num)]; linarith

/-- Every pair of coordinates lies in a triangle of the grid whose corners are allowed. -/
theorem corners {m n : ℤ} {x y δ : ℝ} (x0 : 0 ≤ x) (x1 : x < 1) (y0 : 0 ≤ y) (y1 : y < 1) (le : (m : ℝ) + n + x + y ≤ 0) (hm : -60 ≤ m) (hn : -60 ≤ n)
    (d0 : 0 ≤ δ) (d1 : δ ≤ 1 / 2) (h : cos (2 * π * δ) = -exp ((m + n + x + y) * (19 / 300))) :
    ∃ (l : Fin 3 → ℝ) (t u : Fin 3 → ℤ), (∀ c, 0 ≤ l c) ∧ ∑ c, l c = 1 ∧ (∀ c, t c + u c ≤ 0) ∧ (∀ c, t c = m ∨ t c = m + 1) ∧ (∀ c, u c = n ∨ u c = n + 1) ∧
      (∀ φ : ℤ → ℝ, ∑ c, l c * φ (t c) = (1 - x) * φ m + x * φ (m + 1)) ∧ (∀ φ : ℤ → ℝ, ∑ c, l c * φ (u c) = (1 - y) * φ n + y * φ (n + 1)) ∧
      ∑ c, l c * ((qt (-(t c + u c)).toNat : ℝ) / 1000000000000) ≤ 2 * δ := by
  have s0 : m + n ≤ 0 := by
    have : ((m + n : ℤ) : ℝ) ≤ 0 := by push_cast; linarith
    exact_mod_cast this
  rcases s0.eq_or_lt with s | s
  · -- the corner `x = y = 0`
    have s' : (m : ℝ) + n = 0 := by exact_mod_cast s
    have hx : x = 0 := by linarith
    have hy : y = 0 := by linarith
    subst hx hy
    have t := table (k := 0) (by norm_num) (τ := 0) (by simp) (by simp) d0 d1 (by rw [h, s']; simp)
    refine ⟨![1, 0, 0], ![m, m, m], ![n, n, n], ?_, by simp [Fin.sum_univ_three], ?_, ?_, ?_, fun φ => by simp [Fin.sum_univ_three], fun φ => by simp [Fin.sum_univ_three], ?_⟩
    · intro c; fin_cases c <;> norm_num
    · intro c; fin_cases c <;> exact s0
    · intro c; fin_cases c <;> exact Or.inl rfl
    · intro c; fin_cases c <;> exact Or.inl rfl
    · rw [Fin.sum_univ_three]
      change 1 * ((qt (-(m + n)).toNat : ℝ) / 1000000000000) + 0 * _ + 0 * _ ≤ _
      rw [s]; simp at t ⊢; linarith
  rcases le_total (x + y) 1 with q | q
  · -- the lower triangle
    obtain ⟨k, hk⟩ : ∃ k : ℕ, m + n = -(k : ℤ) - 1 := ⟨(-(m + n) - 1).toNat, by omega⟩
    have hk' : (m : ℝ) + n = -k - 1 := by exact_mod_cast hk
    have t := table (k := k) (by omega) (τ := m + n + x + y) (by linarith) (by linarith) d0 d1 h
    refine ⟨![1 - x - y, x, y], ![m, m + 1, m], ![n, n, n + 1], ?_, by simp [Fin.sum_univ_three]; ring, ?_, ?_, ?_, fun φ => by simp [Fin.sum_univ_three]; ring, fun φ => by simp [Fin.sum_univ_three]; ring, ?_⟩
    · intro c; fin_cases c; exacts [by change 0 ≤ 1 - x - y; linarith, x0, y0]
    · intro c; fin_cases c; exacts [s0, by change m + 1 + n ≤ 0; omega, by change m + (n + 1) ≤ 0; omega]
    · intro c; fin_cases c; exacts [Or.inl rfl, Or.inr rfl, Or.inl rfl]
    · intro c; fin_cases c; exacts [Or.inl rfl, Or.inl rfl, Or.inr rfl]
    · rw [Fin.sum_univ_three]
      change (1 - x - y) * ((qt (-(m + n)).toNat : ℝ) / 1000000000000) + x * ((qt (-(m + 1 + n)).toNat : ℝ) / 1000000000000) + y * ((qt (-(m + (n + 1))).toNat : ℝ) / 1000000000000) ≤ _
      rw [show (-(m + n)).toNat = k + 1 by omega, show (-(m + 1 + n)).toNat = k by omega, show (-(m + (n + 1))).toNat = k by omega]
      refine le_trans (le_of_eq ?_) t; rw [hk']; ring
  · -- the upper triangle
    have s2 : m + n ≤ -2 ∨ x + y = 1 ∧ m + n = -1 := by
      by_cases w : m + n ≤ -2
      · exact Or.inl w
      · have w : m + n = -1 := by omega
        have : (m : ℝ) + n = -1 := by exact_mod_cast w
        exact Or.inr ⟨by linarith, w⟩
    rcases s2 with s2 | ⟨e, s2⟩
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, m + n = -(k : ℤ) - 2 := ⟨(-(m + n) - 2).toNat, by omega⟩
      have hk' : (m : ℝ) + n = -k - 2 := by exact_mod_cast hk
      have t := table (k := k) (by omega) (τ := m + n + x + y) (by linarith) (by linarith) d0 d1 h
      refine ⟨![x + y - 1, 1 - y, 1 - x], ![m + 1, m + 1, m], ![n + 1, n, n + 1], ?_, by simp [Fin.sum_univ_three], ?_, ?_, ?_, fun φ => by simp [Fin.sum_univ_three]; ring, fun φ => by simp [Fin.sum_univ_three]; ring, ?_⟩
      · intro c; fin_cases c; exacts [by change 0 ≤ x + y - 1; linarith, by change 0 ≤ 1 - y; linarith, by change 0 ≤ 1 - x; linarith]
      · intro c; fin_cases c; exacts [by change m + 1 + (n + 1) ≤ 0; omega, by change m + 1 + n ≤ 0; omega, by change m + (n + 1) ≤ 0; omega]
      · intro c; fin_cases c; exacts [Or.inr rfl, Or.inr rfl, Or.inl rfl]
      · intro c; fin_cases c; exacts [Or.inr rfl, Or.inl rfl, Or.inr rfl]
      · rw [Fin.sum_univ_three]
        change (x + y - 1) * ((qt (-(m + 1 + (n + 1))).toNat : ℝ) / 1000000000000) + (1 - y) * ((qt (-(m + 1 + n)).toNat : ℝ) / 1000000000000) + (1 - x) * ((qt (-(m + (n + 1))).toNat : ℝ) / 1000000000000) ≤ _
        rw [show (-(m + 1 + (n + 1))).toNat = k by omega, show (-(m + 1 + n)).toNat = k + 1 by omega, show (-(m + (n + 1))).toNat = k + 1 by omega]
        refine le_trans (le_of_eq ?_) t; rw [hk']; ring
    · have s' : (m : ℝ) + n = -1 := by exact_mod_cast s2
      have hy : y = 1 - x := by linarith
      subst hy
      have t := table (k := 0) (by norm_num) (τ := 0) (by simp) (by simp) d0 d1 (by rw [h, s']; simp)
      refine ⟨![0, x, 1 - x], ![m, m + 1, m], ![n, n, n + 1], ?_, by simp [Fin.sum_univ_three], ?_, ?_, ?_, fun φ => by simp [Fin.sum_univ_three]; ring, fun φ => by simp [Fin.sum_univ_three], ?_⟩
      · intro c; fin_cases c; exacts [le_rfl, x0, y0]
      · intro c; fin_cases c; exacts [s0, by change m + 1 + n ≤ 0; omega, by change m + (n + 1) ≤ 0; omega]
      · intro c; fin_cases c; exacts [Or.inl rfl, Or.inr rfl, Or.inl rfl]
      · intro c; fin_cases c; exacts [Or.inl rfl, Or.inl rfl, Or.inr rfl]
      · rw [Fin.sum_univ_three]
        change 0 * _ + x * ((qt (-(m + 1 + n)).toNat : ℝ) / 1000000000000) + (1 - x) * ((qt (-(m + (n + 1))).toNat : ℝ) / 1000000000000) ≤ _
        rw [show (-(m + 1 + n)).toNat = 0 by omega, show (-(m + (n + 1))).toNat = 0 by omega]
        simp at t ⊢; linarith

theorem loss_convex (l b q : Fin 3 → ℝ) (l0 : ∀ c, 0 ≤ l c) (l1 : ∑ c, l c = 1) {p : ℝ} (h : ∑ c, l c * q c ≤ p) : loss (∑ c, l c * b c) p ≤ ∑ c, l c * loss (b c) (q c) := by
  have g0 : ∀ c, 0 ≤ 2 * loss (b c) (q c) := fun c => mul_nonneg (by norm_num) (loss_nonneg _ _)
  have g1 : ∀ c, b c - q c ≤ 2 * loss (b c) (q c) := fun c => by
    rw [loss]; have := (le_max_left (b c - q c) (2 * b c - 2)).trans (le_max_right 0 _); linarith
  have g2 : ∀ c, 2 * b c - 2 ≤ 2 * loss (b c) (q c) := fun c => by
    rw [loss]; have := (le_max_right (b c - q c) (2 * b c - 2)).trans (le_max_right 0 _); linarith
  have k0 := fun c => mul_le_mul_of_nonneg_left (g0 c) (l0 c)
  have k1 := fun c => mul_le_mul_of_nonneg_left (g1 c) (l0 c)
  have k2 := fun c => mul_le_mul_of_nonneg_left (g2 c) (l0 c)
  have e : ∀ x y : ℝ, max 0 (max x y) / 2 = loss x 0 ∨ True := fun _ _ => Or.inr trivial
  rw [Fin.sum_univ_three] at *
  rw [Fin.sum_univ_three, loss, div_le_iff₀ (by norm_num)]
  refine max_le ?_ (max_le ?_ ?_)
  · linarith [k0 0, k0 1, k0 2]
  · linarith [k1 0, k1 1, k1 2]
  · linarith [k2 0, k2 1, k2 2]

/-- One row, for a pair of coordinates. -/
theorem row_le {i : ℕ} (hi : i < 60) {m n : ℤ} {x y δ : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (le : (m : ℝ) + n + x + y ≤ 0)
    {l : Fin 3 → ℝ} {t u : Fin 3 → ℤ} (l0 : ∀ c, 0 ≤ l c) (l1 : ∑ c, l c = 1) (ht : ∀ c, t c = m ∨ t c = m + 1) (hu : ∀ c, u c = n ∨ u c = n + 1)
    (e1 : ∀ φ : ℤ → ℝ, ∑ c, l c * φ (t c) = (1 - x) * φ m + x * φ (m + 1)) (e2 : ∀ φ : ℤ → ℝ, ∑ c, l c * φ (u c) = (1 - y) * φ n + y * φ (n + 1))
    (hq : ∑ c, l c * ((qt (-(t c + u c)).toNat : ℝ) / 1000000000000) ≤ 2 * δ) {f g : ℝ} (hf : f = (1 - x) * lv (i + 1) m + x * rv (i + 1) m) (hg : g = (1 - y) * lv (i + 1) n + y * rv (i + 1) n) :
    (if f = 0 ∨ g = 0 then 0 else loss (f + g) (2 * δ)) ≤ ∑ c, l c * corner i (t c) (u c) := by
  have nn : 0 ≤ ∑ c, l c * corner i (t c) (u c) := sum_nonneg fun c _ => mul_nonneg (l0 c) (corner_nonneg _ _ _)
  split_ifs with z
  · exact nn
  rw [not_or] at z
  -- the first entry of a row is zero
  have first : ∀ {w : ℝ} {k : ℤ}, k = -((i + 1 : ℕ) : ℤ) → w = 0 → (1 - w) * lv (i + 1) k + w * rv (i + 1) k = 0 := fun hk hw => by
    rw [hw, hk, lv, ite_eq_right (by omega), ite_eq_right (by omega), show (-((i + 1 : ℕ) : ℤ) + ((i + 1 : ℕ) : ℤ)).toNat = 0 by omega, (row hi).2.1]; simp
  have a1 : ¬ m < -((i + 1 : ℕ) : ℤ) := fun k => z.1 (by rw [hf, lv, rv, ite_eq_left k, ite_eq_left k]; ring)
  have a2 : ¬ n < -((i + 1 : ℕ) : ℤ) := fun k => z.2 (by rw [hg, lv, rv, ite_eq_left k, ite_eq_left k]; ring)
  have mn : ((m + n : ℤ) : ℝ) ≤ 0 := by push_cast; linarith
  have mn : m + n ≤ 0 := by exact_mod_cast mn
  have b1 : ¬ ((i + 1 : ℕ) : ℤ) ≤ m := fun k => z.2 (by
    have s : (m : ℝ) + n = 0 := by exact_mod_cast (by omega : m + n = 0)
    rw [hg]; exact first (by omega) (by linarith))
  have b2 : ¬ ((i + 1 : ℕ) : ℤ) ≤ n := fun k => z.1 (by
    have s : (m : ℝ) + n = 0 := by exact_mod_cast (by omega : m + n = 0)
    rw [hf]; exact first (by omega) (by linarith))
  rw [lv, rv, ite_eq_right a1, ite_eq_right a1, ite_eq_right b1, ite_eq_right b1] at hf
  rw [lv, rv, ite_eq_right a2, ite_eq_right a2, ite_eq_right b2, ite_eq_right b2] at hg
  have f' := e1 fun k => (ent (i + 1) (k + (i + 1 : ℕ)).toNat : ℝ) / mass (i + 1)
  have g' := e2 fun k => (ent (i + 1) (k + (i + 1 : ℕ)).toNat : ℝ) / mass (i + 1)
  rw [hf, hg, ← f', ← g', ← sum_add_distrib, sum_congr rfl fun c _ => (mul_add (l c) _ _).symm]
  refine (loss_convex l _ _ l0 l1 hq).trans (le_of_eq (sum_congr rfl fun c _ => ?_))
  unfold corner; rw [ite_eq_left ⟨by rcases ht c with h | h <;> omega, by rcases hu c with h | h <;> omega⟩]

/-- **The chance of a pair.** -/
theorem pair_le {r s δ : ℝ} (rs : r + s ≤ 0) (d0 : 0 ≤ δ) (d1 : δ ≤ 1 / 2) (h : cos (2 * π * δ) = -exp (r + s)) :
    ∑ i ∈ range 60, wgt i * (if frac (i + 1) r = 0 ∨ frac (i + 1) s = 0 then 0 else loss (frac (i + 1) r + frac (i + 1) s) (2 * δ)) ≤ 527 / 1000000 := by
  have fr : ∀ i, frac i r = (1 - Int.fract (r / (19 / 300))) * lv i ⌊r / (19 / 300)⌋ + Int.fract (r / (19 / 300)) * rv i ⌊r / (19 / 300)⌋ := fun _ => rfl
  have fs : ∀ i, frac i s = (1 - Int.fract (s / (19 / 300))) * lv i ⌊s / (19 / 300)⌋ + Int.fract (s / (19 / 300)) * rv i ⌊s / (19 / 300)⌋ := fun _ => rfl
  have er := Int.floor_add_fract (r / (19 / 300)); have es := Int.floor_add_fract (s / (19 / 300))
  have x0 := Int.fract_nonneg (r / (19 / 300)); have x1 := Int.fract_lt_one (r / (19 / 300))
  have y0 := Int.fract_nonneg (s / (19 / 300)); have y1 := Int.fract_lt_one (s / (19 / 300))
  generalize ⌊r / (19 / 300)⌋ = m at *
  generalize Int.fract (r / (19 / 300)) = x at *
  generalize ⌊s / (19 / 300)⌋ = n at *
  generalize Int.fract (s / (19 / 300)) = y at *
  have e : r + s = (m + n + x + y) * (19 / 300) := by field_simp at er es; linarith
  by_cases out : m < -60 ∨ n < -60
  · refine le_trans (le_of_eq (sum_eq_zero fun i hi => ?_)) (by norm_num)
    have := mem_range.1 hi
    rw [ite_eq_left, mul_zero]
    rcases out with k | k
    · left; rw [fr, lv, rv, ite_eq_left (by omega), ite_eq_left (by omega)]; ring
    · right; rw [fs, lv, rv, ite_eq_left (by omega), ite_eq_left (by omega)]; ring
  have le : (m : ℝ) + n + x + y ≤ 0 := by linarith
  obtain ⟨l, t, u, l0, l1, tu, ht, hu, e1, e2, hq⟩ := corners x0 x1 y0 y1 le (by omega) (by omega) d0 d1 (by rw [h, e])
  calc _ ≤ ∑ i ∈ range 60, wgt i * ∑ c, l c * corner i (t c) (u c) := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (row_le (mem_range.1 hi) x0 y0 le l0 l1 ht hu e1 e2 hq (fr _) (fs _)) (wgt_nonneg i)
    _ = ∑ c, l c * ∑ i ∈ range 60, wgt i * corner i (t c) (u c) := by
      simp_rw [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun c _ => sum_congr rfl fun i _ => by ring
    _ ≤ ∑ c, l c * (527 / 1000000) := sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (corner_sum (tu c)) (l0 c)
    _ = _ := by rw [← sum_mul, l1, one_mul]

/-- **The certificate of 107zm section 3**, for every finite set of rays. -/
theorem overlap_certificate : FifteenOff.Overlap := by
  intro V _ x hx u u0
  classical
  have q : ∀ {r s δ : ℝ}, 0 ≤ δ → δ ≤ 1 / 2 → cos (2 * π * δ) = -exp (r + s) → loss (1 / 4 + 1 / 4) (2 * δ) = 0 := fun {r s δ} d0 d1 h => by
    have a := angle_of_cos d0 d1 h
    have : 0 ≤ arcsin (exp (r + s)) / π := div_nonneg (arcsin_nonneg.2 (exp_pos _).le) pi_pos.le
    rw [loss, max_eq_left, zero_div]
    exact max_le (by linarith) (by norm_num)
  have sm : ∀ g : ℕ → ℝ, ∑ i : Fin 60, g i = ∑ i ∈ range 60, g i := fun g => Fin.sum_univ_eq_sum_range g 60
  refine mixture (ι := Option (Fin 60)) (fun o => o.elim wgt0 fun i => wgt i) ?_ ?_ (fun o => o.elim (fun _ => 1 / 4) fun i => frac (i + 1)) ?_ ?_ (871729 / 1000000) (527 / 1000000) (by norm_num) (by norm_num) ?_ ?_ x hx u u0
  · rintro (_ | i); exacts [by unfold wgt0; norm_num, wgt_nonneg _]
  · rw [Fintype.sum_option]; exact (congrArg (wgt0 + ·) (sm wgt)).trans wgt_sum
  · rintro (_ | i) r; exacts [by norm_num, (frac_mem i.2 r).1]
  · rintro (_ | i) r; exacts [by norm_num, (frac_mem i.2 r).2]
  · intro r; rw [Fintype.sum_option]
    exact (marginal r).trans (le_of_eq (congrArg (wgt0 * (1 / 4) + ·) (sm fun i => wgt i * frac (i + 1) r).symm))
  · intro r s δ rs d0 d1 h
    rw [Fintype.sum_option]
    have n : wgt0 * (if (1 / 4 : ℝ) = 0 ∨ (1 / 4 : ℝ) = 0 then 0 else loss (1 / 4 + 1 / 4) (2 * δ)) = 0 := by rw [q d0 d1 h]; simp
    refine le_trans (le_of_eq (congrArg₂ (· + ·) n (sm fun i => wgt i * (if frac (i + 1) r = 0 ∨ frac (i + 1) s = 0 then 0 else loss (frac (i + 1) r + frac (i + 1) s) (2 * δ))))) ?_
    beta_reduce; rw [zero_add]; exact pair_le rs d0 d1 h

end OverlapCertificate
