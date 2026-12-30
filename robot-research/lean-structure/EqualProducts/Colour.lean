import EqualProducts.Grid
/-! Sections 2 and 3: the colour of a ray outside the 133, from a test on the 133. -/
namespace EqualProducts

/-! ### The set of exponents that are chosen -/

/-- The set `P` of the text: at an integer `n` the parity bit decides between `n > 0` and `n ≤ 0`; other numbers are chosen if their residue mod 2 is in `(0, 1)`. -/
def Par (o e : ℕ) (t : ℝ) : Prop :=
  (∃ n : ℤ, (n : ℝ) = t ∧ if n % 2 = 0 then (e = 1 ↔ 0 < n) else (o = 1 ↔ 0 < n)) ∨
  ((∀ n : ℤ, (n : ℝ) ≠ t) ∧ ∃ m : ℤ, 2 * (m : ℝ) < t ∧ t < 2 * m + 1)

variable {o e : ℕ}

theorem Par_int (n : ℤ) : Par o e n ↔ if n % 2 = 0 then (e = 1 ↔ 0 < n) else (o = 1 ↔ 0 < n) := by
  constructor
  · rintro (⟨m, h, k⟩ | ⟨h, -⟩)
    · rwa [Int.cast_injective h] at k
    · exact absurd rfl (h n)
  · exact fun h => .inl ⟨n, rfl, h⟩

theorem Par_real {t : ℝ} (h : ∀ n : ℤ, (n : ℝ) ≠ t) : Par o e t ↔ ∃ m : ℤ, 2 * (m : ℝ) < t ∧ t < 2 * m + 1 := by
  constructor
  · rintro (⟨m, k, -⟩ | ⟨-, k⟩)
    · exact absurd k (h m)
    · exact k
  · exact fun k => .inr ⟨h, k⟩

theorem half {t : ℝ} (h : ∀ n : ℤ, (n : ℝ) ≠ t) :
    ∃ m : ℤ, (2 * (m : ℝ) < t ∧ t < 2 * m + 1) ∨ (2 * (m : ℝ) + 1 < t ∧ t < 2 * m + 2) := by
  refine ⟨⌊t / 2⌋, ?_⟩
  have a := Int.floor_le (t / 2); have b := Int.lt_floor_add_one (t / 2)
  have c := h (2 * ⌊t / 2⌋); have d := h (2 * ⌊t / 2⌋ + 1)
  push_cast at c d
  rcases lt_or_gt_of_ne d with k | k
  · exact .inr ⟨k, by linarith⟩
  · exact .inl ⟨lt_of_le_of_ne (by linarith) c, k⟩

theorem half_not {t : ℝ} {m n : ℤ} (h : 2 * (m : ℝ) < t ∧ t < 2 * m + 1) (h' : 2 * (n : ℝ) + 1 < t ∧ t < 2 * n + 2) : False := by
  have a : ((2 * m : ℤ) : ℝ) < ((2 * n + 2 : ℤ) : ℝ) := by push_cast; linarith
  have b : ((2 * n + 1 : ℤ) : ℝ) < ((2 * m + 1 : ℤ) : ℝ) := by push_cast; linarith
  have a := Int.cast_lt.1 a; have b := Int.cast_lt.1 b
  omega

theorem Par_neg {t : ℝ} (h : t ≠ 0) : Par o e (-t) ↔ ¬Par o e t := by
  by_cases q : ∃ n : ℤ, (n : ℝ) = t
  · obtain ⟨n, rfl⟩ := q
    have hn : n ≠ 0 := by rintro rfl; simp at h
    rw [← Int.cast_neg, Par_int, Par_int]
    simp only [show (-n) % 2 = 0 ↔ n % 2 = 0 by omega, show 0 < -n ↔ ¬0 < n by omega]
    split_ifs <;> tauto
  · push Not at q
    have q' : ∀ n : ℤ, (n : ℝ) ≠ -t := fun n k => q (-n) (by push_cast; linarith)
    rw [Par_real q, Par_real q']
    constructor
    · rintro ⟨m, h1, h2⟩ ⟨n, h3, h4⟩
      exact half_not (n := -m - 1) ⟨h3, h4⟩ ⟨by push_cast; linarith, by push_cast; linarith⟩
    · intro k
      obtain ⟨m, h1 | h1⟩ := half q
      · exact absurd ⟨m, h1⟩ k
      · exact ⟨-m - 1, by push_cast; linarith, by push_cast; linarith⟩

theorem Par_two {t : ℝ} (h : ∀ n : ℤ, (n : ℝ) = t → n < 0 ∨ 2 < n) : Par o e (2 - t) ↔ ¬Par o e t := by
  by_cases q : ∃ n : ℤ, (n : ℝ) = t
  · obtain ⟨n, rfl⟩ := q
    have hn := h n rfl
    rw [show (2 : ℝ) - n = ((2 - n : ℤ) : ℝ) by push_cast; ring, Par_int, Par_int]
    simp only [show (2 - n) % 2 = 0 ↔ n % 2 = 0 by omega, show 0 < 2 - n ↔ ¬0 < n by omega]
    split_ifs <;> tauto
  · push Not at q
    have q' : ∀ n : ℤ, (n : ℝ) ≠ 2 - t := fun n k => q (2 - n) (by push_cast; linarith)
    rw [Par_real q, Par_real q']
    constructor
    · rintro ⟨m, h1, h2⟩ ⟨n, h3, h4⟩
      exact half_not (n := -m) ⟨h3, h4⟩ ⟨by push_cast; linarith, by push_cast; linarith⟩
    · intro k
      obtain ⟨m, h1 | h1⟩ := half q
      · exact absurd ⟨m, h1⟩ k
      · exact ⟨-m, by push_cast; linarith, by push_cast; linarith⟩

/-- `t` is no integer from `k` to `l`. -/
def Far (k l : ℤ) (t : ℝ) : Prop := ∀ n : ℤ, (n : ℝ) = t → n < k ∨ l < n
theorem Far.neg {k l : ℤ} {t : ℝ} (h : Far k l t) : Far (-l) (-k) (-t) := by
  intro n hn; have := h (-n) (by push_cast; linarith); omega
theorem Far.mono {k l k' l' : ℤ} {t : ℝ} (h : Far k l t) (h1 : k ≤ k') (h2 : l' ≤ l) : Far k' l' t := by
  intro n hn; have := h n hn; omega
theorem Far.two {k l : ℤ} {t : ℝ} (h : Far k l t) : Far (2 - l) (2 - k) (2 - t) := by
  intro n hn; have := h (2 - n) (by push_cast; linarith); omega
theorem Far.ne {k l : ℤ} {t : ℝ} (h : Far k l t) (n : ℤ) (h1 : k ≤ n) (h2 : n ≤ l) : t ≠ n := by
  intro e; have := h n e.symm; omega

/-! ### Which vectors are among the 133 -/

theorem G_ax {v : R3} {i : Fin 3} (h : Ax i v) : G v i.val := by
  obtain ⟨c1, c2⟩ := axis_ray i
  have z : ∀ l, v l = 0 ↔ cab i.val l = 0 := by
    intro l; by_cases q : l = i
    · subst q; simp [h.1, c1]
    · simp [h.2 l q, c2 l q]
  refine G.intro (j := i) (by omega) z h.1 (fun l hl => ?_) (fun l hl => ?_)
  all_goals
    have : l = i := by by_contra q; exact hl (h.2 l q)
    subst this
  · rw [(ex_zero_iff h.1 h.1).2 rfl]; simp
  · simp [mul_self_pos.2 h.1]

theorem beq_sign {x y : Bool} {p : Prop} [Decidable p] (h : (x == y) = decide p) : p ↔ x = y := by
  by_cases q : p <;> simp_all

theorem G_pl {v : R3} {i j k : Fin 3} (d : D i j k) (h : Pl i v) {m : ℤ} (e : ex v j k = m) (h1 : -4 ≤ m) (h2 : m ≤ 4) :
    ∃ n, G v n := by
  have main : ∀ j k, D i j k → ∀ m : ℤ, ex v j k = m → 0 ≤ m → m ≤ 4 → ∃ n, G v n := by
    intro j k d m e h1 h2
    have vj := h.2 j d.1.symm; have vk := h.2 k d.2.1.symm
    obtain ⟨n, hn, c1, c2, c3, c4⟩ := plane_ray i j k d m.toNat (by omega) (decide (0 < v j * v k))
    refine ⟨n, G.intro (j := k) hn (fun l => ?_) vk (fun l hl => ?_) (fun l hl => ?_)⟩
    · rcases d.cov l with rfl | rfl | rfl
      · simp [h.1, c1]
      · simp [vj, c2]
      · simp [vk, c3]
    · rcases d.cov l with rfl | rfl | rfl
      · exact absurd h.1 hl
      · rw [e, c2, c3]; congr 1; push_cast; omega
      · rw [(ex_zero_iff vk vk).2 rfl]; simp
    · rcases d.cov l with rfl | rfl | rfl
      · exact absurd h.1 hl
      · exact beq_sign c4
      · simp [mul_self_pos.2 vk]
  rcases le_total 0 m with q | q
  · exact main j k d m e q h2
  · exact main k j d.s (-m) (by rw [ex_swap (h.2 j d.1.symm) (h.2 k d.2.1.symm), e]; push_cast; rfl) (by omega) (by omega)

theorem G_in {v : R3} {i j : Fin 3} (hj : j ≠ i) (h : InI i v) {m : ℤ} (e : ex v i j = m) (h1 : -2 ≤ m) (h2 : m ≤ 4) :
    ∃ n, G v n := by
  obtain ⟨k, d⟩ := ex_D2 hj.symm
  obtain ⟨n, hn, c1, c2, c3, c4, c5, c6⟩ := interior_ray i j k d (m + 2).toNat (by omega) (decide (0 < v i * v j)) (decide (0 < v k * v j))
  refine ⟨n, G.intro (j := j) hn (fun l => ?_) (h.1 j) (fun l hl => ?_) (fun l hl => ?_)⟩
  · have := h.1 l
    rcases d.cov l with rfl | rfl | rfl
    · simp [this, c3]
    · simp [this, c4]
    · simp [this, c2, c4]
  · rcases d.cov l with rfl | rfl | rfl
    · rw [e]; congr 1; omega
    · rw [(ex_zero_iff (h.1 _) (h.1 _)).2 rfl]; simp
    · rw [(ex_zero_iff (h.1 _) (h.1 _)).2 (h.2 l j d.2.1.symm hj), c2]; simp
  · rcases d.cov l with rfl | rfl | rfl
    · exact beq_sign c5
    · simp [mul_self_pos.2 (h.1 l)]
    · exact beq_sign c6

theorem G.unique {v : R3} {n m : ℕ} (h : G v n) (h' : G v m) : n = m := by
  apply ray_unique h.1 h'.1
  · intro i; rw [← h.zero, h'.zero]
  · intro i j hi hj
    have hi' := (h'.zero i).not.1 ((h.zero i).not.2 hi)
    have hj' := (h'.zero j).not.1 ((h.zero j).not.2 hj)
    refine ⟨?_, by rw [← h.sign hi hj, h'.sign hi' hj']⟩
    have := (h.ex hi hj).symm.trans (h'.ex hi' hj')
    have := Int.cast_injective this; omega

/-! ### The colour -/

section
variable (a : ℕ) (A : Fin 3) (o e : ℕ)

/-- The diagonal of plane `i` orthogonal to `v` is selected. -/
def DS (i : Fin 3) (v : R3) : Prop := ∃ n, n < 133 ∧ bit a n = true ∧ cab n i = 0 ∧ dot (gvec n) v = 0

/-- The rays selected: on the 133 as in the test, elsewhere by the rules of sections 2 and 3. -/
def sel (v : R3) : Prop := (∃ n, G v n ∧ bit a n = true) ∨ (¬(∃ n, G v n) ∧
  ((∃ i k, D i A k ∧ Pl i v ∧ Par o e (ex v A k)) ∨
   (∃ i j, j ≠ i ∧ InI i v ∧ ¬DS a i v ∧ ((i = A ∧ Par o e (ex v i j)) ∨ (i ≠ A ∧ Par o e (-ex v i j))))))
end

variable {a : ℕ} {A : Fin 3}

theorem sel_grid {v : R3} {n : ℕ} (h : G v n) : sel a A o e v ↔ bit a n = true := by
  constructor
  · rintro (⟨m, h1, h2⟩ | ⟨h1, -⟩)
    · rwa [h.unique h1]
    · exact absurd ⟨n, h⟩ h1
  · exact fun k => .inl ⟨n, h, k⟩

theorem sel_ax (va : valid a A o e = true) {v : R3} {i : Fin 3} (h : Ax i v) : sel a A o e v ↔ i = A := by
  rw [sel_grid (G_ax h)]
  simp only [valid, cnd, Nat.beq_eq] at va
  have k : bit (Nat.land a 7) i.val = true ↔ A.val = i.val := by rw [va.1, bit_one]
  rw [bit_land] at k
  have : bit 7 i.val = true := (by decide +kernel : ∀ i : Fin 3, bit 7 i.val = true) i
  constructor
  · intro q; exact Fin.ext (k.1 ⟨q, this⟩).symm
  · rintro rfl; exact (k.2 rfl).1

theorem not_pl_in {v : R3} {i : Fin 3} (h : Pl i v) (h' : In v) : False := h' i h.1
theorem pl_eq {v : R3} {i j : Fin 3} (h : Pl i v) (h' : Pl j v) : i = j := by
  by_contra q; exact h'.2 i q h.1

/-- The rule for the plane rays in the 133 and outside. -/
theorem rule_grid (va : valid a A o e = true) (ho : o < 2) (he : e < 2) {v : R3} {n : ℕ} (g : G v n) {i j k : Fin 3} (d : D i j k)
    (h : Pl i v) (f : Far (-2) 2 (ex v j k)) :
    (i = A → ¬bit a n = true) ∧ (j = A → (bit a n = true ↔ Par o e (ex v j k))) := by
  have ci := (g.zero i).1 h.1
  have cj := (g.zero j).not.1 (h.2 j d.1.symm); have ck := (g.zero k).not.1 (h.2 k d.2.1.symm)
  have e1 := g.ex cj ck
  have f1 := f _ e1.symm
  rw [e1, Par_int]
  simp only [valid, cnd, Nat.beq_eq] at va
  have t3 : ∀ {x}, bit L3 n = true → (bit (M3 A o) n = x) → (bit a n = x) := by
    intro x h1 h2; rw [← va.2.1] at h2; rw [← h2, Bool.eq_iff_iff, bit_land]; simp [h1]
  have t4 : ∀ {x}, bit L4 n = true → (bit (M4 A e) n = x) → (bit a n = x) := by
    intro x h1 h2; rw [← va.2.2] at h2; rw [← h2, Bool.eq_iff_iff, bit_land]; simp [h1]
  have fin : ∀ {b : Bool} {x : ℕ}, (b == Nat.beq x 1) = true → (b = true ↔ x = 1) := by
    intro b x h; rw [← Nat.beq_eq]; cases b <;> cases q : Nat.beq x 1 <;> simp_all
  have fin0 : ∀ {b : Bool} {x : ℕ}, (b == Nat.beq x 0) = true → (b = true ↔ x = 0) := by
    intro b x h; rw [← Nat.beq_eq]; cases b <;> cases q : Nat.beq x 0 <;> simp_all
  have o2 : ∀ {M : ℕ → ℕ → ℕ} {i j k : Fin 3} {o : ℕ}, o < 2 → ruleAt M 0 n i j k = true → ruleAt M 1 n i j k = true → ruleAt M o n i j k = true := by
    intro M i j k o h h0 h1
    rcases (by omega : o = 0 ∨ o = 1) with rfl | rfl <;> assumption
  have big : cab n k + 3 ≤ cab n j ∨ cab n j + 3 ≤ cab n k := by omega
  rcases big with b | b
  · have r := ray_rule n g.1 i j k d ⟨ci, ck, b⟩
    simp only [ruleOK, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at r
    rcases r with ⟨⟨⟨r1, r2⟩, r3⟩, r4⟩ | ⟨⟨⟨r1, r2⟩, r3⟩, r4⟩
    · have r := o2 ho r3 r4
      simp only [ruleAt, Bool.and_eq_true, Bool.not_eq_true'] at r
      constructor
      · rintro rfl; rw [t3 r2 r.1.1]; simp
      · rintro rfl
        rw [t3 r2 rfl, fin r.1.2, ite_eq_right (by omega)]; constructor <;> intro <;> omega
    · have r := o2 he r3 r4
      simp only [ruleAt, Bool.and_eq_true, Bool.not_eq_true'] at r
      constructor
      · rintro rfl; rw [t4 r2 r.1.1]; simp
      · rintro rfl
        have : 0 < ((cab n j : ℤ) - (cab n k : ℤ)) := by omega
        rw [t4 r2 rfl, fin r.1.2, ite_eq_left (by omega)]; tauto
  · have r := ray_rule n g.1 i k j d.s ⟨ci, cj, b⟩
    simp only [ruleOK, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at r
    rcases r with ⟨⟨⟨r1, r2⟩, r3⟩, r4⟩ | ⟨⟨⟨r1, r2⟩, r3⟩, r4⟩
    · have r := o2 ho r3 r4
      simp only [ruleAt, Bool.and_eq_true, Bool.not_eq_true'] at r
      constructor
      · rintro rfl; rw [t3 r2 r.1.1]; simp
      · rintro rfl
        have : ¬0 < ((cab n j : ℤ) - (cab n k : ℤ)) := by omega
        rw [t3 r2 rfl, fin0 r.2, ite_eq_right (by omega)]
        simp only [this, iff_false]; omega
    · have r := o2 he r3 r4
      simp only [ruleAt, Bool.and_eq_true, Bool.not_eq_true'] at r
      constructor
      · rintro rfl; rw [t4 r2 r.1.1]; simp
      · rintro rfl
        have : ¬0 < ((cab n j : ℤ) - (cab n k : ℤ)) := by omega
        rw [t4 r2 rfl, fin0 r.2, ite_eq_left (by omega)]
        simp only [this, iff_false]; omega

/-- **Plane rays in the plane `A`** are not selected (large or noninteger level). -/
theorem sel_plA (va : valid a A o e = true) (ho : o < 2) (he : e < 2) {v : R3} {j k : Fin 3} (d : D A j k)
    (h : Pl A v) (f : Far (-2) 2 (ex v j k)) : ¬sel a A o e v := by
  by_cases g : ∃ n, G v n
  · obtain ⟨n, g⟩ := g
    rw [sel_grid g]; exact (rule_grid va ho he g d h f).1 rfl
  · rintro (q | ⟨-, ⟨i, k, d', h', -⟩ | ⟨i, j, -, h', -⟩⟩)
    · obtain ⟨n, hn, -⟩ := q; exact g ⟨n, hn⟩
    · exact d'.1 (pl_eq h' h)
    · exact not_pl_in h h'.1

/-- **Plane rays outside the plane `A`**: selected iff the exponent of the coordinate `A` is in `P`. -/
theorem sel_pl (va : valid a A o e = true) (ho : o < 2) (he : e < 2) {v : R3} {i k : Fin 3} (d : D i A k)
    (h : Pl i v) (f : Far (-2) 2 (ex v A k)) : sel a A o e v ↔ Par o e (ex v A k) := by
  by_cases g : ∃ n, G v n
  · obtain ⟨n, g⟩ := g
    rw [sel_grid g]; exact (rule_grid va ho he g d h f).2 rfl
  · constructor
    · rintro (q | ⟨-, ⟨i', k', d', h', p⟩ | ⟨i, j, -, h', -⟩⟩)
      · obtain ⟨n, hn, -⟩ := q; exact absurd ⟨n, hn⟩ g
      · have := pl_eq h h'; subst this
        have : k' = k := by
          rcases d.cov k' with x | x | x
          · exact absurd x.symm d'.2.1
          · exact absurd x.symm d'.2.2
          · exact x
        rwa [this] at p
      · exact (not_pl_in h h'.1).elim
    · exact fun p => .inr ⟨g, .inl ⟨i, k, d, h, p⟩⟩

theorem far_not_grid {v : R3} {i j : Fin 3} (hj : j ≠ i) (h : InI i v) (f : Far (-2) 4 (ex v i j)) : ¬∃ n, G v n := by
  rintro ⟨n, g⟩
  obtain ⟨k, d⟩ := ex_D2 hj.symm
  have ci := (g.zero i).not.1 (h.1 i); have cj := (g.zero j).not.1 (h.1 j); have ck := (g.zero k).not.1 (h.1 k)
  have e0 := (ex_zero_iff (h.1 k) (h.1 j)).2 (h.2 k j d.2.1.symm hj)
  rw [g.ex ck cj] at e0
  have e0 : ((cab n k : ℤ) - (cab n j : ℤ)) = 0 := by exact_mod_cast e0
  have r := (ray_range n g.1 i j k d).2 ci cj (by omega)
  have := f _ (g.ex ci cj).symm
  omega

/-- **Interiors**: not selected if the common diagonal is; otherwise by the exponent. -/
theorem sel_in {v : R3} {i j : Fin 3} (hj : j ≠ i) (h : InI i v) (f : Far (-2) 4 (ex v i j)) :
    sel a A o e v ↔ ¬DS a i v ∧ ((i = A ∧ Par o e (ex v i j)) ∨ (i ≠ A ∧ Par o e (-ex v i j))) := by
  have g := far_not_grid hj h f
  constructor
  · rintro (q | ⟨-, ⟨i', k', d', h', p⟩ | ⟨i', j', hj', h', p⟩⟩)
    · obtain ⟨n, hn, -⟩ := q; exact absurd ⟨n, hn⟩ g
    · exact (not_pl_in h' h.1).elim
    · have : i' = i := by
        by_contra q
        apply f.ne 0 (by norm_num) (by norm_num)
        rw [Int.cast_zero, ex_zero_iff (h.1 i) (h.1 j)]
        obtain ⟨k, d⟩ := ex_D2 q
        -- `k` is different from both
        rw [h'.2 i k (Ne.symm q) d.2.1.symm]
        exact h.2 k j d.2.2.symm hj
      subst this
      rwa [h.ex_eq hj hj']
  · exact fun p => .inr ⟨g, .inr ⟨i, j, hj, h, p⟩⟩

end EqualProducts
