import FrameCover.Statement

/-! # One base in a frame: matching the missing labels to the gaps, the single gap (062, sections 1 and 2) -/

open scoped InnerProductSpace
open TriangleRules

namespace FrameCover

/-! ### Coordinates -/

variable {e : Fin 3 → E}

lemma inner_sum (he : Orthonormal ℝ e) (u w : E) :
    ⟪u, w⟫_ℝ = ⟪u, e 0⟫_ℝ * ⟪w, e 0⟫_ℝ + ⟪u, e 1⟫_ℝ * ⟪w, e 1⟫_ℝ + ⟪u, e 2⟫_ℝ * ⟪w, e 2⟫_ℝ :=
  StarBases.norm_sq_frame (he.1 0) (he.1 1) (he.1 2) (he.2 (by decide)) (he.2 (by decide)) (he.2 (by decide)) u w

lemma ab_nonneg (e : Fin 3 → E) (u : E) (i : Fin 3) : 0 ≤ ab e u i := by unfold ab; positivity

lemma ab_sq (e : Fin 3 → E) (u : E) (i : Fin 3) : ab e u i ^ 2 = ⟪u, e i⟫_ℝ ^ 2 / ‖u‖ ^ 2 := by
  unfold ab; rw [div_pow, sq_abs]

/-- The unit vector on the ray. -/
noncomputable def nz (u : E) : E := ‖u‖⁻¹ • u

lemma nz_norm {u : E} (h : u ≠ 0) : ‖nz u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) h

lemma ab_nz (e : Fin 3 → E) (u : E) (i : Fin 3) : ab e u i = |⟪nz u, e i⟫_ℝ| := by
  unfold ab nz; rw [real_inner_smul_left, abs_mul, abs_of_nonneg (inv_nonneg.2 (norm_nonneg u))]; ring

lemma ab_nz_sq (e : Fin 3 → E) (u : E) (i : Fin 3) : ab e u i ^ 2 = ⟪nz u, e i⟫_ℝ ^ 2 := by rw [ab_nz, sq_abs]

lemma nz_orth {u w : E} (h : ⟪u, w⟫_ℝ = 0) : ⟪nz u, nz w⟫_ℝ = 0 := by
  unfold nz; rw [real_inner_smul_left, real_inner_smul_right, h]; simp

/-- Three different indices. -/
def D3 (i j k : Fin 3) : Prop := i ≠ j ∧ i ≠ k ∧ j ≠ k

lemma D3.sum {i j k : Fin 3} (h : D3 i j k) (f : Fin 3 → ℝ) : f i + f j + f k = f 0 + f 1 + f 2 := by
  revert h; unfold D3; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> ring

lemma D3.all {i j k : Fin 3} (h : D3 i j k) (l : Fin 3) : l = i ∨ l = j ∨ l = k := by
  revert h l; revert i j k; unfold D3; decide

lemma ex_D3 (i : Fin 3) : ∃ j k, D3 i j k := by revert i; unfold D3; decide

lemma ex_D3' {i j : Fin 3} (h : i ≠ j) : ∃ k, D3 i j k := by revert i j; unfold D3; decide

lemma row_sum (he : Orthonormal ℝ e) {u : E} (hu : u ≠ 0) {i j k : Fin 3} (d : D3 i j k) :
    ab e u i ^ 2 + ab e u j ^ 2 + ab e u k ^ 2 = 1 := by
  rw [d.sum fun i => ab e u i ^ 2]
  simp only [ab_nz_sq]
  have := inner_sum he (nz u) (nz u)
  rw [real_inner_self_eq_norm_sq, nz_norm hu] at this
  nlinarith

/-- An orthogonal triple of nonzero vectors, numbered. -/
structure Tri (y : Fin 3 → E) : Prop where
  ne : ∀ i, y i ≠ 0
  orth : ∀ i j, i ≠ j → ⟪y i, y j⟫_ℝ = 0

lemma Tri.on {y : Fin 3 → E} (h : Tri y) : Orthonormal ℝ fun i => nz (y i) :=
  ⟨fun i => nz_norm (h.ne i), fun i j hij => nz_orth (h.orth i j hij)⟩

lemma col_sum (he : Orthonormal ℝ e) {y : Fin 3 → E} (h : Tri y) {i j k : Fin 3} (d : D3 i j k) (l : Fin 3) :
    ab e (y i) l ^ 2 + ab e (y j) l ^ 2 + ab e (y k) l ^ 2 = 1 := by
  rw [d.sum fun i => ab e (y i) l ^ 2]
  simp only [ab_nz_sq]
  have := inner_sum h.on (e l) (e l)
  rw [real_inner_self_eq_norm_sq, he.1 l] at this
  simp only [real_inner_comm (e l)] at this ⊢
  nlinarith

/-! ### Inequality (1) -/

lemma one_iff (c : Fin 3 → ℝ) {i j k : Fin 3} (d : D3 i j k) :
    One c i ↔ 1 < 2 * c i + √((1 - 2 * c j ^ 2) * (1 - 2 * c k ^ 2)) := by
  revert d; unfold D3 One
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;>
    rw [mul_comm (1 - 2 * _ ^ 2) (1 - 2 * _ ^ 2)]

lemma oneW_iff (c : Fin 3 → ℝ) {i j k : Fin 3} (d : D3 i j k) :
    OneW c i ↔ 1 ≤ 2 * c i + √((1 - 2 * c j ^ 2) * (1 - 2 * c k ^ 2)) := by
  revert d; unfold D3 OneW
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;>
    rw [mul_comm (1 - 2 * _ ^ 2) (1 - 2 * _ ^ 2)]

lemma One.weak {c : Fin 3 → ℝ} {i : Fin 3} (h : One c i) : OneW c i := le_of_lt h

lemma one_of_half {c : Fin 3 → ℝ} {i : Fin 3} (h0 : 0 ≤ c i) (h : 1 / 4 < c i ^ 2) : One c i := by
  unfold One
  have : 1 / 2 < c i := by nlinarith
  have := Real.sqrt_nonneg ((1 - 2 * c (i + 1) ^ 2) * (1 - 2 * c (i + 2) ^ 2))
  linarith

/-- The arithmetic-geometric step: `2 t + t² ≥ 1`, with equality only if the two other squares are equal. -/
lemma oneW_low {c : Fin 3 → ℝ} (g : Gp c) {i j k : Fin 3} (d : D3 i j k) (h0 : 0 ≤ c i)
    (hs : c i ^ 2 + c j ^ 2 + c k ^ 2 = 1) (h : OneW c i) : √2 - 1 ≤ c i ∧ (c i = √2 - 1 → c j ^ 2 = c k ^ 2) := by
  rw [oneW_iff c d] at h
  have gj := g j; have gk := g k
  have s2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have s0 := Real.sqrt_nonneg 2
  set Q := (1 - 2 * c j ^ 2) * (1 - 2 * c k ^ 2)
  have q0 : 0 ≤ Q := mul_nonneg (by linarith) (by linarith)
  have q1 := Real.sq_sqrt q0
  have q2 := Real.sqrt_nonneg Q
  have e : (c i ^ 2) ^ 2 = Q + (c j ^ 2 - c k ^ 2) ^ 2 := by
    have : c i ^ 2 = 1 - c j ^ 2 - c k ^ 2 := by linarith
    rw [this]; simp only [Q]; ring
  have q3 : √Q ≤ c i ^ 2 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (c j ^ 2 - c k ^ 2)]⟩
  have l : √2 - 1 ≤ c i := by nlinarith
  refine ⟨l, fun h' => ?_⟩
  have : √Q = c i ^ 2 := le_antisymm q3 (by rw [h'] at h ⊢; nlinarith)
  rw [← this, q1] at e
  have : (c j ^ 2 - c k ^ 2) ^ 2 = 0 := by linarith
  have := pow_eq_zero_iff two_ne_zero |>.1 this
  linarith

lemma one_low {c : Fin 3 → ℝ} (g : Gp c) {i j k : Fin 3} (d : D3 i j k) (h0 : 0 ≤ c i)
    (hs : c i ^ 2 + c j ^ 2 + c k ^ 2 = 1) (h : One c i) : √2 - 1 < c i := by
  obtain ⟨a, b⟩ := oneW_low g d h0 hs h.weak
  refine a.lt_of_ne fun h' => ?_
  have b := b h'.symm
  rw [one_iff c d, b] at h
  have gk := g k
  rw [← sq, Real.sqrt_sq (by linarith)] at h
  have s2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have : c i ^ 2 = 3 - 2 * √2 := by rw [← h']; nlinarith
  linarith

/-- **The determinant step.**  Two members of a base have (weakly) the labels `j` and `k`: the third one satisfies the weak form of (1) for
the remaining index. -/
lemma det_step (he : Orthonormal ℝ e) {y : Fin 3 → E} (h : Tri y) {i j k : Fin 3} (d : D3 i j k) {a b c : Fin 3} (d' : D3 a b c)
    (hb : 1 / 2 ≤ ab e (y b) j ^ 2) (hc : 1 / 2 ≤ ab e (y c) k ^ 2) :
    OneW (ab e (y a)) i ∧ (1 / 2 < ab e (y b) j ^ 2 → 1 / 2 < ab e (y c) k ^ 2 → One (ab e (y a)) i) := by
  rw [oneW_iff _ d, one_iff _ d]
  have ci := col_sum he h d' i; have cj := col_sum he h d' j; have ck := col_sum he h d' k
  have rb := row_sum he (h.ne b) d; have rc := row_sum he (h.ne c) d
  have o := inner_sum he (nz (y b)) (nz (y c))
  rw [nz_orth (h.orth b c d'.2.2), ← d.sum fun i => ⟪nz (y b), e i⟫_ℝ * ⟪nz (y c), e i⟫_ℝ] at o
  have na := ab_nonneg e (y a) i
  simp only [ab_nz_sq] at *
  rw [ab_nz] at *
  set X := ⟪nz (y a), e i⟫_ℝ
  set xj := ⟪nz (y a), e j⟫_ℝ
  set xk := ⟪nz (y a), e k⟫_ℝ
  set bi := ⟪nz (y b), e i⟫_ℝ
  set bj := ⟪nz (y b), e j⟫_ℝ
  set bk := ⟪nz (y b), e k⟫_ℝ
  set ci' := ⟪nz (y c), e i⟫_ℝ
  set cj' := ⟪nz (y c), e j⟫_ℝ
  set ck' := ⟪nz (y c), e k⟫_ℝ
  have e1 : X ^ 2 = (bj * ck' - bk * cj') ^ 2 := by
    have : (bj * ck' - bk * cj') ^ 2 = (bj ^ 2 + bk ^ 2) * (cj' ^ 2 + ck' ^ 2) - (bj * cj' + bk * ck') ^ 2 := by ring
    rw [this, show bj * cj' + bk * ck' = -(bi * ci') by linarith, show bj ^ 2 + bk ^ 2 = 1 - bi ^ 2 by linarith,
      show cj' ^ 2 + ck' ^ 2 = 1 - ci' ^ 2 by linarith]
    nlinarith
  have e2 : |bj * ck'| - |bk * cj'| ≤ |X| := by
    rw [(sq_eq_sq_iff_abs_eq_abs _ _).1 e1]; exact abs_sub_abs_le_abs_sub _ _
  have e3 : 2 * |bk * cj'| ≤ √((1 - 2 * xj ^ 2) * (1 - 2 * xk ^ 2)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, sq_abs]
    have p1 : 2 * cj' ^ 2 ≤ 1 - 2 * xj ^ 2 := by linarith
    have p2 : 2 * bk ^ 2 ≤ 1 - 2 * xk ^ 2 := by linarith
    have := mul_le_mul p1 p2 (by positivity) (le_trans (by positivity) p1)
    nlinarith
  constructor
  · have : 1 / 2 ≤ |bj * ck'| := by
      refine (le_abs_self _).trans (sq_le_sq.1 ?_)
      have := mul_le_mul hb hc (by norm_num) (sq_nonneg _)
      nlinarith
    linarith
  · intro hb' hc'
    have : 1 / 2 < |bj * ck'| := by
      refine (le_abs_self _).trans_lt (sq_lt_sq.1 ?_)
      have := mul_lt_mul'' hb' hc' (by norm_num) (by norm_num)
      nlinarith
    linarith

/-! ### The matching in one base -/

lemma perm_of {i j k a b c : Fin 3} (d : D3 i j k) (d' : D3 a b c) : ∃ σ : Equiv.Perm (Fin 3), σ i = a ∧ σ j = b ∧ σ k = c := by
  have p : ∀ a b c : Fin 3, (a ≠ b ∧ a ≠ c ∧ b ≠ c) → ∃ σ : Equiv.Perm (Fin 3), σ 0 = a ∧ σ 1 = b ∧ σ 2 = c := by decide +kernel
  obtain ⟨σ, rfl, rfl, rfl⟩ := p i j k d
  obtain ⟨τ, rfl, rfl, rfl⟩ := p a b c d'
  exact ⟨σ.symm.trans τ, by simp, by simp, by simp⟩

/-- **The matching** (062, section 1).  A base in a frame for which none of its squares is `1/2`: one can assign to the three labels the
three rays of the base, one to one, so that each label goes to the ray that has it, or, if it is missing, to a gap with
inequality (1). -/
theorem matching (he : Orthonormal ℝ e) {y : Fin 3 → E} (h : Tri y) (hg : ∀ a i, ab e (y a) i ^ 2 ≠ 1 / 2) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, Label e (y (σ i)) i ∨
      (∀ a, ¬Label e (y a) i) ∧ Gp (ab e (y (σ i))) ∧ One (ab e (y (σ i))) i := by
  have r := fun a {i j k} (d : D3 i j k) => row_sum he (h.ne a) d
  have c := fun {a b c} (d : D3 a b c) i => col_sum he h d i
  have nn : ∀ a i, 0 ≤ ab e (y a) i ^ 2 := fun a i => sq_nonneg _
  have lo : ∀ a i, ¬Label e (y a) i → ab e (y a) i ^ 2 < 1 / 2 := fun a i n => lt_of_le_of_ne (not_lt.1 n) (hg a i)
  have H : ∀ a i, 1 / 4 < ab e (y a) i ^ 2 → One (ab e (y a)) i := fun a i q => one_of_half (ab_nonneg _ _ _) q
  -- in a row or column, if one square is below 1/2 then another one is above 1/4
  have hr : ∀ a {i j k}, D3 i j k → ¬Label e (y a) i → 1 / 4 < ab e (y a) j ^ 2 ∨ 1 / 4 < ab e (y a) k ^ 2 := by
    intro a i j k d n; by_contra! q; have := r a d; have := lo a i n; linarith
  have hc : ∀ i {a b c'}, D3 a b c' → ¬Label e (y a) i → 1 / 4 < ab e (y b) i ^ 2 ∨ 1 / 4 < ab e (y c') i ^ 2 := by
    intro i a b c' d n; by_contra! q; have := c d i; have := lo a i n; linarith
  -- a label excludes others in its row and column
  have xr : ∀ a i j, i ≠ j → Label e (y a) i → ¬Label e (y a) j := by
    intro a i j ij l l'; obtain ⟨k, d⟩ := ex_D3' ij; have := r a d; have := nn a k; unfold Label at l l'; linarith
  have xc : ∀ i a b, a ≠ b → Label e (y a) i → ¬Label e (y b) i := by
    intro i a b ij l l'; obtain ⟨k, d⟩ := ex_D3' ij; have := c d i; have := nn k i; unfold Label at l l'; linarith
  by_cases h0 : ∃ a i, Label e (y a) i
  · obtain ⟨a, i, hl⟩ := h0
    obtain ⟨b, c', d'⟩ := ex_D3 a
    obtain ⟨j, k, d⟩ := ex_D3 i
    by_cases h1 : ∃ b' j', b' ≠ a ∧ Label e (y b') j'
    · -- two labels: the determinant
      obtain ⟨b', j', nb, hl'⟩ := h1
      have ij : i ≠ j' := by rintro rfl; exact xc _ _ _ nb hl' hl
      obtain ⟨k', d2⟩ := ex_D3' ij
      obtain ⟨c2, d2'⟩ := ex_D3' nb.symm
      obtain ⟨σ, s1, s2, s3⟩ := perm_of d2 d2'
      refine ⟨σ, fun l => ?_⟩
      rcases d2.all l with rfl | rfl | rfl
      · left; rwa [s1]
      · left; rwa [s2]
      · rw [s3]
        by_cases h3 : Label e (y c2) l
        · exact .inl h3
        refine .inr ⟨fun m => ?_, fun m => lo _ _ ?_, ?_⟩
        · rcases d2'.all m with rfl | rfl | rfl
          · exact xr _ _ _ d2.2.1 hl
          · exact xr _ _ _ d2.2.2 hl'
          · exact h3
        · rcases d2.all m with rfl | rfl | rfl
          · exact xc _ _ _ d2'.2.1 hl
          · exact xc _ _ _ d2'.2.2 hl'
          · exact h3
        · exact (det_step he h (i := l) (j := i) (k := j') ⟨d2.2.1.symm, d2.2.2.symm, d2.1⟩ (a := c2) (b := a) (c := b')
            ⟨d2'.2.1.symm, d2'.2.2.symm, d2'.1⟩ hl.le hl'.le).2 hl hl'
    · -- one label
      push Not at h1
      have g : ∀ b', b' ≠ a → Gp (ab e (y b')) := fun b' hb' l => lo _ _ (h1 b' l hb')
      have ms : ∀ l, l ≠ i → ∀ m, ¬Label e (y m) l := fun l hl' m => by
        by_cases q : m = a
        · subst q; exact xr _ _ _ hl'.symm hl
        · exact h1 m l q
      have fin : ∀ b c', D3 a b c' → 1 / 4 < ab e (y b) j ^ 2 → 1 / 4 < ab e (y c') k ^ 2 → ∃ σ : Equiv.Perm (Fin 3), ∀ i, Label e (y (σ i)) i ∨
          (∀ a, ¬Label e (y a) i) ∧ Gp (ab e (y (σ i))) ∧ One (ab e (y (σ i))) i := by
        intro b c' d' q1 q2
        obtain ⟨σ, s1, s2, s3⟩ := perm_of d d'
        refine ⟨σ, fun l => ?_⟩
        rcases d.all l with rfl | rfl | rfl
        · left; rwa [s1]
        · right; rw [s2]; exact ⟨ms _ d.1.symm, g _ d'.1.symm, H _ _ q1⟩
        · right; rw [s3]; exact ⟨ms _ d.2.1.symm, g _ d'.2.1.symm, H _ _ q2⟩
      have a1 := hr b d (h1 b i d'.1.symm)
      have a2 := hr c' d (h1 c' i d'.2.1.symm)
      have a3 := hc j d' (ms j d.1.symm a)
      have a4 := hc k d' (ms k d.2.1.symm a)
      by_cases q : 1 / 4 < ab e (y b) j ^ 2 ∧ 1 / 4 < ab e (y c') k ^ 2
      · exact fin b c' d' q.1 q.2
      · exact fin c' b ⟨d'.2.1, d'.1, d'.2.2.symm⟩ (by tauto) (by tauto)
  · push Not at h0
    have g : ∀ b', Gp (ab e (y b')) := fun b' l => lo _ _ (h0 b' l)
    have fin : ∀ a b c', D3 a b c' → 1 / 4 < ab e (y a) 0 ^ 2 → 1 / 4 < ab e (y b) 1 ^ 2 → 1 / 4 < ab e (y c') 2 ^ 2 →
        ∃ σ : Equiv.Perm (Fin 3), ∀ i, Label e (y (σ i)) i ∨
          (∀ a, ¬Label e (y a) i) ∧ Gp (ab e (y (σ i))) ∧ One (ab e (y (σ i))) i := by
      intro a b c' d' q1 q2 q3
      obtain ⟨σ, s1, s2, s3⟩ := perm_of (i := 0) (j := 1) (k := 2) (by unfold D3; decide) d'
      refine ⟨σ, fun l => .inr ⟨fun m => h0 m l, g _, ?_⟩⟩
      fin_cases l
      · exact H _ _ (by simpa [s1] using q1)
      · exact H _ _ (by simpa [s2] using q2)
      · exact H _ _ (by simpa [s3] using q3)
    have key : ∀ h00 h01 h02 h10 h11 h12 h20 h21 h22 : Bool,
        (((h01 || h02) && (h00 || h02) && (h00 || h01) && (h11 || h12) && (h10 || h12) && (h10 || h11) && (h21 || h22) && (h20 || h22) &&
          (h20 || h21) && (h10 || h20) && (h00 || h20) && (h00 || h10) && (h11 || h21) && (h01 || h21) && (h01 || h11) && (h12 || h22) &&
          (h02 || h22) && (h02 || h12)) = true) →
        ((h00 && h11 && h22) || (h00 && h21 && h12) || (h10 && h01 && h22) || (h10 && h21 && h02) || (h20 && h01 && h12) ||
          (h20 && h11 && h02)) = true := by
      decide +kernel
    have d1 : D3 0 1 2 := by unfold D3; decide
    have d2 : D3 1 0 2 := by unfold D3; decide
    have d3 : D3 2 0 1 := by unfold D3; decide
    have := key (decide (1 / 4 < ab e (y 0) 0 ^ 2)) (decide (1 / 4 < ab e (y 0) 1 ^ 2)) (decide (1 / 4 < ab e (y 0) 2 ^ 2))
      (decide (1 / 4 < ab e (y 1) 0 ^ 2)) (decide (1 / 4 < ab e (y 1) 1 ^ 2)) (decide (1 / 4 < ab e (y 1) 2 ^ 2))
      (decide (1 / 4 < ab e (y 2) 0 ^ 2)) (decide (1 / 4 < ab e (y 2) 1 ^ 2)) (decide (1 / 4 < ab e (y 2) 2 ^ 2))
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    rcases this ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr 0 d1 (h0 _ _), hr 0 d2 (h0 _ _)⟩, hr 0 d3 (h0 _ _)⟩, hr 1 d1 (h0 _ _)⟩, hr 1 d2 (h0 _ _)⟩,
      hr 1 d3 (h0 _ _)⟩, hr 2 d1 (h0 _ _)⟩, hr 2 d2 (h0 _ _)⟩, hr 2 d3 (h0 _ _)⟩, hc 0 d1 (h0 _ _)⟩, hc 0 d2 (h0 _ _)⟩, hc 0 d3 (h0 _ _)⟩,
      hc 1 d1 (h0 _ _)⟩, hc 1 d2 (h0 _ _)⟩, hc 1 d3 (h0 _ _)⟩, hc 2 d1 (h0 _ _)⟩, hc 2 d2 (h0 _ _)⟩, hc 2 d3 (h0 _ _)⟩ with ((((q | q) | q) | q) | q) | q
    · exact fin 0 1 2 (by unfold D3; decide) q.1.1 q.1.2 q.2
    · exact fin 0 2 1 (by unfold D3; decide) q.1.1 q.1.2 q.2
    · exact fin 1 0 2 (by unfold D3; decide) q.1.1 q.1.2 q.2
    · exact fin 1 2 0 (by unfold D3; decide) q.1.1 q.1.2 q.2
    · exact fin 2 0 1 (by unfold D3; decide) q.1.1 q.1.2 q.2
    · exact fin 2 1 0 (by unfold D3; decide) q.1.1 q.1.2 q.2

/-! ### Same label on two mates of one ray -/

/-- `y`, `z` complete `x` to a base, `y'` is another vector orthogonal to `x`; `y` and `y'` have (weakly) the label `i`.  Then
`|cos (y, y')| ≥ p/(1-p)` with `p = x_i²`: here in the form `1 ≤ (1-p)(1+|cos|)`. -/
lemma same_label (he : Orthonormal ℝ e) {y : Fin 3 → E} (h : Tri y) {y' : E} (h0 : y' ≠ 0) (ho : ⟪y', y 0⟫_ℝ = 0) (i : Fin 3)
    (h1 : 1 / 2 ≤ ab e (y 1) i ^ 2) (h2 : 1 / 2 ≤ ab e y' i ^ 2) :
    1 ≤ (1 - ab e (y 0) i ^ 2) * (1 + |⟪nz (y 1), nz y'⟫_ℝ|) := by
  have c := col_sum he h (i := 0) (j := 1) (k := 2) (by unfold D3; decide) i
  have f := inner_sum h.on (nz y') (nz y')
  have g := inner_sum h.on (nz y') (e i)
  rw [nz_orth ho] at f g
  rw [real_inner_self_eq_norm_sq, nz_norm h0] at f
  simp only [ab_nz_sq] at *
  rw [real_inner_comm (nz y') (nz (y 1))]
  simp only [real_inner_comm (e i)] at *
  set d := ⟪nz y', nz (y 1)⟫_ℝ
  set s := ⟪nz y', nz (y 2)⟫_ℝ
  set u := ⟪e i, nz (y 1)⟫_ℝ
  set w := ⟪e i, nz (y 2)⟫_ℝ
  set u' := ⟪e i, nz y'⟫_ℝ
  have k : (1 - ⟪e i, nz (y 0)⟫_ℝ ^ 2) = u ^ 2 + w ^ 2 := by linarith
  rw [k]
  have ds : d ^ 2 + s ^ 2 = 1 := by linarith
  have gram : (u ^ 2 + w ^ 2) * (1 - d ^ 2) = u ^ 2 + u' ^ 2 - 2 * d * (u * u') := by
    rw [g, show 1 - d ^ 2 = s ^ 2 by linarith]
    linear_combination (u ^ 2) * ds
  have a0 := abs_nonneg d
  have a1 : |d| ^ 2 = d ^ 2 := sq_abs d
  have a2 : |d| ≤ 1 := by nlinarith [sq_nonneg s]
  rcases a2.eq_or_lt with q | q
  · rw [q]; nlinarith [sq_nonneg w]
  have b : d * (u * u') ≤ |d| * ((u ^ 2 + u' ^ 2) / 2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ a0
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u - u'), sq_nonneg (u + u')]
  have : (1 - |d|) * 1 ≤ (1 - |d|) * ((u ^ 2 + w ^ 2) * (1 + |d|)) := by nlinarith
  exact le_of_mul_le_mul_left this (by linarith)

end FrameCover
