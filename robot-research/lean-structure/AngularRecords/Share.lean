import AngularRecords.Lift

/-! Sections 2 and 3: the bounds (1), (2), (3) for the records of one root, and the number of options marked for two roots. -/

open scoped InnerProductSpace
open Real OneFullTriple

set_option linter.unusedSectionVars false

namespace AngularRecords

/-! ### Lists of turns -/

/-- At most `n` turns in `[0, π/2)` with sum at least `σ` and product of cosines at least `ρ`. -/
def Turns (n : ℕ) (σ ρ : ℝ) : Prop :=
  ∃ l : List ℝ, l.length ≤ n ∧ (∀ x ∈ l, 0 ≤ x ∧ x < π / 2) ∧ σ ≤ l.sum ∧ ρ ≤ (l.map cos).prod

variable {n n' k m p q p' q' q'' i j : ℕ} {σ σ' ρ ρ' M L R g θ θ' s s' β : ℝ}

theorem Turns.add (h : Turns n σ ρ) (h' : Turns n' σ' ρ') (r0 : 0 ≤ ρ') : Turns (n + n') (σ + σ') (ρ * ρ') := by
  obtain ⟨l, a, b, c, d⟩ := h
  obtain ⟨l', a', b', c', d'⟩ := h'
  have pos : 0 ≤ (l.map cos).prod := List.prod_nonneg fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact cos_nonneg_of_mem_Icc ⟨by linarith [(b y hy).1, pi_pos], (b y hy).2.le⟩
  refine ⟨l ++ l', by rw [List.length_append]; omega, fun x hx => ?_, by rw [List.sum_append]; linarith, ?_⟩
  · rcases List.mem_append.1 hx with h | h
    exacts [b x h, b' x h]
  · rw [List.map_append, List.prod_append]
    exact mul_le_mul d d' r0 pos

theorem Turns.mono (h : Turns n σ ρ) (hn : n ≤ n') (hs : σ' ≤ σ) (hr : ρ' ≤ ρ) : Turns n' σ' ρ' := by
  obtain ⟨l, a, b, c, d⟩ := h
  exact ⟨l, a.trans hn, b, hs.trans c, hr.trans d⟩

theorem Turns.one (h0 : 0 ≤ θ) (h1 : θ < π / 2) : Turns 1 θ (cos θ) := ⟨[θ], by simp, by simpa using ⟨h0, h1⟩, by simp, by simp⟩

/-- **Concavity**: equal turns are best. -/
theorem Turns.fits (h : Turns n σ ρ) (s0 : 0 < σ) (r0 : 0 < ρ) (hM : 1 ≤ M * ρ) : Fits n M σ := by
  obtain ⟨l, a, b, c, d⟩ := h
  have M0 : 0 < M := by by_contra hh; nlinarith
  have l0 : l ≠ [] := by rintro rfl; simp at c; linarith
  have n0 : 0 < n := (List.length_pos_iff.2 l0).trans_le a
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have b' : ∀ i : Fin l.length, 0 ≤ l[i] ∧ l[i] < π / 2 := fun i => b _ (List.getElem_mem _)
  have e1 : ∑ i : Fin l.length, l[i] = l.sum := Fin.sum_univ_getElem l
  have e2 : ∏ i : Fin l.length, cos l[i] = (l.map cos).prod := by
    rw [← List.prod_ofFn]; congr 1
    exact List.ext_getElem (by simp) (by simp)
  have lt : σ / n < π / 2 := by
    rw [div_lt_iff₀ nr]
    have : ∑ i : Fin l.length, l[i] < ∑ i : Fin l.length, π / 2 :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, List.length_pos_iff.2 l0⟩, Finset.mem_univ _⟩ fun i _ => (b' i).2
    rw [e1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have h2 : (l.length : ℝ) ≤ n := by exact_mod_cast a
    nlinarith [pi_pos]
  refine ⟨n0, lt, hM.trans (mul_le_mul_of_nonneg_left (d.trans ?_) M0.le)⟩
  rw [← e2]
  exact prod_cos_le Finset.univ (fun i : Fin l.length => l[i]) n0 (by simpa using a) (fun i _ => (b' i).1) (fun i _ => (b' i).2.le) s0 lt (by rw [e1]; exact c)

/-! ### One arm -/

variable {A : Finset ℂ} {r a b w : ℂ} {T T' S S' : ℕ → ℂ} {d d' e e' : ℕ → ℝ}

theorem Arm.ne_zero (X : Arm A r s m T d) (hA : Long A) (r0 : r ≠ 0) (h : j ≤ m) : 0 < ‖T j‖ := by
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · rw [X.root]; exact norm_pos_iff.2 r0
  · exact zero_lt_one.trans_le (hA _ (X.mem j h0 h)).1

theorem Arm.lt_of_lt (X : Arm A r s m T d) (hij : i < j) (hj : j ≤ m) : d i < d j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have := X.lt j (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | rfl
    · exact (ih h (by omega)).trans this
    · exact this

theorem Arm.pos (X : Arm A r s m T d) (h0 : 0 < j) (h : j ≤ m) : 0 < d j := by have := X.lt_of_lt h0 h; rwa [X.zero] at this

/-- The lengths decrease strictly: the records of all arms are in the same global order. -/
theorem Arm.norm_lt (X : Arm A r s m T d) (hA : Long A) (r0 : r ≠ 0) (hij : i < j) (hj : j ≤ m) : ‖T j‖ < ‖T i‖ := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h1 := X.lt j (by omega)
    have h2 := X.turn j (by omega)
    have h3 := X.proj j (by omega)
    have h4 := X.ne_zero hA r0 (j := j) (by omega)
    have c : cos (d (j + 1) - d j) < 1 := by
      have := cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl h2.le (sub_pos.2 h1)
      rwa [cos_zero] at this
    have : ‖T (j + 1)‖ < ‖T j‖ := by nlinarith
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | rfl
    · exact this.trans (ih h (by omega))
    · exact this

/-- The turns between two records. -/
theorem Arm.turns (X : Arm A r s m T d) (hA : Long A) (r0 : r ≠ 0) (hij : i ≤ j) (hj : j ≤ m) : Turns (j - i) (d j - d i) (‖T j‖ / ‖T i‖) := by
  induction j, hij using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, sub_self, div_self (X.ne_zero hA r0 hj).ne']
    exact ⟨[], by simp, by simp, by simp, by simp⟩
  | succ j h ih =>
    have h1 := X.lt j (by omega)
    have h2 := X.turn j (by omega)
    have h3 := X.proj j (by omega)
    have ni := X.ne_zero hA r0 (j := i) (by omega)
    have nj := X.ne_zero hA r0 (j := j) (by omega)
    have c : 0 < cos (d (j + 1) - d j) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h2⟩
    refine ((ih (by omega)).add (Turns.one (sub_pos.2 h1).le h2) c.le).mono (by omega) (by linarith) ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h3 ni.le

/-- The way from a record to the contradiction: the later records of its arm, the other arm, and the last angle. -/
theorem rest (hA : Long A) (r0 : r ≠ 0) (X : Arm A r s p T d) (Y : Arm A r s' q S e) (t0 : 0 ≤ θ) (t1 : θ < π / 2) (hs : π ≤ d p + e q + θ)
    (hc : 1 ≤ ‖T p‖ * ‖S q‖ * cos θ) (hj : j ≤ p) : Turns (p - j + q + 1) (π - d j) (‖T j‖ * ‖r‖)⁻¹ := by
  have c : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], t1⟩
  have nj := X.ne_zero hA r0 hj
  have nr := norm_pos_iff.2 r0
  have nq := Y.ne_zero hA r0 (le_refl q)
  have h := ((X.turns hA r0 hj le_rfl).add (Y.turns hA r0 (Nat.zero_le q) le_rfl) (by positivity)).add (Turns.one t0 t1) c.le
  refine h.mono (by omega) (by rw [Y.zero]; linarith) ?_
  rw [Y.root, div_mul_div_comm, div_mul_eq_mul_div, inv_eq_one_div]
  exact div_le_div_of_nonneg_right hc (by positivity)

variable {pa qa pb qb : ℕ} {Ta Sa Tb Sb : ℕ → ℂ} {da ea db eb : ℕ → ℝ} {θa θb : ℝ}

/-- **Section 2 (1)**: the improvements of the `m` records and `θ` are `m + 1` turns below `π/2` with sum at least `π` and product of cosines at least `1/|r|²`. -/
theorem Records.turns (h : Records A r p q T S d e θ) (hA : Long A) (r0 : r ≠ 0) : Turns (p + q + 1) π (‖r‖ ^ 2)⁻¹ := by
  have := rest hA r0 h.plus h.minus h.nonneg h.lt h.sum h.close (Nat.zero_le p)
  rw [h.plus.zero, h.plus.root, sub_zero, ← sq] at this
  exact this

/-- **Section 2 (2)**: a root with `m` records has `2 ≤ m` and squared overlap at most `c_m`. -/
theorem Records.overlap_le (h : Records A r p q T S d e θ) (hA : Long A) (r0 : r ≠ 0) : 2 ≤ p + q ∧ overlap r ≤ bound (p + q) := by
  have q0 := sq_pos r0
  obtain ⟨-, h1, h2⟩ := (h.turns hA r0).fits (M := ‖r‖ ^ 2) pi_pos (inv_pos.2 q0) (mul_inv_cancel₀ q0.ne').ge
  have m2 : 2 ≤ p + q := by
    by_contra hh
    have : ((p + q + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : p + q + 1 ≤ 2)
    exact absurd h1 (not_lt.2 (div_le_div_of_nonneg_left pi_pos.le (by positivity) this))
  refine ⟨m2, (overlap_le_iff (p_pos m2) r r0).2 ?_⟩
  rw [inv_le_iff_one_le_mul₀ q0, mul_comm]
  have e : OneFullTriple.p (p + q) = cos (π / ((p + q + 1 : ℕ) : ℝ)) ^ (p + q + 1) := by unfold OneFullTriple.p; push_cast; rfl
  rw [e]; exact h2

/-- **Section 2 (3), upper bound**: the `j`-th record of an arm has `d j ≤ D(j, |r|)`. -/
theorem Arm.upper (X : Arm A r s m T d) (hA : Long A) (r0 : r ≠ 0) (h0 : 0 < j) (h : j ≤ m) : Fits j ‖r‖ (d j) := by
  have nr := norm_pos_iff.2 r0
  have nj := X.ne_zero hA r0 h
  have := X.turns hA r0 (Nat.zero_le j) h
  rw [X.zero, X.root, sub_zero, Nat.sub_zero] at this
  refine this.fits (X.pos h0 h) (by positivity) ?_
  rw [mul_div_cancel₀ _ nr.ne']
  exact (hA _ (X.mem j h0 h)).1

/-- **Section 2 (3), lower bound**: `π - d j ≤ D(m + 1 - j, |r|²)`, `m` the number of all records.  (For the other arm exchange the arms.) -/
theorem Records.lower (h : Records A r p q T S d e θ) (hA : Long A) (r0 : r ≠ 0) (hj : j ≤ p) (hd : d j < π) :
    Fits (p + q + 1 - j) (‖r‖ ^ 2) (π - d j) := by
  have nr := norm_pos_iff.2 r0
  have nj := h.plus.ne_zero hA r0 hj
  refine ((rest hA r0 h.plus h.minus h.nonneg h.lt h.sum h.close hj).mono (by omega) le_rfl le_rfl).fits (by linarith) (by positivity) ?_
  have le : ‖T j‖ ≤ ‖r‖ := by
    rcases Nat.eq_zero_or_pos j with rfl | j0
    · rw [h.plus.root]
    · have := h.plus.norm_lt hA r0 j0 hj
      rw [h.plus.root] at this; exact this.le
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  nlinarith

/-! ### Common records of two roots -/

/-- The options marked on an arm. -/
noncomputable def marks (T : ℕ → ℂ) (m : ℕ) : Finset ℂ := (Finset.Icc 1 m).image T

theorem mem_marks : w ∈ marks T m ↔ ∃ i, 0 < i ∧ i ≤ m ∧ T i = w := by
  simp [marks, Nat.succ_le_iff, and_assoc]

theorem Arm.card_marks (X : Arm A r s m T d) (hA : Long A) (r0 : r ≠ 0) : (marks T m).card = m := by
  rw [marks, Finset.card_image_of_injOn, Nat.card_Icc]; · omega
  intro i hi j hj e
  have hi := Finset.mem_Icc.1 hi
  have hj := Finset.mem_Icc.1 hj
  rcases lt_trichotomy i j with h | h | h
  · have := X.norm_lt hA r0 h hj.2; rw [show T i = T j from e] at this; exact absurd this (lt_irrefl _)
  · exact h
  · have := X.norm_lt hA r0 h hi.2; rw [show T i = T j from e] at this; exact absurd this (lt_irrefl _)

/-- **Equal signs.**  The options `K` are marked on an arm of the root `a` (the leader) and on an arm of the root `b`, and each is further from `a` than from `b` by at least `g`.
Then their number is bounded as in `EqShare`: take the first of them on the arm of `a`; the way from `a` to it, continued by the way of `b` to its contradiction,
turns by at least `g + π`, while the product of the cosines is at least `1/(|a||b|)`. -/
theorem lead (hA : Long A) (a0 : a ≠ 0) (b0 : b ≠ 0) (X : Arm A a s p T d) (Y : Arm A b s' q T' d') {s'' : ℝ} (Z : Arm A b s'' q' S e)
    (t0 : 0 ≤ θ) (t1 : θ < π / 2) (hs : π ≤ d' q + e q' + θ) (hc : 1 ≤ ‖T' q‖ * ‖S q'‖ * cos θ) (g0 : 0 < g) (K : Finset ℂ)
    (hK : ∀ w ∈ K, ∃ i j, (0 < i ∧ i ≤ p ∧ T i = w) ∧ (0 < j ∧ j ≤ q ∧ T' j = w) ∧ g + d' j ≤ d i) :
    EqShare K.card p q (q + q') ‖a‖ (‖a‖ * ‖b‖) g := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ne
  · exact Or.inl rfl
  right
  choose! f f' h1 h2 h3 using hK
  have inj : ∀ w ∈ K, ∀ w' ∈ K, f w = f w' → w = w' := fun w hw w' hw' e => by rw [← (h1 w hw).2.2, e, (h1 w' hw').2.2]
  have inj' : ∀ w ∈ K, ∀ w' ∈ K, f' w = f' w' → w = w' := fun w hw w' hw' e => by rw [← (h2 w hw).2.2, e, (h2 w' hw').2.2]
  have kq : K.card ≤ q := by
    have := Finset.card_le_card_of_injOn (t := Finset.Icc 1 q) f' (fun w hw => Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨(h2 w hw).1, (h2 w hw).2.1⟩)) inj'
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
  obtain ⟨w, hw, hmin⟩ := K.exists_min_image f ne
  have kp : K.card ≤ p + 1 - f w := by
    have := Finset.card_le_card_of_injOn (t := Finset.Icc (f w) p) f (fun w' hw' => Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨hmin w' hw', (h1 w' hw').2.1⟩)) inj
    rwa [Nat.card_Icc] at this
  obtain ⟨i0, ip, iw⟩ := h1 w hw
  obtain ⟨j0, jq, jw⟩ := h2 w hw
  have hd := h3 w hw
  have na := norm_pos_iff.2 a0
  have nb := norm_pos_iff.2 b0
  have w1 : 1 ≤ ‖w‖ := by rw [← iw]; exact (hA _ (X.mem _ i0 ip)).1
  have w0 : 0 < ‖w‖ := by linarith
  have t := X.turns hA a0 (Nat.zero_le _) ip
  rw [X.zero, X.root, sub_zero, Nat.sub_zero, iw] at t
  have t' := rest hA b0 Y Z t0 t1 hs hc jq
  rw [jw] at t'
  have dj := Y.pos j0 jq
  refine ⟨kq, by omega, (t.mono (by omega) (show g ≤ _ by linarith) le_rfl).fits g0 (by positivity) ?_,
    ((t.add t' (by positivity)).mono (by omega) (show π + g ≤ _ by linarith) le_rfl).fits (by positivity) (by positivity) ?_⟩
  · rw [mul_div_cancel₀ _ na.ne']; exact w1
  · rw [show ‖a‖ * ‖b‖ * (‖w‖ / ‖a‖ * (‖w‖ * ‖b‖)⁻¹) = 1 by field_simp]

/-- **Opposite signs.**  The options `K` are marked on an arm of `a` and on an arm of `b`, and the two absolute angles add up to `g` modulo `2π`.  Then their number is bounded as in `OppShare`. -/
theorem opposite (hA : Long A) (a0 : a ≠ 0) (b0 : b ≠ 0) (X : Arm A a s p T d) (Y : Arm A b s' q T' d') (g0 : 0 < g) (g1 : g ≤ 2 * π) (K : Finset ℂ)
    (hK : ∀ w ∈ K, ∃ i j, (0 < i ∧ i ≤ p ∧ T i = w) ∧ (0 < j ∧ j ≤ q ∧ T' j = w) ∧ ∃ n : ℤ, d i + d' j = g + n * (2 * π)) :
    OppShare K.card (p + q) (‖a‖ * ‖b‖) g := by
  classical
  have p0 := pi_pos
  have na := norm_pos_iff.2 a0
  have nb := norm_pos_iff.2 b0
  choose! f f' h1 h2 h3 using hK
  have fit : ∀ w ∈ K, ∀ σ, 0 < σ → σ ≤ d (f w) + d' (f' w) → Fits (p + q) (‖a‖ * ‖b‖) σ := by
    intro w hw σ s0 hs
    obtain ⟨i0, ip, iw⟩ := h1 w hw
    obtain ⟨j0, jq, jw⟩ := h2 w hw
    have w1 : 1 ≤ ‖w‖ := by rw [← iw]; exact (hA _ (X.mem _ i0 ip)).1
    have w0 : 0 < ‖w‖ := by linarith
    have t := X.turns hA a0 (Nat.zero_le _) ip
    have t' := Y.turns hA b0 (Nat.zero_le _) jq
    rw [X.zero, X.root, sub_zero, Nat.sub_zero, iw] at t
    rw [Y.zero, Y.root, sub_zero, Nat.sub_zero, jw] at t'
    refine ((t.add t' (by positivity)).mono (by omega) hs le_rfl).fits s0 (by positivity) ?_
    rw [show ‖a‖ * ‖b‖ * (‖w‖ / ‖a‖ * (‖w‖ / ‖b‖)) = ‖w‖ * ‖w‖ by field_simp]
    nlinarith
  have nn : ∀ w ∈ K, ∀ n : ℤ, d (f w) + d' (f' w) = g + n * (2 * π) → 0 ≤ n := by
    intro w hw n hn
    have h1 := X.pos (h1 w hw).1 (h1 w hw).2.1
    have h2 := Y.pos (h2 w hw).1 (h2 w hw).2.1
    by_contra hh
    have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
    nlinarith
  rcases K.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · exact Or.inl rfl
  right
  constructor
  · obtain ⟨n, hn⟩ := h3 w hw
    have : (0 : ℝ) ≤ n := by exact_mod_cast nn w hw n hn
    exact fit w hw g g0 (by rw [hn]; nlinarith)
  by_cases one : K.card = 1
  · exact Or.inl one
  right
  obtain ⟨w', hw', ne⟩ := Finset.exists_mem_ne (by have := Finset.card_pos.2 ⟨w, hw⟩; omega : 1 < K.card) w
  -- the later of two common options has both angles larger
  have two : ∀ w ∈ K, ∀ w' ∈ K, f w < f w' → Fits (p + q) (‖a‖ * ‖b‖) (g + 2 * π) := by
    intro w hw w' hw' lt
    have n1 := X.norm_lt hA a0 lt (h1 w' hw').2.1
    rw [(h1 w hw).2.2, (h1 w' hw').2.2] at n1
    have lt' : f' w < f' w' := by
      rcases lt_trichotomy (f' w) (f' w') with h | h | h
      · exact h
      · rw [← (h2 w hw).2.2, h, (h2 w' hw').2.2] at n1; exact absurd n1 (lt_irrefl _)
      · have := Y.norm_lt hA b0 h (h2 w hw).2.1
        rw [(h2 w hw).2.2, (h2 w' hw').2.2] at this; linarith
    have d1 := X.lt_of_lt lt (h1 w' hw').2.1
    have d2 := Y.lt_of_lt lt' (h2 w' hw').2.1
    obtain ⟨n, hn⟩ := h3 w hw
    obtain ⟨n', hn'⟩ := h3 w' hw'
    have : (0 : ℝ) ≤ n := by exact_mod_cast nn w hw n hn
    have l : (n : ℝ) < n' := by by_contra hh; nlinarith
    have : (n : ℝ) + 1 ≤ n' := by exact_mod_cast (by exact_mod_cast l : n < n')
    exact fit w' hw' _ (by positivity) (by rw [hn']; nlinarith)
  rcases lt_trichotomy (f w) (f w') with h | h | h
  · exact two w hw w' hw' h
  · exact absurd (by rw [← (h1 w hw).2.2, h, (h1 w' hw').2.2]) ne
  · exact two w' hw' w hw h

end AngularRecords
