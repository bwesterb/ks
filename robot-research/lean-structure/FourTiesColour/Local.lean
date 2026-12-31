import FourTiesColour.Bridge

/-!
# A finished problem gives a bound for a centre or for a private ray
-/

namespace FourTiesColour

open WeightedWinners Real
open Finset hiding fold
open TurnsHarmonic (Pairing jc js F2)
open MarkedComparisons (rew pen)

/-- Second base: one period is `0 … 192`, and by reflection `0 … 96` suffices. -/
theorem norm_alpha (x : ℝ) : ∃ ε q : ℤ, (ε = 1 ∨ ε = -1) ∧ 0 ≤ ε * x + 192 * q ∧ ε * x + 192 * q ≤ 96 := by
  have h1 := Int.floor_le (x / 192)
  have h2 := Int.lt_floor_add_one (x / 192)
  rw [le_div_iff₀ (by norm_num)] at h1
  rw [div_lt_iff₀ (by norm_num)] at h2
  by_cases h : x - 192 * ⌊x / 192⌋ ≤ 96
  · exact ⟨1, -⌊x / 192⌋, Or.inl rfl, by push_cast; linarith, by push_cast; linarith⟩
  · exact ⟨-1, ⌊x / 192⌋ + 1, Or.inr rfl, by push_cast; linarith, by push_cast; linarith⟩

theorem norm_theta (x : ℝ) : ∃ w : ℤ, 0 ≤ x + 384 * w ∧ x + 384 * w < 384 := by
  have h1 := Int.floor_le (x / 384)
  have h2 := Int.lt_floor_add_one (x / 384)
  rw [le_div_iff₀ (by norm_num)] at h1
  rw [div_lt_iff₀ (by norm_num)] at h2
  exact ⟨-⌊x / 384⌋, by push_cast; linarith, by push_cast; linarith⟩

theorem near_sgn {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {d : ℤ} {x : ℝ} (h : |(d : ℝ) - x| < 1) (y : ℤ) :
    |((ε * d + y : ℤ) : ℝ) - (ε * x + y)| < 1 := by
  have : ((ε * d + y : ℤ) : ℝ) - (ε * x + y) = ε * (d - x) := by push_cast; ring
  rw [this, abs_mul]
  rcases hε with rfl | rfl <;> simpa using h

section
variable {t : Task} {m : ℕ}

/-- Sorting: a permutation, reduced positions `δ`, multiples `w`. -/
theorem sorting {c : Fin m → ℕ} (hcs : ∀ σ : Equiv.Perm (Fin m), Monotone (c ∘ σ) → List.ofFn (c ∘ σ) = t.cs)
    {ε : ℤ} (y : Fin m → ℝ) (hl1 : t.lim ≤ 2 ^ t.ex) (hl0 : 0 < t.lim)
    (hlim : ∀ k, ∀ w : ℤ, 0 ≤ ε * y k + 384 * w → ε * y k + 384 * w < 384 → ε * y k + 384 * w < t.lim) : ∃ (σ : Equiv.Perm (Fin m)) (δ : ℕ → ℝ) (w : Fin m → ℤ), List.ofFn (c ∘ σ) = t.cs ∧
      (∀ i, 0 ≤ δ i) ∧ (∀ i, δ i ≤ 2 ^ t.ex) ∧ Srt t.lim t.cs δ ∧ ∀ i : Fin m, δ i = ε * y (σ i) + 384 * w (σ i) := by
  choose w w0 w1 using fun k => norm_theta (ε * y k)
  let f : Fin m → ℕ ×ₗ ℝ := fun k => toLex (c k, ε * y k + 384 * w k)
  let σ := Tuple.sort f
  have mono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have mc : Monotone (c ∘ σ) := fun i j hij => by
    have := mono hij
    rw [Prod.Lex.le_iff] at this
    rcases this with h | h
    exacts [h.le, h.1.le]
  let δ : ℕ → ℝ := fun i => if h : i < m then ε * y (σ ⟨i, h⟩) + 384 * w (σ ⟨i, h⟩) else 0
  have dl : ∀ i, 0 ≤ δ i := fun i => by simp only [δ]; split_ifs; exacts [w0 _, le_rfl]
  have dr : ∀ i, δ i < t.lim := fun i => by
    simp only [δ]; split_ifs
    exacts [hlim _ _ (w0 _) (w1 _), by exact_mod_cast hl0]
  have hl2 : (t.lim : ℝ) ≤ 2 ^ t.ex := by exact_mod_cast hl1
  have hl : t.cs.length = m := by rw [← hcs σ mc, List.length_ofFn]
  refine ⟨σ, δ, w, hcs σ mc, dl, fun i => (dr i).le.trans hl2, srt_of _ _ _ (fun i _ => dr i) fun i hi e => ?_, fun i => by simp [δ]⟩
  have h2 : i + 1 < m := hl ▸ hi
  have h1 : i < m := by omega
  have g : ∀ j (hj : j < m), t.cs.getD j 0 = c (σ ⟨j, hj⟩) := fun j hj => by
    rw [← hcs σ mc, List.getD_eq_getElem _ _ (by simpa using hj)]; simp
  rw [g i h1, g _ h2] at e
  simp only [δ, h1, h2, dite_true]
  have := mono (show (⟨i, h1⟩ : Fin m) ≤ ⟨i + 1, h2⟩ from Fin.mk_le_mk.2 (by omega))
  rw [Prod.Lex.le_iff] at this
  rcases this with h | h
  · exact absurd e h.ne
  · exact h.2

/-- **Private rays.** -/
theorem private_of_task [NeZero m] (hcen : t.cen = false) (hz : t.z = false) {s : Fin m → Bool} {ρ : ℝ} {cap : ℝ}
    (hL : Dn (fun x => 10 ^ 7 * PromotedCentres.glow ρ 1 (x * hh 384)) t.sem.L)
    {c : Fin m → ℕ} (hT : ∀ i, Up (fun x => 10 ^ 7 * |wave (if s i then 11 / 10 else 1) (x * hh 384)|) (t.sem.T (c i)))
    (hmu : ∀ i, (t.sem.mu (c i) : ℝ) = mult (s i))
    (hcs : ∀ σ : Equiv.Perm (Fin m), Monotone (c ∘ σ) → List.ofFn (c ∘ σ) = t.cs)
    (hopt : ∀ o ∈ t.opts, okO m o = true) (hok : t.OK 0 0) (hcap : (t.cap : ℝ) = 384 * cap + 931392 * ∑ i, mult (s i))
    (hl' : t.lim = 384) (hex : t.ex = 9) : PrivateBound ρ s cap := by
  intro a b c' hF θ
  have hl1 : t.lim ≤ 2 ^ t.ex := by rw [hl', hex]; norm_num
  have hl0 : 0 < t.lim := by rw [hl']; norm_num
  have hlim : ∀ i, ∀ w : ℤ, 0 ≤ ((1 : ℤ) : ℝ) * (θ i / hh 384) + 384 * w → ((1 : ℤ) : ℝ) * (θ i / hh 384) + 384 * w < 384 →
      ((1 : ℤ) : ℝ) * (θ i / hh 384) + 384 * w < t.lim := fun i w _ h => by rw [hl']; exact_mod_cast h
  obtain ⟨ε, hε, hlim⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ i, ∀ w : ℤ, 0 ≤ (ε : ℝ) * (θ i / hh 384) + 384 * w →
      (ε : ℝ) * (θ i / hh 384) + 384 * w < 384 → (ε : ℝ) * (θ i / hh 384) + 384 * w < t.lim := ⟨1, Or.inl rfl, hlim⟩
  have hp := hh_pos (n := 384) (by norm_num)
  obtain ⟨σ, δ, w, s1, s2, s3, s4, s5⟩ := sorting hcs (ε := ε) (fun i => θ i / hh 384) hl1 hl0 hlim
  have hl : t.cs.length = m := by rw [← s1, List.length_ofFn]
  have g : ∀ i : Fin m, t.cs.getD i 0 = c (σ i) := fun j => by
    rw [← s1, List.getD_eq_getElem _ _ (by simp)]; simp
  obtain ⟨ds, h0, -, key⟩ := hok
  obtain ⟨o, ho, bt, key⟩ := key δ s2 s3 s4
  obtain ⟨br, hbr⟩ := gsum_eq t.dat t.sem t.cs bt
  let pt : ℕ → Fin m := fun i => if h : i < m then σ ⟨i, h⟩ else σ 0
  have pt1 : ∀ i (h : i < m), pt i = σ ⟨i, h⟩ := fun i h => dite_eq_left h
  obtain ⟨M, m1, m2⟩ := pairs (N := m) (pt := pt) (a := 0) (fun i hi j hj e => by
    rw [pt1 i hi, pt1 j hj] at e; simpa using σ.injective e) (hopt o ho) θ
  refine ⟨M, m1, ?_⟩
  have pF : ∀ i, PenOK 0 (fun k => θ k / hh 384) (12096 * pen (θ i) + mult (s i) * (2016 * (jc (F2 (θ i)) - jc 0)))
      fun _ e => (tab 192 tF (e i) : ℝ) + t.sem.mu (c i) * tab 192 tJ (e i) := fun i => by
    have a1 := PenOK.pos (a := 0) (t := fun k => θ k / hh 384) u_F i
    have a2 := PenOK.pos (a := 0) (t := fun k => θ k / hh 384) u_J i
    simp only [div_mul_cancel₀ _ hp.ne'] at a1 a2
    rw [← hmu]
    exact a1.add (a2.mul (Nat.cast_nonneg _))
  have pen' := (PenOK.sum univ fun i _ => pF i).add m2
  have pTs : ∀ i, PE 384 (t.sem.T (c i)) := fun i => pe384_tab _
  have L := lattice (n := 384) (by norm_num) (r := fun i => if s i then 11 / 10 else 1) (T := fun i => t.sem.T (c i)) pTs (show PE 384 t.sem.L from pe384_tab _) hT hL
    hF (fun _ : Fin 1 => (0 : ℝ)) (α := 0) (fun _ => Or.inl rfl) θ (C := cap + 4851 / 2 * ∑ i, mult (s i)) (by rw [zero_div]; exact pen') (fun d e hd he => ?_)
  · have e : ∑ i, (12096 * pen (θ i) + mult (s i) * (2016 * (jc (F2 (θ i)) - jc 0))) =
        12096 * ∑ i, pen (θ i) + 2016 * ∑ i, mult (s i) * jc (F2 (θ i)) + 4851 / 2 * ∑ i, mult (s i) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have : jc 0 = -77 / 64 := by unfold jc; norm_num
      rw [this]; ring
    rw [e] at L
    linarith
  · have hd0 : d = 0 := by
      rw [zero_div, sub_zero] at hd
      have : |d| < 1 := by exact_mod_cast hd
      exact Int.abs_lt_one_iff.1 this
    subst hd0
    let e1 : ℕ → ℤ := fun i => if h : i < m then ε * e (σ ⟨i, h⟩) + 384 * w (σ ⟨i, h⟩) else 0
    have e1' : ∀ i : Fin m, e1 i = ε * e (σ i) + 384 * w (σ i) := fun i => by simp [e1]
    have K := key 0 h0 e1 fun i hi => by
      have := near_sgn hε (he (σ ⟨i, hl ▸ hi⟩)) (384 * w (σ ⟨i, hl ▸ hi⟩))
      have q1 := e1' ⟨i, hl ▸ hi⟩
      have q2 := s5 ⟨i, hl ▸ hi⟩
      simp only at q1 q2
      rw [q1, q2]; push_cast at this ⊢; exact this
    have hm := mass_le_L (t := t) (N := m) (pt := pt) (T := fun i => t.sem.T (c i)) (e := e) (e1 := e1) hε
      (by rw [hz, hl]; simp) (fun k => ⟨σ.symm k, (σ.symm k).2, by rw [pt1 _ (σ.symm k).2]; simp⟩)
      (fun i hi => by rw [pt1 i hi, hz]; simp only [Sem.at', Bool.false_eq_true, ite_false]; rw [g ⟨i, hi⟩]) pTs
      (fun i hi => ⟨w (σ ⟨i, hi⟩), by rw [pt1 i hi, hz]; exact e1' ⟨i, hi⟩⟩) (d := 0) (d1 := 0) (q := 0) (pe384_tab _) (pe384_tab _) (by simp) (fun _ => rfl)
    have hG : Sem.Gsum t.dat t.sem t.cs bt e1 0 = ∑ i, (tab 192 tF (e i) + t.sem.mu (c i) * tab 192 tJ (e i)) := by
      rw [hbr, hl, ← Equiv.sum_comp σ, ← Fin.sum_univ_eq_sum_range (fun i => t.sem.G t.dat (t.cs.getD i 0) 0 (br i) (e1 i))]
      refine sum_congr rfl fun i _ => ?_
      rw [g i, e1' i]
      unfold Sem.G
      rw [ite_eq_right (show ¬ t.dat.cen = true by simp [Task.dat, hcen])]
      have h1 : ∀ H, tab 192 H (ε * e (σ i) + 384 * w (σ i)) = tab 192 H (e (σ i)) := fun H => by
        rw [← (pe192 H).mv hε (e (σ i)) (2 * w (σ i))]; congr 1; push_cast; ring
      show tab 192 tF _ + _ * tab 192 tJ _ = _
      rw [h1, h1]
    have hX : t.sem.Xs t.dat.z e1 o = (o.map fun p => tab 384 tX (e (pt p.1) - e (pt p.2))).sum := by
      rw [xs_eq]; congr 1
      refine List.map_congr_left fun p hp => ?_
      have := hopt o ho
      rw [okO, Bool.and_eq_true] at this
      have := List.all_eq_true.1 this.1 p hp
      simp only [Bool.and_eq_true, Nat.blt_eq] at this
      obtain ⟨⟨p1, p2⟩, -⟩ := this
      have q1 := e1' ⟨p.1, p1⟩
      have q2 := e1' ⟨p.2, p2⟩
      simp only at q1 q2
      rw [show t.dat.z = false from hz]
      show tab 384 tX (e1 p.1 - e1 p.2) = _
      rw [q1, q2, pt1 _ p1, pt1 _ p2, ← (pe384_tab tX).mv hε (e (σ ⟨p.1, p1⟩) - e (σ ⟨p.2, p2⟩)) (w (σ ⟨p.1, p1⟩) - w (σ ⟨p.2, p2⟩))]
      congr 1; push_cast; ring
    have hcst : t.sem.cst t.dat 0 = 0 := by unfold Sem.cst; rw [ite_eq_right (show ¬ t.dat.cen = true by simp [Task.dat, hcen])]
    rw [hG, hX, hcst, add_zero] at K
    have K' := (Nat.add_le_add_right hm _).trans K
    have K2 : ((mass 384 (fun i => t.sem.T (c i)) t.sem.L 0 e : ℕ) : ℝ) + 384 * ((∑ i, ((tab 192 tF (e i) : ℝ) + t.sem.mu (c i) * tab 192 tJ (e i))) +
        ((o.map fun p => tab 384 tX (e (pt p.1) - e (pt p.2))).sum : ℕ)) ≤ t.cap + 4644864 * o.length := by exact_mod_cast K'
    push_cast at K2 ⊢
    rw [hcap] at K2
    linarith

/-- **Centres.** -/
theorem centre_of_task [NeZero m] (hcen : t.cen = true) (hz : t.z = false) {s : Fin m → Bool} {cap : ℝ} {c : Fin m → ℕ}
    (hL : Dn (fun x => 10 ^ 7 * PromotedCentres.glow (953 / 1000) (953 / 1000) (x * hh 384)) t.sem.L) (pL : PE 192 t.sem.L)
    (hT : ∀ i, Up (fun x => 10 ^ 7 * |wave (if s i then 1 else 10 / 11) (x * hh 384)|) (t.sem.T (c i)))
    (hmu : ∀ i, (t.sem.mu (c i) : ℝ) = mult (s i))
    (hcs : ∀ σ : Equiv.Perm (Fin m), Monotone (c ∘ σ) → List.ofFn (c ∘ σ) = t.cs)
    (hopt : ∀ o ∈ t.opts, okO m o = true) (hok : ∀ a, 0 ≤ a → a < 96 → t.OK a (a + 1)) (hlm : t.lim = 384) (hle : t.ex = 9)
    (hcap : (t.cap : ℝ) = 384 * cap + 1862784 * ∑ i, mult (s i)) : CentreBound s cap := by
  intro a b c' hF α θ
  have hp := hh_pos (n := 384) (by norm_num)
  obtain ⟨ε, q, hε, q0, q1⟩ := norm_alpha (α / hh 384)
  set y := (ε : ℝ) * (α / hh 384) + 192 * q with hy
  obtain ⟨σ, δ, w, s1, s2, s3, s4, s5⟩ := sorting hcs (ε := ε) (fun i => θ i / hh 384)
    (by rw [hlm, hle]; norm_num) (by rw [hlm]; norm_num) fun i w _ h => by rw [hlm]; exact_mod_cast h
  have hl : t.cs.length = m := by rw [← s1, List.length_ofFn]
  have g : ∀ i : Fin m, t.cs.getD i 0 = c (σ i) := fun j => by
    rw [← s1, List.getD_eq_getElem _ _ (by simp)]; simp
  -- the block
  let n0 : ℕ := min ⌊y⌋₊ 95
  have hblock : ∀ d1 : ℤ, |(d1 : ℝ) - y| < 1 → d1 = n0 ∨ d1 = n0 + 1 := by
    intro d1 h
    have h := abs_lt.1 h
    have f1 := Nat.floor_le q0
    have f2 := Nat.lt_floor_add_one y
    by_cases h95 : ⌊y⌋₊ ≤ 95
    · have e : n0 = ⌊y⌋₊ := min_eq_left h95
      rw [e]
      have a1 : (d1 : ℝ) < ((⌊y⌋₊ + 2 : ℤ) : ℝ) := by push_cast; linarith
      have a2 : ((⌊y⌋₊ - 1 : ℤ) : ℝ) < d1 := by push_cast; linarith
      have a1 : d1 < ⌊y⌋₊ + 2 := by exact_mod_cast a1
      have a2 : (⌊y⌋₊ : ℤ) - 1 < d1 := by exact_mod_cast a2
      omega
    · have e : n0 = 95 := min_eq_right (by omega)
      have h96 : (96 : ℝ) ≤ y := (show (96 : ℝ) ≤ (⌊y⌋₊ : ℝ) by exact_mod_cast (show 96 ≤ ⌊y⌋₊ by omega)).trans f1
      rw [e]
      have a1 : (d1 : ℝ) < ((97 : ℤ) : ℝ) := by push_cast; linarith
      have a2 : ((95 : ℤ) : ℝ) < d1 := by push_cast; linarith
      have a1 : d1 < 97 := by exact_mod_cast a1
      have a2 : 95 < d1 := by exact_mod_cast a2
      push_cast; omega
  obtain ⟨ds, h0, h1, key⟩ := hok n0 (Nat.zero_le _) (by have : n0 ≤ 95 := min_le_right _ _; omega)
  obtain ⟨o, ho, bt, key⟩ := key δ s2 s3 s4
  obtain ⟨br, hbr⟩ := gsum_eq t.dat t.sem t.cs bt
  let br' : Fin m → Bool := fun i => br (σ.symm i)
  -- the points
  let pt : ℕ → Fin m := fun i => if h : i < m then σ ⟨i, h⟩ else σ 0
  have pt1 : ∀ i (h : i < m), pt i = σ ⟨i, h⟩ := fun i h => dite_eq_left h
  obtain ⟨M, m1, m2⟩ := pairs (N := m) (pt := pt) (a := α / hh 384) (fun i hi j hj e => by
    rw [pt1 i hi, pt1 j hj] at e; simpa using σ.injective e) (hopt o ho) θ
  refine ⟨M, m1, ?_⟩
  set t' : Fin m → ℝ := fun k => θ k / hh 384 with ht'
  have ti : ∀ i, t' i * hh 384 = θ i := fun i => div_mul_cancel₀ _ hp.ne'
  have ta : α / hh 384 * hh 384 = α := div_mul_cancel₀ _ hp.ne'
  have tr : ∀ i, (t' i - α / hh 384) * hh 384 = θ i - α := fun i => by rw [sub_mul, ti, ta]
  -- the penalties
  have p0 : PenOK (α / hh 384) t' (2016 * js (F2 α)) fun d _ => (tab 192 tS d : ℝ) := by
    have a1 := PenOK.base (a := α / hh 384) (t := t') u_S
    simp only [ta] at a1
    exact a1
  have pi : ∀ i, PenOK (α / hh 384) t' ((if br' i then 12096 * pen (θ i - α) else 12096 * pen (θ i)) +
        mult (s i) * (2016 * (jc (F2 (θ i)) - jc 0) + 2016 * (jc (F2 (θ i - α)) - jc 0)))
      fun d e => (if br' i then (tab 192 tF (e i - d) : ℝ) else tab 192 tF (e i)) +
        t.sem.mu (c i) * (tab 192 tJ (e i) + tab 192 tJ (e i - d)) := fun i => by
    have a1 := PenOK.pos (a := α / hh 384) (t := t') u_F i
    have a2 := PenOK.pos (a := α / hh 384) (t := t') u_J i
    have a3 := PenOK.rel (a := α / hh 384) (t := t') u_F i
    have a4 := PenOK.rel (a := α / hh 384) (t := t') u_J i
    simp only [ti, tr] at a1 a2 a3 a4
    rw [← hmu]
    cases br' i
    · exact a1.add ((a2.add a4).mul (Nat.cast_nonneg _))
    · exact a3.add ((a2.add a4).mul (Nat.cast_nonneg _))
  have pen' := (p0.add (PenOK.sum univ fun i _ => pi i)).add m2
  let T : Fin m → ℤ → ℕ := fun i => t.sem.T (c i)
  have pTs : ∀ k, PE 384 (T k) := fun k => pe384_tab _
  have L := lattice (n := 384) (by norm_num) (r := fun i => if s i then 1 else 10 / 11) (T := T) pTs (show PE 384 t.sem.L from pe384_tab _) hT hL
    hF ![0, α] (α := α) (fun i => by fin_cases i <;> simp) θ (C := cap + 4851 * ∑ i, mult (s i))
    pen' (fun d e hd he => ?_)
  · have low1 : ∑ i, min (pen (θ i)) (pen (θ i - α)) * 12096 ≤ ∑ i, (if br' i then 12096 * pen (θ i - α) else 12096 * pen (θ i)) := by
      refine sum_le_sum fun i _ => ?_
      split_ifs
      · linarith [min_le_right (pen (θ i)) (pen (θ i - α))]
      · linarith [min_le_left (pen (θ i)) (pen (θ i - α))]
    have low2 : ∑ i, mult (s i) * (2016 * (jc (F2 (θ i)) - jc 0) + 2016 * (jc (F2 (θ i - α)) - jc 0)) =
        2016 * (∑ i, mult (s i) * (jc (F2 (θ i)) + jc (F2 (θ i - α)))) + 4851 * ∑ i, mult (s i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have : jc 0 = -77 / 64 := by unfold jc; norm_num
      rw [this]; ring
    rw [← Finset.sum_mul] at low1
    rw [Finset.sum_add_distrib, low2] at L
    linarith
  · have hd1 := near_sgn hε hd (192 * q)
    have hd2 := hblock (ε * d + 192 * q) (by rw [hy]; push_cast at hd1 ⊢; exact hd1)
    obtain ⟨d1, hd3, hd4⟩ : ∃ d1 : ℕ, d1 ∈ ds ∧ (d1 : ℤ) = ε * d + 192 * q := by
      rcases hd2 with h | h
      exacts [⟨n0, h0, h.symm⟩, ⟨n0 + 1, h1, by rw [h]; push_cast; ring⟩]
    let e1 : ℕ → ℤ := fun i => if h : i < m then ε * e (σ ⟨i, h⟩) + 384 * w (σ ⟨i, h⟩) else 0
    have e1' : ∀ i (h : i < m), e1 i = ε * e (σ ⟨i, h⟩) + 384 * w (σ ⟨i, h⟩) := fun i h => dite_eq_left h
    have K := key d1 hd3 e1 fun i hi => by
      have hi := hl ▸ hi
      have := near_sgn hε (he (σ ⟨i, hi⟩)) (384 * w (σ ⟨i, hi⟩))
      have q2 := s5 ⟨i, hi⟩
      simp only at q2
      rw [e1' i hi, q2]; push_cast at this ⊢; exact this
    have hm := mass_le_L (t := t) (N := m) (pt := pt) (T := T) (e := e) (e1 := e1) hε (by rw [hz, hl]; simp)
      (fun k => ⟨σ.symm k, (σ.symm k).2, by rw [pt1 _ (σ.symm k).2]; simp⟩)
      (fun i hi => by rw [pt1 i hi, hz]; simp only [Sem.at', Bool.false_eq_true, ite_false]; rw [g ⟨i, hi⟩]) pTs
      (fun i hi => ⟨w (σ ⟨i, hi⟩), by rw [pt1 i hi, hz]; exact e1' i hi⟩) (p := 192) pL (pe384_tab _) hd4
      (fun h => by rw [hcen] at h; cases h)
    have mvd : ∀ H, tab 192 H d1 = tab 192 H d := fun H => by rw [hd4]; exact (pe192 H).mv hε d q
    have mve : ∀ H i, tab 192 H (ε * e i + 384 * w i) = tab 192 H (e i) := fun H i => by
      rw [← (pe192 H).mv hε (e i) (2 * w i)]; congr 1; push_cast; ring
    have mvr : ∀ H i, tab 192 H (ε * e i + 384 * w i - d1) = tab 192 H (e i - d) := fun H i => by
      rw [← (pe192 H).mv hε (e i - d) (2 * w i - q), hd4]; congr 1; push_cast; ring
    have hG : Sem.Gsum t.dat t.sem t.cs bt e1 d1 = ∑ i, ((if br' i then tab 192 tF (e i - d) else tab 192 tF (e i)) +
        t.sem.mu (c i) * (tab 192 tJ (e i) + tab 192 tJ (e i - d))) := by
      rw [hbr, hl, ← Equiv.sum_comp σ, ← Fin.sum_univ_eq_sum_range (fun i => t.sem.G t.dat (t.cs.getD i 0) d1 (br i) (e1 i))]
      refine sum_congr rfl fun i _ => ?_
      rw [g i, e1' i i.2]
      unfold Sem.G
      rw [ite_eq_left (show t.dat.cen = true from hcen)]
      show (if br i then tab 192 tF _ else tab 192 tF _) + _ * (tab 192 tJ _ + tab 192 tJ _) = _
      rw [mve, mve, mvr, mvr]
      simp [br']
    have hX : t.sem.Xs t.dat.z e1 o = (o.map fun p => tab 384 tX (e (pt p.1) - e (pt p.2))).sum := by
      rw [xs_eq]; congr 1
      refine List.map_congr_left fun p hp => ?_
      have := hopt o ho
      rw [okO, Bool.and_eq_true] at this
      have := List.all_eq_true.1 this.1 p hp
      simp only [Bool.and_eq_true, Nat.blt_eq] at this
      obtain ⟨⟨p1, p2⟩, -⟩ := this
      rw [show t.dat.z = false from hz]
      show tab 384 tX (e1 p.1 - e1 p.2) = _
      rw [e1' _ p1, e1' _ p2, pt1 _ p1, pt1 _ p2,
        ← (pe384_tab tX).mv hε (e (σ ⟨p.1, p1⟩) - e (σ ⟨p.2, p2⟩)) (w (σ ⟨p.1, p1⟩) - w (σ ⟨p.2, p2⟩))]
      congr 1; push_cast; ring
    have hcst : t.sem.cst t.dat d1 = 384 * tab 192 tS d := by
      unfold Sem.cst
      rw [ite_eq_left (show t.dat.cen = true from hcen), show t.dat.z = false from hz]
      show 384 * (tab 192 tS _ + 0) = _
      rw [mvd, add_zero]
    rw [hG, hX, hcst] at K
    have K' := (Nat.add_le_add_right (Nat.add_le_add_right hm _) _).trans K
    have K2 : ((mass 384 T t.sem.L d e : ℕ) : ℝ) +
        384 * ((∑ i, ((if br' i then (tab 192 tF (e i - d) : ℝ) else tab 192 tF (e i)) +
        t.sem.mu (c i) * (tab 192 tJ (e i) + tab 192 tJ (e i - d)))) +
        ((o.map fun p => tab 384 tX (e (pt p.1) - e (pt p.2))).sum : ℕ)) +
        384 * tab 192 tS d ≤ t.cap + 4644864 * o.length := by exact_mod_cast K'
    rw [hcap] at K2
    push_cast at K2 ⊢
    linarith

end

end FourTiesColour
