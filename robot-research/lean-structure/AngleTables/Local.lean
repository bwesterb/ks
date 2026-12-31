import AngleTables.Bridge

/-!
# A finished problem gives a bound for a centre or for a private ray
-/

namespace AngleTables

open WeightedWinners Real
open Finset hiding fold
open TurnsHarmonic (F2 jc js Pairing azi rat)
open MarkedComparisons (pen rew gg)
open TriangleRules (E)

/-- Second base: one period is `0 … 384`, and by reflection `0 … 192` suffices. -/
theorem norm_alpha (x : ℝ) : ∃ ε q : ℤ, (ε = 1 ∨ ε = -1) ∧ 0 ≤ ε * x + 384 * q ∧ ε * x + 384 * q ≤ 192 := by
  have h1 := Int.floor_le (x / 384)
  have h2 := Int.lt_floor_add_one (x / 384)
  rw [le_div_iff₀ (by norm_num)] at h1
  rw [div_lt_iff₀ (by norm_num)] at h2
  by_cases h : x - 384 * ⌊x / 384⌋ ≤ 192
  · exact ⟨1, -⌊x / 384⌋, Or.inl rfl, by push_cast; linarith, by push_cast; linarith⟩
  · exact ⟨-1, ⌊x / 384⌋ + 1, Or.inr rfl, by push_cast; linarith, by push_cast; linarith⟩

theorem norm_theta (x : ℝ) : ∃ w : ℤ, 0 ≤ x + 768 * w ∧ x + 768 * w < 768 := by
  have h1 := Int.floor_le (x / 768)
  have h2 := Int.lt_floor_add_one (x / 768)
  rw [le_div_iff₀ (by norm_num)] at h1
  rw [div_lt_iff₀ (by norm_num)] at h2
  exact ⟨-⌊x / 768⌋, by push_cast; linarith, by push_cast; linarith⟩

theorem near_sgn {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {d : ℤ} {x : ℝ} (h : |(d : ℝ) - x| < 1) (y : ℤ) :
    |((ε * d + y : ℤ) : ℝ) - (ε * x + y)| < 1 := by
  have : ((ε * d + y : ℤ) : ℝ) - (ε * x + y) = ε * (d - x) := by push_cast; ring
  rw [this, abs_mul]
  rcases hε with rfl | rfl <;> simpa using h

section
variable {t : Task} {m : ℕ} {lab : Fin m → Lab}

theorem Task.good.getD_cl (ht : t.good) {l : Lab} (hl : l ∈ t.sl) : t.cl.getD (t.cl.idxOf l) .n = l := by
  have h := List.idxOf_lt_length_of_mem (ht.2.1 l hl)
  rw [List.getD_eq_getElem _ _ h, List.getElem_idxOf]

theorem lab_mem (hp : (List.ofFn lab).Perm t.sl) (i : Fin m) : lab i ∈ t.sl :=
  hp.mem_iff.1 (List.mem_ofFn.2 ⟨i, rfl⟩)

theorem comp_perm (hp : (List.ofFn lab).Perm t.sl) (σ : Equiv.Perm (Fin m)) : (List.ofFn (lab ∘ σ)).Perm t.sl :=
  (Equiv.Perm.ofFn_comp_perm σ lab).trans hp

/-- Sorted by classes, the blockers are those of the problem, in the same order. -/
theorem sort_eq (ht : t.good) (hp : (List.ofFn lab).Perm t.sl) (σ : Equiv.Perm (Fin m))
    (hσ : Monotone fun i => t.cl.idxOf (lab (σ i))) : List.ofFn (lab ∘ σ) = t.sl := by
  have h1 := comp_perm hp σ
  have h2 : (List.ofFn (lab ∘ σ)).map (t.cl.idxOf ·) = t.sl.map (t.cl.idxOf ·) := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ?_ (ht.1 ▸ ht.2.2.1) (h1.map _)
    rw [List.map_ofFn, List.pairwise_ofFn]
    exact fun i j hij => hσ hij.le
  have inj : ∀ x ∈ List.ofFn (lab ∘ σ), ∀ y ∈ t.sl, t.cl.idxOf x = t.cl.idxOf y → x = y := fun x hx y hy e => by
    rw [← ht.getD_cl (h1.mem_iff.1 hx), e, ht.getD_cl hy]
  have hl := h1.length_eq
  refine List.ext_getElem hl fun i h3 h4 => inj _ (List.getElem_mem _) _ (List.getElem_mem _) ?_
  have := congrArg (fun l => l.getD i 0) h2
  simp only at this
  rwa [List.getD_eq_getElem _ _ (by simpa using h3), List.getD_eq_getElem _ _ (by simpa using h4), List.getElem_map, List.getElem_map] at this

/-- Sorting: a permutation and the sorted positions. -/
theorem sorting (ht : t.good) (hp : (List.ofFn lab).Perm t.sl) (y : Fin m → ℝ)
    (hy : ∀ k, ((t.wof (lab k)).1 : ℝ) ≤ y k ∧ y k ≤ (t.wof (lab k)).2.1) : ∃ (σ : Equiv.Perm (Fin m)) (δ : ℕ → ℝ),
      List.ofFn (lab ∘ σ) = t.sl ∧ (∀ i, 0 ≤ δ i) ∧ Srt t.win t.cs δ ∧ ∀ i : Fin m, δ i = y (σ i) := by
  let f : Fin m → ℕ ×ₗ ℝ := fun k => toLex (t.cl.idxOf (lab k), y k)
  let σ := Tuple.sort f
  have mono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have mc : Monotone fun i => t.cl.idxOf (lab (σ i)) := fun i j hij => by
    have := mono hij
    rw [Prod.Lex.le_iff] at this
    rcases this with h | h
    exacts [h.le, h.1.le]
  have hs := sort_eq ht hp σ mc
  let δ : ℕ → ℝ := fun i => if h : i < m then y (σ ⟨i, h⟩) else 0
  have hlm : t.sl.length = m := by rw [← hs, List.length_ofFn]
  have hl : t.cs.length = m := by rw [ht.1, List.length_map, hlm]
  have gs : ∀ i (hi : i < m) (hi' : i < t.sl.length), t.sl[i] = lab (σ ⟨i, hi⟩) := fun i hi hi' => by
    simp only [← hs, List.getElem_ofFn, Function.comp]
  refine ⟨σ, δ, hs, fun i => ?_, srt_of _ _ _ (fun i hi hi' => ?_) fun i hi e => ?_, fun i => by simp [δ]⟩
  · simp only [δ]; split_ifs
    exacts [(Nat.cast_nonneg _).trans (hy _).1, le_rfl]
  · have h1 : i < m := hl ▸ hi
    have e : t.win[i] = t.wof (lab (σ ⟨i, h1⟩)) := by
      have h2 := ht.2.2.2.1
      have h3 : i < (t.sl.map t.wof).length := by rw [List.length_map, hlm]; exact h1
      rw [← gs i h1 (by omega)]
      have : t.win[i] = (t.sl.map t.wof)[i] := by congr 1
      rw [this, List.getElem_map]
    rw [e]
    simp only [δ, h1, dite_true]
    exact hy _
  · have h2 : i + 1 < m := hl ▸ hi
    have h1 : i < m := by omega
    have g : ∀ j (hj : j < m), t.cs.getD j 0 = t.cl.idxOf (lab (σ ⟨j, hj⟩)) := fun j hj => by
      rw [List.getD_eq_getElem _ _ (by omega)]
      have : t.cs[j]'(by omega) = (t.sl.map (t.cl.idxOf ·))[j]'(by rw [List.length_map]; omega) := by congr 1; exact ht.1
      rw [this, List.getElem_map, gs j hj]
    rw [g i h1, g _ h2] at e
    simp only [δ, h1, h2, dite_true]
    have := mono (show (⟨i, h1⟩ : Fin m) ≤ ⟨i + 1, h2⟩ from Fin.mk_le_mk.2 (by omega))
    rw [Prod.Lex.le_iff] at this
    rcases this with h | h
    · exact absurd e h.ne
    · exact h.2

theorem res_le (l : Lab) : l.res ≤ 9000 := by cases l <;> simp [Lab.res]

theorem rs_le (t : Task) (i : ℕ) : t.rs.getD i 0 ≤ 9000 := by
  by_cases h : i < t.rs.length
  · rw [List.getD_eq_getElem _ _ h]
    have := List.getElem_mem h
    generalize t.rs[i] = x at this
    unfold Task.rs at this
    rcases List.mem_append.1 this with h | h
    · split_ifs at h
      · simp at h; omega
      · simp at h
    · obtain ⟨l, -, rfl⟩ := List.mem_map.1 h
      exact res_le l
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]; norm_num

theorem jc0 : jc 0 = -77 / 64 := by unfold jc; norm_num

/-- **Private rays**: a finished problem gives the bound for the positions in its windows, after a rotation by a multiple of 90
degrees and perhaps a reflection. -/
theorem private_task [NeZero m] (ht : t.good) (hcen : t.cen = false) (hz : t.z = false) (hok : t.OK 0 0)
    (hp : (List.ofFn lab).Perm t.sl) {C : ℝ} (hcap : (t.cap : ℝ) = 768 * C + 2772000 * ∑ i, ((lab i).mu : ℝ))
    {a b c' : E} (hF : Polygon.Frame a b c') (θ : Fin m → ℝ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (q : ℤ)
    (hw : ∀ i, ∃ w : ℤ, ((t.wof (lab i)).1 : ℝ) ≤ ε * (θ i / hh 768) + 384 * q + 768 * w ∧
      ε * (θ i / hh 768) + 384 * q + 768 * w ≤ (t.wof (lab i)).2.1) :
    ∃ M : Finset (Fin m × Fin m), Pairing M ∧
      10 ^ 7 * PatternRule.dir.real (WeightedWinners.WLoss a b c' (fun _ : Fin 1 => 0) θ fun i => (lab i).ratio)
        + ∑ i, max 0 (18000 * pen (θ i) - (lab i).res) + 3000 * ∑ i, ((lab i).mu : ℝ) * jc (F2 (θ i))
        - ∑ p ∈ M, max 0 (18000 * rew (θ p.1) (θ p.2) - (lab p.1).res - (lab p.2).res) ≤ C := by
  have hp0 := hh_pos (n := 768) (by norm_num)
  choose w w0 w1 using hw
  obtain ⟨σ, δ, s1, s2, s4, s5⟩ := sorting ht hp (fun i => ε * (θ i / hh 768) + 384 * q + 768 * w i) fun k => ⟨w0 k, w1 k⟩
  have hlm : t.sl.length = m := by rw [← s1, List.length_ofFn]
  have hl : t.cs.length = m := by rw [ht.1, List.length_map, hlm]
  have gs : ∀ i (hi : i < m) (hi' : i < t.sl.length), t.sl[i] = lab (σ ⟨i, hi⟩) := fun i hi hi' => by
    simp only [← s1, List.getElem_ofFn, Function.comp]
  have g : ∀ j (hj : j < m), t.cs.getD j 0 = t.cl.idxOf (lab (σ ⟨j, hj⟩)) := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by omega)]
    have : t.cs[j]'(by omega) = (t.sl.map (t.cl.idxOf ·))[j]'(by rw [List.length_map]; omega) := by congr 1; exact ht.1
    rw [this, List.getElem_map, gs j hj]
  have gl : ∀ i, t.cl.getD (t.cl.idxOf (lab i)) .n = lab i := fun i => ht.getD_cl (lab_mem hp i)
  obtain ⟨ds, h0, -, key⟩ := hok
  obtain ⟨mi, hi, mj, hj, v, hv, bt, key⟩ := key δ s2 s4
  obtain ⟨br, hbr⟩ := gsum_eq t.dat t.sem t.cs bt
  have hN : t.N = m := by unfold Task.N; rw [hz, hl]; simp
  let pt : ℕ → Fin m := fun i => if h : i < m then σ ⟨i, h⟩ else σ 0
  have pt1 : ∀ i (h : i < m), pt i = σ ⟨i, h⟩ := fun i h => dite_eq_left h
  have inj : ∀ i < m, ∀ j < m, pt i = pt j → i = j := fun i hi j hj e => by
    rw [pt1 i hi, pt1 j hj] at e; simpa using σ.injective e
  have hrs : ∀ i < m, ((lab (pt i)).res : ℝ) = t.rs.getD i 0 := fun i hi => by
    have : t.rs = t.sl.map Lab.res := by unfold Task.rs; rw [hz]; simp
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_map]; omega), List.getElem_map, gs i hi, pt1 i hi]
  obtain ⟨oi, bi⟩ := ht.mats hi
  obtain ⟨oj, bj⟩ := ht.mats hj
  rw [hN] at oi oj
  obtain ⟨Mi, mi1, mi2⟩ := pairs (a := 0) inj oi θ (ρ := fun i => ((lab i).res : ℝ)) hrs (rs_le t)
  obtain ⟨Mj, mj1, mj2⟩ := pairs (a := 0) inj oj θ (ρ := fun i => ((lab i).res : ℝ)) hrs (rs_le t)
  rw [← bi] at mi2
  rw [← bj] at mj2
  set Ri := ∑ p ∈ Mi, max 0 (18000 * rew (θ p.1) (θ p.2) - ((lab p.1).res : ℝ) - (lab p.2).res) with hRi
  set Rj := ∑ p ∈ Mj, max 0 (18000 * rew (θ p.1) (θ p.2) - ((lab p.1).res : ℝ) - (lab p.2).res) with hRj
  have pF : ∀ i, PenOK 0 (fun k => θ k / hh 768) (max 0 (18000 * pen (θ i) - (lab i).res) + (lab i).mu * (3000 * (jc (F2 (θ i)) - jc 0)))
      fun _ e => (tab 384 (lab i).F (e i) : ℝ) + (lab i).mu * tab 384 tJ (e i) := fun i => by
    have a1 := PenOK.pos (a := 0) (t := fun k => θ k / hh 768) (u_F (lab i)) i
    have a2 := PenOK.pos (a := 0) (t := fun k => θ k / hh 768) u_J i
    simp only [div_mul_cancel₀ _ hp0.ne'] at a1 a2
    exact a1.add (a2.mul (Nat.cast_nonneg _))
  have pens := (PenOK.sum univ fun i _ => pF i).add ((mi2.mul (c := (v : ℝ) / 4) (by positivity)).add
    (mj2.mul (c := ((4 - v : ℕ) : ℝ) / 4) (by positivity)))
  have pTs : ∀ i, PE 768 (tab 768 (lab i).T) := fun i => pe768_tab _
  have hv4 : (v : ℝ) + ((4 - v : ℕ) : ℝ) = 4 := by rw [Nat.cast_sub hv]; push_cast; ring
  have L := lattice (n := 768) (by norm_num) (r := fun i => (lab i).ratio) (T := fun i => tab 768 (lab i).T) pTs (pe_double (pe384 tL))
    (fun i => u_T (lab i)) d_L
    hF (fun _ : Fin 1 => (0 : ℝ)) (α := 0) (fun _ => Or.inl rfl) θ (C := (t.cap : ℝ) / 768) (by rw [zero_div]; exact pens) (fun d e hd he => ?_)
  · have e0 : ∑ i, (max 0 (18000 * pen (θ i) - (lab i).res) + (lab i).mu * (3000 * (jc (F2 (θ i)) - jc 0))) =
        ∑ i, max 0 (18000 * pen (θ i) - (lab i).res) + 3000 * ∑ i, ((lab i).mu : ℝ) * jc (F2 (θ i)) + 2772000 / 768 * ∑ i, ((lab i).mu : ℝ) := by
      have e1 : ∑ i, ((lab i).mu : ℝ) * (3000 * (jc (F2 (θ i)) - jc 0)) =
          3000 * ∑ i, ((lab i).mu : ℝ) * jc (F2 (θ i)) + 2772000 / 768 * ∑ i, ((lab i).mu : ℝ) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [jc0]; ring
      rw [Finset.sum_add_distrib, e1, add_assoc]
    rw [e0, hcap] at L
    set Z := 10 ^ 7 * PatternRule.dir.real (WeightedWinners.WLoss a b c' (fun _ : Fin 1 => 0) θ fun i => (lab i).ratio)
        + ∑ i, max 0 (18000 * pen (θ i) - (lab i).res) + 3000 * ∑ i, ((lab i).mu : ℝ) * jc (F2 (θ i)) with hZ
    have := mix_le hv (x := Z - Ri) (y := Z - Rj) (C := C) (by
      have : (v : ℝ) / 4 * (Z - Ri) + ((4 - v : ℕ) : ℝ) / 4 * (Z - Rj) =
        (v + ((4 - v : ℕ) : ℝ)) / 4 * Z + (v / 4 * -Ri + ((4 - v : ℕ) : ℝ) / 4 * -Rj) := by ring
      rw [this, hv4]
      linarith)
    rcases this with h | h
    exacts [⟨Mi, mi1, h⟩, ⟨Mj, mj1, h⟩]
  · have hd0 : d = 0 := by
      rw [zero_div, sub_zero] at hd
      have : |d| < 1 := by exact_mod_cast hd
      exact Int.abs_lt_one_iff.1 this
    subst hd0
    let e2 : ℕ → ℤ := fun i => if h : i < m then ε * e (σ ⟨i, h⟩) + 768 * w (σ ⟨i, h⟩) else 0
    have e2' : ∀ i (h : i < m), e2 i = ε * e (σ ⟨i, h⟩) + 768 * w (σ ⟨i, h⟩) := fun i h => dite_eq_left h
    have K := key 0 h0 (fun i => e2 i + 384 * q) fun i hi => by
      have hi : i < m := hl ▸ hi
      have := near_sgn hε (he (σ ⟨i, hi⟩)) (384 * q + 768 * w (σ ⟨i, hi⟩))
      have q2 := s5 ⟨i, hi⟩
      simp only at q2
      rw [e2' i hi, q2]; push_cast at this ⊢; rw [← add_assoc, ← add_assoc] at this; convert this using 2; ring
    rw [massL_shift hz hcen] at K
    have hm := mass_le_L (t := t) (N := m) (pt := pt) (T := fun i => tab 768 (lab i).T) (e := e) (e1 := e2) hε
      (by rw [hz, hl]; simp) (fun k => ⟨σ.symm k, (σ.symm k).2, by rw [pt1 _ (σ.symm k).2]; simp⟩)
      (fun i hi => by
        rw [pt1 i hi, hz]; simp only [Sem.at', Bool.false_eq_true, ite_false]; rw [g i hi]
        show _ = tab 768 (t.cl.getD _ .n).T
        rw [gl]) pTs
      (fun i hi => ⟨w (σ ⟨i, hi⟩), by rw [pt1 i hi, hz]; exact e2' i hi⟩) (d := 0) (d1 := 0) (q := 0) (by simp) (fun _ => rfl)
    have hG : Sem.Gsum t.dat t.sem t.cs bt (fun i => e2 i + 384 * q) 0 = ∑ i, (tab 384 (lab i).F (e i) + (lab i).mu * tab 384 tJ (e i)) := by
      rw [hbr, hl, ← Equiv.sum_comp σ, ← Fin.sum_univ_eq_sum_range (fun i => t.sem.G t.dat (t.cs.getD i 0) 0 (br i) (e2 i + 384 * q))]
      refine sum_congr rfl fun i _ => ?_
      rw [g i i.2, e2' i i.2]
      unfold Sem.G
      rw [ite_eq_right (show ¬ t.dat.cen = true by simp [Task.dat, hcen])]
      have h1 : ∀ H, tab 384 H (ε * e (σ i) + 768 * w (σ i) + 384 * q) = tab 384 H (e (σ i)) := fun H => by
        rw [← (pe384 H).mv hε (e (σ i)) (2 * w (σ i) + q)]; congr 1; push_cast; ring
      show tab 384 (t.cl.getD _ .n).F _ + (t.cl.getD _ .n).mu * tab 384 tJ _ = _
      rw [gl, h1, h1]
    have hX : ∀ o : List (ℕ × ℕ), okO m o = true → t.sem.Xs t.dat.z (fun i => e2 i + 384 * q) o =
        (o.map fun p => tab 768 tX (e (pt p.1) - e (pt p.2))).sum := fun o ho => by
      rw [xs_eq]; congr 1
      refine List.map_congr_left fun p hp => ?_
      rw [okO, Bool.and_eq_true] at ho
      have := List.all_eq_true.1 ho.1 p hp
      simp only [Bool.and_eq_true, Nat.blt_eq] at this
      obtain ⟨⟨p1, p2⟩, -⟩ := this
      rw [show t.dat.z = false from hz]
      show tab 768 tX (e2 p.1 + 384 * q - (e2 p.2 + 384 * q)) = _
      rw [e2' _ p1, e2' _ p2, pt1 _ p1, pt1 _ p2, ← (pe768_tab tX).mv hε (e (σ ⟨p.1, p1⟩) - e (σ ⟨p.2, p2⟩)) (w (σ ⟨p.1, p1⟩) - w (σ ⟨p.2, p2⟩))]
      congr 1; push_cast; ring
    have hcst : t.sem.cst t.dat 0 = 0 := by unfold Sem.cst; rw [ite_eq_right (show ¬ t.dat.cen = true by simp [Task.dat, hcen])]
    rw [hG, hX _ oi, hX _ oj, hcst, add_zero] at K
    have hm' := Nat.mul_le_mul_left 4 (Nat.add_le_add_right hm (768 * ∑ i, (tab 384 (lab i).F (e i) + (lab i).mu * tab 384 tJ (e i))))
    have K' := (Nat.add_le_add_right hm' _).trans K
    have K2 : (4 : ℝ) * ((mass 768 (fun i => tab 768 (lab i).T) (tab 384 tL) 0 e : ℕ) + 768 * ∑ i, ((tab 384 (lab i).F (e i) : ℝ) + (lab i).mu * tab 384 tJ (e i))) +
        768 * (v * (mi.1.map fun p => tab 768 tX (e (pt p.1) - e (pt p.2))).sum + ((4 - v : ℕ) : ℝ) * (mj.1.map fun p => tab 768 tX (e (pt p.1) - e (pt p.2))).sum) ≤
        4 * t.cap + (v * mi.2 + ((4 - v : ℕ) : ℝ) * mj.2) := by exact_mod_cast K'
    show ((mass 768 (fun i => tab 768 (lab i).T) (tab 384 tL) 0 e : ℕ) : ℝ) + ((768 : ℕ) : ℝ) * _ ≤ _
    push_cast at K2 ⊢
    linarith


/-! ### Centres -/

theorem pe_lo {z : ℕ} (hz : z ≤ 1) (e : ℕ → ℤ) {i : ℕ} (hi : i < z) : Sem.pe (decide (z = 1)) e i = 0 := by
  obtain rfl : z = 1 := by omega
  obtain rfl : i = 0 := by omega
  rfl

theorem pe_hi {z : ℕ} (hz : z ≤ 1) (e : ℕ → ℤ) (i : ℕ) : Sem.pe (decide (z = 1)) e (z + i) = e i := by
  interval_cases z
  · simp [Sem.pe]
  · rw [add_comm]; rfl

theorem at_lo (S : Sem) {z : ℕ} (hz : z ≤ 1) (cs : List ℕ) {i : ℕ} (hi : i < z) : S.at' (decide (z = 1)) cs i = S.T0 := by
  obtain rfl : z = 1 := by omega
  obtain rfl : i = 0 := by omega
  rfl

theorem at_hi (S : Sem) {z : ℕ} (hz : z ≤ 1) (cs : List ℕ) (i : ℕ) : S.at' (decide (z = 1)) cs (z + i) = S.T (cs.getD i 0) := by
  interval_cases z
  · simp [Sem.at']
  · rw [add_comm]; rfl

theorem zz_add {z : ℕ} (hz : z ≤ 1) (m : ℕ) : z + m = (if decide (z = 1) = true then 1 else 0) + m := by
  interval_cases z <;> simp

theorem zz_mul {z : ℕ} (hz : z ≤ 1) (A : ℕ) : (if decide (z = 1) = true then A else 0) = z * A := by
  interval_cases z <;> simp

theorem getD_zero : ∀ (l : List ℕ), (∀ x ∈ l, x = 0) → ∀ i, l.getD i 0 = 0
  | [], _, _ => by simp
  | x :: l, h, 0 => h x (by simp)
  | x :: l, h, i + 1 => by rw [List.getD_cons_succ]; exact getD_zero l (fun y hy => h y (by simp [hy])) i

theorem pen_nonneg (x : ℝ) : 0 ≤ pen x := le_max_left _ _

/-- **Centres.**  `s i`: is the neighbour `i` a centre?  The labels must have the right factors, and no reserves. -/
theorem centre_task [NeZero m] {z : ℕ} (hz1 : z ≤ 1) (ht : t.good) (hcen : t.cen = true) (hz : t.z = decide (z = 1))
    (hok : ∀ a, 0 ≤ a → a < 192 → t.OK a (a + 1)) (hp : (List.ofFn lab).Perm t.sl) (hw : ∀ v ∈ t.win, v.1 = 0 ∧ v.2.1 = 768)
    {s : Fin m → Bool} {r cap : ℝ} (hr : ∀ i, (lab i).ratio = if s i then 1 else 1 / r)
    (hmu : ∀ i, ((lab i).mu : ℝ) = if s i then 2 else 1) (hres : ∀ l ∈ t.sl, l.res = 0)
    (hcap : (t.cap : ℝ) = 768 * cap + 2772000 * (z + 2 * ∑ i, ((lab i).mu : ℝ))) : MarkedComparisons.CentreBound z s r cap := by
  intro a b c' hF α θ
  have hp0 := hh_pos (n := 768) (by norm_num)
  obtain ⟨ε, q, hε, q0, q1⟩ := norm_alpha (α / hh 768)
  set y := (ε : ℝ) * (α / hh 768) + 384 * q with hy
  choose w w0 w1 using fun i => norm_theta (ε * (θ i / hh 768))
  have hwof : ∀ i, (t.wof (lab i)).1 = 0 ∧ (t.wof (lab i)).2.1 = 768 := fun i => hw _ (by
    rw [ht.2.2.2.1]; exact List.mem_map_of_mem (lab_mem hp i))
  obtain ⟨σ, δ, s1, s2, s4, s5⟩ := sorting ht hp (fun i => ε * (θ i / hh 768) + 768 * w i) fun k => by
    rw [(hwof k).1, (hwof k).2]; push_cast; exact ⟨w0 k, (w1 k).le⟩
  have hlm : t.sl.length = m := by rw [← s1, List.length_ofFn]
  have hl : t.cs.length = m := by rw [ht.1, List.length_map, hlm]
  have gs : ∀ i (hi : i < m) (hi' : i < t.sl.length), t.sl[i] = lab (σ ⟨i, hi⟩) := fun i hi hi' => by
    simp only [← s1, List.getElem_ofFn, Function.comp]
  have g : ∀ j (hj : j < m), t.cs.getD j 0 = t.cl.idxOf (lab (σ ⟨j, hj⟩)) := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by omega)]
    have : t.cs[j]'(by omega) = (t.sl.map (t.cl.idxOf ·))[j]'(by rw [List.length_map]; omega) := by congr 1; exact ht.1
    rw [this, List.getElem_map, gs j hj]
  have gl : ∀ i, t.cl.getD (t.cl.idxOf (lab i)) .n = lab i := fun i => ht.getD_cl (lab_mem hp i)
  have hN : t.N = z + m := by unfold Task.N; rw [hz, hl]; exact (zz_add hz1 m).symm
  -- the block
  let n0 : ℕ := min ⌊y⌋₊ 191
  have hblock : ∀ d1 : ℤ, |(d1 : ℝ) - y| < 1 → d1 = n0 ∨ d1 = n0 + 1 := by
    intro d1 h
    have h := abs_lt.1 h
    have f1 := Nat.floor_le q0
    have f2 := Nat.lt_floor_add_one y
    by_cases h95 : ⌊y⌋₊ ≤ 191
    · have e : n0 = ⌊y⌋₊ := min_eq_left h95
      rw [e]
      have a1 : (d1 : ℝ) < ((⌊y⌋₊ + 2 : ℤ) : ℝ) := by push_cast; linarith
      have a2 : ((⌊y⌋₊ - 1 : ℤ) : ℝ) < d1 := by push_cast; linarith
      have a1 : d1 < ⌊y⌋₊ + 2 := by exact_mod_cast a1
      have a2 : (⌊y⌋₊ : ℤ) - 1 < d1 := by exact_mod_cast a2
      omega
    · have e : n0 = 191 := min_eq_right (by omega)
      have h96 : (192 : ℝ) ≤ y := (show (192 : ℝ) ≤ (⌊y⌋₊ : ℝ) by exact_mod_cast (show 192 ≤ ⌊y⌋₊ by omega)).trans f1
      rw [e]
      have a1 : (d1 : ℝ) < ((193 : ℤ) : ℝ) := by push_cast; linarith
      have a2 : ((191 : ℤ) : ℝ) < d1 := by push_cast; linarith
      have a1 : d1 < 193 := by exact_mod_cast a1
      have a2 : 191 < d1 := by exact_mod_cast a2
      push_cast; omega
  obtain ⟨ds, h0, h1, key⟩ := hok n0 (Nat.zero_le _) (by have : n0 ≤ 191 := min_le_right _ _; omega)
  obtain ⟨mi, hi, mj, hj, v, hv, bt, key⟩ := key δ s2 s4
  obtain ⟨br, hbr⟩ := gsum_eq t.dat t.sem t.cs bt
  let br' : Fin m → Bool := fun i => br (σ.symm i)
  -- the points
  let pt : ℕ → Fin z ⊕ Fin m := fun i => if h : i < z then Sum.inl ⟨i, h⟩ else
    if h : i - z < m then Sum.inr (σ ⟨i - z, h⟩) else Sum.inr 0
  have pt0 : ∀ i (h : i < z), pt i = Sum.inl ⟨i, h⟩ := fun i h => dite_eq_left h
  have pt1 : ∀ i (h : i < m), pt (z + i) = Sum.inr (σ ⟨i, h⟩) := fun i h => by
    simp only [pt]
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    congr 3; simp
  have split : ∀ i < z + m, i < z ∨ ∃ j < m, i = z + j := fun i hi => by
    by_cases h : i < z
    exacts [Or.inl h, Or.inr ⟨i - z, by omega, by omega⟩]
  have inj : ∀ i < z + m, ∀ j < z + m, pt i = pt j → i = j := by
    intro i hi j hj e
    rcases split i hi with h | ⟨i', h, rfl⟩ <;> rcases split j hj with h' | ⟨j', h', rfl⟩
    · rw [pt0 i h, pt0 j h'] at e; have := Fin.mk.inj (Sum.inl.inj e); exact this
    · rw [pt0 i h, pt1 j' h'] at e; cases e
    · rw [pt1 i' h, pt0 j h'] at e; cases e
    · rw [pt1 i' h, pt1 j' h'] at e
      have := σ.injective (Sum.inr.inj e)
      simp at this; omega
  have hrs : ∀ i < z + m, (0 : ℝ) = t.rs.getD i 0 := fun i _ => by
    rw [getD_zero t.rs (fun x hx => ?_), Nat.cast_zero]
    unfold Task.rs at hx
    rcases List.mem_append.1 hx with h | h
    · split_ifs at h <;> simp at h; exact h
    · obtain ⟨l, hl', rfl⟩ := List.mem_map.1 h; exact hres l hl'
  obtain ⟨oi, bi⟩ := ht.mats hi
  obtain ⟨oj, bj⟩ := ht.mats hj
  rw [hN] at oi oj
  obtain ⟨Mi, mi1, mi2⟩ := pairs (a := α / hh 768) inj oi (azi z θ) (ρ := fun _ => (0 : ℝ)) hrs (rs_le t)
  obtain ⟨Mj, mj1, mj2⟩ := pairs (a := α / hh 768) inj oj (azi z θ) (ρ := fun _ => (0 : ℝ)) hrs (rs_le t)
  rw [← bi] at mi2
  rw [← bj] at mj2
  have hR : ∀ M : Finset ((Fin z ⊕ Fin m) × (Fin z ⊕ Fin m)), ∑ p ∈ M, max 0 (18000 * rew (azi z θ p.1) (azi z θ p.2) - 0 - 0) =
      18000 * ∑ p ∈ M, rew (azi z θ p.1) (azi z θ p.2) := fun M => by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun p _ => ?_
    have : 0 ≤ rew (azi z θ p.1) (azi z θ p.2) := le_max_left _ _
    rw [sub_zero, sub_zero, max_eq_right (by positivity)]
  simp only [hR] at mi2 mj2
  set Ri := 18000 * ∑ p ∈ Mi, rew (azi z θ p.1) (azi z θ p.2) with hRi
  set Rj := 18000 * ∑ p ∈ Mj, rew (azi z θ p.1) (azi z θ p.2) with hRj
  set t' : Fin z ⊕ Fin m → ℝ := fun k => azi z θ k / hh 768 with ht'
  have ti : ∀ i, t' (Sum.inr i) * hh 768 = θ i := fun i => div_mul_cancel₀ _ hp0.ne'
  have ta : α / hh 768 * hh 768 = α := div_mul_cancel₀ _ hp0.ne'
  have tr : ∀ i, (t' (Sum.inr i) - α / hh 768) * hh 768 = θ i - α := fun i => by rw [sub_mul, ti, ta]
  -- the penalties
  have p0 : PenOK (α / hh 768) t' (3000 * js (F2 α) + z * (max 0 (18000 * pen α - ((0 : ℕ) : ℝ)) + 3000 * (jc (F2 α) - jc 0)))
      fun d _ => (tab 384 tS d : ℝ) + z * (tab 384 tF d + tab 384 tJ d) := by
    have a1 := PenOK.base (a := α / hh 768) (t := t') u_S
    have a2 := PenOK.base (a := α / hh 768) (t := t') uF_F
    have a3 := PenOK.base (a := α / hh 768) (t := t') u_J
    simp only [ta] at a1 a2 a3
    exact a1.add ((a2.add a3).mul (Nat.cast_nonneg z))
  have pi : ∀ i, PenOK (α / hh 768) t' ((if br' i then max 0 (18000 * pen (θ i - α) - (lab i).res) else max 0 (18000 * pen (θ i) - (lab i).res)) +
        (lab i).mu * (3000 * (jc (F2 (θ i)) - jc 0) + 3000 * (jc (F2 (θ i - α)) - jc 0)))
      fun d e => (if br' i then (tab 384 (lab i).F (e (Sum.inr i) - d) : ℝ) else tab 384 (lab i).F (e (Sum.inr i))) +
        (lab i).mu * (tab 384 tJ (e (Sum.inr i)) + tab 384 tJ (e (Sum.inr i) - d)) := fun i => by
    have a1 := PenOK.pos (a := α / hh 768) (t := t') (u_F (lab i)) (Sum.inr i)
    have a2 := PenOK.pos (a := α / hh 768) (t := t') u_J (Sum.inr i)
    have a3 := PenOK.rel (a := α / hh 768) (t := t') (u_F (lab i)) (Sum.inr i)
    have a4 := PenOK.rel (a := α / hh 768) (t := t') u_J (Sum.inr i)
    simp only [ti, tr] at a1 a2 a3 a4
    cases br' i
    · exact a1.add ((a2.add a4).mul (Nat.cast_nonneg _))
    · exact a3.add ((a2.add a4).mul (Nat.cast_nonneg _))
  have pens := (p0.add (PenOK.sum univ fun i _ => pi i)).add ((mi2.mul (c := (v : ℝ) / 4) (by positivity)).add
    (mj2.mul (c := ((4 - v : ℕ) : ℝ) / 4) (by positivity)))
  let T : Fin z ⊕ Fin m → ℤ → ℕ := Sum.elim (fun _ => tab 768 tN) fun i => tab 768 (lab i).T
  have pTs : ∀ k, PE 768 (T k) := fun k => by cases k <;> exact pe768_tab _
  have uT : ∀ k, Up (fun x => 10 ^ 7 * |wave (rat z s r k) (x * hh 768)|) (T k) := fun k => by
    rcases k with k | k
    · exact uT_N
    · have := u_T (lab k); rw [hr] at this; exact this
  have hv4 : (v : ℝ) + ((4 - v : ℕ) : ℝ) = 4 := by rw [Nat.cast_sub hv]; push_cast; ring
  have : Nonempty (Fin z ⊕ Fin m) := ⟨Sum.inr 0⟩
  have L := lattice (n := 768) (by norm_num) (r := rat z s r) (T := T) pTs (pe_double (pe384 tL)) uT d_L
    hF ![0, α] (α := α) (fun i => by fin_cases i <;> simp) (azi z θ) (C := (t.cap : ℝ) / 768)
    pens (fun d e hd he => ?_)
  · have low1 : 18000 * ∑ i, min (pen (θ i)) (pen (θ i - α)) ≤
        ∑ i, (if br' i then max 0 (18000 * pen (θ i - α) - ((lab i).res : ℝ)) else max 0 (18000 * pen (θ i) - (lab i).res)) := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [hres _ (lab_mem hp i), Nat.cast_zero]
      split_ifs
      · linarith [min_le_right (pen (θ i)) (pen (θ i - α)), le_max_right 0 (18000 * pen (θ i - α) - 0)]
      · linarith [min_le_left (pen (θ i)) (pen (θ i - α)), le_max_right 0 (18000 * pen (θ i) - 0)]
    have low2 : ∑ i, ((lab i).mu : ℝ) * (3000 * (jc (F2 (θ i)) - jc 0) + 3000 * (jc (F2 (θ i - α)) - jc 0)) =
        3000 * (∑ i, (if s i then (2 : ℝ) else 1) * (jc (F2 (θ i)) + jc (F2 (θ i - α)))) + 2772000 / 768 * (2 * ∑ i, ((lab i).mu : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [jc0, hmu]; ring
    have low3 : (z : ℝ) * (18000 * pen α) ≤ z * max 0 (18000 * pen α - ((0 : ℕ) : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have := le_max_right 0 (18000 * pen α - ((0 : ℕ) : ℝ))
      rw [Nat.cast_zero] at this ⊢; linarith
    rw [Finset.sum_add_distrib, low2, jc0, hcap] at L
    have low4 : (z : ℝ) * (max 0 (18000 * pen α - ((0 : ℕ) : ℝ)) + 3000 * (jc (F2 α) - -77 / 64)) =
        z * max 0 (18000 * pen α - ((0 : ℕ) : ℝ)) + 3000 * (z * jc (F2 α)) + 2772000 / 768 * z := by ring
    rw [low4] at L
    have low5 : (z : ℝ) * (18000 * pen α) = 18000 * (z * pen α) := by ring
    rw [low5] at low3
    have low6 : (768 * cap + 2772000 * (z + 2 * ∑ i, ((lab i).mu : ℝ))) / 768 = cap + 2772000 / 768 * z + 2772000 / 768 * (2 * ∑ i, ((lab i).mu : ℝ)) := by ring
    rw [low6] at L
    change 10 ^ 7 * PatternRule.dir.real (WeightedWinners.WLoss a b c' ![0, α] (azi z θ) (rat z s r)) + _ ≤ _ at L
    set Z := 10 ^ 7 * PatternRule.dir.real (WeightedWinners.WLoss a b c' ![0, α] (azi z θ) (rat z s r))
      + 18000 * (z * pen α + ∑ i, min (pen (θ i)) (pen (θ i - α)))
      + 3000 * (js (F2 α) + z * jc (F2 α)
          + ∑ i, (if s i then 2 else 1) * (jc (F2 (θ i)) + jc (F2 (θ i - α)))) with hZ
    have := mix_le hv (x := Z - Ri) (y := Z - Rj) (C := cap) (by
      have : (v : ℝ) / 4 * (Z - Ri) + ((4 - v : ℕ) : ℝ) / 4 * (Z - Rj) =
        (v + ((4 - v : ℕ) : ℝ)) / 4 * Z + (v / 4 * -Ri + ((4 - v : ℕ) : ℝ) / 4 * -Rj) := by ring
      rw [this, hv4, hZ]
      generalize PatternRule.dir.real (WeightedWinners.WLoss a b c' ![0, α] (azi z θ) (rat z s r)) = P at L ⊢
      generalize ∑ i, ((lab i).mu : ℝ) = U at L
      generalize ∑ i, (if s i = true then (2 : ℝ) else 1) * (jc (F2 (θ i)) + jc (F2 (θ i - α))) = V at L ⊢
      generalize (∑ i, if br' i = true then max 0 (18000 * pen (θ i - α) - ((lab i).res : ℝ)) else max 0 (18000 * pen (θ i) - ((lab i).res : ℝ))) = W at L low1
      generalize ∑ i, min (pen (θ i)) (pen (θ i - α)) = Y at low1 ⊢
      generalize max 0 (18000 * pen α - ((0 : ℕ) : ℝ)) = X at L low3
      generalize (z : ℝ) * X = X' at L low3
      generalize (z : ℝ) * pen α = X2 at low3 ⊢
      generalize (z : ℝ) * jc (F2 α) = X3 at L ⊢
      linarith only [L, low1, low3])
    rcases this with h | h
    exacts [⟨Mi, mi1, h⟩, ⟨Mj, mj1, h⟩]
  · have hd1 := near_sgn hε hd (384 * q)
    have hd2 := hblock (ε * d + 384 * q) (by rw [hy]; push_cast at hd1 ⊢; exact hd1)
    obtain ⟨d1, hd3, hd4⟩ : ∃ d1 : ℕ, d1 ∈ ds ∧ (d1 : ℤ) = ε * d + 384 * q := by
      rcases hd2 with h | h
      exacts [⟨n0, h0, h.symm⟩, ⟨n0 + 1, h1, by rw [h]; push_cast; ring⟩]
    let e1 : ℕ → ℤ := fun i => if h : i < m then ε * e (Sum.inr (σ ⟨i, h⟩)) + 768 * w (σ ⟨i, h⟩) else 0
    have e1' : ∀ i (h : i < m), e1 i = ε * e (Sum.inr (σ ⟨i, h⟩)) + 768 * w (σ ⟨i, h⟩) := fun i h => dite_eq_left h
    have ez : ∀ i, e (Sum.inl i) = 0 := fun i => by
      have := he (Sum.inl i)
      have h0 : azi z θ (Sum.inl i) = 0 := rfl
      rw [h0, zero_div, sub_zero] at this
      have : |e (Sum.inl i)| < 1 := by exact_mod_cast this
      exact Int.abs_lt_one_iff.1 this
    have K := key d1 hd3 e1 fun i hi => by
      have hi := hl ▸ hi
      have := near_sgn hε (he (Sum.inr (σ ⟨i, hi⟩))) (768 * w (σ ⟨i, hi⟩))
      have q2 := s5 ⟨i, hi⟩
      simp only at q2
      rw [e1' i hi, q2]; push_cast at this ⊢; exact this
    have ptpe : ∀ i < z + m, ∃ w' : ℤ, Sem.pe t.z e1 i = ε * e (pt i) + 768 * w' := fun i hi => by
      rw [hz]
      rcases split i hi with h | ⟨j, h, rfl⟩
      · exact ⟨0, by rw [pt0 i h, pe_lo hz1 _ h, ez]; ring⟩
      · exact ⟨w (σ ⟨j, h⟩), by rw [pt1 j h, pe_hi hz1, e1' j h]⟩
    have hm := mass_le_L (t := t) (N := z + m) (pt := pt) (T := T) (e := e) (e1 := e1) hε
      (by rw [hz, hl]; exact zz_add hz1 m)
      (fun k => by
        rcases k with i | i
        · exact ⟨i, by omega, pt0 i i.2⟩
        · exact ⟨z + σ.symm i, by omega, by rw [pt1 _ (σ.symm i).2]; simp⟩)
      (fun i hi => by
        rw [hz]
        rcases split i hi with h | ⟨j, h, rfl⟩
        · rw [pt0 i h, at_lo _ hz1 _ h]; rfl
        · rw [pt1 j h, at_hi _ hz1, g j h]
          show _ = tab 768 (t.cl.getD _ .n).T
          rw [gl]; rfl) pTs ptpe hd4 (fun h => by rw [hcen] at h; cases h)
    have mvd : ∀ H, tab 384 H d1 = tab 384 H d := fun H => by rw [hd4]; exact (pe384 H).mv hε d q
    have mve : ∀ H i, tab 384 H (ε * e (Sum.inr i) + 768 * w i) = tab 384 H (e (Sum.inr i)) := fun H i => by
      rw [← (pe384 H).mv hε (e (Sum.inr i)) (2 * w i)]; congr 1; push_cast; ring
    have mvr : ∀ H i, tab 384 H (ε * e (Sum.inr i) + 768 * w i - d1) = tab 384 H (e (Sum.inr i) - d) := fun H i => by
      rw [← (pe384 H).mv hε (e (Sum.inr i) - d) (2 * w i - q), hd4]; congr 1; push_cast; ring
    have hG : Sem.Gsum t.dat t.sem t.cs bt e1 d1 = ∑ i, ((if br' i then tab 384 (lab i).F (e (Sum.inr i) - d) else tab 384 (lab i).F (e (Sum.inr i))) +
        (lab i).mu * (tab 384 tJ (e (Sum.inr i)) + tab 384 tJ (e (Sum.inr i) - d))) := by
      rw [hbr, hl, ← Equiv.sum_comp σ, ← Fin.sum_univ_eq_sum_range (fun i => t.sem.G t.dat (t.cs.getD i 0) d1 (br i) (e1 i))]
      refine sum_congr rfl fun i _ => ?_
      rw [g i i.2, e1' i i.2]
      unfold Sem.G
      rw [ite_eq_left (show t.dat.cen = true from hcen)]
      show (if br i then tab 384 (t.cl.getD _ .n).F _ else tab 384 (t.cl.getD _ .n).F _) + (t.cl.getD _ .n).mu * (tab 384 tJ _ + tab 384 tJ _) = _
      rw [gl, mve, mve, mvr, mvr]
      simp only [br', Equiv.symm_apply_apply]
    have hX : ∀ o : List (ℕ × ℕ), okO (z + m) o = true → t.sem.Xs t.dat.z e1 o =
        (o.map fun p => tab 768 tX (e (pt p.1) - e (pt p.2))).sum := fun o ho => by
      rw [xs_eq]; congr 1
      refine List.map_congr_left fun p hp => ?_
      rw [okO, Bool.and_eq_true] at ho
      have := List.all_eq_true.1 ho.1 p hp
      simp only [Bool.and_eq_true, Nat.blt_eq] at this
      obtain ⟨⟨p1, p2⟩, -⟩ := this
      obtain ⟨x1, k1⟩ := ptpe _ p1
      obtain ⟨x2, k2⟩ := ptpe _ p2
      show tab 768 tX (Sem.pe t.z e1 p.1 - Sem.pe t.z e1 p.2) = _
      rw [k1, k2, ← (pe768_tab tX).mv hε (e (pt p.1) - e (pt p.2)) (x1 - x2)]
      congr 1; push_cast; ring
    have hcst : t.sem.cst t.dat d1 = 768 * (tab 384 tS d + z * (tab 384 tF d + tab 384 tJ d)) := by
      unfold Sem.cst
      rw [ite_eq_left (show t.dat.cen = true from hcen), show t.dat.z = decide (z = 1) from hz, zz_mul hz1]
      show 768 * (tab 384 tS d1 + z * (tab 384 tF d1 + tab 384 tJ d1)) = _
      rw [mvd, mvd, mvd]
    rw [hG, hX _ oi, hX _ oj, hcst] at K
    set GG := ∑ i, ((if br' i then tab 384 (lab i).F (e (Sum.inr i) - d) else tab 384 (lab i).F (e (Sum.inr i))) +
        (lab i).mu * (tab 384 tJ (e (Sum.inr i)) + tab 384 tJ (e (Sum.inr i) - d))) with hGG
    have hGG' : (GG : ℝ) = ∑ i, ((if br' i then (tab 384 (lab i).F (e (Sum.inr i) - d) : ℝ) else tab 384 (lab i).F (e (Sum.inr i))) +
        (lab i).mu * (tab 384 tJ (e (Sum.inr i)) + tab 384 tJ (e (Sum.inr i) - d))) := by
      rw [hGG]; push_cast; rfl
    have hm' := Nat.mul_le_mul_left 4 (Nat.add_le_add_right (Nat.add_le_add_right hm (768 * GG)) (768 * (tab 384 tS d + z * (tab 384 tF d + tab 384 tJ d))))
    have K' := (Nat.add_le_add_right hm' _).trans K
    have K2 : (4 : ℝ) * ((mass 768 T (tab 384 tL) d e : ℕ) + 768 * (GG : ℝ) + 768 * ((tab 384 tS d : ℝ) + z * (tab 384 tF d + tab 384 tJ d))) +
        768 * (v * (mi.1.map fun p => tab 768 tX (e (pt p.1) - e (pt p.2))).sum + ((4 - v : ℕ) : ℝ) * (mj.1.map fun p => tab 768 tX (e (pt p.1) - e (pt p.2))).sum) ≤
        4 * t.cap + (v * mi.2 + ((4 - v : ℕ) : ℝ) * mj.2) := by exact_mod_cast K'
    rw [hGG'] at K2
    push_cast at K2 ⊢
    linarith

end

end AngleTables
