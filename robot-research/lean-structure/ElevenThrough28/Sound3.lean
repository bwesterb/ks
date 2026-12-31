import ElevenThrough28.Sound2

/-!
# The soundness of the check of one graph: pairs of centres and the search
-/

namespace ElevenThrough28

open Finset

variable {es : List ℕ} {m q P : ℕ → ℕ} {M pr : ℕ → ℕ → Prop}

/-! ### Pairs of centres -/

/-- The centres with an extra partner. -/
def allL (es : List ℕ) (m q : ℕ → ℕ) : List (ℕ × ℕ × ℕ) := (es.filter fun c => q c ≠ 0).map fun c => (c, q c, zc es c + m c + q c)

theorem mkAll_eq (g : List ℕ) (m q : ℕ → ℕ) : ∀ es : List ℕ, mkAll (es.map fun c => (c, zc g c)) (es.map fun c => (m c, q c)) =
    (es.filter fun c => q c ≠ 0).map fun c => (c, q c, zc g c + m c + q c)
  | [] => rfl
  | c :: es => by
    simp only [List.map_cons, mkAll]
    by_cases h : q c = 0
    · rw [ite_eq_left (by simp [h]), mkAll_eq g m q es, List.filter_cons, ite_eq_right (by simp [h])]
    · rw [ite_eq_right (by simp [Nat.beq_eq, h]), mkAll_eq g m q es, List.filter_cons, ite_eq_left (by simp [h]), List.map_cons]

theorem mem_cands (Al c k : ℕ) : ∀ (l : List (ℕ × ℕ × ℕ)) (d : ℕ), d ∈ cands Al c k l ↔ ∃ r ∈ l, r.1 = d ∧ k + r.2.2 ≤ 7 ∧ far Al c d = true
  | [], d => by simp [cands]
  | (c', q', k') :: r, d => by
    unfold cands
    simp only [Bool.and_eq_true, Nat.ble_eq, List.mem_cons, exists_eq_or_imp]
    split_ifs with h
    · rw [List.mem_cons, mem_cands Al c k r d]
      refine or_congr_left ⟨?_, fun h => h.1.symm⟩
      rintro rfl; exact ⟨rfl, h⟩
    · rw [mem_cands Al c k r d]
      refine ⟨Or.inr, fun h' => h'.resolve_left ?_⟩
      rintro ⟨rfl, h'⟩; exact h h'

theorem forced_le {Al c' : ℕ} {all : List (ℕ × ℕ × ℕ)} (R : ℕ → Prop) [DecidablePred R] : ∀ l : List (ℕ × ℕ × ℕ), (∀ r ∈ l, cands Al r.1 r.2.2 all = [c'] → R r.1) →
    forced Al c' all l ≤ (l.filter fun r => R r.1).length
  | [], _ => by simp [forced]
  | (c, q, k) :: r, h => by
    have ih := forced_le R r fun x hx => h x (by simp [hx])
    unfold forced
    rw [List.filter_cons]
    have h0 := h (c, q, k) (by simp)
    dsimp only at h0
    generalize cands Al c k all = L at h0 ⊢
    by_cases hR : R c
    · rw [ite_eq_left (by simpa using hR), List.length_cons]
      split
      · split_ifs <;> omega
      · omega
    · rw [ite_eq_right (by simpa using hR)]
      split
      · split_ifs with h2
        · exact absurd (h0 (by rw [Nat.eq_of_beq_eq_true h2])) hR
        · omega
      · omega

theorem Valid.far_ok (C : Codes es) (V : Valid es m q P M pr) {c c' : ℕ} (hc : c ∈ es) (hc' : c' ∈ es) (h : pr c c') :
    ElevenThrough28.far (allow (mat es 0) 11 0) c c' = true := by
  obtain ⟨h1, h2, h3, h4⟩ := V.pr_far c hc c' hc' h
  have a := C.lt c hc; have b := C.lt c' hc'
  unfold ElevenThrough28.far
  rw [may C (by omega) (by omega) h1, may C (by omega) (by omega) h2, may C (by omega) (by omega) h3, may C (by omega) (by omega) h4]; rfl

theorem Valid.q_pos (V : Valid es m q P M pr) {c c' : ℕ} (hc : c ∈ es) (hc' : c' ∈ es) (h : pr c c') : q c ≠ 0 := by
  classical
  rw [V.pr_count c hc]
  have : c' ∈ es.filter fun c' => pr c c' := List.mem_filter.2 ⟨hc', by simpa using h⟩
  have := List.length_pos_of_mem this
  convert this.ne'

theorem Valid.mem_all {c : ℕ} (hc : c ∈ es) (h : q c ≠ 0) : (c, q c, zc es c + m c + q c) ∈ allL es m q :=
  List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc, by simpa using h⟩, rfl⟩

theorem Valid.cand (C : Codes es) (V : Valid es m q P M pr) {c c' : ℕ} (hc : c ∈ es) (hc' : c' ∈ es) (h : pr c c') :
    c' ∈ cands (allow (mat es 0) 11 0) c (zc es c + m c + q c) (allL es m q) :=
  (mem_cands _ _ _ _ _).2 ⟨_, Valid.mem_all hc' (V.q_pos hc' hc (V.pr_symm _ _ h)), rfl, V.pr_k c hc c' hc' h, V.far_ok C hc hc' h⟩

theorem Valid.partner (V : Valid es m q P M pr) {c : ℕ} (hc : c ∈ es) (h : q c ≠ 0) : ∃ c' ∈ es, pr c c' := by
  classical
  rw [V.pr_count c hc] at h
  obtain ⟨c', h'⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero h)
  have := List.mem_filter.1 h'
  exact ⟨c', this.1, by simpa using this.2⟩

theorem pairs1_ok (C : Codes es) (V : Valid es m q P M pr) : ∀ l ⊆ allL es m q, pairs1 (allow (mat es 0) 11 0) (allL es m q) l = true
  | [], _ => rfl
  | r :: l, h => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (h (List.mem_cons_self ..))
    have hc := List.mem_filter.1 hc
    obtain ⟨c', h1, h2⟩ := V.partner hc.1 (by simpa using hc.2)
    have h3 := V.cand C hc.1 h1 h2
    simp only [pairs1, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
    exact ⟨List.ne_nil_of_mem h3, pairs1_ok C V l fun x hx => h (List.mem_cons_of_mem _ hx)⟩

theorem pairs2_ok (C : Codes es) (V : Valid es m q P M pr) : ∀ l ⊆ allL es m q, pairs2 (allow (mat es 0) 11 0) (allL es m q) l = true
  | [], _ => rfl
  | r :: l, h => by
    classical
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (h (List.mem_cons_self ..))
    have hc := List.mem_filter.1 hc
    simp only [pairs2, Bool.and_eq_true, Nat.ble_eq]
    refine ⟨(forced_le (fun d => pr c d) _ fun r hr hr' => ?_).trans ?_, pairs2_ok C V l fun x hx => h (List.mem_cons_of_mem _ hx)⟩
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hr
      have hd := List.mem_filter.1 hd
      obtain ⟨c', h1, h2⟩ := V.partner hd.1 (by simpa using hd.2)
      have h3 := V.cand C hd.1 h1 h2
      dsimp only at hr'
      rw [hr', List.mem_singleton] at h3
      exact V.pr_symm _ _ (h3 ▸ h2)
    · rw [allL, List.filter_map, List.length_map, List.filter_filter]
      have := V.pr_count c hc.1
      refine le_of_le_of_eq (List.Sublist.length_le (List.monotone_filter_right es (q := fun d => decide (pr c d)) fun d hd => ?_)) (by rw [this])
      simp only [Function.comp, Bool.and_eq_true] at hd
      exact hd.1

theorem sumQ_eq (es' : List ℕ) (m q : ℕ → ℕ) : ∀ es : List ℕ, sumQ ((es.filter fun c => q c ≠ 0).map fun c => (c, q c, zc es' c + m c + q c)) = su es q
  | [] => rfl
  | c :: es => by
    rw [su_cons, ← sumQ_eq es' m q es, List.filter_cons]
    by_cases h : q c = 0
    · rw [ite_eq_right (by simp [h]), h, zero_add]
    · rw [ite_eq_left (by simp [h]), List.map_cons, sumQ]

theorem sum_even (C : Codes es) (V : Valid es m q P M pr) : su es q % 2 = 0 := by
  classical
  have hi : ∀ c, ¬(c ∈ es ∧ c ∈ es ∧ pr c c) := fun c ⟨h1, _, h3⟩ => (V.pr_far c h1 c h1 h3).1.ne rfl
  have h := sum_split es.toFinset (fun c c' => c ∈ es ∧ c' ∈ es ∧ pr c c') (fun c c' h => ⟨h.2.1, h.1, V.pr_symm _ _ h.2.2⟩) hi fun _ => True
  simp only [or_self, and_self, filter_true] at h
  have e : su es q = ∑ i ∈ es.toFinset, (es.toFinset.filter fun j => i ∈ es ∧ j ∈ es ∧ pr i j).card := by
    rw [su, List.sum_toFinset _ C.nodup]
    refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
    have h1 : (es.toFinset.filter fun j => c ∈ es ∧ j ∈ es ∧ pr c j) = (es.filter fun j => decide (pr c j)).toFinset := by
      ext j; simp only [mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]; tauto
    rw [h1, List.toFinset_card_of_nodup (C.nodup.filter _), V.pr_count c hc]
  have e' : su es q = (prs es.toFinset fun c c' => c ∈ es ∧ c' ∈ es ∧ pr c c').card + (prs es.toFinset fun c c' => c ∈ es ∧ c' ∈ es ∧ pr c c').card := by
    rw [e]; convert h
  omega

/-! ### The search -/

theorem le_maxP : ∀ (l : List Opt) (a : ℕ), a ≤ maxP l a ∧ ∀ o ∈ l, o.p ≤ maxP l a
  | [], a => by simp [maxP]
  | o :: r, a => by
    rw [maxP, force_eq]
    obtain ⟨h1, h2⟩ := le_maxP r (if Nat.ble a o.p then o.p else a)
    have h3 : a ≤ (if Nat.ble a o.p then o.p else a) ∧ o.p ≤ if Nat.ble a o.p then o.p else a := by
      rw [ble_ite]; split_ifs <;> omega
    refine ⟨h3.1.trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [h3.2.trans h1, h2 x hx]

/-- `k ≤ 2`, as a number. -/
def lw (es : List ℕ) (m q : ℕ → ℕ) (c : ℕ) : ℕ := if zc es c + m c + q c ≤ 2 then 1 else 0

theorem levs_le (hr : ∀ c ∈ es, (m c, q c, P c) ∈ rowsOf es c) : ∀ rs ⊆ es, su rs P ≤ (levs es rs).2.1 ∧ su rs (lw es m q) ≤ (levs es rs).2.2
  | [], _ => by simp [levs, su]
  | c :: rs, h => by
    obtain ⟨h1, h2⟩ := levs_le hr rs fun x hx => h (List.mem_cons_of_mem _ hx)
    have h3 := (le_maxP ((rowsOf es c).map (opt c (zc es c))) 0).2 (opt c (zc es c) (m c, q c, P c)) (List.mem_map_of_mem (hr c (h (List.mem_cons_self ..))))
    simp only [opt] at h3
    rw [su_cons, su_cons]
    simp only [levs]
    have h4 : lw es m q c ≤ if zc es c ≤ 2 then 1 else 0 := by unfold lw; split_ifs <;> omega
    exact ⟨add_le_add h3 h1, add_le_add h4 h2⟩

theorem tri_mono {a b : ℕ} (h : a ≤ b) : 2860 * (a * (a - 1)) ≤ 2860 * (b * (b - 1)) :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

theorem dfs_sound (D : Dat) (cz : List (ℕ × ℕ)) (fin : List (List (ℕ × ℕ) × ℕ)) (C : ℕ) (hr : ∀ c ∈ es, (m c, q c, P c) ∈ rowsOf es c) :
    ∀ (rs : List ℕ), rs ⊆ es → ∀ (a l x : ℕ) (sel : List (ℕ × ℕ)), dfs D cz fin C (levs es rs).1 a l x sel = true →
    C + 73990 * D.L0 ≤ a + su rs P + 2860 * ((l + su rs (lw es m q)) * (l + su rs (lw es m q) - 1)) →
    leaf D cz fin (a + su rs P + 2860 * ((l + su rs (lw es m q)) * (l + su rs (lw es m q) - 1)) - C) (x + su rs fun c => inc c (zc es c) (m c) (q c))
      (sel.reverse ++ rs.map fun c => (m c, q c)) = true
  | [], _, a, l, x, sel, h, hB => by
    simp only [levs, dfs, force_eq, Bool.or_eq_true, Nat.blt_eq, su, List.map_nil, List.sum_nil, add_zero, List.append_nil] at h hB ⊢
    exact h.resolve_left (by omega)
  | c :: rs, hs, a, l, x, sel, h, hB => by
    have hs' : rs ⊆ es := fun x hx => hs (List.mem_cons_of_mem _ hx)
    obtain ⟨h1, h2⟩ := levs_le hr (c :: rs) hs
    simp only [levs, dfs, force_eq, Bool.or_eq_true, Nat.blt_eq, List.all_eq_true] at h h1 h2
    rcases h with h | h
    · have := tri_mono (add_le_add_right h2 l)
      omega
    · have h3 := h _ (List.mem_map_of_mem (hr c (hs (List.mem_cons_self ..))))
      have h4 := dfs_sound D cz fin C hr rs hs' _ _ _ _ h3
      simp only [opt] at h4
      rw [su_cons, su_cons, su_cons, List.map_cons, ← add_assoc, ← add_assoc, ← add_assoc]
      rw [su_cons, su_cons, ← add_assoc, ← add_assoc] at hB
      have h5 := h4 hB
      simpa [lw] using h5

theorem sumW_bigL (g : List ℕ) (f : ℕ → ℕ → ℕ) (W : ℕ) : ∀ n acc, sumW f W (bigL g n acc) =
    sumW f W acc + ∑ i ∈ (range n).filter (fun i => W.testBit i = true), if 2 ≤ deg g i then f i (deg g i) else 0
  | 0, acc => by simp [bigL]
  | n + 1, acc => by
    unfold bigL
    rw [range_add_one, filter_insert]
    by_cases h : W.testBit n = true
    · rw [ite_eq_left h, sum_insert (by simp)]
      split_ifs with h2
      · rw [sumW_bigL g f W n]; simp only [sumW, List.map_cons, List.sum_cons, ite_eq_left h]; omega
      · rw [sumW_bigL g f W n]; omega
    · rw [ite_eq_right h]
      split_ifs with h2
      · rw [sumW_bigL g f W n]; simp only [sumW, List.map_cons, List.sum_cons, ite_eq_right h]; omega
      · rw [sumW_bigL g f W n]

theorem mem_bigL (g : List ℕ) (v : ℕ × ℕ) : ∀ n acc, v ∈ bigL g n acc ↔ v ∈ acc ∨ (v.1 < n ∧ 2 ≤ deg g v.1 ∧ v.2 = deg g v.1)
  | 0, acc => by simp [bigL]
  | n + 1, acc => by
    unfold bigL
    split_ifs with h
    · rw [mem_bigL g v n, List.mem_cons, or_assoc, or_left_comm]
      refine or_congr_right ?_
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        exacts [⟨by simp, h, rfl⟩, ⟨by omega, h2⟩]
      · rintro ⟨h1, h2, h3⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h' | h'
        · exact Or.inr ⟨h', h2, h3⟩
        · exact Or.inl (Prod.ext h' (h' ▸ h3))
    · rw [mem_bigL g v n]
      refine or_congr_right ⟨fun h => ⟨by omega, h.2⟩, fun h' => ⟨?_, h'.2⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h'.1 with h'' | h''
      exacts [h'', absurd (h'' ▸ h'.2.1) h]

theorem bits_testBit (i : ℕ) : ∀ V, (bits V).testBit i = true ↔ ∃ v ∈ V, v.1 = i
  | [] => by simp [bits]
  | (j, d) :: V => by rw [bits, Nat.testBit_or, Bool.or_eq_true, testBit_one_shift, decide_eq_true_eq, bits_testBit i V]; simp

theorem disj_bits {W S : ℕ} (h : W &&& S = 0) (i : ℕ) (hi : S.testBit i = true) : W.testBit i = false := by
  have := congrArg (fun n => n.testBit i) h
  simp only [Nat.testBit_and, hi, Bool.and_true, Nat.zero_testBit] at this; exact this

theorem anyW_sound {D : Dat} {x r : ℕ} : ∀ Ws, anyW D x r Ws = true → ∃ p ∈ Ws, r < 73990 * bound p.2 (sumW (least D.w x) p.1 D.V) (cntI D.Al p.1 11 0)
  | [], h => by simp [anyW] at h
  | (W, L) :: Ws, h => by
    simp only [anyW, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨p, h1, _⟩ := total_eq _ _ _ _ _ _ _ h
      rw [force_eq, Nat.blt_eq, zero_add] at h1
      exact ⟨_, List.mem_cons_self .., h1⟩
    · obtain ⟨p, h1, h2⟩ := anyW_sound Ws h
      exact ⟨p, List.mem_cons_of_mem _ h1, h2⟩

/-- **The check of one graph is sound.** -/
theorem graphOk_sound (C : Codes es) (V : Valid es m q P M pr) (hl : es.length ≤ 16) {c : Cert} {fin : List (List (ℕ × ℕ) × ℕ)} (h : graphOk es c fin = true) :
    ∃ f ∈ fin, f.1 = es.map (fun c => (m c, q c)) ∧ (prs (range 11) M).card = f.2 ∧
      1602085 + su es P + 2860 * (su es (lw es m q) * (su es (lw es m q) - 1)) < 488280 * es.length + 73990 * f.2 + 88940 := by
  classical
  simp only [graphOk, outL_eq, force_eq, mkLevs_eq, big_eq, mkWs_eq, outP_eq, Bool.or_eq_true, Nat.blt_eq] at h
  have hU := V.budget
  have hlow : (su es fun c => if zc es c + m c + q c ≤ 2 then 1 else 0) = su es (lw es m q) := rfl
  rw [hlow] at hU
  have hL0 := (amount_le C V c.1).trans (card_le_card (show prs ((range 11).filter fun i => c.1.testBit i = true) M ⊆ prs (range 11) M from by
    rw [← prs_filter]; exact filter_subset _ _))
  obtain ⟨p1, p2⟩ := levs_le V.row es (List.Subset.refl _)
  have p3 := tri_mono p2
  set U := (prs (range 11) M).card with hUdef
  have mulL : 73990 * amount es (mat es 0) c.1 ≤ 73990 * U := Nat.mul_le_mul_left _ hL0
  replace h := h.resolve_left (by omega)
  have h := dfs_sound _ _ _ _ V.row es (List.Subset.refl _) _ _ _ _ h (by dsimp only; rw [zero_add]; omega)
  rw [zero_add, zero_add, List.reverse_nil, List.nil_append] at h
  set r := 1602085 + su es P + 2860 * (su es (lw es m q) * (su es (lw es m q) - 1)) - 488280 * es.length with hrdef
  have hr : 73990 * U ≤ r := by omega
  set x := su es fun c => inc c (zc es c) (m c) (q c)
  -- a bound above the right side is impossible
  have imp : ∀ b, b ≤ U → ¬r < 73990 * b := fun b hb hlt => by
    have := Nat.mul_le_mul_left 73990 hb; omega
  have hsum : ∀ W, sumW (least es.length x) W (bigL es 11 []) = ∑ i ∈ (range 11).filter (fun i => W.testBit i = true), if 2 ≤ deg es i then least es.length x i (deg es i) else 0 := fun W => by
    rw [sumW_bigL]; simp [sumW]
  have hf : ∀ i < 11, (if 2 ≤ deg es i then least es.length x i (deg es i) else 0) ≤ mis M i := fun i hi => by
    split_ifs with h2
    exacts [least_le V hl hi h2, Nat.zero_le _]
  -- the missing contacts of a selection outside `W`
  have hW : ∀ W S W' : ℕ, (∀ i, W'.testBit i = true → W.testBit i = true) → bound (if Nat.beq (W &&& S) 0 then amount es (mat es 0) S else 0)
      (∑ i ∈ (range 11).filter (fun i => W'.testBit i = true), if 2 ≤ deg es i then least es.length x i (deg es i) else 0) (cntI (allow (mat es 0) 11 0) W' 11 0) ≤ U := fun W S W' hW' => by
    by_cases h0 : W &&& S = 0
    · rw [ite_eq_left (by simp [h0])]
      refine bound_le C V W' (S := fun i => S.testBit i = true) (fun i hi => ?_) ?_ fun i hi _ => hf i hi
      · have := disj_bits h0 i hi
        by_contra hn; rw [hW' i (by simpa using hn)] at this; exact absurd this (by simp)
      · convert amount_le C V S
    · rw [ite_eq_right (by simpa [Nat.beq_eq] using h0)]
      exact bound_le C V W' (S := fun _ => False) (fun i hi => hi.elim) (Nat.zero_le _) fun i hi _ => hf i hi
  simp only [leaf, Bool.or_eq_true, Nat.blt_eq] at h
  replace h := h.resolve_left (imp _ hL0)
  obtain ⟨p, h, hp⟩ := total_eq _ _ _ _ _ _ _ h
  rw [zero_add] at h
  have big_iff : ∀ i, (bits (bigL es 11 [])).testBit i = true ↔ i < 11 ∧ 2 ≤ deg es i := fun i => by
    rw [bits_testBit]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have := (mem_bigL es v 11 []).1 hv
      simp only [List.not_mem_nil, false_or] at this; exact ⟨this.1, this.2.1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(i, deg es i), (mem_bigL es _ 11 []).2 (Or.inr ⟨h1, h2, rfl⟩), rfl⟩
  have full : ∀ i < 11, (2047 : ℕ).testBit i = true := by decide
  -- the sum over all bases is the sum over the set of the bases of degree two and three, and over the set of those with a positive number
  have eq1 : sumW (least es.length x) 2047 (bigL es 11 []) = ∑ i ∈ (range 11).filter (fun i => (bits (bigL es 11 [])).testBit i = true),
      if 2 ≤ deg es i then least es.length x i (deg es i) else 0 := by
    rw [hsum, filter_true_of_mem fun i hi => full i (by simpa using hi), sum_filter]
    refine sum_congr rfl fun i hi => ?_
    have := big_iff i
    have hi : i < 11 := by simpa using hi
    split_ifs <;> simp_all
  have eq2 : sumW (least es.length x) 2047 (bigL es 11 []) = ∑ i ∈ (range 11).filter (fun i => p.testBit i = true),
      if 2 ≤ deg es i then least es.length x i (deg es i) else 0 := by
    rw [hsum, filter_true_of_mem fun i hi => full i (by simpa using hi), sum_filter]
    refine sum_congr rfl fun i hi => ?_
    have hi : i < 11 := by simpa using hi
    by_cases h2 : 2 ≤ deg es i
    · rw [ite_eq_left h2]
      by_cases h3 : p.testBit i = true
      · rw [ite_eq_left h3]
      · rw [ite_eq_right h3]
        by_contra h4
        exact h3 ((hp i).2 (Or.inr ⟨(i, deg es i), (mem_bigL es _ 11 []).2 (Or.inr ⟨hi, h2, rfl⟩), rfl, full i hi, Nat.pos_of_ne_zero h4⟩))
    · rw [ite_eq_right h2]; simp
  have hpV : ∀ i, p.testBit i = true → (bits (bigL es 11 [])).testBit i = true := fun i hi => by
    rcases (hp i).1 hi with h | ⟨v, hv, h1, _⟩
    · simp at h
    · exact (bits_testBit i _).2 ⟨v, hv, h1⟩
  have B1 := hW (bits (bigL es 11 [])) c.2.1 _ fun i hi => hi
  have B2 := hW (bits (bigL es 11 [])) c.2.1 _ hpV
  rw [← eq1] at B1
  rw [← eq2] at B2
  simp only [force_eq, Bool.or_eq_true, Nat.blt_eq] at h
  rcases h with (((h | h) | h) | h) | h
  · exact absurd h (imp _ B1)
  · exact absurd h (imp _ B2)
  · obtain ⟨w, h1, h2⟩ := anyW_sound _ h
    obtain ⟨⟨W, S⟩, _, rfl⟩ := List.mem_map.1 h1
    dsimp only at h2
    rw [hsum] at h2
    exact absurd h2 (imp _ (hW W S W fun i hi => hi))
  · rw [withZ_eq, out_eq, mkAll_eq] at h
    have h1 := sum_even C V
    have h2 := pairs1_ok C V _ (List.Subset.refl _)
    have h3 := pairs2_ok C V _ (List.Subset.refl _)
    unfold allL at h2 h3
    rw [sumQ_eq, h1, h2, h3] at h
    simp at h
  · obtain ⟨f, hf', h1⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Nat.blt_eq] at h1
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h1
    refine ⟨f, hf', h1, le_antisymm ?_ (h2.trans ?_), by omega⟩
    · by_contra hn
      have : 73990 * (f.2 + 1) ≤ 73990 * U := Nat.mul_le_mul_left _ (by omega)
      omega
    · have gen : ∀ b, b ≤ U → (if b ≤ amount es (mat es 0) c.1 then amount es (mat es 0) c.1 else b) ≤ U := fun b hb => by
        split_ifs
        exacts [hL0, hb]
      exact gen _ B1

theorem graphsOk_sound {L w : ℕ} {fin : ℕ → List (List (ℕ × ℕ) × ℕ)} : ∀ (cs : List Cert) (k : ℕ), graphsOk L w fin k cs = true → ∀ i, k ≤ i → i < k + cs.length →
    ∃ c, graphOk (dec w (gr L i)) c (fin i) = true
  | [], k, _, i, h1, h2 => by simp at h2; omega
  | c :: cs, k, h, i, h1, h2 => by
    simp only [graphsOk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h'
    · exact ⟨c, h.1⟩
    · exact graphsOk_sound cs (k + 1) h.2 i h' (by simp at h2; omega)

end ElevenThrough28
