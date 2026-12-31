import OddFive.Plane
import AngularRecords.Main

/-! The plane theorem, and the way from slopes back to rays (three-dimensional real inner product space `H`, prescribed unit vector `e`). -/

open scoped InnerProductSpace
open Real OneFullTriple AngularRecords

set_option linter.unusedSectionVars false

namespace OddFive

open Classical in
/-- Every list of pairs can be written with the longer options (`OneFullTriple.exists_long` with one more conclusion). -/
theorem exists_long' (A : Finset ℂ) (h0 : (0 : ℂ) ∉ A) : ∃ A' : Finset ℂ, A'.card ≤ A.card ∧ Long A' ∧ (∀ r, Blocks A r → Blocks A' r) ∧ ∀ T ∈ A, 1 < ‖T‖ → T ∈ A' := by
  obtain ⟨B, h1, h2, h3⟩ : ∃ B : Finset ℂ, B.card ≤ A.card ∧ Long B ∧ ∀ T ∈ A, T ∈ B ∨ opp T ∈ B := by
    induction A using Finset.induction_on with
    | empty => exact ⟨∅, le_rfl, fun T hT => absurd hT (Finset.notMem_empty _), fun T hT => absurd hT (Finset.notMem_empty _)⟩
    | insert a A ha ih =>
      rw [Finset.mem_insert, not_or] at h0
      obtain ⟨B, h1, h2, h3⟩ := ih h0.2
      rw [Finset.card_insert_of_notMem ha]
      by_cases hB : a ∈ B ∨ opp a ∈ B
      · refine ⟨B, by omega, h2, fun T hT => ?_⟩
        rcases Finset.mem_insert.1 hT with rfl | hT
        exacts [hB, h3 T hT]
      rw [not_or] at hB
      have a0 : a ≠ 0 := fun e => h0.1 e.symm
      have add : ∀ l : ℂ, 1 ≤ ‖l‖ → l ∉ B → opp l ∉ B → (l = a ∨ opp l = a) → ∃ B' : Finset ℂ, B'.card ≤ A.card + 1 ∧ Long B' ∧
          ∀ T ∈ insert a A, T ∈ B' ∨ opp T ∈ B' := by
        intro l l1 m1 m2 e
        have l0 : l ≠ 0 := by rintro rfl; rw [norm_zero] at l1; linarith
        refine ⟨insert l B, (Finset.card_insert_le _ _).trans (by omega), fun T hT => ?_, fun T hT => ?_⟩
        · rcases Finset.mem_insert.1 hT with rfl | hT
          · exact ⟨l1, fun h => by rcases Finset.mem_insert.1 h with h | h; exacts [ne_opp l0 h.symm, m2 h]⟩
          · refine ⟨(h2 T hT).1, fun h => ?_⟩
            rcases Finset.mem_insert.1 h with h | h
            · exact m2 (by rw [← h, opp_opp]; exact hT)
            · exact (h2 T hT).2 h
        · rcases Finset.mem_insert.1 hT with rfl | hT
          · rcases e with rfl | e
            · exact Or.inl (Finset.mem_insert_self _ _)
            · right; rw [← e, opp_opp]; exact Finset.mem_insert_self _ _
          · exact (h3 T hT).imp (Finset.mem_insert_of_mem) (Finset.mem_insert_of_mem)
      rcases le_total 1 ‖a‖ with h | h
      · exact add a h hB.1 hB.2 (Or.inl rfl)
      · refine add (opp a) ?_ hB.2 (by rw [opp_opp]; exact hB.1) (Or.inr (opp_opp a))
        rw [norm_opp]; exact (one_le_inv₀ (norm_pos_iff.2 a0)).2 h
  refine ⟨B, h1, h2, fun r h c hc hr => ?_, fun T hT l => (h3 T hT).resolve_right fun h => ?_⟩
  · obtain ⟨T, hT, n1, n2⟩ := h c hc hr
    rcases h3 T hT with h | h
    · exact ⟨T, h, n1, n2⟩
    · exact ⟨_, h, n2, by rwa [opp_opp]⟩
  · have := (h2 _ h).1
    rw [norm_opp] at this
    exact absurd ((one_le_inv₀ (by linarith)).1 this) (not_le.2 l)

open Classical in
/-- **The theorem in the plane.**  Slopes `A* , B` with `A* = opp B`, `C` and `D = opp C`, `U`, `E`, `W`, `V`, such that `{B, C, U}`, `{D, E, V}`, `{E, A*, W}` are full triples; `X` at most four external pairs.
Then the six pairs do not prevent all three of `U`, `W`, `V`. -/
theorem plane {X : Finset ℂ} {B C U E W V : ℂ} (X0 : (0 : ℂ) ∉ X) (cX : X.card ≤ 4) (t : Triple B C U) (tW : Triple E (opp B) W) (tV : Triple E (opp C) V) :
    ¬Blocks (insert B (insert C X)) U ∨ ¬Blocks (insert B (insert C X)) W ∨ ¬Blocks (insert B (insert C X)) V := by
  by_contra hh
  push Not at hh
  obtain ⟨hU, hW, hV⟩ := hh
  have h := five t tV.ab.symm tW
  have h' := five t.swap tW.ab.symm tV
  have A0 : (0 : ℂ) ∉ insert B (insert C X) := by simp [h.B0.symm, h.C0.symm, X0]
  have c6 : (insert B (insert C X)).card ≤ 6 := (Finset.card_insert_le _ _).trans (by have := Finset.card_insert_le C X; omega)
  have tb := (OneFullTriple.overlap_le A0 hU c6).trans_lt bound_six
  have fb := (OneFullTriple.overlap_le A0 hW c6).trans_lt bound_six
  have gb := (OneFullTriple.overlap_le A0 hV c6).trans_lt bound_six
  have s1 := h.s_le.1
  have dW := h.diff
  have dV := h'.diff
  have B1 : 1 < ‖B‖ := lt_of_lt_of_le (by norm_num) (le_norm_of (Y := B) (a := 0.438) (c := 1.1) (by linarith) (by norm_num))
  have C1 : 1 < ‖C‖ := lt_of_lt_of_le (by norm_num) (le_norm_of (Y := C) (a := 0.438) (c := 1.1) (by linarith) (by norm_num))
  have BC : B ≠ C := by rintro rfl; exact not_self _ t.ab
  obtain ⟨A', c', lo, hl, mem⟩ := exists_long' _ A0
  have mB := mem B (by simp) B1
  have mC := mem C (by simp) C1
  have e : insert B (insert C ((A'.erase B).erase C)) = A' := by
    rw [Finset.insert_erase (Finset.mem_erase.2 ⟨BC.symm, mC⟩), Finset.insert_erase mB]
  have cY : ((A'.erase B).erase C).card ≤ 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨BC.symm, mC⟩), Finset.card_erase_of_mem mB]; omega
  have hU := hl _ hU
  have hW := hl _ hW
  have hV := hl _ hV
  rw [← e] at lo hU hW hV
  rcases le_total (overlap C) (overlap B) with pq | pq
  · exact no_three_blocks lo BC (by simp) (by simp) cY h h' hU hW hV tb fb pq
  · rw [Finset.insert_comm] at lo hU hW hV
    exact no_three_blocks lo BC.symm (by simp) (by simp) cY h' h hU hV hW tb gb pq

/-! ### The plane orthogonal to `e` -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {e : H}

theorem exists_flat (hH : Module.finrank ℝ H = 3) (he : ‖e‖ = 1) : ∃ Φ : H → ℂ, (∀ x y, ⟪e, x⟫_ℝ = 0 → ⟪e, y⟫_ℝ = 0 → ⟪Φ x, Φ y⟫_ℝ = ⟪x, y⟫_ℝ) ∧
    ∀ x, ⟪e, x⟫_ℝ = 0 → Φ (opp x) = opp (Φ x) := by
  classical
  let U : Submodule ℝ H := (ℝ ∙ e)ᗮ
  have mU : ∀ {x : H}, ⟪e, x⟫_ℝ = 0 → x ∈ U := fun h => Submodule.mem_orthogonal_singleton_iff_inner_right.2 h
  have : FiniteDimensional ℝ H := Module.finite_of_finrank_pos (by omega)
  have rk : Module.finrank ℝ U = 2 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
    rw [finrank_span_singleton (by rintro rfl; simp at he), hH] at h1
    change 1 + Module.finrank ℝ U = 3 at h1
    omega
  obtain ⟨L⟩ := exists_iso rk
  refine ⟨fun x => if h : x ∈ U then L ⟨x, h⟩ else 0, fun x y hx hy => ?_, fun x hx => ?_⟩
  · simp only [mU hx, mU hy, dite_true, L.inner_map_map]; rfl
  · have hx' : ⟪e, opp x⟫_ℝ = 0 := by rw [inner_opp, hx]; simp
    simp only [mU hx, mU hx', dite_true, opp_map]; rfl

open Classical in
theorem plane_orth (hH : Module.finrank ℝ H = 3) (he : ‖e‖ = 1) {X : Finset H} {B C U E W V : H} (X0 : (0 : H) ∉ X) (Xo : ∀ T ∈ X, ⟪e, T⟫_ℝ = 0) (cX : X.card ≤ 4)
    (oB : ⟪e, B⟫_ℝ = 0) (oC : ⟪e, C⟫_ℝ = 0) (oU : ⟪e, U⟫_ℝ = 0) (oE : ⟪e, E⟫_ℝ = 0) (oW : ⟪e, W⟫_ℝ = 0) (oV : ⟪e, V⟫_ℝ = 0)
    (t : Triple B C U) (tW : Triple E (opp B) W) (tV : Triple E (opp C) V) :
    ¬Blocks (insert B (insert C X)) U ∨ ¬Blocks (insert B (insert C X)) W ∨ ¬Blocks (insert B (insert C X)) V := by
  obtain ⟨Φ, h1, h2⟩ := exists_flat hH he
  have oo : ∀ {x : H}, ⟪e, x⟫_ℝ = 0 → ⟪e, opp x⟫_ℝ = 0 := fun hx => by rw [inner_opp, hx]; simp
  have nn : ∀ x, ⟪e, x⟫_ℝ = 0 → ‖Φ x‖ ^ 2 = ‖x‖ ^ 2 := fun x hx => by rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h1 x x hx hx]
  have ov : ∀ x, ⟪e, x⟫_ℝ = 0 → overlap (Φ x) = overlap x := fun x hx => by unfold overlap; rw [nn x hx]
  have cf : ∀ {x y}, ⟪e, x⟫_ℝ = 0 → ⟪e, y⟫_ℝ = 0 → (Conflict (Φ x) (Φ y) ↔ Conflict x y) := fun hx hy => by unfold Conflict; rw [h1 _ _ hx hy]
  have tr : ∀ {a b k}, ⟪e, a⟫_ℝ = 0 → ⟪e, b⟫_ℝ = 0 → ⟪e, k⟫_ℝ = 0 → Triple a b k → Triple (Φ a) (Φ b) (Φ k) := fun ha hb hk h =>
    ⟨(cf ha hb).2 h.ab, (cf ha hk).2 h.ak, (cf hb hk).2 h.bk, by rw [ov _ ha, ov _ hb, ov _ hk]; exact h.sum⟩
  have all : ∀ T ∈ insert B (insert C X), ⟪e, T⟫_ℝ = 0 := by
    intro T hT
    simp only [Finset.mem_insert] at hT
    rcases hT with rfl | rfl | hT
    exacts [oB, oC, Xo T hT]
  have bl : ∀ {r}, ⟪e, r⟫_ℝ = 0 → Blocks (insert B (insert C X)) r → Blocks (insert (Φ B) (insert (Φ C) (X.image Φ))) (Φ r) := by
    intro r hr h c hc cr
    obtain ⟨T, hT, n1, n2⟩ := h {x | ⟪e, x⟫_ℝ = 0 ∧ Φ x ∈ c} (fun x hx y hy hxy => hc _ hx.2 _ hy.2 ((cf hx.1 hy.1).2 hxy)) ⟨hr, cr⟩
    have oT := all T hT
    refine ⟨Φ T, ?_, fun h => n1 ⟨oT, h⟩, fun h => n2 ⟨oo oT, by rw [h2 T oT]; exact h⟩⟩
    rw [← Finset.image_insert, ← Finset.image_insert]; exact Finset.mem_image_of_mem Φ hT
  have X0' : (0 : ℂ) ∉ X.image Φ := by
    intro h
    obtain ⟨T, hT, e0⟩ := Finset.mem_image.1 h
    have := nn T (Xo T hT)
    rw [e0, norm_zero] at this
    have : T = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg T])
    exact X0 (this ▸ hT)
  have := plane X0' (Finset.card_image_le.trans cX) (tr oB oC oU t) (by rw [← h2 B oB]; exact tr oE (oo oB) oW tW) (by rw [← h2 C oC]; exact tr oE (oo oC) oV tV)
  exact this.imp (fun h k => h (bl oU k)) (Or.imp (fun h k => h (bl oW k)) fun h k => h (bl oV k))

open Classical in
/-- **The theorem for vectors, prescribed unit vector `e`.**  `F` is a finite list of orthogonal sets that span `e`.  `{a, b}` and `{c, d}` are two binary contexts, `{b, c, u}`, `{d, y, z}`, `{y, a, w}` full ones
(`y, z` are `e, v` in the text); every other member of `F` has at most two active vectors, and at most six have exactly two. -/
theorem select_five (hH : Module.finrank ℝ H = 3) (he : ‖e‖ = 1) (F : Finset (Finset H)) (hF : ∀ t ∈ F, Spans e t)
    {a b c d y u w z : H} {t1 t2 t3 t4 t5 : Finset H} (m1 : t1 ∈ F) (m2 : t2 ∈ F) (m3 : t3 ∈ F) (m4 : t4 ∈ F) (m5 : t5 ∈ F)
    (h1 : active e t1 = {a, b}) (h2 : active e t2 = {b, c, u}) (h3 : active e t3 = {c, d}) (h4 : active e t4 = {d, y, z}) (h5 : active e t5 = {y, a, w})
    (c1 : (active e t1).card = 2) (c2 : (active e t2).card = 3) (c3 : (active e t3).card = 2) (c4 : (active e t4).card = 3) (c5 : (active e t5).card = 3)
    (n13 : t1 ≠ t3) (full : ∀ t ∈ F, 3 ≤ (active e t).card → t = t2 ∨ t = t4 ∨ t = t5) (h6 : (pairSets e F).card ≤ 6) :
    ∃ s : H → Prop, IsSelection s ∧ s e ∧ ∀ t ∈ F, ∃! q, q ∈ t ∧ s q := by
  have act : ∀ t q, q ∈ active e t ↔ q ∈ t ∧ ⟪e, q⟫_ℝ ≠ 0 := fun t q => Finset.mem_filter
  -- the slopes
  have conf : ∀ {t p q}, t ∈ F → p ∈ active e t → q ∈ active e t → p ≠ q → Conflict (OneFullTriple.slope e p) (OneFullTriple.slope e q) := fun {t p q} ht hp hq ne =>
    (slope_conflict he ((act t p).1 hp).2 ((act t q).1 hq).2).2 ((hF t ht).orth p ((act t p).1 hp).1 q ((act t q).1 hq).1 ne)
  have two : ∀ {t p q}, t ∈ F → active e t = {p, q} → (active e t).card = 2 → OneFullTriple.slope e p = opp (OneFullTriple.slope e q) := by
    intro t p q ht h hc
    have ne : p ≠ q := by rintro rfl; rw [h] at hc; simp at hc
    have s := sum_overlap he (hF t ht)
    rw [h, Finset.sum_pair ne] at s
    exact eq_opp_of_sum (conf ht (by simp [h]) (by simp [h]) ne.symm) (by linarith)
  have three : ∀ {t p q r}, t ∈ F → active e t = {p, q, r} → (active e t).card = 3 →
      Triple (OneFullTriple.slope e p) (OneFullTriple.slope e q) (OneFullTriple.slope e r) := by
    intro t p q r ht h hc
    have n1 : p ≠ q := by rintro rfl; rw [h] at hc; have := Finset.card_le_two (a := p) (b := r); simp at hc; omega
    have n2 : p ≠ r := by rintro rfl; rw [h, Finset.pair_comm q p] at hc; have := Finset.card_le_two (a := p) (b := q); simp at hc; omega
    have n3 : q ≠ r := by rintro rfl; rw [h] at hc; have := Finset.card_le_two (a := p) (b := q); simp at hc; omega
    have s := sum_overlap he (hF t ht)
    rw [h, Finset.sum_insert (by simp [n1, n2]), Finset.sum_pair n3, ← add_assoc] at s
    exact ⟨conf ht (by simp [h]) (by simp [h]) n1, conf ht (by simp [h]) (by simp [h]) n2, conf ht (by simp [h]) (by simp [h]) n3, s⟩
  have or : ∀ {t q}, q ∈ active e t → ⟪e, OneFullTriple.slope e q⟫_ℝ = 0 := fun {t q} hq => slope_orth he ((act t q).1 hq).2
  have sa := two m1 h1 c1
  have sd := two m3 (h3.trans (Finset.pair_comm _ _)) c3
  have T2 := three m2 h2 c2
  have T4 := (three m4 h4 c4).swap
  have T5 := three m5 h5 c5
  rw [sd] at T4
  rw [sa] at T5
  -- the external pairs
  obtain ⟨X, cX, X0, Xo, hl⟩ := lift_plane he ((F.erase t1).erase t3) fun t ht => hF t (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht))
  have cX : X.card ≤ 4 := by
    have e1 : pairSets e ((F.erase t1).erase t3) = ((pairSets e F).erase t1).erase t3 := by
      ext t; simp only [pairSets, Finset.mem_filter, Finset.mem_erase]; tauto
    have p1 : t1 ∈ pairSets e F := Finset.mem_filter.2 ⟨m1, c1⟩
    have p3 : t3 ∈ (pairSets e F).erase t1 := Finset.mem_erase.2 ⟨n13.symm, Finset.mem_filter.2 ⟨m3, c3⟩⟩
    rw [e1, Finset.card_erase_of_mem p3, Finset.card_erase_of_mem p1] at cX
    omega
  have finish : ∀ k : Set H, Free k → (∀ T ∈ X, T ∈ k ∨ opp T ∈ k) → (∀ t, t = t1 ∨ t = t2 ∨ t = t3 ∨ t = t4 ∨ t = t5 → ∃ q ∈ active e t, OneFullTriple.slope e q ∈ k) →
      ∃ s : H → Prop, IsSelection s ∧ s e ∧ ∀ t ∈ F, ∃! q, q ∈ t ∧ s q := by
    intro k fk hX hk
    obtain ⟨s, hs, se, k1, k2⟩ := hl k fk hX fun t ht h => by
      have ht := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht)
      rcases full t ht h with h | h | h
      · exact hk t (by tauto)
      · exact hk t (by tauto)
      · exact hk t (by tauto)
    refine ⟨s, hs, se, fun t ht => ?_⟩
    by_cases h : t = t1 ∨ t = t3
    · obtain ⟨q, hq, sq⟩ := hk t (by tauto)
      obtain ⟨q1, q2⟩ := (act t q).1 hq
      refine ⟨q, ⟨q1, k1 q q2 sq⟩, fun q' h' => ?_⟩
      by_contra ne
      exact hs.orth q' q ((hF t ht).ne_zero _ h'.1) ((hF t ht).ne_zero _ q1) ((hF t ht).orth _ h'.1 _ q1 ne) ⟨h'.2, k1 q q2 sq⟩
    · push Not at h
      exact k2 t (Finset.mem_erase.2 ⟨h.2, Finset.mem_erase.2 ⟨h.1, ht⟩⟩)
  have UB := T2.ak.symm
  have UC := T2.bk.symm
  have BC := T2.ab
  have ob := or (t := t1) (q := b) (by simp [h1])
  have oc := or (t := t3) (q := c) (by simp [h3])
  rcases plane_orth hH he X0 Xo cX ob oc (or (t := t2) (q := u) (by simp [h2])) (or (t := t4) (q := y) (by simp [h4])) (or (t := t5) (q := w) (by simp [h5]))
      (or (t := t4) (q := z) (by simp [h4])) T2 T5 T4 with h | h | h
  · -- `u` selected: then `a` and `d`
    obtain ⟨k, fk, rk, hk⟩ := not_blocks_iff h
    have ka : OneFullTriple.slope e a ∈ k := by rw [sa]; exact (hk _ (by simp)).resolve_left fun h => fk _ rk _ h UB
    have kd : OneFullTriple.slope e d ∈ k := by rw [sd]; exact (hk _ (by simp)).resolve_left fun h => fk _ rk _ h UC
    refine finish k fk (fun T hT => hk T (by simp [hT])) ?_
    rintro t (rfl | rfl | rfl | rfl | rfl)
    exacts [⟨a, by simp [h1], ka⟩, ⟨u, by simp [h2], rk⟩, ⟨d, by simp [h3], kd⟩, ⟨d, by simp [h4], kd⟩, ⟨a, by simp [h5], ka⟩]
  · -- `w` selected: then `b`, then `d`
    obtain ⟨k, fk, rk, hk⟩ := not_blocks_iff h
    have kb : OneFullTriple.slope e b ∈ k := (hk _ (by simp)).resolve_right fun h => fk _ rk _ h T5.bk.symm
    have kd : OneFullTriple.slope e d ∈ k := by rw [sd]; exact (hk _ (by simp)).resolve_left fun h => fk _ kb _ h BC
    refine finish k fk (fun T hT => hk T (by simp [hT])) ?_
    rintro t (rfl | rfl | rfl | rfl | rfl)
    exacts [⟨b, by simp [h1], kb⟩, ⟨b, by simp [h2], kb⟩, ⟨d, by simp [h3], kd⟩, ⟨d, by simp [h4], kd⟩, ⟨w, by simp [h5], rk⟩]
  · -- `v` selected: then `c`, then `a`
    obtain ⟨k, fk, rk, hk⟩ := not_blocks_iff h
    have kc : OneFullTriple.slope e c ∈ k := (hk _ (by simp)).resolve_right fun h => fk _ rk _ h T4.bk.symm
    have ka : OneFullTriple.slope e a ∈ k := by rw [sa]; exact (hk _ (by simp)).resolve_left fun h => fk _ kc _ h BC.symm
    refine finish k fk (fun T hT => hk T (by simp [hT])) ?_
    rintro t (rfl | rfl | rfl | rfl | rfl)
    exacts [⟨a, by simp [h1], ka⟩, ⟨c, by simp [h2], kc⟩, ⟨c, by simp [h3], kc⟩, ⟨z, by simp [h4], rk⟩, ⟨a, by simp [h5], ka⟩]

end OddFive
