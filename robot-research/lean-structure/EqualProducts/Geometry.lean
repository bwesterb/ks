import EqualProducts.Colour
/-! Sections 1 to 4 put together: a minimal uncolourable system whose interior right angles have two equal products meets the
133 directions in a set with the property `Good`. -/
namespace EqualProducts

/-! ### Small lemmas -/

theorem in_ax {v u : R3} {i : Fin 3} (h : In v) (h' : Ax i u) : dot v u ≠ 0 := by
  obtain ⟨j, k, d⟩ := ex_D i
  rw [d.dot, h'.2 j d.1.symm, h'.2 k d.2.1.symm]; simpa using ⟨h i, h'.1⟩
theorem ax_ax {v u : R3} {i : Fin 3} (h : Ax i v) (h' : Ax i u) : dot v u ≠ 0 := by
  obtain ⟨j, k, d⟩ := ex_D i
  rw [d.dot, h'.2 j d.1.symm, h'.2 k d.2.1.symm]; simpa using ⟨h.1, h'.1⟩
theorem pl_ax {v u : R3} {i l : Fin 3} (h : Pl i v) (h' : Ax l u) (h0 : dot v u = 0) : l = i := by
  by_contra q
  obtain ⟨j, k, d⟩ := ex_D l
  rw [d.dot, h'.2 j d.1.symm, h'.2 k d.2.1.symm] at h0
  exact mul_ne_zero (h.2 l q) h'.1 (by linarith)
theorem pl_pl {v u : R3} {i l : Fin 3} (h : Pl i v) (h' : Pl l u) (h0 : dot v u = 0) : l = i := by
  by_contra q
  obtain ⟨k, d⟩ := ex_D2 q
  rw [d.dot, h.1, h'.1] at h0
  exact mul_ne_zero (h.2 k d.2.2.symm) (h'.2 k d.2.1.symm) (by linarith)
/-- In a plane three nonzero vectors are not pairwise orthogonal. -/
theorem flat3 {a b c d x y : ℝ} (hb : b ≠ 0) (hd : d ≠ 0) (hx : x ≠ 0) (h1 : x * a + y * b = 0) (h2 : x * c + y * d = 0)
    (h3 : a * c + b * d = 0) : False := by
  have : (b * d) * (x ^ 2 + y ^ 2) = 0 := by linear_combination x ^ 2 * h3 - x * c * h1 + y * b * h2
  rcases mul_eq_zero.1 this with h | h
  · exact mul_ne_zero hb hd h
  · have := sq_pos_of_ne_zero' hx; nlinarith [sq_nonneg y]

theorem pl_diag {v u : R3} {i j k : Fin 3} (d : D i j k) (h : Pl i v) (h' : InI i u) (h0 : dot v u = 0) : ex v j k = 0 := by
  have vj := h.2 j d.1.symm; have vk := h.2 k d.2.1.symm
  rw [d.dot, h.1] at h0
  have := ex_orth (v := u) (w := v) (h'.1 j) (h'.1 k) vj vk (by linarith)
  rw [this, (ex_zero_iff (h'.1 j) (h'.1 k)).2 (h'.2 j k d.1.symm d.2.1.symm)]; simp
theorem pl_other {v u : R3} {i j k : Fin 3} (d : D i j k) (h : Pl i v) (uj : u j ≠ 0) (uk : u k ≠ 0) (h0 : dot v u = 0) : ex v j k = -ex u j k := by
  have vj := h.2 j d.1.symm; have vk := h.2 k d.2.1.symm
  rw [d.dot, h.1] at h0
  exact ex_orth uj uk vj vk (by linarith)

theorem far_pl {v : R3} {i j k : Fin 3} (d : D i j k) (h : Pl i v) (g : ¬∃ n, G v n) : Far (-4) 4 (ex v j k) := by
  intro n hn; by_contra q; push Not at q
  exact g (G_pl d h hn.symm q.1 q.2)
theorem far_in {v : R3} {i j : Fin 3} (hj : j ≠ i) (h : InI i v) (g : ¬∃ n, G v n) : Far (-2) 4 (ex v i j) := by
  intro n hn; by_contra q; push Not at q
  exact g (G_in hj h hn.symm q.1 q.2)
theorem inI_unique {v : R3} {i q : Fin 3} (h : InI i v) (h' : InI q v) (g : ¬∃ n, G v n) : i = q := by
  by_contra ne
  obtain ⟨k, d⟩ := ex_D2 ne
  apply (far_in d.1.symm h g).ne 0 (by norm_num) (by norm_num)
  rw [Int.cast_zero, ex_zero_iff (h.1 i) (h.1 q), h'.2 i k d.1 d.2.2.symm]
  exact h.2 k q d.2.1.symm d.1.symm

theorem G.dot_left {v u : R3} {n : ℕ} (g : G v n) (h : dot v u = 0) : dot (gvec n) u = 0 := by
  obtain ⟨-, r, hr, e⟩ := g
  have : dot v u = r * dot (gvec n) u := by unfold dot; simp only [e]; ring
  rw [this] at h; exact (mul_eq_zero.1 h).resolve_left hr

/-! ### Pairs -/
section
variable {o e a : ℕ} {A : Fin 3}

theorem pair_pl_in (va : valid a A o e = true) (ho : o < 2) (he : e < 2) {v u : R3} {i l : Fin 3} (hv : Pl i v) (hu : InI l u)
    (h0 : dot v u = 0) (gu : ¬∃ n, G u n) : ¬(sel a A o e v ∧ sel a A o e u) := by
  rintro ⟨s1, s2⟩
  by_cases q : l = i
  · subst q
    obtain ⟨j, k, d⟩ := ex_D l
    obtain ⟨n, g⟩ := G_pl (m := 0) d hv (by rw [pl_diag d hv hu h0]; simp) (by norm_num) (by norm_num)
    rw [sel_in d.1.symm hu (far_in d.1.symm hu gu)] at s2
    exact s2.1 ⟨n, g.1, (sel_grid g).1 s1, (g.zero l).1 hv.1, g.dot_left h0⟩
  · obtain ⟨k, d⟩ := ex_D2 (Ne.symm q)
    have f := far_in d.2.2.symm hu gu
    have ev := pl_other d hv (hu.1 l) (hu.1 k) h0
    have fv : Far (-2) 2 (ex v l k) := by rw [ev]; exact f.neg.mono (by norm_num) (by norm_num)
    have nz : ex u l k ≠ 0 := by simpa using f.ne 0 (by norm_num) (by norm_num)
    rw [sel_in d.2.2.symm hu f] at s2
    rcases d.cov A with x | x | x
    · subst x; exact sel_plA va ho he d hv fv s1
    · subst x
      rw [sel_pl va ho he d hv fv, ev, Par_neg nz] at s1
      rcases s2.2 with ⟨-, p⟩ | ⟨p, -⟩
      · exact s1 p
      · exact p rfl
    · subst x
      have e2 : ex v A l = ex u l A := by rw [ex_swap (hv.2 l d.1.symm) (hv.2 A d.2.1.symm), ev]; ring
      rw [sel_pl va ho he d.s hv (by rw [e2]; exact f.mono (by norm_num) (by norm_num)), e2] at s1
      rcases s2.2 with ⟨p, -⟩ | ⟨-, p⟩
      · exact d.2.2 p
      · exact (Par_neg nz).1 p s1

/-- One of the two rays is outside the 133. -/
theorem pair_aux (va : valid a A o e = true) (ho : o < 2) (he : e < 2) {v u : R3} (hv : v ≠ 0) (hu : u ≠ 0)
    (tv : In v → ∃ i, InI i v) (tu : In u → ∃ i, InI i u) (eq : In v → In u → EqProd v u) (h0 : dot v u = 0)
    (gv : ¬∃ n, G v n) : ¬(sel a A o e v ∧ sel a A o e u) := by
  rcases kinds hv with ⟨i, kv⟩ | ⟨i, kv⟩ | kv
  · exact absurd ⟨_, G_ax kv⟩ gv
  · rcases kinds hu with ⟨l, ku⟩ | ⟨l, ku⟩ | ku
    · have := pl_ax kv ku h0; subst this
      rintro ⟨s1, s2⟩
      rw [sel_ax va ku] at s2; subst s2
      obtain ⟨j, k, d⟩ := ex_D l
      exact sel_plA va ho he d kv ((far_pl d kv gv).mono (by norm_num) (by norm_num)) s1
    · have := pl_pl kv ku h0; subst this
      by_cases x : l = A
      · subst x
        obtain ⟨j, k, d⟩ := ex_D l
        exact fun s => sel_plA va ho he d kv ((far_pl d kv gv).mono (by norm_num) (by norm_num)) s.1
      · obtain ⟨k, d⟩ := ex_D2 x
        have f := far_pl d kv gv
        have eu := pl_other d ku (kv.2 A d.1.symm) (kv.2 k d.2.1.symm) (by rw [dot_comm]; exact h0)
        rw [sel_pl va ho he d kv (f.mono (by norm_num) (by norm_num)), sel_pl va ho he d ku (by rw [eu]; exact f.neg.mono (by norm_num) (by norm_num)), eu,
          Par_neg (by simpa using f.ne 0 (by norm_num) (by norm_num))]
        tauto
    · obtain ⟨l, tu⟩ := tu ku
      by_cases gu : ∃ n, G u n
      · -- then `v` is among the 133 too
        exfalso
        by_cases q : l = i
        · subst q
          obtain ⟨j, k, d⟩ := ex_D l
          exact gv (G_pl (m := 0) d kv (by rw [pl_diag d kv tu h0]; simp) (by norm_num) (by norm_num))
        · obtain ⟨k, d⟩ := ex_D2 (Ne.symm q)
          have f : Far (-4) 4 (ex u l k) := by
            have f := (far_pl d kv gv).neg
            rw [pl_other d kv (ku l) (ku k) h0] at f
            simpa using f
          exact far_not_grid d.2.2.symm tu (f.mono (by norm_num) (by norm_num)) gu
      · exact pair_pl_in va ho he kv tu h0 gu
  · obtain ⟨i, tv⟩ := tv kv
    rcases kinds hu with ⟨l, ku⟩ | ⟨l, ku⟩ | ku
    · exact absurd h0 (in_ax kv ku)
    · rw [dot_comm] at h0
      exact fun s => pair_pl_in va ho he ku tv h0 gv ⟨s.2, s.1⟩
    · obtain ⟨l, tu⟩ := tu ku
      rcases pair_InI tv tu h0 (eq kv ku) with ⟨q, r, s, d, h1, h2, h3, -⟩ | ⟨h, -⟩
      · have f := far_in d.1.symm h1 gv
        have e2 : ex u q r = 2 - ex v q r := by linarith
        have f2 : Far (-2) 4 (ex u q r) := by rw [e2]; exact f.two.mono (by norm_num) (by norm_num)
        have g2 := far_not_grid d.1.symm h2 f2
        rw [sel_in d.1.symm h1 f, sel_in d.1.symm h2 f2, e2, Par_neg (by simpa using f.ne 0 (by norm_num) (by norm_num)),
          Par_neg (by rw [← e2]; simpa using f2.ne 0 (by norm_num) (by norm_num)), Par_two (f.mono (k' := 0) (l' := 2) (by norm_num) (by norm_num))]
        tauto
      · obtain ⟨j, k, d⟩ := ex_D i
        exact absurd (h j d.1.symm) (by simpa using (far_in d.1.symm tv gv).ne (-2) (by norm_num) (by norm_num))

/-- **No two orthogonal rays are selected**, if this holds inside the 133. -/
theorem pair_ok (va : valid a A o e = true) (ho : o < 2) (he : e < 2) {v u : R3} (hv : v ≠ 0) (hu : u ≠ 0)
    (tv : In v → ∃ i, InI i v) (tu : In u → ∃ i, InI i u) (eq : In v → In u → EqProd v u) (eq' : In u → In v → EqProd u v) (h0 : dot v u = 0)
    (hg : ∀ n m, G v n → G u m → ¬(bit a n = true ∧ bit a m = true)) : ¬(sel a A o e v ∧ sel a A o e u) := by
  by_cases gv : ∃ n, G v n
  · by_cases gu : ∃ n, G u n
    · obtain ⟨n, gv⟩ := gv; obtain ⟨m, gu⟩ := gu
      rw [sel_grid gv, sel_grid gu]; exact hg n m gv gu
    · rw [dot_comm] at h0
      exact fun s => pair_aux va ho he hu hv tu tv eq' h0 gu ⟨s.2, s.1⟩
  · exact pair_aux va ho he hv hu tv tu eq h0 gv

/-! ### Bases -/

/-- **A base with a plane ray that is no diagonal**: the axis of the plane and the mate in the plane. -/
theorem base_of_pl {v u w : R3} {i j k : Fin 3} (d : D i j k) (hv : Pl i v) (nz : ex v j k ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0)
    (vu : dot v u = 0) (vw : dot v w = 0) (uw : dot u w = 0) (eq : In u → In w → EqProd u w) :
    (Ax i u ∧ Pl i w) ∨ (Ax i w ∧ Pl i u) := by
  have vj := hv.2 j d.1.symm
  have flat : ∀ {u w : R3}, Pl i u → w j ≠ 0 → w k ≠ 0 → dot v u = 0 → dot v w = 0 → dot u w = 0 → False := by
    intro u w hu wj wk vu vw uw
    rw [d.dot, hv.1] at vu vw; rw [d.dot, hu.1] at uw
    exact flat3 (a := u j) (c := w j) (y := v k) (hu.2 k d.2.1.symm) wk vj (by linarith) (by linarith) (by linarith)
  rcases kinds hu with ⟨l, ku⟩ | ⟨l, ku⟩ | ku
  · have := pl_ax hv ku vu; subst this
    rcases kinds hw with ⟨m, kw⟩ | ⟨m, kw⟩ | kw
    · have := pl_ax hv kw vw; subst this; exact absurd uw (ax_ax ku kw)
    · have := pl_pl hv kw vw; subst this; exact .inl ⟨ku, kw⟩
    · rw [dot_comm] at uw; exact absurd uw (in_ax kw ku)
  · have := pl_pl hv ku vu; subst this
    rcases kinds hw with ⟨m, kw⟩ | ⟨m, kw⟩ | kw
    · have := pl_ax hv kw vw; subst this; exact .inr ⟨kw, ku⟩
    · have := pl_pl hv kw vw; subst this
      exact (flat ku (kw.2 j d.1.symm) (kw.2 k d.2.1.symm) vu vw uw).elim
    · exact (flat ku (kw j) (kw k) vu vw uw).elim
  · rcases kinds hw with ⟨m, kw⟩ | ⟨m, kw⟩ | kw
    · exact absurd uw (in_ax ku kw)
    · have := pl_pl hv kw vw; subst this
      rw [dot_comm] at uw
      exact (flat kw (ku j) (ku k) vw vu uw).elim
    · exact absurd (pl_diag d hv (InI.of d ku (base_plane d hv ku kw vu vw uw (eq ku kw)).1) vu) nz

/-- The diagonal of a plane that is orthogonal to `v` is unique. -/
theorem ds_iff {u v : R3} {i : Fin 3} {n : ℕ} (hu : Pl i u) (hv : In v) (h0 : dot u v = 0) (g : G u n) :
    DS a i v ↔ bit a n = true := by
  obtain ⟨j, k, d⟩ := ex_D i
  constructor
  · rintro ⟨m, hm, hb, c, h⟩
    have : G u m := by
      have g0 : gvec m i = 0 := gvec_zero.2 c
      rw [d.dot, hu.1] at h0; rw [d.dot, g0] at h
      have gj : gvec m j ≠ 0 := by
        intro z
        rw [z] at h
        have z2 : gvec m k = 0 := (mul_eq_zero.1 (by linarith : gvec m k * v k = 0)).resolve_right (hv k)
        apply gvec_ne hm; ext l
        rcases d.cov l with rfl | rfl | rfl <;> simpa
      refine ⟨hm, u j / gvec m j, div_ne_zero (hu.2 j d.1.symm) gj, fun l => ?_⟩
      rcases d.cov l with rfl | rfl | rfl
      · rw [g0, hu.1]; simp
      · field_simp
      · rw [div_mul_eq_mul_div, eq_div_iff gj]
        apply mul_right_cancel₀ (hv l)
        linear_combination gvec m j * h0 - u j * h
    rwa [g.unique this]
  · exact fun hb => ⟨n, g.1, hb, (g.zero i).1 hu.1, g.dot_left h0⟩

theorem base_in_aux {v u w : R3} {i : Fin 3} (hv : In v) (hw : In w) (hu : Pl i u)
    (eq : EqProd v w) (vu : dot v u = 0) (vw : dot v w = 0) (uw : dot u w = 0) (gv : ¬∃ n, G v n) :
    sel a A o e v ∨ sel a A o e u ∨ sel a A o e w := by
  obtain ⟨j, k, d⟩ := ex_D i
  have uv : dot u v = 0 := by rw [dot_comm]; exact vu
  have b := base_plane d hu hv hw uv uw vw eq
  have iv := InI.of d hv b.1; have iw := InI.of d hw b.2
  obtain ⟨n, g⟩ := G_pl (m := 0) d hu (by rw [pl_diag d hu iv uv]; simp) (by norm_num) (by norm_num)
  rcases pair_InI iv iw vw eq with ⟨q, r, s, d', h1, h2, h3, -⟩ | ⟨h, -⟩
  · have := inI_unique iv h1 gv; subst this
    have f := far_in d'.1.symm h1 gv
    have e2 : ex w i r = 2 - ex v i r := by linarith
    have f2 : Far (-2) 4 (ex w i r) := by rw [e2]; exact f.two.mono (by norm_num) (by norm_num)
    rw [sel_grid g, sel_in d'.1.symm h1 f, sel_in d'.1.symm h2 f2, ds_iff hu hv uv g, ds_iff hu hw uw g, e2,
      Par_neg (by simpa using f.ne 0 (by norm_num) (by norm_num)),
      Par_neg (by rw [← e2]; simpa using f2.ne 0 (by norm_num) (by norm_num)), Par_two (f.mono (k' := 0) (l' := 2) (by norm_num) (by norm_num))]
    tauto
  · exact absurd (h j d.1.symm) (by simpa using (far_in d.1.symm iv gv).ne (-2) (by norm_num) (by norm_num))

/-- A base with a ray outside the 133. -/
theorem base_aux (va : valid a A o e = true) (ho : o < 2) (he : e < 2) {v u w : R3} (hv : v ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0)
    (e1 : In v → In u → EqProd v u) (e2 : In v → In w → EqProd v w) (e3 : In u → In w → EqProd u w)
    (vu : dot v u = 0) (vw : dot v w = 0) (uw : dot u w = 0) (gv : ¬∃ n, G v n) :
    sel a A o e v ∨ sel a A o e u ∨ sel a A o e w := by
  rcases kinds hv with ⟨i, kv⟩ | ⟨i, kv⟩ | kv
  · exact absurd ⟨_, G_ax kv⟩ gv
  · obtain ⟨j, k, d⟩ := ex_D i
    have nz : ex v j k ≠ 0 := by simpa using (far_pl d kv gv).ne 0 (by norm_num) (by norm_num)
    have main : ∀ {u w : R3}, Ax i u → Pl i w → dot v w = 0 → sel a A o e v ∨ sel a A o e u ∨ sel a A o e w := by
      intro u w ku kw vw
      by_cases x : i = A
      · exact .inr (.inl ((sel_ax va ku).2 x))
      · obtain ⟨k, d⟩ := ex_D2 x
        have f := far_pl d kv gv
        have eu := pl_other d kw (kv.2 A d.1.symm) (kv.2 k d.2.1.symm) (by rw [dot_comm]; exact vw)
        rw [sel_pl va ho he d kv (f.mono (by norm_num) (by norm_num)), sel_pl va ho he d kw (by rw [eu]; exact f.neg.mono (by norm_num) (by norm_num)), eu,
          Par_neg (by simpa using f.ne 0 (by norm_num) (by norm_num))]
        tauto
    rcases base_of_pl d kv nz hu hw vu vw uw e3 with ⟨p, q⟩ | ⟨p, q⟩
    · exact main p q vw
    · have := main p q vu; tauto
  · rcases kinds hu with ⟨l, ku⟩ | ⟨l, ku⟩ | ku
    · exact absurd vu (in_ax kv ku)
    · rcases kinds hw with ⟨m, kw⟩ | ⟨m, kw⟩ | kw
      · exact absurd vw (in_ax kv kw)
      · have := pl_pl ku kw uw; subst this
        obtain ⟨j, k, d⟩ := ex_D m
        rw [dot_comm, d.dot, ku.1] at vu; rw [dot_comm, d.dot, kw.1] at vw; rw [d.dot, ku.1] at uw
        exact (flat3 (a := w j) (c := v j) (y := u k) (kw.2 k d.2.1.symm) (kv k) (ku.2 j d.1.symm) (by linarith) (by linarith) (by linarith)).elim
      · exact base_in_aux kv kw ku (e2 kv kw) vu vw uw gv
    · rcases kinds hw with ⟨m, kw⟩ | ⟨m, kw⟩ | kw
      · exact absurd vw (in_ax kv kw)
      · have := base_in_aux (a := a) (A := A) (o := o) (e := e) kv ku kw (e1 kv ku) vw vu (by rw [dot_comm]; exact uw) gv
        tauto
      · obtain ⟨i, iv, h⟩ := base_int kv ku kw vu vw uw (e1 kv ku) (e2 kv kw) (e3 ku kw)
        obtain ⟨j, k, d⟩ := ex_D i
        exact absurd (h j d.1.symm) (by simpa using (far_in d.1.symm iv gv).ne (-2) (by norm_num) (by norm_num))
end

/-! ### Neighbours of the 133 inside the 133 (section 4) -/

theorem grid_in_range {v : R3} {n : ℕ} (g : G v n) {i j : Fin 3} (hj : j ≠ i) (h : InI i v) :
    ∃ m : ℤ, ex v i j = m ∧ -2 ≤ m ∧ m ≤ 4 := by
  by_contra q
  push Not at q
  refine far_not_grid hj h (fun m hm => ?_) ⟨n, g⟩
  have := q m hm.symm; omega
theorem grid_pl_range {v : R3} {n : ℕ} (g : G v n) {i j k : Fin 3} (d : D i j k) (h : Pl i v) :
    ∃ m : ℤ, ex v j k = m ∧ -4 ≤ m ∧ m ≤ 4 := by
  have ci := (g.zero i).1 h.1
  have cj := (g.zero j).not.1 (h.2 j d.1.symm); have ck := (g.zero k).not.1 (h.2 k d.2.1.symm)
  refine ⟨_, g.ex cj ck, ?_, ?_⟩
  · have := (ray_range n g.1 i k j d.s).1 ci; omega
  · have := (ray_range n g.1 i j k d).1 ci; omega

/-- Every neighbour of an interior ray of the 133 is one of the 133. -/
theorem nbr_in {v u : R3} {n : ℕ} (g : G v n) (hv : In v) (hu : u ≠ 0) (tv : In v → ∃ i, InI i v) (tu : In u → ∃ i, InI i u)
    (eq : In v → In u → EqProd v u) (h0 : dot v u = 0) : ∃ m, G u m := by
  obtain ⟨l, iv⟩ := tv hv
  rcases kinds hu with ⟨i, ku⟩ | ⟨i, ku⟩ | ku
  · exact ⟨_, G_ax ku⟩
  · rw [dot_comm] at h0
    by_cases q : l = i
    · subst q
      obtain ⟨j, k, d⟩ := ex_D l
      exact G_pl (m := 0) d ku (by rw [pl_diag d ku iv h0]; simp) (by norm_num) (by norm_num)
    · obtain ⟨k, d⟩ := ex_D2 (Ne.symm q)
      obtain ⟨m, h1, h2, h3⟩ := grid_in_range g d.2.2.symm iv
      exact G_pl (m := -m) d ku (by rw [pl_other d ku (hv l) (hv k) h0, h1]; push_cast; rfl) (by omega) (by omega)
  · obtain ⟨i, iu⟩ := tu ku
    rcases pair_InI iv iu h0 (eq hv ku) with ⟨q, r, s, d, h1, h2, h3, -⟩ | ⟨-, h⟩
    · obtain ⟨m, k1, k2, k3⟩ := grid_in_range g d.1.symm h1
      exact G_in (m := 2 - m) d.1.symm h2 (by push_cast; linarith) (by omega) (by omega)
    · obtain ⟨j, k, d⟩ := ex_D i
      exact G_in (m := -2) d.1.symm iu (by rw [h j d.1.symm]; norm_num) (by norm_num) (by norm_num)

/-- Every neighbour of a plane ray of level 1 or 2 is one of the 133. -/
theorem nbr_pl {v u : R3} {i j k : Fin 3} (d : D i j k) (hv : Pl i v) {m : ℤ} (hm : ex v j k = m) (m0 : m ≠ 0) (m1 : -2 ≤ m) (m2 : m ≤ 2)
    (hu : u ≠ 0) (tu : In u → ∃ i, InI i u) (h0 : dot v u = 0) : ∃ n, G u n := by
  rcases kinds hu with ⟨l, ku⟩ | ⟨l, ku⟩ | ku
  · exact ⟨_, G_ax ku⟩
  · have := pl_pl hv ku h0; subst this
    rw [dot_comm] at h0
    exact G_pl (m := -m) d ku (by rw [pl_other d ku (hv.2 j d.1.symm) (hv.2 k d.2.1.symm) h0, hm]; push_cast; rfl) (by omega) (by omega)
  · obtain ⟨l, iu⟩ := tu ku
    have e1 := pl_other d hv (ku j) (ku k) h0
    have e2 := ex_swap (ku j) (ku k)
    rcases d.cov l with x | x | x
    · subst x
      have := pl_diag d hv iu h0
      rw [hm] at this; exact absurd (by exact_mod_cast this) m0
    · subst x
      exact G_in (m := -m) d.2.2.symm iu (by push_cast; linarith) (by omega) (by omega)
    · subst x
      exact G_in (m := m) d.2.2 iu (by linarith) (by omega) (by omega)

/-- The other rays of a base with a plane ray of the 133 that is no diagonal. -/
theorem nbr_base {v u w : R3} {n : ℕ} (g : G v n) {i j k : Fin 3} (d : D i j k) (hv : Pl i v) (nz : ex v j k ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0)
    (vu : dot v u = 0) (vw : dot v w = 0) (uw : dot u w = 0) (eq : In u → In w → EqProd u w) : (∃ m, G u m) ∧ ∃ m, G w m := by
  obtain ⟨m, h1, h2, h3⟩ := grid_pl_range g d hv
  have mate : ∀ {w : R3}, Pl i w → dot v w = 0 → ∃ m, G w m := by
    intro w kw h0
    rw [dot_comm] at h0
    exact G_pl (m := -m) d kw (by rw [pl_other d kw (hv.2 j d.1.symm) (hv.2 k d.2.1.symm) h0, h1]; push_cast; rfl) (by omega) (by omega)
  rcases base_of_pl d hv nz hu hw vu vw uw eq with ⟨p, q⟩ | ⟨p, q⟩
  · exact ⟨⟨_, G_ax p⟩, mate q vw⟩
  · exact ⟨mate q vu, ⟨_, G_ax p⟩⟩

end EqualProducts
