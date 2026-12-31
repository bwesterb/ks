import AngularRecords.Main
import OneFullTriple.Compare

/-!
# Controls: seventeen pairs can prevent the extension

The points are rational; the shared ones come from a search (`search/ex17.cpp`, `search/rational17.py`), and nine are solutions of a quadratic equation (`exists_mid`).
-/

open scoped InnerProductSpace
open Real TriangleRules Exchange Cutting OneFullTriple

namespace AngularRecords

/-- **One option between `u` and `w`**: a projection `v` of `u` with prescribed inner product with `w`. -/
theorem exists_mid (u w : ℂ) (κ : ℝ) (_ : 0 < u.re ^ 2 + u.im ^ 2) (w0 : 0 < w.re ^ 2 + w.im ^ 2) (k0 : κ ≠ 0)
    (h : (2 * κ - (u.re * w.re + u.im * w.im)) ^ 2 ≤ (u.re ^ 2 + u.im ^ 2) * (w.re ^ 2 + w.im ^ 2)) : ∃ v : ℂ, v ≠ 0 ∧ Step u v ∧ ⟪v, w⟫_ℝ = κ := by
  set a := u.re ^ 2 + u.im ^ 2 with ha
  set b := w.re ^ 2 + w.im ^ 2 with hb
  set t := 2 * κ - (u.re * w.re + u.im * w.im) with ht
  set s := √(a * b - t ^ 2) with hs
  have s2 : s ^ 2 = a * b - t ^ 2 := sq_sqrt (by linarith)
  -- `v = (u + m)/2` with `|m| = |u|`, `m·w = t`
  let v : ℂ := ⟨(u.re + (t * w.re - s * w.im) / b) / 2, (u.im + (t * w.im + s * w.re) / b) / 2⟩
  have e1 : ((t * w.re - s * w.im) / b) ^ 2 + ((t * w.im + s * w.re) / b) ^ 2 = a := by
    field_simp
    linear_combination b * s2 - (t ^ 2 + s ^ 2) * hb
  have e2 : (t * w.re - s * w.im) / b * w.re + (t * w.im + s * w.re) / b * w.im = t := by
    field_simp
    linear_combination -t * hb
  have e3 : ⟪v, w⟫_ℝ = κ := by
    rw [inner_eq]
    linear_combination e2 / 2 + ht / 2
  refine ⟨v, ?_, ?_, e3⟩
  · intro h0
    rw [h0, inner_zero_left] at e3
    exact k0 e3.symm
  · unfold Step
    rw [inner_eq, norm_sq_eq]
    linear_combination -e1 / 4 - ha / 4

/-! ### The points -/

noncomputable def R0 : ℂ := ⟨279 / 200, 0⟩
noncomputable def R1 : ℂ := ⟨-200 / 279, 119 / 100⟩
noncomputable def R2 : ℂ := ⟨-200 / 279, -11784100 / 9263079⟩
noncomputable def X0 : ℂ := ⟨43 / 100, 101 / 100⟩
noncomputable def X1 : ℂ := ⟨-9 / 8, -3 / 40⟩
noncomputable def X2 : ℂ := ⟨73 / 100, -43 / 50⟩
noncomputable def Y0 : ℂ := ⟨147591 / 123850, 121923 / 247700⟩
noncomputable def Y1 : ℂ := ⟨-7840001 / 7694200, 603077 / 744600⟩
noncomputable def Y2 : ℂ := ⟨-124481200 / 935570979, -1244812000 / 935570979⟩
noncomputable def Z0 : ℂ := ⟨321 / 7825, 321 / 313⟩
noncomputable def Z1 : ℂ := ⟨-261 / 274, -609 / 1370⟩

theorem step_of {u w : ℂ} (h : u.re * w.re + u.im * w.im = w.re * w.re + w.im * w.im) : Step u w := by
  unfold Step; rw [inner_eq, norm_sq_eq]; exact h

theorem ne_of_re {w : ℂ} (h : w.re ≠ 0) : w ≠ 0 := fun e => h (by rw [e]; rfl)

/-- A chain of forced options. -/
theorem forced {A : Finset ℂ} {c : Set ℂ} (hc : Free c) (hA : ∀ T ∈ A, T ∉ c → opp T ∈ c) {u w : ℂ} (hu : u ∈ c) (hw : w ∈ A) (w0 : w ≠ 0) (st : Step u w) : w ∈ c := by
  by_contra h
  exact hc u hu _ (hA w hw h) ((step_iff w0).1 st)

open Classical in
/-- **Seventeen binary pairs that prevent each slope of a full triple.**  Three options (`X0`, `X1`, `X2`) are used for two roots each. -/
theorem seventeen : ∃ (A : Finset ℂ) (a b k : ℂ), A.card ≤ 17 ∧ (0 : ℂ) ∉ A ∧ Triple a b k ∧ Blocks A a ∧ Blocks A b ∧ Blocks A k := by
  have mid : ∀ u w : ℂ, 0 < u.re ^ 2 + u.im ^ 2 → 0 < w.re ^ 2 + w.im ^ 2 →
      (2 * (w.re * w.re + w.im * w.im) - (u.re * w.re + u.im * w.im)) ^ 2 ≤ (u.re ^ 2 + u.im ^ 2) * (w.re ^ 2 + w.im ^ 2) → ∃ v : ℂ, v ≠ 0 ∧ Step u v ∧ Step v w := by
    intro u w h1 h2 h3
    obtain ⟨v, a, b, c⟩ := exists_mid u w _ h1 h2 (by nlinarith) h3
    exact ⟨v, a, b, by unfold Step; rw [c, norm_sq_eq]⟩
  have last : ∀ u w : ℂ, 0 < u.re ^ 2 + u.im ^ 2 → 0 < w.re ^ 2 + w.im ^ 2 →
      (2 * (-1) - (u.re * w.re + u.im * w.im)) ^ 2 ≤ (u.re ^ 2 + u.im ^ 2) * (w.re ^ 2 + w.im ^ 2) → ∃ v : ℂ, v ≠ 0 ∧ Step u v ∧ Conflict v w :=
    fun u w h1 h2 h3 => exists_mid u w (-1) h1 h2 (by norm_num) h3
  obtain ⟨V0, v0, a1, a2⟩ := mid Y0 X0 (by norm_num [Y0]) (by norm_num [X0]) (by norm_num [Y0, X0])
  obtain ⟨W0, w0, a3, a4⟩ := mid R1 X0 (by norm_num [R1]) (by norm_num [X0]) (by norm_num [R1, X0])
  obtain ⟨V1, v1, b1, b2⟩ := mid Y1 X1 (by norm_num [Y1]) (by norm_num [X1]) (by norm_num [Y1, X1])
  obtain ⟨W1, w1, b3, b4⟩ := mid R2 X1 (by norm_num [R2]) (by norm_num [X1]) (by norm_num [R2, X1])
  obtain ⟨V2, v2, c1, c2⟩ := mid Y2 X2 (by norm_num [Y2]) (by norm_num [X2]) (by norm_num [Y2, X2])
  obtain ⟨W2, w2, c3, c4⟩ := mid R0 X2 (by norm_num [R0]) (by norm_num [X2]) (by norm_num [R0, X2])
  obtain ⟨U0, u0, d1, d2⟩ := last Z0 X2 (by norm_num [Z0]) (by norm_num [X2]) (by norm_num [Z0, X2])
  obtain ⟨U1, u1, d3, d4⟩ := last Z1 X0 (by norm_num [Z1]) (by norm_num [X0]) (by norm_num [Z1, X0])
  obtain ⟨U2, u2, d5, d6⟩ := last X2 X1 (by norm_num [X2]) (by norm_num [X1]) (by norm_num [X2, X1])
  have x0 : X0 ≠ 0 := ne_of_re (by norm_num [X0])
  have x1 : X1 ≠ 0 := ne_of_re (by norm_num [X1])
  have x2 : X2 ≠ 0 := ne_of_re (by norm_num [X2])
  have y0 : Y0 ≠ 0 := ne_of_re (by norm_num [Y0])
  have y1 : Y1 ≠ 0 := ne_of_re (by norm_num [Y1])
  have y2 : Y2 ≠ 0 := ne_of_re (by norm_num [Y2])
  have z0 : Z0 ≠ 0 := ne_of_re (by norm_num [Z0])
  have z1 : Z1 ≠ 0 := ne_of_re (by norm_num [Z1])
  have s0 : Step R0 Y0 := step_of (by norm_num [R0, Y0])
  have s1 : Step R1 Y1 := step_of (by norm_num [R1, Y1])
  have s2 : Step R2 Y2 := step_of (by norm_num [R2, Y2])
  have s3 : Step X0 Z0 := step_of (by norm_num [X0, Z0])
  have s4 : Step X1 Z1 := step_of (by norm_num [X1, Z1])
  have k01 : Conflict R0 R1 := by unfold Conflict; rw [inner_eq]; norm_num [R0, R1]
  have k02 : Conflict R0 R2 := by unfold Conflict; rw [inner_eq]; norm_num [R0, R2]
  have k12 : Conflict R1 R2 := by unfold Conflict; rw [inner_eq]; norm_num [R1, R2]
  let A : Finset ℂ := [X0, X1, X2, Y0, Y1, Y2, V0, V1, V2, W0, W1, W2, Z0, Z1, U0, U1, U2].toFinset
  have start : ∀ r : ℂ, (∀ c : Set ℂ, Free c → r ∈ c → (∀ T ∈ A, T ∉ c → opp T ∈ c) → False) → Blocks A r := by
    intro r h c hc hr
    by_contra hh
    push Not at hh
    exact h c hc hr hh
  refine ⟨A, R0, R1, R2, (List.toFinset_card_le _).trans (by simp), ?_, Triple.of_plane (by simp) k01 k02 k12, start _ fun c hc hr hA => ?_, start _ fun c hc hr hA => ?_, start _ fun c hc hr hA => ?_⟩
  · simp only [A, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨x0.symm, x1.symm, x2.symm, y0.symm, y1.symm, y2.symm, v0.symm, v1.symm, v2.symm, w0.symm, w1.symm, w2.symm, z0.symm, z1.symm, u0.symm, u1.symm, u2.symm⟩
  all_goals have go := fun {u w : ℂ} => forced (u := u) (w := w) hc hA
  · have h1 := go hr (by simp [A]) y0 s0
    have h2 := go h1 (by simp [A]) v0 a1
    have h3 := go h2 (by simp [A]) x0 a2
    have h4 := go hr (by simp [A]) w2 c3
    have h5 := go h4 (by simp [A]) x2 c4
    have h6 := go h3 (by simp [A]) z0 s3
    have h7 := go h6 (by simp [A]) u0 d1
    exact hc _ h7 _ h5 d2
  · have h1 := go hr (by simp [A]) y1 s1
    have h2 := go h1 (by simp [A]) v1 b1
    have h3 := go h2 (by simp [A]) x1 b2
    have h4 := go hr (by simp [A]) w0 a3
    have h5 := go h4 (by simp [A]) x0 a4
    have h6 := go h3 (by simp [A]) z1 s4
    have h7 := go h6 (by simp [A]) u1 d3
    exact hc _ h7 _ h5 d4
  · have h1 := go hr (by simp [A]) y2 s2
    have h2 := go h1 (by simp [A]) v2 c1
    have h3 := go h2 (by simp [A]) x2 c2
    have h4 := go hr (by simp [A]) w1 b3
    have h5 := go h4 (by simp [A]) x1 b4
    have h7 := go h3 (by simp [A]) u2 d5
    exact hc _ h7 _ h5 d6

/-- So the finite check is false for 17 pairs. -/
theorem not_finiteCheck_seventeen : ¬FiniteCheck 17 := fun h => by
  obtain ⟨A, a, b, k, cA, A0, t, ha, hb, hk⟩ := seventeen
  rcases reduce_plane h A0 cA t with h | h | h
  exacts [h ha, h hb, h hk]

/-! ### In ℝ³ -/

/-- **One full triple and 17 others can forbid a ray at one.**  At most 18 orthogonal triples of ℝ³, only the first of them without a ray orthogonal to
`v`, such that every colouring that selects `v` misses one of them completely. -/
theorem eighteen : ∃ (v : E) (t : Fin 3 → E) (n : ℕ) (B : Fin n → Fin 3 → E), n ≤ 17 ∧ TenRequired.IsBase t ∧ (∀ k, ⟪v, t k⟫_ℝ ≠ 0) ∧
    (∀ i, TenRequired.IsBase (B i)) ∧ (∀ i, ∃ k, ⟪v, B i k⟫_ℝ = 0) ∧
    ∀ c, TenRequired.IsColouring c → c v → (∀ k, ¬c (t k)) ∨ ∃ i, ∀ k, ¬c (B i k) := by
  obtain ⟨e, he⟩ := exists_unit
  have rk := plane_rank he
  obtain ⟨L⟩ := exists_iso rk
  obtain ⟨A', a', b', k', cA', A0', tr', ha', hb', hk'⟩ := seventeen
  let A : Finset (Plane e) := A'.image L.symm
  have cA : A.card ≤ 17 := Finset.card_image_le.trans cA'
  have A0 : (0 : Plane e) ∉ A := by
    intro h
    obtain ⟨x, hx, h⟩ := Finset.mem_image.1 h
    exact A0' (L.symm.map_eq_zero_iff.1 h ▸ hx)
  obtain ⟨a, b, k, tr, ha, hb, hk⟩ : ∃ a b k : Plane e, Triple a b k ∧ Blocks A a ∧ Blocks A b ∧ Blocks A k :=
    ⟨_, _, _, triple_map L.symm tr', blocks_map L.symm ha', blocks_map L.symm hb', blocks_map L.symm hk'⟩
  obtain ⟨B, b1, b2, b3⟩ := bases_of he A A0
  have q : ∀ {x y : Plane e}, Conflict x y → ⟪ray e x, ray e y⟫_ℝ = 0 := fun {x y} h => by
    have h' : ⟪x, y⟫_ℝ = -1 := h
    rw [ray_inner he, h']; norm_num
  refine ⟨e, ![ray e a, ray e b, ray e k], A.card, B, cA, ⟨fun i => ?_, fun i j hij => ?_⟩, fun i => ?_, b1, b2, fun c hc ce => ?_⟩
  · fin_cases i <;> exact ray_ne he _
  · fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, q tr.ab, q tr.ak, q tr.ab.symm, absurd rfl hij, q tr.bk, q tr.ak.symm, q tr.bk.symm, absurd rfl hij]
  · fin_cases i <;> · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]; rw [e_ray he]; exact one_ne_zero
  · by_contra hh
    rw [not_or] at hh
    obtain ⟨h1, h2⟩ := hh
    apply h1
    intro i hi
    fin_cases i
    exacts [h2 (b3 a ha c hc ce hi), h2 (b3 b hb c hc ce hi), h2 (b3 k hk c hc ce hi)]

/-- So "at most 17 bases" cannot be dropped from the main theorem. -/
theorem seventeen_needed : ¬∀ (v : E), v ≠ 0 → ∀ (n : ℕ) (b : Fin n → Fin 3 → E), (∀ i, TenRequired.IsBase (b i)) →
    (∀ i j, (∀ k, ⟪v, b i k⟫_ℝ ≠ 0 ∧ ∀ r : ℝ, b i k ≠ r • v) → (∀ k, ⟪v, b j k⟫_ℝ ≠ 0 ∧ ∀ r : ℝ, b j k ≠ r • v) → i = j) →
    ∃ c : E → Prop, TenRequired.IsColouring c ∧ c v ∧ ∀ i, ∃! k, c (b i k) := by
  intro H
  obtain ⟨v, t, n, B, -, h1, h2, h3, h4, h5⟩ := eighteen
  have v0 : v ≠ 0 := by rintro rfl; exact h2 0 (inner_zero_left _)
  obtain ⟨c, hc, cv, hm⟩ := H v v0 (n + 1) (Fin.cons t B) (fun i => by refine Fin.cases ?_ (fun i => ?_) i; exacts [h1, h3 i]) (fun i j hi hj => by
    have : ∀ i : Fin (n + 1), (∀ k, ⟪v, (Fin.cons t B : Fin (n + 1) → Fin 3 → E) i k⟫_ℝ ≠ 0 ∧ ∀ r : ℝ, (Fin.cons t B : Fin (n + 1) → Fin 3 → E) i k ≠ r • v) → i = 0 := by
      intro i
      refine Fin.cases (fun _ => rfl) (fun i hi => ?_) i
      obtain ⟨k, hk⟩ := h4 i
      exact absurd hk (hi k).1
    rw [this i hi, this j hj])
  rcases h5 c hc cv with h | ⟨i, h⟩
  · obtain ⟨k, hk, -⟩ := hm 0; exact h k hk
  · obtain ⟨k, hk, -⟩ := hm i.succ; exact h k hk

open Classical in
/-- **At most 18 bases, only one of them untouched, that force a ray to 0.** -/
theorem forces_eighteen : ∃ (V : Type) (x : V → E) (v : V) (F : Finset (Finset V)), IsRays x ∧ (∀ t ∈ F, IsBase x t ∧ v ∉ t) ∧ Forces x F v ∧
    (F.filter (IsFull x v)).card ≤ 1 ∧ F.card ≤ 18 := by
  obtain ⟨v, t, n, B, hn, h1, h2, h3, h4, h5⟩ := eighteen
  have v0 : v ≠ 0 := by rintro rfl; exact h2 0 (inner_zero_left _)
  let L : ∀ y : E, y ≠ 0 → Projectivization ℝ E := fun y hy => Projectivization.mk ℝ y hy
  -- right angles between lines
  have ort : ∀ y z (hy : y ≠ 0) (hz : z ≠ 0), ⟪lineVec (L y hy), lineVec (L z hz)⟫_ℝ = 0 ↔ ⟪y, z⟫_ℝ = 0 := by
    intro y z hy hz
    obtain ⟨r, r0, hr⟩ := lineVec_mk hy
    obtain ⟨s, s0, hs⟩ := lineVec_mk hz
    simp only [L]
    rw [hr, hs, real_inner_smul_left, real_inner_smul_right]
    simp [r0, s0]
  have lne : ∀ y z (hy : y ≠ 0) (hz : z ≠ 0), ⟪y, z⟫_ℝ = 0 → L y hy ≠ L z hz := by
    intro y z hy hz h e
    have := (ort y z hy hz).2 h
    rw [e, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at this
    exact Projectivization.rep_nonzero _ this
  let S : ∀ b : Fin 3 → E, TenRequired.IsBase b → Finset (Projectivization ℝ E) := fun b hb => Finset.univ.image fun k => L (b k) (hb.ne_zero k)
  have memS : ∀ b hb l, l ∈ S b hb ↔ ∃ k, L (b k) (hb.ne_zero k) = l := fun b hb l => by simp [S]
  have base : ∀ b hb, IsBase lineVec (S b hb) := by
    intro b hb
    refine ⟨fun l hl m hm ne => ⟨ne, ?_⟩, ?_⟩
    · obtain ⟨i, rfl⟩ := (memS b hb l).1 hl
      obtain ⟨j, rfl⟩ := (memS b hb m).1 hm
      exact (ort _ _ _ _).2 (hb.orth i j fun e => ne (by subst e; rfl))
    · rw [Finset.card_image_of_injective _ fun i j e => ?_]
      · simp
      · by_contra hne
        exact lne _ _ (hb.ne_zero i) (hb.ne_zero j) (hb.orth i j hne) e
  set F := insert (S t h1) (Finset.univ.image fun i => S (B i) (h3 i)) with hF
  have cF : F.card ≤ n + 1 := (Finset.card_insert_le _ _).trans (by have : _ ≤ _ := Finset.card_image_le (s := Finset.univ) (f := fun i => S (B i) (h3 i)); simp at this; omega)
  have notfull : ∀ i, ¬IsFull lineVec (L v v0) (S (B i) (h3 i)) := by
    intro i h
    obtain ⟨k, hk⟩ := h4 i
    exact (h _ ((memS (B i) (h3 i) _).2 ⟨k, rfl⟩)).2 ((ort _ _ v0 ((h3 i).ne_zero k)).2 hk)
  -- bases through `v` are met by `v` and can be left out
  refine ⟨_, lineVec, L v v0, F.filter fun s => L v v0 ∉ s, lineVec_rays, fun s hs => ?_, fun c hc hv => ?_, ?_,
    (Finset.card_filter_le _ _).trans (by omega)⟩
  · obtain ⟨hs, hv⟩ := Finset.mem_filter.1 hs
    refine ⟨?_, hv⟩
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact base t h1
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
      exact base (B i) (h3 i)
  · suffices ∃ s ∈ F, ∀ l ∈ s, l ∉ c by
      obtain ⟨s, hs, hm⟩ := this
      exact ⟨s, by simpa using ⟨hs, fun h => hm _ h hv⟩, hm⟩
    have col : TenRequired.IsColouring fun y => ∃ hy : y ≠ 0, L y hy ∈ c := by
      refine ⟨fun r y hr => ⟨fun ⟨h, m⟩ => ?_, fun ⟨h, m⟩ => ?_⟩, fun y z hy hz h => ?_⟩
      · have hy : y ≠ 0 := fun e => h (by rw [e, smul_zero])
        refine ⟨hy, ?_⟩
        rwa [show L y hy = L (r • y) h from ((Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨r, rfl⟩).symm]
      · have hy : r • y ≠ 0 := smul_ne_zero hr h
        refine ⟨hy, ?_⟩
        rwa [show L (r • y) hy = L y h from (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨r, rfl⟩]
      · rintro ⟨⟨_, m1⟩, _, m2⟩
        exact hc _ m1 _ m2 (lne y z hy hz h) ((ort y z hy hz).2 h)
    rcases h5 _ col ⟨v0, hv⟩ with h | ⟨i, h⟩
    · refine ⟨_, Finset.mem_insert_self _ _, fun l hl hl' => ?_⟩
      obtain ⟨k, rfl⟩ := (memS t h1 l).1 hl
      exact h k ⟨_, hl'⟩
    · refine ⟨S (B i) (h3 i), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)), fun l hl hl' => ?_⟩
      obtain ⟨k, rfl⟩ := (memS (B i) (h3 i) l).1 hl
      exact h k ⟨_, hl'⟩
  · refine Finset.card_le_one.2 fun s hs s' hs' => ?_
    have : ∀ s ∈ (F.filter fun s => L v v0 ∉ s).filter (IsFull lineVec (L v v0)), s = S t h1 := by
      intro s hs
      obtain ⟨hs, hh⟩ := Finset.mem_filter.1 hs
      rcases Finset.mem_insert.1 (Finset.mem_filter.1 hs).1 with rfl | hs
      · rfl
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
        exact absurd hh (notfull i)
    rw [this s hs, this s' hs']

open Classical in
/-- **The exact number.**  18 is the least number of bases, of which at most one is full (has no ray orthogonal to `v` and does not contain `v`), that force a ray `v` to 0. -/
theorem least_eighteen : IsLeast {n | ∃ (V : Type) (x : V → E) (v : V) (F : Finset (Finset V)), IsRays x ∧ (∀ t ∈ F, IsBase x t) ∧ Forces x F v ∧
    (F.filter (IsFull x v)).card ≤ 1 ∧ F.card = n} 18 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨V, x, v, F, h1, h2, h3, h4, h5⟩ := forces_eighteen
    refine ⟨V, x, v, F, h1, fun t ht => (h2 t ht).1, h3, h4, le_antisymm h5 ?_⟩
    by_contra h
    exact not_forces h1 (fun t ht => (h2 t ht).1) (by omega) h4 h3
  · rintro n ⟨V, x, v, F, h1, h2, h3, h4, rfl⟩
    by_contra h
    exact not_forces h1 h2 (by omega) h4 h3

/-- A forced 0 does not need 19 bases.  (`OneFullTriple.not_basePrice_20`: not 20.) -/
theorem not_basePrice_19 : ¬BasePrice 19 := fun h => by
  obtain ⟨V, x, v, F, h1, h2, h3, -, h5⟩ := forces_eighteen
  have := h x v F h1 h2 h3
  omega

end AngularRecords
