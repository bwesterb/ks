import RepairPaths.Statement

/-! # Bases, steps, and the geometry of one step -/

open scoped InnerProductSpace
open TriangleRules Cutting

namespace RepairPaths

/-! ### Three orthogonal vectors -/

/-- Nonzero and pairwise orthogonal. -/
structure Tri (u v w : E) : Prop where
  u0 : u ≠ 0
  v0 : v ≠ 0
  w0 : w ≠ 0
  uv : ⟪u, v⟫_ℝ = 0
  uw : ⟪u, w⟫_ℝ = 0
  vw : ⟪v, w⟫_ℝ = 0

lemma ip_comm (u v : E) : ⟪u, v⟫_ℝ = ⟪v, u⟫_ℝ := (real_inner_comm _ _)
lemma ip_pos {u : E} (h : u ≠ 0) : 0 < ⟪u, u⟫_ℝ := real_inner_self_pos.2 h
lemma ip_zero_comm {u v : E} (h : ⟪u, v⟫_ℝ = 0) : ⟪v, u⟫_ℝ = 0 := by rw [ip_comm]; exact h

lemma Tri.expand {u v w : E} (h : Tri u v w) (z : E) :
    z = (⟪u, z⟫_ℝ / ⟪u, u⟫_ℝ) • u + (⟪v, z⟫_ℝ / ⟪v, v⟫_ℝ) • v + (⟪w, z⟫_ℝ / ⟪w, w⟫_ℝ) • w := by
  have a := ip_pos h.u0; have b := ip_pos h.v0; have c := ip_pos h.w0
  have li : LinearIndependent ℝ ![u, v, w] := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ) (fun i => ?_) (fun i j hij => ?_)
    · fin_cases i; exacts [h.u0, h.v0, h.w0]
    · fin_cases i <;> fin_cases j
      exacts [(hij rfl).elim, h.uv, h.uw, ip_zero_comm h.uv, (hij rfl).elim, h.vw, ip_zero_comm h.uw, ip_zero_comm h.vw, (hij rfl).elim]
  have sp := li.span_eq_top_of_card_eq_finrank' (by simp)
  have hz : z ∈ Submodule.span ℝ (Set.range ![u, v, w]) := by rw [sp]; trivial
  obtain ⟨c', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hz
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Matrix.cons_val, inner_add_right, inner_smul_right, h.uv, h.uw, h.vw, ip_zero_comm h.uv, ip_zero_comm h.uw, ip_zero_comm h.vw]
  congr 1
  · congr 1 <;> congr 1 <;> field_simp <;> ring
  · congr 1; field_simp; ring

lemma Tri.parseval {u v w : E} (h : Tri u v w) (z z' : E) :
    ⟪z, z'⟫_ℝ = ⟪u, z⟫_ℝ * ⟪u, z'⟫_ℝ / ⟪u, u⟫_ℝ + ⟪v, z⟫_ℝ * ⟪v, z'⟫_ℝ / ⟪v, v⟫_ℝ + ⟪w, z⟫_ℝ * ⟪w, z'⟫_ℝ / ⟪w, w⟫_ℝ := by
  conv_lhs => rw [h.expand z]
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  ring

lemma Tri.rot {u v w : E} (h : Tri u v w) : Tri v w u := ⟨h.v0, h.w0, h.u0, h.vw, ip_zero_comm h.uv, ip_zero_comm h.uw⟩
lemma Tri.swap {u v w : E} (h : Tri u v w) : Tri u w v := ⟨h.u0, h.w0, h.v0, h.uw, h.uv, ip_zero_comm h.vw⟩

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {S : Set V} {a : V}

lemma par_eq (hx : IsRays x) {v w : V} {r : ℝ} (h : x w = r • x v) : w = v := by
  by_contra hne
  exact hx.not_parallel v w (Ne.symm hne) r h

/-- A ray at a right angle to two rays of a base is the third. -/
lemma Tri.third (hx : IsRays x) {u v w z : V} (h : Tri (x u) (x v) (x w)) (h1 : ⟪x u, x z⟫_ℝ = 0) (h2 : ⟪x v, x z⟫_ℝ = 0) : z = w := by
  refine par_eq hx (r := ⟪x w, x z⟫_ℝ / ⟪x w, x w⟫_ℝ) ?_
  have := h.expand (x z)
  rw [h1, h2] at this
  simpa using this

/-! ### Listed bases -/

lemma mem_three {b : Finset V} (h : b.card = 3) {u v w : V} (hu : u ∈ b) (hv : v ∈ b) (hw : w ∈ b) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    {z : V} (hz : z ∈ b) : z = u ∨ z = v ∨ z = w := by
  classical
  have : ({u, v, w} : Finset V) = b := Finset.eq_of_subset_of_card_le (by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
    (by rw [h, Finset.card_eq_three.2 ⟨u, v, w, uv, uw, vw, rfl⟩])
  rw [← this] at hz
  simpa using hz

lemma exists_third {b : Finset V} (h : b.card = 3) {u v : V} (hu : u ∈ b) (hv : v ∈ b) (uv : u ≠ v) : ∃ w ∈ b, u ≠ w ∧ v ≠ w := by
  classical
  by_contra hn
  push Not at hn
  have : b ⊆ {u, v} := fun w hw => by
    by_contra hh
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
    exact hh.2 (hn w hw (Ne.symm hh.1)).symm
  have := Finset.card_le_card this
  have := Finset.card_le_two (a := u) (b := v)
  omega

lemma tri_of (hT : Realizes x T) {b : Finset V} (hb : b ∈ T) {u v w : V} (hu : u ∈ b) (hv : v ∈ b) (hw : w ∈ b) (uv : u ≠ v) (uw : u ≠ w)
    (vw : v ≠ w) : Tri (x u) (x v) (x w) :=
  have h := hT b hb
  ⟨h.2.1 u hu, h.2.1 v hv, h.2.1 w hw, h.2.2 u hu v hv uv, h.2.2 u hu w hw uw, h.2.2 v hv w hw vw⟩

/-- Two listed bases with two common rays are equal. -/
lemma base_eq (hx : IsRays x) (hT : Realizes x T) {b b' : Finset V} (hb : b ∈ T) (hb' : b' ∈ T) {u v : V} (uv : u ≠ v)
    (hu : u ∈ b) (hv : v ∈ b) (hu' : u ∈ b') (hv' : v ∈ b') : b = b' := by
  obtain ⟨w, hw, uw, vw⟩ := exists_third (hT b hb).1 hu hv uv
  obtain ⟨w', hw', uw', vw'⟩ := exists_third (hT b' hb').1 hu' hv' uv
  have h := tri_of hT hb hu hv hw uv uw vw
  have h' := tri_of hT hb' hu' hv' hw' uv uw' vw'
  have e : w' = w := h.third hx h'.uw h'.vw
  subst e
  ext z
  constructor <;> intro hz
  · rcases mem_three (hT b hb).1 hu hv hw uv uw vw hz with rfl | rfl | rfl <;> assumption
  · rcases mem_three (hT b' hb').1 hu' hv' hw' uv uw' vw' hz with rfl | rfl | rfl <;> assumption

/-- An independent set has at most one member in a base. -/
lemma Indep.unique (hS : Indep x S) (hT : Realizes x T) {b : Finset V} (hb : b ∈ T) {u v : V} (hu : u ∈ b) (hv : v ∈ b) (su : u ∈ S)
    (sv : v ∈ S) : u = v := by
  by_contra h
  exact hS u su v sv h ((hT b hb).2.2 u hu v hv h)

/-! ### Steps -/

section Step
variable {b : Finset V} {y P Q : V}

lemma IsStep.symm (h : IsStep x T S a b y P Q) : IsStep x T S a b y Q P :=
  ⟨h.listed, h.avoids, h.mem_y, h.mem_Q, h.mem_P, h.yQ, h.yP, h.PQ.symm, h.blocker⟩

lemma IsStep.tri (h : IsStep x T S a b y P Q) (hT : Realizes x T) : Tri (x y) (x P) (x Q) :=
  tri_of hT h.listed h.mem_y h.mem_P h.mem_Q h.yP h.yQ h.PQ

/-- The options are not at a right angle to `a`. -/
lemma IsStep.ne_P (h : IsStep x T S a b y P Q) (hx : IsRays x) (hT : Realizes x T) : ⟪x a, x P⟫_ℝ ≠ 0 := fun h0 =>
  h.avoids (by
    rw [(h.tri hT).third hx (ip_zero_comm h.blocker.2) (ip_zero_comm h0)]; exact h.mem_Q)

lemma IsStep.ne_Q (h : IsStep x T S a b y P Q) (hx : IsRays x) (hT : Realizes x T) : ⟪x a, x Q⟫_ℝ ≠ 0 := h.symm.ne_P hx hT

/-- `y` is the only ray at a right angle to `a` and `P`. -/
lemma IsStep.unique (h : IsStep x T S a b y P Q) (hx : IsRays x) (hT : Realizes x T) {z : V} (h1 : ⟪x a, x z⟫_ℝ = 0)
    (h2 : ⟪x P, x z⟫_ℝ = 0) : z = y := by
  have t := h.tri hT
  have e := t.parseval (x a) (x z)
  rw [h1, h2, ip_zero_comm h.blocker.2] at e
  have q := h.ne_Q hx hT
  have hq := ip_pos t.w0
  have : ⟪x Q, x z⟫_ℝ = 0 := by
    have : ⟪x Q, x a⟫_ℝ * ⟪x Q, x z⟫_ℝ / ⟪x Q, x Q⟫_ℝ = 0 := by
      simp only [zero_mul, mul_zero, zero_div, zero_add] at e; exact e.symm
    rw [div_eq_zero_iff, mul_eq_zero] at this
    rcases this with (h | h) | h
    · exact absurd (ip_zero_comm h) q
    · exact h
    · exact absurd h hq.ne'
  exact t.rot.third hx h2 this

/-- A step uses a base that is missed by `a` and the kept rays. -/
lemma IsStep.missed (h : IsStep x T S a b y P Q) (hT : Realizes x T) (hS : Indep x S) : ∀ v ∈ b, v ≠ a ∧ v ∉ kept x S a := by
  intro v hv
  refine ⟨fun e => h.avoids (e ▸ hv), fun hk => ?_⟩
  have := hS.unique hT h.listed hv h.mem_y hk.1 h.blocker.1
  subst this
  exact hk.2 h.blocker.2

/-- Every listed base that is missed by `a` and the kept rays is a step, if `a` is in every base missed by `S`. -/
lemma exists_step (hT : Realizes x T) (ha : ∀ t ∈ T, (∀ v ∈ t, v ∉ S) → a ∈ t) (hb : b ∈ T)
    (h : ∀ v ∈ b, v ≠ a ∧ v ∉ kept x S a) : ∃ y P Q, IsStep x T S a b y P Q := by
  have hab : a ∉ b := fun h' => (h a h').1 rfl
  obtain ⟨y, hy, yS⟩ : ∃ y ∈ b, y ∈ S := by
    by_contra hn; push Not at hn; exact hab (ha b hb hn)
  have hya : ⟪x a, x y⟫_ℝ = 0 := by
    by_contra hn; exact (h y hy).2 ⟨yS, hn⟩
  obtain ⟨P, hP, yP⟩ : ∃ P ∈ b, P ≠ y := b.exists_mem_ne (by rw [(hT b hb).1]; norm_num) y
  obtain ⟨Q, hQ, yQ, PQ⟩ := exists_third (hT b hb).1 hy hP yP.symm
  exact ⟨y, P, Q, hb, hab, hy, hP, hQ, yP.symm, yQ, PQ, yS, hya⟩

/-- The blockers of two steps with a common ray that is not selected coincide, and so do the bases. -/
lemma IsStep.same (h : IsStep x T S a b y P Q) (hx : IsRays x) (hT : Realizes x T) {b' : Finset V} {y' P' Q' : V}
    (h' : IsStep x T S a b' y' P' Q') (e : P = P' ∨ P = Q') : b = b' ∧ y = y' := by
  wlog h1 : P = P' generalizing P' Q'
  · exact this h'.symm e.symm (e.resolve_left h1)
  subst h1
  have : y' = y := h.unique hx hT h'.blocker.2 (ip_zero_comm (h'.tri hT).uv)
  subst this
  exact ⟨base_eq hx hT h.listed h'.listed h.yP h.mem_y h.mem_P h'.mem_y h'.mem_P, rfl⟩

lemma IsStep.other (h : IsStep x T S a b y P Q) (hT : Realizes x T) {y' P' Q' : V} (h' : IsStep x T S a b y' P' Q') (hS : Indep x S) :
    y' = y ∧ ((P' = P ∧ Q' = Q) ∨ (P' = Q ∧ Q' = P)) := by
  have e := hS.unique hT h.listed h'.mem_y h.mem_y h'.blocker.1 h.blocker.1
  subst e
  have c := (hT b h.listed).1
  refine ⟨rfl, ?_⟩
  have k1 := mem_three c h.mem_y h.mem_P h.mem_Q h.yP h.yQ h.PQ h'.mem_P
  have k2 := mem_three c h.mem_y h.mem_P h.mem_Q h.yP h.yQ h.PQ h'.mem_Q
  rcases k1 with e | e | e
  · exact absurd e.symm h'.yP
  · rcases k2 with e' | e' | e'
    · exact absurd e'.symm h'.yQ
    · exact absurd (e.trans e'.symm) h'.PQ
    · exact Or.inl ⟨e, e'⟩
  · rcases k2 with e' | e' | e'
    · exact absurd e'.symm h'.yQ
    · exact Or.inr ⟨e, e'⟩
    · exact absurd (e.trans e'.symm) h'.PQ

end Step

end RepairPaths
