import ForcedProjections.Third

/-! # Projections and completions of forced ones (057zzu, sections 1 and 2) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles

namespace ForcedProjections

variable {V : Type} [Fintype V] {x : V → E} {S : Set V}

/-! ### Labelled families: rays may have several labels -/

/-- Forced ones of a family `y` with at least four labels fewer than a smallest system: no three block one base. -/
theorem family_no_fit (hx : IsSmallestKS x) {W : Type} [Fintype W] {y : W → E} (y0 : ∀ w, y w ≠ 0) (hW : Fintype.card W + 4 ≤ Fintype.card V)
    {P Q R : W} (hP : ForcedOneIn y Set.univ P) (hQ : ForcedOneIn y Set.univ Q) (hR : ForcedOneIn y Set.univ R) :
    ¬Fits (y P) (y Q) (y R) := by
  classical
  rintro ⟨a, b, c, ⟨a0, b0, c0, ab, ac, bc⟩, h1, h2, h3⟩
  have N : NoCol (adj y Set.univ ![a, b, c]) := noCol_adj y0 fun d hd e _ hde =>
    ⟨0, 1, 2, by decide, by decide, by decide, ab, ac, bc, fun h => hde _ (hP.2 d hd) _ h (by rw [real_inner_comm]; exact h1),
      fun h => hde _ (hQ.2 d hd) _ h (by rw [real_inner_comm]; exact h2), fun h => hde _ (hR.2 d hd) _ h (by rw [real_inner_comm]; exact h3)⟩
  obtain ⟨m, hm, h, -⟩ := hasKS_of_noCol (by rintro (v | i); exacts [y0 _, by fin_cases i <;> assumption]) N
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_setUniv] at hm
  exact hx.least m (by omega) h

/-- The two restrictions on three rays that do not block one base. -/
theorem restrictions {P Q R : E} (hP : P ≠ 0) (hQ : Q ≠ 0) (hR : R ≠ 0) (h : ¬Fits P Q R) :
    0 < ⟪P, Q⟫_ℝ * ⟪P, R⟫_ℝ * ⟪Q, R⟫_ℝ ∧
    1 < |⟪nz P, nz Q⟫_ℝ| ^ 2 + |⟪nz P, nz R⟫_ℝ| ^ 2 + |⟪nz Q, nz R⟫_ℝ| ^ 2 + 2 * (|⟪nz P, nz Q⟫_ℝ| * |⟪nz P, nz R⟫_ℝ| * |⟪nz Q, nz R⟫_ℝ|) ∧
    Real.arccos |⟪nz P, nz Q⟫_ℝ| + Real.arccos |⟪nz P, nz R⟫_ℝ| + Real.arccos |⟪nz Q, nz R⟫_ℝ| < Real.pi := by
  have F : ¬Fits (nz P) (nz Q) (nz R) := fun h' => h (fits_nz h' hP hQ hR)
  have T := single_base_test _ _ _ (norm_nz hP) (norm_nz hQ) (norm_nz hR)
  refine ⟨?_, not_le.1 fun h' => F (T.1.2 h'), not_le.1 fun h' => F (T.2.2 h')⟩
  have h3 : ¬_ := fun h => F (baseFitsAlways _ _ _ (norm_nz hP) (norm_nz hQ) (norm_nz hR) h)
  rw [not_le, inner_nz, inner_nz, inner_nz] at h3
  have a := norm_pos_iff.2 hP; have b := norm_pos_iff.2 hQ; have c := norm_pos_iff.2 hR
  exact pos_of_mul_pos_right (a := (‖P‖⁻¹ * ‖Q‖⁻¹ * ‖R‖⁻¹) ^ 2) (h3.trans_eq (by ring)) (by positivity)

/-- Finitely many rays, no three of which block one base: one open cap of radius 45 degrees. -/
theorem cap_of_no_fit {ι : Type*} [Finite ι] {v : ι → E} (v0 : ∀ i, v i ≠ 0) (h : ∀ i j k, ¬Fits (v i) (v j) (v k)) :
    ∃ e : E, ‖e‖ = 1 ∧ ∀ i, Real.cos (Real.pi / 4) * ‖v i‖ < |⟪v i, e⟫_ℝ| := by
  rcases isEmpty_or_nonempty ι with he | ⟨⟨i₀⟩⟩
  · obtain ⟨b, hb, -⟩ := exists_perp (0 : E)
    exact ⟨nz b, norm_nz hb, fun i => he.elim i⟩
  have T := fun i j k => restrictions (v0 i) (v0 j) (v0 k) (h i j k)
  have sg : ∀ i, ∃ e : ℝ, |e| = 1 ∧ e * ⟪v i₀, v i⟫_ℝ = |⟪v i₀, v i⟫_ℝ| := fun i => sign_of
  choose e e1 e2 using sg
  let p : ι → E := fun i => e i • nz (v i)
  have pi : ∀ i j, ⟪p i, p j⟫_ℝ = e i * e j * ⟪nz (v i), nz (v j)⟫_ℝ := fun i j => by
    simp only [p, real_inner_smul_left, real_inner_smul_right]; ring
  have pos : ∀ i j, 0 < ⟪p i, p j⟫_ℝ := fun i j => by
    have t := (T i₀ i j).1
    have a := norm_pos_iff.2 (v0 i); have b := norm_pos_iff.2 (v0 j)
    rw [pi, inner_nz]
    have nv : ⟪v i₀, v i⟫_ℝ ≠ 0 := by intro h; rw [h] at t; simp at t
    have nw : ⟪v i₀, v j⟫_ℝ ≠ 0 := by intro h; rw [h] at t; simp at t
    have h3 := mul_pos (mul_pos (abs_pos.2 nv) (abs_pos.2 nw)) t
    rw [← e2, ← e2] at h3
    have h4 : 0 < e i * e j * ⟪v i, v j⟫_ℝ :=
      pos_of_mul_pos_left (b := (⟪v i₀, v i⟫_ℝ * ⟪v i₀, v j⟫_ℝ) ^ 2) (h3.trans_eq (by ring)) (by positivity)
    exact (mul_pos (mul_pos (inv_pos.2 a) (inv_pos.2 b)) h4).trans_eq (by ring)
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨c, hc, H⟩ := cap_of_triples (p := p) (fun i => by
    simp only [p]; rw [norm_smul, Real.norm_eq_abs, e1, norm_nz (v0 _), one_mul]) pos (fun i j k _ _ _ => by
      have t := (T i j k).2.1
      have ab : ∀ i j, |⟪nz (v i), nz (v j)⟫_ℝ| = ⟪p i, p j⟫_ℝ := fun i j => by
        rw [← abs_of_pos (pos i j), pi, abs_mul, abs_mul, e1, e1, one_mul, one_mul]
      rwa [ab, ab, ab] at t)
  refine ⟨c, hc, fun i => ?_⟩
  have := H i
  have a := norm_pos_iff.2 (v0 i)
  simp only [p, nz, real_inner_smul_left] at this
  rw [Real.cos_pi_div_four]
  have h5 : e i * (‖v i‖⁻¹ * ⟪v i, c⟫_ℝ) ≤ ‖v i‖⁻¹ * |⟪v i, c⟫_ℝ| := by
    refine (le_abs_self _).trans_eq ?_
    rw [abs_mul, e1, one_mul, abs_mul, abs_of_pos (inv_pos.2 a)]
  have h6 := this.trans_le h5
  rwa [inv_mul_eq_div, lt_div_iff₀ a] at h6

/-- A colouring of `S` with new vectors gives a colouring of `S`. -/
theorem restrict {W : Type} {z : W → E} {c : Set (S ⊕ W)} (hc : BowTies.IsColouring (adj x S z) Set.univ c) :
    BowTies.IsColouring x S {v | ∃ hv : v ∈ S, Sum.inl ⟨v, hv⟩ ∈ c} := by
  refine ⟨fun v ⟨hv, _⟩ => hv, ?_, fun T hT hS => ?_⟩
  · rintro v ⟨hv, hv'⟩ w ⟨hw, hw'⟩ hvw
    exact hc.not_orth _ hv' _ hw' (fun e => hvw (by simpa using e))
  · obtain ⟨i, hi⟩ := hc.meets (fun i => Sum.inl ⟨T i, hS i⟩) (fun i j hij => hT i j hij) (fun _ => trivial)
    exact ⟨i, hS i, hi⟩

/-- The old forced ones stay forced. -/
theorem forced_adj {W : Type} {z : W → E} {v : V} (h : ForcedOneIn x S v) : ForcedOneIn (adj x S z) Set.univ (Sum.inl ⟨v, h.1⟩) :=
  ⟨trivial, fun c hc => by obtain ⟨_, H⟩ := h.2 _ (restrict hc); exact H⟩

theorem zero_adj {W : Type} {z : W → E} {v : V} (h : ForcedZeroIn x S v) {c : Set (S ⊕ W)}
    (hc : BowTies.IsColouring (adj x S z) Set.univ c) : (Sum.inl ⟨v, h.1⟩ : S ⊕ W) ∉ c := fun H => h.2 _ (restrict hc) ⟨h.1, H⟩

/-- In a triple of labels at right angles the third is 1 if the first two are 0. -/
theorem third_one {W : Type} {y : W → E} {c : Set W} (hc : BowTies.IsColouring y Set.univ c) {a b d : W} (h1 : ⟪y a, y b⟫_ℝ = 0)
    (h2 : ⟪y a, y d⟫_ℝ = 0) (h3 : ⟪y b, y d⟫_ℝ = 0) (ha : a ∉ c) (hb : b ∉ c) : d ∈ c := by
  obtain ⟨i, hi⟩ := hc.meets ![a, b, d] (fun i j hij => by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h1 | exact h2 | exact h3 | exact sw h1 | exact sw h2 | exact sw h3)
    (fun _ => trivial)
  fin_cases i
  exacts [absurd hi ha, absurd hi hb, hi]

/-- `F` with new forced ones: no three block a base. -/
theorem extended_no_fit (hx : IsSmallestKS x) (hS : Nat.card S + 6 ≤ Fintype.card V) {z : Fin 2 → E} (z0 : ∀ i, z i ≠ 0) {A : Set (Fin 2)}
    (hz : ∀ i ∈ A, ForcedOneIn (adj x S z) Set.univ (Sum.inr i)) :
    ∀ a b c : {v // ForcedOneIn x S v} ⊕ A,
      ¬Fits (Sum.elim (fun v => x v.1) (fun i => z i.1) a) (Sum.elim (fun v => x v.1) (fun i => z i.1) b)
        (Sum.elim (fun v => x v.1) (fun i => z i.1) c) := by
  classical
  let φ : {v // ForcedOneIn x S v} ⊕ A → S ⊕ Fin 2 := Sum.elim (fun v => Sum.inl ⟨v.1, v.2.1⟩) (fun i => Sum.inr i.1)
  have hφ : ∀ a, ForcedOneIn (adj x S z) Set.univ (φ a) := by
    rintro (v | i)
    exacts [forced_adj v.2, hz i.1 i.2]
  have e : ∀ a, Sum.elim (fun v : {v // ForcedOneIn x S v} => x v.1) (fun i : A => z i.1) a = adj x S z (φ a) := by
    rintro (v | i) <;> rfl
  intro a b c
  rw [e, e, e]
  exact family_no_fit hx (by rintro (v | i); exacts [hx.ks.ne_zero _, z0 i])
    (by rw [Fintype.card_sum, Fintype.card_fin, ← Nat.card_eq_fintype_card]; omega) (hφ a) (hφ b) (hφ c)

/-! ### Section 1 -/

theorem proj_orth {h : E} (h0 : h ≠ 0) (q : E) : ⟪h, proj q h⟫_ℝ = 0 := by
  rw [proj, inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ (inner_self_ne_zero.2 h0), real_inner_comm, sub_self]

theorem inner_proj (a q h : E) : ⟪a, proj q h⟫_ℝ = ⟪a, q⟫_ℝ - ⟪q, h⟫_ℝ / ⟪h, h⟫_ℝ * ⟪a, h⟫_ℝ := by
  rw [proj, inner_sub_right, real_inner_smul_right]

theorem ne_of_forced (hx : IsSmallestKS x) (hS : Nat.card S + 6 ≤ Fintype.card V) {q h : V} (hq : ForcedOneIn x S q)
    (hh : ForcedZeroIn x S h) : h ≠ q := by
  rintro rfl
  obtain ⟨c, hc⟩ := exists_colouring hx (S := S) (fun e => by
    rw [e, Nat.card_eq_fintype_card, Fintype.card_setUniv] at hS; omega)
  exact hh.2 c hc (hq.2 c hc)

/-- **No three rays of `F` and the projection block one base** (`F`: all forced ones of `S`; `q` in `F`, `h` a forced zero; at least six rays of
the smallest system outside `S`).  `none` stands for the projection. -/
theorem projection_no_fit (hx : IsSmallestKS x) (hS : Nat.card S + 6 ≤ Fintype.card V) {q h : V} (hq : ForcedOneIn x S q)
    (hh : ForcedZeroIn x S h) : proj (x q) (x h) ≠ 0 ∧ ∀ a b c : Option {v // ForcedOneIn x S v},
      ¬Fits (a.elim (proj (x q) (x h)) fun v => x v.1) (b.elim (proj (x q) (x h)) fun v => x v.1) (c.elim (proj (x q) (x h)) fun v => x v.1) := by
  have h0 := hx.ks.ne_zero h
  have d : Different (x h) (x q) := hx.ks.not_parallel _ _ (ne_of_forced hx hS hq hh)
  have p0 : proj (x q) (x h) ≠ 0 := fun e => d _ (sub_eq_zero.1 e)
  refine ⟨p0, ?_⟩
  let z : Fin 2 → E := ![cr (x h) (x q), proj (x q) (x h)]
  have F := extended_no_fit hx hS (z := z) (A := {1}) (fun i => by fin_cases i; exacts [cr_ne h0 d, p0]) (by
    rintro i rfl
    refine ⟨trivial, fun c hc => ?_⟩
    have n1 : (Sum.inr 0 : S ⊕ Fin 2) ∉ c := fun H =>
      hc.not_orth _ (forced_adj (z := z) hq |>.2 c hc) _ H (by simp) (inner_cr_right (x h) (x q))
    refine third_one hc (a := Sum.inl ⟨h, hh.1⟩) (b := Sum.inr 0) (d := Sum.inr 1) (inner_cr_left (x h) (x q)) (proj_orth h0 _) ?_ (zero_adj hh hc) n1
    show ⟪cr (x h) (x q), proj (x q) (x h)⟫_ℝ = 0
    rw [inner_proj, cr_r, cr_l]; ring)
  intro a b c
  have e : ∀ a : Option {v // ForcedOneIn x S v}, ∃ a' : {v // ForcedOneIn x S v} ⊕ ({1} : Set (Fin 2)),
      (a.elim (proj (x q) (x h)) fun v => x v.1) = Sum.elim (fun v => x v.1) (fun i => z i.1) a' := by
    rintro (_ | v)
    exacts [⟨Sum.inr ⟨1, rfl⟩, rfl⟩, ⟨Sum.inl v, rfl⟩]
  obtain ⟨a', ea⟩ := e a; obtain ⟨b', eb⟩ := e b; obtain ⟨c', ec⟩ := e c
  rw [ea, eb, ec]; exact F a' b' c'

/-- **The projection of a forced one still fits in the cap**: `F` and `q - (q·h) h` lie in one open cap of radius 45 degrees. -/
theorem projection_cap (hx : IsSmallestKS x) (hS : Nat.card S + 6 ≤ Fintype.card V) {q h : V} (hq : ForcedOneIn x S q)
    (hh : ForcedZeroIn x S h) : ∃ e : E, ‖e‖ = 1 ∧ (∀ v, ForcedOneIn x S v → Real.cos (Real.pi / 4) * ‖x v‖ < |⟪x v, e⟫_ℝ|) ∧
      Real.cos (Real.pi / 4) * ‖proj (x q) (x h)‖ < |⟪proj (x q) (x h), e⟫_ℝ| := by
  obtain ⟨p0, F⟩ := projection_no_fit hx hS hq hh
  obtain ⟨e, he, H⟩ := cap_of_no_fit (by rintro (_ | v); exacts [p0, hx.ks.ne_zero _]) F
  exact ⟨e, he, fun v hv => H (some ⟨v, hv⟩), H none⟩

/-- **Perimeter**: any two forced ones and the projection have acute angles that add up to less than 180 degrees, and a positive product of the
three inner products. -/
theorem projection_triple (hx : IsSmallestKS x) (hS : Nat.card S + 6 ≤ Fintype.card V) {p p' q h : V} (hp : ForcedOneIn x S p)
    (hp' : ForcedOneIn x S p') (hq : ForcedOneIn x S q) (hh : ForcedZeroIn x S h) :
    0 < ⟪x p, x p'⟫_ℝ * ⟪x p, proj (x q) (x h)⟫_ℝ * ⟪x p', proj (x q) (x h)⟫_ℝ ∧
    Real.arccos |⟪nz (x p), nz (x p')⟫_ℝ| + Real.arccos |⟪nz (x p), nz (proj (x q) (x h))⟫_ℝ|
      + Real.arccos |⟪nz (x p'), nz (proj (x q) (x h))⟫_ℝ| < Real.pi := by
  obtain ⟨p0, F⟩ := projection_no_fit hx hS hq hh
  have R := restrictions (hx.ks.ne_zero p) (hx.ks.ne_zero p') p0 (F (some ⟨p, hp⟩) (some ⟨p', hp'⟩) none)
  exact ⟨R.1, R.2.2⟩

theorem inner_self_proj_pos (hx : IsSmallestKS x) (hS : Nat.card S + 6 ≤ Fintype.card V) {q h : V} (hq : ForcedOneIn x S q)
    (hh : ForcedZeroIn x S h) : 0 < ⟪x q, proj (x q) (x h)⟫_ℝ := by
  have h0 := hx.ks.ne_zero h
  have p0 := (projection_no_fit hx hS hq hh).1
  have e : ⟪x q, proj (x q) (x h)⟫_ℝ = ⟪proj (x q) (x h), proj (x q) (x h)⟫_ℝ := by
    conv_rhs => rw [show ⟪proj (x q) (x h), proj (x q) (x h)⟫_ℝ = ⟪x q - (⟪x q, x h⟫_ℝ / ⟪x h, x h⟫_ℝ) • x h, proj (x q) (x h)⟫_ℝ from rfl]
    rw [inner_sub_left, real_inner_smul_left, proj_orth h0]; ring
  rw [e]; exact real_inner_self_pos.2 p0

/-- `p · q > (p · h)(q · h)` for unit vectors, for two forced ones oriented with `p · q > 0` and every forced zero `h`. -/
theorem projection_inequality (hx : IsSmallestKS x) (hS : Nat.card S + 6 ≤ Fintype.card V) {p q h : V} (hp : ForcedOneIn x S p)
    (hq : ForcedOneIn x S q) (hh : ForcedZeroIn x S h) (pq : 0 < ⟪x p, x q⟫_ℝ) :
    ⟪x p, x h⟫_ℝ * ⟪x q, x h⟫_ℝ < ⟪x p, x q⟫_ℝ * ⟪x h, x h⟫_ℝ := by
  have hp0 : 0 < ⟪x h, x h⟫_ℝ := real_inner_self_pos.2 (hx.ks.ne_zero h)
  have T := (projection_triple hx hS hp hq hq hh).1
  have k := pos_of_mul_pos_right (pos_of_mul_pos_left T (inner_self_proj_pos hx hS hq hh).le) pq.le
  rw [inner_proj] at k
  have := mul_pos k hp0
  have e : (⟪x p, x q⟫_ℝ - ⟪x q, x h⟫_ℝ / ⟪x h, x h⟫_ℝ * ⟪x p, x h⟫_ℝ) * ⟪x h, x h⟫_ℝ =
      ⟪x p, x q⟫_ℝ * ⟪x h, x h⟫_ℝ - ⟪x p, x h⟫_ℝ * ⟪x q, x h⟫_ℝ := by field_simp
  linarith

/-- **Two completions**: `h ⟂ k` and `h' ⟂ k'` forced zeros.  All forced ones and the two completions `h × k`, `h' × k'` lie in one open cap of
radius 45 degrees, and no three of them block one base. -/
theorem completion_cap (hx : IsSmallestKS x) (hS : Nat.card S + 6 ≤ Fintype.card V) {h k h' k' : V} (hh : ForcedZeroIn x S h)
    (hk : ForcedZeroIn x S k) (hh' : ForcedZeroIn x S h') (hk' : ForcedZeroIn x S k') (o : ⟪x h, x k⟫_ℝ = 0) (o' : ⟪x h', x k'⟫_ℝ = 0) :
    (∃ e : E, ‖e‖ = 1 ∧ (∀ v, ForcedOneIn x S v → Real.cos (Real.pi / 4) * ‖x v‖ < |⟪x v, e⟫_ℝ|) ∧
      Real.cos (Real.pi / 4) * ‖cr (x h) (x k)‖ < |⟪cr (x h) (x k), e⟫_ℝ| ∧
      Real.cos (Real.pi / 4) * ‖cr (x h') (x k')‖ < |⟪cr (x h') (x k'), e⟫_ℝ|) ∧
    ∀ a b c : {v // ForcedOneIn x S v} ⊕ Fin 2, ¬Fits (Sum.elim (fun v => x v.1) ![cr (x h) (x k), cr (x h') (x k')] a)
      (Sum.elim (fun v => x v.1) ![cr (x h) (x k), cr (x h') (x k')] b) (Sum.elim (fun v => x v.1) ![cr (x h) (x k), cr (x h') (x k')] c) := by
  have n : ∀ {a b : V}, ⟪x a, x b⟫_ℝ = 0 → cr (x a) (x b) ≠ 0 := fun {a b} o => cr_ne (hx.ks.ne_zero a) fun r e => by
    rw [e, real_inner_smul_right] at o
    have r0 := (mul_eq_zero.1 o).resolve_right (inner_self_ne_zero.2 (hx.ks.ne_zero a))
    exact hx.ks.ne_zero b (by rw [e, r0, zero_smul])
  let z : Fin 2 → E := ![cr (x h) (x k), cr (x h') (x k')]
  have z0 : ∀ i, z i ≠ 0 := fun i => by fin_cases i; exacts [n o, n o']
  have F := extended_no_fit hx hS (z := z) (A := Set.univ) z0 (by
    intro i _
    refine ⟨trivial, fun c hc => ?_⟩
    fin_cases i
    · exact third_one hc (a := Sum.inl ⟨h, hh.1⟩) (b := Sum.inl ⟨k, hk.1⟩) o (inner_cr_left (x h) (x k)) (inner_cr_right (x h) (x k))
        (zero_adj hh hc) (zero_adj hk hc)
    · exact third_one hc (a := Sum.inl ⟨h', hh'.1⟩) (b := Sum.inl ⟨k', hk'.1⟩) o' (inner_cr_left (x h') (x k')) (inner_cr_right (x h') (x k'))
        (zero_adj hh' hc) (zero_adj hk' hc))
  have F' : ∀ a b c : {v // ForcedOneIn x S v} ⊕ Fin 2, ¬Fits (Sum.elim (fun v => x v.1) z a) (Sum.elim (fun v => x v.1) z b)
      (Sum.elim (fun v => x v.1) z c) := by
    have e : ∀ a : {v // ForcedOneIn x S v} ⊕ Fin 2, ∃ a' : {v // ForcedOneIn x S v} ⊕ (Set.univ : Set (Fin 2)),
        Sum.elim (fun v => x v.1) z a = Sum.elim (fun v => x v.1) (fun i => z i.1) a' := by
      rintro (v | i)
      exacts [⟨Sum.inl v, rfl⟩, ⟨Sum.inr ⟨i, trivial⟩, rfl⟩]
    intro a b c
    obtain ⟨a', ea⟩ := e a; obtain ⟨b', eb⟩ := e b; obtain ⟨c', ec⟩ := e c
    rw [ea, eb, ec]; exact F a' b' c'
  obtain ⟨e, he, H⟩ := cap_of_no_fit (v := Sum.elim (fun v : {v // ForcedOneIn x S v} => x v.1) z)
    (by rintro (v | i); exacts [hx.ks.ne_zero _, z0 i]) F'
  exact ⟨⟨e, he, fun v hv => H (Sum.inl ⟨v, hv⟩), H (Sum.inr 0), H (Sum.inr 1)⟩, F'⟩

/-! ### Section 2: the phase restriction -/

/-- A ray of `S` at a right angle to a forced one is a forced zero. -/
theorem zero_of_perp (hx : IsSmallestKS x) {p h : V} (hp : ForcedOneIn x S p) (hh : h ∈ S) (o : ⟪x p, x h⟫_ℝ = 0) : ForcedZeroIn x S h :=
  ⟨hh, fun c hc H => hc.not_orth p (hp.2 c hc) h H (by
    rintro rfl; exact hx.ks.ne_zero _ (inner_self_eq_zero.1 o)) o⟩

/-- **The phase restriction**, for each ray `h` of `S` at a right angle to `p`: with `a = p · q` and `Y = 1 - (q · h)²`,
`Y² - (1 - 3a²) Y + a² > 0`.  Unit vectors.  (`a ≤ 1/3` is not needed.) -/
theorem phase (hx : IsSmallestKS x) (hS : Nat.card S + 6 ≤ Fintype.card V) {p q h : V} (hp : ForcedOneIn x S p) (hq : ForcedOneIn x S q)
    (hh : h ∈ S) (o : ⟪x p, x h⟫_ℝ = 0) (np : ‖x p‖ = 1) (nq : ‖x q‖ = 1) (nh : ‖x h‖ = 1) :
    0 < (1 - ⟪x q, x h⟫_ℝ ^ 2) ^ 2 - (1 - 3 * ⟪x p, x q⟫_ℝ ^ 2) * (1 - ⟪x q, x h⟫_ℝ ^ 2) + ⟪x p, x q⟫_ℝ ^ 2 := by
  have hz := zero_of_perp hx hp hh o
  obtain ⟨X0, F⟩ := projection_no_fit hx hS hq hz
  have e1 : ⟪x p, proj (x q) (x h)⟫_ℝ = ⟪x p, x q⟫_ℝ := by rw [inner_proj, o]; ring
  have e2 : ⟪x q, proj (x q) (x h)⟫_ℝ = 1 - ⟪x q, x h⟫_ℝ ^ 2 := by rw [inner_proj, inner_self_one nq, inner_self_one nh]; ring
  have e3 : ‖proj (x q) (x h)‖ ^ 2 = 1 - ⟪x q, x h⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_proj, sw (proj_orth (hx.ks.ne_zero h) (x q)), real_inner_comm (x q) (proj (x q) (x h)), e2]; ring
  have G := F (some ⟨p, hp⟩) (some ⟨q, hq⟩) none
  have G' : ¬Fits (x p) (x q) (nz (proj (x q) (x h))) := fun h' => G (fits_nz (by
    show Fits (nz (x p)) (nz (x q)) _
    rwa [nz_unit np, nz_unit nq]) (hx.ks.ne_zero p) (hx.ks.ne_zero q) X0)
  rw [baseFits _ _ _ np nq (norm_nz X0), not_le] at G'
  have N := norm_pos_iff.2 X0
  have nr : ∀ a : E, ⟪a, nz (proj (x q) (x h))⟫_ℝ = ⟪a, proj (x q) (x h)⟫_ℝ / ‖proj (x q) (x h)‖ := fun a => by
    rw [nz, real_inner_smul_right, inv_mul_eq_div]
  rw [nr, nr, e1, e2] at G'
  have k := mul_lt_mul_of_pos_right G' (show 0 < ‖proj (x q) (x h)‖ ^ 2 by positivity)
  have e4 : (⟪x p, x q⟫_ℝ ^ 2 + (⟪x p, x q⟫_ℝ / ‖proj (x q) (x h)‖) ^ 2 + ((1 - ⟪x q, x h⟫_ℝ ^ 2) / ‖proj (x q) (x h)‖) ^ 2
      + 2 * (⟪x p, x q⟫_ℝ * (⟪x p, x q⟫_ℝ / ‖proj (x q) (x h)‖) * ((1 - ⟪x q, x h⟫_ℝ ^ 2) / ‖proj (x q) (x h)‖))) * ‖proj (x q) (x h)‖ ^ 2 =
      ⟪x p, x q⟫_ℝ ^ 2 * ‖proj (x q) (x h)‖ ^ 2 + ⟪x p, x q⟫_ℝ ^ 2 + (1 - ⟪x q, x h⟫_ℝ ^ 2) ^ 2
        + 2 * ⟪x p, x q⟫_ℝ ^ 2 * (1 - ⟪x q, x h⟫_ℝ ^ 2) := by
    field_simp
  rw [e4, e3] at k
  linarith

/-- **The phase restriction at a base** `p, h, k` of `S`: with `b = min((q·h)², (q·k)²)` and `Y = a² + b`. -/
theorem phase_base (hx : IsSmallestKS x) (hS : Nat.card S + 6 ≤ Fintype.card V) {p q h k : V} (hp : ForcedOneIn x S p) (hq : ForcedOneIn x S q)
    (hh : h ∈ S) (hk : k ∈ S) (o : ⟪x p, x h⟫_ℝ = 0) (o' : ⟪x p, x k⟫_ℝ = 0) (o'' : ⟪x h, x k⟫_ℝ = 0) (np : ‖x p‖ = 1) (nq : ‖x q‖ = 1)
    (nh : ‖x h‖ = 1) (nk : ‖x k‖ = 1) : 0 < (⟪x p, x q⟫_ℝ ^ 2 + min (⟪x q, x h⟫_ℝ ^ 2) (⟪x q, x k⟫_ℝ ^ 2)) ^ 2
      - (1 - 3 * ⟪x p, x q⟫_ℝ ^ 2) * (⟪x p, x q⟫_ℝ ^ 2 + min (⟪x q, x h⟫_ℝ ^ 2) (⟪x q, x k⟫_ℝ ^ 2)) + ⟪x p, x q⟫_ℝ ^ 2 := by
  have F : IsFrame (x p) (x h) (x k) := ⟨np, nh, nk, o, o', o''⟩
  have U := unit_sq F nq
  rw [real_inner_comm (x p)] at U
  rcases min_choice (⟪x q, x h⟫_ℝ ^ 2) (⟪x q, x k⟫_ℝ ^ 2) with e | e <;> rw [e]
  · have := phase hx hS hp hq hk o' np nq nk
    rwa [show 1 - ⟪x q, x k⟫_ℝ ^ 2 = ⟪x p, x q⟫_ℝ ^ 2 + ⟪x q, x h⟫_ℝ ^ 2 by linarith] at this
  · have := phase hx hS hp hq hh o np nq nh
    rwa [show 1 - ⟪x q, x h⟫_ℝ ^ 2 = ⟪x p, x q⟫_ℝ ^ 2 + ⟪x q, x k⟫_ℝ ^ 2 by linarith] at this

/-- The numbers of the example in section 2. -/
theorem phase_numbers {a b : ℝ} (a0 : 0 < a) (a1 : a ≤ 3 / 10) (b0 : 0 ≤ b) (b1 : 2 * b ≤ 1 - a ^ 2)
    (h : 0 < (a ^ 2 + b) ^ 2 - (1 - 3 * a ^ 2) * (a ^ 2 + b) + a ^ 2) :
    b < (1 - 5 * a ^ 2 - √((1 - a ^ 2) * (1 - 9 * a ^ 2))) / 2 ∧
    (1 - 5 * a ^ 2 - √((1 - a ^ 2) * (1 - 9 * a ^ 2))) / 2 = 8 * a ^ 4 / (1 - 5 * a ^ 2 + √((1 - a ^ 2) * (1 - 9 * a ^ 2))) ∧
    b < 9 * a ^ 4 := by
  have a2 : a ^ 2 ≤ 9 / 100 := by nlinarith
  have a4 : 0 < a ^ 2 := by positivity
  have D : 0 ≤ (1 - a ^ 2) * (1 - 9 * a ^ 2) := mul_nonneg (by linarith) (by linarith)
  have R2 := Real.sq_sqrt D
  have R0 := Real.sqrt_nonneg ((1 - a ^ 2) * (1 - 9 * a ^ 2))
  have R1 : 4 * a ^ 2 ≤ √((1 - a ^ 2) * (1 - 9 * a ^ 2)) := Real.le_sqrt_of_sq_le (by nlinarith)
  have R3 : 0.4 ≤ √((1 - a ^ 2) * (1 - 9 * a ^ 2)) := Real.le_sqrt_of_sq_le (by nlinarith)
  generalize √((1 - a ^ 2) * (1 - 9 * a ^ 2)) = R at *
  have den : 0 < 1 - 5 * a ^ 2 + R := by linarith
  have e : (1 - 5 * a ^ 2 - R) / 2 = 8 * a ^ 4 / (1 - 5 * a ^ 2 + R) := by
    rw [div_eq_div_iff two_ne_zero den.ne']; linear_combination -R2
  have lt : b < (1 - 5 * a ^ 2 - R) / 2 := by
    -- the form is `(Y - lower)(Y - upper)`
    have f : (a ^ 2 + b) ^ 2 - (1 - 3 * a ^ 2) * (a ^ 2 + b) + a ^ 2 =
        ((1 - 5 * a ^ 2 - R) / 2 - b) * ((1 - 5 * a ^ 2 + R) / 2 - b) := by linear_combination (1 / 4) * R2
    rw [f] at h
    exact sub_pos.1 (pos_of_mul_pos_left h (by linarith))
  refine ⟨lt, e, lt.trans ?_⟩
  rw [e, div_lt_iff₀ den]
  have : 0 < a ^ 4 := by positivity
  nlinarith

/-- **The example**: if `p · q ≤ 3/10` then one of the two components of `q` along `h` and `k` is smaller than `3 a²`. -/
theorem phase_small (hx : IsSmallestKS x) (hS : Nat.card S + 6 ≤ Fintype.card V) {p q h k : V} (hp : ForcedOneIn x S p) (hq : ForcedOneIn x S q)
    (hh : h ∈ S) (hk : k ∈ S) (o : ⟪x p, x h⟫_ℝ = 0) (o' : ⟪x p, x k⟫_ℝ = 0) (o'' : ⟪x h, x k⟫_ℝ = 0) (np : ‖x p‖ = 1) (nq : ‖x q‖ = 1)
    (nh : ‖x h‖ = 1) (nk : ‖x k‖ = 1) (a0 : 0 < ⟪x p, x q⟫_ℝ) (a1 : ⟪x p, x q⟫_ℝ ≤ 3 / 10) :
    min (⟪x q, x h⟫_ℝ ^ 2) (⟪x q, x k⟫_ℝ ^ 2) < 8 * ⟪x p, x q⟫_ℝ ^ 4 /
      (1 - 5 * ⟪x p, x q⟫_ℝ ^ 2 + √((1 - ⟪x p, x q⟫_ℝ ^ 2) * (1 - 9 * ⟪x p, x q⟫_ℝ ^ 2))) ∧
    (|⟪x q, x h⟫_ℝ| < 3 * ⟪x p, x q⟫_ℝ ^ 2 ∨ |⟪x q, x k⟫_ℝ| < 3 * ⟪x p, x q⟫_ℝ ^ 2) := by
  have P := phase_base hx hS hp hq hh hk o o' o'' np nq nh nk
  have U := unit_sq (⟨np, nh, nk, o, o', o''⟩ : IsFrame (x p) (x h) (x k)) nq
  rw [real_inner_comm (x p)] at U
  have m1 := min_le_left (⟪x q, x h⟫_ℝ ^ 2) (⟪x q, x k⟫_ℝ ^ 2)
  have m2 := min_le_right (⟪x q, x h⟫_ℝ ^ 2) (⟪x q, x k⟫_ℝ ^ 2)
  obtain ⟨h1, h2, h3⟩ := phase_numbers a0 a1 (le_min (sq_nonneg _) (sq_nonneg _)) (by linarith) P
  refine ⟨h2 ▸ h1, ?_⟩
  have k' : ∀ c : ℝ, c ^ 2 < 9 * ⟪x p, x q⟫_ℝ ^ 4 → |c| < 3 * ⟪x p, x q⟫_ℝ ^ 2 := fun c hc =>
    abs_lt_of_sq_lt_sq (hc.trans_eq (by ring)) (by positivity)
  rcases min_lt_iff.1 h3 with h | h
  · exact Or.inl (k' _ h)
  · exact Or.inr (k' _ h)

end ForcedProjections
