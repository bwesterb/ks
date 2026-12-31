import ElevenRays.Cycles

/-! # Section 4: the conjugate of a real Gram matrix is again a real Gram matrix -/

open scoped InnerProductSpace
open TriangleRules
open CosineField hiding Congruent

namespace ElevenRays

variable {V : Type}

theorem inner_repr (b : Module.Basis (Fin 3) ℝ E) (p q : E) : ⟪p, q⟫_ℝ = ∑ i, ∑ j, b.repr p i * b.repr q j * ⟪b i, b j⟫_ℝ := by
  conv_lhs => rw [← b.sum_repr p, ← b.sum_repr q]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

section
variable {X : V → E} {M : Subfield ℝ} (hM : ∀ v w, ⟪X v, X w⟫_ℝ ∈ M) (s : M →+* ℝ)

/-- The conjugate matrix, through coordinates in a basis over `M`. -/
theorem conj_repr {b : Module.Basis (Fin 3) ℝ E} (hb : ∀ i j, ⟪b i, b j⟫_ℝ ∈ M) (hk : ∀ v i, b.repr (X v) i ∈ M) (v w : V) :
    s ⟨⟪X v, X w⟫_ℝ, hM v w⟩ = ∑ i, ∑ j, s ⟨_, hk v i⟩ * s ⟨_, hk w j⟩ * s ⟨_, hb i j⟩ := by
  simp only [← map_mul, ← map_sum]
  congr 1
  apply Subtype.ext
  refine (inner_repr b _ _).trans ?_
  simp only [AddSubmonoidClass.coe_finsetSum]
  rfl

/-- **The construction**: a positive definite block of full rank that is conjugated by signs only. -/
theorem construct {b : Module.Basis (Fin 3) ℝ E} (hb : ∀ i j, ⟪b i, b j⟫_ℝ ∈ M) (hk : ∀ v i, b.repr (X v) i ∈ M) {t : Fin 3 → ℝ}
    (ht : ∀ i j, s ⟨_, hb i j⟩ = t i * t j * ⟪b i, b j⟫_ℝ) : ∃ y : V → E, ∀ v w, ⟪y v, y w⟫_ℝ = s ⟨⟪X v, X w⟫_ℝ, hM v w⟩ := by
  refine ⟨fun v => ∑ i, (s ⟨_, hk v i⟩ * t i) • b i, fun v w => ?_⟩
  rw [conj_repr hM s hb hk]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, ht]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem basis_of {p : Fin 3 → E} (li : LinearIndependent ℝ p) : ∃ b : Module.Basis (Fin 3) ℝ E, ∀ i, b i = p i :=
  ⟨basisOfLinearIndependentOfCardEqFinrank li (by simp), fun i => by simp⟩

theorem li3 {p q r n : E} (hp : ⟪p, p⟫_ℝ = 1) (hq : ⟪q, q⟫_ℝ = 1) (pq : ⟪p, q⟫_ℝ ^ 2 ≠ 1) (n0 : n ≠ 0) (np : ⟪n, p⟫_ℝ = 0) (nq : ⟪n, q⟫_ℝ = 0) (nr : ⟪n, r⟫_ℝ ≠ 0) :
    LinearIndependent ℝ ![p, q, r] := by
  rw [indep_iff]
  intro m hm
  obtain ⟨c, rfl⟩ := Fields.parallel_of_orth (ne_zero_of_one hp) (not_line hp hq pq) n0 (by rw [real_inner_comm]; exact np) (by rw [real_inner_comm]; exact nq)
    (by rw [real_inner_comm]; exact hm 0) (by rw [real_inner_comm]; exact hm 1)
  have := hm 2
  rw [real_inner_smul_left] at this
  rw [(mul_eq_zero.1 this).resolve_right nr, zero_smul]

variable (h1 : ∀ v, ⟪X v, X v⟫_ℝ = 1) (ne : ∀ v w, v ≠ w → ⟪X v, X w⟫_ℝ ^ 2 ≠ 1) (hs : ∀ v w, s ⟨⟪X v, X w⟫_ℝ, hM v w⟩ ^ 2 = ⟪X v, X w⟫_ℝ ^ 2)
include h1 ne hs

/-- An independent triple with the same product. -/
theorem good_triple (h7 : AtLeast 7 V) (full : ∀ n : E, (∀ v, ⟪n, X v⟫_ℝ = 0) → n = 0) :
    ∃ a : Fin 3 → V, LinearIndependent ℝ (fun i => X (a i)) ∧
      pr (fun v w => s ⟨⟪X v, X w⟫_ℝ, hM v w⟩) (a 0) (a 1) (a 2) = pr (fun v w => ⟪X v, X w⟫_ℝ) (a 0) (a 1) (a 2) := by
  have out : ∀ a b, ∃ n d, n ≠ 0 ∧ ⟪n, X a⟫_ℝ = 0 ∧ ⟪n, X b⟫_ℝ = 0 ∧ ⟪n, X d⟫_ℝ ≠ 0 := fun a b => by
    obtain ⟨n, n0, na, nb⟩ := SignField.exists_perp (X a) (X b)
    by_contra k
    push Not at k
    exact n0 (full n fun d => k n d n0 na nb)
  have vec : ∀ a b c : V, (fun i => X (![a, b, c] i)) = ![X a, X b, X c] := fun a b c => by ext1 i; fin_cases i <;> rfl
  have sy : ∀ v w, s ⟨⟪X v, X w⟫_ℝ, hM v w⟩ = s ⟨⟪X w, X v⟫_ℝ, hM w v⟩ := fun v w => by congr 2; exact real_inner_comm _ _
  by_cases k : ∃ p q, ⟪X p, X q⟫_ℝ = 0
  · obtain ⟨p, q, pq⟩ := k
    obtain ⟨n, r, n0, np, nq, nr⟩ := out p q
    refine ⟨![p, q, r], ?_, ?_⟩
    · rw [vec]; exact li3 (h1 p) (h1 q) (by rw [pq]; norm_num) n0 np nq nr
    · have z : s ⟨⟪X p, X q⟫_ℝ, hM p q⟩ = 0 := (pow_eq_zero_iff two_ne_zero).1 ((hs p q).trans (by rw [pq]; norm_num))
      change s ⟨⟪X p, X q⟫_ℝ, hM p q⟩ * _ * _ = ⟪X p, X q⟫_ℝ * _ * _
      rw [z, pq, zero_mul, zero_mul, zero_mul, zero_mul]
  push Not at k
  obtain ⟨F, hF⟩ := h7
  obtain ⟨T, hT, cT⟩ := Finset.exists_subset_card_eq hF
  let f : Fin 7 → V := fun i => (T.equivFinOfCardEq cT).symm i
  have inj : Function.Injective f := Subtype.val_injective.comp (Equiv.injective _)
  -- some independent triple gives coordinates over `M`, so the conjugate has rank at most three
  obtain ⟨n, r, n0, np, nq, nr⟩ := out (f 0) (f 1)
  obtain ⟨b, hb⟩ := basis_of (li3 (h1 (f 0)) (h1 (f 1)) (ne _ _ (inj.ne (by decide))) n0 np nq nr)
  have hb' : ∀ i, b i = X (![f 0, f 1, r] i) := fun i => by rw [hb, ← vec]
  have gb : ∀ i j, ⟪b i, b j⟫_ℝ ∈ M := fun i j => by rw [hb', hb']; exact hM _ _
  have kb : ∀ v i, b.repr (X v) i ∈ M := fun v => SignField.kvec_of_dots gb fun i => by rw [hb']; exact hM _ _
  have rk : (Matrix.of fun v w => s ⟨⟪X (f v), X (f w)⟫_ℝ, hM _ _⟩ : Matrix (Fin 7) (Fin 7) ℝ).rank ≤ 3 := by
    have e : (Matrix.of fun v w => s ⟨⟪X (f v), X (f w)⟫_ℝ, hM _ _⟩ : Matrix (Fin 7) (Fin 7) ℝ) =
        (Matrix.of fun v i => s ⟨_, kb (f v) i⟩ : Matrix (Fin 7) (Fin 3) ℝ) * (Matrix.of fun i w => ∑ j, s ⟨_, kb (f w) j⟩ * s ⟨_, gb i j⟩ : Matrix (Fin 3) (Fin 7) ℝ) := by
      ext v w
      rw [Matrix.mul_apply, Matrix.of_apply, conj_repr hM s gb kb]
      exact Finset.sum_congr rfl fun i _ => by rw [Matrix.of_apply, Matrix.of_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))
  have sone : ∀ v, s ⟨⟪X v, X v⟫_ℝ, hM v v⟩ = 1 := fun v => by rw [← map_one s]; congr 1; exact Subtype.ext (h1 v)
  obtain ⟨a', b', c', ab, ac, bc, e⟩ := seven (G := Matrix.gram ℝ (X ∘ f)) (gram_rank _) rk (fun v => h1 _) (fun v => sone _) (fun v w => real_inner_comm (X (f w)) (X (f v))) (fun v w => sy _ _)
    (fun v w => hs _ _) fun v w => k _ _
  have ab := inj.ne ab; have ac := inj.ne ac; have bc := inj.ne bc
  change pr (fun v w => s ⟨⟪X v, X w⟫_ℝ, hM v w⟩) (f a') (f b') (f c') = pr (fun v w => ⟪X v, X w⟫_ℝ) (f a') (f b') (f c') at e
  revert ab ac bc e
  generalize f a' = a; generalize f b' = b; generalize f c' = c
  intro ab ac bc e
  by_cases dep : ∃ n : E, n ≠ 0 ∧ ⟪n, X a⟫_ℝ = 0 ∧ ⟪n, X b⟫_ℝ = 0 ∧ ⟪n, X c⟫_ℝ = 0
  swap
  · refine ⟨![a, b, c], ?_, e⟩
    rw [vec, indep_iff]
    intro n hn
    by_contra n0
    exact dep ⟨n, n0, hn 0, hn 1, hn 2⟩
  -- the triple is coplanar: a fourth ray
  obtain ⟨n, n0, na, nb, nc⟩ := dep
  obtain ⟨d, nd⟩ : ∃ d, ⟪n, X d⟫_ℝ ≠ 0 := by by_contra k; push Not at k; exact n0 (full n k)
  have use : ∀ a b, a ≠ b → ⟪n, X a⟫_ℝ = 0 → ⟪n, X b⟫_ℝ = 0 → LinearIndependent ℝ (fun i => X (![a, b, d] i)) := fun a b ab na nb => by
    rw [vec]; exact li3 (h1 a) (h1 b) (ne a b ab) n0 na nb nd
  by_contra no
  push Not at no
  have neg : ∀ a b, a ≠ b → ⟪n, X a⟫_ℝ = 0 → ⟪n, X b⟫_ℝ = 0 → pr (fun v w => s ⟨⟪X v, X w⟫_ℝ, hM v w⟩) a b d = -pr (fun v w => ⟪X v, X w⟫_ℝ) a b d := fun a b ab na nb =>
    (pm_of_sq (by simp only [pr, mul_pow, hs])).resolve_left (no ![a, b, d] (use a b ab na nb))
  have e1 := neg a b ab na nb; have e2 := neg b c bc nb nc; have e3 := neg c a ac.symm nc na
  have h6 := congrArg₂ (· * ·) (congrArg₂ (· * ·) e e1) (congrArg₂ (· * ·) e2 e3)
  simp only [pr] at h6
  rw [sy d a, sy d b, sy d c] at h6
  have q1 := hs a b; have q2 := hs b c; have q3 := hs c a; have q4 := hs a d; have q5 := hs b d; have q6 := hs c d
  rw [real_inner_comm (X a) (X d), real_inner_comm (X b) (X d), real_inner_comm (X c) (X d)] at h6
  have k1 := k a b; have k2 := k b c; have k3 := k c a; have k4 := k a d; have k5 := k b d; have k6 := k c d
  revert h6 q1 q2 q3 q4 q5 q6
  generalize s ⟨⟪X a, X b⟫_ℝ, hM a b⟩ = A1; generalize s ⟨⟪X b, X c⟫_ℝ, hM b c⟩ = A2; generalize s ⟨⟪X c, X a⟫_ℝ, hM c a⟩ = A3
  generalize s ⟨⟪X a, X d⟫_ℝ, hM a d⟩ = A4; generalize s ⟨⟪X b, X d⟫_ℝ, hM b d⟩ = A5; generalize s ⟨⟪X c, X d⟫_ℝ, hM c d⟩ = A6
  revert k1 k2 k3 k4 k5 k6
  generalize ⟪X a, X b⟫_ℝ = B1; generalize ⟪X b, X c⟫_ℝ = B2; generalize ⟪X c, X a⟫_ℝ = B3
  generalize ⟪X a, X d⟫_ℝ = B4; generalize ⟪X b, X d⟫_ℝ = B5; generalize ⟪X c, X d⟫_ℝ = B6
  intro k1 k2 k3 k4 k5 k6 h6 q1 q2 q3 q4 q5 q6
  have l : (A1 * A2 * A3 * A4 * A5 * A6) ^ 2 = (B1 * B2 * B3 * B4 * B5 * B6) ^ 2 := by simp only [mul_pow, q1, q2, q3, q4, q5, q6]
  have r : (A1 * A2 * A3 * A4 * A5 * A6) ^ 2 = -(B1 * B2 * B3 * B4 * B5 * B6) ^ 2 := by linear_combination h6
  have pos : 0 < (B1 * B2 * B3 * B4 * B5 * B6) ^ 2 := by positivity
  linarith

/-- **The conjugate of the Gram matrix is a real Gram matrix** of vectors in space. -/
theorem twist (h7 : AtLeast 7 V) : ∃ y : V → E, ∀ v w, ⟪y v, y w⟫_ℝ = s ⟨⟪X v, X w⟫_ℝ, hM v w⟩ := by
  have sy : ∀ v w, s ⟨⟪X v, X w⟫_ℝ, hM v w⟩ = s ⟨⟪X w, X v⟫_ℝ, hM w v⟩ := fun v w => by congr 2; exact real_inner_comm _ _
  have sone : ∀ v, s ⟨⟪X v, X v⟫_ℝ, hM v v⟩ = 1 := fun v => by rw [← map_one s]; congr 1; exact Subtype.ext (h1 v)
  have sval : ∀ {r r' : ℝ} (hr : r ∈ M) (hr' : r' ∈ M), r = r' → s ⟨r, hr⟩ = s ⟨r', hr'⟩ := fun {r r'} hr hr' e => by subst e; rfl
  by_cases full : ∀ n : E, (∀ v, ⟪n, X v⟫_ℝ = 0) → n = 0
  · obtain ⟨a, li, e⟩ := good_triple hM s h1 ne hs h7 full
    obtain ⟨b, hb⟩ := basis_of li
    obtain ⟨t, -, ht⟩ := align (g := fun v w => ⟪X v, X w⟫_ℝ) (g' := fun v w => s ⟨⟪X v, X w⟫_ℝ, hM v w⟩) (fun v w => real_inner_comm _ _) sy h1 sone hs a e
    have gb : ∀ i j, ⟪b i, b j⟫_ℝ ∈ M := fun i j => by rw [hb, hb]; exact hM _ _
    exact construct hM s gb (fun v => SignField.kvec_of_dots gb fun i => by rw [hb]; exact hM _ _) (t := t) fun i j =>
      (sval _ (hM (a i) (a j)) (by rw [hb, hb])).trans ((ht i j).trans (by rw [hb, hb]))
  · -- all rays in one plane: two rays and the normal
    push Not at full
    obtain ⟨m, hm, m0⟩ := full
    have mn := norm_ne_zero_iff.2 m0
    set n := ‖m‖⁻¹ • m with hn
    have n1 : ⟪n, n⟫_ℝ = 1 := by rw [hn, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
    have nX : ∀ v, ⟪n, X v⟫_ℝ = 0 := fun v => by rw [hn, real_inner_smul_left, hm, mul_zero]
    have Xn : ∀ v, ⟪X v, n⟫_ℝ = 0 := fun v => by rw [real_inner_comm, nX]
    obtain ⟨F, hF⟩ := h7
    obtain ⟨p, -, q, -, pq⟩ := Finset.one_lt_card.1 (by omega : 1 < F.card)
    obtain ⟨b, hb⟩ := basis_of (li3 (h1 p) (h1 q) (ne p q pq) (ne_zero_of_one n1) (nX p) (nX q) (r := n) (by rw [n1]; exact one_ne_zero))
    have b0 : b 0 = X p := hb 0
    have b1 : b 1 = X q := hb 1
    have b2 : b 2 = n := hb 2
    have gb : ∀ i j, ⟪b i, b j⟫_ℝ ∈ M := fun i j => by
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, b0, b1, b2, n1, nX, Xn]
      all_goals first | exact hM _ _ | exact M.zero_mem | exact M.one_mem
    obtain ⟨u, u1, hu⟩ : ∃ u : ℝ, u * u = 1 ∧ s ⟨⟪X p, X q⟫_ℝ, hM p q⟩ = u * ⟪X p, X q⟫_ℝ := by
      rcases pm_of_sq (hs p q) with e | e
      exacts [⟨1, by norm_num, by rw [e, one_mul]⟩, ⟨-1, by norm_num, by rw [e]; ring⟩]
    have hu' : s ⟨⟪X q, X p⟫_ℝ, hM q p⟩ = u * ⟪X q, X p⟫_ℝ := by rw [sy, hu, real_inner_comm]
    refine construct hM s gb (fun v => SignField.kvec_of_dots gb fun i => ?_) (t := ![1, u, 1]) fun i j => ?_
    · fin_cases i
      · change ⟪X v, b 0⟫_ℝ ∈ M; rw [b0]; exact hM _ _
      · change ⟪X v, b 1⟫_ℝ ∈ M; rw [b1]; exact hM _ _
      · change ⟪X v, b 2⟫_ℝ ∈ M; rw [b2, Xn]; exact M.zero_mem
    · have z : ∀ i j (h : ⟪b i, b j⟫_ℝ = 0), s ⟨_, gb i j⟩ = 0 := fun i j h => (sval _ M.zero_mem h).trans (map_zero s)
      fin_cases i <;> fin_cases j
      · refine (sval _ (hM p p) (by change ⟪b 0, b 0⟫_ℝ = _; rw [b0])).trans ?_
        change _ = 1 * 1 * ⟪b 0, b 0⟫_ℝ; rw [sone, b0, h1]; ring
      · refine (sval _ (hM p q) (by change ⟪b 0, b 1⟫_ℝ = _; rw [b0, b1])).trans ?_
        change _ = 1 * u * ⟪b 0, b 1⟫_ℝ; rw [hu, b0, b1]; ring
      · have e : ⟪b 0, b 2⟫_ℝ = 0 := by rw [b0, b2, Xn]
        refine (z 0 2 e).trans ?_; change 0 = _ * _ * ⟪b 0, b 2⟫_ℝ; rw [e, mul_zero]
      · refine (sval _ (hM q p) (by change ⟪b 1, b 0⟫_ℝ = _; rw [b0, b1])).trans ?_
        change _ = u * 1 * ⟪b 1, b 0⟫_ℝ; rw [hu', b0, b1]; ring
      · refine (sval _ (hM q q) (by change ⟪b 1, b 1⟫_ℝ = _; rw [b1])).trans ?_
        change _ = u * u * ⟪b 1, b 1⟫_ℝ; rw [sone, b1, h1, u1]; ring
      · have e : ⟪b 1, b 2⟫_ℝ = 0 := by rw [b1, b2, Xn]
        refine (z 1 2 e).trans ?_; change 0 = _ * _ * ⟪b 1, b 2⟫_ℝ; rw [e, mul_zero]
      · have e : ⟪b 2, b 0⟫_ℝ = 0 := by rw [b0, b2, nX]
        refine (z 2 0 e).trans ?_; change 0 = _ * _ * ⟪b 2, b 0⟫_ℝ; rw [e, mul_zero]
      · have e : ⟪b 2, b 1⟫_ℝ = 0 := by rw [b1, b2, nX]
        refine (z 2 1 e).trans ?_; change 0 = _ * _ * ⟪b 2, b 1⟫_ℝ; rw [e, mul_zero]
      · have e : ⟪b 2, b 2⟫_ℝ = 1 := by rw [b2, n1]
        refine (sval _ M.one_mem e).trans ?_; change _ = 1 * 1 * ⟪b 2, b 2⟫_ℝ; rw [e, mul_one, mul_one]; exact map_one s

end

end ElevenRays
