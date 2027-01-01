import StarsAndBases.Forbidden

/-! # Two stars and two further bases always extend (091j) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles MissedAngles

namespace StarsAndBases

variable {X U V : E}

/-! ### The closure of one ray in two stars -/

/-- The leaves lie in the planes of `X, U` and of `X, V`. -/
def InPlanes {J : Type} (X U V : E) (L : J → Bool → E) : Prop :=
  ∀ j, (∀ b, L j b = ⟪X, L j b⟫_ℝ • X + ⟪U, L j b⟫_ℝ • U) ∨ ∀ b, L j b = ⟪X, L j b⟫_ℝ • X + ⟪V, L j b⟫_ℝ • V

/-- **Section 2**: every ray that `f` forces is, up to a factor, `f` or a point between `X` and `a`, `b`, `a'` or `b'`. -/
theorem forced_shape {J : Type} {L : J → Bool → E} (C : Contexts X L) (nX : ‖X‖ = 1) (nU : ‖U‖ = 1) (nV : ‖V‖ = 1) (XU : ⟪X, U⟫_ℝ = 0) (XV : ⟪X, V⟫_ℝ = 0)
    (p0 : 0 ≤ ⟪U, V⟫_ℝ) (p1 : ⟪U, V⟫_ℝ ≤ 1) (P : InPlanes X U V L) {f₀ f : E} (c₀ : ℝ) (c0 : c₀ ≠ 0) (hf : f₀ = c₀ • f) (Xf : ⟪X, f⟫_ℝ = 1) {y : E} (h : Forced L {f₀} y) :
    ∃ c : ℝ, c ≠ 0 ∧ ∃ y', y = c • y' ∧ (y' = f ∨ ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ (y' = X + (q * ⟪U, f⟫_ℝ) • U ∨ y' = X + (q * ⟪V, f⟫_ℝ) • V ∨
      y' = X + (q * (⟪U, V⟫_ℝ * ⟪U, f⟫_ℝ)) • V ∨ y' = X + (q * (⟪U, V⟫_ℝ * ⟪V, f⟫_ℝ)) • U)) := by
  have XX := inner_self_one nX; have UU := inner_self_one nU; have VV := inner_self_one nV
  have UX := sy XU; have VX := sy XV
  have VU := real_inner_comm U V
  induction h with
  | base hq => exact ⟨c₀, c0, f, by rw [← hf]; exact hq, Or.inl rfl⟩
  | @step y j b _ o ih =>
    obtain ⟨c, hc, y', rfl, sh⟩ := ih
    have Xy : ⟪X, y'⟫_ℝ = 1 := by
      rcases sh with rfl | ⟨q, -, -, rfl | rfl | rfl | rfl⟩
      · exact Xf
      all_goals rw [inner_add_right, real_inner_smul_right, XX]; simp only [XU, XV, mul_zero, add_zero]
    have y0 : ⟪X, c • y'⟫_ℝ ≠ 0 := by rw [real_inner_smul_right, Xy, mul_one]; exact hc
    have go : ∀ W : E, ‖W‖ = 1 → ⟪X, W⟫_ℝ = 0 → (∀ b, L j b = ⟪X, L j b⟫_ℝ • X + ⟪W, L j b⟫_ℝ • W) → ∃ d : ℝ, d ≠ 0 ∧ L j (!b) = d • (X + ⟪W, y'⟫_ℝ • W) := by
      intro W nW XW hW
      obtain ⟨d, d0, e⟩ := partner C nX nW XW hW o y0
      refine ⟨d * c, mul_ne_zero d0 hc, ?_⟩
      rw [e, real_inner_smul_right, real_inner_smul_right, Xy, mul_one, mul_smul c, ← smul_add, smul_smul]
    have pp : ⟪U, V⟫_ℝ * ⟪U, V⟫_ℝ ≤ 1 := by nlinarith
    rcases P j with hW | hW
    · obtain ⟨d, d0, e⟩ := go U nU XU hW
      refine ⟨d, d0, _, e, Or.inr ?_⟩
      rcases sh with rfl | ⟨q, q0, q1, rfl | rfl | rfl | rfl⟩
      · exact ⟨1, zero_le_one, le_rfl, Or.inl (by rw [one_mul])⟩
      all_goals rw [inner_add_right, real_inner_smul_right, UX, zero_add]
      · exact ⟨q, q0, q1, Or.inl (by rw [UU, mul_one])⟩
      · exact ⟨q, q0, q1, Or.inr (Or.inr (Or.inr (by congr 2; ring)))⟩
      · exact ⟨q * (⟪U, V⟫_ℝ * ⟪U, V⟫_ℝ), mul_nonneg q0 (mul_nonneg p0 p0), mul_le_one₀ q1 (mul_nonneg p0 p0) pp, Or.inl (by congr 2; ring)⟩
      · exact ⟨q, q0, q1, Or.inr (Or.inr (Or.inr (by rw [UU, mul_one])))⟩
    · obtain ⟨d, d0, e⟩ := go V nV XV hW
      refine ⟨d, d0, _, e, Or.inr ?_⟩
      rcases sh with rfl | ⟨q, q0, q1, rfl | rfl | rfl | rfl⟩
      · exact ⟨1, zero_le_one, le_rfl, Or.inr (Or.inl (by rw [one_mul]))⟩
      all_goals rw [inner_add_right, real_inner_smul_right, VX, zero_add]
      · exact ⟨q, q0, q1, Or.inr (Or.inr (Or.inl (by rw [VU]; congr 2; ring)))⟩
      · exact ⟨q, q0, q1, Or.inr (Or.inl (by rw [VV, mul_one]))⟩
      · exact ⟨q, q0, q1, Or.inr (Or.inr (Or.inl (by rw [VV, mul_one])))⟩
      · exact ⟨q * (⟪U, V⟫_ℝ * ⟪U, V⟫_ℝ), mul_nonneg q0 (mul_nonneg p0 p0), mul_le_one₀ q1 (mul_nonneg p0 p0) pp, Or.inr (Or.inl (by rw [VU]; congr 2; ring))⟩

/-- **A ray that conflicts with its own closure** satisfies the inequality of an individually forbidden ray. -/
theorem self_conflict {J : Type} {L : J → Bool → E} (C : Contexts X L) (nX : ‖X‖ = 1) (nU : ‖U‖ = 1) (nV : ‖V‖ = 1) (XU : ⟪X, U⟫_ℝ = 0) (XV : ⟪X, V⟫_ℝ = 0)
    (p0 : 0 ≤ ⟪U, V⟫_ℝ) (p1 : ⟪U, V⟫_ℝ ≤ 1) (P : InPlanes X U V L) {g : E} (h0 : ⟪X, g⟫_ℝ ≠ 0) {y : E} (h : Forced L {g} y) (o : ⟪y, g⟫_ℝ = 0) :
    ⟪X, g⟫_ℝ ^ 2 ≤ -(⟪U, V⟫_ℝ * (⟪U, g⟫_ℝ * ⟪V, g⟫_ℝ)) := by
  have hh : 0 < ⟪X, g⟫_ℝ ^ 2 := by have := abs_pos.2 h0; rw [← sq_abs]; positivity
  have uh : ∀ W : E, ⟪W, (⟪X, g⟫_ℝ)⁻¹ • g⟫_ℝ * ⟪X, g⟫_ℝ = ⟪W, g⟫_ℝ := fun W => by rw [real_inner_smul_right]; field_simp
  obtain ⟨c, c0, y', rfl, sh⟩ := forced_shape C nX nU nV XU XV p0 p1 P ⟪X, g⟫_ℝ h0 (f := (⟪X, g⟫_ℝ)⁻¹ • g) (by rw [smul_smul, mul_inv_cancel₀ h0, one_smul])
    (by rw [real_inner_smul_right, inv_mul_cancel₀ h0]) h
  rw [real_inner_smul_left] at o
  have o := (mul_eq_zero.1 o).resolve_left c0
  have g0 : g ≠ 0 := by rintro rfl; rw [inner_zero_right] at h0; exact h0 rfl
  have pass : ∀ q : ℝ, 0 ≤ q → q ≤ 1 → ⟪X, g⟫_ℝ ^ 2 = -(q * (⟪U, V⟫_ℝ * (⟪U, g⟫_ℝ * ⟪V, g⟫_ℝ))) → ⟪X, g⟫_ℝ ^ 2 ≤ -(⟪U, V⟫_ℝ * (⟪U, g⟫_ℝ * ⟪V, g⟫_ℝ)) := by
    intro q q0 q1 e
    rw [e] at hh ⊢
    have n : ⟪U, V⟫_ℝ * (⟪U, g⟫_ℝ * ⟪V, g⟫_ℝ) < 0 := by
      by_contra k; have := mul_nonneg q0 (not_lt.1 k); linarith
    nlinarith
  rcases sh with rfl | ⟨q, q0, q1, rfl | rfl | rfl | rfl⟩
  · rw [real_inner_smul_left] at o
    exact absurd ((mul_eq_zero.1 o).resolve_left (inv_ne_zero h0)) (real_inner_self_pos.2 g0).ne'
  all_goals rw [inner_add_left, real_inner_smul_left] at o
  · exfalso
    have : ⟪X, g⟫_ℝ ^ 2 + q * ⟪U, g⟫_ℝ ^ 2 = 0 := by rw [← uh U] at *; linear_combination ⟪X, g⟫_ℝ * o
    have := mul_nonneg q0 (sq_nonneg ⟪U, g⟫_ℝ); linarith
  · exfalso
    have : ⟪X, g⟫_ℝ ^ 2 + q * ⟪V, g⟫_ℝ ^ 2 = 0 := by rw [← uh V] at *; linear_combination ⟪X, g⟫_ℝ * o
    have := mul_nonneg q0 (sq_nonneg ⟪V, g⟫_ℝ); linarith
  · exact pass q q0 q1 (by linear_combination ⟪X, g⟫_ℝ * o - q * ⟪U, V⟫_ℝ * ⟪V, g⟫_ℝ * uh U)
  · exact pass q q0 q1 (by linear_combination ⟪X, g⟫_ℝ * o - q * ⟪U, V⟫_ℝ * ⟪U, g⟫_ℝ * uh V)

/-- **The stronger extension result for pair contexts in two planes**: `f₀` of height at least 1/3 and one slot of a full base `G` can be selected with `X` and one leaf of every pair. -/
theorem extend_pairs {J : Type} {L : J → Bool → E} (C : Contexts X L) (nX : ‖X‖ = 1) (nU : ‖U‖ = 1) (nV : ‖V‖ = 1) (XU : ⟪X, U⟫_ℝ = 0) (XV : ⟪X, V⟫_ℝ = 0)
    (p0 : 0 ≤ ⟪U, V⟫_ℝ) (p1 : ⟪U, V⟫_ℝ < 1) (P : InPlanes X U V L) {f₀ : E} (nf : ‖f₀‖ = 1) (hf : 1 / 3 ≤ ⟪X, f₀⟫_ℝ ^ 2) {G : Fin 3 → E} (hG : Orthonormal ℝ G) (full : ∀ i, ⟪X, G i⟫_ℝ ≠ 0) :
    ∃ (i : Fin 3) (s : J → Bool), (∀ q ∈ ({X, f₀, G i} : Set E), ∀ q' ∈ ({X, f₀, G i} : Set E), ⟪q, q'⟫_ℝ ≠ 0) ∧ (∀ q ∈ ({X, f₀, G i} : Set E), ∀ j, ⟪q, L j (s j)⟫_ℝ ≠ 0) ∧
      ∀ i j, ⟪L i (s i), L j (s j)⟫_ℝ ≠ 0 := by
  have XX := inner_self_one nX
  have f0 : ⟪X, f₀⟫_ℝ ≠ 0 := fun e => by rw [e] at hf; norm_num at hf
  obtain ⟨f, hff⟩ : ∃ f, f = (⟪X, f₀⟫_ℝ)⁻¹ • f₀ := ⟨_, rfl⟩
  have ef : f₀ = ⟪X, f₀⟫_ℝ • f := by rw [hff, smul_smul, mul_inv_cancel₀ f0, one_smul]
  have Xf : ⟪X, f⟫_ℝ = 1 := by rw [hff, real_inner_smul_right, inv_mul_cancel₀ f0]
  have S : Setup X U V f := by
    refine ⟨nX, nU, nV, XU, XV, p0, p1, Xf, ?_⟩
    rw [hff, real_inner_smul_left, real_inner_smul_right, inner_self_one nf, mul_one, ← mul_inv, ← sq]
    have := inv_anti₀ (by norm_num : (0:ℝ) < 1 / 3) hf
    norm_num at this ⊢; exact this
  obtain ⟨i, nb, free⟩ := S.slot hG
  have gself : ∀ y, Forced L {G i} y → ⟪y, G i⟫_ℝ ≠ 0 := fun y h o =>
    nb (bad_of S (hG.1 i) (full i) (self_conflict C nX nU nV XU XV p0 p1.le P (full i) h o))
  have fself : ∀ y, Forced L {f₀} y → ⟪y, f₀⟫_ℝ ≠ 0 := fun y h o => by
    have b := bad_of S nf f0 (self_conflict C nX nU nV XU XV p0 p1.le P f0 h o)
    have := b.h9 p0 p1; linarith
  have fg : ∀ y, Forced L {f₀} y → ⟪y, G i⟫_ℝ ≠ 0 := fun y h o => by
    obtain ⟨c, c0, y', rfl, sh⟩ := forced_shape C nX nU nV XU XV p0 p1.le P _ f0 ef Xf h
    rw [real_inner_smul_left] at o
    refine free y' ?_ ((mul_eq_zero.1 o).resolve_left c0)
    have seg : ∀ (q r : ℝ) (W : E), X + (q * r) • W = (1 - q) • X + q • (X + r • W) := fun q r W => by rw [smul_add, smul_smul, sub_smul, one_smul]; abel
    rcases sh with rfl | ⟨q, q0, q1, rfl | rfl | rfl | rfl⟩
    · exact ⟨1, 1, zero_le_one, le_rfl, by rw [sub_self, zero_smul, zero_add, one_smul]; rfl⟩
    · exact ⟨2, q, q0, q1, seg _ _ _⟩
    · exact ⟨3, q, q0, q1, seg _ _ _⟩
    · exact ⟨4, q, q0, q1, seg _ _ _⟩
    · exact ⟨5, q, q0, q1, seg _ _ _⟩
  have gf : ∀ y, Forced L {G i} y → ⟪y, f₀⟫_ℝ ≠ 0 := fun y h o => by
    obtain ⟨y', k, o'⟩ := h.unwind (Forced.base (L := L) (Q := {f₀}) rfl) (sy o)
    exact fg y' k o'
  have toX : ∀ q : E, ⟪X, q⟫_ℝ ≠ 0 → ∀ y, Forced L {q} y → ⟪y, X⟫_ℝ ≠ 0 := by
    intro q q0 y h o
    cases h with
    | base hq => rw [show y = q from hq] at o; exact q0 (sy o)
    | step _ _ => exact C.active _ _ (sy o)
  have onlyX : ∀ y, Forced L {X} y → y = X := by
    intro y h
    induction h with
    | base hq => exact hq
    | step _ o ih => rw [ih] at o; exact absurd o (C.active _ _)
  have all : ∀ q ∈ ({X, f₀, G i} : Set E), ∀ q' ∈ ({X, f₀, G i} : Set E), ∀ y, Forced L {q} y → ⟪y, q'⟫_ℝ ≠ 0 := by
    rintro q (rfl | rfl | rfl) q' (rfl | rfl | rfl) y h
    · exact toX _ (by rw [XX]; exact one_ne_zero) y h
    · rw [onlyX y h]; exact f0
    · rw [onlyX y h]; exact full i
    · exact toX _ f0 y h
    · exact fself y h
    · exact fg y h
    · exact toX _ (full i) y h
    · exact gf y h
    · exact gself y h
  obtain ⟨s, s1, s2⟩ := extend_of C nX all
  exact ⟨i, s, fun q hq q' hq' => all q hq q' hq' q (Forced.base rfl), s1, s2⟩

/-! ### Bases -/

/-- A base with a slot at a right angle to `X`, but not with the slot `X`: its two other slots are a pair of leaves. -/
theorem leaves (nX : ‖X‖ = 1) {f : Fin 3 → E} (hf : Orthonormal ℝ f) {i : Fin 3} (o : ⟪X, f i⟫_ℝ = 0) (n : ¬Contains f X) :
    ∃ l : Bool → Fin 3, (∀ b, i ≠ l b) ∧ (∀ b, l b ≠ l (!b)) ∧ (∀ b, X = ⟪X, f (l b)⟫_ℝ • f (l b) + ⟪X, f (l (!b))⟫_ℝ • f (l (!b))) ∧ ∀ b, ⟪X, f (l b)⟫_ℝ ≠ 0 := by
  obtain ⟨j, ij, -⟩ := third_index i (i + 1) ((by decide : ∀ i : Fin 3, i ≠ i + 1) i)
  obtain ⟨k, ik, jk⟩ := third_index i j ij
  have F : IsFrame (f i) (f j) (f k) := ⟨hf.1 i, hf.1 j, hf.1 k, hf.2 ij, hf.2 ik, hf.2 jk⟩
  have r := F.repr X
  rw [o, zero_smul, zero_add] at r
  have act : ∀ {j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k → ⟪X, f j⟫_ℝ ≠ 0 := fun {j k} ij ik jk e => n ⟨k, by
    rcases third_axis hf nX ij ik jk o e with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, neg_neg])⟩
  refine ⟨fun b => cond b k j, ?_, ?_, ?_, ?_⟩ <;> intro b <;> cases b
  · exact ij
  · exact ik
  · exact jk
  · exact jk.symm
  · exact r
  · rw [add_comm]; exact r
  · exact act ij ik jk
  · exact act ik ij jk.symm

theorem contexts_of (nX : ‖X‖ = 1) {ι : Type} {F : ι → Fin 3 → E} (hF : ∀ k, Orthonormal ℝ (F k)) (h : ∀ k, ¬Contains (F k) X) (i : ι → Fin 3) (o : ∀ k, ⟪X, F k (i k)⟫_ℝ = 0) :
    ∃ l : ι → Bool → Fin 3, (∀ k b, i k ≠ l k b) ∧ Contexts X fun k b => F k (l k b) := by
  choose l h1 h2 h3 h4 using fun k => leaves nX (hF k) (o k) (h k)
  exact ⟨l, h1, fun k b => (hF k).1 _, fun k b => (hF k).2 (h2 k b), h3, h4⟩

/-- From a set of selected rays, no two at a right angle, to a choice of slots. -/
theorem selectable_of {ι : Type} {F : ι → Fin 3 → E} {R : Set E} (hX : X ∈ R) (hR : ∀ a ∈ R, ∀ b ∈ R, ⟪a, b⟫_ℝ ≠ 0) (h : ∀ k, ∃ i, ∃ r ∈ R, F k i = r ∨ F k i = -r) : Selectable X F := by
  choose c r hr e using h
  have nz2 : ∀ {a b a' b' : E}, ⟪a, b⟫_ℝ ≠ 0 → (a' = a ∨ a' = -a) → (b' = b ∨ b' = -b) → ⟪a', b'⟫_ℝ ≠ 0 := by
    rintro a b a' b' h (rfl | rfl) (rfl | rfl)
    · exact h
    · rw [inner_neg_right]; exact neg_ne_zero.2 h
    · rw [inner_neg_left]; exact neg_ne_zero.2 h
    · rw [inner_neg_neg]; exact h
  exact ⟨c, fun k => nz2 (hR X hX _ (hr k)) (Or.inl rfl) (e k), fun k l => nz2 (hR _ (hr k) _ (hr l)) (e k) (e l)⟩

/-- **The stronger result of 091j.**  `F`: a list of bases each of which contains `X`, `A` or `B`; `G` a full base; `f` any ray of height at least 1/3.  There is a slot of `G`
and a set `R` of rays, no two at a right angle, that contains `X`, `f` and this slot and has a slot of every base of `F`. -/
theorem prescribed {A B : E} (nX : ‖X‖ = 1) (nA : ‖A‖ = 1) (nB : ‖B‖ = 1) (XA : ⟪X, A⟫_ℝ = 0) (XB : ⟪X, B⟫_ℝ = 0) (AB : A ≠ B) (AB' : A ≠ -B) {ι : Type} {F : ι → Fin 3 → E}
    (hF : ∀ k, Orthonormal ℝ (F k)) (h : ∀ k, Contains (F k) X ∨ Contains (F k) A ∨ Contains (F k) B) {f : E} (nf : ‖f‖ = 1) (hf : 1 / 3 ≤ ⟪X, f⟫_ℝ ^ 2) {G : Fin 3 → E} (hG : Orthonormal ℝ G)
    (full : ∀ i, ⟪X, G i⟫_ℝ ≠ 0) :
    ∃ (i : Fin 3) (R : Set E), X ∈ R ∧ f ∈ R ∧ G i ∈ R ∧ (∀ a ∈ R, ∀ b ∈ R, ⟪a, b⟫_ℝ ≠ 0) ∧ ∀ k, ∃ i, ∃ r ∈ R, F k i = r ∨ F k i = -r := by
  classical
  -- the two planes
  have FA := frame_cr nX nA XA; have FB := frame_cr nX nB XB
  have ab : |⟪A, B⟫_ℝ| < 1 := by
    have le := abs_real_inner_le_norm A B
    rw [nA, nB, one_mul] at le
    refine lt_of_le_of_ne le fun e => ?_
    rcases eq_or_eq_neg_of_abs_eq e with e | e
    · exact AB ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) nA nB).1 e)
    · exact AB' ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) nA (by rw [norm_neg, nB])).1 (by rw [inner_neg_right, e, neg_neg]))
  have cc : ⟪cr X A, cr X B⟫_ℝ = ⟪A, B⟫_ℝ := by rw [inner_cr_cr, inner_self_one nX, sy XA, XB]; ring
  obtain ⟨σ, σ1, σ2⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * ⟪A, B⟫_ℝ = |⟪A, B⟫_ℝ| := by
    rcases le_total 0 ⟪A, B⟫_ℝ with h | h
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h]; ring⟩
  have UV : ⟪cr X A, σ • cr X B⟫_ℝ = |⟪A, B⟫_ℝ| := by rw [real_inner_smul_right, cc, σ2]
  have nV : ‖σ • cr X B‖ = 1 := by rw [norm_smul, FB.2.2.1, mul_one]; rcases σ1 with rfl | rfl <;> simp
  have XV : ⟪X, σ • cr X B⟫_ℝ = 0 := by rw [real_inner_smul_right, FB.2.2.2.2.1, mul_zero]
  -- the star bases
  let J := {k : ι // ¬Contains (F k) X}
  have hJ : ∀ k : J, Contains (F k.1) A ∨ Contains (F k.1) B := fun k => (h k.1).resolve_left k.2
  have ex : ∀ k : J, ∃ i, (F k.1 i = A ∨ F k.1 i = -A) ∨ (F k.1 i = B ∨ F k.1 i = -B) := fun k => by
    rcases hJ k with ⟨i, h⟩ | ⟨i, h⟩
    · exact ⟨i, Or.inl h⟩
    · exact ⟨i, Or.inr h⟩
  choose i hi using ex
  have o : ∀ k : J, ⟪X, F k.1 (i k)⟫_ℝ = 0 := fun k => by
    rcases hi k with (h | h) | (h | h) <;> rw [h]
    · exact XA
    · rw [inner_neg_right, XA, neg_zero]
    · exact XB
    · rw [inner_neg_right, XB, neg_zero]
  obtain ⟨l, l1, C⟩ := contexts_of nX (F := fun k : J => F k.1) (fun k => hF k.1) (fun k => k.2) i o
  have P : InPlanes X (cr X A) (σ • cr X B) fun (k : J) b => F k.1 (l k b) := by
    intro k
    have z : ∀ b, ⟪F k.1 (i k), F k.1 (l k b)⟫_ℝ = 0 := fun b => (hF k.1).2 (l1 k b)
    have pl : ∀ {A : E} (_ : IsFrame X A (cr X A)) (y : E), (F k.1 (i k) = A ∨ F k.1 (i k) = -A) → ⟪F k.1 (i k), y⟫_ℝ = 0 → y = ⟪X, y⟫_ℝ • X + ⟪cr X A, y⟫_ℝ • cr X A := by
      intro A FA y h z
      have z' : ⟪y, A⟫_ℝ = 0 := by
        rcases h with h | h <;> rw [h] at z
        · exact sy z
        · rw [inner_neg_left] at z; exact sy (neg_eq_zero.1 z)
      have r := FA.repr y
      rw [z', zero_smul, add_zero, real_inner_comm X y, real_inner_comm (cr X A) y] at r
      exact r
    rcases hi k with h | h
    · exact Or.inl fun b => pl FA _ h (z b)
    · refine Or.inr fun b => ?_
      have := pl FB _ h (z b)
      rw [real_inner_smul_left, smul_smul, mul_right_comm, show σ * σ = 1 by rcases σ1 with rfl | rfl <;> norm_num, one_mul]
      exact this
  obtain ⟨g, s, s1, s2, s3⟩ := extend_pairs C nX FA.2.2.1 nV FA.2.2.2.2.1 XV (by rw [UV]; exact abs_nonneg _) (by rw [UV]; exact ab) P nf hf hG full
  refine ⟨g, {X, f, G g} ∪ Set.range fun k : J => F k.1 (l k (s k)), by simp, by simp, by simp, ?_, fun k => ?_⟩
  · rintro a (ha | ⟨k, rfl⟩) b (hb | ⟨k', rfl⟩)
    · exact s1 a ha b hb
    · exact s2 a ha k'
    · rw [real_inner_comm]; exact s2 b hb k
    · exact s3 k k'
  · by_cases hk : Contains (F k) X
    · obtain ⟨i, hi⟩ := hk; exact ⟨i, X, by simp, hi⟩
    · exact ⟨l ⟨k, hk⟩ (s ⟨k, hk⟩), _, Or.inr ⟨⟨k, hk⟩, rfl⟩, Or.inl rfl⟩

/-- A base has a slot of height at least 1/3. -/
theorem high_slot (nX : ‖X‖ = 1) {f : Fin 3 → E} (hf : Orthonormal ℝ f) : ∃ i, 1 / 3 ≤ ⟪X, f i⟫_ℝ ^ 2 := by
  by_contra n
  push Not at n
  have := unit_sq (frame_of hf) nX
  linarith [n 0, n 1, n 2]

/-- **Theorem of 091j.**  If all bases of the list except `k₁`, `k₂` contain `X`, `A` or `B`, then `X` can be selected while every base is met. -/
theorem two_further {A B : E} (nX : ‖X‖ = 1) (nA : ‖A‖ = 1) (nB : ‖B‖ = 1) (XA : ⟪X, A⟫_ℝ = 0) (XB : ⟪X, B⟫_ℝ = 0) (AB : A ≠ B) (AB' : A ≠ -B) {ι : Type} {F : ι → Fin 3 → E}
    (hF : ∀ k, Orthonormal ℝ (F k)) {k₁ k₂ : ι} (h : ∀ k, k ≠ k₁ → k ≠ k₂ → Contains (F k) X ∨ Contains (F k) A ∨ Contains (F k) B) : Selectable X F := by
  classical
  by_cases full : ∃ k, ∃ k', (∀ i, ⟪X, F k i⟫_ℝ ≠ 0) ∧ ∀ l, l ≠ k → l ≠ k' → Contains (F l) X ∨ Contains (F l) A ∨ Contains (F l) B
  · -- one further base is full
    obtain ⟨k, k', fu, h'⟩ := full
    obtain ⟨j, hj⟩ := high_slot nX (hF k')
    obtain ⟨i, R, r1, r2, r3, r4, r5⟩ := prescribed nX nA nB XA XB AB AB' (F := fun l : {l // l ≠ k ∧ l ≠ k'} => F l.1) (fun l => hF l.1) (fun l => h' l.1 l.2.1 l.2.2) ((hF k').1 j) hj (hF k) fu
    refine selectable_of r1 r4 fun l => ?_
    by_cases e : l = k
    · subst e; exact ⟨i, _, r3, Or.inl rfl⟩
    by_cases e' : l = k'
    · subst e'; exact ⟨j, _, r2, Or.inl rfl⟩
    exact r5 ⟨l, e, e'⟩
  · -- every base not through `X` is a pair context
    have ho : ∀ l, ¬Contains (F l) X → ∃ i, ⟪X, F l i⟫_ℝ = 0 := by
      intro l hl
      have star : (Contains (F l) A ∨ Contains (F l) B) → ∃ i, ⟪X, F l i⟫_ℝ = 0 := by
        rintro (⟨i, h | h⟩ | ⟨i, h | h⟩) <;> refine ⟨i, ?_⟩ <;> rw [h]
        · exact XA
        · rw [inner_neg_right, XA, neg_zero]
        · exact XB
        · rw [inner_neg_right, XB, neg_zero]
      by_cases e : l = k₁
      · by_contra n
        exact full ⟨l, k₂, not_exists.1 n, fun m m1 m2 => h m (by rw [← e]; exact m1) m2⟩
      by_cases e' : l = k₂
      · by_contra n
        exact full ⟨l, k₁, not_exists.1 n, fun m m1 m2 => h m m2 (by rw [← e']; exact m1)⟩
      exact star ((h l e e').resolve_left hl)
    choose i hi using fun l : {l // ¬Contains (F l) X} => ho l.1 l.2
    obtain ⟨m, -, C⟩ := contexts_of nX (F := fun l : {l // ¬Contains (F l) X} => F l.1) (fun l => hF l.1) (fun l => l.2) i hi
    obtain ⟨s, hs⟩ := exists_pref C nX
    refine selectable_of (R := {X} ∪ Set.range fun l : {l // ¬Contains (F l) X} => F l.1 (m l (s l))) (by simp) ?_ fun l => ?_
    · rintro a (rfl | ⟨k, rfl⟩) b (rfl | ⟨k', rfl⟩)
      · rw [inner_self_one nX]; exact one_ne_zero
      · exact C.active _ _
      · rw [real_inner_comm]; exact C.active _ _
      · exact hs k k'
    · by_cases hl : Contains (F l) X
      · obtain ⟨i, hi⟩ := hl; exact ⟨i, X, by simp, hi⟩
      · exact ⟨m ⟨l, hl⟩ (s ⟨l, hl⟩), _, Or.inr ⟨⟨l, hl⟩, rfl⟩, Or.inl rfl⟩

open Classical in
/-- **Theorem of 091j for a finite list**: at most two of the bases contain none of `X`, `A`, `B`. -/
theorem two_stars_two_bases {A B : E} (nX : ‖X‖ = 1) (nA : ‖A‖ = 1) (nB : ‖B‖ = 1) (XA : ⟪X, A⟫_ℝ = 0) (XB : ⟪X, B⟫_ℝ = 0) (AB : A ≠ B) (AB' : A ≠ -B) {ι : Type} [Fintype ι]
    {F : ι → Fin 3 → E} (hF : ∀ k, Orthonormal ℝ (F k))
    (two : (Finset.univ.filter fun k => ¬Contains (F k) X ∧ ¬Contains (F k) A ∧ ¬Contains (F k) B).card ≤ 2) : Selectable X F := by
  rcases isEmpty_or_nonempty ι with h | ⟨⟨d⟩⟩
  · exact ⟨fun k => h.elim k, fun k => h.elim k, fun k => h.elim k⟩
  obtain ⟨k₁, k₂, hk⟩ : ∃ k₁ k₂, ∀ k, (¬Contains (F k) X ∧ ¬Contains (F k) A ∧ ¬Contains (F k) B) → k = k₁ ∨ k = k₂ := by
    set T := Finset.univ.filter fun k => ¬Contains (F k) X ∧ ¬Contains (F k) A ∧ ¬Contains (F k) B with hT
    have mem : ∀ k, (¬Contains (F k) X ∧ ¬Contains (F k) A ∧ ¬Contains (F k) B) → k ∈ T := fun k hk => by rw [hT]; simpa using hk
    rcases T.eq_empty_or_nonempty with e | ⟨a, ha⟩
    · exact ⟨d, d, fun k hk => by have := mem k hk; rw [e] at this; exact absurd this (Finset.notMem_empty k)⟩
    rcases (T.erase a).eq_empty_or_nonempty with e | ⟨b, hb⟩
    · refine ⟨a, a, fun k hk => ?_⟩
      by_contra n
      have : k ∈ T.erase a := Finset.mem_erase.2 ⟨fun e => n (Or.inl e), mem k hk⟩
      rw [e] at this; exact Finset.notMem_empty k this
    · refine ⟨a, b, fun k hk => ?_⟩
      by_contra n
      rw [not_or] at n
      have c1 := Finset.card_erase_of_mem ha
      have c2 := Finset.card_erase_of_mem hb
      have c3 : 0 < ((T.erase a).erase b).card := Finset.card_pos.2 ⟨k, Finset.mem_erase.2 ⟨n.2, Finset.mem_erase.2 ⟨n.1, mem k hk⟩⟩⟩
      omega
  refine two_further nX nA nB XA XB AB AB' hF (k₁ := k₁) (k₂ := k₂) fun k h1 h2 => ?_
  by_contra n
  rw [not_or, not_or] at n
  rcases hk k n with e | e
  · exact h1 e
  · exact h2 e

open Classical in
/-- **Section 5**: if `X` cannot be selected, at least three bases contain none of `X`, `A`, `B`. -/
theorem three_outside {A B : E} (nX : ‖X‖ = 1) (nA : ‖A‖ = 1) (nB : ‖B‖ = 1) (XA : ⟪X, A⟫_ℝ = 0) (XB : ⟪X, B⟫_ℝ = 0) (AB : A ≠ B) (AB' : A ≠ -B) {ι : Type} [Fintype ι]
    {F : ι → Fin 3 → E} (hF : ∀ k, Orthonormal ℝ (F k)) (no : ¬Selectable X F) :
    3 ≤ (Finset.univ.filter fun k => ¬Contains (F k) X ∧ ¬Contains (F k) A ∧ ¬Contains (F k) B).card := by
  by_contra c
  exact no (two_stars_two_bases nX nA nB XA XB AB AB' hF (by omega))

end StarsAndBases
