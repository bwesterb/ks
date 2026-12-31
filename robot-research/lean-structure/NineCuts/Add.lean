import NineCuts.Budget

/-!
# Adding angles (027i, section 1)

`Tree.sound`: a proof tree with `n` uses gives an obstruction with at most `n` bases.  `suffices_of_example`: an obstruction for one pair of lines
works for every pair with the same `|cos|`.  `TreeSuffices.add`: from the overlaps `r ≤ s` with `m` and `n` bases every overlap from 0 to
`r √(1 - s²) + s √(1 - r²)` with `m + n + 1` bases.
-/

open scoped InnerProductSpace LinearAlgebra.Projectivization
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)
open SevenApart (nn nn_norm nn_orth nn_sq)
open TwoTerminals (Extends absCos)

namespace NineCuts

theorem vec_ne (l : Line) : vec l ≠ 0 := l.rep_nonzero

theorem ne_of_perp {a b : Line} (h : ⟪vec a, vec b⟫_ℝ = 0) : a ≠ b := TwoTerminals.ne_of_orth h

open Classical in
theorem base_of_perp {r s t : Line} (hrs : ⟪vec r, vec s⟫_ℝ = 0) (hrt : ⟪vec r, vec t⟫_ℝ = 0) (hst : ⟪vec s, vec t⟫_ℝ = 0) :
    IsBase vec {r, s, t} :=
  SimpleGraph.is3Clique_iff.2 ⟨r, s, t, ⟨ne_of_perp hrs, hrs⟩, ⟨ne_of_perp hrt, hrt⟩, ⟨ne_of_perp hst, hst⟩, by congr⟩

theorem Obstructs.mono {F G : Finset (Finset Line)} {a b : Line} (h : Obstructs F a b) (hFG : F ⊆ G) (hG : ∀ t ∈ G, IsBase vec t) :
    Obstructs G a b :=
  ⟨hG, fun ⟨c, h1, h2, h3, h4⟩ => h.2 ⟨c, h1, h2, h3, fun t ht => h4 t (hFG ht)⟩⟩

/-- Two perpendicular lines are an obstruction without any base. -/
theorem obstructs_perp {a b : Line} (h : ⟪vec a, vec b⟫_ℝ = 0) : Obstructs ∅ a b :=
  ⟨by simp, fun ⟨_, h1, h2, h3, _⟩ => h1 a h2 b h3 (ne_of_perp h) h⟩

/-- **One node**: a base each of whose members is excluded together with one of `a`, `b`. -/
theorem obstructs_node {a b r s t a₁ a₂ a₃ : Line} {F₁ F₂ F₃ : Finset (Finset Line)} (hrs : ⟪vec r, vec s⟫_ℝ = 0) (hrt : ⟪vec r, vec t⟫_ℝ = 0)
    (hst : ⟪vec s, vec t⟫_ℝ = 0) (h₁ : a₁ = a ∨ a₁ = b) (h₂ : a₂ = a ∨ a₂ = b) (h₃ : a₃ = a ∨ a₃ = b) (t₁ : Obstructs F₁ r a₁)
    (t₂ : Obstructs F₂ s a₂) (t₃ : Obstructs F₃ t a₃) :
    ∃ F : Finset (Finset Line), F.card ≤ F₁.card + F₂.card + F₃.card + 1 ∧ Obstructs F a b := by
  classical
  refine ⟨insert {r, s, t} (F₁ ∪ F₂ ∪ F₃), ?_, ?_, ?_⟩
  · have h1 := Finset.card_insert_le {r, s, t} (F₁ ∪ F₂ ∪ F₃)
    have h2 := Finset.card_union_le (F₁ ∪ F₂) F₃
    have h3 := Finset.card_union_le F₁ F₂
    omega
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_union] at hq
    rcases hq with rfl | (hq | hq) | hq
    · exact base_of_perp hrs hrt hst
    · exact t₁.1 q hq
    · exact t₂.1 q hq
    · exact t₃.1 q hq
  · rintro ⟨c, c1, ha, hb, c2⟩
    have pick : ∀ {z}, z = a ∨ z = b → z ∈ c := by rintro z (rfl | rfl) <;> assumption
    obtain ⟨y, hy, hyc⟩ := c2 {r, s, t} (Finset.mem_insert_self _ _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact t₁.2 ⟨c, c1, hyc, pick h₁, fun q hq => c2 q (by simp [hq])⟩
    · exact t₂.2 ⟨c, c1, hyc, pick h₂, fun q hq => c2 q (by simp [hq])⟩
    · exact t₃.2 ⟨c, c1, hyc, pick h₃, fun q hq => c2 q (by simp [hq])⟩

/-- **Every tree proves its obstruction**, with at most as many different bases as it has uses. -/
theorem Tree.sound {k n : ℕ} {a b : Line} (h : Tree k n a b) : ∃ F : Finset (Finset Line), F.card ≤ n ∧ Obstructs F a b := by
  induction h with
  | leaf F _ hF => exact ⟨F, le_rfl, hF⟩
  | node hrs hrt hst h₁ h₂ h₃ _ _ _ i₁ i₂ i₃ =>
    obtain ⟨F₁, c₁, o₁⟩ := i₁
    obtain ⟨F₂, c₂, o₂⟩ := i₂
    obtain ⟨F₃, c₃, o₃⟩ := i₃
    obtain ⟨F, c, o⟩ := obstructs_node hrs hrt hst h₁ h₂ h₃ o₁ o₂ o₃
    exact ⟨F, by omega, o⟩

theorem Tree.mono_leaf {k k' n : ℕ} {a b : Line} (h : Tree k n a b) (hk : k ≤ k') : Tree k' n a b := by
  induction h with
  | leaf F h hF => exact .leaf F (h.trans hk) hF
  | node hrs hrt hst h₁ h₂ h₃ _ _ _ i₁ i₂ i₃ => exact .node hrs hrt hst h₁ h₂ h₃ i₁ i₂ i₃

/-! ### Every pair with the same `|cos|` -/

/-- Two pairs of unit vectors with the same inner product: an isometry carries one to the other (two reflections). -/
theorem exists_isometry {u w u' w' : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hu' : ‖u'‖ = 1) (hw' : ‖w'‖ = 1) (h : ⟪u, w⟫_ℝ = ⟪u', w'⟫_ℝ) :
    ∃ Φ : E ≃ₗᵢ[ℝ] E, Φ u = u' ∧ Φ w = w' := by
  let R := (ℝ ∙ (u - u'))ᗮ.reflection
  have hR : R u = u' := Submodule.reflection_sub (by rw [hu, hu'])
  let S := (ℝ ∙ (R w - w'))ᗮ.reflection
  have hS : S (R w) = w' := Submodule.reflection_sub (by rw [LinearIsometryEquiv.norm_map, hw, hw'])
  have hf : S u' = u' := by
    refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, sub_eq_zero, ← hR, LinearIsometryEquiv.inner_map_map, hR,
      real_inner_comm, h, real_inner_comm]
  exact ⟨R.trans S, by rw [LinearIsometryEquiv.trans_apply, hR, hf], by rw [LinearIsometryEquiv.trans_apply, hS]⟩

/-- An obstruction for one pair of rays gives one for every pair of lines with the same `|cos|`. -/
theorem suffices_of_example {V : Type} {x : V → E} {F : Finset (Finset V)} (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) {a b : V}
    (h : ¬Extends x a b F) (a' b' : Line) (hp : absCos (vec a') (vec b') = absCos (x a) (x b)) :
    ∃ F' : Finset (Finset Line), F'.card = F.card ∧ Obstructs F' a' b' := by
  -- unit vectors with the same inner product
  have na := nn_norm (hx.ne_zero a)
  have nb := nn_norm (hx.ne_zero b)
  have na' := nn_norm (vec_ne a')
  have nb' := nn_norm (vec_ne b')
  obtain ⟨ε, hε, hin⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ⟪nn (x a), nn (x b)⟫_ℝ = ⟪nn (vec a'), ε • nn (vec b')⟫_ℝ := by
    rw [TwoTerminals.absCos_eq, TwoTerminals.absCos_eq] at hp
    rcases abs_eq_abs.1 hp with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_smul, h]⟩
    · exact ⟨-1, Or.inr rfl, by rw [real_inner_smul_right, h]; ring⟩
  have ε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨Φ, h1, h2⟩ := exists_isometry na nb na' (by
    rw [norm_smul, nb', mul_one, Real.norm_eq_abs]; rcases hε with rfl | rfl <;> norm_num) hin
  let y : V → E := fun q => Φ (x q)
  have yo : ∀ p q, ⟪y p, y q⟫_ℝ = ⟪x p, x q⟫_ℝ := fun p q => Φ.inner_map_map _ _
  have hy : IsRays y := by
    refine ⟨fun q h => hx.ne_zero q (Φ.map_eq_zero_iff.1 h), fun p q hpq r h => hx.not_parallel p q hpq r (Φ.injective ?_)⟩
    rw [map_smul]; exact h
  have gr : orthGraph y = orthGraph x := by
    ext p q
    exact and_congr Iff.rfl (by rw [yo])
  have hG : ∀ t ∈ F, IsBase y t := fun t ht => by
    have := hF t ht; unfold Exchange.IsBase at this ⊢; rwa [gr]
  have hE : ¬Extends y a b F := fun ⟨c, c1, c2⟩ => h ⟨c, fun p hp q hq hpq => by rw [← yo]; exact c1 p hp q hq hpq, c2⟩
  have mk : ∀ {u : E} (hu : u ≠ 0) (l : Line) (r : ℝ), r ≠ 0 → u = r • vec l → Projectivization.mk ℝ u hu = l := by
    intro u hu l r hr e
    rw [← l.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨r, e.symm⟩
  have unit : ∀ {z : E}, z ≠ 0 → z = ‖z‖ • nn z := fun {z} hz => by
    unfold SevenApart.nn; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz), one_smul]
  have ea : Projectivization.mk ℝ (y a) (hy.ne_zero a) = a' := by
    refine mk _ _ (‖x a‖ * ‖vec a'‖⁻¹) (mul_ne_zero (norm_ne_zero_iff.2 (hx.ne_zero a)) (inv_ne_zero (norm_ne_zero_iff.2 (vec_ne a')))) ?_
    change Φ (x a) = _
    conv_lhs => rw [unit (hx.ne_zero a), map_smul, h1]
    unfold SevenApart.nn; rw [smul_smul]
  have eb : Projectivization.mk ℝ (y b) (hy.ne_zero b) = b' := by
    refine mk _ _ (‖x b‖ * (ε * ‖vec b'‖⁻¹)) (mul_ne_zero (norm_ne_zero_iff.2 (hx.ne_zero b)) (mul_ne_zero ε0
      (inv_ne_zero (norm_ne_zero_iff.2 (vec_ne b'))))) ?_
    change Φ (x b) = _
    conv_lhs => rw [unit (hx.ne_zero b), map_smul, h2]
    unfold SevenApart.nn; rw [smul_smul, smul_smul, mul_assoc]
  refine ⟨F.map (Finset.mapEmbedding (toLine hy)).toEmbedding, by rw [Finset.card_map], fun t ht => ?_, fun hcon => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ht
    exact toLine_base hy (hG s hs)
  · rw [← ea, ← eb] at hcon
    exact hE ((both_iff hy a b).1 (both_of_lines hy _ _ hcon))

/-! ### Trees at a given overlap -/

/-- Every pair of lines with `|cos| = p` has a tree with leaves of at most `k` bases and at most `m` uses. -/
def TreeSuffices (k m : ℕ) (p : ℝ) : Prop := ∀ a b : Line, absCos (vec a) (vec b) = p → ∃ n ≤ m, Tree k n a b

theorem TreeSuffices.suffices {k m : ℕ} {p : ℝ} (h : TreeSuffices k m p) : Suffices m p := fun a b hab => by
  obtain ⟨n, hn, t⟩ := h a b hab
  obtain ⟨F, hF, o⟩ := t.sound
  exact ⟨F, hF.trans hn, o⟩

theorem leaf_of_attained {k m : ℕ} {p : ℝ} (h : TwoTerminals.Attained m p) (hk : m ≤ k) : TreeSuffices k m p := by
  obtain ⟨a, b, F, -, h1, h2, h3, h4⟩ := h
  intro a' b' hp
  obtain ⟨F', c, o⟩ := suffices_of_example TwoTerminals.isRays_all h1 h4 a' b' (hp.trans h3.symm)
  exact ⟨F'.card, by omega, .leaf F' (by omega) o⟩

/-- A tree for one pair of unit vectors serves for all pairs of lines with the same `|cos|`. -/
theorem Tree.transport {k n : ℕ} {a b : Line} (h : Tree k n a b) : ∀ Φ : E ≃ₗᵢ[ℝ] E,
    Tree k n (Projectivization.mk ℝ (Φ (vec a)) (by simpa using vec_ne a)) (Projectivization.mk ℝ (Φ (vec b)) (by simpa using vec_ne b)) := by
  intro Φ
  have n0 : ∀ l : Line, Φ (vec l) ≠ 0 := fun l => by simpa using vec_ne l
  let φ : Line → Line := fun l => Projectivization.mk ℝ (Φ (vec l)) (n0 l)
  have orth : ∀ {p q : Line}, ⟪vec p, vec q⟫_ℝ = 0 → ⟪vec (φ p), vec (φ q)⟫_ℝ = 0 := fun {p q} h =>
    TwoTerminals.rep_orth (n0 p) (n0 q) (by rw [Φ.inner_map_map]; exact h)
  change Tree k n (φ a) (φ b)
  induction h with
  | @leaf a b F h hF =>
    have e : absCos (vec (φ a)) (vec (φ b)) = absCos (vec a) (vec b) := by
      obtain ⟨r, hr, er⟩ := vec_mk _ (n0 a)
      obtain ⟨s, hs, es⟩ := vec_mk _ (n0 b)
      change √(cosSq (vec (Projectivization.mk ℝ _ (n0 a))) (vec (Projectivization.mk ℝ _ (n0 b)))) = _
      rw [er, es, cosSq_scale hr hs]
      unfold TwoTerminals.absCos ThreeSquares.cosSq
      rw [Φ.inner_map_map, Φ.norm_map, Φ.norm_map]
    obtain ⟨F', c, o⟩ := suffices_of_example isRays_vec hF.1 hF.2 (φ a) (φ b) e
    rw [← c]
    exact .leaf F' (by omega) o
  | node hrs hrt hst h₁ h₂ h₃ _ _ _ i₁ i₂ i₃ =>
    exact .node (orth hrs) (orth hrt) (orth hst) (h₁.imp (congrArg φ) (congrArg φ)) (h₂.imp (congrArg φ) (congrArg φ))
      (h₃.imp (congrArg φ) (congrArg φ)) i₁ i₂ i₃

theorem treeSuffices_of {k n : ℕ} {a b : Line} (h : Tree k n a b) : TreeSuffices k n (absCos (vec a) (vec b)) := by
  intro a' b' hp
  have na := nn_norm (vec_ne a)
  have nb := nn_norm (vec_ne b)
  have na' := nn_norm (vec_ne a')
  have nb' := nn_norm (vec_ne b')
  obtain ⟨ε, hε, hin⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ⟪nn (vec a), nn (vec b)⟫_ℝ = ⟪nn (vec a'), ε • nn (vec b')⟫_ℝ := by
    rw [TwoTerminals.absCos_eq, TwoTerminals.absCos_eq] at hp
    rcases abs_eq_abs.1 hp with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_smul, h]⟩
    · exact ⟨-1, Or.inr rfl, by rw [real_inner_smul_right, h]; ring⟩
  have ε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨Φ, h1, h2⟩ := exists_isometry na nb na' (by
    rw [norm_smul, nb', mul_one, Real.norm_eq_abs]; rcases hε with rfl | rfl <;> norm_num) hin
  have unit : ∀ {z : E}, z ≠ 0 → z = ‖z‖ • nn z := fun {z} hz => by
    unfold SevenApart.nn; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz), one_smul]
  have mk : ∀ {u : E} (hu : u ≠ 0) (l : Line) (r : ℝ), u = r • vec l → Projectivization.mk ℝ u hu = l := by
    intro u hu l r e
    rw [← l.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨r, e.symm⟩
  have T := h.transport Φ
  rw [mk _ a' (‖vec a‖ * ‖vec a'‖⁻¹) (by
      conv_lhs => rw [unit (vec_ne a), map_smul, h1]
      unfold SevenApart.nn; rw [smul_smul]),
    mk _ b' (‖vec b‖ * (ε * ‖vec b'‖⁻¹)) (by
      conv_lhs => rw [unit (vec_ne b), map_smul, h2]
      unfold SevenApart.nn; rw [smul_smul, smul_smul, mul_assoc])] at T
  exact ⟨n, le_rfl, T⟩

/-- An orthonormal basis of space, as three vectors. -/
theorem exists_frame : ∃ A B h : E, ‖A‖ = 1 ∧ ‖B‖ = 1 ∧ ‖h‖ = 1 ∧ ⟪A, B⟫_ℝ = 0 ∧ ⟪A, h⟫_ℝ = 0 ∧ ⟪B, h⟫_ℝ = 0 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  exact ⟨b 0, b 1, b 2, b.orthonormal.1 0, b.orthonormal.1 1, b.orthonormal.1 2, b.orthonormal.2 (by decide), b.orthonormal.2 (by decide),
    b.orthonormal.2 (by decide)⟩

/-- **Adding angles** (027i, section 1). -/
theorem TreeSuffices.add {k m n : ℕ} {r s q : ℝ} (hr : TreeSuffices k m r) (hs : TreeSuffices k n s) (r0 : 0 ≤ r) (rs : r ≤ s) (h1 : r ^ 2 + s ^ 2 ≤ 1)
    (q0 : 0 ≤ q) (hq : q ≤ r * √(1 - s ^ 2) + s * √(1 - r ^ 2)) : TreeSuffices k (m + n + 1) q := by
  have s0 : 0 ≤ s := r0.trans rs
  have hr2 : r ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ r0 rs 2
  have e1 : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg r])
  have e2 : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg s])
  have k1 := Real.sqrt_nonneg (1 - s ^ 2)
  have k2 : 0 < √(1 - r ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  set S := √(1 - s ^ 2)
  set R := √(1 - r ^ 2)
  -- the angle `t` of the text: `c = cos t`, `d = sin t`
  obtain ⟨c, c1, c2, hc⟩ : ∃ c : ℝ, -1 ≤ c ∧ c ≤ 1 ∧ r * S + s * R * c = q := by
    rcases s0.eq_or_lt with h | h
    · have : r = 0 := le_antisymm (h ▸ rs) r0
      refine ⟨1, by norm_num, le_rfl, ?_⟩
      rw [this, ← h] at hq ⊢
      linarith
    · have hp : 0 < s * R := mul_pos h k2
      have low : r * S ≤ s * R := by
        refine le_of_sq_le_sq ?_ hp.le
        rw [mul_pow, mul_pow, e1, e2]; nlinarith
      refine ⟨(q - r * S) / (s * R), ?_, ?_, by field_simp; ring⟩
      · rw [le_div_iff₀ hp]; linarith
      · rw [div_le_iff₀ hp]; linarith
  obtain ⟨d, hd⟩ : ∃ d : ℝ, c ^ 2 + d ^ 2 = 1 := ⟨√(1 - c ^ 2), by rw [Real.sq_sqrt (by nlinarith)]; ring⟩
  obtain ⟨A, B, h, nA, nB, nh, AB, Ah, Bh⟩ := exists_frame
  have AA : ⟪A, A⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, nA]; norm_num
  have BB : ⟪B, B⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, nB]; norm_num
  have hh : ⟪h, h⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, nh]; norm_num
  have BA : ⟪B, A⟫_ℝ = 0 := by rw [real_inner_comm]; exact AB
  have hA : ⟪h, A⟫_ℝ = 0 := by rw [real_inner_comm]; exact Ah
  have hB : ⟪h, B⟫_ℝ = 0 := by rw [real_inner_comm]; exact Bh
  let X : E := S • A + s • B
  let Y : E := r • A + (R * c) • B + (R * d) • h
  have sqn : ∀ {z : E}, ⟪z, z⟫_ℝ = 1 → ‖z‖ = 1 := fun {z} hz => by
    rw [real_inner_self_eq_norm_sq] at hz
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 hz
  have nX : ‖X‖ = 1 := sqn (by
    simp only [X, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, AA, BB, AB, BA]; linear_combination e1)
  have nY : ‖Y‖ = 1 := sqn (by
    simp only [Y, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, AA, BB, hh, AB, BA, Ah, hA, Bh, hB]
    linear_combination e2 + R ^ 2 * hd)
  have XY : ⟪X, Y⟫_ℝ = q := by
    simp only [X, Y, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, AA, BB, AB, BA, Ah, Bh]
    linear_combination hc
  have AY : ⟪A, Y⟫_ℝ = r := by
    simp only [Y, inner_add_right, real_inner_smul_right, AA, AB, Ah]; ring
  have BX : ⟪B, X⟫_ℝ = s := by
    simp only [X, inner_add_right, real_inner_smul_right, BA, BB]; ring
  have hX : ⟪h, X⟫_ℝ = 0 := by
    simp only [X, inner_add_right, real_inner_smul_right, hA, hB]; ring
  have n0 : ∀ {z : E}, ‖z‖ = 1 → z ≠ 0 := fun h h' => by rw [h', norm_zero] at h; norm_num at h
  let L : (z : E) → ‖z‖ = 1 → Line := fun z hz => Projectivization.mk ℝ z (n0 hz)
  obtain ⟨i, hi, ti⟩ := hr (L A nA) (L Y nY) (by
    refine (TwoTerminals.absCos_rep nA nY (n0 nA) (n0 nY)).trans ?_; rw [AY, abs_of_nonneg r0])
  obtain ⟨j, hj, tj⟩ := hs (L B nB) (L X nX) (by
    refine (TwoTerminals.absCos_rep nB nX (n0 nB) (n0 nX)).trans ?_; rw [BX, abs_of_nonneg s0])
  have o := fun {z z' : E} (hz : ‖z‖ = 1) (hz' : ‖z'‖ = 1) (h : ⟪z, z'⟫_ℝ = 0) => TwoTerminals.rep_orth (n0 hz) (n0 hz') h
  have T := Tree.node (a := L X nX) (b := L Y nY) (o nA nB AB) (o nA nh Ah) (o nB nh Bh) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) ti tj
    (.leaf ∅ (Nat.zero_le k) (obstructs_perp (o nh nX hX)))
  have := treeSuffices_of T
  rw [show absCos (vec (L X nX)) (vec (L Y nY)) = q from by
    refine (TwoTerminals.absCos_rep nX nY (n0 nX) (n0 nY)).trans ?_; rw [XY, abs_of_nonneg q0]] at this
  intro a b hab
  obtain ⟨n', h1, h2⟩ := this a b hab
  exact ⟨n', by rw [Finset.card_empty] at h1; omega, h2⟩

/-- The overlap that six bases reach. -/
noncomputable def p6 : ℝ := 2 * (1 + √2) / (3 * √5)

/-- **Six bases**: every overlap up to `2 (1 + √2) / (3 √5) = 0.71977…`, by a tree with leaves of two and three bases. -/
theorem six_tree {q : ℝ} (q0 : 0 ≤ q) (hq : q ≤ p6) : TreeSuffices 3 6 q := by
  have s5 : 0 < √5 := by positivity
  have r5 : (1 / √5 : ℝ) ^ 2 = 1 / 5 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine TreeSuffices.add (m := 2) (n := 3) (leaf_of_attained TwoTerminals.sharp_two (by norm_num)) (leaf_of_attained TwoTerminals.sharp_three le_rfl)
    (by norm_num) ?_ (by rw [r5]; norm_num) q0 (hq.trans (le_of_eq ?_))
  · rw [div_le_div_iff₀ (by norm_num) s5]
    have : √5 ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  · rw [r5]
    have h1 : √(1 - 1 / 5 : ℝ) = 2 / √5 := by
      rw [show (1 - 1 / 5 : ℝ) = 2 ^ 2 / 5 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    have h2 : √(1 - (1 / 3) ^ 2 : ℝ) = 2 * √2 / 3 := by
      rw [show (1 - (1 / 3) ^ 2 : ℝ) = 2 ^ 2 * 2 / 3 ^ 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h1, h2]; unfold p6
    field_simp

theorem p6_bounds : 719779 / 1000000 < p6 ∧ p6 < 719780 / 1000000 := by
  have h2 : (1414213 / 1000000 : ℝ) < √2 ∧ √2 < 1414214 / 1000000 :=
    ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩
  have h5 : (22360679 / 10000000 : ℝ) < √5 ∧ √5 < 22360680 / 10000000 :=
    ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩
  have s5 : 0 < 3 * √5 := by positivity
  unfold p6
  exact ⟨by rw [lt_div_iff₀ s5]; linarith [h2.1, h5.2], by rw [div_lt_iff₀ s5]; linarith [h2.2, h5.1]⟩

/-- **45 degrees**: six bases suffice. -/
theorem six_at_45 : TreeSuffices 3 6 (1 / √2) := by
  refine six_tree (by positivity) (le_trans ?_ p6_bounds.1.le)
  rw [div_le_iff₀ (by positivity)]
  have : (1.4142 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith

/-- **Thirteen uses**: every line is forced to 0 by a tree with at most 13 uses and leaves of two and three bases. -/
theorem thirteen_tree (a : Line) : ∃ n ≤ 13, Tree 3 n a a := by
  have r2 : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h := TreeSuffices.add six_at_45 six_at_45 (q := 1) (by positivity) le_rfl (by rw [r2]; norm_num) zero_le_one (by
    rw [r2, show (1 - 1 / 2 : ℝ) = (1 / √2) ^ 2 by rw [r2]; norm_num, Real.sqrt_sq (by positivity), ← sq, r2]; norm_num)
  exact h a a (by unfold TwoTerminals.absCos; rw [cosSq_self (vec_ne a), Real.sqrt_one])

end NineCuts
