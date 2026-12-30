import YuOh.Inner

/-! Proofs of items 1, 2 and 4. -/

open scoped InnerProductSpace

namespace YuOh

open TriangleRules Interval

variable {V : Type} {G : SimpleGraph V} {x : V → E}

/-! ### Small tools -/

theorem orthogonal_of (hx : IsEmbedding G x) : Orthogonal G x := ⟨hx.ne_zero, hx.orth⟩

theorem gadget_refuted {p q a b c a' b' d : V} (g : Gadget G p q a b c a' b' d) :
    Refuted G 2 {p, q} := by
  refine .move g.ab g.ac g.bc ⟨p, by simp, g.pa.symm⟩ ⟨q, by simp, g.qb.symm⟩ ?_
  refine .move g.ab' g.ad g.bd ⟨p, by simp, g.pa'.symm⟩ ⟨q, by simp, g.qb'.symm⟩ ?_
  exact .orth (u := c) (w := d) (by simp) (by simp) g.cd

theorem gadgetBound : GadgetBound := by
  intro V G x hx p q h
  rcases h with h | ⟨a, b, c, a', b', d, g⟩
  · rw [csq_orth (hx.orth _ _ h)]; norm_num
  · exact phi2 G x hx p q (gadget_refuted g)

theorem on_ne {U : E ≃ₗᵢ[ℝ] E} {v : E} {z : ℤ × ℤ × ℤ} (h0 : v ≠ 0) (h : On U v z) :
    ∃ r : ℝ, r ≠ 0 ∧ v = r • U (toE z) := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, by rintro rfl; simp at hr; exact h0 hr, hr⟩

theorem inner_on {U : E ≃ₗᵢ[ℝ] E} {v w : E} {z z' : ℤ × ℤ × ℤ} {r s : ℝ} (hv : v = r • U (toE z))
    (hw : w = s • U (toE z')) : ⟪v, w⟫_ℝ = r * s * dotZ z z' := by
  rw [hv, hw, real_inner_smul_left, real_inner_smul_right, LinearIsometryEquiv.inner_map_map,
    inner_toE]; ring

theorem csq_on {U : E ≃ₗᵢ[ℝ] E} {v w : E} {z z' : ℤ × ℤ × ℤ} (h0 : v ≠ 0) (h0' : w ≠ 0)
    (hv : On U v z) (hw : On U w z') : csq v w = (dotZ z z' : ℝ) ^ 2 / (dotZ z z * dotZ z' z') := by
  obtain ⟨r, hr, hv⟩ := on_ne h0 hv
  obtain ⟨s, hs, hw⟩ := on_ne h0' hw
  rw [csq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_on hv hw, inner_on hv hv,
    inner_on hw hw]
  rw [show (r * s * (dotZ z z' : ℝ)) ^ 2 = (r ^ 2 * s ^ 2) * (dotZ z z' : ℝ) ^ 2 by ring,
    show r * r * (dotZ z z : ℝ) * (s * s * dotZ z' z') = (r ^ 2 * s ^ 2) * (dotZ z z * dotZ z' z') by ring,
    mul_div_mul_left _ _ (by positivity)]

theorem same_line (hx : IsEmbedding G x) {U : E ≃ₗᵢ[ℝ] E} {v w : V} {z : ℤ × ℤ × ℤ}
    (hv : On U (x v) z) (hw : On U (x w) z) : v = w := by
  by_contra hne
  obtain ⟨r, hr, hv⟩ := on_ne (hx.ne_zero v) hv
  obtain ⟨s, hw⟩ := hw
  apply hx.not_parallel v w hne (s / r)
  rw [hv, hw, smul_smul, div_mul_cancel₀ _ hr]

theorem dot_diag : ∀ i j : Fin 4, i ≠ j → dotZ (cube (diag i)) (cube (diag j)) ^ 2 = 1 ∧
    dotZ (cube (diag i)) (cube (diag i)) = 3 := by decide

theorem csq_diag {U : E ≃ₗᵢ[ℝ] E} {v w : E} {i j : Fin 4} (h0 : v ≠ 0) (h0' : w ≠ 0)
    (hv : On U v (cube (diag i))) (hw : On U w (cube (diag j))) (hij : i ≠ j) : csq v w = 1 / 9 := by
  rw [csq_on h0 h0' hv hw, (dot_diag i j hij).2, (dot_diag j i hij.symm).2]
  have : ((dotZ (cube (diag i)) (cube (diag j)) : ℤ) : ℝ) ^ 2 = 1 := by
    exact_mod_cast (dot_diag i j hij).1
  rw [this]; norm_num

/-! ### Item 1 -/

theorem third_of_frame {p a b c : E} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (ab : ⟪a, b⟫_ℝ = 0)
    (ac : ⟪a, c⟫_ℝ = 0) (bc : ⟪b, c⟫_ℝ = 0) (pa : ⟪p, a⟫_ℝ = 0) (pc : ⟪p, c⟫_ℝ = 0) :
    ∃ r : ℝ, p = r • b := by
  have h := IsFrame.repr ⟨hat_norm ha, hat_norm hb, hat_norm hc, hat_orth ab, hat_orth ac,
    hat_orth bc⟩ p
  have h1 : ⟪p, hat a⟫_ℝ = 0 := by rw [hat, real_inner_smul_right, pa, mul_zero]
  have h2 : ⟪p, hat c⟫_ℝ = 0 := by rw [hat, real_inner_smul_right, pc, mul_zero]
  rw [h1, h2, zero_smul, zero_smul, zero_add, add_zero] at h
  exact ⟨⟪p, hat b⟫_ℝ * ‖b‖⁻¹, by rw [mul_smul]; exact h⟩

theorem gadgetNotOrth : GadgetNotOrth := by
  rintro V G x hx p q ⟨a, b, c, a', b', d, g⟩ h0
  have o := fun {v w} (h : G.Adj v w) => hx.orth v w h
  have n := hx.ne_zero
  have t := thales_of_orth (n a) (n b) (n c) (o g.ab) (o g.ac) (o g.bc) (o g.pa) (o g.qb)
  rw [h0, zero_mul] at t
  have hd := g.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at hd
  rcases mul_eq_zero.1 t with t | t
  · obtain ⟨r, hr⟩ := third_of_frame (n a) (n b) (n c) (o g.ab) (o g.ac) (o g.bc) (o g.pa)
      ((real_inner_comm _ _).trans t)
    exact hx.not_parallel b p (Ne.symm hd.1.2.2.1) r hr
  · obtain ⟨r, hr⟩ := third_of_frame (n b) (n a) (n c) (o g.ab.symm) (o g.bc) (o g.ac) (o g.qb)
      ((real_inner_comm _ _).trans t)
    exact hx.not_parallel a q (Ne.symm hd.2.1.1) r hr

/-- Two lines with `cos² = 1/9` are two body diagonals of a cube. -/
theorem two_diagonals {p q : E} (hp : p ≠ 0) (hq : q ≠ 0) (h : csq p q = 1 / 9) :
    ∃ U : E ≃ₗᵢ[ℝ] E, On U p (1, 1, 1) ∧ On U q (-1, 1, 1) := by
  -- unit vectors with inner product 1/3
  obtain ⟨ε, hε, he⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ⟪hat p, ε • hat q⟫_ℝ = 1 / 3 := by
    rw [csq_hat] at h
    have : (⟪hat p, hat q⟫_ℝ - 1 / 3) * (⟪hat p, hat q⟫_ℝ + 1 / 3) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact ⟨1, .inl rfl, by rw [one_smul]; linarith⟩
    · exact ⟨-1, .inr rfl, by rw [neg_one_smul, inner_neg_right]; linarith⟩
  set u := hat p with hu
  set v := ε • hat q with hv
  have nu : ‖u‖ = 1 := hat_norm hp
  have nv : ‖v‖ = 1 := by rcases hε with h | h <;> simp [hv, h, hat_norm hq]
  have uu := inner_self_one nu
  have vv := inner_self_one nv
  have vu := (real_inner_comm u v).trans he
  set m := cross u v
  have um : ⟪u, m⟫_ℝ = 0 := inner_cross_left u v
  have vm : ⟪v, m⟫_ℝ = 0 := inner_cross_right u v
  have mu := (real_inner_comm u m).trans um
  have mv := (real_inner_comm v m).trans vm
  have mm : ⟪m, m⟫_ℝ = 8 / 9 := by
    have : ⟪m, m⟫_ℝ = ⟪u, u⟫_ℝ * ⟪v, v⟫_ℝ - ⟪u, v⟫_ℝ ^ 2 := by
      simp only [inner_eq, m, cross0, cross1, cross2]; ring
    rw [this, uu, vv, he]; norm_num
  have s3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  let t : Fin 4 → E := ![u, v, (1 / 2 : ℝ) • (u - v) + (√3 / 2) • m, (1 / 2 : ℝ) • (u - v) - (√3 / 2) • m]
  have n1 : ∀ w : E, ⟪w, w⟫_ℝ = 1 → ‖w‖ = 1 := fun w hw => by
    rw [real_inner_self_eq_norm_sq] at hw
    nlinarith [norm_nonneg w]
  obtain ⟨U, hU⟩ := frame_gram (t := t)
    (by
      intro i
      fin_cases i
      · exact nu
      · exact nv
      all_goals
        apply n1
        simp only [t, Fin.reduceFinMk, Matrix.cons_val, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
          real_inner_smul_left, real_inner_smul_right, uu, vv, vu, he, um, vm, mu, mv, mm]
        nlinarith [s3])
    he
    (by simp only [t, Matrix.cons_val, inner_add_right, inner_sub_right, real_inner_smul_right, uu, he, um]; norm_num)
    (by simp only [t, Matrix.cons_val, inner_sub_right, real_inner_smul_right, uu, he, um]; norm_num)
    (by simp only [t, Matrix.cons_val, inner_add_right, inner_sub_right, real_inner_smul_right, vv, vu, vm]; norm_num)
    (by simp only [t, Matrix.cons_val, inner_sub_right, real_inner_smul_right, vv, vu, vm]; norm_num)
    (by
      simp only [t, Matrix.cons_val, inner_add_left, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, uu, vv, vu, he, um, vm, mu, mv, mm]
      nlinarith [s3])
  have h0 : u = (√3)⁻¹ • U (toE (1, 1, 1)) := hU 0
  have h1 : v = (√3)⁻¹ • U (toE (-1, 1, 1)) := hU 1
  have back : ∀ {w : E}, w ≠ 0 → w = ‖w‖ • hat w := fun {w} hw => by
    rw [hat, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), one_smul]
  have hq' : hat q = ε • v := by
    rw [hv, smul_smul]; rcases hε with h | h <;> simp [h]
  refine ⟨U, ⟨‖p‖ * (√3)⁻¹, ?_⟩, ⟨‖q‖ * ε * (√3)⁻¹, ?_⟩⟩
  · rw [mul_smul, ← h0]; exact back hp
  · rw [mul_smul, ← h1, mul_smul, ← hq']; exact back hq

theorem to_signed {U : E ≃ₗᵢ[ℝ] E} {σ : Equiv.Perm (Fin 3)} {s : Fin 3 → Bool} {v : E}
    {z w : ℤ × ℤ × ℤ} (h : act σ s z = w) (hv : On U v w) : On ((signed σ s).trans U) v z :=
  on_signed.2 (h ▸ hv)

theorem of_signed {U : E ≃ₗᵢ[ℝ] E} {σ : Equiv.Perm (Fin 3)} {s : Fin 3 → Bool} {v : E}
    {z w : ℤ × ℤ × ℤ} (h : act σ s z = w) (hv : On ((signed σ s).trans U) v z) : On U v w :=
  h ▸ on_signed.1 hv

/-- Exchanging the axes 1 and 2 exchanges the roles of the two bases. -/
theorem six_swap {U : E ≃ₗᵢ[ℝ] E} {c a b d a' b' : E} (h : Six U d a' b' c a b) :
    Six ((signed (Equiv.swap 1 2) fun _ => false).trans U) c a b d a' b' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨to_signed (by decide) h4, to_signed (by decide) h5, to_signed (by decide) h6,
    to_signed (by decide) h1, to_signed (by decide) h2, to_signed (by decide) h3⟩

theorem gadgetEqual : GadgetEqual := by
  intro V G x hx p q a b c a' b' d g h
  obtain ⟨U, hp, hq⟩ := two_diagonals (hx.ne_zero p) (hx.ne_zero q) h
  rcases six_of hx g hp hq with ⟨h1, h2, h3, h4, h5, h6⟩ | hs
  · exact ⟨U, hp, hq, h1, h2, h3, h4, h5, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := six_swap hs
    exact ⟨_, to_signed (by decide) hp, to_signed (by decide) hq, h1, h2, h3, h4, h5, h6⟩

theorem gadgetUnique : GadgetUnique := by
  intro V G x hx p q a b c a' b' d a₂ b₂ c₂ a₂' b₂' d₂ g g₂ h
  have ho := orthogonal_of hx
  obtain ⟨U, hp, hq, h1, h2, h3, h4, h5, h6⟩ := gadgetEqual G x ho p q a b c a' b' d g h
  rcases six_of ho g₂ hp hq with ⟨k1, k2, k3, k4, k5, k6⟩ | ⟨k1, k2, k3, k4, k5, k6⟩
  · rw [same_line hx h1 k1, same_line hx h2 k2, same_line hx h3 k3, same_line hx h4 k4,
      same_line hx h5 k5, same_line hx h6 k6]
    exact ⟨rfl, rfl⟩
  · rw [same_line hx h1 k1, same_line hx h2 k2, same_line hx h3 k3, same_line hx h4 k4,
      same_line hx h5 k5, same_line hx h6 k6]
    refine ⟨Set.pair_comm _ _, ?_⟩
    ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-! ### Item 2 -/

/-- In a copy the inner rays of every gadget between two body diagonals are among the nine. -/
theorem inner_lines (hx : Orthogonal G x) {U : E ≃ₗᵢ[ℝ] E} {p q a b c a' b' d : V} {i j : Fin 4}
    (hij : i ≠ j) (hp : On U (x p) (cube (diag i))) (hq : On U (x q) (cube (diag j)))
    (g : Gadget G p q a b c a' b' d) :
    ∀ v ∈ [a, b, c, a', b', d], ∃ l : Fin 13, l.val < 9 ∧ On U (x v) (cube l) := by
  obtain ⟨σ, s, h1, h2, h3⟩ := symmetry i j hij
  have hp' := on_signed.2 (on_neg (by rcases h1 with h | h
                                      · exact .inl h
                                      · exact .inr h) hp)
  have hq' := on_signed.2 (on_neg (by rcases h2 with h | h
                                      · exact .inl h
                                      · exact .inr h) hq)
  have key : ∀ k : Fin 13, k.val < 9 → ∀ v, On ((signed σ s).trans U) (x v) (cube k) →
      ∃ l : Fin 13, l.val < 9 ∧ On U (x v) (cube l) := by
    intro k hk v hv
    obtain ⟨l, hl, h⟩ := h3 k hk
    exact ⟨l, hl, on_neg h (on_signed.1 hv)⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases six_of hx g hp' hq' with ⟨k1, k2, k3, k4, k5, k6⟩ | ⟨k1, k2, k3, k4, k5, k6⟩ <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact key 1 (by decide) _ (by assumption)
    | exact key 2 (by decide) _ (by assumption)
    | exact key 5 (by decide) _ (by assumption)
    | exact key 6 (by decide) _ (by assumption)
    | exact key 7 (by decide) _ (by assumption)
    | exact key 8 (by decide) _ (by assumption)

theorem inner_in_copy (hx : IsEmbedding G x) {f : Fin 13 → V} {U : E ≃ₗᵢ[ℝ] E} (hc : Copy x f U)
    {p q a b c a' b' d : V} {i j : Fin 4} (hij : i ≠ j) (hp : p = f (diag i)) (hq : q = f (diag j))
    (g : Gadget G p q a b c a' b' d) :
    ∀ v ∈ [a, b, c, a', b', d], ∃ l : Fin 13, l.val < 9 ∧ v = f l := by
  intro v hv
  obtain ⟨l, hl, h⟩ := inner_lines (orthogonal_of hx) hij (hp ▸ hc _) (hq ▸ hc _) g v hv
  exact ⟨l, hl, same_line hx h (hc l)⟩

/-- Four rays with `cos² ≤ 1/9`, gadgets for the pairs 01 and 02: the thirteen lines are there. -/
theorem copy_of (hx : Orthogonal G x) {t : Fin 4 → V}
    (h : ∀ i j, i ≠ j → csq (x (t i)) (x (t j)) ≤ 1 / 9) (g1 : IsGadgetPair G (t 0) (t 1))
    (g2 : IsGadgetPair G (t 0) (t 2)) : ∃ f U, Copy x f U ∧ ∀ i, f (diag i) = t i := by
  obtain ⟨U, hU⟩ := cube_of_le (y := fun i => x (t i)) (fun i => hx.ne_zero _) h
  have ht : ∀ i, On U (x (t i)) (cube (diag i)) := fun i => by
    obtain ⟨r, -, hr⟩ := hU i; exact ⟨r, hr⟩
  obtain ⟨a, b, c, a', b', d, g1⟩ := g1
  obtain ⟨a₂, b₂, c₂, a₂', b₂', d₂, g2⟩ := g2
  have k1 : (∃ v, On U (x v) (0, 1, 0)) ∧ (∃ v, On U (x v) (1, 0, -1)) ∧ (∃ v, On U (x v) (1, 0, 1)) ∧
      (∃ v, On U (x v) (0, 0, 1)) ∧ (∃ v, On U (x v) (1, -1, 0)) ∧ ∃ v, On U (x v) (1, 1, 0) := by
    rcases six_of hx g1 (ht 0) (ht 1) with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ <;>
    exact ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩, ⟨_, h6⟩⟩
  have k2 : (∃ v, On U (x v) (1, 0, 0)) ∧ (∃ v, On U (x v) (0, 1, -1)) ∧ ∃ v, On U (x v) (0, 1, 1) := by
    have hp : On ((signed (Equiv.swap 0 1) fun _ => false).trans U) (x (t 0)) (1, 1, 1) :=
      to_signed (w := (1, 1, 1)) (by decide) (ht 0)
    have hq : On ((signed (Equiv.swap 0 1) fun _ => false).trans U) (x (t 2)) (-1, 1, 1) :=
      to_signed (w := (1, -1, 1)) (by decide) (ht 2)
    rcases six_of hx g2 hp hq with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ <;>
    exact ⟨⟨_, of_signed (by decide) h1⟩, ⟨_, of_signed (by decide) h2⟩, ⟨_, of_signed (by decide) h3⟩⟩
  obtain ⟨⟨v1, h1⟩, ⟨v6, h6⟩, ⟨v5, h5⟩, ⟨v2, h2⟩, ⟨v8, h8⟩, ⟨v7, h7⟩⟩ := k1
  obtain ⟨⟨v0, h0⟩, ⟨v4, h4⟩, ⟨v3, h3⟩⟩ := k2
  refine ⟨![v0, v1, v2, v3, v4, v5, v6, v7, v8, t 0, t 1, t 2, t 3], U, fun i => ?_, fun i => ?_⟩
  · fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact ht 0
    · exact ht 1
    · exact ht 2
    · exact ht 3
  · fin_cases i <;> rfl

theorem fours_ninth (hx : Orthogonal G x) {t : Fin 4 → V} (h : ∀ i j, i ≠ j → Short G (t i) (t j)) :
    ∀ i j, i ≠ j → csq (x (t i)) (x (t j)) = 1 / 9 := by
  obtain ⟨U, hU⟩ := cube_of_le (y := fun i => x (t i)) (fun i => hx.ne_zero _)
    (fun i j hij => gadgetBound G x hx _ _ (h i j hij))
  have ht : ∀ i, On U (x (t i)) (cube (diag i)) := fun i => by
    obtain ⟨r, -, hr⟩ := hU i; exact ⟨r, hr⟩
  exact fun i j hij => csq_diag (hx.ne_zero _) (hx.ne_zero _) (ht i) (ht j) hij

theorem not_adj_of_ninth (hx : Orthogonal G x) {v w : V} (h : csq (x v) (x w) = 1 / 9) : ¬G.Adj v w :=
  fun ha => by rw [csq_orth (hx.orth _ _ ha)] at h; norm_num at h

theorem fourShort : FourShort := by
  intro V G x hx t h
  have ho := orthogonal_of hx
  have h9 := fours_ninth ho h
  have hn := fun i j hij => not_adj_of_ninth ho (h9 i j hij)
  obtain ⟨f, U, hc, hf⟩ := copy_of ho (fun i j hij => (h9 i j hij).le)
    ((h 0 1 (by decide)).resolve_left (hn 0 1 (by decide)))
    ((h 0 2 (by decide)).resolve_left (hn 0 2 (by decide)))
  exact ⟨f, U, hc, hf, fun i j hij => ⟨h9 i j hij, hn i j hij⟩,
    fun i j hij a b c a' b' d g => inner_in_copy hx hc hij (hf i).symm (hf j).symm g⟩

theorem noOrthogonalPair : NoOrthogonalPair := by
  intro V G x hx t h i j hij h0
  have := fours_ninth hx h i j hij
  rw [csq_orth h0] at this; norm_num at this

/-- Inner rays `a, b, c, a', b', d` of a gadget for two body diagonals. -/
def wit : Fin 4 → Fin 4 → Fin 6 → Fin 13 :=
  ![![![0, 0, 0, 0, 0, 0], ![6, 5, 1, 8, 7, 2], ![4, 3, 0, 8, 7, 2], ![4, 3, 0, 6, 5, 1] ],
    ![![5, 6, 1, 7, 8, 2], ![0, 0, 0, 0, 0, 0], ![4, 3, 0, 5, 6, 1], ![4, 3, 0, 7, 8, 2] ],
    ![![3, 4, 0, 7, 8, 2], ![3, 4, 0, 6, 5, 1], ![0, 0, 0, 0, 0, 0], ![6, 5, 1, 7, 8, 2] ],
    ![![3, 4, 0, 5, 6, 1], ![3, 4, 0, 8, 7, 2], ![5, 6, 1, 8, 7, 2], ![0, 0, 0, 0, 0, 0] ] ]

theorem wit_ok : ∀ i j : Fin 4, i ≠ j → Gadget (graphZ cube) (diag i) (diag j) (wit i j 0) (wit i j 1)
    (wit i j 2) (wit i j 3) (wit i j 4) (wit i j 5) := by
  have : ∀ i j : Fin 4, i ≠ j → (graphZ cube).Adj (diag i) (wit i j 0) ∧
    (graphZ cube).Adj (diag j) (wit i j 1) ∧ (graphZ cube).Adj (wit i j 0) (wit i j 1) ∧
    (graphZ cube).Adj (wit i j 0) (wit i j 2) ∧ (graphZ cube).Adj (wit i j 1) (wit i j 2) ∧
    (graphZ cube).Adj (diag i) (wit i j 3) ∧ (graphZ cube).Adj (diag j) (wit i j 4) ∧
    (graphZ cube).Adj (wit i j 3) (wit i j 4) ∧ (graphZ cube).Adj (wit i j 3) (wit i j 5) ∧
    (graphZ cube).Adj (wit i j 4) (wit i j 5) ∧ (graphZ cube).Adj (wit i j 2) (wit i j 5) ∧
    [diag i, diag j, wit i j 0, wit i j 1, wit i j 2, wit i j 3, wit i j 4, wit i j 5].Nodup := by
    decide +kernel
  intro i j hij
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := this i j hij
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

theorem wit_all : ∀ k : Fin 13, (∃ i, k = diag i) ∨ ∃ i j, i ≠ j ∧ ∃ l, k = wit i j l := by
  decide +kernel

theorem Gadget.map {W : Type} {H : SimpleGraph W} {f : V → W} (hf : Function.Injective f)
    (h : ∀ v w, G.Adj v w → H.Adj (f v) (f w)) {p q a b c a' b' d : V}
    (g : Gadget G p q a b c a' b' d) : Gadget H (f p) (f q) (f a) (f b) (f c) (f a') (f b') (f d) :=
  ⟨h _ _ g.pa, h _ _ g.qb, h _ _ g.ab, h _ _ g.ac, h _ _ g.bc, h _ _ g.pa', h _ _ g.qb', h _ _ g.ab',
    h _ _ g.ad, h _ _ g.bd, h _ _ g.cd, g.nodup.map hf⟩

theorem cube_ne : ∀ k l : Fin 13, k ≠ l → dotZ (cube k) (cube l) ^ 2 <
    dotZ (cube k) (cube k) * dotZ (cube l) (cube l) := by decide +kernel

theorem Copy.inj {f : Fin 13 → V} {U : E ≃ₗᵢ[ℝ] E} (hc : Copy x f U) (h0 : ∀ v, x v ≠ 0) :
    Function.Injective f := by
  intro k l h
  by_contra hne
  have h1 := csq_on (h0 _) (h0 _) (hc k) (hc l)
  have h2 := csq_on (h0 (f k)) (h0 (f k)) (hc k) (hc k)
  have h3 := cube_ne k l hne
  have hs : csq (x (f k)) (x (f k)) = 1 := by
    rw [csq, real_inner_self_eq_norm_sq]
    have := norm_ne_zero_iff.2 (h0 (f k))
    field_simp
  rw [← h, hs] at h1
  have h3' : ((dotZ (cube k) (cube l) : ℤ) : ℝ) ^ 2 < dotZ (cube k) (cube k) * dotZ (cube l) (cube l) := by
    exact_mod_cast h3
  have pos : (0 : ℝ) < dotZ (cube k) (cube k) * dotZ (cube l) (cube l) := (sq_nonneg _).trans_lt h3'
  rw [eq_div_iff pos.ne'] at h1
  linarith

theorem Copy.inner_eq_zero {f : Fin 13 → V} {U : E ≃ₗᵢ[ℝ] E} (hc : Copy x f U) (h0 : ∀ v, x v ≠ 0)
    (k l : Fin 13) : ⟪x (f k), x (f l)⟫_ℝ = 0 ↔ dotZ (cube k) (cube l) = 0 := by
  obtain ⟨r, hr, h1⟩ := on_ne (h0 _) (hc k)
  obtain ⟨s, hs, h2⟩ := on_ne (h0 _) (hc l)
  rw [inner_on h1 h2]
  simp [hr, hs]

/-- In a copy every two body diagonals have a gadget, all right angles counted. -/
theorem Copy.gadget {f : Fin 13 → V} {U : E ≃ₗᵢ[ℝ] E} (hc : Copy x f U) (h0 : ∀ v, x v ≠ 0)
    {i j : Fin 4} (hij : i ≠ j) : Gadget (orthGraph x) (f (diag i)) (f (diag j)) (f (wit i j 0))
      (f (wit i j 1)) (f (wit i j 2)) (f (wit i j 3)) (f (wit i j 4)) (f (wit i j 5)) :=
  (wit_ok i j hij).map (G := graphZ cube) (H := orthGraph x) (hc.inj h0) fun k l h =>
    ⟨fun e => h.1 (hc.inj h0 e), (hc.inner_eq_zero h0 k l).2 h.2⟩

theorem diag_inj : Function.Injective diag := by decide

theorem shortFour_iff (hx : IsEmbedding (orthGraph x) x) (K : Set V) :
    ShortFour (orthGraph x) K ↔ ∃ W, IsYuOh x K W := by
  constructor
  · rintro ⟨t, -, rfl, h⟩
    obtain ⟨f, U, hc, hf, -⟩ := fourShort _ x hx t h
    exact ⟨_, f, U, hc, by congr 1; exact funext fun i => (hf i).symm, rfl⟩
  · rintro ⟨W, f, U, hc, rfl, rfl⟩
    exact ⟨f ∘ diag, (hc.inj hx.ne_zero).comp diag_inj, rfl,
      fun i j hij => .inr ⟨_, _, _, _, _, _, hc.gadget hx.ne_zero hij⟩⟩

theorem copy_sub (hx : IsEmbedding (orthGraph x) x) {K W W' : Set V} (h : IsYuOh x K W)
    (h' : IsYuOh x K W') : W' ⊆ W := by
  obtain ⟨f, U, hc, hK, rfl⟩ := h
  obtain ⟨f', U', hc', hK', rfl⟩ := h'
  have hd : ∀ i, ∃ i', f' (diag i) = f (diag i') := fun i => by
    have : f' (diag i) ∈ K := hK' ▸ ⟨i, rfl⟩
    rw [hK] at this
    obtain ⟨i', h⟩ := this
    exact ⟨i', h.symm⟩
  rintro _ ⟨k, rfl⟩
  rcases wit_all k with ⟨i, rfl⟩ | ⟨i, j, hij, l, rfl⟩
  · obtain ⟨i', h⟩ := hd i; exact ⟨_, h.symm⟩
  · obtain ⟨i', hi⟩ := hd i
    obtain ⟨j', hj⟩ := hd j
    have hne : i' ≠ j' := by
      rintro rfl
      exact hij (diag_inj (hc'.inj hx.ne_zero (hi.trans hj.symm)))
    obtain ⟨m, -, hm⟩ := inner_in_copy hx hc hne hi hj (hc'.gadget hx.ne_zero hij) (f' (wit i j l))
      (by fin_cases l <;> simp)
    exact ⟨m, hm.symm⟩

theorem degree_diag : ∀ k : Fin 13,
    (Finset.univ.filter fun l => dotZ (cube k) (cube l) = 0).card = 3 ↔ ∃ i, k = diag i := by
  decide +kernel

theorem diag_of_set (h0 : ∀ v, x v ≠ 0) {K W : Set V} (h : IsYuOh x K W) :
    K = {v ∈ W | {w ∈ W | ⟪x v, x w⟫_ℝ = 0}.ncard = 3} := by
  obtain ⟨f, U, hc, rfl, rfl⟩ := h
  have hd : ∀ k, {w ∈ Set.range f | ⟪x (f k), x w⟫_ℝ = 0}.ncard =
      (Finset.univ.filter fun l => dotZ (cube k) (cube l) = 0).card := by
    intro k
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (hc.inj h0)]
    congr 1
    ext w
    constructor
    · rintro ⟨⟨l, rfl⟩, h⟩
      exact ⟨l, by simpa using (hc.inner_eq_zero h0 k l).1 h, rfl⟩
    · rintro ⟨l, h, rfl⟩
      exact ⟨⟨l, rfl⟩, (hc.inner_eq_zero h0 k l).2 (by simpa using h)⟩
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⟨_, rfl⟩, by rw [Function.comp_apply, hd]; exact (degree_diag _).2 ⟨i, rfl⟩⟩
  · rintro ⟨⟨k, rfl⟩, h⟩
    rw [hd] at h
    obtain ⟨i, rfl⟩ := (degree_diag _).1 h
    exact ⟨i, rfl⟩

theorem bijection : Bijection := by
  intro V x hx
  have hW : ∀ K : {K : Set V // ShortFour (orthGraph x) K}, ∃ W, IsYuOh x K.1 W :=
    fun K => (shortFour_iff hx K.1).1 K.2
  choose φ hφ using hW
  refine ⟨Equiv.ofBijective (fun K => ⟨φ K, K.1, hφ K⟩) ⟨fun K K' h => ?_, fun W => ?_⟩, hφ⟩
  · have h' : φ K = φ K' := congrArg Subtype.val h
    apply Subtype.ext
    rw [diag_of_set hx.ne_zero (hφ K), diag_of_set hx.ne_zero (hφ K'), h']
  · obtain ⟨W, K, hK⟩ := W
    refine ⟨⟨K, (shortFour_iff hx K).2 ⟨W, hK⟩⟩, Subtype.ext ?_⟩
    have h := hφ ⟨K, (shortFour_iff hx K).2 ⟨W, hK⟩⟩
    exact (copy_sub hx hK h).antisymm (copy_sub hx h hK)

end YuOh
