import RepairPaths.Repair
import RepairPaths.Short

/-! # The missed base as a frame, and three more bases (075c, section 2) -/

open scoped InnerProductSpace
open TriangleRules Cutting SixResidual TwelveInterior

namespace RepairPaths

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {S : Set V} {F : Fin 3 → V}

namespace OneMissed

lemma orth (h : OneMissed x T S F) {i j : Fin 3} (hij : i ≠ j) : ⟪x (F i), x (F j)⟫_ℝ = 0 := by
  obtain ⟨t, ht, m⟩ := h.listed
  exact (h.bases t ht).2.2 _ ((m _).2 ⟨i, rfl⟩) _ ((m _).2 ⟨j, rfl⟩) (h.injective.ne hij)

lemma tri (h : OneMissed x T S F) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : Tri (x (F i)) (x (F j)) (x (F k)) :=
  ⟨h.rays.ne_zero _, h.rays.ne_zero _, h.rays.ne_zero _, h.orth ij, h.orth ik, h.orth jk⟩

lemma not_repairable (h : OneMissed x T S F) (i : Fin 3) : ¬Repairable x T S (F i) := by
  rintro ⟨c, ⟨h1, h2⟩, -⟩
  obtain ⟨t, ht, hm⟩ := h.uncolourable c h1
  obtain ⟨v, hv, hc⟩ := h2 t ht
  exact hm v hv hc

/-- There is a path at every axis. -/
theorem exists_path (h : OneMissed x T S F) (i : Fin 3) : Nonempty (Path x T S (F i)) :=
  RepairPaths.exists_path h.rays h.bases h.indep (fun t ht hm => h.only t ht hm i) (h.not_repairable i)

lemma blocker_exists (h : OneMissed x T S F) (i : Fin 3) : ∃ y, y ∈ blockers x S (F i) :=
  (h.exists_path i).elim fun p => ⟨_, (p.step 0 p.pos).blocker⟩

/-- A blocker of one axis is at a right angle to no other axis. -/
lemma blocker_ne (h : OneMissed x T S F) {i j : Fin 3} (hij : i ≠ j) {y : V} (hy : y ∈ blockers x S (F i)) : ⟪x (F j), x y⟫_ℝ ≠ 0 := by
  intro e
  obtain ⟨k, ik, jk⟩ : ∃ k, i ≠ k ∧ j ≠ k := (by decide : ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k) i j
  have : y = F k := (h.tri hij ik jk).third h.rays hy.2 e
  exact h.missed k (this ▸ hy.1)

/-- Signs of the axes for which every blocker has two coordinates of the same sign. -/
lemma signs (h : OneMissed x T S F) {o : V → ℝ} (ho : ∀ u ∈ S, ∀ v ∈ S, 0 < o u * o v * ⟪x u, x v⟫_ℝ) :
    ∃ s : Fin 3 → ℝ, (∀ j, s j ≠ 0) ∧ ∀ i j, i ≠ j → ∀ u ∈ blockers x S (F i), 0 < s j * (o u * ⟪x (F j), x u⟫_ℝ) := by
  choose y hy using h.blocker_exists
  have o0 : ∀ u ∈ S, o u ≠ 0 := fun u hu e => by have := ho u hu u hu; rw [e] at this; simp at this
  have key : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ u ∈ blockers x S (F i), ∀ v ∈ blockers x S (F k),
      0 < (o u * ⟪x (F j), x u⟫_ℝ) * (o v * ⟪x (F j), x v⟫_ℝ) := by
    intro i j k ij ik jk u hu v hv
    have e := (h.tri ij ik jk).parseval (x u) (x v)
    rw [hu.2, hv.2] at e
    simp only [zero_mul, mul_zero, zero_div, zero_add, add_zero] at e
    have p := ho u hu.1 v hv.1
    have jj := ip_pos (h.rays.ne_zero (F j))
    rw [e] at p
    have : (o u * ⟪x (F j), x u⟫_ℝ) * (o v * ⟪x (F j), x v⟫_ℝ) =
        o u * o v * (⟪x (F j), x u⟫_ℝ * ⟪x (F j), x v⟫_ℝ / ⟪x (F j), x (F j)⟫_ℝ) * ⟪x (F j), x (F j)⟫_ℝ := by field_simp
    rw [this]; exact mul_pos p jj
  refine ⟨fun j => o (y (j + 1)) * ⟪x (F j), x (y (j + 1))⟫_ℝ, fun j => mul_ne_zero (o0 _ (hy _).1) (h.blocker_ne (by omega) (hy _)), ?_⟩
  intro i j ij u hu
  dsimp only
  have h1 := key (j + 1) j (j + 2) (by omega) (by omega) (by omega) _ (hy (j + 1))
  rcases (by omega : i = j + 1 ∨ i = j + 2) with rfl | rfl
  · have a := h1 _ (hy (j + 2))
    have b := key (j + 1) j (j + 2) (by omega) (by omega) (by omega) u hu _ (hy (j + 2))
    set A := o (y (j + 1)) * ⟪x (F j), x (y (j + 1))⟫_ℝ
    set B := o (y (j + 2)) * ⟪x (F j), x (y (j + 2))⟫_ℝ
    set C := o u * ⟪x (F j), x u⟫_ℝ
    have : 0 < (A * C) * (B * B) := by have := mul_pos a b; linarith [show A * B * (C * B) = A * C * (B * B) by ring]
    exact pos_of_mul_pos_left this (mul_self_nonneg B)
  · exact h1 u hu

/-- The frame of the missed base, with signs for which every blocker has two coordinates of the same sign. -/
theorem frame (h : OneMissed x T S F) : ∃ (e : Fin 3 → E) (r : Fin 3 → ℝ), Orthonormal ℝ e ∧ (∀ j, r j ≠ 0 ∧ e j = r j • x (F j)) ∧
    ∀ i, ∀ u ∈ blockers x S (F i), ∀ j k, j ≠ i → k ≠ i → 0 < coords e (x u) j * coords e (x u) k := by
  obtain ⟨o, ho⟩ := h.positive
  obtain ⟨s, s0, hs⟩ := h.signs ho
  have n0 : ∀ j, s j • x (F j) ≠ 0 := fun j => smul_ne_zero (s0 j) (h.rays.ne_zero _)
  have n1 : ∀ j, 0 < ‖s j • x (F j)‖⁻¹ := fun j => inv_pos.2 (norm_pos_iff.2 (n0 j))
  refine ⟨fun j => ‖s j • x (F j)‖⁻¹ • (s j • x (F j)), fun j => ‖s j • x (F j)‖⁻¹ * s j, ⟨fun j => ?_, fun i j hij => ?_⟩,
    fun j => ⟨mul_ne_zero (n1 j).ne' (s0 j), by rw [mul_smul]⟩, fun i u hu j k hj hk => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (n0 j))]
  · simp only [inner_smul_left, inner_smul_right, h.orth hij, mul_zero]
  · have ou : 0 < o u ^ 2 := by
      have := ho u hu.1 u hu.1
      have : o u ≠ 0 := fun e => by rw [e] at this; simp at this
      positivity
    have := mul_pos (mul_pos (n1 j) (hs i j hj.symm u hu)) (mul_pos (n1 k) (hs i k hk.symm u hu))
    simp only [coords, inner_smul_left, RCLike.conj_to_real]
    refine pos_of_mul_pos_left (b := o u ^ 2) ?_ ou.le
    convert this using 1; ring

end OneMissed

lemma mem_away {t : Finset V} : t ∈ away T F ↔ t ∈ T ∧ ∀ i, F i ∉ t := by classical simp [away]

/-- The finite step: `M` octants that are absent from some interior base, `N` planes with a side base of negative sign. -/
lemma octants : ∀ (M : Finset (Fin 4)) (N : Finset (Fin 3)), (∀ i j : Fin 3, j ≠ i → i.succ ∈ M ∨ j ∈ N) →
    3 ≤ M.card + N.card ∧ (M.card + N.card = 3 → (∀ i : Fin 3, i.succ ∈ M) ∨ ∀ i, i ∈ N) := by
  decide +kernel

/-- The kinds of the bases away from `F`, in a frame with signs: `.inl q`: three interior rays, none in the octant `q`; `.inr (i, b)`:
one ray in the plane `i`, whose two other coordinates have the same sign if and only if `b = false`. -/
structure Kinds (x : V → E) (T : Finset (Finset V)) (S : Set V) (F : Fin 3 → V) (e : Fin 3 → E) (w : Finset V → Fin 4 ⊕ (Fin 3 × Bool)) :
    Prop where
  orthonormal : Orthonormal ℝ e
  axis : ∀ j, ∃ r : ℝ, r ≠ 0 ∧ e j = r • x (F j)
  selected : ∀ i, ∀ u ∈ blockers x S (F i), ∀ j k, j ≠ i → k ≠ i → 0 < coords e (x u) j * coords e (x u) k
  kind : ∀ t ∈ away T F, ∃ p : Fin 3 → V, Function.Injective p ∧ (∀ v, v ∈ t ↔ ∃ j, v = p j) ∧ HasKind (fun j => coords e (x (p j))) (w t)

theorem OneMissed.kinds (h : OneMissed x T S F) : ∃ e w, Kinds x T S F e w ∧
    (∀ i j : Fin 3, j ≠ i → (∃ t ∈ away T F, w t = .inl i.succ) ∨ ∃ t ∈ away T F, w t = .inr (j, true)) := by
  classical
  obtain ⟨e, r, he, hr, hs⟩ := h.frame
  have line : ∀ i v, OnLine x (e i) v ↔ v = F i := by
    intro i v
    constructor
    · rintro ⟨c, hc⟩
      exact par_eq h.rays (r := c * r i) (by rw [hc, (hr i).2, smul_smul])
    · rintro rfl
      exact ⟨(r i)⁻¹, by rw [(hr i).2, smul_smul, inv_mul_cancel₀ (hr i).1, one_smul]⟩
  have res : ∀ t, t ∈ residual x T e ↔ t ∈ away T F := by
    intro t
    rw [mem_residual, mem_away]
    refine and_congr_right fun _ => ⟨fun h1 i hi => h1 _ hi i ((line _ _).2 rfl), fun h1 v hv i h2 => ?_⟩
    rw [line] at h2; exact h1 i (h2 ▸ hv)
  have ex : ∀ t : Finset V, ∃ (p : Fin 3 → V) (w : Fin 4 ⊕ (Fin 3 × Bool)), t ∈ away T F → Function.Injective p ∧
      (∀ v, v ∈ t ↔ ∃ j, v = p j) ∧ HasKind (fun j => coords e (x (p j))) w := by
    intro t
    by_cases ht : t ∈ away T F
    · obtain ⟨p, p1, p2, p3⟩ := exists_enum (h.bases t (mem_away.1 ht).1).1
      obtain ⟨w, hw⟩ := residual_kind h.bases he ((res t).2 ht) p1 p2
      exact ⟨p, w, fun _ => ⟨p1, fun v => ⟨p3 v, fun ⟨j, hj⟩ => hj ▸ p2 j⟩, hw⟩⟩
    · exact ⟨fun _ => F 0, .inl 0, fun h' => absurd h' ht⟩
  choose p w hw using ex
  refine ⟨e, w, ⟨he, fun j => ⟨r j, hr j⟩, hs, fun t ht => ⟨p t, hw t ht⟩⟩, fun i j hij => ?_⟩
  have hn := residual_not h.bases h.uncolourable he (R := away T F)
    (fun t ht => ⟨t, (res t).1 ht, fun v hv => ⟨v, hv, 1, (one_smul _ _).symm⟩⟩) (fun k => p k.1) fun k j => ((hw k.1 k.2).2.1 _).2 ⟨j, rfl⟩
  have hb := SixResidual.blockers (w := fun k : away T F => w k.1) (fun k => (hw k.1 k.2).2.2) hn i.succ j
  have hp : SixResidual.pos i.succ j = false := by clear hb; revert i j; decide
  rw [hp] at hb
  rcases hb with ⟨k, hk⟩ | ⟨k, hk⟩
  exacts [Or.inl ⟨k.1, k.2, hk⟩, Or.inr ⟨k.1, k.2, hk⟩]

/-- A base with a selected ray in the plane `i` has the kind `(i, positive)`. -/
lemma Kinds.side {e : Fin 3 → E} {w : Finset V → Fin 4 ⊕ (Fin 3 × Bool)} (k : Kinds x T S F e w) {t : Finset V} (ht : t ∈ away T F)
    {i : Fin 3} {y : V} (hy : y ∈ t) (hb : y ∈ blockers x S (F i)) : w t = .inr (i, false) := by
  obtain ⟨p, -, p2, hw⟩ := k.kind t ht
  obtain ⟨m, rfl⟩ := (p2 y).1 hy
  have y0 : coords e (x (p m)) i = 0 := by
    obtain ⟨r, -, hr⟩ := k.axis i
    simp only [coords, hr, inner_smul_left, hb.2, mul_zero]
  rcases hk : w t with q | ⟨i', b⟩
  · -- three interior rays
    exfalso
    rw [hk] at hw
    obtain ⟨ho, hq⟩ := hw
    obtain ⟨q1, q2, q3, h1, h2, h3, n12, n13, n23⟩ : ∃ q1 q2 q3 : Fin 4, q1 ≠ q ∧ q2 ≠ q ∧ q3 ≠ q ∧ q1 ≠ q2 ∧ q1 ≠ q3 ∧ q2 ≠ q3 := by
      clear hk hq; revert q; decide
    obtain ⟨j1, k1⟩ := hq q1 h1
    obtain ⟨j2, k2⟩ := hq q2 h2
    obtain ⟨j3, k3⟩ := hq q3 h3
    have a : j1 ≠ j2 := by rintro rfl; exact n12 (k1.unique k2)
    have b : j1 ≠ j3 := by rintro rfl; exact n13 (k1.unique k3)
    have c : j2 ≠ j3 := by rintro rfl; exact n23 (k2.unique k3)
    rcases (by omega : m = j1 ∨ m = j2 ∨ m = j3) with rfl | rfl | rfl
    exacts [k1.ne i y0, k2.ne i y0, k3.ne i y0]
  · rw [hk] at hw
    obtain ⟨ho, ⟨j, hj0, hj⟩, hq⟩ := hw
    obtain ⟨q1, q2, h1, h2, n12⟩ : ∃ q1 q2 : Fin 4, SixResidual.pos q1 i' = b ∧ SixResidual.pos q2 i' = b ∧ q1 ≠ q2 := by
      clear hk hq hj hj0; revert i' b; decide
    obtain ⟨j1, k1⟩ := hq q1 h1
    obtain ⟨j2, k2⟩ := hq q2 h2
    have a : j1 ≠ j2 := by rintro rfl; exact n12 (k1.unique k2)
    have b1 : j1 ≠ j := by rintro rfl; exact k1.ne i' hj0
    have b2 : j2 ≠ j := by rintro rfl; exact k2.ne i' hj0
    have mj : m = j := by
      rcases (by omega : m = j1 ∨ m = j2 ∨ m = j) with rfl | rfl | rfl
      exacts [absurd y0 (k1.ne i), absurd y0 (k2.ne i), rfl]
    subst mj
    have ii : i = i' := by by_contra hne; exact hj i hne y0
    subst ii
    obtain ⟨u, v, hu, hv, huv⟩ : ∃ u v : Fin 3, u ≠ i ∧ v ≠ i ∧ u ≠ v := by clear * -; revert i; decide
    have o1 := oct_sign k1 hu hv huv
    have o2 := ho j1 m b1
    have o3 := k.selected i _ hb u v hu hv
    have d : dot (coords e (x (p j1))) (coords e (x (p m))) = coords e (x (p j1)) u * coords e (x (p m)) u +
        coords e (x (p j1)) v * coords e (x (p m)) v := by
      have : ∀ f : Fin 3 → ℝ, f i = 0 → f 0 + f 1 + f 2 = f u + f v := by
        intro f hf
        clear * - hf hu hv huv
        fin_cases i <;> fin_cases u <;> fin_cases v <;> first
          | exact absurd rfl hu
          | exact absurd rfl hv
          | exact absurd rfl huv
          | (simp at hf ⊢; linarith)
      exact this (fun l => coords e (x (p j1)) l * coords e (x (p m)) l) (by rw [y0, mul_zero])
    rw [d] at o2
    have b' : b = false := by
      cases hb' : b
      · rfl
      · exfalso
        have := o1.1 (h1.trans hb')
        set A := coords e (x (p j1)) u
        set B := coords e (x (p j1)) v
        set C := coords e (x (p m)) u
        set D := coords e (x (p m)) v
        have q := mul_pos this o3
        have : A * B * (C * D) = - (A * C) ^ 2 := by linear_combination A * C * o2
        nlinarith [sq_nonneg (A * C)]
    rw [b']

open Classical in
/-- The bases away from `F` that contain a blocker of an axis. -/
noncomputable def sides (x : V → E) (T : Finset (Finset V)) (S : Set V) (F : Fin 3 → V) : Finset (Finset V) :=
  {t ∈ away T F | ∃ i, ∃ y ∈ t, y ∈ blockers x S (F i)}

lemma mem_sides {t : Finset V} : t ∈ sides x T S F ↔ t ∈ away T F ∧ ∃ i, ∃ y ∈ t, y ∈ blockers x S (F i) := by classical simp [sides]

/-- **Three more bases**, in a general form: at least three listed bases are disjoint from `F` and contain no blocker of an axis.  With exactly
three, they are three interior bases without a ray in the octants 1, 2, 3, or three bases with a ray of negative sign in the three planes. -/
theorem OneMissed.sides_add_three (h : OneMissed x T S F) : (sides x T S F).card + 3 ≤ (away T F).card ∧
    ((away T F).card = (sides x T S F).card + 3 → ∃ e w, Kinds x T S F e w ∧ ∃ t : Fin 3 → Finset V,
      (∀ s, s ∈ away T F ∧ s ∉ sides x T S F ↔ ∃ i, s = t i) ∧
      ((∀ i, w (t i) = .inl i.succ) ∨ ∀ i, w (t i) = .inr (i, true))) := by
  classical
  obtain ⟨e, w, k, hw⟩ := h.kinds
  let M : Finset (Fin 4) := Finset.univ.filter fun q => ∃ t ∈ away T F, w t = .inl q
  let N : Finset (Fin 3) := Finset.univ.filter fun j => ∃ t ∈ away T F, w t = .inr (j, true)
  have o := octants M N (fun i j hij => by simpa [M, N] using hw i j hij)
  let R := away T F \ sides x T S F
  have side : ∀ t ∈ sides x T S F, ∃ i, w t = .inr (i, false) := fun t ht => by
    obtain ⟨h1, i, y, hy, hb⟩ := mem_sides.1 ht
    exact ⟨i, k.side h1 hy hb⟩
  have sub : (M.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ N.map ⟨fun j => (Sum.inr (j, true) : Fin 4 ⊕ (Fin 3 × Bool)), fun a b h => by
      simpa using h⟩) ⊆ R.image w := by
    intro q hq
    rcases Finset.mem_union.1 hq with hq | hq
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hq
      obtain ⟨t, ht, e1⟩ := (Finset.mem_filter.1 hm).2
      refine Finset.mem_image.2 ⟨t, Finset.mem_sdiff.2 ⟨ht, fun hs => ?_⟩, e1⟩
      obtain ⟨i, hi⟩ := side t hs; rw [e1] at hi; cases hi
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hq
      obtain ⟨t, ht, e1⟩ := (Finset.mem_filter.1 hm).2
      refine Finset.mem_image.2 ⟨t, Finset.mem_sdiff.2 ⟨ht, fun hs => ?_⟩, e1⟩
      obtain ⟨i, hi⟩ := side t hs; rw [e1] at hi; cases hi
  have c1 := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]
    intro q h1 h2
    obtain ⟨m, -, rfl⟩ := Finset.mem_map.1 h1
    obtain ⟨m', -, h3⟩ := Finset.mem_map.1 h2
    cases h3), Finset.card_map, Finset.card_map] at c1
  have c2 : R.card + (sides x T S F).card = (away T F).card :=
    Finset.card_sdiff_add_card_eq_card (fun t ht => (mem_sides.1 ht).1)
  refine ⟨by have := o.1; omega, fun he => ⟨e, w, k, ?_⟩⟩
  have fin : ∀ c : Fin 3 → Fin 4 ⊕ (Fin 3 × Bool), Function.Injective c → (∀ i j, c i ≠ .inr (j, false)) →
      (∀ i, ∃ t ∈ away T F, w t = c i) → ∃ t : Fin 3 → Finset V,
      (∀ s, s ∈ away T F ∧ s ∉ sides x T S F ↔ ∃ i, s = t i) ∧ ∀ i, w (t i) = c i := by
    intro c ci cn ht
    choose t ht hc using ht
    have tR : Finset.univ.image t ⊆ R := by
      intro s hs
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
      refine Finset.mem_sdiff.2 ⟨ht i, fun h' => ?_⟩
      obtain ⟨j, hj⟩ := side _ h'
      exact cn i j ((hc i).symm.trans hj)
    have ti : Function.Injective t := fun i j hij => ci (by rw [← hc, ← hc, hij])
    have := Finset.eq_of_subset_of_card_le tR (by rw [Finset.card_image_of_injective _ ti]; simp; omega)
    refine ⟨t, fun s => ?_, hc⟩
    have := Finset.ext_iff.1 this s
    simp only [Finset.mem_image, Finset.mem_univ, true_and, R, Finset.mem_sdiff] at this
    rw [← this]
    exact exists_congr fun i => eq_comm
  rcases o.2 (by have := o.1; omega) with h1 | h1
  · obtain ⟨t, a, b⟩ := fin (fun i => .inl i.succ) (fun i j hij => by simpa using hij) (by simp) (fun i => (Finset.mem_filter.1 (h1 i)).2)
    exact ⟨t, a, Or.inl b⟩
  · obtain ⟨t, a, b⟩ := fin (fun i => .inr (i, true)) (fun i j hij => by simpa using hij) (by simp) (fun i => (Finset.mem_filter.1 (h1 i)).2)
    exact ⟨t, a, Or.inr b⟩

end RepairPaths
