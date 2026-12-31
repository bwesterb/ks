import ElevenOffTwo.Counts

/-! # Filling in projections (057zq, section 1; 057zu, section 1) -/

open scoped InnerProductSpace
open Classical TriangleRules FifteenActive TwoThreefold OutsideTwoPlanes

namespace ElevenOffTwo

variable {V : Type} [Fintype V] {x : V → E} {X Y : E}

/-- **An uncolourable family with all projections of `F`**, and what is left of the ray-critical family it comes from. -/
structure Big (x : V → E) (X Y : E) : Prop where
  ks : IsKS x
  dirs : Dirs x X Y
  presentX : ∃ v, On x X v
  presentY : ∃ v, On x Y v
  projX : ∀ v ∈ off x X Y, ∃ u, Perp x u v ∧ ⟪x u, X⟫_ℝ = 0
  projY : ∀ v ∈ off x X Y, ∃ u, Perp x u v ∧ ⟪x u, Y⟫_ℝ = 0
  neighbour : ∀ v ∈ off x X Y, ∃ w ∈ off x X Y, Perp x v w
  two : ∀ v ∈ normalSide x X Y, ∃ w ∈ off x X Y, ∃ w' ∈ off x X Y, w ≠ w' ∧ Perp x v w ∧ Perp x v w'
  covered : ∀ v ∈ off x X Y, ∃ s ∈ bases (orthGraph x), v ∈ s
  mateX : ∀ h A, ⟪x h, X⟫_ℝ = 0 → ⟪x h, Y⟫_ℝ = 0 → ⟪x A, X⟫_ℝ = 0 → ⟪x A, x h⟫_ℝ = 0 → ∃ v ∈ off x X Y, Perp x A v
  mateY : ∀ h A, ⟪x h, X⟫_ℝ = 0 → ⟪x h, Y⟫_ℝ = 0 → ⟪x A, Y⟫_ℝ = 0 → ⟪x A, x h⟫_ℝ = 0 → ∃ v ∈ off x X Y, Perp x A v

lemma normalSide_symm : normalSide x X Y = normalSide x Y X := by
  ext v; rw [mem_normalSide, mem_normalSide, off_symm]
  exact and_congr_right' (forall_congr' fun n => ⟨fun h a b => h b a, fun h a b => h b a⟩)

lemma Big.symm (B : Big x X Y) : Big x Y X where
  ks := B.ks
  dirs := B.dirs.symm
  presentX := B.presentY
  presentY := B.presentX
  projX := by rw [off_symm]; exact B.projY
  projY := by rw [off_symm]; exact B.projX
  neighbour := by rw [off_symm]; exact B.neighbour
  two := by rw [off_symm, ← normalSide_symm]; exact B.two
  covered := by rw [off_symm]; exact B.covered
  mateX := by rw [off_symm]; exact fun h A a b => B.mateY h A b a
  mateY := by rw [off_symm]; exact fun h A a b => B.mateX h A b a

/-- Adjoin a finite list of directions. -/
theorem adjoin_list (l : List E) : (∀ X ∈ l, X ≠ 0) → ∀ {V : Type} [Fintype V] {x : V → E}, IsKS x → ∃ (W : Type) (_ : Fintype W) (y : W → E) (i : V ↪ W), IsKS y ∧ (∀ v, y (i v) = x v) ∧
    (∀ X ∈ l, ∃ o, ∃ r : ℝ, r ≠ 0 ∧ y o = r • X) ∧ ∀ w, (∃ v, i v = w) ∨ ∃ X ∈ l, ∃ r : ℝ, y w = r • X := by
  induction l with
  | nil => exact fun _ V _ x hx => ⟨V, inferInstance, x, Function.Embedding.refl V, hx, fun _ => rfl, by simp, fun w => Or.inl ⟨w, rfl⟩⟩
  | cons X l ih =>
    intro h0 V _ x hx
    obtain ⟨W, _, y, i, hy, hi, h1, h2⟩ := ih (fun Z hZ => h0 Z (List.mem_cons_of_mem _ hZ)) hx
    obtain ⟨U, _, z, j, o, hz, hj, ⟨r, r0, e⟩, h3⟩ := adjoin hy (h0 X List.mem_cons_self)
    refine ⟨U, inferInstance, z, i.trans j, hz, fun v => by rw [Function.Embedding.trans_apply, hj, hi], fun Z hZ => ?_, fun u => ?_⟩
    · rcases List.mem_cons.1 hZ with rfl | hZ
      · exact ⟨o, r, r0, e⟩
      · obtain ⟨o', r', r0', e'⟩ := h1 Z hZ; exact ⟨j o', r', r0', by rw [hj, e']⟩
    · rcases h3 u with rfl | ⟨w, rfl⟩
      · exact Or.inr ⟨X, List.mem_cons_self, r, e⟩
      · rcases h2 w with ⟨v, rfl⟩ | ⟨Z, hZ, r', e'⟩
        · exact Or.inl ⟨v, rfl⟩
        · exact Or.inr ⟨Z, List.mem_cons_of_mem _ hZ, r', by rw [hj, e']⟩

/-- A neighbour of a member of `F` that is perpendicular to neither centre is in `F`. -/
lemma nbr_off {v c : V} (hv : v ∈ off x X Y) (h : Perp x v c) (nX : ⟪x c, X⟫_ℝ ≠ 0) (nY : ⟪x c, Y⟫_ℝ ≠ 0) : c ∈ off x X Y := by
  obtain ⟨v1, v2⟩ := mem_off.1 hv
  refine mem_off.2 ⟨⟨nX, fun r e => ?_⟩, nY, fun r e => ?_⟩ <;> unfold Perp at h <;> rw [e, real_inner_smul_right] at h <;> rcases mul_eq_zero.1 h with h | h
  · exact nX (by rw [e, h]; simp)
  · exact v1.1 h
  · exact nY (by rw [e, h]; simp)
  · exact v2.1 h

/-- A ray of a critical family has a neighbour besides two given ones. -/
lemma other (hc : OneCut.RayCritical x) (v a b : V) : ∃ c, Perp x v c ∧ c ≠ a ∧ c ≠ b := by
  have h := SixUntouched.three_le hc v
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
  obtain ⟨c, hc, n⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b}) (lt_of_lt_of_le (lt_of_le_of_lt Finset.card_le_two (by norm_num)) h)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at n
  exact ⟨c, ((SimpleGraph.mem_neighborFinset _ _ _).1 hc).2, n⟩

/-- For a member of `D` a neighbour in one plane is in both. -/
lemma both_planes (S : Dirs x X Y) {v c : V} (hv : v ∈ normalSide x X Y) (h : Perp x c v) (k : ⟪x c, X⟫_ℝ = 0 ∨ ⟪x c, Y⟫_ℝ = 0) : ⟪x c, X⟫_ℝ = 0 ∧ ⟪x c, Y⟫_ℝ = 0 := by
  obtain ⟨hF, hn⟩ := mem_normalSide.1 hv
  obtain ⟨n, n0, n1, n2⟩ := EighteenActive.exists_perp X Y
  have key : ∀ {Z : E}, Z ≠ 0 → (∀ r : ℝ, x v ≠ r • Z) → ⟪n, Z⟫_ℝ = 0 → ⟪x c, Z⟫_ℝ = 0 → ⟪x c, X⟫_ℝ = 0 ∧ ⟪x c, Y⟫_ℝ = 0 := fun {Z} Z0 np h1 h2 => by
    obtain ⟨r, e⟩ := BowTies.perp_unique Z0 n0 np h1 (hn n n1 n2) h2 h
    rw [e, real_inner_smul_left, real_inner_smul_left, n1, n2]; simp
  rcases k with k | k
  exacts [key S.X0 (mem_off.1 hF).1.2 n1 k, key S.Y0 (mem_off.1 hF).2.2 n2 k]

/-- **The enlargement.**  From a ray-critical family that contains `X` and `Y`; `F` keeps its number. -/
theorem enlarge (hc : OneCut.RayCritical x) (S : Dirs x X Y) (pX : ∃ v, On x X v) (pY : ∃ v, On x Y v) :
    ∃ (W : Type) (_ : Fintype W) (y : W → E), Big y X Y ∧ (off y X Y).card = (off x X Y).card := by
  have hx : Cutting.IsRays x := ⟨hc.ks.ne_zero, hc.ks.not_parallel⟩
  choose g g0 g1 g2 using fun v => EighteenActive.exists_perp (x v) X
  choose g' g0' g1' g2' using fun v => EighteenActive.exists_perp (x v) Y
  obtain ⟨W, _, y, i, hy, hi, h1, h2⟩ := adjoin_list ((off x X Y).toList.map g ++ (off x X Y).toList.map g') (fun Z hZ => by
    rcases List.mem_append.1 hZ with h | h <;> obtain ⟨v, -, rfl⟩ := List.mem_map.1 h
    exacts [g0 v, g0' v]) hc.ks
  have ry : Cutting.IsRays y := ⟨hy.ne_zero, hy.not_parallel⟩
  have Sy : Dirs y X Y := ⟨⟨hy.ne_zero, hy.not_parallel⟩, S.C, S.ne⟩
  have new : ∀ w, (∃ v, i v = w) ∨ ∃ v ∈ off x X Y, Perp y w (i v) ∧ (⟪y w, X⟫_ℝ = 0 ∨ ⟪y w, Y⟫_ℝ = 0) := fun w => by
    refine (h2 w).imp_right ?_
    rintro ⟨Z, hZ, r, e⟩
    rcases List.mem_append.1 hZ with h | h <;> obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h <;> refine ⟨v, Finset.mem_toList.1 hv, ?_, ?_⟩
    · unfold Perp; rw [e, hi, real_inner_smul_left, g1, mul_zero]
    · left; rw [e, real_inner_smul_left, g2, mul_zero]
    · unfold Perp; rw [e, hi, real_inner_smul_left, g1', mul_zero]
    · right; rw [e, real_inner_smul_left, g2', mul_zero]
  have po : ∀ a b, Perp y (i a) (i b) ↔ Perp x a b := fun a b => by unfold Perp; rw [hi, hi]
  have mo : ∀ v, i v ∈ off y X Y ↔ v ∈ off x X Y := fun v => by simp only [mem_off, Active, hi]
  have oo : ∀ w ∈ off y X Y, ∃ v ∈ off x X Y, i v = w := fun w hw => by
    rcases new w with ⟨v, rfl⟩ | ⟨v, -, -, h | h⟩
    · exact ⟨v, (mo v).1 hw, rfl⟩
    · exact absurd h (mem_off.1 hw).1.1
    · exact absurd h (mem_off.1 hw).2.1
  have me : off y X Y = (off x X Y).map i := by
    ext w; rw [Finset.mem_map]
    exact ⟨fun h => oo w h, by rintro ⟨v, hv, rfl⟩; exact (mo v).2 hv⟩
  have proj : ∀ v ∈ off x X Y, (∃ u, Perp y u (i v) ∧ ⟪y u, X⟫_ℝ = 0) ∧ ∃ u, Perp y u (i v) ∧ ⟪y u, Y⟫_ℝ = 0 := fun v hv => by
    obtain ⟨o, r, -, e⟩ := h1 (g v) (List.mem_append_left _ (List.mem_map.2 ⟨v, Finset.mem_toList.2 hv, rfl⟩))
    obtain ⟨o', r', -, e'⟩ := h1 (g' v) (List.mem_append_right _ (List.mem_map.2 ⟨v, Finset.mem_toList.2 hv, rfl⟩))
    refine ⟨⟨o, ?_, ?_⟩, o', ?_, ?_⟩
    · unfold Perp; rw [e, hi, real_inner_smul_left, g1, mul_zero]
    · rw [e, real_inner_smul_left, g2, mul_zero]
    · unfold Perp; rw [e', hi, real_inner_smul_left, g1', mul_zero]
    · rw [e', real_inner_smul_left, g2', mul_zero]
  -- the neighbours of the mate `A`
  have mate : ∀ {P Q : E}, Dirs y P Q → (∀ v, v ∈ off x X Y ↔ Active x P v ∧ Active x Q v) → (∃ q, On x P q) → ∀ h A, ⟪y h, P⟫_ℝ = 0 → ⟪y h, Q⟫_ℝ = 0 → ⟪y A, P⟫_ℝ = 0 → ⟪y A, y h⟫_ℝ = 0 →
      ∃ v ∈ off y X Y, Perp y A v := by
    rintro P Q SP hF ⟨q, rq, eq⟩ h A h1 h2 A1 A2
    have AQ : ⟪y A, Q⟫_ℝ ≠ 0 := fun k => by
      obtain ⟨r, e⟩ := BowTies.perp_unique SP.X0 (hy.ne_zero h) SP.ne h1 h2 A1 k
      rw [e, real_inner_smul_left] at A2
      rcases mul_eq_zero.1 A2 with r0 | k
      exacts [hy.ne_zero A (by rw [e, r0, zero_smul]), hy.ne_zero h (inner_self_eq_zero.1 k)]
    rcases new A with ⟨a, rfl⟩ | ⟨v, hv, o, -⟩
    · obtain ⟨c, c1, c2, c3⟩ := other hc a q (if k : ∃ b, i b = h then k.choose else q)
      have c3' : i c ≠ h := fun e => by
        have k : ∃ b, i b = h := ⟨c, e⟩
        rw [dite_eq_left k] at c3
        exact c3 (i.injective (e.trans k.choose_spec.symm))
      have o := (po a c).2 c1
      have nP : ⟪x c, P⟫_ℝ ≠ 0 := fun k => c3' (same ry SP.X0 (Q := y (i a)) (fun r e => by
        rw [e, real_inner_smul_left] at A1
        rcases mul_eq_zero.1 A1 with r0 | k
        exacts [hy.ne_zero (i a) (by rw [e, r0, zero_smul]), SP.X0 (inner_self_eq_zero.1 k)]) (by rw [hi]; exact k) o.symm h1 (ip0 A2))
      have nQ : ⟪x c, Q⟫_ℝ ≠ 0 := fun k => c3' (same ry SP.Y0 (Q := y (i a)) (fun r e => by
        rw [e, real_inner_smul_left] at A1
        rcases mul_eq_zero.1 A1 with r0 | k
        exacts [hy.ne_zero (i a) (by rw [e, r0, zero_smul]), SP.C (ip0 k)]) (by rw [hi]; exact k) o.symm h2 (ip0 A2))
      refine ⟨i c, (mo c).2 ((hF c).2 ⟨⟨nP, fun r e => ?_⟩, nQ, fun r e => ?_⟩), o⟩
      · have rq0 : rq ≠ 0 := by rintro rfl; exact hx.ne_zero q (by rw [eq, zero_smul])
        exact hx.not_parallel q c c2.symm (r * rq⁻¹) (by rw [e, eq, smul_smul, mul_assoc, inv_mul_cancel₀ rq0, mul_one])
      · have k := c1
        unfold Perp at k
        rw [e, real_inner_smul_right] at k
        rcases mul_eq_zero.1 k with r0 | k
        exacts [hx.ne_zero c (by rw [e, r0, zero_smul]), AQ (by rw [hi]; exact k)]
    · exact ⟨i v, (mo v).2 hv, o⟩
  refine ⟨W, inferInstance, y, ⟨hy, Sy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [me, Finset.card_map]⟩
  · obtain ⟨v, r, e⟩ := pX; exact ⟨i v, r, by rw [hi, e]⟩
  · obtain ⟨v, r, e⟩ := pY; exact ⟨i v, r, by rw [hi, e]⟩
  · intro w hw; obtain ⟨v, hv, rfl⟩ := oo w hw; exact (proj v hv).1
  · intro w hw; obtain ⟨v, hv, rfl⟩ := oo w hw; exact (proj v hv).2
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := oo w hw
    obtain ⟨c, c1, c2, c3⟩ := other hc v (if k : ∃ b, Perp x v b ∧ ⟪x b, X⟫_ℝ = 0 then k.choose else v) (if k : ∃ b, Perp x v b ∧ ⟪x b, Y⟫_ℝ = 0 then k.choose else v)
    refine ⟨i c, (mo c).2 (nbr_off hv c1 (fun h => ?_) fun h => ?_), (po v c).2 c1⟩
    · have k : ∃ b, Perp x v b ∧ ⟪x b, X⟫_ℝ = 0 := ⟨c, c1, h⟩
      rw [dite_eq_left k] at c2
      exact c2 (leaf_unique S.symm (by rw [off_symm]; exact hv) c1.symm h k.choose_spec.1.symm k.choose_spec.2)
    · have k : ∃ b, Perp x v b ∧ ⟪x b, Y⟫_ℝ = 0 := ⟨c, c1, h⟩
      rw [dite_eq_left k] at c3
      exact c3 (leaf_unique S hv c1.symm h k.choose_spec.1.symm k.choose_spec.2)
  · intro w hw
    obtain ⟨hF, hn⟩ := mem_normalSide.1 hw
    obtain ⟨v, hv, rfl⟩ := oo w hF
    have hD : v ∈ normalSide x X Y := mem_normalSide.2 ⟨hv, fun n a b => by rw [← hi]; exact hn n a b⟩
    let a := if k : ∃ b, Perp x v b ∧ ⟪x b, X⟫_ℝ = 0 then k.choose else v
    have ok : ∀ c, Perp x v c → c ≠ a → c ∈ off x X Y := fun c c1 c2 => by
      have : ⟪x c, X⟫_ℝ = 0 ∨ ⟪x c, Y⟫_ℝ = 0 → False := fun h => by
        have h := (both_planes S hD c1.symm h).1
        have k : ∃ b, Perp x v b ∧ ⟪x b, X⟫_ℝ = 0 := ⟨c, c1, h⟩
        simp only [a] at c2
        rw [dite_eq_left k] at c2
        exact c2 (leaf_unique S.symm (by rw [off_symm]; exact hv) c1.symm h k.choose_spec.1.symm k.choose_spec.2)
      exact nbr_off hv c1 (fun h => this (Or.inl h)) fun h => this (Or.inr h)
    obtain ⟨c, c1, c2, -⟩ := other hc v a a
    obtain ⟨d, d1, d2, d3⟩ := other hc v a c
    exact ⟨i c, (mo c).2 (ok c c1 c2), i d, (mo d).2 (ok d d1 d2), fun e => d3 (i.injective e).symm, (po v c).2 c1, (po v d).2 d1⟩
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := oo w hw
    obtain ⟨s, hs, vs⟩ := critical_base hc v
    obtain ⟨a, as, a1, -⟩ := third hs v v
    obtain ⟨b, bs, b1, b2⟩ := third hs v a
    exact ⟨_, triad ry ((po v a).2 (base_perp hs vs as a1.symm)) ((po v b).2 (base_perp hs vs bs b1.symm)) ((po a b).2 (base_perp hs as bs b2.symm)), by simp⟩
  · exact mate Sy (fun v => mem_off) pX
  · intro h A a b; exact mate Sy.symm (fun v => mem_off.trans and_comm) pY h A b a

end ElevenOffTwo
