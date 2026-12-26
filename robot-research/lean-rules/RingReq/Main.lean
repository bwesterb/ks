import Ring.Main
import RingReq.Quarter
import RingReq.Statement

/-! The ring test with colouring requirements is sound: `ring2_req_sound`, `ring1_req_sound`. -/

open Matrix
open scoped InnerProductSpace

namespace Ring

/-! ### From `Fin 3 → ℝ` with `⬝ᵥ` to Euclidean space -/

/-- The same vector in Euclidean space. -/
noncomputable def toE (v : V) : TriangleRules.E := WithLp.toLp 2 v

theorem inner_toE (v w : V) : ⟪toE v, toE w⟫_ℝ = v ⬝ᵥ w := by
  rw [TriangleRules.inner_eq]
  simp [toE, dotProduct, Fin.sum_univ_three]

theorem norm_toE {v : V} (h : v ⬝ᵥ v = 1) : ‖toE v‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, inner_toE, h]
  norm_num

theorem realizes_of_bases {G : Graph} {x : ℕ → V} {T : Finset (Finset ℕ)}
    (hx : IsEmbedding G x) (hT : Bases G T) :
    TriangleRules.Realizes (fun v => toE (x v)) T := by
  intro t ht
  obtain ⟨h3, hn, ha⟩ := hT t ht
  refine ⟨h3, fun v hv h0 => hx.ne_zero v (hn v hv) ?_, fun v hv w hw hvw => ?_⟩
  · have h0' : toE (x v) = 0 := h0
    have h1 : x v ⬝ᵥ x v = 0 := by rw [← inner_toE, h0', inner_zero_left]
    by_contra hne
    have := dot_self_pos hne
    linarith
  · rw [inner_toE]; exact orth_of_adj hx (ha v hv w hw hvw)

theorem ray_uncol {G : Graph} {x : ℕ → V} {T : Finset (Finset ℕ)}
    (hx : IsEmbedding G x) (hT : Bases G T) (hU : Uncolourable G T) : RayUncolourable x T := by
  intro c hc
  obtain ⟨t, ht, h⟩ := hU {v | v ∈ c ∧ v < G.n} (by
    rintro v ⟨hv, hvn⟩ w ⟨hw, -⟩ hadj
    exact hc v hv w hw (adj_ne hx hvn hadj) (orth_of_adj hx hadj))
  exact ⟨t, ht, fun v hv hvc => h v hv ⟨hvc, (hT t ht).2.1 v hv⟩⟩

theorem vector_uncol {x : ℕ → V} {T : Finset (Finset ℕ)} (hU : RayUncolourable x T) :
    TriangleRules.VectorUncolourable (fun v => toE (x v)) T := by
  intro c hc
  exact hU c (fun v hv w hw hvw => by rw [← inner_toE]; exact hc v hv w hw hvw)

/-! ### The plane -/

theorem pd_smul_left (k : ℝ) (z w : P2) : pd (k • z) w = k * pd z w := by
  simp [pd]; ring

theorem pd_smul_right (k : ℝ) (z w : P2) : pd z (k • w) = k * pd z w := by
  simp [pd]; ring

theorem pd_self_pos {q : P2} (h : q ≠ 0) : 0 < pd q q := by
  by_contra hc
  apply h
  have e1 : q.1 = 0 := by simp only [pd] at hc; nlinarith [sq_nonneg q.1, sq_nonneg q.2]
  have e2 : q.2 = 0 := by simp only [pd] at hc; nlinarith [sq_nonneg q.1, sq_nonneg q.2]
  ext <;> simp [e1, e2]

theorem zero_of_pd {z q : P2} (hn : pd q q = 1) (h1 : pd z q = 0) (h2 : pd z (J q) = 0) :
    z = 0 := by
  simp only [pd, J] at hn h1 h2
  ext
  · show z.1 = 0
    linear_combination q.1 * h1 - q.2 * h2 - z.1 * hn
  · show z.2 = 0
    linear_combination q.2 * h1 + q.1 * h2 - z.2 * hn

theorem parallel_of_pd {z y : P2} (hy : y ≠ 0) (h : pd z (J y) = 0) :
    z = (pd z y / pd y y) • y := by
  have hD := pd_self_pos hy
  simp only [pd, J] at h hD ⊢
  ext
  · show z.1 = (z.1 * y.1 + z.2 * y.2) / (y.1 * y.1 + y.2 * y.2) * y.1
    rw [div_mul_eq_mul_div, eq_div_iff hD.ne']
    linear_combination (-y.2) * h
  · show z.2 = (z.1 * y.1 + z.2 * y.2) / (y.1 * y.1 + y.2 * y.2) * y.2
    rw [div_mul_eq_mul_div, eq_div_iff hD.ne']
    linear_combination y.1 * h

/-- Positions in the quarter from `u i` to `u (i + K)`. -/
theorem Fan.at_quarter {K : ℤ} (F : Fan K) {p i : ℤ} {z : P2} (h : At F.u p z)
    (h1 : 2 * i ≤ p) (h2 : p ≤ 2 * i + 2 * K) :
    0 ≤ pd z (F.u i) ∧ 0 ≤ pd z (F.u (i + K)) ∧ (2 * i < p → 0 < pd z (F.u (i + K))) ∧
      (p < 2 * i + 2 * K → 0 < pd z (F.u i)) := by
  have hK := F.hK
  rcases h with ⟨hp, t, ht, rfl⟩ | ⟨hp, s, t, hs, ht, rfl⟩
  · simp only [pd_smul_left]
    refine ⟨mul_nonneg ht.le (F.Gnn _ _ (by omega)), mul_nonneg ht.le (F.Gnn _ _ (by omega)),
      fun h => mul_pos ht (F.Gpos _ _ (by omega)), fun h => mul_pos ht (F.Gpos _ _ (by omega))⟩
  · simp only [pd_add_left, pd_smul_left]
    refine ⟨add_nonneg (mul_nonneg hs.le (F.Gnn _ _ (by omega)))
        (mul_nonneg ht.le (F.Gnn _ _ (by omega))),
      add_nonneg (mul_nonneg hs.le (F.Gnn _ _ (by omega)))
        (mul_nonneg ht.le (F.Gnn _ _ (by omega))),
      fun h => add_pos_of_nonneg_of_pos (mul_nonneg hs.le (F.Gnn _ _ (by omega)))
        (mul_pos ht (F.Gpos _ _ (by omega))),
      fun h => add_pos_of_pos_of_nonneg (mul_pos hs (F.Gpos _ _ (by omega)))
        (mul_nonneg ht.le (F.Gnn _ _ (by omega)))⟩

/-! ### A direction of the plane as a vector of space -/

namespace Frame
variable (F : Frame)

/-- The vector of the plane orthogonal to `F.r` with coordinates `q`. -/
def lift (q : P2) : V := q.1 • F.a + q.2 • F.e

theorem dot_lift (v : V) (q : P2) : v ⬝ᵥ F.lift q = pd (F.c v) q := by
  simp [lift, c, pd, dotProduct_add, dotProduct_smul]; ring

theorem c_lift (q : P2) : F.c (F.lift q) = q := by
  have ea : F.e ⬝ᵥ F.a = 0 := by rw [dotProduct_comm]; exact F.ae
  ext <;> simp [lift, c, add_dotProduct, smul_dotProduct, F.aa, F.ee, F.ae, ea]

theorem lift_dot_lift (q q' : P2) : F.lift q ⬝ᵥ F.lift q' = pd q q' := by
  rw [dot_lift, c_lift]

theorem r_dot_lift (q : P2) : F.r ⬝ᵥ F.lift q = 0 := by
  simp [lift, dotProduct_add, dotProduct_smul, F.ra, F.re]

/-- The frame `F.r`, `q`, `q'` after scaling, for `q' = ± J q`. -/
theorem frame_of {q q' : P2} (hq : q ≠ 0) (hq' : q' = J q ∨ q' = -J q) :
    ∃ ρ : ℝ, 0 < ρ ∧
      TriangleRules.IsFrame (toE F.r) (toE (F.lift (ρ • q))) (toE (F.lift (ρ • q'))) := by
  have hD := pd_self_pos hq
  have hρ : (√(pd q q))⁻¹ * (√(pd q q))⁻¹ * pd q q = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hD.le, inv_mul_cancel₀ hD.ne']
  have e1 : pd q' q' = pd q q := by
    rcases hq' with rfl | rfl
    · exact pd_J_J q q
    · rw [pd_neg_neg, pd_J_J]
  have e2 : pd q q' = 0 := by
    rcases hq' with rfl | rfl
    · exact pd_J_self q
    · rw [pd_neg_right, pd_J_self, neg_zero]
  refine ⟨(√(pd q q))⁻¹, inv_pos.2 (Real.sqrt_pos.2 hD), norm_toE F.rr, norm_toE ?_,
    norm_toE ?_, ?_, ?_, ?_⟩
  · rw [lift_dot_lift, pd_smul_smul, hρ]
  · rw [lift_dot_lift, pd_smul_smul, e1, hρ]
  · rw [inner_toE, r_dot_lift]
  · rw [inner_toE, r_dot_lift]
  · rw [inner_toE, lift_dot_lift, pd_smul_smul, e2, mul_zero]

end Frame

/-! ### Witnesses in terms of arrows -/

section
variable {F : Frame} {x : ℕ → V} {G : Graph} {r : ℕ} {T : Finset (Finset ℕ)}

theorem pd_arrow (v : ℕ) (q : P2) :
    pd (arrow F x v) q = (x v ⬝ᵥ F.r) * pd (F.c (x v)) q := by
  unfold arrow; rw [F.c_smul, pd_smul_left]

theorem Setup.r_dot_lift (S : Setup F x G r) (q : P2) : x r ⬝ᵥ F.lift q = 0 := by
  obtain ⟨s, hs, e⟩ := S.par
  have := F.r_dot_lift q
  rw [e, smul_dotProduct, smul_eq_mul] at this
  simpa [hs] using this

/-- (R5) in terms of arrows: a listed base off the plane with no arrow `z` with
`0 ≤ ⟨z, q⟩` and `0 < ⟨z, q'⟩`. -/
theorem half_witness (S : Setup F x G r) (hT : Bases G T) (hU : RayUncolourable x T) {q q' : P2}
    (hq : q ≠ 0) (hq' : q' = J q ∨ q' = -J q) :
    ∃ t ∈ T, ∀ v ∈ t, v ≠ r ∧ x v ⬝ᵥ F.r ≠ 0 ∧
      ¬(0 ≤ pd (arrow F x v) q ∧ 0 < pd (arrow F x v) q') := by
  obtain ⟨ρ, hρ, hf⟩ := F.frame_of hq hq'
  obtain ⟨t, ht, h⟩ := TriangleRules.quarter_half (fun v => toE (x v)) T
    (realizes_of_bases S.emb hT) (vector_uncol hU) hf
  refine ⟨t, ht, fun v hv => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h v hv
  simp only [inner_toE, F.dot_lift, pd_smul_right] at h1 h2 h3
  refine ⟨?_, h1, fun ⟨p, p'⟩ => h3 ?_⟩
  · rintro rfl
    apply h2
    have e1 := S.r_dot_lift q
    have e2 := S.r_dot_lift q'
    rw [F.dot_lift] at e1 e2
    rw [e1, e2]; simp
  · rw [pd_arrow] at p p'
    constructor
    · have := mul_nonneg hρ.le p
      linarith
    · have := mul_pos hρ p'
      linarith

/-- (R4) in terms of arrows: if no listed base contains the centre and a ray of the plane
on the line of `q`, a listed base off the plane has no arrow `z` with `0 ≤ ⟨z, q⟩` and
`0 ≤ ⟨z, q'⟩`. -/
theorem closed_witness (S : Setup F x G r) (hT : Bases G T) (hU : RayUncolourable x T) {q q' : P2}
    (hq : q ≠ 0) (hq' : q' = J q ∨ q' = -J q)
    (hno : ¬∃ t ∈ T, r ∈ t ∧ ∃ w ∈ t, x w ⬝ᵥ F.r = 0 ∧ pd (F.c (x w)) q' = 0) :
    ∃ t ∈ T, ∀ v ∈ t, v ≠ r ∧ x v ⬝ᵥ F.r ≠ 0 ∧
      ¬(0 ≤ pd (arrow F x v) q ∧ 0 ≤ pd (arrow F x v) q') := by
  obtain ⟨ρ, hρ, hf⟩ := F.frame_of hq hq'
  have hR := realizes_of_bases S.emb hT
  have hJ : pd (F.c (x r)) q = 0 ∧ pd (F.c (x r)) q' = 0 := by
    have e1 := S.r_dot_lift q
    have e2 := S.r_dot_lift q'
    rw [F.dot_lift] at e1 e2
    exact ⟨e1, e2⟩
  obtain ⟨t, ht, h⟩ := TriangleRules.quarter_closed (fun v => toE (x v)) T hR
    (vector_uncol hU) hf (by
      intro t ht
      by_contra hc
      push Not at hc
      apply hno
      obtain ⟨⟨p, hp, p1, p2⟩, ⟨w, hw, w1, w2⟩⟩ := TriangleRules.axes_of_triple hR hf ht hc
      simp only [inner_toE, F.dot_lift, pd_smul_right, mul_eq_zero, hρ.ne', false_or]
        at p1 p2 w1 w2
      refine ⟨t, ht, ?_, w, hw, w1, w2⟩
      have hpn := (hT t ht).2.1 p hp
      by_contra hrt
      have hpr : p ≠ r := by rintro rfl; exact hrt hp
      have hz : F.c (x p) = 0 := by
        have hn : pd (ρ • q) (ρ • q) = 1 := by
          have := hf.2.1
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, inner_toE,
            F.lift_dot_lift] at this
          simpa using this
        apply zero_of_pd hn
        · rw [pd_smul_right, p1, mul_zero]
        · rcases hq' with rfl | rfl
          · rw [J_smul, pd_smul_right, p2, mul_zero]
          · rw [J_smul, pd_smul_right]
            rw [pd_neg_right] at p2
            have : pd (F.c (x p)) (J q) = 0 := by linarith
            rw [this, mul_zero]
      exact S.not_par hpn hpr _ (F.eq_of_c_eq_zero hz)) 1 one_ne_zero
  refine ⟨t, ht, fun v hv => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h v hv
  simp only [inner_toE, F.dot_lift, pd_smul_right, one_mul] at h1 h2 h3 h4
  refine ⟨?_, h1, fun ⟨p, p'⟩ => h4 ?_⟩
  · rintro rfl
    apply h2
    rw [hJ.1, mul_zero]
  · rw [pd_arrow] at p p'
    constructor
    · have := mul_nonneg hρ.le p
      linarith
    · have := mul_nonneg hρ.le p'
      linarith

/-! ### From arrows to labels -/

variable {Kz : ℤ} {Fn : Fan Kz} {K : ℕ}

theorem witness_of_arrows (hKz : Kz = K) (S : Setup F x G r) (hT : Bases G T)
    {P : P2 → Prop} {s len : ℕ}
    (hP : ∀ (p : ℤ) (z : P2), At Fn.u p z → (s : ℤ) ≤ p → p < s + len → P z)
    (h : ∃ t ∈ T, ∀ v ∈ t, v ≠ r ∧ x v ⬝ᵥ F.r ≠ 0 ∧ ¬P (arrow F x v)) :
    Witness T K r (label Fn F x) s len := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨t, ht, fun v hv => ?_⟩
  obtain ⟨hvr, hoff, hnP⟩ := h v hv
  have hvn := (hT t ht).2.1 v hv
  obtain ⟨hat, hlt⟩ := label_off (Fn := Fn) S hvn hvr hoff
  subst hKz
  refine ⟨hvr, by omega, fun harc => hnP ?_⟩
  rcases harc with ⟨a1, a2⟩ | ⟨a1, a2⟩
  · exact hP _ _ hat (by omega) (by omega)
  · exact hP _ _ (Fn.at_shift hat) (by omega) (by omega)

/-- The requirements hold for the labelling read from the embedding. -/
theorem requirements_of_setup (hKz : Kz = K) (S : Setup F x G r) (hT : Bases G T)
    (hU : RayUncolourable x T) {c : ℕ × ℕ} (hc : ChosenOK Fn F x G c) (hev : c.2 % 2 = 0) :
    Requirements T K r c (label Fn F x) := by
  subst hKz
  have hKpos := Fn.hK
  obtain ⟨c1, c2, c3, c4⟩ := hc
  -- the fan vectors are not zero
  have une : ∀ i, Fn.u i ≠ 0 := by
    intro i h0
    have := Fn.Gpos i i (by omega)
    rw [h0] at this
    simp [pd] at this
  have rot := Fn.rot
  have negJ : ∀ j : ℤ, Fn.u j = -J (Fn.u (j + (K : ℤ))) := by
    intro j; rw [rot, J_J, neg_neg]
  -- the chosen ray is on the line of `u (c.2 / 2)`
  obtain ⟨k, hk⟩ : ∃ k : ℝ, F.c (x c.1) = k • Fn.u ((c.2 : ℤ) / 2) := by
    rcases c4 with h | h
    · rcases h with ⟨-, t, -, e⟩ | ⟨h, -⟩
      · exact ⟨t, e⟩
      · omega
    · rcases h with ⟨-, t, -, e⟩ | ⟨h, -⟩
      · refine ⟨-t, ?_⟩
        have e2 : ((c.2 : ℤ) + 4 * (K : ℤ)) / 2 = (c.2 : ℤ) / 2 + 2 * (K : ℤ) := by omega
        rw [e2, Fn.u2] at e
        rw [e]; simp
      · omega
  have hy : F.c (x c.1) ≠ 0 := F.c_ne_zero_of_planar (S.emb.ne_zero _ c1) c2
  -- positions of quarter number `m`
  have AQ : ∀ (m : ℕ) (p : ℤ) (z : P2), At Fn.u p z → ((c.2 + 2 * K * m : ℕ) : ℤ) ≤ p →
      p ≤ ((c.2 + 2 * K * m : ℕ) : ℤ) + 2 * K →
      0 ≤ pd z (Fn.u ((c.2 : ℤ) / 2 + K * m)) ∧ 0 ≤ pd z (Fn.u ((c.2 : ℤ) / 2 + K * m + K)) ∧
      (((c.2 + 2 * K * m : ℕ) : ℤ) < p → 0 < pd z (Fn.u ((c.2 : ℤ) / 2 + K * m + K))) ∧
      (p < ((c.2 + 2 * K * m : ℕ) : ℤ) + 2 * K → 0 < pd z (Fn.u ((c.2 : ℤ) / 2 + K * m))) := by
    intro m p z hat h1 h2
    have hs : ((c.2 + 2 * K * m : ℕ) : ℤ) = 2 * ((c.2 : ℤ) / 2 + K * m) := by
      push_cast
      have : (c.2 : ℤ) = 2 * ((c.2 : ℤ) / 2) := by omega
      linarith
    rw [hs] at h1 h2 ⊢
    exact Fn.at_quarter hat h1 h2
  refine ⟨fun m hm => ?_, fun m hm => ?_, fun hno m hm => ?_⟩
  · -- quarter without its first point
    refine witness_of_arrows (Fn := Fn) rfl S hT (P := fun z =>
      0 ≤ pd z (Fn.u ((c.2 : ℤ) / 2 + K * m)) ∧ 0 < pd z (Fn.u ((c.2 : ℤ) / 2 + K * m + K)))
      ?_ (half_witness S hT hU (une _) (Or.inl (rot _)))
    intro p z hat h1 h2
    have := AQ m p z hat (by push_cast at h1 ⊢; linarith) (by push_cast at h2 ⊢; linarith)
    exact ⟨this.1, this.2.2.1 (by push_cast at h1 ⊢; linarith)⟩
  · -- quarter without its last point
    refine witness_of_arrows (Fn := Fn) rfl S hT (P := fun z =>
      0 ≤ pd z (Fn.u ((c.2 : ℤ) / 2 + K * m + K)) ∧ 0 < pd z (Fn.u ((c.2 : ℤ) / 2 + K * m)))
      ?_ (half_witness S hT hU (une _) (Or.inr (negJ _)))
    intro p z hat h1 h2
    have := AQ m p z hat h1 (by push_cast at h2 ⊢; linarith)
    exact ⟨this.2.1, this.2.2.2 (by push_cast at h2 ⊢; linarith)⟩
  · -- closed quarter
    have hw : ∀ q' : P2, (q' = Fn.u ((c.2 : ℤ) / 2 + K) ∨ q' = -Fn.u ((c.2 : ℤ) / 2 + K)) →
        ¬∃ t ∈ T, r ∈ t ∧ ∃ w ∈ t, x w ⬝ᵥ F.r = 0 ∧ pd (F.c (x w)) q' = 0 := by
      rintro q' hq ⟨t, ht, hrt, w, hw, w1, w2⟩
      apply hno
      refine ⟨t, ht, hrt, ?_⟩
      have hz : pd (F.c (x w)) (J (F.c (x c.1))) = 0 := by
        rw [hk, J_smul, ← rot, pd_smul_right]
        rcases hq with rfl | rfl
        · rw [w2, mul_zero]
        · rw [pd_neg_right] at w2
          have : pd (F.c (x w)) (Fn.u ((c.2 : ℤ) / 2 + K)) = 0 := by linarith
          rw [this, mul_zero]
      have hp := F.planar_parallel c2 w1 (parallel_of_pd hy hz)
      by_contra hne
      have hwc : c.1 ≠ w := by rintro rfl; exact hne hw
      exact S.emb.not_parallel c.1 c1 w ((hT t ht).2.1 w hw) hwc _ hp
    have hm' : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    have even : (m = 0 ∨ m = 2) → Witness T K r (label Fn F x) (c.2 + 2 * K * m) (2 * K + 1) := by
      intro hm2
      refine witness_of_arrows (Fn := Fn) rfl S hT (P := fun z =>
        0 ≤ pd z (Fn.u ((c.2 : ℤ) / 2 + K * m)) ∧ 0 ≤ pd z (Fn.u ((c.2 : ℤ) / 2 + K * m + K)))
        ?_ (closed_witness S hT hU (une _) (Or.inl (rot _)) (hw _ ?_))
      · intro p z hat h1 h2
        have := AQ m p z hat h1 (by push_cast at h2 ⊢; linarith)
        exact ⟨this.1, this.2.1⟩
      · rcases hm2 with rfl | rfl
        · left; congr 1 <;> simp
        · right
          have : (c.2 : ℤ) / 2 + K * ((2 : ℕ) : ℤ) + K = (c.2 : ℤ) / 2 + K + 2 * K := by
            push_cast; ring
          rw [this, Fn.u2]
    have odd : (m = 1 ∨ m = 3) → Witness T K r (label Fn F x) (c.2 + 2 * K * m) (2 * K + 1) := by
      intro hm2
      refine witness_of_arrows (Fn := Fn) rfl S hT (P := fun z =>
        0 ≤ pd z (Fn.u ((c.2 : ℤ) / 2 + K * m + K)) ∧ 0 ≤ pd z (Fn.u ((c.2 : ℤ) / 2 + K * m)))
        ?_ (closed_witness S hT hU (une _) (Or.inr (negJ _)) (hw _ ?_))
      · intro p z hat h1 h2
        have := AQ m p z hat h1 (by push_cast at h2 ⊢; linarith)
        exact ⟨this.2.1, this.1⟩
      · rcases hm2 with rfl | rfl
        · left; congr 1 <;> simp
        · right
          have : (c.2 : ℤ) / 2 + K * ((3 : ℕ) : ℤ) = (c.2 : ℤ) / 2 + K + 2 * K := by
            push_cast; ring
          rw [this, Fn.u2]
    rcases hm' with h | h | h | h
    · exact even (Or.inl h)
    · exact odd (Or.inl h)
    · exact even (Or.inr h)
    · exact odd (Or.inr h)

end

end Ring
