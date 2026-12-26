import Ring.Plane

/-! The counting argument behind rule 1' in the plane seen from a ray: triangles whose three
arrows are pairwise more than a quarter turn apart, and closed quarters that some triangle
must miss.  No angles, no measure: a double count over finitely many directions. -/

open Classical

noncomputable section

namespace Ring

/-- `z` lies in the closed quarter from the half-line of `d` to that of `J d`. -/
def InQ (d z : P2) : Prop := 0 ≤ pd z d ∧ 0 ≤ pd z (J d)

/-- `z` lies on the cross of `d`: it is orthogonal to `d` or to `J d`. -/
def OnCross (z d : P2) : Prop := pd z d = 0 ∨ pd z (J d) = 0

/-- `q` quarter turns. -/
def Jq : Fin 4 → P2 → P2
  | 0, d => d
  | 1, d => J d
  | 2, d => -d
  | 3, d => -(J d)

/-- The slope of the half-line of the cross of `z` that lies in the first quarter
(the half-line of `(1, 0)` included, that of `(0, 1)` not). -/
def sl (z : P2) : ℝ :=
  if 0 < z.1 * z.2 then z.2 / z.1 else if z.1 * z.2 < 0 then -z.1 / z.2 else 0

theorem pd2 (z z' d : P2) :
    pd z z' * pd d d = pd z d * pd z' d + pd z (J d) * pd z' (J d) := by
  simp [pd, J]; ring

theorem pd_self_pos {d : P2} (h : d ≠ 0) : 0 < pd d d := by
  have h0 := pd_self_nonneg d
  rcases h0.lt_or_eq with h1 | h1
  · exact h1
  · exfalso; apply h
    simp only [pd] at h1
    have e1 : d.1 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
    have e2 : d.2 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
    ext <;> simp [e1, e2]

theorem ne_zero_of_pd_ne {z w : P2} (h : pd z w ≠ 0) : z ≠ 0 := by
  rintro rfl; apply h; simp [pd]

/-- Two vectors in one closed quarter make an angle of at most a quarter turn. -/
theorem inQ_nonneg {d z z' : P2} (hd : d ≠ 0) (h : InQ d z) (h' : InQ d z') :
    0 ≤ pd z z' := by
  have h1 := pd2 z z' d
  have h2 := pd_self_pos hd
  have h3 : 0 ≤ pd z d * pd z' d := mul_nonneg h.1 h'.1
  have h4 : 0 ≤ pd z (J d) * pd z' (J d) := mul_nonneg h.2 h'.2
  by_contra hc
  push Not at hc
  nlinarith

theorem quad_count (α β : ℝ) (h : α ≠ 0 ∨ β ≠ 0) :
    (if 0 ≤ α ∧ 0 ≤ β then 1 else 0) + (if 0 ≤ β ∧ 0 ≤ -α then 1 else 0) +
      (if 0 ≤ -α ∧ 0 ≤ -β then 1 else 0) + (if 0 ≤ -β ∧ 0 ≤ α then 1 else 0) =
    1 + (if α = 0 ∨ β = 0 then 1 else 0 : ℕ) := by
  rcases lt_trichotomy α 0 with ha | ha | ha <;> rcases lt_trichotomy β 0 with hb | hb | hb
  · simp [ha.le, hb.le, not_le.mpr ha, not_le.mpr hb, ha.ne, hb.ne]
  · subst hb; simp [ha.le, not_le.mpr ha, ha.ne]
  · simp [ha.le, hb.le, not_le.mpr ha, not_le.mpr hb, ha.ne, hb.ne']
  · subst ha; simp [hb.le, not_le.mpr hb, hb.ne]
  · subst ha; subst hb; simp at h
  · subst ha; simp [hb.le, not_le.mpr hb, hb.ne']
  · simp [ha.le, hb.le, not_le.mpr ha, not_le.mpr hb, ha.ne', hb.ne]
  · subst hb; simp [ha.le, not_le.mpr ha, ha.ne']
  · simp [ha.le, hb.le, not_le.mpr ha, not_le.mpr hb, ha.ne', hb.ne']

theorem coords_ne {z d : P2} (hz : z ≠ 0) (hd : d ≠ 0) : pd z d ≠ 0 ∨ pd z (J d) ≠ 0 := by
  by_contra hc
  push Not at hc
  have h1 := pd2 z z d
  rw [hc.1, hc.2] at h1
  have h2 := pd_self_pos hz
  have h3 := pd_self_pos hd
  nlinarith

/-- A nonzero vector lies in exactly one of the four closed quarters of a cross, or in two
if it is on the cross. -/
theorem count_q {z d : P2} (hz : z ≠ 0) (hd : d ≠ 0) :
    ∑ q : Fin 4, (if InQ (Jq q d) z then 1 else 0) = 1 + (if OnCross z d then 1 else 0 : ℕ) := by
  have h : pd z d ≠ 0 ∨ pd z (J d) ≠ 0 := by
    by_contra hc
    push Not at hc
    have h1 := pd2 z z d
    rw [hc.1, hc.2] at h1
    have h2 := pd_self_pos hz
    have h3 := pd_self_pos hd
    nlinarith
  have e0 : InQ (Jq 0 d) z ↔ (0 ≤ pd z d ∧ 0 ≤ pd z (J d)) := Iff.rfl
  have e1 : InQ (Jq 1 d) z ↔ (0 ≤ pd z (J d) ∧ 0 ≤ -pd z d) := by
    show (0 ≤ pd z (J d) ∧ 0 ≤ pd z (J (J d))) ↔ _
    rw [J_J, pd_neg_right]
  have e2 : InQ (Jq 2 d) z ↔ (0 ≤ -pd z d ∧ 0 ≤ -pd z (J d)) := by
    show (0 ≤ pd z (-d) ∧ 0 ≤ pd z (J (-d))) ↔ _
    have : J (-d) = -(J d) := by ext <;> simp [J]
    rw [this, pd_neg_right, pd_neg_right]
  have e3 : InQ (Jq 3 d) z ↔ (0 ≤ -pd z (J d) ∧ 0 ≤ pd z d) := by
    show (0 ≤ pd z (-(J d)) ∧ 0 ≤ pd z (J (-(J d)))) ↔ _
    have : J (-(J d)) = d := by ext <;> simp [J]
    rw [this, pd_neg_right]
  rw [Fin.sum_univ_four]
  simp only [e0, e1, e2, e3]
  convert quad_count (pd z d) (pd z (J d)) h
  exact Iff.rfl

theorem sl_nonneg (z : P2) : 0 ≤ sl z := by
  unfold sl
  split_ifs with h1 h2
  · have hz : z.1 ≠ 0 := fun h => by rw [h, zero_mul] at h1; exact lt_irrefl _ h1
    have : z.2 / z.1 = (z.1 * z.2) / (z.1 * z.1) := by field_simp
    rw [this]; exact div_nonneg h1.le (mul_self_nonneg _)
  · have hz : z.2 ≠ 0 := fun h => by rw [h, mul_zero] at h2; exact lt_irrefl _ h2
    have : -z.1 / z.2 = (-(z.1 * z.2)) / (z.2 * z.2) := by field_simp
    rw [this]; exact div_nonneg (by linarith) (mul_self_nonneg _)
  · exact le_refl _

theorem sl_onCross (z : P2) : OnCross z (1, sl z) := by
  unfold sl
  split_ifs with h1 h2
  · have hz : z.1 ≠ 0 := fun h => by rw [h, zero_mul] at h1; exact lt_irrefl _ h1
    right; simp [pd, J]; field_simp; ring
  · have hz : z.2 ≠ 0 := fun h => by rw [h, mul_zero] at h2; exact lt_irrefl _ h2
    left; simp [pd]; field_simp; ring
  · have : z.1 * z.2 = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
    rcases mul_eq_zero.mp this with h | h
    · left; simp [pd, h]
    · right; simp [pd, J, h]

/-- A nonzero vector is on the cross of only one slope. -/
theorem onCross_unique {z : P2} (hz : z ≠ 0) {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (h : OnCross z (1, s)) (h' : OnCross z (1, s')) : s = s' := by
  have hp : 0 < 1 + s * s' := by positivity
  have hz' : ¬ (z.1 = 0 ∧ z.2 = 0) := fun ⟨a, b⟩ => hz (by ext <;> simp [a, b])
  simp only [OnCross, pd, J] at h h'
  rcases h with h | h <;> rcases h' with h' | h'
  · have : z.2 * (s - s') = 0 := by linear_combination h - h'
    rcases mul_eq_zero.mp this with e | e
    · exfalso; apply hz'; rw [e] at h; exact ⟨by linarith, e⟩
    · linarith
  · have : z.1 * (1 + s * s') = 0 := by linear_combination h - s * h'
    have e : z.1 = 0 := by
      rcases mul_eq_zero.mp this with e | e
      · exact e
      · linarith
    exfalso; apply hz'; rw [e] at h'; exact ⟨e, by linarith⟩
  · have : z.1 * (1 + s * s') = 0 := by linear_combination h' - s' * h
    have e : z.1 = 0 := by
      rcases mul_eq_zero.mp this with e | e
      · exact e
      · linarith
    exfalso; apply hz'; rw [e] at h; exact ⟨e, by linarith⟩
  · have : z.1 * (s - s') = 0 := by linear_combination h' - h
    rcases mul_eq_zero.mp this with e | e
    · exfalso; apply hz'; rw [e] at h; exact ⟨e, by linarith⟩
    · linarith

theorem onCross_Jq (q : Fin 4) (d b : P2) (h : OnCross (Jq q d) b) : OnCross b d := by
  have k1 : pd d b = pd b d := pd_comm _ _
  have k2 : pd d (J b) = -pd b (J d) := by simp [pd, J]; ring
  have k3 : pd (J d) b = pd b (J d) := pd_comm _ _
  have k4 : pd (J d) (J b) = pd b d := by rw [pd_J_J, pd_comm]
  have k5 : ∀ x y : P2, pd (-x) y = -pd x y := fun x y => by simp [pd]; ring
  unfold OnCross at *
  fin_cases q
  · change pd d b = 0 ∨ pd d (J b) = 0 at h
    rw [k1, k2, neg_eq_zero] at h; exact h
  · change pd (J d) b = 0 ∨ pd (J d) (J b) = 0 at h
    rw [k3, k4] at h; exact h.symm
  · change pd (-d) b = 0 ∨ pd (-d) (J b) = 0 at h
    rw [k5, k5, k1, k2, neg_eq_zero, neg_neg] at h; exact h
  · change pd (-(J d)) b = 0 ∨ pd (-(J d)) (J b) = 0 at h
    rw [k5, k5, k3, k4, neg_eq_zero, neg_eq_zero] at h; exact h.symm

theorem Jq_ne_zero (q : Fin 4) {d : P2} (h : d ≠ 0) : Jq q d ≠ 0 := by
  have hp := pd_self_pos h
  have : pd (Jq q d) (Jq q d) = pd d d := by
    fin_cases q
    · rfl
    · exact pd_J_J d d
    · show pd (-d) (-d) = _; simp [pd]
    · show pd (-(J d)) (-(J d)) = _; rw [← pd_J_J d d]; simp [pd]
  intro h0
  rw [h0] at this
  have h00 : pd (0 : P2) 0 = 0 := by simp [pd]
  linarith

/-- **The count.**  `X` is a finite set of triangles, each with three arrows that are pairwise
more than a quarter turn apart.  Every closed quarter, except those that start on the
crosses of at most two given vectors, contains no arrow of some triangle of `X`.  Then `X` has at least five
triangles. -/
theorem five_of_cover {ι : Type} (X : Finset ι) (arr : ι → Fin 3 → P2)
    (hneg : ∀ D ∈ X, ∀ i j, i ≠ j → pd (arr D i) (arr D j) < 0)
    (Bad : P2 → Prop) (B : Finset P2) (hB : B.card ≤ 2) (hB0 : ∀ b ∈ B, b ≠ 0)
    (hbad : ∀ d, d ≠ 0 → Bad d → ∃ b ∈ B, OnCross d b)
    (hcov : ∀ d, d ≠ 0 → ¬ Bad d → ∃ D ∈ X, ∀ i, ¬ InQ d (arr D i)) : 5 ≤ X.card := by
  by_contra hX
  push Not at hX
  have hz : ∀ D ∈ X, ∀ i, arr D i ≠ 0 := by
    intro D hD i
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, i ≠ j := ⟨i + 1, by fin_cases i <;> decide⟩
    exact ne_zero_of_pd_ne (hneg D hD i j hj).ne
  -- the slopes of all arrows, and three more
  let T : Finset ℝ := (X.biUnion fun D => Finset.univ.image fun i => sl (arr D i)) ∪ {0, 1, 2}
  have hT0 : ∀ s ∈ T, 0 ≤ s := by
    intro s hs
    simp only [T, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with ⟨D, _, i, rfl⟩ | rfl | rfl | rfl
    · exact sl_nonneg _
    all_goals norm_num
  have hTm : ∀ D ∈ X, ∀ i, sl (arr D i) ∈ T := by
    intro D hD i
    simp only [T, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact Or.inl ⟨D, hD, i, rfl⟩
  have hK : 3 ≤ T.card := by
    have h3 : ({0, 1, 2} : Finset ℝ).card = 3 :=
      Finset.card_eq_three.mpr ⟨0, 1, 2, by norm_num, by norm_num, by norm_num, rfl⟩
    rw [← h3]; exact Finset.card_le_card Finset.subset_union_right
  let I : Finset (ℝ × Fin 4) := T ×ˢ Finset.univ
  let d : ℝ × Fin 4 → P2 := fun p => Jq p.2 (1, p.1)
  have hd : ∀ p, d p ≠ 0 := fun p => Jq_ne_zero _ (by simp)
  let ind : ι → Fin 3 → ℝ × Fin 4 → ℕ := fun D i p => if InQ (d p) (arr D i) then 1 else 0
  -- every arrow lies in `|T| + 1` of the quarters
  have step1 : ∀ D ∈ X, ∀ i, ∑ p ∈ I, ind D i p = T.card + 1 := by
    intro D hD i
    have hzi := hz D hD i
    rw [Finset.sum_product]
    have : ∀ s ∈ T, ∑ q : Fin 4, ind D i (s, q)
        = 1 + (if OnCross (arr D i) (1, s) then 1 else 0) :=
      fun s _ => count_q hzi (by simp)
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      mul_one]
    congr 1
    rw [Finset.sum_eq_single_of_mem (sl (arr D i)) (hTm D hD i)]
    · rw [if_pos (sl_onCross _)]
    · intro s hs hne
      rw [if_neg]
      intro hc
      exact hne (onCross_unique hzi (hT0 s hs) (sl_nonneg _) hc (sl_onCross _))
  -- a quarter holds at most one arrow of a triangle
  have step2 : ∀ p, ∀ D ∈ X, ∑ i, ind D i p ≤ 1 := by
    intro p D hD
    have key : ∀ i j, i ≠ j → InQ (d p) (arr D i) → InQ (d p) (arr D j) → False := by
      intro i j hij h1 h2
      have := inQ_nonneg (hd p) h1 h2
      have := hneg D hD i j hij
      linarith
    rw [Fin.sum_univ_three]
    simp only [ind]
    split_ifs with h0 h1 h2 h2 h1 h2 h2 <;>
      first
        | omega
        | exact (key 0 1 (by decide) h0 h1).elim
        | exact (key 0 2 (by decide) h0 h2).elim
        | exact (key 1 2 (by decide) h1 h2).elim
  -- a quarter that is not bad misses a triangle
  have step3 : ∀ p, ∑ D ∈ X, ∑ i, ind D i p + (if Bad (d p) then 0 else 1) ≤ X.card := by
    intro p
    have hle : ∀ Y : Finset ι, Y ⊆ X → ∑ D ∈ Y, ∑ i, ind D i p ≤ Y.card := by
      intro Y hY
      calc ∑ D ∈ Y, ∑ i, ind D i p ≤ ∑ D ∈ Y, 1 :=
            Finset.sum_le_sum fun D hD => step2 p D (hY hD)
        _ = Y.card := by simp
    split_ifs with hb
    · simpa using hle X (Finset.Subset.refl _)
    · obtain ⟨D0, hD0, hmiss⟩ := hcov (d p) (hd p) hb
      have h0 : ∑ i, ind D0 i p = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        simp only [ind]; rw [if_neg (hmiss i)]
      have h1 := Finset.add_sum_erase X (fun D => ∑ i, ind D i p) hD0
      have h2 := hle (X.erase D0) (Finset.erase_subset _ _)
      have h3 := Finset.card_erase_of_mem hD0
      have h4 : 0 < X.card := Finset.card_pos.mpr ⟨D0, hD0⟩
      simp only [h0, zero_add] at h1
      omega
  -- at most eight quarters are bad
  have step4 : (I.filter fun p => Bad (d p)).card ≤ 8 := by
    have hsub : (I.filter fun p => Bad (d p)) ⊆
        (B.image sl) ×ˢ (Finset.univ : Finset (Fin 4)) := by
      intro p hp
      simp only [Finset.mem_filter, I, Finset.mem_product, Finset.mem_univ, and_true] at hp
      simp only [Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_image]
      obtain ⟨b, hb, h⟩ := hbad (d p) (hd p) hp.2
      exact ⟨b, hb, onCross_unique (hB0 b hb) (sl_nonneg _) (hT0 _ hp.1) (sl_onCross _)
        (onCross_Jq _ _ _ h)⟩
    calc (I.filter fun p => Bad (d p)).card
        ≤ ((B.image sl) ×ˢ (Finset.univ : Finset (Fin 4))).card := Finset.card_le_card hsub
      _ = (B.image sl).card * 4 := by simp
      _ ≤ 2 * 4 := Nat.mul_le_mul_right 4 (le_trans Finset.card_image_le hB)
  -- the double count
  have hI : I.card = T.card * 4 := by simp [I]
  have total : ∑ D ∈ X, ∑ i, ∑ p ∈ I, ind D i p = X.card * (3 * (T.card + 1)) := by
    have : ∀ D ∈ X, ∑ i, ∑ p ∈ I, ind D i p = 3 * (T.card + 1) := by
      intro D hD
      rw [Finset.sum_congr rfl fun i _ => step1 D hD i]
      simp
    rw [Finset.sum_congr rfl this]; simp
  have swap : ∑ D ∈ X, ∑ i, ∑ p ∈ I, ind D i p = ∑ p ∈ I, ∑ D ∈ X, ∑ i, ind D i p := by
    calc ∑ D ∈ X, ∑ i, ∑ p ∈ I, ind D i p = ∑ D ∈ X, ∑ p ∈ I, ∑ i, ind D i p :=
          Finset.sum_congr rfl (fun D _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  have bound : ∑ p ∈ I, (∑ D ∈ X, ∑ i, ind D i p + (if Bad (d p) then 0 else 1))
      ≤ I.card * X.card := by
    calc _ ≤ ∑ p ∈ I, X.card := Finset.sum_le_sum fun p _ => step3 p
      _ = I.card * X.card := by simp
  rw [Finset.sum_add_distrib, ← swap, total] at bound
  have good : ∑ p ∈ I, (if Bad (d p) then 0 else 1) + (I.filter fun p => Bad (d p)).card
      = I.card := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    have : ∀ p ∈ I, (if Bad (d p) then 0 else 1) + (if Bad (d p) then 1 else 0) = 1 := by
      intro p _; split_ifs <;> rfl
    rw [Finset.sum_congr rfl this]; simp
  rw [hI] at bound good
  -- |X| ≤ 4 and |T| ≥ 3 now contradict each other
  have h1 : X.card * (T.card + 1) * 3 + T.card * 4 ≤ T.card * 4 * X.card + 8 := by
    have := bound; have := good; have := step4
    nlinarith
  have h2 : X.card * T.card ≤ 4 * T.card := Nat.mul_le_mul_right _ (by omega)
  have h3 : 3 * X.card ≤ X.card * T.card := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hK
  nlinarith

end Ring
