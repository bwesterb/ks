import TwoGrams.Rows

/-!
# 078c: two placements at any distance

READ THIS.  `far`: unit vectors with consistent orientations; `far_signs`: independent signs for the frames, no assumption on orientations.
No hypothesis from outside, no computer result, no bound on the number of rays.
-/

open scoped InnerProductSpace
open TriangleRules ThreeSquares RamseyTest

namespace TwoGrams

variable {V B L : Type*} {G : SimpleGraph V} {t : B → Fin 3 → V} {x y : V → E} {z : B → Fin 3 → E}

theorem Family.frame (h : Family G t x) (b : B) : Frame (x (t b 0)) (x (t b 1)) (x (t b 2)) :=
  ⟨⟨unit_inner (h.unit _), unit_inner (h.unit _), unit_inner (h.unit _)⟩, h.right _ _ (h.base b 0 1 (by decide)), h.right _ _ (h.base b 0 2 (by decide)), h.right _ _ (h.base b 1 2 (by decide))⟩

theorem FrameSigns.frame (h : Family G t x) (hy : Placement G y) (hz : FrameSigns t x y z) (b : B) : Frame (z b 0) (z b 1) (z b 2) := by
  have u : ∀ k, ⟪z b k, z b k⟫_ℝ = 1 := fun k => by
    rcases hz.sign b k with e | e <;> rw [e]
    · exact unit_inner (hy.unit _)
    · rw [inner_neg_neg]; exact unit_inner (hy.unit _)
  have o : ∀ k l, k ≠ l → ⟪z b k, z b l⟫_ℝ = 0 := fun k l kl => by
    have := hy.right _ _ (h.base b k l kl)
    rcases hz.sign b k with e | e <;> rcases hz.sign b l with e' | e' <;> rw [e, e'] <;> simp [inner_neg_left, inner_neg_right, this]
  exact ⟨⟨u 0, u 1, u 2⟩, o 0 1 (by decide), o 0 2 (by decide), o 1 2 (by decide)⟩

/-- Two rays off one exceptional line are joined off that line. -/
theorem Family.walk (h : Family G t x) {a : E} (a0 : a ≠ 0) {v w : V} (hv : ∀ s : ℝ, a ≠ s • x v) (hw : ∀ s : ℝ, a ≠ s • x w) :
    Relation.ReflTransGen (fun v w => G.Adj v w ∧ (∀ s : ℝ, a ≠ s • x v) ∧ ∀ s : ℝ, a ≠ s • x w) v w := by
  by_cases hh : ∃ u, ∃ s : ℝ, a = s • x u
  · obtain ⟨u, s, e⟩ := hh
    have s0 : s ≠ 0 := by rintro rfl; exact a0 (by rw [e, zero_smul])
    have off : ∀ v, v ≠ u → ∀ r : ℝ, a ≠ r • x v := fun v n r k => h.lines v u n (s⁻¹ * r) (by rw [mul_smul, ← k, e, smul_smul, inv_mul_cancel₀ s0, one_smul])
    have vu : v ≠ u := by rintro rfl; exact hv s e
    have wu : w ≠ u := by rintro rfl; exact hw s e
    have p := h.without u ⟨v, vu⟩ ⟨w, wu⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at p
    exact Relation.ReflTransGen.lift (Subtype.val : {w // w ≠ u} → V) (fun p q pq => ⟨pq, off _ p.2, off _ q.2⟩) _ _ p
  · push Not at hh
    have p := h.connected.preconnected v w
    rw [SimpleGraph.reachable_iff_reflTransGen] at p
    exact Relation.ReflTransGen.mono (fun p q pq => ⟨pq, hh p, hh q⟩) _ _ p

/-- **Signs of the bases agree** if they do not change along a right angle off the line of `a`. -/
theorem Family.signs (h : Family G t x) {a : E} (a0 : a ≠ 0) (S : B → ℝ → Prop) (ex : ∀ b, ∃ s, S b s)
    (step : ∀ b k b' k', G.Adj (t b k) (t b' k') → (∀ s : ℝ, a ≠ s • x (t b k)) → (∀ s : ℝ, a ≠ s • x (t b' k')) → ∀ s, S b s → S b' s) : ∃ s, ∀ b, S b s := by
  -- two rays of one base are never both on the line of `a`
  have two : ∀ b k l, k ≠ l → (∀ s : ℝ, a ≠ s • x (t b k)) ∨ ∀ s : ℝ, a ≠ s • x (t b l) := fun b k l kl => by
    by_contra n; push Not at n
    obtain ⟨⟨r, e1⟩, r', e2⟩ := n
    have : ⟪a, a⟫_ℝ = 0 := by
      have : ⟪a, a⟫_ℝ = ⟪r • x (t b k), r' • x (t b l)⟫_ℝ := by rw [← e1, ← e2]
      rw [this, real_inner_smul_left, real_inner_smul_right, h.right _ _ (h.base b k l kl), mul_zero, mul_zero]
    exact a0 (inner_self_eq_zero.1 this)
  have mate : ∀ b k, ∃ l, k ≠ l ∧ ∀ s : ℝ, a ≠ s • x (t b l) := fun b k => by
    rcases two b (k + 1) (k + 2) (by fin_cases k <;> decide) with e | e
    exacts [⟨_, by fin_cases k <;> decide, e⟩, ⟨_, by fin_cases k <;> decide, e⟩]
  -- two bases with a common ray off the line
  have share : ∀ b k b' k', t b k = t b' k' → (∀ s : ℝ, a ≠ s • x (t b k)) → ∀ s, S b s → S b' s := fun b k b' k' e off s hs => by
    obtain ⟨l, kl, hl⟩ := mate b k
    exact step b l b' k' (e ▸ h.base b l k kl.symm) hl (e ▸ off) s hs
  obtain ⟨v₀⟩ := h.connected.nonempty
  obtain ⟨b₀, -, -⟩ := h.cover v₀
  obtain ⟨l₀, -, off₀⟩ := mate b₀ 0
  obtain ⟨s, hs⟩ := ex b₀
  have reach : ∀ w, (∀ s : ℝ, a ≠ s • x w) → ∀ b k, t b k = w → S b s := fun w hw => by
    have p := h.walk a0 off₀ hw
    induction p with
    | refl => exact fun b k e => share b₀ l₀ b k e.symm off₀ s hs
    | @tail p q _ pq ih =>
      intro b k e
      obtain ⟨b', k', e'⟩ := h.cover p
      exact step b' k' b k (by rw [e, e']; exact pq.1) (e' ▸ pq.2.1) (e ▸ pq.2.2) s (ih pq.2.1 b' k' e')
  exact ⟨s, fun b => by obtain ⟨l, -, off⟩ := mate b 0; exact reach _ off b l rfl⟩

/-- **The core of 078c.**  If `xᵀ A y = c` on all rows, `(A, c)` not zero, then all frame maps are one rotation. -/
theorem one_rotation (h : Family G t x) (hy : Placement G y) (hz : FrameSigns t x y z) {α : E →ₗ[ℝ] E} {c : ℝ} (n : ¬(α = 0 ∧ c = 0)) (ray : ∀ b k, ⟪α (x (t b k)), z b k⟫_ℝ = c)
    (bis : ∀ b k b' k', G.Adj (t b k) (t b' k') → ⟪α (x (t b k)), z b' k'⟫_ℝ + ⟪α (x (t b' k')), z b k⟫_ℝ = 0) : ∃ Q : E ≃ₗᵢ[ℝ] E, ∀ b k, z b k = Q (x (t b k)) := by
  choose Q rot hQ using fun b => exists_rot (h.frame b) (hz.frame h hy b) (hz.orient b)
  have tw : ∀ b, ∃ a, Twist α c (Q b) a := fun b => by
    refine exists_twist (h.frame b) (Q b) ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [hQ]
    exacts [ray _ _, ray _ _, ray _ _, bis _ _ _ _ (h.base b 0 1 (by decide)), bis _ _ _ _ (h.base b 0 2 (by decide)), bis _ _ _ _ (h.base b 1 2 (by decide))]
  obtain ⟨v₀⟩ := h.connected.nonempty
  obtain ⟨b₀, -, -⟩ := h.cover v₀
  obtain ⟨a, ha⟩ := tw b₀
  have all : ∀ b, Twist α c (Q b) a ∨ Twist α c (Q b) (-a) := fun b => by
    obtain ⟨a', h'⟩ := tw b
    rcases ha.unique h' with rfl | rfl
    exacts [Or.inl h', Or.inr h']
  have nz : c ≠ 0 ∨ a ≠ 0 := by
    by_contra k; push Not at k
    refine n ⟨LinearMap.ext fun p => ?_, k.1⟩
    rw [ha p, k.1, k.2, zero_smul, cr_zero, sub_zero, map_zero, LinearMap.zero_apply]
  -- the sign of a base
  let S : B → ℝ → Prop := fun b s => (s = 1 ∨ s = -1) ∧ Twist α c (Q b) (s • a)
  have ex : ∀ b, ∃ s, S b s := fun b => (all b).elim (fun k => ⟨1, Or.inl rfl, by rwa [one_smul]⟩) fun k => ⟨-1, Or.inr rfl, by rwa [neg_one_smul]⟩
  have im : ∀ b k b' k', G.Adj (t b k) (t b' k') → ⟪z b k, z b' k'⟫_ℝ = 0 := fun b k b' k' e => by
    have := hy.right _ _ e
    rcases hz.sign b k with e | e <;> rcases hz.sign b' k' with e' | e' <;> rw [e, e'] <;> simp [inner_neg_left, inner_neg_right, this]
  suffices one : ∃ s, ∀ b, S b s by
    obtain ⟨s, hs⟩ := one
    have sa : c ≠ 0 ∨ s • a ≠ 0 := nz.imp_right fun k => smul_ne_zero (by rcases (hs b₀).1 with e | e <;> rw [e] <;> norm_num) k
    exact ⟨Q b₀, fun b k => by rw [← hQ b k]; exact Twist.same (rot b₀) (rot b) sa (hs b₀).2 (hs b).2 _⟩
  by_cases a0 : a = 0
  · refine ⟨1, fun b => ⟨Or.inl rfl, ?_⟩⟩
    obtain ⟨s, -, k⟩ := ex b
    rwa [a0, smul_zero] at k ⊢
  -- no change of the sign along a right angle off the line of `a`
  have step : ∀ b k b' k', G.Adj (t b k) (t b' k') → (∀ s : ℝ, a ≠ s • x (t b k)) → (∀ s : ℝ, a ≠ s • x (t b' k')) → ∀ s, S b s → S b' s := fun b k b' k' e h1 h2 s hs => by
    obtain ⟨s', hs'⟩ := ex b'
    by_cases ss : s' = s
    · rwa [ss] at hs'
    exfalso
    have opp : s' • a = -(s • a) := by
      rw [← neg_smul]; congr 1
      rcases hs.1 with rfl | rfl <;> rcases hs'.1 with rfl | rfl <;> first | exact absurd rfl ss | norm_num
    have k2 := hs'.2
    rw [opp] at k2
    have s0 : s ≠ 0 := by rcases hs.1 with e | e <;> rw [e] <;> norm_num
    have fin := Twist.edge (rot b) (rot b') hs.2 k2 (unit_inner (h.unit _)) (unit_inner (h.unit _)) (h.right _ _ e) (by rw [hQ, hQ]; exact im _ _ _ _ e) (by rw [hQ, hQ]; exact bis _ _ _ _ e)
    rcases fin with ⟨r, k⟩ | ⟨r, k⟩
    · exact h1 (s⁻¹ * r) (by rw [mul_smul, ← k, smul_smul, inv_mul_cancel₀ s0, one_smul])
    · exact h2 (s⁻¹ * r) (by rw [mul_smul, ← k, smul_smul, inv_mul_cancel₀ s0, one_smul])
  exact h.signs a0 S ex step

/-- **078c, independent choices of the frame signs**: `z b k = ± y (t b k)`, one label for each incidence of a ray and a base; for every right angle and all choices of incidences at its two
ends one bisector.  If the placements are not congruent as labelled ray systems, the ranks are nine and ten. -/
theorem far_signs [Fintype L] {X Y : L → E} (h : Family G t x) (hy : Placement G y) (hz : FrameSigns t x y z)
    (hl : Enlarged (fun i j : B × Fin 3 => G.Adj (t i.1 i.2) (t j.1 j.2)) (fun i => x (t i.1 i.2)) (fun i => z i.1 i.2) X Y) (nc : ¬SameRays x y) : FullRank X Y := by
  refine fullRank_iff.2 fun α c k => ?_
  by_contra n
  obtain ⟨k1, k2⟩ := hl.tests k
  obtain ⟨Q, hQ⟩ := one_rotation h hy hz n (fun b k => k1 (b, k)) fun b k b' k' e => k2 (b, k) (b', k') e
  refine nc ⟨Q, fun v => ?_⟩
  obtain ⟨b, k, rfl⟩ := h.cover v
  rcases hz.sign b k with e | e
  · exact Or.inl (by rw [← hQ, e])
  · exact Or.inr (by rw [← hQ, e, neg_neg])

/-- **078c, the main theorem**: unit vectors `x v`, `y v` such that every base has the same oriented determinant in both placements; the list has all pairs `(x v, y v)` and one paired
bisector for each right angle.  If no isometry takes every `x v` to `y v`, the ranks are nine and ten. -/
theorem far [Fintype L] {X Y : L → E} (h : Family G t x) (hy : Placement G y) (or : ∀ b, orient (fun k => y (t b k)) = orient fun k => x (t b k)) (hl : Enlarged G.Adj x y X Y)
    (nc : ¬∃ Q : E ≃ₗᵢ[ℝ] E, ∀ v, y v = Q (x v)) : FullRank X Y := by
  refine fullRank_iff.2 fun α c k => ?_
  by_contra n
  obtain ⟨k1, k2⟩ := hl.tests k
  obtain ⟨Q, hQ⟩ := one_rotation (z := fun b k => y (t b k)) h hy ⟨fun _ _ => Or.inl rfl, or⟩ n (fun b k => k1 _) fun b k b' k' e => k2 _ _ e
  refine nc ⟨Q, fun v => ?_⟩
  obtain ⟨b, k, rfl⟩ := h.cover v
  exact hQ b k

/-- As in the text: not congruent as labelled ray systems. -/
theorem far_rays [Fintype L] {X Y : L → E} (h : Family G t x) (hy : Placement G y) (or : ∀ b, orient (fun k => y (t b k)) = orient fun k => x (t b k)) (hl : Enlarged G.Adj x y X Y)
    (nc : ¬SameRays x y) : FullRank X Y := far h hy or hl fun ⟨Q, hQ⟩ => nc ⟨Q, fun v => Or.inl (hQ v)⟩

/-- Congruent unit vectors never give full rank, so the condition in `far` is exact. -/
theorem not_fullRank_of_congruent [Fintype L] {X Y : L → E} (Q : E ≃ₗᵢ[ℝ] E) (h : ∀ l, Y l = Q (X l)) : ¬FullRank X Y := fun k => by
  let α : E →ₗ[ℝ] E := Q.toLinearEquiv.toLinearMap ∘ₗ
    { toFun := cr !₂[1, 0, 0], map_add' := cr_add_right _, map_smul' := fun r p => cr_smul_right _ p r }
  have e := (fullRank_iff.1 k α 0 fun l => by
    rw [h]
    change ⟪Q (cr !₂[1, 0, 0] (X l)), Q (X l)⟫_ℝ = 0
    rw [Q.inner_map_map, real_inner_comm, inner_cr_right]).1
  have := congrArg (fun f : E →ₗ[ℝ] E => f !₂[0, 1, 0]) e
  change Q (cr !₂[1, 0, 0] !₂[0, 1, 0]) = 0 at this
  have := congrArg (fun p : E => p 2) ((map_eq_zero_iff Q Q.injective).1 this)
  simp [cr] at this

/-- **Exactly the congruent placements fail.** -/
theorem far_iff [Fintype L] {X Y : L → E} (h : Family G t x) (hy : Placement G y) (or : ∀ b, orient (fun k => y (t b k)) = orient fun k => x (t b k)) (hl : Enlarged G.Adj x y X Y)
    (only : ∀ l, (∃ i, X l = x i ∧ Y l = y i) ∨ ∃ i j, ∃ s : ℝ, X l = (√2)⁻¹ • (x i + s • x j) ∧ Y l = (√2)⁻¹ • (y i + s • y j)) :
    FullRank X Y ↔ ¬∃ Q : E ≃ₗᵢ[ℝ] E, ∀ v, y v = Q (x v) :=
  ⟨fun k ⟨Q, hQ⟩ => not_fullRank_of_congruent Q (fun l => by
    rcases only l with ⟨i, e1, e2⟩ | ⟨i, j, s, e1, e2⟩
    · rw [e1, e2, hQ]
    · rw [e1, e2, hQ, hQ, map_smul, map_add, map_smul]) k, far h hy or hl⟩

/-- The signs of the frames can always be chosen. -/
theorem exists_signs (h : Family G t x) (hy : Placement G y) : ∃ z, FrameSigns t x y z := by
  have one : ∀ {f : Fin 3 → E}, Frame (f 0) (f 1) (f 2) → orient f = 1 ∨ orient f = -1 := fun {f} hf => by
    have e := (hf.rot).inner (cr (f 1) (f 2)) (cr (f 1) (f 2))
    rw [inner_cr_left, inner_cr_right, inner_cr_cr, hf.unit.2.1, hf.unit.2.2, hf.orth.2.2] at e
    exact mul_self_eq_one_iff.1 (by unfold orient; linarith)
  have fy : ∀ b, Frame (y (t b 0)) (y (t b 1)) (y (t b 2)) := fun b =>
    ⟨⟨unit_inner (hy.unit _), unit_inner (hy.unit _), unit_inner (hy.unit _)⟩, hy.right _ _ (h.base b 0 1 (by decide)), hy.right _ _ (h.base b 0 2 (by decide)), hy.right _ _ (h.base b 1 2 (by decide))⟩
  have : ∀ b, ∃ z : Fin 3 → E, (∀ k, z k = y (t b k) ∨ z k = -y (t b k)) ∧ orient z = orient fun k => x (t b k) := fun b => by
    by_cases e : orient (fun k => y (t b k)) = orient fun k => x (t b k)
    · exact ⟨_, fun _ => Or.inl rfl, e⟩
    · refine ⟨fun k => -y (t b k), fun _ => Or.inr rfl, ?_⟩
      have neg : orient (fun k => -y (t b k)) = -orient fun k => y (t b k) := by simp only [orient, inner_eq]; simp [cr]; ring
      rw [neg]
      rcases one (f := fun k => y (t b k)) (fy b) with e1 | e1 <;> rcases one (f := fun k => x (t b k)) (h.frame b) with e2 | e2 <;> rw [e1, e2] at e ⊢ <;> first | exact absurd rfl e | norm_num
  choose z hz using this
  exact ⟨z, fun b => (hz b).1, fun b => (hz b).2⟩

end TwoGrams
