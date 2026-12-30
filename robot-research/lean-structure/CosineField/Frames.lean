import CosineField.Core

/-! # What an uncolourable set contains: interior rays, minimal lists, coordinate planes -/

open scoped InnerProductSpace
open TriangleRules

namespace CosineField

variable {V : Type}

/-! ### An orthogonal pair of interior rays in every frame -/

/-- The octant of the first axis, closed: no two orthogonal vectors with first coordinate not 0. -/
def Oct (p : Fin 3 → ℝ) : Prop := p 0 ≠ 0 ∧ 0 ≤ p 0 * p 1 ∧ 0 ≤ p 0 * p 2

theorem oct_not_orth {p q : Fin 3 → ℝ} (hp : Oct p) (hq : Oct q) :
    p 0 * q 0 + p 1 * q 1 + p 2 * q 2 ≠ 0 := by
  intro h
  have h1 := mul_nonneg hp.2.1 hq.2.1
  have h2 := mul_nonneg hp.2.2 hq.2.2
  have h3 : 0 < (p 0 * q 0) ^ 2 := by have := hp.1; have := hq.1; positivity
  have : (p 0 * q 0) * (p 0 * q 0 + p 1 * q 1 + p 2 * q 2) = 0 := by rw [h, mul_zero]
  nlinarith

theorem sign_flip {a b c d : ℝ} (h : a * c + b * d = 0) (hab : a * b < 0) : 0 ≤ c * d := by
  have hb : b ≠ 0 := by rintro rfl; simp at hab
  have h1 : b ^ 2 * (c * d) = -(a * b) * c ^ 2 := by linear_combination b * c * h
  have h2 : 0 ≤ b ^ 2 * (c * d) := by rw [h1]; exact mul_nonneg (by linarith) (sq_nonneg _)
  exact nonneg_of_mul_nonneg_right h2 (by positivity)

/-- One case of `oct_plane`: `p = (p0, 0, p2)`; written with nine numbers so that the last two
coordinates can be exchanged. -/
theorem oct_half {p0 p2 q0 q1 q2 r0 r1 r2 : ℝ} (hp : p0 ≠ 0) (hq : q0 = 0 ∨ q1 = 0 ∨ q2 = 0)
    (hq0 : q0 ≠ 0 ∨ q1 ≠ 0 ∨ q2 ≠ 0) (hr0 : r0 ≠ 0 ∨ r1 ≠ 0 ∨ r2 ≠ 0)
    (pq : p0 * q0 + p2 * q2 = 0) (pr : p0 * r0 + p2 * r2 = 0)
    (qr : q0 * r0 + q1 * r1 + q2 * r2 = 0) :
    0 ≤ p0 * p2 ∨ (q0 ≠ 0 ∧ 0 ≤ q0 * q1 ∧ 0 ≤ q0 * q2) ∨
      (r0 ≠ 0 ∧ 0 ≤ r0 * r1 ∧ 0 ≤ r0 * r2) := by
  rcases le_or_gt 0 (p0 * p2) with h | h
  · exact Or.inl h
  have hp2 : p2 ≠ 0 := by rintro rfl; simp at h
  have z : ∀ s0 s2 : ℝ, p0 * s0 + p2 * s2 = 0 → s0 = 0 → s2 = 0 := by
    rintro s0 s2 e rfl; simpa [hp2] using e
  have z' : ∀ s0 s2 : ℝ, p0 * s0 + p2 * s2 = 0 → s2 = 0 → s0 = 0 := by
    rintro s0 s2 e rfl; simpa [hp] using e
  right
  by_cases h0 : q0 = 0
  · have h2 := z _ _ pq h0
    have h1 : q1 ≠ 0 := by simpa [h0, h2] using hq0
    have hr1 : r1 = 0 := by simpa [h0, h2, h1] using qr
    right
    refine ⟨fun h3 => ?_, by simp [hr1], sign_flip pr h⟩
    simp [h3, z _ _ pr h3, hr1] at hr0
  · have h2 : q2 ≠ 0 := fun h => h0 (z' _ _ pq h)
    have h1 : q1 = 0 := by simpa [h0, h2] using hq
    exact Or.inl ⟨h0, by simp [h1], sign_flip pq h⟩

theorem oct_half' {p q r : Fin 3 → ℝ} (h0 : p 0 ≠ 0) (hp : ∃ i, p i = 0) (hq : ∃ i, q i = 0)
    (q0 : ∃ i, q i ≠ 0) (r0 : ∃ i, r i ≠ 0)
    (pq : p 0 * q 0 + p 1 * q 1 + p 2 * q 2 = 0) (pr : p 0 * r 0 + p 1 * r 1 + p 2 * r 2 = 0)
    (qr : q 0 * r 0 + q 1 * r 1 + q 2 * r 2 = 0) : Oct p ∨ Oct q ∨ Oct r := by
  simp only [Fin.exists_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.exists_iff,
    or_false, h0, false_or] at hp hq q0 r0
  unfold Oct
  rcases hp with h1 | h2
  · rw [h1] at pq pr
    rcases oct_half (p2 := p 2) h0 hq q0 r0 (by linarith) (by linarith) qr with h | h | h
    · exact Or.inl ⟨h0, by simp [h1], h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rw [h2] at pq pr
    rcases oct_half (p2 := p 1) (q0 := q 0) (r0 := r 0) (q1 := q 2) (q2 := q 1) (r1 := r 2)
      (r2 := r 1) h0 (by tauto) (by tauto)
      (by tauto) (by linarith) (by linarith) (by linarith) with h | h | h
    · exact Or.inl ⟨h0, h, by simp [h2]⟩
    · exact Or.inr (Or.inl ⟨h.1, h.2.2, h.2.1⟩)
    · exact Or.inr (Or.inr ⟨h.1, h.2.2, h.2.1⟩)

/-- Two orthogonal rays in coordinate planes: one of them, or the third ray, is in the octant. -/
theorem oct_plane {p q r : Fin 3 → ℝ} (hp : ∃ i, p i = 0) (hq : ∃ i, q i = 0)
    (p0 : ∃ i, p i ≠ 0) (q0 : ∃ i, q i ≠ 0) (r0 : ∃ i, r i ≠ 0)
    (pq : p 0 * q 0 + p 1 * q 1 + p 2 * q 2 = 0) (pr : p 0 * r 0 + p 1 * r 1 + p 2 * r 2 = 0)
    (qr : q 0 * r 0 + q 1 * r 1 + q 2 * r 2 = 0) : Oct p ∨ Oct q ∨ Oct r := by
  by_cases h0 : p 0 = 0
  · by_cases h1 : q 0 = 0
    · right; right
      have p' : p 1 ≠ 0 ∨ p 2 ≠ 0 := by
        simpa [Fin.exists_fin_succ, h0] using p0
      have q' : q 1 ≠ 0 ∨ q 2 ≠ 0 := by
        simpa [Fin.exists_fin_succ, h1] using q0
      rw [h0] at pq pr
      rw [h1] at pq qr
      have hd : p 1 * q 2 - p 2 * q 1 ≠ 0 := by
        intro hd
        have e : (p 1 ^ 2 + p 2 ^ 2) * (q 1 ^ 2 + q 2 ^ 2) = 0 := by
          linear_combination (p 1 * q 1 + p 2 * q 2) * pq + (p 1 * q 2 - p 2 * q 1) * hd
        have a1 : 0 < p 1 ^ 2 + p 2 ^ 2 := by rcases p' with h | h <;> positivity
        have a2 : 0 < q 1 ^ 2 + q 2 ^ 2 := by rcases q' with h | h <;> positivity
        exact (mul_pos a1 a2).ne' e
      have r1 : r 1 = 0 := (mul_eq_zero.1 (show (p 1 * q 2 - p 2 * q 1) * r 1 = 0 by
        linear_combination q 2 * pr - p 2 * qr)).resolve_left hd
      have r2 : r 2 = 0 := (mul_eq_zero.1 (show (p 1 * q 2 - p 2 * q 1) * r 2 = 0 by
        linear_combination p 1 * qr - q 1 * pr)).resolve_left hd
      have r0' : r 0 ≠ 0 := by simpa [Fin.exists_fin_succ, r1, r2] using r0
      exact ⟨r0', by simp [r1], by simp [r2]⟩
    · have := oct_half' h1 hq hp p0 r0 (by linarith) qr pr
      tauto
  · exact oct_half' h0 hp hq q0 r0 pq pr qr

/-- **In any frame** (its axes need not belong to the system) there are two orthogonal interior
rays, both in one base. -/
theorem interior_pair {x : V → E} (hx : IsKS x) {e : Fin 3 → E} (he : IsAxes e) :
    ∃ v w, ⟪x v, x w⟫_ℝ = 0 ∧ Interior e (x v) ∧ Interior e (x w) := by
  have inn : ∀ v w, ⟪x v, x w⟫_ℝ = coord e (x v) 0 * coord e (x w) 0 +
      coord e (x v) 1 * coord e (x w) 1 + coord e (x v) 2 * coord e (x w) 2 := fun v w => by
    rw [he.inner, Fin.sum_univ_three]
  obtain ⟨p, q, r, -, -, -, pq, pr, qr, hp, hq, hr⟩ := hx.uncolourable {v | Oct (coord e (x v))}
    (fun v hv w hw _ h => oct_not_orth hv hw ((inn v w).symm.trans h))
  have n := fun v => he.exists_ne (hx.ne_zero v)
  have non : ∀ v, ¬Interior e (x v) → ∃ i, coord e (x v) i = 0 := fun v h => by
    unfold Interior at h; push Not at h; exact h
  have sw : ∀ v w, ⟪x v, x w⟫_ℝ = 0 → ⟪x w, x v⟫_ℝ = 0 := fun v w h => by rwa [real_inner_comm]
  have go : ∀ a b d, ⟪x a, x b⟫_ℝ = 0 → ⟪x a, x d⟫_ℝ = 0 → ⟪x b, x d⟫_ℝ = 0 →
      ¬Oct (coord e (x a)) → ¬Oct (coord e (x b)) → ¬Oct (coord e (x d)) →
      Interior e (x a) ∨ Interior e (x b) := by
    intro a b d h1 h2 h3 k1 k2 k3
    by_contra h
    rw [not_or] at h
    rcases oct_plane (non a h.1) (non b h.2) (n a) (n b) (n d) ((inn _ _).symm.trans h1)
      ((inn _ _).symm.trans h2) ((inn _ _).symm.trans h3) with h | h | h
    exacts [k1 h, k2 h, k3 h]
  have a1 := go p q r pq pr qr hp hq hr
  have a2 := go p r q pr pq (sw _ _ qr) hp hr hq
  have a3 := go q r p qr (sw _ _ pq) (sw _ _ pr) hq hr hp
  by_cases ip : Interior e (x p)
  · rcases a3 with h | h
    · exact ⟨p, q, pq, ip, h⟩
    · exact ⟨p, r, pr, ip, h⟩
  · exact ⟨q, r, qr, a1.resolve_left ip, a2.resolve_left ip⟩

/-! ### Minimal lists -/

/-- Compactness: finitely many bases are uncolourable already, also if `V` is infinite. -/
theorem exists_finite {x : V → E} (hx : IsKS x) : ∃ T : Finset (Fin 3 → V),
    (∀ b ∈ T, IsAxes (x ∘ b)) ∧
    ∀ c : Set V, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪x v, x w⟫_ℝ ≠ 0) → ∃ b ∈ T, ∀ i, b i ∉ c := by
  classical
  let K : Set (V → Bool) := {c | ∀ v w, c v = true → c w = true → v ≠ w → ⟪x v, x w⟫_ℝ ≠ 0}
  let B := {b : Fin 3 → V // IsAxes (x ∘ b)}
  let Z : B → Set (V → Bool) := fun b => {c | ∃ i, c (b.1 i) = true}
  have ev : ∀ v, IsClosed {c : V → Bool | c v = true} := fun v =>
    isClosed_eq (continuous_apply v) continuous_const
  have ev' : ∀ v, IsClosed {c : V → Bool | ¬c v = true} := fun v => by
    have : {c : V → Bool | ¬c v = true} = {c | c v = false} := by ext c; simp
    rw [this]; exact isClosed_eq (continuous_apply v) continuous_const
  have hK : IsClosed K := by
    have : K = ⋂ v, ⋂ w, ({c | ¬c v = true} ∪ ({c | ¬c w = true} ∪
        {_c | v ≠ w → ⟪x v, x w⟫_ℝ ≠ 0})) := by
      ext c; simp only [K, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union]
      exact forall_congr' fun v => forall_congr' fun w => by tauto
    rw [this]
    exact isClosed_iInter fun v => isClosed_iInter fun w =>
      (ev' v).union ((ev' w).union isClosed_const)
  have hZ : ∀ b, IsClosed (Z b) := fun b => by
    have : Z b = ⋃ i, {c | c (b.1 i) = true} := by ext c; simp [Z]
    rw [this]; exact isClosed_iUnion_of_finite fun i => ev _
  have e : K ∩ ⋂ b, Z b = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro c ⟨hc, hb⟩
    obtain ⟨p, q, r, -, -, -, pq, pr, qr, hp, hq, hr⟩ := hx.uncolourable {v | c v = true}
      (fun v hv w hw => hc v w hv hw)
    have ax : IsAxes (x ∘ ![p, q, r]) := by
      refine ⟨fun i => hx.ne_zero _, fun i j hij => ?_⟩
      have pq' := pq; have pr' := pr; have qr' := qr
      rw [real_inner_comm] at pq' pr' qr'
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption
    obtain ⟨i, hi⟩ := Set.mem_iInter.1 hb ⟨_, ax⟩
    fin_cases i
    exacts [hp hi, hq hi, hr hi]
  obtain ⟨T, hT⟩ := hK.isCompact.elim_finite_subfamily_closed Z hZ
    (Set.disjoint_iff_inter_eq_empty.2 e)
  refine ⟨T.image Subtype.val, fun b hb => ?_, fun c hc => ?_⟩
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hb; exact b.2
  · by_contra h
    push Not at h
    have : (fun v => decide (v ∈ c)) ∈ K ∩ ⋂ b ∈ T, Z b := by
      refine ⟨fun v w hv hw => hc v (by simpa using hv) w (by simpa using hw), ?_⟩
      simp only [Set.mem_iInter]
      intro b hb
      obtain ⟨i, hi⟩ := h b.1 (Finset.mem_image_of_mem _ hb)
      exact ⟨i, by simpa using hi⟩
    rw [Set.disjoint_iff_inter_eq_empty.1 hT] at this
    exact this

/-- An inclusion-minimal uncolourable list of bases exists. -/
theorem exists_minimalList {x : V → E} (hx : IsKS x) : ∃ T, MinimalList x T := by
  classical
  let P : Finset (Fin 3 → V) → Prop := fun T => (∀ b ∈ T, IsAxes (x ∘ b)) ∧
    ∀ c : Set V, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪x v, x w⟫_ℝ ≠ 0) → ∃ b ∈ T, ∀ i, b i ∉ c
  obtain ⟨T, hT⟩ := WellFounded.has_min (r := fun a b : Finset (Fin 3 → V) => a < b)
    wellFounded_lt {T | P T} (exists_finite hx)
  refine ⟨T, hT.1.1, hT.1.2, fun a ha => ?_⟩
  have := hT.2 (T.erase a)
  by_contra h
  push Not at h
  refine this ⟨fun b hb => hT.1.1 b (Finset.mem_of_mem_erase hb), fun c hc => ?_⟩
    (Finset.erase_ssubset ha)
  obtain ⟨b, hb, hne, hi⟩ := h c hc
  exact ⟨b, Finset.mem_erase.2 ⟨hne, hb⟩, hi⟩

theorem MinimalList.nonempty {x : V → E} {T : Finset (Fin 3 → V)} (hT : MinimalList x T) :
    T.Nonempty := by
  obtain ⟨b, hb, -⟩ := hT.uncol ∅ (by simp)
  exact ⟨b, hb⟩

/-- **Section 1.**  For each base `a` of a minimal list and each axis `a i` there is a base `b` of
the list with no ray in common with `a`, and a ray `b m` orthogonal to `a i`. -/
theorem MinimalList.disjoint_base {x : V → E} (hx : IsKS x) {T : Finset (Fin 3 → V)}
    (hT : MinimalList x T) {a : Fin 3 → V} (ha : a ∈ T) (i : Fin 3) :
    ∃ b ∈ T, (∀ j k, b j ≠ a k) ∧ ∃ m, ⟪x (b m), x (a i)⟫_ℝ = 0 := by
  obtain ⟨c, hc, hcb⟩ := hT.minimal a ha
  have a0 : ∀ k, a k ∉ c := by
    obtain ⟨b, hb, hb0⟩ := hT.uncol c hc
    by_cases h : b = a
    · rwa [h] at hb0
    · obtain ⟨k, hk⟩ := hcb b hb h
      exact absurd hk (hb0 k)
  -- select `a i`, erase its selected neighbours
  obtain ⟨b, hb, hb0⟩ := hT.uncol ({v ∈ c | ⟪x v, x (a i)⟫_ℝ ≠ 0} ∪ {a i}) (by
    rintro v (hv | hv) w (hw | hw) hne
    · exact hc v hv.1 w hw.1 hne
    · rw [Set.mem_singleton_iff.1 hw]; exact hv.2
    · rw [Set.mem_singleton_iff.1 hv, real_inner_comm]; exact hw.2
    · exact absurd ((Set.mem_singleton_iff.1 hv).trans (Set.mem_singleton_iff.1 hw).symm) hne)
  have hba : b ≠ a := fun h => hb0 i (Or.inr (by rw [h]; rfl))
  obtain ⟨m, hm⟩ := hcb b hb hba
  have hmo : ⟪x (b m), x (a i)⟫_ℝ = 0 := by
    by_contra h; exact hb0 m (Or.inl ⟨hm, h⟩)
  refine ⟨b, hb, fun j k hjk => ?_, m, hmo⟩
  by_cases hki : k = i
  · exact hb0 j (Or.inr (by rw [hjk, hki]; rfl))
  -- `b m` is orthogonal to `a i` and to `b j = a k`, so it is the third ray of `a`
  have hjm : m ≠ j := fun h => a0 k (by rw [← hjk, ← h]; exact hm)
  have h1 : ⟪x (b m), x (a k)⟫_ℝ = 0 := by rw [← hjk]; exact (hT.axes b hb).orth m j hjm
  obtain ⟨l, -, -, hl⟩ := fin3_third i k (Ne.symm hki)
  have ax := hT.axes a ha
  have c0 : ∀ n, n ≠ l → coord (x ∘ a) (x (b m)) n = 0 := by
    intro n hn
    by_cases h2 : n = i
    · subst h2; simp [coord, hmo]
    by_cases h3 : n = k
    · subst h3; simp [coord, h1]
    exact absurd (hl n h2 h3) hn
  have hbl : b m = a l := by
    by_contra hne
    obtain ⟨r, hr⟩ := ax.eq_smul c0
    exact hx.not_parallel (a l) (b m) (Ne.symm hne) r hr
  exact a0 l (by rw [← hbl]; exact hm)

/-- In a frame of the list, the ray `b m` lies in the coordinate plane of `i` and is no axis. -/
theorem plane_ray {x : V → E} (hx : IsKS x) {a : Fin 3 → V} (ax : IsAxes (x ∘ a)) {h : V} {i : Fin 3}
    (ho : ⟪x h, x (a i)⟫_ℝ = 0) (hn : ∀ k, h ≠ a k) :
    coord (x ∘ a) (x h) i = 0 ∧ ∀ j, j ≠ i → coord (x ∘ a) (x h) j ≠ 0 := by
  have h0 : coord (x ∘ a) (x h) i = 0 := by simp [coord, ho]
  refine ⟨h0, fun j hj hj0 => ?_⟩
  obtain ⟨l, -, -, hl⟩ := fin3_third i j (Ne.symm hj)
  obtain ⟨r, hr⟩ := ax.eq_smul (l := l) (p := x h) (fun n hn => by
    by_cases h2 : n = i
    · rwa [h2]
    by_cases h3 : n = j
    · rwa [h3]
    exact absurd (hl n h2 h3) hn)
  exact hx.not_parallel (a l) h (Ne.symm (hn l)) r hr

/-- Every base of a minimal list is the base of a skeleton. -/
theorem MinimalList.skeleton {x : V → E} (hx : IsKS x) {T : Finset (Fin 3 → V)}
    (hT : MinimalList x T) {a : Fin 3 → V} (ha : a ∈ T) : ∃ s : Skeleton x, s.a = a := by
  have ax := hT.axes a ha
  have : ∀ i, ∃ h, coord (x ∘ a) (x h) i = 0 ∧ ∀ j, j ≠ i → coord (x ∘ a) (x h) j ≠ 0 := by
    intro i
    obtain ⟨b, -, hd, m, hm⟩ := hT.disjoint_base hx ha i
    exact ⟨b m, plane_ray hx ax hm (hd m)⟩
  choose h h0 h1 using this
  obtain ⟨u, -, -, hu, -⟩ := interior_pair hx ax
  exact ⟨⟨a, h, u, ax, h0, h1, hu⟩, rfl⟩

theorem exists_skeleton {x : V → E} (hx : IsKS x) : Nonempty (Skeleton x) := by
  obtain ⟨T, hT⟩ := exists_minimalList hx
  obtain ⟨a, ha⟩ := hT.nonempty
  obtain ⟨s, -⟩ := hT.skeleton hx ha
  exact ⟨s⟩

end CosineField
