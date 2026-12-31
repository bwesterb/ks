import NineCuts.Budget

/-!
# Cutting a list of bases that forces a zero (027h, sections 3 to 5)

The proofs of sections 3 and 4 use only two facts about the number `n` of bases, collected in `Level n`:
fewer than `n` bases do not force a zero, and for two perpendicular directions `a`, `w` whose plane contains `v` two nonempty lists with at most
`n` bases together cannot exclude `(v, a)` and `(v, w)`.  `level_nine : Level 9`.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)
open SevenApart (nn nn_norm nn_orth nn_sq height_sum third_of separate)
open EightMargin (ForcesPole)

namespace NineCuts

/-- What the cuts need to know about the number `n`. -/
structure Level (n : ℕ) : Prop where
  zero : ∀ {V : Type} (x : V → E) (v : E) (F : Finset (Finset V)), IsRays x → v ≠ 0 → (∀ t ∈ F, IsBase x t) → F.card < n → Both x v v F
  split : ∀ {V : Type} (x : V → E) (v a w : E) (C D : Finset (Finset V)), IsRays x → v ≠ 0 → a ≠ 0 → w ≠ 0 → (∀ t ∈ C, IsBase x t) →
    (∀ t ∈ D, IsBase x t) → C.Nonempty → D.Nonempty → C.card + D.card ≤ n → cosSq v a + cosSq v w = 1 → Both x v a C ∨ Both x v w D

theorem level_nine : Level 9 := by
  refine ⟨fun {V} x v F hx hv hF hc => ?_, fun {V} x v a w C D hx hv ha hw hC hD nC nD hc hs => ?_⟩
  · by_contra h
    have := budget hx hF le_rfl (by omega) hv hv h
    rw [cosSq_self hv] at this
    simp only [bud] at this
    norm_num at this
  · by_contra h
    rw [not_or] at h
    have c1 := nC.card_pos
    have c2 := nD.card_pos
    have h1 := budget hx hC (j := C.card) (by omega) le_rfl hv ha h.1
    have h2 := budget hx hD (j := D.card) (by omega) le_rfl hv hw h.2
    linarith [two_sum c1 c2 hc]

/-- For `v` and `a` there is a direction `w` perpendicular to `a` with `cos²(v,a) + cos²(v,w) = 1`. -/
theorem exists_perp (v : E) {a : E} (hv : v ≠ 0) (ha : a ≠ 0) : ∃ w : E, w ≠ 0 ∧ ⟪a, w⟫_ℝ = 0 ∧ cosSq v a + cosSq v w = 1 := by
  have na := nn_norm ha
  have aa : ⟪nn a, nn a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, na]; norm_num
  have back : ∀ w, ⟪nn a, w⟫_ℝ = 0 → ⟪a, w⟫_ℝ = 0 := fun w h => by
    unfold SevenApart.nn at h; rw [real_inner_smul_left] at h
    exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 ha))
  set s := ⟪v, nn a⟫_ℝ with hs
  have hc : cosSq v a = s ^ 2 / ‖v‖ ^ 2 := by
    rw [← cosSq_nn v a ha]; unfold cosSq; rw [na]; norm_num [hs]
  have nv : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.2 hv; positivity
  by_cases h0 : v - s • nn a = 0
  · -- `v` lies on the line of `a`: any perpendicular direction
    obtain ⟨w, hw, h1⟩ : ∃ w : E, w ≠ 0 ∧ ⟪a, w⟫_ℝ = 0 := by
      by_contra hcon
      push Not at hcon
      have h2 : (ℝ ∙ a)ᗮ = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro w hw
        by_contra hne
        exact hcon w hne (Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw)
      have h3 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ a)
      rw [h2, finrank_bot, finrank_span_singleton ha] at h3
      simp at h3
    refine ⟨w, hw, h1, ?_⟩
    have e : v = s • nn a := sub_eq_zero.1 h0
    have e1 : ⟪v, w⟫_ℝ = 0 := by
      rw [e]; unfold SevenApart.nn; rw [real_inner_smul_left, real_inner_smul_left, h1]; ring
    have e2 : ‖v‖ ^ 2 = s ^ 2 := by rw [e, norm_smul, na, mul_one, Real.norm_eq_abs, sq_abs]
    rw [hc, e2]; unfold cosSq; rw [e1]
    rw [div_self (by rw [← e2]; exact nv.ne')]; simp
  · refine ⟨v - s • nn a, h0, back _ ?_, ?_⟩
    · rw [inner_sub_right, real_inner_smul_right, aa, real_inner_comm, ← hs]; ring
    · have e1 : ⟪v, v - s • nn a⟫_ℝ = ‖v‖ ^ 2 - s ^ 2 := by
        rw [inner_sub_right, real_inner_smul_right, ← hs, real_inner_self_eq_norm_sq]; ring
      have e2 : ‖v - s • nn a‖ ^ 2 = ‖v‖ ^ 2 - s ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, ← hs, norm_smul, na, mul_one, Real.norm_eq_abs, sq_abs]; ring
      have e3 : 0 < ‖v‖ ^ 2 - s ^ 2 := by rw [← e2]; have := norm_pos_iff.2 h0; positivity
      rw [hc]; unfold cosSq; rw [e1, e2]
      field_simp; ring

variable {V : Type} {x : V → E} {v : E} {F C D : Finset (Finset V)} {n : ℕ}

/-- A selection for the list `C`: active rays of its bases, no two at a right angle, one in every base. -/
structure Sel (x : V → E) (v : E) (C : Finset (Finset V)) (c : Set V) : Prop where
  indep : NoRightAngle x c
  inside : ∀ a ∈ c, Active x v a ∧ ∃ t ∈ C, a ∈ t
  hits : ∀ t ∈ C, ∃ a ∈ t, a ∈ c

theorem sel_of_both {a : E} (h : Both x v a C) : ∃ c, Sel x v C c ∧ ∀ y ∈ c, ⟪a, x y⟫_ℝ ≠ 0 := by
  obtain ⟨-, c, h1, h2, h3⟩ := h
  refine ⟨{y | y ∈ c ∧ ∃ t ∈ C, y ∈ t}, ⟨fun a ha b hb => h1 a ha.1 b hb.1, fun a ha => ⟨(h3 a ha.1).1, ha.2⟩, fun t ht => ?_⟩, fun y hy => (h3 y hy.1).2⟩
  obtain ⟨y, hy, hyc⟩ := h2 t ht
  exact ⟨y, hy, hyc, t, ht, hy⟩

/-- Two selections without a crossing edge between them combine. -/
theorem combine {c d : Set V} (hf : ForcesPole x v F) (hFC : ∀ t ∈ F, t ∈ C ∨ t ∈ D) (hc : Sel x v C c) (hd : Sel x v D d) :
    ∃ a ∈ c, ∃ b ∈ d, Crossing x v C D a b := by
  by_contra hcon
  obtain ⟨a, ha, h0⟩ := hf (c ∪ d) (noRight_union hc.indep hd.indep fun a ha b hb h0 =>
      hcon ⟨a, ha, b, hb, (hc.inside a ha).2, (hd.inside b hb).2, (hc.inside a ha).1, (hd.inside b hb).1, h0⟩) fun t ht => by
    rcases hFC t ht with h | h
    · obtain ⟨y, h1, h2⟩ := hc.hits t h; exact ⟨y, h1, Or.inl h2⟩
    · obtain ⟨y, h1, h2⟩ := hd.hits t h; exact ⟨y, h1, Or.inr h2⟩
  rcases ha with ha | ha
  · exact (hc.inside a ha).1 h0
  · exact (hd.inside a ha).1 h0

theorem Crossing.symm {a b : V} (h : Crossing x v C D a b) : Crossing x v D C b a :=
  ⟨h.right, h.left, h.active_right, h.active_left, by rw [real_inner_comm]; exact h.orth⟩

/-- **The impossible split** (section 3): one part requires the active ray `a`, the other one rules out `v` and `a`. -/
theorem no_split (hn : Level n) (hx : IsRays x) (hv : v ≠ 0) (hC : ∀ t ∈ C, IsBase x t) (hD : ∀ t ∈ D, IsBase x t) (nC : C.Nonempty) (nD : D.Nonempty)
    (hc : C.card + D.card ≤ n) {a : V} (h1 : ∀ c, Sel x v C c → a ∈ c) (h2 : ¬Both x v (x a) D) : False := by
  obtain ⟨w, w0, w1, w2⟩ := exists_perp v hv (hx.ne_zero a)
  rcases hn.split x v (x a) w D C hx hv (hx.ne_zero a) w0 hD hC nD nC (by omega) w2 with h | h
  · exact h2 h
  · obtain ⟨c, h3, h4⟩ := sel_of_both h
    exact h4 a (h1 c h3) (by rw [real_inner_comm]; exact w1)

/-- If one part requires `a` and every crossing edge has `a` as an end: contradiction. -/
theorem no_star (hn : Level n) (hx : IsRays x) (hv : v ≠ 0) (hC : ∀ t ∈ C, IsBase x t) (hD : ∀ t ∈ D, IsBase x t) (nC : C.Nonempty) (nD : D.Nonempty)
    (hc : C.card + D.card ≤ n) (hf : ForcesPole x v F) (hFC : ∀ t ∈ F, t ∈ C ∨ t ∈ D) {a : V}
    (ha : ∀ p q, Crossing x v C D p q → p = a ∨ q = a) (h1 : ∀ c, Sel x v C c → a ∈ c) : False := by
  refine no_split hn hx hv hC hD nC nD hc h1 fun h => ?_
  obtain ⟨d, h3, h4⟩ := sel_of_both h
  obtain ⟨c, h5, -⟩ := sel_of_both (hn.zero x v C hx hv hC (by have := nD.card_pos; omega))
  obtain ⟨p, hp, q, hq, hpq⟩ := combine hf hFC h5 h3
  rcases ha p q hpq with rfl | rfl
  · exact h4 q hq hpq.orth
  · by_cases e : p = q
    · subst e; exact hx.ne_zero p (inner_self_eq_zero.1 hpq.orth)
    · exact h5.indep p hp q (h1 c h5) e hpq.orth

theorem third_vertex {a b r p p' q q' : V} (tp : p = a ∨ p = b ∨ p = r) (tp' : p' = a ∨ p' = b ∨ p' = r) (tq : q = a ∨ q = b ∨ q = r)
    (tq' : q' = a ∨ q' = b ∨ q' = r) (h1 : p ≠ p') (h2 : p ≠ q) (h3 : q ≠ p') (h4 : q' ≠ p) (h5 : q' ≠ p') : q' = q := by
  rcases tp with rfl | rfl | rfl <;> rcases tp' with rfl | rfl | rfl <;> rcases tq with rfl | rfl | rfl <;>
    rcases tq' with rfl | rfl | rfl <;> first | rfl | contradiction

/-- **Two disjoint crossing edges** (027h, assertion 1), for any level `n` and any two nonempty lists with at most `n` bases together. -/
theorem crossing_edges (hn : Level n) (hx : IsRays x) (hv : v ≠ 0) (hC : ∀ t ∈ C, IsBase x t) (hD : ∀ t ∈ D, IsBase x t) (nC : C.Nonempty)
    (nD : D.Nonempty) (hc : C.card + D.card ≤ n) (hf : ForcesPole x v F) (hFC : ∀ t ∈ F, t ∈ C ∨ t ∈ D) :
    ∃ a b a' b', Crossing x v C D a b ∧ Crossing x v C D a' b' ∧ a ≠ a' ∧ a ≠ b' ∧ b ≠ a' ∧ b ≠ b' := by
  by_contra hcon
  have meet : ∀ a b a' b', Crossing x v C D a b → Crossing x v C D a' b' → a = a' ∨ a = b' ∨ b = a' ∨ b = b' := fun a b a' b' h h' => by
    by_contra h3; push Not at h3; exact hcon ⟨a, b, a', b', h, h', h3⟩
  have hf' : ∀ t ∈ F, t ∈ D ∨ t ∈ C := fun t ht => (hFC t ht).symm
  have hc' : D.card + C.card ≤ n := by omega
  -- no ray is an end of all crossing edges
  have star : ∀ a, ∃ p q, Crossing x v C D p q ∧ p ≠ a ∧ q ≠ a := by
    intro a
    by_contra h
    have ha : ∀ p q, Crossing x v C D p q → p = a ∨ q = a := fun p q hpq => by
      by_contra h3; rw [not_or] at h3; exact h ⟨p, q, hpq, h3⟩
    by_cases h1 : ∀ c, Sel x v C c → a ∈ c
    · exact no_star hn hx hv hC hD nC nD hc hf hFC ha h1
    by_cases h2 : ∀ c, Sel x v D c → a ∈ c
    · exact no_star hn hx hv hD hC nD nC hc' hf hf' (fun p q hpq => (ha q p hpq.symm).symm) h2
    push Not at h1 h2
    obtain ⟨c, s1, a1⟩ := h1
    obtain ⟨d, s2, a2⟩ := h2
    obtain ⟨p, hp, q, hq, hpq⟩ := combine hf hFC s1 s2
    rcases ha p q hpq with rfl | rfl
    · exact a1 hp
    · exact a2 hq
  -- the edges, without direction, form a triangle
  obtain ⟨J, hJ⟩ : ∃ J : V → V → Prop, ∀ a b, J a b ↔ Crossing x v C D a b ∨ Crossing x v C D b a := ⟨_, fun _ _ => Iff.rfl⟩
  have Jo : ∀ a b, J a b → ⟪x a, x b⟫_ℝ = 0 := fun a b h => by
    rcases (hJ a b).1 h with h | h
    · exact h.orth
    · rw [real_inner_comm]; exact h.orth
  have Jne : ∀ a b, J a b → a ≠ b := by
    rintro a b h rfl; exact hx.ne_zero a (inner_self_eq_zero.1 (Jo a a h))
  have Jm : ∀ a b a' b', J a b → J a' b' → a = a' ∨ a = b' ∨ b = a' ∨ b = b' := by
    intro a b a' b' h h'
    rcases (hJ a b).1 h with h | h <;> rcases (hJ a' b').1 h' with h' | h' <;> have := meet _ _ _ _ h h' <;> tauto
  have Js : ∀ a, ∃ p q, J p q ∧ p ≠ a ∧ q ≠ a := fun a => by
    obtain ⟨p, q, h, h'⟩ := star a; exact ⟨p, q, (hJ _ _).2 (Or.inl h), h'⟩
  have Jc : ∀ a b, J a b → J b a := fun a b h => (hJ b a).2 ((hJ a b).1 h).symm
  obtain ⟨a, b, r, ab, ar, br⟩ : ∃ a b r, J a b ∧ J a r ∧ J b r := by
    obtain ⟨p, -⟩ : ∃ p : V, True := by
      obtain ⟨t, ht⟩ := nC
      obtain ⟨y, -⟩ := Finset.card_pos.1 (show 0 < t.card by rw [(hC t ht).card_eq]; norm_num)
      exact ⟨y, trivial⟩
    obtain ⟨a, b, ab, -⟩ := Js p
    obtain ⟨p₁, q₁, e₁, n1, n2⟩ := Js a
    obtain ⟨p₂, q₂, e₂, n3, n4⟩ := Js b
    -- the first misses `a`, so it contains `b`; the second misses `b`, so it contains `a`
    have h1 : ∃ r, J b r ∧ r ≠ a := by
      rcases Jm _ _ _ _ ab e₁ with h | h | h | h
      · exact absurd h.symm n1
      · exact absurd h.symm n2
      · exact ⟨q₁, h ▸ e₁, n2⟩
      · exact ⟨p₁, h ▸ Jc _ _ e₁, n1⟩
    have h2 : ∃ r, J a r ∧ r ≠ b := by
      rcases Jm _ _ _ _ ab e₂ with h | h | h | h
      · exact ⟨q₂, h ▸ e₂, n4⟩
      · exact ⟨p₂, h ▸ Jc _ _ e₂, n3⟩
      · exact absurd h.symm n3
      · exact absurd h.symm n4
    obtain ⟨r, br, r1⟩ := h1
    obtain ⟨r', ar, r2⟩ := h2
    rcases Jm _ _ _ _ br ar with h | h | h | h
    · exact absurd h.symm (Jne _ _ ab)
    · exact absurd h.symm r2
    · exact absurd h r1
    · exact ⟨a, b, r, ab, h ▸ ar, br⟩
  have nab := Jne _ _ ab
  have nar := Jne _ _ ar
  have nbr := Jne _ _ br
  have tri : ∀ p q, J p q → (p = a ∨ p = b ∨ p = r) ∧ (q = a ∨ q = b ∨ q = r) := by
    intro p q h
    have h1 := Jm _ _ _ _ h ab
    have h2 := Jm _ _ _ _ h ar
    have h3 := Jm _ _ _ _ h br
    have h4 := Jne _ _ h
    constructor <;> by_contra hne <;> push Not at hne
    · obtain ⟨m1, m2, m3⟩ := hne
      simp only [m1, m2, m3, false_or] at h1 h2 h3
      rcases h1 with rfl | rfl
      · rcases h3 with h3 | h3; exacts [nab h3, nar h3]
      · rcases h2 with h2 | h2; exacts [nab h2.symm, nbr h2]
    · obtain ⟨m1, m2, m3⟩ := hne
      simp only [m1, m2, m3, or_false] at h1 h2 h3
      rcases h1 with rfl | rfl
      · rcases h3 with h3 | h3; exacts [nab h3, nar h3]
      · rcases h2 with h2 | h2; exacts [nab h2.symm, nbr h2]
  -- the vertices of the triangle
  let T : V → Prop := fun p => p = a ∨ p = b ∨ p = r
  have To : ∀ p q, T p → T q → p ≠ q → ⟪x p, x q⟫_ℝ = 0 := by
    rintro p q (rfl | rfl | rfl) (rfl | rfl | rfl) hne
    · exact absurd rfl hne
    · exact Jo _ _ ab
    · exact Jo _ _ ar
    · exact Jo _ _ (Jc _ _ ab)
    · exact absurd rfl hne
    · exact Jo _ _ br
    · exact Jo _ _ (Jc _ _ ar)
    · exact Jo _ _ (Jc _ _ br)
    · exact absurd rfl hne
  have link : ∀ c d, Sel x v C c → Sel x v D d → ∃ p ∈ c, ∃ q ∈ d, T p ∧ T q ∧ p ≠ q := fun c d s1 s2 => by
    obtain ⟨p, hp, q, hq, h⟩ := combine hf hFC s1 s2
    have j := (hJ p q).2 (Or.inl h)
    exact ⟨p, hp, q, hq, (tri p q j).1, (tri p q j).2, Jne _ _ j⟩
  obtain ⟨c₀, s₀, -⟩ := sel_of_both (hn.zero x v C hx hv hC (by have := nD.card_pos; omega))
  obtain ⟨d₀, t₀, -⟩ := sel_of_both (hn.zero x v D hx hv hD (by have := nC.card_pos; omega))
  have uniq : ∀ {K : Finset (Finset V)} {c}, Sel x v K c → ∀ p q, T p → T q → p ∈ c → q ∈ c → p = q := fun s p q tp tq hp hq => by
    by_contra hne; exact s.indep p hp q hq hne (To p q tp tq hne)
  -- the choices of the two parts are different
  have differ : ∀ c d p, Sel x v C c → Sel x v D d → T p → p ∈ c → p ∈ d → False := fun c d p s1 s2 tp h1 h2 => by
    obtain ⟨q, hq, q', hq', tq, tq', hne⟩ := link c d s1 s2
    exact hne ((uniq s1 q p tq tp hq h1).trans (uniq s2 p q' tp tq' h2 hq'))
  have someC : ∀ c, Sel x v C c → ∃ p ∈ c, T p := fun c s => by
    obtain ⟨p, hp, -, -, tp, -⟩ := link c d₀ s t₀; exact ⟨p, hp, tp⟩
  have someD : ∀ d, Sel x v D d → ∃ p ∈ d, T p := fun d s => by
    obtain ⟨-, -, p, hp, -, tp, -⟩ := link c₀ d s₀ s; exact ⟨p, hp, tp⟩
  obtain ⟨p, hp, tp⟩ := someC c₀ s₀
  obtain ⟨q, hq, tq⟩ := someD d₀ t₀
  have hpq : p ≠ q := by rintro rfl; exact differ c₀ d₀ p s₀ t₀ tp hp hq
  -- a part that requires the vertex `p`: the other part would have to allow it
  by_cases h1 : ∀ c, Sel x v C c → p ∈ c
  · refine no_split hn hx hv hC hD nC nD hc h1 fun h => ?_
    obtain ⟨d, s, hd⟩ := sel_of_both h
    obtain ⟨q', hq', tq'⟩ := someD d s
    by_cases e : p = q'
    · exact differ c₀ d p s₀ s tp hp (e ▸ hq')
    · exact hd q' hq' (To p q' tp tq' e)
  · -- otherwise `C` can choose two vertices, and `D` requires the third
    push Not at h1
    obtain ⟨c₁, s₁, hp₁⟩ := h1
    obtain ⟨p', hp', tp'⟩ := someC c₁ s₁
    have hpp : p ≠ p' := by rintro rfl; exact hp₁ hp'
    have hqp : q ≠ p' := by rintro rfl; exact differ c₁ d₀ q s₁ t₀ tq hp' hq
    have h2 : ∀ d, Sel x v D d → q ∈ d := fun d s => by
      obtain ⟨q', hq', tq'⟩ := someD d s
      have e1 : q' ≠ p := by rintro rfl; exact differ c₀ d q' s₀ s tq' hp hq'
      have e2 : q' ≠ p' := by rintro rfl; exact differ c₁ d q' s₁ s tq' hp' hq'
      have : q' = q := third_vertex tp tp' tq tq' hpp hpq hqp e1 e2
      exact this ▸ hq'
    refine no_split hn hx hv hD hC nD nC hc' h2 fun h => ?_
    obtain ⟨c, s, hc⟩ := sel_of_both h
    obtain ⟨p'', hp'', tp''⟩ := someC c s
    by_cases e : q = p''
    · exact differ c d₀ q s t₀ tq (e ▸ hp'') hq
    · exact hc p'' hp'' (To q p'' tq tp'' e)

/-! ### Deleting a base (section 4) -/

/-- **Deleting a base** (027h, assertion 2), general form: `A`, `C`, `D` together force `v` to 0, `C` and `D` are not empty, and there are at most `n`
bases.  Then an edge crosses between `C` and `D`. -/
theorem crossing_after [DecidableEq V] (hn : Level n) (hx : IsRays x) (hv : v ≠ 0) (hC : ∀ t ∈ C, IsBase x t) (hD : ∀ t ∈ D, IsBase x t) {A : Finset V}
    (hA : IsBase x A) (nC : C.Nonempty) (nD : D.Nonempty) (hc : C.card + D.card + 1 ≤ n) (hf : ForcesPole x v F)
    (hFC : ∀ t ∈ F, t = A ∨ t ∈ C ∨ t ∈ D) : ∃ a b, Crossing x v C D a b := by
  by_contra hcon
  have pC := nC.card_pos
  have pD := nD.card_pos
  have hAC : ∀ {K : Finset (Finset V)}, (∀ t ∈ K, IsBase x t) → ∀ t ∈ insert A K, IsBase x t := fun hK t ht => by
    rcases Finset.mem_insert.1 ht with rfl | h
    · exact hA
    · exact hK t h
  -- every ray of `A` is excluded by one part
  have h1 : ∀ a ∈ A, ¬Both x v (x a) C ∨ ¬Both x v (x a) D := by
    intro a ha
    by_contra h
    rw [not_or, not_not, not_not] at h
    obtain ⟨c, s1, k1⟩ := sel_of_both h.1
    obtain ⟨d, s2, k2⟩ := sel_of_both h.2
    obtain ⟨y, hy, h0⟩ := hf ({a} ∪ (c ∪ d)) (noRight_union (by rintro p rfl q rfl hne; exact absurd rfl hne)
      (noRight_union s1.indep s2.indep fun p hp q hq h0 =>
        hcon ⟨p, q, (s1.inside p hp).2, (s2.inside q hq).2, (s1.inside p hp).1, (s2.inside q hq).1, h0⟩) (by
        rintro q rfl y (hy | hy)
        · exact k1 y hy
        · exact k2 y hy)) fun t ht => by
      rcases hFC t ht with rfl | ht | ht
      · exact ⟨a, ha, Or.inl rfl⟩
      · obtain ⟨y, q1, q2⟩ := s1.hits t ht; exact ⟨y, q1, Or.inr (Or.inl q2)⟩
      · obtain ⟨y, q1, q2⟩ := s2.hits t ht; exact ⟨y, q1, Or.inr (Or.inr q2)⟩
    rcases hy with rfl | hy | hy
    · exact h.1.1 h0
    · exact (s1.inside y hy).1 h0
    · exact (s2.inside y hy).1 h0
  -- neither part excludes all three
  have h2 : ∀ {K : Finset (Finset V)}, (∀ t ∈ K, IsBase x t) → K.card + 1 < n → ∃ a ∈ A, Both x v (x a) K := by
    intro K hK hk
    obtain ⟨h0, c, c1, c2, c3⟩ := hn.zero x v (insert A K) hx hv (hAC hK) ((Finset.card_insert_le _ _).trans_lt hk)
    obtain ⟨a, ha, hac⟩ := c2 A (Finset.mem_insert_self _ _)
    refine ⟨a, ha, (c3 a hac).1, c, c1, fun t ht => c2 t (Finset.mem_insert_of_mem ht), fun y hy => ⟨(c3 y hy).1, ?_⟩⟩
    by_cases e : a = y
    · subst e; exact fun h => hx.ne_zero a (inner_self_eq_zero.1 h)
    · exact c1 a hac y hy e
  -- one part excludes `a`, the other one the two other rays
  have h3 : ∀ {K L : Finset (Finset V)}, (∀ t ∈ K, IsBase x t) → (∀ t ∈ L, IsBase x t) → K.Nonempty → K.card + (L.card + 1) ≤ n → ∀ a ∈ A,
      ¬Both x v (x a) K → (∀ b ∈ A, a ≠ b → ¬Both x v (x b) L) → False := by
    intro K L hK hL nK hKL a ha hKa hLb
    obtain ⟨w, w0, w1, w2⟩ := exists_perp v hv (hx.ne_zero a)
    rcases hn.split x v (x a) w K (insert A L) hx hv (hx.ne_zero a) w0 hK (hAC hL) nK (Finset.insert_nonempty _ _)
      (le_trans (Nat.add_le_add_left (Finset.card_insert_le _ _) _) hKL) w2 with h | ⟨h0, c, c1, c2, c3⟩
    · exact hKa h
    · obtain ⟨b, hb, hbc⟩ := c2 A (Finset.mem_insert_self _ _)
      have hab : a ≠ b := by rintro rfl; exact (c3 a hbc).2 (by rw [real_inner_comm]; exact w1)
      refine hLb b hb hab ⟨(c3 b hbc).1, c, c1, fun t ht => c2 t (Finset.mem_insert_of_mem ht), fun y hy => ⟨(c3 y hy).1, ?_⟩⟩
      by_cases e : b = y
      · subst e; exact fun h => hx.ne_zero b (inner_self_eq_zero.1 h)
      · exact c1 b hbc y hy e
  obtain ⟨a, ha, aC⟩ := h2 hC (by omega)
  have aD := (h1 a ha).resolve_left (not_not.2 aC)
  by_cases h : ∀ b ∈ A, a ≠ b → ¬Both x v (x b) C
  · exact h3 hD hC nD (by omega) a ha aD h
  push Not at h
  obtain ⟨b, hb, hab, bC⟩ := h
  have bD := (h1 b hb).resolve_left (not_not.2 bC)
  obtain ⟨e, he, eD⟩ := h2 hD (by omega)
  have eC := (h1 e he).resolve_right (not_not.2 eD)
  refine h3 hC hD nC (by omega) e he eC fun q hq hne => ?_
  have hea : e ≠ a := by rintro rfl; exact aD eD
  have heb : e ≠ b := by rintro rfl; exact bD eD
  have : q = a ∨ q = b := by
    by_contra h4
    rw [not_or] at h4
    have : ({e, a, b, q} : Finset V).card ≤ A.card := Finset.card_le_card (by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption)
    rw [hA.card_eq, Finset.card_eq_of_equiv_fin (n := 4)] at this
    · omega
    · exact Fintype.equivFinOfCardEq (by
        rw [Fintype.card_coe, Finset.card_insert_of_notMem (by simp [hea, heb, hne]), Finset.card_insert_of_notMem (by simp [hab, Ne.symm h4.1]),
          Finset.card_insert_of_notMem (by simp [Ne.symm h4.2]), Finset.card_singleton])
  rcases this with rfl | rfl
  · exact aD
  · exact bD

end NineCuts
