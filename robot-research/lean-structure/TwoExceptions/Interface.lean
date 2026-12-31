import TwoExceptions.Statement

/-! # The graph lemmas: two lost labels can always be repaired, four active pairs, distances (064d section 2, 064e sections 2 and 3)

Graphs only, any size, also infinite. -/

open OneFailure

namespace TwoExceptions

open UnreachedComponent

/-! ### Two matchings have a common 2-colouring -/

section
variable {Y : Type*} {p q : Y → Y}

/-- **Two involutions without fixed points**: some `f : Y → Prop` changes its value along both. -/
theorem two_matchings (p2 : ∀ y, p (p y) = y) (q2 : ∀ y, q (q y) = y) (p0 : ∀ y, p y ≠ y) (q0 : ∀ y, q y ≠ y) :
    ∃ f : Y → Prop, (∀ y, f (p y) ↔ ¬f y) ∧ ∀ y, f (q y) ↔ ¬f y := by
  classical
  let P : Equiv.Perm Y := ⟨p, p, p2, p2⟩
  let Q : Equiv.Perm Y := ⟨q, q, q2, q2⟩
  have P2 : P * P = 1 := Equiv.ext p2
  have Q2 : Q * Q = 1 := Equiv.ext q2
  have Pi : P⁻¹ = P := inv_eq_of_mul_eq_one_left P2
  have Qi : Q⁻¹ = Q := inv_eq_of_mul_eq_one_left Q2
  let s := Q * P
  have ps : P * s * P⁻¹ = s⁻¹ := by simp only [s, mul_inv_rev, Pi, Qi]; rw [mul_assoc, mul_assoc, P2, mul_one]
  have pk : ∀ k : ℤ, P * s ^ k = s ^ (-k) * P := fun k => by
    have : P * s ^ k * P⁻¹ = s ^ (-k) := by rw [← conj_zpow, ps, inv_zpow, zpow_neg]
    rw [← this, inv_mul_cancel_right]
  -- a reflection has no fixed point
  have nf : ∀ (k : ℤ) y, P y ≠ (s ^ k) y := fun k y e => by
    obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' k
    · refine p0 ((s ^ j) y) (?_ : (P * s ^ j) y = (s ^ j) y)
      rw [pk, Equiv.Perm.mul_apply, e, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2; ring
    · refine q0 ((s ^ (j + 1)) y) (?_ : (Q * s ^ (j + 1)) y = (s ^ (j + 1)) y)
      have hQ : Q = s ^ (1 : ℤ) * P := by rw [zpow_one, mul_assoc, P2, mul_one]
      rw [hQ, mul_assoc, pk, ← mul_assoc, ← zpow_add, Equiv.Perm.mul_apply, e, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2; ring
  let St : Setoid Y := Equiv.Perm.SameCycle.setoid s
  have cls : ∀ y z, (Quotient.mk St y = Quotient.mk St z) ↔ ∃ k : ℤ, (s ^ k) y = z := fun y z => Quotient.eq
  let c : Y → Quotient St := Quotient.mk St
  have cP : ∀ y, c (P y) ≠ c y := fun y e => by
    obtain ⟨k, hk⟩ := (cls _ _).1 e.symm
    exact nf k y hk.symm
  have cQ : ∀ y, c (Q y) = c (P y) := fun y => ((cls _ _).2 ⟨1, by
    rw [zpow_one]; show Q (P (P y)) = Q y; rw [show P (P y) = y from p2 y]⟩).symm
  have cPQ : ∀ y, c (P (Q y)) = c y := fun y => ((cls _ _).2 ⟨-1, by
    rw [zpow_neg, zpow_one, Equiv.Perm.inv_eq_iff_eq]; show y = Q (P (P (Q y))); rw [show P (P (Q y)) = Q y from p2 _, show Q (Q y) = y from q2 y]⟩).symm
  have tri : ∀ a b : Quotient St, a ≠ b → (WellOrderingRel b a ↔ ¬WellOrderingRel a b) := fun a b n =>
    ⟨fun h h' => asymm h h', fun h => (trichotomous_of WellOrderingRel a b).elim (fun k => absurd k h) (Or.elim · (fun k => absurd k n) id)⟩
  refine ⟨fun y => WellOrderingRel (c y) (c (P y)), fun y => ?_, fun y => ?_⟩
  · show WellOrderingRel (c (P y)) (c (P (P y))) ↔ _
    rw [show P (P y) = y from p2 y]
    exact tri _ _ (cP y).symm
  · show WellOrderingRel (c (Q y)) (c (P (Q y))) ↔ _
    rw [cQ, cPQ]
    exact tri _ _ (cP y).symm

/-- The same when fixed points are allowed: `f` changes along `p` and `q` wherever they move a point. -/
theorem two_matchings' (p2 : ∀ y, p (p y) = y) (q2 : ∀ y, q (q y) = y) :
    ∃ f : Y → Prop, (∀ y, p y ≠ y → (f (p y) ↔ ¬f y)) ∧ ∀ y, q y ≠ y → (f (q y) ↔ ¬f y) := by
  classical
  let g : (Y → Y) → Y × Bool → Y × Bool := fun r z => if r z.1 = z.1 then (z.1, !z.2) else (r z.1, z.2)
  have g2 : ∀ r : Y → Y, (∀ y, r (r y) = y) → ∀ z, g r (g r z) = z := fun r h z => by
    by_cases e : r z.1 = z.1
    · simp [g, e]
    · simp [g, e, h, Ne.symm e]
  have g0 : ∀ r : Y → Y, ∀ z, g r z ≠ z := fun r z k => by
    by_cases e : r z.1 = z.1
    · have := congrArg Prod.snd k; simp [g, e] at this
    · exact e (by have := congrArg Prod.fst k; simpa [g, e] using this)
  obtain ⟨f, h1, h2⟩ := two_matchings (g2 p p2) (g2 q q2) (g0 p) (g0 q)
  exact ⟨fun y => f (y, false), fun y n => by have := h1 (y, false); simpa [g, n] using this, fun y n => by have := h2 (y, false); simpa [g, n] using this⟩

end

/-! ### Two sides -/

section
variable {V : Type} {G : SimpleGraph V} {S O : Set V} {F : Fin 3 → V} {μ β : V → V} (C : Sides G S O F μ β)
include C

theorem Sides.blk_ne {v w : V} (hv : v ∈ O) (hw : w ∈ O) : v ≠ β w := fun e => (C.label w hw).2.1 (e ▸ hv)

/-- Two joined vertices of `O` with the same label are a pair. -/
theorem Sides.pair {v w : V} (hv : v ∈ O) (hw : w ∈ O) (a : G.Adj v w) (e : β v = β w) : μ v = w := by
  have key : ∀ {v w}, v ∈ O → w ∈ O → G.Adj v w → β v = β w → μ v ≠ v → μ v = w := fun {v w} hv hw a e n => by
    by_contra ne
    have h1 := C.label _ (C.outer.maps v hv)
    rw [C.mate v hv] at h1
    exact C.square v w (β v) (μ v) (C.blk_ne hv hv) (Ne.symm ne) a (e ▸ (C.label w hw).2.2.1) h1.2.2.1.symm (C.outer.adj v hv n).symm
  by_cases n : μ v = v
  · by_cases m : μ w = w
    · have av : v ∈ Set.range F := by by_contra h; exact C.outer.mate v hv h n
      have aw : w ∈ Set.range F := by by_contra h; exact C.outer.mate w hw h m
      obtain ⟨i, rfl⟩ := av
      obtain ⟨j, rfl⟩ := aw
      exact absurd e (C.axes_ne i j fun h => a.ne (congrArg F h))
    · have := key hw hv a.symm e.symm m
      rw [← this, C.outer.inv w hw]
  · exact key hv hw a e n

/-- **Two labels can always be repaired**, at any size: `f ∈ O` and a second label `t`.  There is an independent set in `O` that contains `f`, uses only vertices with the labels
`β f` and `t`, and contains a member of every pair with one of these labels.  (The pairs and the right angles between the two stars are two matchings.) -/
theorem Sides.two_labels {f : V} (hf : f ∈ O) (t : V) : ∃ T ⊆ O, (∀ v ∈ T, ∀ w ∈ T, ¬G.Adj v w) ∧ f ∈ T ∧ (∀ v ∈ T, β v = β f ∨ β v = t) ∧
    ∀ v ∈ O, μ v ≠ v → (β v = β f ∨ β v = t) → v ∈ T ∨ μ v ∈ T := by
  classical
  let Y := {v // v ∈ O ∧ (β v = β f ∨ β v = t)}
  let Cr : Y → Y → Prop := fun v w => G.Adj v.1 w.1 ∧ β v.1 ≠ β w.1
  have uniq : ∀ v w w' : Y, Cr v w → Cr v w' → w = w' := fun v w w' h h' => by
    by_contra n
    have e : β w.1 = β w'.1 := by
      rcases v.2.2 with a | a <;> rcases w.2.2 with b | b <;> rcases w'.2.2 with c | c <;> first | exact b.trans c.symm | exact absurd (a.trans b.symm) h.2 | exact absurd (a.trans c.symm) h'.2
    exact C.square v.1 w.1 (β w.1) w'.1 (C.blk_ne v.2.1 w.2.1) (fun k => n (Subtype.ext k)) h.1 (C.label _ w.2.1).2.2.1 (e ▸ (C.label _ w'.2.1).2.2.1.symm) h'.1.symm
  let q : Y → Y := fun v => if h : ∃ w, Cr v w then h.choose else v
  have qs : ∀ v w, Cr v w → q v = w := fun v w h => by
    have e : ∃ w, Cr v w := ⟨w, h⟩
    have : q v = e.choose := dif_pos e
    rw [this]; exact uniq v _ _ e.choose_spec h
  have q2 : ∀ v, q (q v) = v := fun v => by
    by_cases h : ∃ w, Cr v w
    · obtain ⟨w, h⟩ := h
      rw [qs v w h]; exact qs w v ⟨h.1.symm, h.2.symm⟩
    · have : q v = v := dif_neg h
      rw [this, this]
  let p : Y → Y := fun v => ⟨μ v.1, C.outer.maps _ v.2.1, by rw [C.mate _ v.2.1]; exact v.2.2⟩
  obtain ⟨c, h1, h2⟩ := two_matchings' (p := p) (q := q) (fun v => Subtype.ext (C.outer.inv _ v.2.1)) q2
  let f0 : Y := ⟨f, hf, Or.inl rfl⟩
  refine ⟨{v | ∃ h : v ∈ O ∧ (β v = β f ∨ β v = t), c ⟨v, h⟩ ↔ c f0}, fun v h => h.1.1, ?_, ⟨f0.2, Iff.rfl⟩, fun v h => h.1.2, fun v hv n hl => ?_⟩
  · rintro v ⟨hv, cv⟩ w ⟨hw, cw⟩ a
    by_cases e : β v = β w
    · have m := C.pair hv.1 hw.1 a e
      have e' : p ⟨v, hv⟩ = ⟨w, hw⟩ := Subtype.ext m
      have := h1 ⟨v, hv⟩ (by rw [e']; exact fun k => a.ne (congrArg Subtype.val k).symm)
      rw [e'] at this; tauto
    · have e' := qs ⟨v, hv⟩ ⟨w, hw⟩ ⟨a, e⟩
      have := h2 ⟨v, hv⟩ (by rw [e']; exact fun k => a.ne (congrArg Subtype.val k).symm)
      rw [e'] at this; tauto
  · have := h1 ⟨v, hv, hl⟩ fun k => n (congrArg Subtype.val k)
    by_cases k : c ⟨v, hv, hl⟩ ↔ c f0
    · exact Or.inl ⟨⟨hv, hl⟩, k⟩
    · refine Or.inr ⟨(p ⟨v, hv, hl⟩).2, ?_⟩
      show c (p ⟨v, hv, hl⟩) ↔ _
      tauto

/-- **At least three labels are lost** (064d, section 2), at any size: every two labels leave a third one that is zero. -/
theorem Sides.third_label (B : Blocked G O F μ β) {c : Set V} (hc : ColoursOn G Oᶜ c) {i : Fin 3} (hi : β (F i) ∉ c) (t : V) :
    ∃ v ∈ O, β v ∉ c ∧ β v ≠ β (F i) ∧ β v ≠ t := by
  by_contra hno
  push Not at hno
  have hF : F i ∈ O := C.outer.axes ⟨i, rfl⟩
  obtain ⟨T, h1, h2, h3, h4, h5⟩ := C.two_labels hF t
  obtain ⟨v, hv, w, hw, a⟩ := B c hc {v | v ∈ T ∧ β v ∉ c} (fun v h => h1 h.1) (fun v h => h.2) ⟨i, h3, hi⟩ fun v hv n h0 => by
    have hl : β v = β (F i) ∨ β v = t := by
      by_cases e : β v = β (F i)
      · exact Or.inl e
      · exact Or.inr (hno v hv h0 e)
    rcases h5 v hv n hl with k | k
    · exact Or.inl ⟨k, h0⟩
    · exact Or.inr ⟨k, by rw [C.mate v hv]; exact h0⟩
  exact h2 v hv.1 w hw.1 a

theorem Sides.lost [Finite V] (B : Blocked G O F μ β) (c : Set V) (hc : ColoursOn G Oᶜ c) (h : ∃ i, β (F i) ∉ c) : 3 ≤ {s | (∃ v ∈ O, β v = s) ∧ s ∉ c}.ncard := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨v, hv, v0, v1, -⟩ := C.third_label B hc hi (β (F i))
  obtain ⟨w, hw, w0, w1, w2⟩ := C.third_label B hc hi (β v)
  have : ({β (F i), β v, β w} : Set V) ⊆ {s | (∃ v ∈ O, β v = s) ∧ s ∉ c} := by
    rintro s (rfl | rfl | rfl)
    exacts [⟨⟨_, C.outer.axes ⟨i, rfl⟩, rfl⟩, hi⟩, ⟨⟨v, hv, rfl⟩, v0⟩, ⟨⟨w, hw, rfl⟩, w0⟩]
  refine le_trans (le_of_eq ?_) (Set.ncard_le_ncard this (Set.toFinite _))
  exact (Set.ncard_eq_three.2 ⟨_, _, _, v1.symm, w1.symm, w2.symm, rfl⟩).symm

/-- **At least four active pairs** (section 2, by the four-context lemma of 027e), at any size of the graph. -/
theorem Sides.active [Finite V] (B : Blocked G O F μ β) (c : Set V) (hc : ColoursOn G Oᶜ c) (h : ∃ i j, i ≠ j ∧ β (F i) ∉ c ∧ β (F j) ∉ c) :
    8 ≤ {v | v ∈ O ∧ μ v ≠ v ∧ β v ∉ c}.ncard := by
  classical
  have := Fintype.ofFinite V
  by_contra hlt
  obtain ⟨i, j, hij, hi, hj⟩ := h
  set M := (Finset.univ : Finset V).filter fun v => v ∈ O ∧ μ v ≠ v ∧ β v ∉ c with hM
  have e : {v | v ∈ O ∧ μ v ≠ v ∧ β v ∉ c}.ncard = M.card := by rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [hM]
  have inM : ∀ {v}, v ∈ M ↔ v ∈ O ∧ μ v ≠ v ∧ β v ∉ c := by simp [hM]
  let f : V → Finset V := fun v => {v, μ v, β v}
  have fib : 2 * (M.image f).card ≤ M.card := by
    refine Finset.mul_card_image_le_card M 2 fun t ht => ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨hv', n, h0⟩ := inM.1 hv
    have hm : μ v ∈ M := inM.2 ⟨C.outer.maps v hv', by rw [C.outer.inv v hv']; exact n.symm, by rw [C.mate v hv']; exact h0⟩
    have e' : f (μ v) = f v := by simp only [f]; rw [C.outer.inv v hv', C.mate v hv', Finset.insert_comm]
    have : ({v, μ v} : Finset V) ⊆ M.filter fun w => f w = f v := fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      exacts [Finset.mem_filter.2 ⟨hv, rfl⟩, Finset.mem_filter.2 ⟨hm, e'⟩]
    have k := Finset.card_le_card this
    rwa [Finset.card_pair n.symm] at k
  have clq : ∀ t ∈ insert (Finset.univ.image F) (M.image f), G.IsNClique 3 t := fun t ht => by
    rcases Finset.mem_insert.1 ht with rfl | ht
    · have : Finset.univ.image F = {F 0, F 1, F 2} := by ext w; simp [Fin.exists_fin_succ, eq_comm]
      rw [this]
      exact SimpleGraph.is3Clique_iff.2 ⟨_, _, _, C.one.base 0 1 (by decide), C.one.base 0 2 (by decide), C.one.base 1 2 (by decide), rfl⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨hv, n, -⟩ := inM.1 hv
      have h1 := (C.label _ (C.outer.maps v hv)).2.2.1
      rw [C.mate v hv] at h1
      exact SimpleGraph.is3Clique_iff.2 ⟨_, _, _, C.outer.adj v hv n, (C.label v hv).2.2.1, h1, rfl⟩
  obtain ⟨T, h1, h2, h3⟩ := SevenApart.four_triples C.square (insert (Finset.univ.image F) (M.image f)) clq ((Finset.card_insert_le _ _).trans (by omega)) {v | v ∈ O ∧ β v ∉ c} fun t ht => by
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact ⟨F i, by simp, F j, by simp, (C.one.base i j hij).ne, ⟨C.outer.axes ⟨i, rfl⟩, hi⟩, ⟨C.outer.axes ⟨j, rfl⟩, hj⟩⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨hv, n, h0⟩ := inM.1 hv
      exact ⟨v, by simp [f], μ v, by simp [f], n.symm, ⟨hv, h0⟩, ⟨C.outer.maps v hv, by rw [C.mate v hv]; exact h0⟩⟩
  obtain ⟨v, hv, w, hw, a⟩ := B c hc T (fun v h => (h1 h).1) (fun v h => (h1 h).2) (by
      obtain ⟨a, ha, haT⟩ := h3 _ (Finset.mem_insert_self _ _)
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
      exact ⟨k, haT⟩) fun v hv n h0 => by
    obtain ⟨a, ha, haT⟩ := h3 (f v) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (inM.2 ⟨hv, n, h0⟩)))
    simp only [f, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    exacts [Or.inl haT, Or.inr haT, absurd (h1 haT).1 (C.label v hv).2.1]
  exact h2 v hv w hw a

/-- **Section 3, the rows.**  An axis `F i` whose blocker is zero; the partners of the other such axes; an endpoint `e v = e (μ v)` of every other pair whose normal is zero:
two of them are joined. -/
theorem Sides.row (B : Blocked G O F μ β) {c : Set V} (hc : ColoursOn G Oᶜ c) {i : Fin 3} (hi : β (F i) ∉ c) (e : V → V) (he : ∀ v ∈ O, (e v = v ∨ e v = μ v) ∧ e (μ v) = e v) :
    ∃ v ∈ ({F i} ∪ {v | ∃ j, j ≠ i ∧ β (F j) ∉ c ∧ μ (F j) ≠ F j ∧ v = μ (F j)} ∪ {w | ∃ v ∈ O, v ∉ Set.range F ∧ μ v ∉ Set.range F ∧ β v ∉ c ∧ w = e v} : Set V),
    ∃ w ∈ ({F i} ∪ {v | ∃ j, j ≠ i ∧ β (F j) ∉ c ∧ μ (F j) ≠ F j ∧ v = μ (F j)} ∪ {w | ∃ v ∈ O, v ∉ Set.range F ∧ μ v ∉ Set.range F ∧ β v ∉ c ∧ w = e v} : Set V), G.Adj v w := by
  have hO : ∀ j, F j ∈ O := fun j => C.outer.axes ⟨j, rfl⟩
  have ev : ∀ v ∈ O, e v ∈ O ∧ β (e v) = β v := fun v hv => by
    rcases (he v hv).1 with k | k <;> rw [k]
    exacts [⟨hv, rfl⟩, ⟨C.outer.maps v hv, C.mate v hv⟩]
  refine B c hc _ ?_ ?_ ⟨i, Or.inl (Or.inl rfl)⟩ fun v hv n h0 => ?_
  · rintro v ((rfl | ⟨j, -, -, -, rfl⟩) | ⟨v, hv, -, -, -, rfl⟩)
    exacts [hO i, C.outer.maps _ (hO j), (ev v hv).1]
  · rintro v ((rfl | ⟨j, -, h, -, rfl⟩) | ⟨v, hv, -, -, h, rfl⟩)
    exacts [hi, by rw [C.mate _ (hO j)]; exact h, by rw [(ev v hv).2]; exact h]
  · by_cases a : v ∈ Set.range F
    · obtain ⟨j, rfl⟩ := a
      by_cases k : j = i
      · subst k; exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr ⟨j, k, h0, n, rfl⟩))
    by_cases b : μ v ∈ Set.range F
    · obtain ⟨j, hj⟩ := b
      by_cases k : j = i
      · subst k; exact Or.inr (Or.inl (Or.inl hj.symm))
      · have e' : μ (F j) = v := by rw [hj, C.outer.inv v hv]
        exact Or.inl (Or.inl (Or.inr ⟨j, k, by rw [hj, C.mate v hv]; exact h0, by rw [e', hj]; exact n.symm, e'.symm⟩))
    · rcases (he v hv).1 with k | k
      · exact Or.inl (Or.inr ⟨v, hv, a, b, h0, k.symm⟩)
      · exact Or.inr (Or.inr ⟨v, hv, a, b, h0, k.symm⟩)

/-- **Distance at least four** (section 3): a right angle `v w` in `O` that is neither in `F` nor a pair closes no path of two or three right angles. -/
theorem Sides.distance {v w : V} (hv : v ∈ O) (hw : w ∈ O) (a : G.Adj v w) (hF : v ∉ Set.range F ∨ w ∉ Set.range F) (hp : μ v ≠ w) :
    (∀ p, G.Adj v p → ¬G.Adj p w) ∧ ∀ p q, p ≠ w → q ≠ v → G.Adj v p → G.Adj p q → ¬G.Adj q w := by
  refine ⟨fun p h1 h2 => ?_, fun p q n1 n2 h1 h2 h3 => C.square v p q w (Ne.symm n2) n1 h1 h2 h3 a.symm⟩
  by_cases hO : p ∈ O
  · rcases hF with h | h
    · exact h (C.outer.tri v hv w hw p hO a h1 h2.symm)
    · exact h (C.outer.tri w hw v hv p hO a.symm h2.symm h1)
  · exact hp (C.pair hv hw a (((C.label v hv).2.2.2 p hO h1).symm.trans ((C.label w hw).2.2.2 p hO h2.symm)))

end

/-! ### Signs on part of the graph -/

/-- **Partial graphs suffice** (section 3): the equations of a part of the right angles can be solved if those of all can. -/
theorem SignsFit.mono {V : Type} {G G' : SimpleGraph V} {S : Set V} (h : SignsFit G S) (le : G' ≤ G) : SignsFit G' S := by
  obtain ⟨σ, D, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨σ, D, h1, h2, h3, fun x y p a b n => h4 x y p (le a) (le b) n, fun x y p a b c => h5 x y p (le a) (le b) (le c), fun p x y q a b c n m => h6 p x y q (le a) (le b) (le c) n m⟩

end TwoExceptions
