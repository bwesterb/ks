import AcyclicContacts.Position

/-!
# Acyclicity and the capacities (056bp46, sections 1 and 2)

`acyclic_of_lower`: a graph in which each vertex has at most one neighbour that is not higher (for some height) has no cycle.  `count_steps`: contacts at one fixed distance.
-/

open scoped Classical InnerProductSpace
open TriangleRules hiding cross
open BowTies BalancedCuts

namespace AcyclicContacts

variable {V : Type} {x : V → E} {a b : V} {X Y F : Finset (Finset V)} {P Q : Finset V}

theorem acyclic_of_lower {W L : Type*} [LinearOrder L] {G : SimpleGraph W} (f : W → L) (h : ∀ v a b, G.Adj v a → G.Adj v b → f a ≤ f v → f b ≤ f v → a = b) : G.IsAcyclic := by
  intro v c hc
  obtain ⟨m, hm, max⟩ := Finset.exists_max_image c.support.toFinset f ⟨v, by simp⟩
  have hm : m ∈ c.support := by simpa using hm
  have r := hc.rotate hm
  have mem : ∀ w ∈ (c.rotate m hm).support, f w ≤ f m := fun w hw => max w (by simpa using (c.mem_support_rotate_iff _ hm).1 hw)
  exact r.snd_ne_penultimate (h m _ _ ((c.rotate m hm).adj_snd r.not_nil) ((c.rotate m hm).adj_penultimate r.not_nil).symm (mem _ (SimpleGraph.Walk.getVert_mem_support _ _)) (mem _ (SimpleGraph.Walk.getVert_mem_support _ _)))

/-! ### Exceptional bases -/

theorem mem_exceptional : P ∈ exceptional x b X ↔ P ∈ X ∧ ∃ h ∈ P, Orth x h b := Finset.mem_filter

/-- The common normal in an exceptional base. -/
theorem exceptional_normal (h : TwoStars x a b X Y) (hP : P ∈ exceptional x b X) : ∃ n ∈ P, Orth x n a ∧ Orth x n b := by
  obtain ⟨m, n, hn, o⟩ := mem_exceptional.1 hP
  exact ⟨n, hn, (h.left P m).1.orth hn (h.left P m).2 (by rintro rfl; exact h.oblique o), o⟩

theorem exceptional_unique (h : TwoStars x a b X Y) {P P' : Finset V} (hP : P ∈ exceptional x b X) (hP' : P' ∈ exceptional x b X) : P = P' := by
  obtain ⟨n, n1, n2, n3⟩ := exceptional_normal h hP
  obtain ⟨m, m1, m2, m3⟩ := exceptional_normal h hP'
  obtain rfl := normal_unique h.rays h.ne n2 n3 m2 m3
  have p := h.left P (mem_exceptional.1 hP).1; have p' := h.left P' (mem_exceptional.1 hP').1
  exact two_common h.rays p.1 p'.1 (h.rays.ne_of_orth n2) n1 p.2 m1 p'.2

theorem exceptional_le (h : TwoStars x a b X Y) : (exceptional x b X).card ≤ 1 := Finset.card_le_one.2 fun _ hP _ hP' => exceptional_unique h hP hP'

/-- The witness at an exceptional base. -/
theorem exceptional_witness (h : TwoStars x a b X Y) (hP : P ∈ exceptional x b X) (hQ : Q ∈ Y) (d : Disjoint P Q) {u v : V} (hu : u ∈ P) (hv : v ∈ Q) (o : Orth x u v) : v = b ∧ Orth x u a ∧ Orth x u b := by
  obtain ⟨n, n1, n2, n3⟩ := exceptional_normal h hP
  obtain ⟨rfl, rfl⟩ := one_contact h.rays (h.left P (mem_exceptional.1 hP).1).1 (h.right Q hQ).1 d hu hv n1 (h.right Q hQ).2 o n3
  exact ⟨rfl, n2, n3⟩

theorem not_both (h : TwoStars x a b X Y) (hP : P ∈ exceptional x b X) (hQ : Q ∈ exceptional x a Y) : ¬Disjoint P Q := fun d => by
  obtain ⟨n, n1, n2, n3⟩ := exceptional_normal h hP
  obtain ⟨m, m1, m2, m3⟩ := exceptional_normal h.symm hQ
  obtain rfl := normal_unique h.rays h.ne n2 n3 m3 m2
  exact Finset.disjoint_left.1 d n1 m1

theorem Contact.symm (h : Contact x P Q) : Contact x Q P := by obtain ⟨d, u, hu, v, hv, o⟩ := h; exact ⟨d.symm, v, hv, u, hu, orth_symm o⟩

/-! ### The graph theorem -/

/-- Heights of the bases on two marks that are not at a right angle: the position, and `⊤` for the exceptional ones. -/
theorem heights (h : TwoStars x a b X Y) : ∃ f : Finset V → WithTop ℝ, ∃ g : Finset V → WithTop ℝ,
    (∀ P ∈ X, ∀ Q ∈ Y, ∀ Q' ∈ Y, Contact x P Q → Contact x P Q' → g Q ≤ f P → g Q' ≤ f P → Q = Q' ∨ P ∈ exceptional x b X) ∧
    (∀ Q ∈ Y, ∀ P ∈ X, ∀ P' ∈ X, Contact x P Q → Contact x P' Q → f P ≤ g Q → f P' ≤ g Q → P = P' ∨ Q ∈ exceptional x a Y) := by
  obtain ⟨f, g, d, d0, fi, gi, st⟩ := position h
  refine ⟨fun P => if P ∈ exceptional x b X then ⊤ else (f P : WithTop ℝ), fun Q => if Q ∈ exceptional x a Y then ⊤ else (g Q : WithTop ℝ), ?_, ?_⟩
  · intro P hP Q hQ Q' hQ' c c' l l'
    by_cases k : P ∈ exceptional x b X
    · exact Or.inr k
    left
    simp only [k, if_false] at l l'
    have k1 : Q ∉ exceptional x a Y := fun k => by simp [k] at l
    have k2 : Q' ∉ exceptional x a Y := fun k => by simp [k] at l'
    simp only [k1, k2, if_false, WithTop.coe_le_coe] at l l'
    have hP := Finset.mem_sdiff.2 ⟨hP, k⟩; have hQ := Finset.mem_sdiff.2 ⟨hQ, k1⟩; have hQ' := Finset.mem_sdiff.2 ⟨hQ', k2⟩
    refine gi hQ hQ' ?_
    rcases st P hP Q hQ c with e | e <;> rcases st P hP Q' hQ' c' with e' | e' <;> linarith
  · intro Q hQ P hP P' hP' c c' l l'
    by_cases k : Q ∈ exceptional x a Y
    · exact Or.inr k
    left
    simp only [k, if_false] at l l'
    have k1 : P ∉ exceptional x b X := fun k => by simp [k] at l
    have k2 : P' ∉ exceptional x b X := fun k => by simp [k] at l'
    simp only [k1, k2, if_false, WithTop.coe_le_coe] at l l'
    have hQ := Finset.mem_sdiff.2 ⟨hQ, k⟩; have hP := Finset.mem_sdiff.2 ⟨hP, k1⟩; have hP' := Finset.mem_sdiff.2 ⟨hP', k2⟩
    refine fi hP hP' ?_
    rcases st P hP Q hQ c with e | e <;> rcases st P' hP' Q hQ c' with e' | e' <;> linarith

theorem acyclic_colouring : AcyclicColouring := by
  intro V x F G m hx hF hG hm
  have proper : ∀ P Q, G.Adj P Q → m P ≠ m Q := fun P Q k e => by
    obtain ⟨h1, h2, d, -⟩ := hG.contact P Q k
    exact Finset.disjoint_left.1 d (hm P h1) (e ▸ hm Q h2)
  refine ⟨proper, fun a b => ?_⟩
  by_cases ab : a = b
  · subst ab
    refine acyclic_of_lower (fun _ => (0 : ℕ)) fun v p q h _ _ _ => ?_
    have h : G.Adj v.1 p.1 := h
    exact absurd ((or_self_iff.1 v.2.2).trans (or_self_iff.1 p.2.2).symm) (proper _ _ h)
  by_cases o : Orth x a b
  · -- all contacts have the same witness
    refine acyclic_of_lower (fun _ => (0 : ℕ)) fun v p q h h' _ _ => ?_
    have h : G.Adj v.1 p.1 := h
    have h' : G.Adj v.1 q.1 := h'
    have np := proper _ _ h; have nq := proper _ _ h'
    refine Subtype.ext (hG.once _ _ _ _ h h' (m v.1) (m p.1) (hm _ v.2.1) (hm _ p.2.1) (hm _ v.2.1) ?_ ?_).2
    · have : m p.1 = m q.1 := by
        rcases v.2.2 with e | e <;> rcases p.2.2 with e1 | e1 <;> rcases q.2.2 with e2 | e2 <;> rw [e, e1] at np <;> rw [e, e2] at nq <;> first | exact absurd rfl np | exact absurd rfl nq | rw [e1, e2]
      rw [this]; exact hm _ q.2.1
    · rcases v.2.2 with e | e <;> rcases p.2.2 with e1 | e1 <;> rw [e, e1] at np ⊢ <;> first | exact absurd rfl np | exact o | exact orth_symm o
  · have h : TwoStars x a b (F.filter fun P => m P = a) (F.filter fun P => m P = b) := ⟨hx, ab, o, fun P hP => ⟨hF P (Finset.mem_filter.1 hP).1, (Finset.mem_filter.1 hP).2 ▸ hm P (Finset.mem_filter.1 hP).1⟩,
      fun P hP => ⟨hF P (Finset.mem_filter.1 hP).1, (Finset.mem_filter.1 hP).2 ▸ hm P (Finset.mem_filter.1 hP).1⟩⟩
    obtain ⟨f, g, h1, h2⟩ := heights h
    refine acyclic_of_lower (fun P => if m P.1 = a then f P.1 else g P.1) fun v p q k k' l l' => ?_
    have k : G.Adj v.1 p.1 := k
    have k' : G.Adj v.1 q.1 := k'
    have np := proper _ _ k; have nq := proper _ _ k'
    obtain ⟨-, -, c⟩ := hG.contact _ _ k; obtain ⟨-, -, c'⟩ := hG.contact _ _ k'
    have hv := v.2.1; have hp := p.2.1; have hq := q.2.1
    refine Subtype.ext ?_
    rcases v.2.2 with e | e
    · have e1 : m p.1 = b := p.2.2.resolve_left fun e1 => np (e.trans e1.symm)
      have e2 : m q.1 = b := q.2.2.resolve_left fun e2 => nq (e.trans e2.symm)
      simp only [e, e1, e2, if_true, Ne.symm ab, if_false] at l l'
      have v' : v.1 ∈ F.filter fun P => m P = a := Finset.mem_filter.2 ⟨hv, e⟩
      have p' : p.1 ∈ F.filter fun P => m P = b := Finset.mem_filter.2 ⟨hp, e1⟩
      have q' : q.1 ∈ F.filter fun P => m P = b := Finset.mem_filter.2 ⟨hq, e2⟩
      rcases h1 _ v' _ p' _ q' c c' l l' with r | r
      · exact r
      · obtain ⟨n, n1, n2, n3⟩ := exceptional_normal h r
        exact (hG.once _ _ _ _ k k' n b n1 (h.right _ p').2 n1 (h.right _ q').2 n3).2
    · have e1 : m p.1 = a := p.2.2.resolve_right fun e1 => np (e.trans e1.symm)
      have e2 : m q.1 = a := q.2.2.resolve_right fun e2 => nq (e.trans e2.symm)
      simp only [e, e1, e2, if_true, Ne.symm ab, if_false] at l l'
      have v' : v.1 ∈ F.filter fun P => m P = b := Finset.mem_filter.2 ⟨hv, e⟩
      have p' : p.1 ∈ F.filter fun P => m P = a := Finset.mem_filter.2 ⟨hp, e1⟩
      have q' : q.1 ∈ F.filter fun P => m P = a := Finset.mem_filter.2 ⟨hq, e2⟩
      rcases h2 _ v' _ p' _ q' c.symm c'.symm l l' with r | r
      · exact r
      · obtain ⟨n, n1, n2, n3⟩ := exceptional_normal h.symm r
        exact (hG.once _ _ _ _ k k' n a n1 (h.left _ p').2 n1 (h.left _ q').2 n3).2

/-! ### Counting -/

/-- **Pairs at one fixed distance**: at most two at each point, and fewer than there are points. -/
theorem count_steps {α β : Type*} {A : Finset α} {B : Finset β} {R : Finset (α × β)} (hR : R ⊆ A ×ˢ B) {f : α → ℝ} {g : β → ℝ} {d : ℝ} (d0 : 0 < d) (fi : Set.InjOn f A) (gi : Set.InjOn g B)
    (st : ∀ e ∈ R, g e.2 = f e.1 + d ∨ g e.2 = f e.1 - d) : R.card ≤ cap A.card B.card := by
  have mA : ∀ e ∈ R, e.1 ∈ A := fun e h => (Finset.mem_product.1 (hR h)).1
  have mB : ∀ e ∈ R, e.2 ∈ B := fun e h => (Finset.mem_product.1 (hR h)).2
  refine le_min ?_ (le_min ?_ ?_)
  · have := Finset.card_le_card_of_injOn (t := A ×ˢ (Finset.univ : Finset Bool)) (fun e : α × β => (e.1, decide (f e.1 < g e.2))) (fun e h => Finset.mem_coe.2 (Finset.mem_product.2 ⟨mA e h, Finset.mem_univ _⟩)) (s := R) (fun e h e' h' k => by
      have k := Prod.mk.inj k
      have k1 : e.1 = e'.1 := k.1
      have k2 : (f e.1 < g e.2) ↔ (f e'.1 < g e'.2) := by simpa using k.2
      refine Prod.ext k1 (gi (mB e h) (mB e' h') ?_)
      rw [← k1] at k2
      rcases st e h with r | r <;> rcases st e' h' with r' | r' <;> rw [← k1] at r' <;> rw [r, r'] at k2 ⊢
      · exact absurd (k2.1 (by linarith)) (by linarith)
      · exact absurd (k2.2 (by linarith)) (by linarith))
    simpa [mul_comm] using this
  · have := Finset.card_le_card_of_injOn (t := B ×ˢ (Finset.univ : Finset Bool)) (fun e : α × β => (e.2, decide (f e.1 < g e.2))) (fun e h => Finset.mem_coe.2 (Finset.mem_product.2 ⟨mB e h, Finset.mem_univ _⟩)) (s := R) (fun e h e' h' k => by
      have k := Prod.mk.inj k
      have k1 : e.2 = e'.2 := k.1
      have k2 : (f e.1 < g e.2) ↔ (f e'.1 < g e'.2) := by simpa using k.2
      refine Prod.ext (fi (mA e h) (mA e' h') ?_) k1
      rw [← k1] at k2
      rcases st e h with r | r <;> rcases st e' h' with r' | r' <;> rw [← k1] at r'
      · linarith
      · exact absurd (k2.1 (by linarith)) (by linarith)
      · exact absurd (k2.2 (by linarith)) (by linarith)
      · linarith)
    simpa [mul_comm] using this
  · by_cases em : R = ∅
    · rw [em]; simp
    obtain ⟨e0, h0⟩ := Finset.nonempty_iff_ne_empty.2 em
    -- the higher end determines the pair, and the lowest point is no higher end
    let S : Finset (α ⊕ β) := A.disjSum B
    let ht : α ⊕ β → ℝ := Sum.elim f g
    obtain ⟨m, hm, low⟩ := Finset.exists_min_image S ht ⟨Sum.inl e0.1, Finset.inl_mem_disjSum.2 (mA e0 h0)⟩
    have := Finset.card_le_card_of_injOn (s := R) (t := S.erase m) (fun e : α × β => if f e.1 < g e.2 then Sum.inr e.2 else Sum.inl e.1) (fun e h => by
      have l1 := low _ (Finset.inl_mem_disjSum.2 (mA e h)); have l2 := low _ (Finset.inr_mem_disjSum.2 (mB e h))
      simp only [ht, Sum.elim_inl, Sum.elim_inr] at l1 l2
      by_cases k : f e.1 < g e.2
      · simp only [k, if_true, Finset.coe_erase, Set.mem_diff, Finset.mem_coe, Set.mem_singleton_iff]
        exact ⟨Finset.inr_mem_disjSum.2 (mB e h), fun q => by rw [← q] at l1; simp only [Sum.elim_inr] at l1; linarith⟩
      · simp only [k, if_false, Finset.coe_erase, Set.mem_diff, Finset.mem_coe, Set.mem_singleton_iff]
        refine ⟨Finset.inl_mem_disjSum.2 (mA e h), fun q => ?_⟩
        rw [← q] at l2; simp only [Sum.elim_inl] at l2
        rcases st e h with r | r <;> [exact k (by linarith); linarith]) (fun e h e' h' q => by
      simp only at q
      by_cases k : f e.1 < g e.2 <;> by_cases k' : f e'.1 < g e'.2 <;> simp only [k, k', if_true, if_false, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq] at q
      · refine Prod.ext (fi (mA e h) (mA e' h') ?_) q
        rcases st e h with r | r <;> rcases st e' h' with r' | r' <;> rw [← q] at r' k' <;> linarith
      · refine Prod.ext q (gi (mB e h) (mB e' h') ?_)
        rcases st e h with r | r <;> rcases st e' h' with r' | r' <;> rw [← q] at r' k' <;> first | linarith | exact absurd (by linarith) k | exact absurd (by linarith) k')
    rwa [Finset.card_erase_of_mem hm, Finset.card_disjSum] at this

/-- The contacts of ordinary bases. -/
noncomputable def inner (x : V → E) (a b : V) (X Y : Finset (Finset V)) : Finset (Finset V × Finset V) := contacts x (X \ exceptional x b X) (Y \ exceptional x a Y)

theorem inner_le (h : TwoStars x a b X Y) : (inner x a b X Y).card ≤ cap (X \ exceptional x b X).card (Y \ exceptional x a Y).card := by
  obtain ⟨f, g, d, d0, fi, gi, st⟩ := position h
  exact count_steps (Finset.filter_subset _ _) d0 fi gi fun e he => by
    obtain ⟨m, c⟩ := Finset.mem_filter.1 he
    exact st _ (Finset.mem_product.1 m).1 _ (Finset.mem_product.1 m).2 c

theorem mem_across {e : V × V} : e ∈ across x X Y ↔ ∃ P ∈ X, ∃ Q ∈ Y, Disjoint P Q ∧ e.1 ∈ P ∧ e.2 ∈ Q ∧ Orth x e.1 e.2 := by
  simp only [across, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, id]
  exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨P, hP, Q, hQ, -, h1, h2, -⟩ := h; exact ⟨⟨P, hP, h1⟩, Q, hQ, h2⟩, h⟩⟩

theorem mem_contacts {e : Finset V × Finset V} : e ∈ contacts x X Y ↔ e.1 ∈ X ∧ e.2 ∈ Y ∧ Contact x e.1 e.2 := by
  simp only [contacts, Finset.mem_filter, Finset.mem_product, and_assoc]

theorem card_ordinary (b : V) (X : Finset (Finset V)) : (X \ exceptional x b X).card + (exceptional x b X).card = X.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)

/-- **056bp46, section 2.** -/
theorem capacities : Capacities := by
  intro V x a b X Y h A B e e' he he' hA hB
  have cA : (X \ exceptional x b X).card = A := by have := card_ordinary (x := x) b X; omega
  have cB : (Y \ exceptional x a Y).card = B := by have := card_ordinary (x := x) a Y; omega
  have i := inner_le h
  rw [cA, cB] at i
  refine ⟨he ▸ exceptional_le h, he' ▸ exceptional_le h.symm, ?_, ?_⟩
  · have sub : contacts x X Y ⊆ inner x a b X Y ∪ (exceptional x b X ×ˢ (Y \ exceptional x a Y)) ∪ ((X \ exceptional x b X) ×ˢ exceptional x a Y) := fun p hp => by
      obtain ⟨h1, h2, c⟩ := mem_contacts.1 hp
      by_cases k : p.1 ∈ exceptional x b X <;> by_cases k' : p.2 ∈ exceptional x a Y
      · exact absurd c.1 (not_both h k k')
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.2 ⟨k, Finset.mem_sdiff.2 ⟨h2, k'⟩⟩))
      · exact Finset.mem_union_right _ (Finset.mem_product.2 ⟨Finset.mem_sdiff.2 ⟨h1, k⟩, k'⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_contacts.2 ⟨Finset.mem_sdiff.2 ⟨h1, k⟩, Finset.mem_sdiff.2 ⟨h2, k'⟩, c⟩))
    have := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    rw [Finset.card_product, Finset.card_product, cA, cB, ← he, ← he', mul_comm A e'] at this
    omega
  · -- a witness of an ordinary contact determines nothing more than the contact; an exceptional base has one witness
    have ex : ∀ {a b : V} {X Y : Finset (Finset V)}, TwoStars x a b X Y → (across x (exceptional x b X) (Y \ exceptional x a Y)).card ≤ (exceptional x b X).card * min 1 (Y \ exceptional x a Y).card := fun {a b X Y} h => by
      by_cases k : (across x (exceptional x b X) (Y \ exceptional x a Y)) = ∅
      · rw [k]; simp
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.2 k
      obtain ⟨P, hP, Q, hQ, -⟩ := mem_across.1 hp
      have c1 : 0 < (exceptional x b X).card := Finset.card_pos.2 ⟨P, hP⟩
      have c2 : 0 < (Y \ exceptional x a Y).card := Finset.card_pos.2 ⟨Q, hQ⟩
      have : (across x (exceptional x b X) (Y \ exceptional x a Y)).card ≤ 1 := Finset.card_le_one.2 fun p hp q hq => by
        obtain ⟨P, hP, Q, hQ, d, p1, p2, o⟩ := mem_across.1 hp
        obtain ⟨P', hP', Q', hQ', d', q1, q2, o'⟩ := mem_across.1 hq
        obtain ⟨e1, e2, e3⟩ := exceptional_witness h hP (Finset.mem_sdiff.1 hQ).1 d p1 p2 o
        obtain ⟨f1, f2, f3⟩ := exceptional_witness h hP' (Finset.mem_sdiff.1 hQ').1 d' q1 q2 o'
        exact Prod.ext (normal_unique h.rays h.ne e2 e3 f2 f3) (e1.trans f1.symm)
      calc _ ≤ 1 * 1 := this
        _ ≤ _ := Nat.mul_le_mul c1 (by omega)
    have flip : ∀ {X Y : Finset (Finset V)}, (across x X Y).card ≤ (across x Y X).card := fun {X Y} => Finset.card_le_card_of_injOn Prod.swap (fun p hp => by
      obtain ⟨P, hP, Q, hQ, d, p1, p2, o⟩ := mem_across.1 hp
      exact mem_across.2 ⟨Q, hQ, P, hP, d.symm, p2, p1, orth_symm o⟩) Prod.swap_injective.injOn
    have ord : (across x (X \ exceptional x b X) (Y \ exceptional x a Y)).card ≤ (inner x a b X Y).card := by
      have ch : ∀ p ∈ across x (X \ exceptional x b X) (Y \ exceptional x a Y), ∃ q ∈ inner x a b X Y, p.1 ∈ q.1 ∧ p.2 ∈ q.2 ∧ Orth x p.1 p.2 := fun p hp => by
        obtain ⟨P, hP, Q, hQ, d, p1, p2, o⟩ := mem_across.1 hp
        exact ⟨(P, Q), mem_contacts.2 ⟨hP, hQ, d, _, p1, _, p2, o⟩, p1, p2, o⟩
      haveI : Nonempty (Finset V × Finset V) := ⟨(∅, ∅)⟩
      choose! q q1 q2 q3 q4 using ch
      refine Finset.card_le_card_of_injOn q q1 fun p hp p' hp' k => ?_
      obtain ⟨m, m', d, -⟩ := mem_contacts.1 (q1 p hp)
      have := one_contact h.rays (h.left _ (Finset.mem_sdiff.1 m).1).1 (h.right _ (Finset.mem_sdiff.1 m').1).1 d (q2 p hp) (q3 p hp) (k ▸ q2 p' hp') (k ▸ q3 p' hp') (q4 p hp) (q4 p' hp')
      exact Prod.ext this.1 this.2
    have sub : across x X Y ⊆ across x (X \ exceptional x b X) (Y \ exceptional x a Y) ∪ across x (exceptional x b X) (Y \ exceptional x a Y) ∪ across x (X \ exceptional x b X) (exceptional x a Y) := fun p hp => by
      obtain ⟨P, hP, Q, hQ, d, r⟩ := mem_across.1 hp
      by_cases k : P ∈ exceptional x b X <;> by_cases k' : Q ∈ exceptional x a Y
      · exact absurd d (not_both h k k')
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_across.2 ⟨P, k, Q, Finset.mem_sdiff.2 ⟨hQ, k'⟩, d, r⟩))
      · exact Finset.mem_union_right _ (mem_across.2 ⟨P, Finset.mem_sdiff.2 ⟨hP, k⟩, Q, k', d, r⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_across.2 ⟨P, Finset.mem_sdiff.2 ⟨hP, k⟩, Q, Finset.mem_sdiff.2 ⟨hQ, k'⟩, d, r⟩))
    have := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have e1 := ex h; have e2 := flip.trans (ex h.symm)
    rw [cB, ← he] at e1; rw [cA, ← he'] at e2
    omega

end AcyclicContacts
