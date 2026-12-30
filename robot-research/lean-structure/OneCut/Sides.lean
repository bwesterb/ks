import OneCut.Small

/-! # Two sides at a ray: gluing colourings, and the types that a critical system must have

No numbers here.  `cut_types`, `base_types`, `apart_types` say exactly what the two sides must forbid. -/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace OneCut

variable {V : Type} {x : V → E} {v : V} {A B : Set V} {R : V → V → Prop} {p q : V}

theorem Sides.symm (S : Sides x v A B R) : Sides x v B A (fun b a => R a b) :=
  ⟨fun w => (S.cover w).symm, S.right, S.left, fun w h1 h2 => S.meet w h2 h1, S.moreB, S.moreA,
    fun b hb a ha b0 a0 o => S.cross a ha b hb a0 b0 (sym0 o)⟩

theorem Sides.symm_one (S : Sides x v A B (oneEdge p q)) : Sides x v B A (oneEdge q p) :=
  ⟨S.symm.cover, S.symm.left, S.symm.right, S.symm.meet, S.symm.moreA, S.symm.moreB,
    fun b hb a ha b0 a0 o => (S.symm.cross b hb a ha b0 a0 o).symm⟩

theorem Sides.symm_no (S : Sides x v A B noEdge) : Sides x v B A noEdge :=
  ⟨S.symm.cover, S.symm.left, S.symm.right, S.symm.meet, S.symm.moreA, S.symm.moreB, S.symm.cross⟩

/-- The sides have `n + 1` rays together. -/
theorem Sides.card [Fintype V] (S : Sides x v A B R) : A.ncard + B.ncard = Fintype.card V + 1 := by
  have h1 : A ∪ B = Set.univ := Set.eq_univ_of_forall S.cover
  have h2 : A ∩ B = {v} := by
    ext w
    constructor
    · exact fun h => S.meet w h.1 h.2
    · rintro rfl; exact ⟨S.left, S.right⟩
  rw [← Set.ncard_union_add_ncard_inter A B, h1, h2, Set.ncard_univ, Set.ncard_singleton, Nat.card_eq_fintype_card]

/-- **Gluing.**  Colourings of the two sides that agree at `v` never satisfy both: no 11 across a right angle, and a
1 in each base across.  (Otherwise their union colours the system.) -/
theorem Sides.no_glue (S : Sides x v A B R) (hx : IsKS x)
    (hR : ∀ a a' b b', R a b → R a' b' → a = a' ∧ b = b') {c d : Set V} (hc : IsColouring x A c)
    (hd : IsColouring x B d) (hv : v ∈ c ↔ v ∈ d)
    (h11 : ∀ a ∈ c, ∀ b ∈ d, a ≠ v → b ≠ v → R a b → ¬Orth x a b)
    (hbase : ∀ a ∈ A, ∀ b ∈ B, R a b → Orth x v a → Orth x v b → v ∈ c ∨ a ∈ c ∨ b ∈ d) : False := by
  refine (isKS_iff.1 hx).2 ⟨c ∪ d, fun _ _ => trivial, ?_, ?_⟩
  · have key : ∀ a ∈ c, ∀ b ∈ d, a ≠ b → ¬Orth x a b := by
      intro a ha b hb hab o
      by_cases a0 : a = v
      · subst a0; exact hd.not_orth a (hv.1 ha) b hb hab o
      by_cases b0 : b = v
      · subst b0; exact hc.not_orth a ha b (hv.2 hb) hab o
      exact h11 a ha b hb a0 b0 (S.cross a (hc.subset ha) b (hd.subset hb) a0 b0 o) o
    rintro a (ha | ha) b (hb | hb) hab
    · exact hc.not_orth a ha b hb hab
    · exact key a ha b hb hab
    · exact fun o => key b hb a ha hab.symm (sym0 o)
    · exact hd.not_orth a ha b hb hab
  · intro T hT _
    by_cases h1 : ∀ i, T i ∈ A
    · obtain ⟨i, hi⟩ := hc.meets T hT h1; exact ⟨i, Or.inl hi⟩
    by_cases h2 : ∀ i, T i ∈ B
    · obtain ⟨i, hi⟩ := hd.meets T hT h2; exact ⟨i, Or.inr hi⟩
    push Not at h1 h2
    obtain ⟨i, hi⟩ := h1
    obtain ⟨j, hj⟩ := h2
    have iB := (S.cover (T i)).resolve_left hi
    have jA := (S.cover (T j)).resolve_right hj
    have iv : T i ≠ v := fun e => hi (e ▸ S.left)
    have jv : T j ≠ v := fun e => hj (e ▸ S.right)
    have hij : j ≠ i := by rintro rfl; exact hi jA
    have r1 := S.cross _ jA _ iB jv iv (hT j i hij)
    obtain ⟨k, ki, kj⟩ : ∃ k, k ≠ i ∧ k ≠ j := by
      have : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j := by decide
      exact this i j
    have inj := IsBase.inj hx.isRays hT
    have kv : T k = v := by
      by_contra kv
      rcases S.cover (T k) with h | h
      · exact kj (inj (hR _ _ _ _ (S.cross _ h _ iB kv iv (hT k i ki)) r1).1)
      · exact ki (inj (hR _ _ _ _ (S.cross _ jA _ h jv kv (hT j k kj.symm)) r1).2)
    rcases hbase _ jA _ iB r1 (kv ▸ hT k j kj) (kv ▸ hT k i ki) with h | h | h
    exacts [⟨k, Or.inl (kv ▸ h)⟩, ⟨j, Or.inl h⟩, ⟨i, Or.inr h⟩]

/-- A set of rays that misses a needed ray has a colouring. -/
theorem colouring_of_needed [Fintype V] (hx : IsRays x) (hN : Needed (orthGraph x) q) (hq : q ∉ A) :
    ∃ c, IsColouring x A c := by
  classical
  obtain ⟨c, -, h1, h2⟩ := hN
  refine ⟨c ∩ A, fun _ h => h.2, fun a ha b hb hab o => h1 a ha.1 b hb.1 ⟨hab, o⟩, fun T hT hA => ?_⟩
  have adj : ∀ i j, i ≠ j → (orthGraph x).Adj (T i) (T j) := fun i j hij => ⟨hx.ne_of_orth (hT i j hij), hT i j hij⟩
  obtain ⟨a, ha, hac⟩ := h2 {T 0, T 1, T 2} (tri_of_adj (adj 0 1 (by decide)) (adj 0 2 (by decide))
    (adj 1 2 (by decide))) (by
      intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl <;> exact hq (hA _))
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  exacts [⟨0, hac, hA 0⟩, ⟨1, hac, hA 1⟩, ⟨2, hac, hA 2⟩]

/-- In a critical system the side `A` has a colouring. -/
theorem Sides.colA [Fintype V] (S : Sides x v A B R) (hx : RayCritical x) : ∃ c, IsColouring x A c := by
  obtain ⟨b, hb, hbv⟩ := S.moreB
  exact colouring_of_needed hx.ks.isRays (hx.needed b) fun h => hbv (S.meet b h hb)

/-! ### The types -/

/-- **A cut at `v`: one side forces `v` to 0 and the other forces it to 1.** -/
theorem Sides.cut_types [Fintype V] (S : Sides x v A B noEdge) (hx : RayCritical x) :
    (AllZero x A v ∧ AllOne x B v) ∨ (AllOne x A v ∧ AllZero x B v) := by
  have no : ∀ {c d}, IsColouring x A c → IsColouring x B d → ¬(v ∈ c ↔ v ∈ d) := fun hc hd h =>
    S.no_glue hx.ks (fun _ _ _ _ h => h.elim) hc hd h (fun _ _ _ _ _ _ h => h.elim) fun _ _ _ _ h => h.elim
  obtain ⟨c, hc⟩ := S.colA hx
  obtain ⟨d, hd⟩ := S.symm.colA hx
  by_cases h : v ∈ c
  · have hB : AllZero x B v := fun d' hd' h' => no hc hd' (iff_of_true h h')
    exact Or.inr ⟨fun c' hc' => by_contra fun h' => no hc' hd (iff_of_false h' (hB d hd)), hB⟩
  · have hB : AllOne x B v := fun d' hd' => by_contra fun h' => no hc hd' (iff_of_false h h')
    exact Or.inl ⟨fun c' hc' h' => no hc' hd (iff_of_true h' (hB d hd)), hB⟩

/-- What a side `A` with `v` always 0 and the other side `B` must do if `v p q` is a base. -/
def BasePart (x : V → E) (v : V) (A B : Set V) (p q : V) : Prop :=
  AllZero x A v ∧ (AllOne x B v ∨ (AllOne x A p ∧ No00 x B v q) ∨ (AllZero x A p ∧ AllZero x B q))

/-- **One right angle `p`-`q` across, in the base `v p q`.** -/
theorem Sides.base_types [Fintype V] (S : Sides x v A B (oneEdge p q)) (hx : RayCritical x) (pq : Orth x p q)
    (vq : Orth x v q) (vp : Orth x v p) : BasePart x v A B p q ∨ BasePart x v B A q p := by
  -- one side always 0 at `v`
  have half : ∀ {A B : Set V} {p q : V}, Sides x v A B (oneEdge p q) → Orth x p q → Orth x v q →
      AllZero x A v → BasePart x v A B p q := by
    intro A B p q S pq vq h0
    refine ⟨h0, ?_⟩
    by_cases h1 : AllOne x B v
    · exact Or.inl h1
    right
    have iff : ∀ {c d}, IsColouring x A c → IsColouring x B d → v ∉ d → (p ∈ c ↔ q ∈ d) := by
      intro c d hc hd hv
      by_contra hn
      refine S.no_glue hx.ks (fun _ _ _ _ h h' => ⟨h.1.trans h'.1.symm, h.2.trans h'.2.symm⟩) hc hd
        (iff_of_false (h0 c hc) hv) ?_ ?_
      · rintro a ha b hb - - ⟨rfl, rfl⟩
        exact absurd (iff_of_true ha hb) hn
      · rintro a - b - ⟨rfl, rfl⟩ - -
        by_contra h
        push Not at h
        exact hn (iff_of_false h.2.1 h.2.2)
    obtain ⟨c, hc⟩ := S.colA hx
    unfold AllOne at h1
    push Not at h1
    obtain ⟨d, hd, hvd⟩ := h1
    by_cases hp : p ∈ c
    · exact Or.inl ⟨fun c' hc' => (iff hc' hd hvd).2 ((iff hc hd hvd).1 hp), fun d' hd' => by
        by_cases h : v ∈ d'
        exacts [Or.inl h, Or.inr ((iff hc hd' h).1 hp)]⟩
    · refine Or.inr ⟨fun c' hc' h => hp ((iff hc hd hvd).2 ((iff hc' hd hvd).1 h)), fun d' hd' h => ?_⟩
      have h' : v ∉ d' := fun h' => hd'.not_orth v h' q h (hx.ks.isRays.ne_of_orth vq) vq
      exact hp ((iff hc hd' h').2 h)
  by_cases h0 : AllZero x A v
  · exact Or.inl (half S pq vq h0)
  · refine Or.inr (half S.symm_one (sym0 pq) vp fun d hd hvd => ?_)
    unfold AllZero at h0
    push Not at h0
    obtain ⟨c, hc, hvc⟩ := h0
    refine S.no_glue hx.ks (fun _ _ _ _ h h' => ⟨h.1.trans h'.1.symm, h.2.trans h'.2.symm⟩) hc hd
      (iff_of_true hvc hvd) ?_ fun _ _ _ _ _ _ _ => Or.inl hvc
    rintro a ha b - - - ⟨rfl, rfl⟩
    exact absurd vp (hc.not_orth v hvc a ha (hx.ks.isRays.ne_of_orth vp))

/-- **One right angle `p`-`q` across, not in a base with `v`.**  Both sides forbid 00; or one side forces `v` to 1 and
the other forces it to 0; or one side forces 11 and the other forbids 10. -/
theorem Sides.apart_types [Fintype V] (S : Sides x v A B (oneEdge p q)) (hx : RayCritical x)
    (hv : ¬(Orth x v p ∧ Orth x v q)) :
    (No00 x A v p ∧ No00 x B v q) ∨ (AllOne x A v ∧ (AllZero x B v ∨ AllOne x A p ∧ No10 x B v q)) ∨
      (AllOne x B v ∧ (AllZero x A v ∨ AllOne x B q ∧ No10 x A v p)) := by
  have both : ∀ {c d}, IsColouring x A c → IsColouring x B d → (v ∈ c ↔ v ∈ d) → p ∈ c ∧ q ∈ d := by
    intro c d hc hd h
    by_contra hn
    refine S.no_glue hx.ks (fun _ _ _ _ h h' => ⟨h.1.trans h'.1.symm, h.2.trans h'.2.symm⟩) hc hd h ?_ ?_
    · rintro a ha b hb - - ⟨rfl, rfl⟩
      exact absurd ⟨ha, hb⟩ hn
    · rintro a - b - ⟨rfl, rfl⟩ h1 h2
      exact absurd ⟨h1, h2⟩ hv
  by_cases hA : AllOne x A v
  · refine Or.inr (Or.inl ⟨hA, ?_⟩)
    by_cases hB : AllZero x B v
    · exact Or.inl hB
    unfold AllZero at hB
    push Not at hB
    obtain ⟨d, hd, hvd⟩ := hB
    obtain ⟨c, hc⟩ := S.colA hx
    exact Or.inr ⟨fun c' hc' => (both hc' hd (iff_of_true (hA c' hc') hvd)).1,
      fun d' hd' h => (both hc hd' (iff_of_true (hA c hc) h)).2⟩
  by_cases hB : AllOne x B v
  · refine Or.inr (Or.inr ⟨hB, ?_⟩)
    by_cases hA' : AllZero x A v
    · exact Or.inl hA'
    unfold AllZero at hA'
    push Not at hA'
    obtain ⟨c, hc, hvc⟩ := hA'
    obtain ⟨d, hd⟩ := S.symm.colA hx
    exact Or.inr ⟨fun d' hd' => (both hc hd' (iff_of_true hvc (hB d' hd'))).2,
      fun c' hc' h => (both hc' hd (iff_of_true h (hB d hd))).1⟩
  unfold AllOne at hA hB
  push Not at hA hB
  obtain ⟨c, hc, hvc⟩ := hA
  obtain ⟨d, hd, hvd⟩ := hB
  refine Or.inl ⟨fun c' hc' => ?_, fun d' hd' => ?_⟩
  · by_cases h : v ∈ c'
    exacts [Or.inl h, Or.inr (both hc' hd (iff_of_false h hvd)).1]
  · by_cases h : v ∈ d'
    exacts [Or.inl h, Or.inr (both hc hd' (iff_of_false hvc h)).2]

/-! ### The small bounds for a side -/

section count
variable {N : ℕ} {a b : V}

/-- A colouring of the rays of `A` on their own is a colouring of the side `A`. -/
theorem isColouring_image {c : Set A} (h : IsColouring (fun w : A => x w) Set.univ c) :
    IsColouring x A (Subtype.val '' c) := by
  refine ⟨by rintro _ ⟨a, -, rfl⟩; exact a.2, ?_, fun T hT hA => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact h.not_orth a ha b hb fun e => hab (congrArg _ e)
  · obtain ⟨i, hi⟩ := h.meets (fun i => ⟨T i, hA i⟩) hT fun _ => trivial
    exact ⟨i, _, hi, rfl⟩

theorem isRays_sub (hx : IsRays x) : IsRays (fun w : A => x w) :=
  ⟨fun _ => hx.ne_zero _, fun _ _ h => hx.not_parallel _ _ fun e => h (Subtype.ext e)⟩

theorem mem_image' {c : Set A} (ha : a ∈ A) : a ∈ Subtype.val '' c ↔ (⟨a, ha⟩ : A) ∈ c := by simp [ha]

variable [Fintype V]

theorem AllZero.card (h : AllZero x A a) (hx : IsRays x) (hN : ThreeLoose.ZeroNeeds N) (ha : a ∈ A) :
    N ≤ A.ncard := by
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact hN A _ ⟨a, ha⟩ (isRays_sub hx) fun c hc k => h _ (isColouring_image hc) ((mem_image' ha).2 k)

theorem AllOne.card (h : AllOne x A a) (hx : IsRays x) (hN : ForcedOne.OneNeeds N) (ha : a ∈ A) : N ≤ A.ncard := by
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact hN A _ ⟨a, ha⟩ (isRays_sub hx) fun c hc => (mem_image' ha).1 (h _ (isColouring_image hc))

theorem No00.card (h : No00 x A a b) (hx : IsRays x) (hN : ZeroZeroNeeds N) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    N ≤ A.ncard := by
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact hN A _ ⟨a, ha⟩ ⟨b, hb⟩ (isRays_sub hx) (fun e => hab (congrArg Subtype.val e)) fun c hc =>
    (h _ (isColouring_image hc)).imp (mem_image' ha).1 (mem_image' hb).1

theorem No10.card (h : No10 x A a b) (hx : IsRays x) (hN : OneZeroNeeds N) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    N ≤ A.ncard := by
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact hN A _ ⟨a, ha⟩ ⟨b, hb⟩ (isRays_sub hx) (fun e => hab (congrArg Subtype.val e)) fun c hc k =>
    (mem_image' hb).1 (h _ (isColouring_image hc) ((mem_image' ha).2 k))

end count

/-! ### Sides from the graph -/

/-- `G - v` is not connected: two sides without a right angle across. -/
theorem sides_of_not_connected (hx : IsKS x) (h : ¬(without x v).Connected) : ∃ A B, Sides x v A B noEdge := by
  have hne : Nonempty {w // w ≠ v} := by
    obtain ⟨a, b, -, hab, -⟩ := hx.uncolourable ∅ (by simp)
    by_cases e : a = v
    exacts [⟨b, fun e' => hab (e.trans e'.symm)⟩, ⟨a, e⟩]
  have h' : ¬(without x v).Preconnected := fun k => h ⟨k⟩
  unfold SimpleGraph.Preconnected at h'
  push Not at h'
  obtain ⟨a, b, hab⟩ := h'
  refine ⟨{w | ∀ k : w ≠ v, (without x v).Reachable a ⟨w, k⟩}, {w | ∀ k : w ≠ v, ¬(without x v).Reachable a ⟨w, k⟩},
    fun w => ?_, fun k => absurd rfl k, fun k => absurd rfl k, fun w h1 h2 => by_contra fun k => h2 k (h1 k),
    ⟨a, fun _ => SimpleGraph.Reachable.refl _, a.2⟩, ⟨b, fun _ => hab, b.2⟩, fun c hc d hd c0 d0 o => ?_⟩
  · by_cases k : w = v
    · exact Or.inl fun k' => absurd k k'
    · by_cases r : (without x v).Reachable a ⟨w, k⟩
      exacts [Or.inl fun _ => r, Or.inr fun _ => r]
  · refine hd d0 ((hc c0).trans (SimpleGraph.Adj.reachable (G := without x v) ⟨?_, o⟩))
    rintro rfl; exact hd d0 (hc c0)

/-- A bridge `p`-`q` of `G - v`: two sides with this one right angle across. -/
theorem sides_of_bridge {p q : {w // w ≠ v}} (h : (without x v).IsBridge s(p, q)) :
    ∃ A B, Sides x v A B (oneEdge p.1 q.1) ∧ p.1 ∈ A ∧ q.1 ∈ B := by
  rw [SimpleGraph.isBridge_iff] at h
  set H := (without x v).deleteEdges {s(p, q)} with hH
  have hp : p.1 ∈ {w | ∀ k : w ≠ v, H.Reachable p ⟨w, k⟩} := fun _ => SimpleGraph.Reachable.refl _
  have hq : q.1 ∈ {w | ∀ k : w ≠ v, ¬H.Reachable p ⟨w, k⟩} := fun _ => h
  refine ⟨{w | ∀ k : w ≠ v, H.Reachable p ⟨w, k⟩}, {w | ∀ k : w ≠ v, ¬H.Reachable p ⟨w, k⟩},
    ⟨fun w => ?_, fun k => absurd rfl k, fun k => absurd rfl k,
    fun w h1 h2 => by_contra fun k => h2 k (h1 k), ⟨p, hp, p.2⟩, ⟨q, hq, q.2⟩, fun c hc d hd c0 d0 o => ?_⟩, hp, hq⟩
  · by_cases k : w = v
    · exact Or.inl fun k' => absurd k k'
    · by_cases r : H.Reachable p ⟨w, k⟩
      exacts [Or.inl fun _ => r, Or.inr fun _ => r]
  · have hcd : c ≠ d := by rintro rfl; exact hd d0 (hc c0)
    by_cases e : s((⟨c, c0⟩ : {w // w ≠ v}), ⟨d, d0⟩) = s(p, q)
    · rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨congrArg Subtype.val e1, congrArg Subtype.val e2⟩
      · exact absurd (e1 ▸ hc c0) h
    · refine absurd ((hc c0).trans (SimpleGraph.Adj.reachable ?_)) (hd d0)
      rw [hH, SimpleGraph.deleteEdges_adj]
      exact ⟨⟨hcd, o⟩, e⟩

end OneCut
