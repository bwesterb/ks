import CompleteSeven.Colour

/-!
# 056bp37: main theorems

READ THIS.  Nothing is assumed in `marked` (section 2, except `six`, which is an argument), `cover_of`, `degree_of` (section 1).  `noCompleteSeven`: the theorem, from `OnePattern` (056bp23), `SphereSeven` (056bp26)
and `Enumeration` (the search of this text).
-/

open scoped InnerProductSpace
open TriangleRules SevenAndThree StrongLinks Finset

namespace CompleteSeven

variable {V : Type} {x : V → E}

/-! ### Section 1: a smallest system -/

/-- There is no colouring: every selection without right angles misses an orthogonal triple. -/
def NoColouring (G : SimpleGraph V) : Prop := ∀ S : Set V, Independent G S → ∃ B : Finset V, G.IsNClique 3 B ∧ ∀ v ∈ B, v ∉ S

/-- **`v` is needed**: without it there is a colouring. -/
def NeededRay (G : SimpleGraph V) (v : V) : Prop := ∃ S : Set V, v ∉ S ∧ Independent G S ∧ ∀ B : Finset V, G.IsNClique 3 B → v ∉ B → ∃ w ∈ B, w ∈ S

/-- **A needed ray is in a base.** -/
theorem in_base {G : SimpleGraph V} (U : NoColouring G) {v : V} (n : NeededRay G v) : ∃ B : Finset V, G.IsNClique 3 B ∧ v ∈ B := by
  obtain ⟨S, -, i, h⟩ := n
  obtain ⟨B, hB, k⟩ := U S i
  refine ⟨B, hB, by_contra fun m => ?_⟩
  obtain ⟨w, hw, wS⟩ := h B hB m; exact k w hw wS

/-- **A needed ray has a third right angle**: with only the two mates of a base, `v` could be added to a colouring that misses this base. -/
theorem third {G : SimpleGraph V} (U : NoColouring G) {v : V} (n : NeededRay G v) : ∃ a b w, G.Adj v a ∧ G.Adj v b ∧ G.Adj v w ∧ a ≠ b ∧ w ≠ a ∧ w ≠ b := by
  obtain ⟨B, hB, hv⟩ := in_base U n
  obtain ⟨a, b, T⟩ := three_of hB hv
  by_contra k
  have all : ∀ w, G.Adj v w → w = a ∨ w = b := fun w vw => by
    by_contra m; push Not at m; exact k ⟨a, b, w, T.pq, T.pr, vw, T.qr.ne, m.1, m.2⟩
  obtain ⟨S, vS, i, h⟩ := n
  -- every base through `v` is this one
  have only : ∀ C : Finset V, G.IsNClique 3 C → v ∈ C → ∀ w ∈ B, w ∈ C := fun C hC vC => by
    obtain ⟨a', b', T'⟩ := three_of hC vC
    intro w hw
    rw [T'.mem]
    have h1 := all a' T'.pq; have h2 := all b' T'.pr; have h3 := T'.qr.ne
    rcases (T.mem w).1 hw with rfl | rfl | rfl
    · exact Or.inl rfl
    · rcases h1 with rfl | rfl
      · tauto
      · rcases h2 with rfl | rfl
        · tauto
        · exact absurd rfl h3
    · rcases h1 with rfl | rfl
      · rcases h2 with rfl | rfl
        · exact absurd rfl h3
        · tauto
      · tauto
  by_cases m : a ∈ S ∨ b ∈ S
  · obtain ⟨C, hC, no⟩ := U S i
    by_cases vC : v ∈ C
    · rcases m with m | m
      · exact no a (only C hC vC a ((T.mem a).2 (by simp))) m
      · exact no b (only C hC vC b ((T.mem b).2 (by simp))) m
    · obtain ⟨w, hw, wS⟩ := h C hC vC; exact no w hw wS
  · have free : ∀ w ∈ S, ¬G.Adj v w := fun w hw a' => by
      rcases all w a' with rfl | rfl
      exacts [m (Or.inl hw), m (Or.inr hw)]
    obtain ⟨C, hC, no⟩ := U (insert v S) (by
      rintro u (rfl | hu) w (rfl | hw) e
      · exact e.ne rfl
      · exact free w hw e
      · exact free u hu e.symm
      · exact i u hu w hw e)
    by_cases vC : v ∈ C
    · exact no v vC (Set.mem_insert _ _)
    · obtain ⟨w, hw, wS⟩ := h C hC vC; exact no w hw (Set.mem_insert_of_mem _ wS)

/-- The right angles of an outside ray are its old supporters and its neighbours in the outside graph. -/
theorem degree_of [Fintype V] {G : SimpleGraph V} {old : Fin 21 → V} (U : NoColouring G) {v : V} (n : NeededRay G v) : 3 ≤ (sup G old v).card + outDeg G old v := by
  classical
  obtain ⟨a, b, w, va, vb, vw, ab, wa, wb⟩ := third U n
  have sub : ({a, b, w} : Finset V) ⊆ (sup G old v).image old ∪ univ.filter fun u => Outside old u ∧ G.Adj v u := by
    have one : ∀ {u}, G.Adj v u → u ∈ (sup G old v).image old ∪ univ.filter fun u => Outside old u ∧ G.Adj v u := fun {u} vu => by
      by_cases o : Outside old u
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, o, vu⟩)
      · obtain ⟨i, rfl⟩ := not_outside o; exact mem_union_left _ (mem_image.2 ⟨i, mem_sup'.2 vu, rfl⟩)
    simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨one va, one vb, one vw⟩
  have c3 : ({a, b, w} : Finset V).card = 3 := card_eq_three.2 ⟨a, b, w, ab, wa.symm, wb.symm, rfl⟩
  have := card_le_card sub
  rw [c3] at this
  refine this.trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le (le_of_eq ?_)))
  unfold outDeg; congr

theorem cover_of {G : SimpleGraph V} {old : Fin 21 → V} (U : NoColouring G) {v : V} (o : Outside old v) (n : NeededRay G v) : Anchor G old v ∨ (∃ u, Mixed G old v u) ∨ InTriangle G old v := by
  obtain ⟨B, hB, hv⟩ := in_base U n
  obtain ⟨p, q, T⟩ := three_of hB hv
  by_cases op : Outside old p <;> by_cases oq : Outside old q
  · exact Or.inr (Or.inr ⟨o, p, q, op, oq, T.pq, T.pr, T.qr⟩)
  · obtain ⟨i, rfl⟩ := not_outside oq; exact Or.inr (Or.inl ⟨p, o, op, T.pq, i, mem_sup'.2 T.pr, mem_sup'.2 T.qr⟩)
  · obtain ⟨i, rfl⟩ := not_outside op; exact Or.inr (Or.inl ⟨q, o, oq, T.pr, i, mem_sup'.2 T.pq, mem_sup'.2 T.qr.symm⟩)
  · obtain ⟨i, rfl⟩ := not_outside op; obtain ⟨j, rfl⟩ := not_outside oq
    exact Or.inl ⟨o, i, j, mem_sup'.2 T.pq, mem_sup'.2 T.pr, T.qr⟩

/-! ### Section 2: the marked graphs -/

/-- The seven bases in the table of 056bp23 have all contacts. -/
theorem contacts_of {e : Fin 7 → Fin 3 → V} (ex : Exactly x e full) : SevenContacts x e ∧ AsShown x e := by
  have s : AsShown x e := fun i j ij => (ex.contact i j ij _ _).2 ⟨by simp [StrongLinks.full, ij], by simp [StrongLinks.full, Ne.symm ij]⟩
  exact ⟨⟨ex.base, ex.disjoint, fun i j ij => ⟨_, _, s i j ij⟩⟩, s⟩

/-- **All properties of the marked graphs**, for real rays with a complete seven in which every outside ray is needed and at least six bases use outside rays. -/
theorem marked [Fintype V] (hx : RealRays x) {e : Fin 7 → Fin 3 → V} (ex : Exactly x e full) (U : NoColouring (orthGraph x)) (n : ∀ v, Outside (rayOf e) v → NeededRay (orthGraph x) v)
    (six : 6 ≤ (newBases (orthGraph x) (rayOf e)).card) : MarkedGraph (orthGraph x) (rayOf e) := by
  obtain ⟨he, s⟩ := contacts_of ex
  obtain ⟨X, Y, Z, t, C, h⟩ := config_shown hx he s
  have two := fun v (a : Anchor (orthGraph x) (rayOf e) v) => anchor_two h a
  exact {
    square := h.sq
    cover := fun v o => cover_of U o (n v o)
    degree := fun v o => degree_of U (n v o)
    six := by rw [← card_newBases h.sq two]; exact six
    sup_le := fun v o => sup_le h o
    anchor_two := two
    anchor_mixed := fun v a u => anchor_mixed h.sq a (two v a) u
    mixed_triangle := fun u v m w ow uw => mixed_triangle h.sq m ow uw
    mixed_le := mixed_le h.sq
    forced := fun v o k => ⟨o, by
      have a := degree_of (old := rayOf e) U (n v o); have b := mixed_le h.sq (old := rayOf e) v; omega⟩
    threes := three_threes h
    fixed_two := fun v f => fixed_two h f
    fixed_mixed := fun v f => fixed_mixed h f
    isolated := fun v k u f => isolated h k f
    two_anchors := fun v u w o hu hw uw vu vw => two_anchors h o hu hw uw vu vw }

/-! ### The theorem -/

theorem noColouring_of (ks : IsKS x) : NoColouring (orthGraph x) := fun S hS => by
  classical
  obtain ⟨u, v, w, uv, uw, vw, a1, a2, a3, nu, nv, nw⟩ := ks.uncolourable S fun v hv w hw ne z => hS v hv w hw ⟨ne, z⟩
  refine ⟨{u, v, w}, SimpleGraph.is3Clique_iff.2 ⟨u, v, w, ⟨uv, a1⟩, ⟨uw, a2⟩, ⟨vw, a3⟩, rfl⟩, fun z hz => ?_⟩
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> assumption

/-- A ray that is not needed can be left out. -/
theorem leave_out (ks : IsKS x) {v : V} (n : ¬NeededRay (orthGraph x) v) : IsKS fun w : {w // w ≠ v} => x w := by
  classical
  refine ⟨fun w => ks.ne_zero w, fun w w' k r => ks.not_parallel w w' (fun e => k (Subtype.ext e)) r, fun c hc => ?_⟩
  by_contra k
  refine n ⟨Subtype.val '' c, fun ⟨w, _, e⟩ => w.2 e, ?_, fun B hB vB => ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ a
    exact hc u hu w hw (fun e => a.1 (by rw [e])) a.2
  · obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := SimpleGraph.is3Clique_iff.1 hB
    simp only [mem_insert, mem_singleton, not_or] at vB
    by_contra m
    have m' : ∀ w : {w // w ≠ v}, w.1 ∈ ({p, q, r} : Finset V) → w ∉ c := fun w hw wc => m ⟨w, hw, w, wc, rfl⟩
    exact k ⟨⟨p, Ne.symm vB.1⟩, ⟨q, Ne.symm vB.2.1⟩, ⟨r, Ne.symm vB.2.2⟩, fun e => pq.1 (congrArg Subtype.val e), fun e => pr.1 (congrArg Subtype.val e), fun e => qr.1 (congrArg Subtype.val e),
      pq.2, pr.2, qr.2, m' _ (by simp), m' _ (by simp), m' _ (by simp)⟩

/-- **One smallest case**: every outside ray is needed. -/
theorem smallest [Fintype V] (M : MoreBases 5) (N : Enumeration) (ks : IsKS x) (c : Fintype.card V ≤ 31) {e : Fin 7 → Fin 3 → V} (ex : Exactly x e full)
    (n : ∀ v, Outside (rayOf e) v → NeededRay (orthGraph x) v) : False := by
  classical
  have hx : RealRays x := ⟨ks.ne_zero, ks.not_parallel⟩
  have U := noColouring_of ks
  have he := (contacts_of ex).1
  have oldOf : ∀ {v}, ¬Outside (rayOf e) v → ∃ i a, e i a = v := fun k => by obtain ⟨i, hi⟩ := not_outside k; exact ⟨_, _, hi.symm⟩
  have six : 6 ≤ (newBases (orthGraph x) (rayOf e)).card := by
    by_contra k
    obtain ⟨S, h⟩ := M V x e hx he (newBases (orthGraph x) (rayOf e)) (by omega) fun B hB => (mem_filter.1 hB).2.1
    obtain ⟨B, hB, no⟩ := U S h.independent
    obtain ⟨v, hv, vS⟩ := hits_all (fun B hB => by
      by_cases o : ∃ v ∈ B, Outside (rayOf e) v
      · exact Or.inl (mem_filter.2 ⟨mem_univ _, hB, o⟩)
      · push Not at o; exact Or.inr fun v hv => oldOf (o v hv)) h hB
    exact no v hv vS
  obtain ⟨c', D, H, I, T⟩ := N V x e hx ex c (marked hx ex U n six)
  have base := colours_full hx ex (c := c') (S := picked e (fullPal c')) subset_rfl (picked_independent hx ex fits_full c') (N := ∅) (by simp)
  obtain ⟨i, hit⟩ := T.colouring (fun v hv => by
      obtain ⟨j, rfl⟩ := hv; exact ⟨num j (fullPal c' j), (rayOf_num e _ _).symm⟩) base.independent fun i j k => base.triangle _ _ _ _ _ _
  obtain ⟨B, hB, no⟩ := U _ i
  obtain ⟨v, hv, vS⟩ := hit B hB
  exact no v hv vS

theorem noComplete_aux (P : OnePattern) (M : MoreBases 5) (N : Enumeration) (n : ℕ) : n ≤ 31 → ∀ (V : Type) [Fintype V] (x : V → E), Fintype.card V = n → IsKS x → ¬∃ e, SevenContacts x e := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro hn V _ x rfl ks ⟨e, he⟩
    classical
    have hx : RealRays x := ⟨ks.ne_zero, ks.not_parallel⟩
    obtain ⟨σ, τ, s⟩ := P V x e hx he
    have ex := exactly_full hx (he.permute σ τ) s
    have he' := he.permute σ τ
    set e' : Fin 7 → Fin 3 → V := fun i a => e (σ i) (τ i a)
    refine smallest M N ks hn ex fun v o => by_contra fun k => ?_
    have ne : ∀ i a, e' i a ≠ v := fun i a k => o (num i a) (by rw [rayOf_num, k])
    exact ih (Fintype.card {w // w ≠ v}) (Fintype.card_subtype_lt (x := v) (by simp)) ((Fintype.card_subtype_le _).trans hn) _ _ rfl (leave_out ks k)
      ⟨fun i a => ⟨e' i a, ne i a⟩, he'.base, fun i j a b k => he'.disjoint i j a b (congrArg Subtype.val k), he'.contact⟩

/-- **056bp37**: no complete seven in a system without a colouring on at most 31 rays. -/
theorem noCompleteSeven (P : OnePattern) (C : SphereSeven) (N : Enumeration) : NoCompleteSeven := fun V _ x ks c => noComplete_aux P (fiveMore P C) N _ c V x rfl ks

open Classical in
/-- **At most twenty contacts** among any seven different bases. -/
theorem atMostTwenty (h : NoCompleteSeven) : AtMostTwenty := fun V _ x ks c e he => by
  by_contra k
  refine h V x ks c ⟨e, he.base, ?_, ?_⟩
  all_goals
    have all : ∀ i j : Fin 7, i < j → ¬Marked x e i j := by
      have sub : touching x e ⊆ univ.filter fun p : Fin 7 × Fin 7 => p.1 < p.2 := fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.1⟩
      have eq := eq_of_subset_of_card_le sub (by rw [show (univ.filter fun p : Fin 7 × Fin 7 => p.1 < p.2).card = 21 by decide]; omega)
      intro i j ij
      have : (i, j) ∈ touching x e := eq ▸ mem_filter.2 ⟨mem_univ _, ij⟩
      exact (mem_filter.1 this).2.2
  · intro i j a b q
    rcases lt_trichotomy i j with ij | rfl | ij
    · exact absurd (Or.inl ⟨a, b, q⟩) (all i j ij)
    · exact ⟨rfl, he.inj i q⟩
    · exact absurd (Or.inl ⟨b, a, q.symm⟩) (all j i ij)
  · intro i j ij
    have get : ∀ i j : Fin 7, i < j → ∃ a b, ⟪x (e i a), x (e j b)⟫_ℝ = 0 := fun i j ij => by
      by_contra q; push Not at q; exact all i j ij (Or.inr q)
    rcases lt_or_gt_of_ne ij with ij | ij
    · exact get i j ij
    · obtain ⟨a, b, q⟩ := get j i ij; exact ⟨b, a, by rw [real_inner_comm]; exact q⟩

end CompleteSeven
