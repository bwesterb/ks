import CubicArrows.Union
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Section 3: mutual pairs -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts SeparatedTargets Classical

namespace CubicArrows

variable {V : Type} {x : V → E} {F P : Finset (Finset V)} {S c : Set V} {A B C D R : Finset V} {a b u v w y z : V}

theorem _root_.SeparatedTargets.Source.slot (s : Source x F A a v) : PrivateSlot F A a := ⟨s.mem, s.only⟩

/-- **Two linked bases have no common ray.** -/
theorem linked_disjoint (h : Listed x F) (s : Source x F A a b) (s' : Source x F B b a) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  have wa : a ≠ w := fun e => s'.out (e ▸ h2)
  have wb : b ≠ w := fun e => s.out (e ▸ h1)
  exact s'.out (in_base h s'.base s'.mem h2 wb s'.adj (mates_adj h s.base s.mem h1 wa).symm)

/-- **At most one link between two bases.** -/
theorem link_unique (h : Listed x F) {a' b' : V} (s : Source x F A a b) (s' : Source x F B b a) (t : Source x F A a' b') (t' : Source x F B b' a') :
    a = a' ∧ b = b' := by
  by_cases e : a = a'
  · subst e; exact ⟨rfl, s.target_unique t⟩
  · have hb : b ≠ b' := by rintro rfl; exact e (s'.target_unique t')
    exact (SevenApart.noSquare h.rays a b b' a' (fun k => t.out (k ▸ s.mem)) (fun k => t'.out (k ▸ s'.mem)) s.adj (mates_adj h s'.base s'.mem t'.mem hb)
      t'.adj (mates_adj h s.base t.mem s.mem (Ne.symm e))).elim

/-- **Two bases with arrows into private slots of each other: the arrows are a mutual pair.** -/
theorem two_cycle (h : Listed x F) (hs : SourceCritical x F) (s : Source x F A a v) (hv : PrivateSlot F B v) (s' : Source x F B b w)
    (hw : PrivateSlot F A w) : v = b ∧ w = a := by
  have hAB : A ≠ B := fun e => s.out (e ▸ hv.1)
  by_contra hno
  have hn : ¬(orthGraph x).Adj a b := fun k => by
    have h1 : b = v := (s.near b k).resolve_left fun m => hAB (s'.only A s.base m)
    have h2 : a = w := (s'.near a k.symm).resolve_left fun m => hAB.symm (s.only B s'.base m)
    exact hno ⟨h1.symm, h2.symm⟩
  obtain ⟨c, hc⟩ := rest_colours (P := {A, B}) hs (by simp) s
  obtain ⟨c', hc'⟩ := restore_all (P := {A, B}) (fun t => if t = A then a else b) (by
    intro t ht
    rcases Finset.mem_insert.1 ht with rfl | ht
    · rw [ite_eq_left rfl]
      refine ⟨s.mem, s.only, fun z k => (s.near z k).imp id ?_⟩
      rintro rfl t ht hz; rw [hv.2 t ht hz]; simp
    · rw [Finset.mem_singleton.1 ht, ite_eq_right hAB.symm]
      refine ⟨s'.mem, s'.only, fun z k => (s'.near z k).imp id ?_⟩
      rintro rfl t ht hz; rw [hw.2 t ht hz]; simp) (by
    have irr := (orthGraph x).loopless.irrefl
    intro t _ r _
    split_ifs
    exacts [irr _, hn, fun k => hn k.symm, irr _]) hc
  exact h.none c' hc'

/-- **No directed cycle of three or more bases** in which every arrow goes to a private slot of the next base. -/
theorem no_directed_cycle (h : Listed x F) (hs : SourceCritical x F) {m : ℕ} (A : Fin (m + 3) → Finset V) (hA : Function.Injective A)
    (σ τ : Fin (m + 3) → V) (hσ : ∀ i, Source x F (A i) (σ i) (τ i)) (hτ : ∀ i, PrivateSlot F (A (i + 1)) (τ i)) : False := by
  have next : ∀ i j, (orthGraph x).Adj (σ i) (σ j) → j = i + 1 := by
    intro i j k
    rcases (hσ i).near _ k with m | e
    · have := hA ((hσ j).only _ (hσ i).base m)
      subst this; exact ((orthGraph x).loopless.irrefl _ k).elim
    · exact (hA ((hσ j).only _ (hσ (i + 1)).base (e ▸ (hτ i).1))).symm
  let f : Finset V → V := Function.extend A σ fun _ => σ 0
  have hf : ∀ i, f (A i) = σ i := fun i => hA.extend_apply _ _ i
  let P := Finset.univ.image A
  have hP : ∀ i, A i ∈ P := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨c, hc⟩ := rest_colours (P := P) hs (hP 0) (hσ 0)
  obtain ⟨c', hc'⟩ := restore_all (P := P) f (by
    intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    rw [hf]
    refine ⟨(hσ i).mem, (hσ i).only, fun z k => ((hσ i).near z k).imp id ?_⟩
    rintro rfl t ht hz; rw [(hτ i).2 t ht hz]; exact hP _) (by
    intro t ht r hr k
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hr
    rw [hf, hf] at k
    have h1 := next i j k
    have h2 := next j i k.symm
    have h3 : (1 : Fin (m + 3)) + 1 = 0 := by
      have : i + (1 + 1) = i + 0 := by rw [← add_assoc, ← h1, ← h2, add_zero]
      exact add_left_cancel this
    have := congrArg Fin.val h3
    simp only [Fin.val_add, Fin.val_one, Fin.val_zero] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega) hc
  exact h.none c' hc'

/-- **The links form a forest.** -/
theorem mutual_forest (h : Listed x F) (hs : SourceCritical x F) : (mutualGraph x F).IsAcyclic := by
  intro A₀ p hp
  obtain ⟨m, hm⟩ : ∃ m, p.length = m + 3 := ⟨p.length - 3, by have := hp.three_le_length; omega⟩
  have hinj := hp.getVert_injOn'
  have hadj : ∀ i : Fin (m + 3), (mutualGraph x F).Adj (p.getVert i) (p.getVert (i + 1 : Fin (m + 3)).val) := by
    intro i
    have k := p.adj_getVert_succ (i := i) (by omega)
    by_cases hi : (i : ℕ) + 1 = m + 3
    · have e : ((i + 1 : Fin (m + 3)) : ℕ) = 0 := by rw [Fin.val_add, Fin.val_one, hi, Nat.mod_self]
      rw [e, SimpleGraph.Walk.getVert_zero]
      have e2 : p.getVert (m + 3) = A₀ := by rw [← hm]; exact p.getVert_length
      rwa [hi, e2] at k
    · have e : ((i + 1 : Fin (m + 3)) : ℕ) = i + 1 := by rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (by omega)]
      rwa [e]
  choose σ τ h1 h2 using hadj
  refine no_directed_cycle h hs (fun i : Fin (m + 3) => p.getVert i) (fun i j e => Fin.ext (hinj ?_ ?_ e)) σ τ h1 fun i => (h2 i).slot
  all_goals simp only [Set.mem_ofPred_eq]; omega

/-! ### All of a tree can be deleted -/

/-- **One base above a set of marked bases.**  Mark bases backwards from the rays of `R` other than `u`.  If these and `R` are deleted, `u` is 0
in every colouring. -/
theorem root_never (h : Listed x F) (hR : R ∈ F) (hu : u ∈ R) (hP : Discharged (orthGraph x) F (↑R \ {u}) P)
    (hc : Colours (orthGraph x) (F \ insert R P) c) : u ∉ c := by
  intro huc
  obtain ⟨y, hy, hyc⟩ := hP.one_of h.none (c := c) ⟨hc.indep, fun t ht => by
    by_cases e : t = R
    · exact ⟨u, e ▸ hu, huc⟩
    · rw [Finset.mem_sdiff] at ht
      exact hc.meets t (by simp [ht.1, ht.2, e])⟩
  exact hc.indep u huc y hyc (mates_adj h hR hu hy.1 fun e => hy.2 e.symm)

/-- **At most `T - 10` bases can be marked backwards from two rays of a base**; the third ray is then in at most `T - 10 - |P|` other bases. -/
theorem root_card (h : Listed x F) (hR : R ∈ F) (hu : u ∈ R) (hRP : R ∉ P) (hP : Discharged (orthGraph x) F (↑R \ {u}) P) :
    P.card + 10 + mult (F \ insert R P) u ≤ F.card := by
  have := never_rest h (Finset.insert_subset hR hP.sub) fun c hc => root_never h hR hu hP hc
  rw [Finset.card_insert_of_notMem hRP] at this; omega

variable {D : Finset (Finset V)}

/-- In a tree one can always go on. -/
theorem MutualTree.boundary (hD : MutualTree x F D) {Q : Finset (Finset V)} (hQ : Q ⊆ D) (hne : Q.Nonempty) (hQD : Q ≠ D) :
    ∃ B ∈ Q, ∃ A ∈ D, A ∉ Q ∧ (mutualGraph x F).Adj B A := by
  obtain ⟨B, hB⟩ := hne
  obtain ⟨A, hA, hAQ⟩ := Finset.exists_of_ssubset (hQ.ssubset_of_ne hQD)
  obtain ⟨p⟩ := hD.conn.preconnected ⟨B, hQ hB⟩ ⟨A, hA⟩
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart {z | z.1 ∈ Q} hB hAQ
  exact ⟨_, h1, _, d.snd.2, h2, d.adj⟩

/-- **After deleting the bases of the tree every ray of `U` is 0 in every colouring.**  Any number of bases; "critical" is not used. -/
theorem free_never (h : Listed x F) (hD : MutualTree x F D) (hu : u ∈ free x F D) (hc : Colours (orthGraph x) (F \ D) c) : u ∉ c := by
  obtain ⟨⟨R, hR, huR⟩, hend⟩ := hu
  have key : Discharged (orthGraph x) F (↑R \ {u}) (D.erase R) := by
    refine discharged_of_peel fun Q hQ => ?_
    have hRQ : R ∉ Q := fun k => (Finset.mem_erase.1 (hQ.subset k)).1 rfl
    obtain ⟨B, hB, A, hA, hAQ, b, a, s', s⟩ := hD.boundary (Q := insert R Q)
      (Finset.insert_subset hR fun t ht => Finset.mem_of_mem_erase (hQ.subset ht)) (by simp) (by
        rintro rfl; rw [Finset.erase_insert hRQ] at hQ; exact (lt_irrefl _ hQ).elim)
    rw [Finset.mem_insert, not_or] at hAQ
    refine ⟨A, Finset.mem_erase.2 ⟨hAQ.1, hA⟩, hAQ.2, s.base, a, s.mem, s.only, fun k => hAQ.1 (s.only R (hD.sub hR) k.1).symm, fun w hw => ?_⟩
    rcases s.near w hw with m | rfl
    · exact Or.inl m
    · right
      rcases Finset.mem_insert.1 hB with rfl | hB
      · exact Or.inl ⟨s'.mem, fun e => hend ⟨_, hR, A, hA, a, Set.mem_singleton_iff.1 e ▸ s', Set.mem_singleton_iff.1 e ▸ s⟩⟩
      · exact Or.inr fun t ht hwt => s'.only t ht hwt ▸ hB
  exact root_never h (hD.sub hR) huR key (by rwa [Finset.insert_erase hR])

/-- **`T - d ≥ 9 + r'(u)` for every `u` in `U`.** -/
theorem free_mult (h : Listed x F) (hD : MutualTree x F D) (hu : u ∈ free x F D) : D.card + 9 + mult (F \ D) u ≤ F.card :=
  never_rest h hD.sub fun _ hc => free_never h hD hu hc

/-- A base of `D` contains an endpoint, and an endpoint in it is a source of that base. -/
theorem endpoint_source (hA : A ∈ F) (ha : a ∈ A) (he : Endpoint x F D a) : ∃ B ∈ D, ∃ b, Source x F A a b ∧ Source x F B b a := by
  obtain ⟨A', -, B, hB, b, s, s'⟩ := he
  obtain rfl := s.only A hA ha
  exact ⟨B, hB, b, s, s'⟩

theorem MutualTree.has_endpoint (hD : MutualTree x F D) (hA : A ∈ D) : ∃ a ∈ A, Endpoint x F D a := by
  obtain ⟨B, hB, C, hC, -, b, d, s, s'⟩ := hD.boundary (Q := {A}) (by simpa using hA) (by simp) (by
    rintro rfl; have := hD.two; simp at this)
  obtain rfl := Finset.mem_singleton.1 hB
  exact ⟨b, s.mem, B, hA, C, hC, d, s, s'⟩

/-- A base of the tree that is linked to only one other base of it has exactly one endpoint `e`; the other two rays are in `U`. -/
theorem leaf_of (h : Listed x F) (hD : MutualTree x F D) (hA : A ∈ D)
    (uniq : ∀ B ∈ D, ∀ C ∈ D, (mutualGraph x F).Adj A B → (mutualGraph x F).Adj A C → B = C) :
    ∃ e u v, Is3 A e u v ∧ Endpoint x F D e ∧ u ∈ free x F D ∧ v ∈ free x F D := by
  have hAF : A ∈ F := hD.sub hA
  obtain ⟨e, he, hE⟩ := hD.has_endpoint hA
  obtain ⟨u, v, h1, h2, h3, hm⟩ := triple_at (h.base A hAF) he
  have hfree : ∀ w ∈ A, e ≠ w → w ∈ free x F D := fun w hw hne => ⟨⟨A, hA, hw⟩, fun k => by
    obtain ⟨B, hB, b, s, s'⟩ := endpoint_source hAF he hE
    obtain ⟨C, hC, d, t, t'⟩ := endpoint_source hAF hw k
    obtain rfl := uniq B hB C hC ⟨_, _, s, s'⟩ ⟨_, _, t, t'⟩
    exact hne (link_unique h s s' t t').1⟩
  exact ⟨e, u, v, ⟨h1, h2, h3, hm⟩, hE, hfree u ((hm u).2 (by simp)) h1, hfree v ((hm v).2 (by simp)) h2⟩

/-- **A leaf exists**: a base of the tree with exactly one endpoint `e`; the other two rays are in `U`. -/
theorem exists_leaf (h : Listed x F) (hs : SourceCritical x F) (hD : MutualTree x F D) : ∃ A ∈ D, ∃ e u v, Is3 A e u v ∧ Endpoint x F D e ∧
    u ∈ free x F D ∧ v ∈ free x F D := by
  have hT : ((mutualGraph x F).induce (D : Set (Finset V))).IsTree := ⟨hD.conn, (mutual_forest h hs).induce _⟩
  have : Nontrivial ↥(D : Set (Finset V)) := by
    obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.1 (show 1 < D.card from hD.two)
    exact ⟨⟨A, hA⟩, ⟨B, hB⟩, fun e => hAB (congrArg Subtype.val e)⟩
  obtain ⟨⟨A, hA⟩, hdeg⟩ := hT.exists_vert_degree_one_of_nontrivial
  refine ⟨A, hA, leaf_of h hD hA fun B hB C hC h1 h2 => ?_⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one] at hdeg
  obtain ⟨Z, hZ⟩ := hdeg
  have k1 : (⟨B, hB⟩ : ↥(D : Set (Finset V))) ∈ ({Z} : Finset _) := by rw [← hZ, SimpleGraph.mem_neighborFinset]; exact h1
  have k2 : (⟨C, hC⟩ : ↥(D : Set (Finset V))) ∈ ({Z} : Finset _) := by rw [← hZ, SimpleGraph.mem_neighborFinset]; exact h2
  exact congrArg Subtype.val ((Finset.mem_singleton.1 k1).trans (Finset.mem_singleton.1 k2).symm)

/-- **A tree has at most `T - 9` bases.** -/
theorem tree_card (h : Listed x F) (hs : SourceCritical x F) (hD : MutualTree x F D) : D.card + 9 ≤ F.card := by
  obtain ⟨A, -, e, u, v, -, -, hu, -⟩ := exists_leaf h hs hD
  have := free_mult h hD hu; omega

/-- **There are exactly `2(d - 1)` endpoints.** -/
theorem card_endpoints (h : Listed x F) (hs : SourceCritical x F) (hD : MutualTree x F D) : {u | Endpoint x F D u}.ncard + 2 = 2 * D.card := by
  set H := (mutualGraph x F).induce (D : Set (Finset V)) with hH
  have hT : H.IsTree := ⟨hD.conn, (mutual_forest h hs).induce _⟩
  have hd : ∀ d : H.Dart, ∃ a b, Source x F d.fst.1 a b ∧ Source x F d.snd.1 b a := fun d => d.adj
  choose f g h1 h2 using hd
  have hinj : Function.Injective f := by
    intro d d' e
    have e1 : d.fst = d'.fst := Subtype.ext ((h1 d).base_unique (e ▸ h1 d'))
    have e2 : g d = g d' := (h1 d).target_unique (e ▸ h1 d')
    have e3 : d.snd = d'.snd := Subtype.ext ((h2 d).base_unique (e2 ▸ h2 d'))
    exact SimpleGraph.Dart.ext _ _ (Prod.ext e1 e3)
  have hr : {u | Endpoint x F D u} = Set.range f := by
    ext u
    constructor
    · rintro ⟨A, hA, B, hB, v, s, s'⟩
      let d : H.Dart := ⟨(⟨A, hA⟩, ⟨B, hB⟩), ⟨u, v, s, s'⟩⟩
      exact ⟨d, (link_unique h (h1 d) (h2 d) s s').1⟩
    · rintro ⟨d, rfl⟩; exact ⟨_, d.fst.2, _, d.snd.2, _, h1 d, h2 d⟩
  have e1 := hT.card_edgeFinset
  have e2 := H.dart_card_eq_twice_card_edges
  rw [hr, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card, e2]
  have e3 : Fintype.card ↥(D : Set (Finset V)) = D.card := by simp
  omega

end CubicArrows
