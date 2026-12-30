import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# Paths and cycles with a choice of parity (section 3 of 045c), for a graph

`K` has degrees at most two and is two-coloured by `c`; every vertex with `mk` has degree at most one.  A *selection* takes exactly
one end of each edge of `K` and all vertices with `mk`.  `X` is any second graph.  If every selection contains an edge of `X`, then
the numbers `val` sum to at least 2.

Instead of paths the proof uses only: in a component of `K` the numbers `2 - degree` sum to at most 2 (`deficiency`).  Hall's
theorem is applied directly; no smallest subcollection is needed.
-/

open Classical

namespace SharedOnce

section
variable {V : Type} [Fintype V]

/-- Twice the charge. -/
noncomputable def val (K X : SimpleGraph V) (mk : V → Prop) (v : V) : ℕ :=
  if ¬mk v ∧ K.degree v ≤ 1 then X.degree v - 1
  else X.degree v + if mk v ∧ ∃ w, K.Adj v w ∧ (mk w ∨ K.degree w = 2) then 1 else 0

variable {K X : SimpleGraph V} {mk : V → Prop}

/-- A connected component of a graph with degrees at most two has at most two missing edge ends. -/
lemma deficiency (d2 : ∀ v, K.degree v ≤ 2) (i : K.ConnectedComponent) :
    ∑ v with K.connectedComponentMk v = i, (2 - K.degree v) ≤ 2 := by
  have h := i.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  have s := i.toSimpleGraph.sum_degrees_eq_twice_card_edges
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at h
  have le : ∀ v : i, i.toSimpleGraph.degree v ≤ K.degree v.1 := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Subtype.val (fun w hw => ?_) Subtype.val_injective.injOn
    have := (SimpleGraph.mem_neighborFinset _ _ _).1 (Finset.mem_coe.1 hw)
    exact Finset.mem_coe.2 ((SimpleGraph.mem_neighborFinset _ _ _).2 this)
  have e : ∑ v with K.connectedComponentMk v = i, (2 - K.degree v) = ∑ v : i, (2 - K.degree v.1) :=
    (Finset.sum_subtype _ (fun v => by rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ v)) _)
  have t : ∑ v : i, (2 - K.degree v.1) + ∑ v : i, i.toSimpleGraph.degree v ≤ ∑ _v : i, 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => by have := le v; have := d2 v.1; omega
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ] at t
  omega

/-- Two different vertices of a component that miss an edge end: they miss one each, and no other vertex misses one. -/
lemma two_missing (d2 : ∀ v, K.degree v ≤ 2) {u v : V} (uv : u ≠ v) (e : K.connectedComponentMk u = K.connectedComponentMk v)
    (hu : K.degree u ≤ 1) (hv : K.degree v ≤ 1) : K.degree u = 1 ∧ K.degree v = 1 ∧
      ∀ w, K.connectedComponentMk w = K.connectedComponentMk v → w ≠ u → w ≠ v → K.degree w = 2 := by
  have h := deficiency d2 (K.connectedComponentMk v)
  have sub : ∀ S : Finset V, (∀ w ∈ S, K.connectedComponentMk w = K.connectedComponentMk v) → ∑ w ∈ S, (2 - K.degree w) ≤ 2 :=
    fun S hS => (Finset.sum_le_sum_of_subset fun w hw => Finset.mem_filter.2 ⟨Finset.mem_univ _, hS w hw⟩).trans h
  have h2 := sub {u, v} (by
    intro w hw; rcases Finset.mem_insert.1 hw with rfl | hw
    · exact e
    · rw [Finset.mem_singleton.1 hw])
  rw [Finset.sum_pair uv] at h2
  refine ⟨by omega, by omega, fun w hw wu wv => ?_⟩
  have h3 := sub {w, u, v} (by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [hw, e, rfl])
  rw [Finset.sum_insert (by simp [wu, wv]), Finset.sum_pair uv] at h3
  have := d2 w; omega

/-- A marked vertex with another vertex in its component that misses an edge end, which is marked or has the same colour. -/
lemma bonus (d2 : ∀ v, K.degree v ≤ 2) (d1 : ∀ v, mk v → K.degree v ≤ 1) {c : V → Bool} (hc : ∀ u v, K.Adj u v → c u ≠ c v)
    {u v : V} (uv : u ≠ v) (e : K.connectedComponentMk u = K.connectedComponentMk v) (hu : mk u) (hv : K.degree v ≤ 1)
    (h : mk v ∨ c u = c v) : X.degree u + 1 ≤ val K X mk u := by
  obtain ⟨a, -, b⟩ := two_missing d2 uv e (d1 u hu) hv
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (show 0 < (K.neighborFinset u).card by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega)
  rw [SimpleGraph.mem_neighborFinset] at hw
  have good : mk w ∨ K.degree w = 2 := by
    by_cases wv : w = v
    · subst wv; exact Or.inl (h.resolve_right (hc _ _ hw))
    · exact Or.inr (b w ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hw).symm.trans e) hw.ne' wv)
  unfold val
  rw [ite_eq_right (by simp [hu]), ite_eq_left ⟨hu, w, hw, good⟩]

theorem paths (d2 : ∀ v, K.degree v ≤ 2) (d1 : ∀ v, mk v → K.degree v ≤ 1) {c : V → Bool} (hc : ∀ u v, K.Adj u v → c u ≠ c v)
    (no : ∀ S : Set V, (∀ v, mk v → v ∈ S) → (∀ u v, K.Adj u v → (u ∈ S ↔ v ∉ S)) → ∃ u ∈ S, ∃ v ∈ S, X.Adj u v) :
    2 ≤ ∑ v, val K X mk v := by
  let κ := K.connectedComponentMk
  -- marked vertices of both colours in one component
  by_cases clash : ∃ u v, mk u ∧ mk v ∧ κ u = κ v ∧ c u ≠ c v
  · obtain ⟨u, v, hu, hv, e, n⟩ := clash
    have uv : u ≠ v := fun h => n (by rw [h])
    have a := bonus (X := X) d2 d1 hc uv e hu (d1 v hv) (Or.inl hv)
    have b := bonus (X := X) d2 d1 hc uv.symm e.symm hv (d1 u hu) (Or.inl hu)
    have := Finset.sum_le_sum_of_subset (f := val K X mk) (Finset.subset_univ {u, v})
    rw [Finset.sum_pair uv] at this
    omega
  push Not at clash
  -- the free components have two options
  let Free : K.ConnectedComponent → Prop := fun i => ∀ v, mk v → κ v ≠ i
  have opt : ∀ i, ∃ b : Bool, ∀ v, mk v → κ v = i → c v = b := by
    intro i
    by_cases h : ∃ v, mk v ∧ κ v = i
    · obtain ⟨v, hv, e⟩ := h
      exact ⟨c v, fun w hw e' => clash w v hw hv (e'.trans e.symm)⟩
    · exact ⟨true, fun v hv e => absurd ⟨v, hv, e⟩ h⟩
  choose b hb using opt
  let Ok : V → Prop := fun v => Free (κ v) ∨ c v = b (κ v)
  let ord := Fintype.equivFin V
  let ε := {d : V × V // X.Adj d.1 d.2 ∧ ord d.1 < ord d.2 ∧ Ok d.1 ∧ Ok d.2 ∧ (κ d.1 = κ d.2 → c d.1 = c d.2)}
  let nb : ε → Finset K.ConnectedComponent := fun e => {i | Free i ∧ (i = κ e.1.1 ∨ i = κ e.1.2)}
  -- Hall's condition fails
  have fail : ¬∀ F : Finset ε, F.card ≤ (F.biUnion nb).card := by
    intro H
    obtain ⟨g, gi, hg⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective nb).1 H
    have hg' : ∀ e, Free (g e) ∧ (g e = κ e.1.1 ∨ g e = κ e.1.2) := fun e => (Finset.mem_filter.1 (hg e)).2
    have ch : ∀ i, ∃ s : Bool, (¬Free i → s = b i) ∧ ∀ e, g e = i → (κ e.1.1 = i → s ≠ c e.1.1) ∧ (κ e.1.2 = i → s ≠ c e.1.2) := by
      intro i
      by_cases h : ∃ e, g e = i
      · obtain ⟨e, rfl⟩ := h
        obtain ⟨f, h⟩ := hg' e
        have key : ∃ z, (κ e.1.1 = g e → c e.1.1 = z) ∧ (κ e.1.2 = g e → c e.1.2 = z) := by
          rcases h with h | h
          · exact ⟨c e.1.1, fun _ => rfl, fun h' => (e.2.2.2.2.2 (h.symm.trans h'.symm)).symm⟩
          · exact ⟨c e.1.2, fun h' => e.2.2.2.2.2 (h'.trans h), fun _ => rfl⟩
        obtain ⟨z, z1, z2⟩ := key
        refine ⟨!z, fun h' => absurd f h', fun e' h' => ?_⟩
        rw [gi h']
        exact ⟨fun h => by rw [z1 h]; simp, fun h => by rw [z2 h]; simp⟩
      · exact ⟨b i, fun _ => rfl, fun e he => absurd ⟨e, he⟩ h⟩
    choose s s1 s2 using ch
    obtain ⟨u, hu, v, hv, uv⟩ := no {v | c v = s (κ v)} (fun v hv => by
        show c v = s (κ v)
        rw [s1 _ fun h => h v hv rfl]; exact hb _ v hv rfl)
      (fun u v h => by
        have e : κ u = κ v := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h
        have := hc u v h
        simp only [Set.mem_ofPred_eq, e]
        revert this; generalize c u = p; generalize c v = q; generalize s (κ v) = r
        revert p q r; decide)
    have hu : c u = s (κ u) := hu
    have hv : c v = s (κ v) := hv
    have ok : ∀ w, c w = s (κ w) → Ok w := fun w h => by
      by_cases f : Free (κ w)
      · exact Or.inl f
      · exact Or.inr (h.trans (s1 _ f))
    have main : ∀ u v, c u = s (κ u) → c v = s (κ v) → X.Adj u v → ord u < ord v → False := by
      intro u v hu hv uv l
      let e : ε := ⟨(u, v), uv, l, ok u hu, ok v hv, fun h => by show c u = c v; rw [hu, hv]; exact congrArg s h⟩
      rcases (hg' e).2 with h | h
      · exact (s2 _ e rfl).1 h.symm (by rw [h]; exact hu.symm)
      · exact (s2 _ e rfl).2 h.symm (by rw [h]; exact hv.symm)
    rcases lt_trichotomy (ord u) (ord v) with l | l | l
    · exact main u v hu hv uv l
    · exact uv.ne (ord.injective l)
    · exact main v u hv hu uv.symm l
  push Not at fail
  obtain ⟨F, hF⟩ := fail
  set J := F.biUnion nb with hJ
  -- incidences of `F`
  let r : V → ℕ := fun v => (F.filter fun e => e.1.1 = v).card + (F.filter fun e => e.1.2 = v).card
  have sr : ∑ v, r v = 2 * F.card := by
    simp only [r, Finset.sum_add_distrib]
    rw [← Finset.card_eq_sum_card_fiberwise (s := F) (f := fun e : ε => e.1.1) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)),
      ← Finset.card_eq_sum_card_fiberwise (s := F) (f := fun e : ε => e.1.2) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    ring
  have rX : ∀ v, r v ≤ X.degree v := by
    intro v
    simp only [r]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_image_of_injOn (s := F.filter fun e => e.1.1 = v) (f := fun e : ε => e.1.2),
      ← Finset.card_image_of_injOn (s := F.filter fun e => e.1.2 = v) (f := fun e : ε => e.1.1), ← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun w hw => (SimpleGraph.mem_neighborFinset _ _ _).2 ?_
      rcases Finset.mem_union.1 hw with h | h
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 h
        rw [← (Finset.mem_filter.1 he).2]; exact e.2.1
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 h
        rw [← (Finset.mem_filter.1 he).2]; exact e.2.1.symm
    · rw [Finset.disjoint_left]
      intro w h1 h2
      obtain ⟨e, he, a⟩ := Finset.mem_image.1 h1
      obtain ⟨e', he', a'⟩ := Finset.mem_image.1 h2
      have l := e.2.2.1; have l' := e'.2.2.1
      rw [(Finset.mem_filter.1 he).2] at l; rw [(Finset.mem_filter.1 he').2] at l'
      have a : e.1.2 = w := a
      have a' : e'.1.1 = w := a'
      rw [a] at l; rw [a'] at l'
      exact lt_asymm l l'
    · intro e he e' he' a
      exact Subtype.ext (Prod.ext a ((Finset.mem_filter.1 he).2.trans (Finset.mem_filter.1 he').2.symm))
    · intro e he e' he' a
      exact Subtype.ext (Prod.ext ((Finset.mem_filter.1 he).2.trans (Finset.mem_filter.1 he').2.symm) a)
  have rpos : ∀ v, r v ≠ 0 → ∃ e ∈ F, e.1.1 = v ∨ e.1.2 = v := by
    intro v h
    simp only [r] at h
    by_cases h1 : (F.filter fun e => e.1.1 = v).card = 0
    · obtain ⟨e, he⟩ := Finset.card_pos.1 (show 0 < (F.filter fun e => e.1.2 = v).card by omega)
      exact ⟨e, (Finset.mem_filter.1 he).1, Or.inr (Finset.mem_filter.1 he).2⟩
    · obtain ⟨e, he⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h1)
      exact ⟨e, (Finset.mem_filter.1 he).1, Or.inl (Finset.mem_filter.1 he).2⟩
  -- a vertex alone
  have single : ∀ v, r v ≤ val K X mk v + if ¬mk v ∧ K.degree v ≤ 1 then 1 else 0 := by
    intro v
    have := rX v
    unfold val
    split_ifs <;> omega
  -- a component
  have comp : ∀ i, ∑ v with κ v = i, r v ≤ ∑ v with κ v = i, val K X mk v + if i ∈ J then 2 else 0 := by
    intro i
    by_cases hi : i ∈ J
    · rw [ite_eq_left hi]
      refine (Finset.sum_le_sum fun v _ => single v).trans ?_
      rw [Finset.sum_add_distrib]
      refine Nat.add_le_add_left ((Finset.sum_le_sum fun v _ => ?_).trans (deficiency d2 i)) _
      split_ifs with h
      · have := h.2; omega
      · exact Nat.zero_le _
    rw [ite_eq_right hi, add_zero]
    by_cases z : ∀ v, κ v = i → r v = 0
    · rw [Finset.sum_eq_zero fun v hv => z v (Finset.mem_filter.1 hv).2]; exact Nat.zero_le _
    push Not at z
    obtain ⟨v, hv, h⟩ := z
    have nf : ¬Free i := fun f => by
      obtain ⟨e, he, h⟩ := rpos v h
      refine hi (Finset.mem_biUnion.2 ⟨e, he, Finset.mem_filter.2 ⟨Finset.mem_univ _, f, ?_⟩⟩)
      rcases h with h | h
      · exact Or.inl (by rw [h, hv])
      · exact Or.inr (by rw [h, hv])
    have nf' := nf
    simp only [Free] at nf'
    push Not at nf'
    obtain ⟨a, ha, ai⟩ := nf'
    -- outside the option nothing is counted
    have out : ∀ y, κ y = i → c y ≠ b i → r y = 0 := by
      intro y hy n
      by_contra h
      obtain ⟨e, -, h⟩ := rpos y h
      have : Ok y := by
        rcases h with h | h
        · rw [← h]; exact e.2.2.2.1
        · rw [← h]; exact e.2.2.2.2.1
      rcases this with f | f
      · exact nf (hy ▸ f)
      · exact n (by rw [f, hy])
    by_cases ex : ∃ y, κ y = i ∧ ¬mk y ∧ K.degree y ≤ 1 ∧ c y = b i
    · obtain ⟨y, yi, my, dy, cy⟩ := ex
      have ay : a ≠ y := fun h => my (h ▸ ha)
      have e : κ a = κ y := ai.trans yi.symm
      have bo := bonus (X := X) d2 d1 hc ay e ha dy (Or.inr ((hb i a ha ai).trans cy.symm))
      have others := (two_missing d2 ay e (d1 a ha) dy).2.2
      have rest : ∀ w ∈ (Finset.univ.filter fun v => κ v = i) \ {a, y}, r w ≤ val K X mk w := by
        intro w hw
        obtain ⟨hw, n⟩ := Finset.mem_sdiff.1 hw
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at n
        have := others w ((Finset.mem_filter.1 hw).2.trans yi.symm) n.1 n.2
        have s := single w
        rw [ite_eq_right (by omega)] at s; exact s
      have sub : ({a, y} : Finset V) ⊆ Finset.univ.filter fun v => κ v = i := by
        intro w hw
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ai⟩
        · rw [Finset.mem_singleton.1 hw]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, yi⟩
      rw [← Finset.sum_sdiff sub, ← Finset.sum_sdiff sub (f := val K X mk), Finset.sum_pair ay, Finset.sum_pair ay]
      refine Nat.add_le_add (Finset.sum_le_sum rest) ?_
      have := rX a
      have s := single y
      rw [ite_eq_left ⟨my, dy⟩] at s
      omega
    · refine Finset.sum_le_sum fun w hw => ?_
      have wi := (Finset.mem_filter.1 hw).2
      by_cases cw : c w = b i
      · have s := single w
        rw [ite_eq_right fun h => ex ⟨w, wi, h.1, h.2, cw⟩] at s; exact s
      · rw [out w wi cw]; exact Nat.zero_le _
  have tot : ∑ i, ∑ v with κ v = i, r v ≤ ∑ i, (∑ v with κ v = i, val K X mk v + if i ∈ J then 2 else 0) :=
    Finset.sum_le_sum fun i _ => comp i
  rw [Finset.sum_add_distrib, Finset.sum_fiberwise (s := Finset.univ) (g := κ) (f := r),
    Finset.sum_fiberwise (s := Finset.univ) (g := κ) (f := val K X mk), sr, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
    Finset.filter_mem_eq_inter, Finset.univ_inter] at tot
  omega

end

end SharedOnce
