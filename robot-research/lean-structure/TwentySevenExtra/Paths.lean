import SharedOnce.Paths

/-!
# Paths with a choice of parity: marks that need not be paid

The theorem `SharedOnce.paths` (section 3 of 045c) with fewer charges: a marked end of a path does not pay for its mark if the other end of the path is marked and in the same
parity class, or not marked and in the other class (056t, section 2, "chain saving").  The proof is that of `SharedOnce.paths`; only `bonus` is new.
-/

open Classical SharedOnce

namespace TwentySevenExtra

variable {V : Type} [Fintype V]

/-- Twice the charge; the marks at `hm` are free. -/
noncomputable def val' (K X : SimpleGraph V) (mk hm : V → Prop) (v : V) : ℕ := if hm v then X.degree v else val K X mk v

variable {K X : SimpleGraph V} {mk hm : V → Prop}

lemma bonus_spared (d2 : ∀ v, K.degree v ≤ 2) (d1 : ∀ v, mk v → K.degree v ≤ 1) {c : V → Bool} (hc : ∀ u v, K.Adj u v → c u ≠ c v)
    (hh : ∀ v, hm v → mk v ∧ ∃ y, y ≠ v ∧ K.connectedComponentMk y = K.connectedComponentMk v ∧ K.degree y ≤ 1 ∧ ((mk y ∧ c y = c v) ∨ (¬mk y ∧ c y ≠ c v)))
    {u v : V} (uv : u ≠ v) (e : K.connectedComponentMk u = K.connectedComponentMk v) (hu : mk u) (hv : K.degree v ≤ 1)
    (h : (mk v ∧ c u ≠ c v) ∨ (¬mk v ∧ c u = c v)) : X.degree u + 1 ≤ val' K X mk hm u := by
  have n : ¬hm u := fun g => by
    obtain ⟨-, y, yu, e', dy, h'⟩ := hh u g
    by_cases yv : y = v
    · subst yv
      rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h' with ⟨a', b'⟩ | ⟨a', b'⟩
      · exact b b'.symm
      · exact a' a
      · exact a a'
      · exact b' b.symm
    · have := (two_missing d2 uv e (d1 u hu) hv).2.2 y (e'.trans e) yu yv
      omega
  unfold val'; rw [if_neg n]
  exact bonus d2 d1 hc uv e hu hv (h.imp (fun h => h.1) fun h => h.2)

theorem paths_spared (d2 : ∀ v, K.degree v ≤ 2) (d1 : ∀ v, mk v → K.degree v ≤ 1) {c : V → Bool} (hc : ∀ u v, K.Adj u v → c u ≠ c v)
    (hh : ∀ v, hm v → mk v ∧ ∃ y, y ≠ v ∧ K.connectedComponentMk y = K.connectedComponentMk v ∧ K.degree y ≤ 1 ∧ ((mk y ∧ c y = c v) ∨ (¬mk y ∧ c y ≠ c v)))
    (no : ∀ S : Set V, (∀ v, mk v → v ∈ S) → (∀ u v, K.Adj u v → (u ∈ S ↔ v ∉ S)) → ∃ u ∈ S, ∃ v ∈ S, X.Adj u v) :
    2 ≤ ∑ v, val' K X mk hm v := by
  let κ := K.connectedComponentMk
  -- marked vertices of both colours in one component
  by_cases clash : ∃ u v, mk u ∧ mk v ∧ κ u = κ v ∧ c u ≠ c v
  · obtain ⟨u, v, hu, hv, e, n⟩ := clash
    have uv : u ≠ v := fun h => n (by rw [h])
    have a := bonus_spared (X := X) d2 d1 hc hh uv e hu (d1 v hv) (Or.inl ⟨hv, n⟩)
    have b := bonus_spared (X := X) d2 d1 hc hh uv.symm e.symm hv (d1 u hu) (Or.inl ⟨hu, Ne.symm n⟩)
    have := Finset.sum_le_sum_of_subset (f := val' K X mk hm) (Finset.subset_univ {u, v})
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
  have single : ∀ v, r v ≤ val' K X mk hm v + if ¬mk v ∧ K.degree v ≤ 1 then 1 else 0 := by
    intro v
    have := rX v
    unfold val' val
    split_ifs <;> omega
  -- a component
  have comp : ∀ i, ∑ v with κ v = i, r v ≤ ∑ v with κ v = i, val' K X mk hm v + if i ∈ J then 2 else 0 := by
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
      have bo := bonus_spared (X := X) d2 d1 hc hh ay e ha dy (Or.inr ⟨my, (hb i a ha ai).trans cy.symm⟩)
      have others := (two_missing d2 ay e (d1 a ha) dy).2.2
      have rest : ∀ w ∈ (Finset.univ.filter fun v => κ v = i) \ {a, y}, r w ≤ val' K X mk hm w := by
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
      rw [← Finset.sum_sdiff sub, ← Finset.sum_sdiff sub (f := val' K X mk hm), Finset.sum_pair ay, Finset.sum_pair ay]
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
  have tot : ∑ i, ∑ v with κ v = i, r v ≤ ∑ i, (∑ v with κ v = i, val' K X mk hm v + if i ∈ J then 2 else 0) :=
    Finset.sum_le_sum fun i _ => comp i
  rw [Finset.sum_add_distrib, Finset.sum_fiberwise (s := Finset.univ) (g := κ) (f := r),
    Finset.sum_fiberwise (s := Finset.univ) (g := κ) (f := val' K X mk hm), sr, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
    Finset.filter_mem_eq_inter, Finset.univ_inter] at tot
  omega


end TwentySevenExtra
