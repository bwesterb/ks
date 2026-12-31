import EqualPairs.Exist

/-!
# At most six further rays (057zzbf, section 1)

READ THIS.  `six`: from inequality (1) for connected sets of new rays (`ComponentBound`) to a colouring, by induction on the number of new rays: the smaller sets give that every new ray lies in a basis and has three right
angles; the components are coloured apart; singletons use different extra right angles, of which there are at most two.  `sixMore`: the extension lemma.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays NoSquare noSquare)
open EvenBases (mult used row)
open ParityBlocks

namespace EqualPairs

section
variable {V W : Type} [DecidableEq V] [DecidableEq W] {x : V → E}

/-- Colourings in words of right angles: no two 1s at a right angle, and a 1 in every basis. -/
theorem col_iff {S : Finset V} : S ∈ colourings x ↔ (∀ v ∈ S, ∀ w ∈ S, ¬(orthGraph x).Adj v w) ∧ ∀ a b c, (orthGraph x).Adj a b → (orthGraph x).Adj a c → (orthGraph x).Adj b c → a ∈ S ∨ b ∈ S ∨ c ∈ S := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun a b c ab ac bc => ?_⟩
    have := h1 {a, b, c} (SimpleGraph.is3Clique_iff.2 ⟨a, b, c, ab, ac, bc, rfl⟩)
    obtain ⟨v, hv⟩ := card_pos.1 (by rw [this]; exact one_pos)
    simp only [mem_inter, mem_insert, mem_singleton] at hv
    rcases hv with ⟨hv, rfl | rfl | rfl⟩ <;> simp [hv]
  · rintro ⟨h1, h2⟩
    refine ⟨fun t ht => ?_, h1⟩
    refine le_antisymm (card_le_one.2 fun v hv w hw => by_contra fun vw => h1 v (mem_inter.1 hv).1 w (mem_inter.1 hw).1 (ht.isClique (mem_inter.1 hv).2 (mem_inter.1 hw).2 vw)) (card_pos.2 ?_)
    obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
    rcases h2 a b c ab ac bc with k | k | k
    exacts [⟨a, by simp [k]⟩, ⟨b, by simp [k]⟩, ⟨c, by simp [k]⟩]

theorem adj_comp {f : W → V} (inj : Function.Injective f) (a b : W) : (orthGraph (x ∘ f)).Adj a b ↔ (orthGraph x).Adj (f a) (f b) :=
  ⟨fun h => ⟨inj.ne h.1, h.2⟩, fun h => ⟨fun e => h.1 (congrArg f e), h.2⟩⟩

theorem rays_comp (hx : RealRays x) {f : W → V} (inj : Function.Injective f) : RealRays (x ∘ f) := ⟨fun v => hx.1 _, fun v w vw => hx.2 _ _ (inj.ne vw)⟩

theorem in_basis (v : V) : (∃ t, (orthGraph x).IsNClique 3 t ∧ v ∈ t) ↔ ∃ a b, (orthGraph x).Adj v a ∧ (orthGraph x).Adj v b ∧ (orthGraph x).Adj a b := by
  constructor
  · rintro ⟨t, ht, hv⟩
    obtain ⟨a, b, ab, av, bv, rfl⟩ := split3 ht.card_eq hv
    exact ⟨a, b, ht.isClique (by simp) (by simp) av.symm, ht.isClique (by simp) (by simp) bv.symm, ht.isClique (by simp) (by simp) ab⟩
  · rintro ⟨a, b, h1, h2, h3⟩; exact ⟨{v, a, b}, SimpleGraph.is3Clique_iff.2 ⟨v, a, b, h1, h2, h3, rfl⟩, by simp⟩

/-- **Putting back a ray** that lies in no basis or has at most two right angles. -/
theorem restore [Finite V] (v : V) (h : ∃ S ∈ colourings (x ∘ (Subtype.val : {w // w ≠ v} → V)), True) (no : ¬∃ S, S ∈ colourings x) : 3 ≤ ((orthGraph x).neighborSet v).ncard ∧ ∃ t, (orthGraph x).IsNClique 3 t ∧ v ∈ t := by
  obtain ⟨S, hS, -⟩ := h
  rw [col_iff] at hS
  obtain ⟨s1, s2⟩ := hS
  let S0 : Finset V := S.map (Function.Embedding.subtype _)
  have m0 : ∀ w (h : w ≠ v), w ∈ S0 ↔ (⟨w, h⟩ : {w // w ≠ v}) ∈ S := fun w h => by simp [S0, h]
  have v0 : v ∉ S0 := by simp [S0]
  have i0 : ∀ a ∈ S0, ∀ b ∈ S0, ¬(orthGraph x).Adj a b := fun a ha b hb k => by
    have av : a ≠ v := fun e => v0 (e ▸ ha)
    have bv : b ≠ v := fun e => v0 (e ▸ hb)
    exact s1 _ ((m0 a av).1 ha) _ ((m0 b bv).1 hb) ((adj_comp Subtype.val_injective _ _).2 k)
  have h0 : ∀ a b c, a ≠ v → b ≠ v → c ≠ v → (orthGraph x).Adj a b → (orthGraph x).Adj a c → (orthGraph x).Adj b c → a ∈ S0 ∨ b ∈ S0 ∨ c ∈ S0 := fun a b c av bv cv h1 h2 h3 => by
    rw [m0 a av, m0 b bv, m0 c cv]
    exact s2 _ _ _ ((adj_comp Subtype.val_injective _ _).2 h1) ((adj_comp Subtype.val_injective _ _).2 h2) ((adj_comp Subtype.val_injective _ _).2 h3)
  -- a colouring from one that serves the bases at `v`
  have fin : ∀ S1 : Finset V, (∀ w, w ≠ v → (w ∈ S1 ↔ w ∈ S0)) → (∀ a ∈ S1, ∀ b ∈ S1, ¬(orthGraph x).Adj a b) → (∀ a b, (orthGraph x).Adj v a → (orthGraph x).Adj v b → (orthGraph x).Adj a b → v ∈ S1 ∨ a ∈ S1 ∨ b ∈ S1) → False := fun S1 e i m => by
    refine no ⟨S1, col_iff.2 ⟨i, fun a b c h1 h2 h3 => ?_⟩⟩
    by_cases av : a = v
    · subst av; exact m b c h1 h2 h3
    by_cases bv : b = v
    · subst bv; rcases m a c h1.symm h3 h2 with k | k | k <;> simp [k]
    by_cases cv : c = v
    · subst cv; rcases m a b h2.symm h3.symm h1 with k | k | k <;> simp [k]
    rw [e a av, e b bv, e c cv]; exact h0 a b c av bv cv h1 h2 h3
  have base : ∃ a b, (orthGraph x).Adj v a ∧ (orthGraph x).Adj v b ∧ (orthGraph x).Adj a b := by
    by_contra n
    exact fin S0 (fun _ _ => Iff.rfl) i0 fun a b h1 h2 h3 => absurd ⟨a, b, h1, h2, h3⟩ n
  refine ⟨?_, (in_basis v).2 base⟩
  by_contra n
  obtain ⟨a, b, h1, h2, h3⟩ := base
  have two : (orthGraph x).neighborSet v = {a, b} := by
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm
    · rintro w (rfl | rfl) <;> assumption
    · rw [Set.ncard_pair h3.1]; omega
  have nb : ∀ w, (orthGraph x).Adj v w → w = a ∨ w = b := fun w h => by
    have : w ∈ (orthGraph x).neighborSet v := h
    rw [two] at this; simpa using this
  by_cases k : a ∈ S0 ∨ b ∈ S0
  · refine fin S0 (fun _ _ => Iff.rfl) i0 fun c d h1 h2 h3 => Or.inr ?_
    rcases nb c h1 with e1 | e1 <;> rcases nb d h2 with e2 | e2
    · exact absurd (e1.trans e2.symm) h3.1
    · rw [e1, e2]; exact k
    · rw [e1, e2]; exact k.symm
    · exact absurd (e1.trans e2.symm) h3.1
  · push Not at k
    refine fin (insert v S0) (fun w h => by simp [h]) (fun c hc d hd h => ?_) fun _ _ _ _ _ => Or.inl (mem_insert_self _ _)
    rcases mem_insert.1 hc with rfl | hc <;> rcases mem_insert.1 hd with rfl | hd
    · exact h.1 rfl
    · rcases nb d h with rfl | rfl
      exacts [k.1 hd, k.2 hd]
    · rcases nb c h.symm with rfl | rfl
      exacts [k.1 hc, k.2 hc]
    · exact i0 c hc d hd h

end

/-! ### The induction -/

theorem enough : ∀ i, 17 ≤ (config i).zeros + (config i).ones := by decide
theorem few_extra : ∀ i, (config i).extra.toFinset.card ≤ 2 := by decide +kernel
theorem extra_ne : ∀ i, ∀ e ∈ (config i).extra, e.1 ≠ e.2 := by decide +kernel

theorem many (i : Fin 8) {θ : ℝ} (h : (config i).Root θ) : 17 ≤ (colourings ((config i).ray θ)).ncard := by
  have d := (eightExist i).2 θ h
  refine (enough i).trans ?_
  rw [← d.zeros, ← d.ones, ← Set.ncard_union_eq (Set.disjoint_left.2 fun S h1 h2 => h1.2.1 h2.2.1) (Set.toFinite _) (Set.toFinite _)]
  exact Set.ncard_le_ncard (Set.union_subset (fun S h => h.1) fun S h => h.1) (Set.toFinite _)

theorem six (cb : ComponentBound) (i : Fin 8) {θ : ℝ} (hθ : (config i).Root θ) : ∀ (n : ℕ) (H : Type) [Fintype H] [DecidableEq H] (z : Fin 25 ⊕ H → E), Fintype.card H = n → n ≤ 6 → z ∘ Sum.inl = (config i).ray θ → RealRays z → ∃ S, S ∈ colourings z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H _ _ z hn n6 old hz
  classical
  by_contra no
  have d := (eightExist i).2 θ hθ
  have sq := noSquare hz.1 hz.2
  have oldAdj : ∀ a b, (orthGraph z).Adj (Sum.inl a) (Sum.inl b) ↔ (orthGraph ((config i).ray θ)).Adj a b := fun a b => by rw [← old]; exact (adj_comp Sum.inl_injective a b).symm
  -- every new ray is in a basis and has three right angles
  have crit : ∀ h : H, 3 ≤ ((orthGraph z).neighborSet (Sum.inr h)).ncard ∧ ∃ t, (orthGraph z).IsNClique 3 t ∧ Sum.inr h ∈ t := fun h => by
    refine restore (Sum.inr h) ?_ no
    let g : Fin 25 ⊕ {k : H // k ≠ h} → {w : Fin 25 ⊕ H // w ≠ Sum.inr h} := Sum.elim (fun v => ⟨Sum.inl v, by simp⟩) fun k => ⟨Sum.inr k.1, by simpa using k.2⟩
    have gi : Function.Bijective g := by
      constructor
      · rintro (a | a) (b | b) e <;> simp [g, Subtype.ext_iff] at e ⊢ <;> exact e
      · rintro ⟨a | a, ha⟩
        · exact ⟨Sum.inl a, rfl⟩
        · exact ⟨Sum.inr ⟨a, fun e => ha (by rw [e])⟩, rfl⟩
    obtain ⟨S, hS⟩ := ih (Fintype.card {k : H // k ≠ h}) (by rw [← hn]; exact Fintype.card_subtype_lt (x := h) (by simp)) {k : H // k ≠ h} (z ∘ Subtype.val ∘ g) rfl
      ((Fintype.card_subtype_le _).trans (by omega)) (by rw [← old]; rfl) (rays_comp hz (Subtype.val_injective.comp gi.1))
    rw [col_iff] at hS
    refine ⟨S.map ⟨g, gi.1⟩, col_iff.2 ⟨fun v hv w hw a => ?_, fun a b c h1 h2 h3 => ?_⟩, trivial⟩
    · obtain ⟨v, hv', rfl⟩ := mem_map.1 hv; obtain ⟨w, hw', rfl⟩ := mem_map.1 hw
      exact hS.1 v hv' w hw' ((adj_comp (x := z ∘ Subtype.val) gi.1 v w).2 a)
    · obtain ⟨a, rfl⟩ := gi.2 a; obtain ⟨b, rfl⟩ := gi.2 b; obtain ⟨c, rfl⟩ := gi.2 c
      have m : ∀ v, g v ∈ S.map ⟨g, gi.1⟩ ↔ v ∈ S := fun v => mem_map' (⟨g, gi.1⟩ : _ ↪ _)
      rw [m, m, m]
      exact hS.2 a b c ((adj_comp (x := z ∘ Subtype.val) gi.1 _ _).2 h1) ((adj_comp (x := z ∘ Subtype.val) gi.1 _ _).2 h2) ((adj_comp (x := z ∘ Subtype.val) gi.1 _ _).2 h3)
  -- the components
  let G := outer z
  let j : ∀ c : G.ConnectedComponent, Fin 25 ⊕ c.supp → Fin 25 ⊕ H := fun c => Sum.map id Subtype.val
  have ji : ∀ c, Function.Injective (j c) := fun c => Function.injective_id.sumMap Subtype.val_injective
  let zc : ∀ c : G.ConnectedComponent, Fin 25 ⊕ c.supp → E := fun c => z ∘ j c
  have adjc : ∀ c a b, (orthGraph (zc c)).Adj a b ↔ (orthGraph z).Adj (j c a) (j c b) := fun c a b => adj_comp (ji c) a b
  have near : ∀ (c : G.ConnectedComponent) (h : c.supp) (w : Fin 25 ⊕ H), (orthGraph z).Adj (Sum.inr h.1) w → ∃ w', j c w' = w := fun c h w a => by
    rcases w with v | k
    · exact ⟨Sum.inl v, rfl⟩
    · refine ⟨Sum.inr ⟨k, ?_⟩, rfl⟩
      have hh : G.connectedComponentMk h.1 = c := h.2
      change G.connectedComponentMk k = c
      rw [← hh]; exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (show G.Adj h.1 k from a)).symm
  have bound : ∀ c : G.ConnectedComponent, 3 * (blocked (zc c)).ncard ≤ 8 * Fintype.card c.supp + if Fintype.card c.supp = 1 then 1 else 0 := fun c => by
    refine cb i θ c.supp (zc c) hθ (by rw [← old]; rfl) (rays_comp hz (ji c)) ((set_fintype_card_le_univ _).trans (by omega)) ?_ (fun h => ?_) fun h => ?_
    · have : outer (zc c) = c.toSimpleGraph := by
        ext a b
        exact adjc c (Sum.inr a) (Sum.inr b)
      rw [this]; exact c.connected_toSimpleGraph
    · have : (orthGraph z).neighborSet (Sum.inr h.1) = j c '' (orthGraph (zc c)).neighborSet (Sum.inr h) := by
        ext w; constructor
        · intro a
          obtain ⟨w', rfl⟩ := near c h w a
          exact ⟨w', (adjc c _ _).2 a, rfl⟩
        · rintro ⟨w', a, rfl⟩; exact (adjc c _ _).1 a
      have k := (crit h.1).1
      rwa [this, Set.ncard_image_of_injective _ (ji c)] at k
    · obtain ⟨a, b, h1, h2, h3⟩ := (in_basis _).1 (crit h.1).2
      obtain ⟨a, rfl⟩ := near c h a h1
      obtain ⟨b, rfl⟩ := near c h b h2
      exact (in_basis _).2 ⟨a, b, (adjc c _ _).2 h1, (adjc c _ _).2 h2, (adjc c _ _).2 h3⟩
  -- every colouring of the old rays is blocked by a component
  have cover : colourings ((config i).ray θ) ⊆ ⋃ c, blocked (zc c) := fun S hS => by
    by_contra n
    simp only [Set.mem_iUnion, not_exists] at n
    have ex : ∀ c, ∃ S' ∈ colourings (zc c), ∀ v, Sum.inl v ∈ S' ↔ v ∈ S := fun c => by
      by_contra k; exact n c ⟨by change S ∈ colourings (z ∘ Sum.inl); rw [old]; exact hS, k⟩
    choose T hT hS' using ex
    let R : Finset (Fin 25 ⊕ H) := univ.filter fun w => ∃ (c : _) (w' : _), j c w' = w ∧ w' ∈ T c
    have mR : ∀ c w', j c w' ∈ R ↔ w' ∈ T c := fun c w' => by
      simp only [R, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨c', w'', e, m⟩
        rcases w' with v | ⟨h, hh⟩ <;> rcases w'' with v' | ⟨h', hh'⟩ <;> simp [j] at e
        · subst e; rw [hS'] at m ⊢; exact m
        · subst e
          have : c' = c := by rw [← (show G.connectedComponentMk h' = c' from hh'), ← (show G.connectedComponentMk h' = c from hh)]
          subst this; exact m
      · exact fun m => ⟨c, w', rfl, m⟩
    -- rays at right angles to each other are in one part
    have lift2 : ∀ a b, (orthGraph z).Adj a b → (∃ v w, a = Sum.inl v ∧ b = Sum.inl w) ∨ ∃ c a' b', j c a' = a ∧ j c b' = b := fun a b ab => by
      rcases a with v | h
      · rcases b with w | k
        · exact Or.inl ⟨v, w, rfl, rfl⟩
        · exact Or.inr ⟨G.connectedComponentMk k, Sum.inl v, Sum.inr ⟨k, rfl⟩, rfl, rfl⟩
      · obtain ⟨b', rfl⟩ := near (G.connectedComponentMk h) ⟨h, rfl⟩ b ab
        exact Or.inr ⟨_, Sum.inr ⟨h, rfl⟩, b', rfl, rfl⟩
    have mold : ∀ v, Sum.inl v ∈ R ↔ v ∈ S := fun v => by
      constructor
      · intro m
        simp only [R, mem_filter, mem_univ, true_and] at m
        obtain ⟨c, w', e, m⟩ := m
        rcases w' with v' | h' <;> simp [j] at e
        subst e; exact (hS' c v').1 m
      · intro m
        by_cases em : Nonempty H
        · obtain ⟨h⟩ := em
          exact (mR (G.connectedComponentMk h) (Sum.inl v)).2 ((hS' _ v).2 m)
        · exfalso
          -- without new rays `S` itself is a colouring
          have hS2 := col_iff.1 hS
          refine no ⟨S.map ⟨Sum.inl, Sum.inl_injective⟩, col_iff.2 ⟨fun a ha b hb k => ?_, fun a b c h1 h2 h3 => ?_⟩⟩
          · obtain ⟨a, ha', rfl⟩ := mem_map.1 ha; obtain ⟨b, hb', rfl⟩ := mem_map.1 hb
            exact hS2.1 a ha' b hb' ((oldAdj a b).1 k)
          · rcases a with a | a
            · rcases b with b | b
              · rcases c with c | c
                · have := hS2.2 a b c ((oldAdj _ _).1 h1) ((oldAdj _ _).1 h2) ((oldAdj _ _).1 h3)
                  simpa using this
                · exact absurd ⟨c⟩ em
              · exact absurd ⟨b⟩ em
            · exact absurd ⟨a⟩ em
    have hS2 := col_iff.1 hS
    refine no ⟨R, col_iff.2 ⟨fun a ha b hb ab => ?_, fun a b e h1 h2 h3 => ?_⟩⟩
    · rcases lift2 a b ab with ⟨v, w, rfl, rfl⟩ | ⟨c, a, b, rfl, rfl⟩
      · exact hS2.1 v ((mold v).1 ha) w ((mold w).1 hb) ((oldAdj v w).1 ab)
      · exact (col_iff.1 (hT c)).1 a ((mR c a).1 ha) b ((mR c b).1 hb) ((adjc c a b).2 ab)
    · have go : ∀ c a' b' e', (orthGraph z).Adj (j c a') (j c b') → (orthGraph z).Adj (j c a') (j c e') → (orthGraph z).Adj (j c b') (j c e') → j c a' ∈ R ∨ j c b' ∈ R ∨ j c e' ∈ R := fun c a' b' e' h1 h2 h3 => by
        rw [mR, mR, mR]; exact (col_iff.1 (hT c)).2 a' b' e' ((adjc c _ _).2 h1) ((adjc c _ _).2 h2) ((adjc c _ _).2 h3)
      rcases a with v | h
      · rcases b with w | k
        · rcases e with u | l
          · rw [mold, mold, mold]; exact hS2.2 v w u ((oldAdj _ _).1 h1) ((oldAdj _ _).1 h2) ((oldAdj _ _).1 h3)
          · exact go (G.connectedComponentMk l) (Sum.inl v) (Sum.inl w) (Sum.inr ⟨l, rfl⟩) h1 h2 h3
        · obtain ⟨e', rfl⟩ := near (G.connectedComponentMk k) ⟨k, rfl⟩ e h3
          exact go _ (Sum.inl v) (Sum.inr ⟨k, rfl⟩) e' h1 h2 h3
      · obtain ⟨b', rfl⟩ := near (G.connectedComponentMk h) ⟨h, rfl⟩ b h1
        obtain ⟨e', rfl⟩ := near (G.connectedComponentMk h) ⟨h, rfl⟩ e h2
        exact go _ (Sum.inr ⟨h, rfl⟩) b' e' h1 h2 h3
  -- singletons
  let one := univ.filter fun c : G.ConnectedComponent => Fintype.card c.supp = 1
  have single : ∀ c ∈ one, ∃ e ∈ (config i).extra.toFinset, ∃ h : H, G.connectedComponentMk h = c ∧ (orthGraph z).Adj (Sum.inr h) (Sum.inl e.1) ∧ (orthGraph z).Adj (Sum.inr h) (Sum.inl e.2) := fun c hc => by
    have c1 := (mem_filter.1 hc).2
    obtain ⟨⟨h, hh⟩, un⟩ := Fintype.card_eq_one_iff.1 c1
    obtain ⟨a, b, h1, h2, h3⟩ := (in_basis _).1 (crit h).2
    have isold : ∀ w, (orthGraph z).Adj (Sum.inr h) w → ∃ v, w = Sum.inl v := fun w hw => by
      obtain ⟨w', rfl⟩ := near c ⟨h, hh⟩ w hw
      rcases w' with v | k
      · exact ⟨v, rfl⟩
      · rw [un k] at hw; exact absurd rfl hw.1
    obtain ⟨a, rfl⟩ := isold a h1
    obtain ⟨b, rfl⟩ := isold b h2
    have r := (d.right a b (fun e => h3.1 (by rw [e]))).1 ((oldAdj a b).1 h3).2
    simp only [Config.right, Bool.or_eq_true, List.contains_iff_mem] at r
    rcases r with (r | r) | r
    · exfalso
      -- a pair in a listed basis has its common normal among the old rays
      simp only [ParityBlocks.near, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, List.contains_iff_mem] at r
      obtain ⟨ab, t, ht, ta, tb⟩ := r
      have cl := (d.bases t.toFinset).2 (mem_fam.2 ⟨t, ht, rfl⟩)
      obtain ⟨p, q, pq, pa, qa, et⟩ := split3 cl.card_eq (List.mem_toFinset.2 ta)
      have : ∃ u, u ∈ t.toFinset ∧ u ≠ a ∧ u ≠ b := by
        by_cases k : p = b
        · exact ⟨q, by rw [et]; simp, qa, fun e => pq (k.trans e.symm)⟩
        · exact ⟨p, by rw [et]; simp, pa, k⟩
      obtain ⟨u, hu, ua, ub⟩ := this
      have a1 := (oldAdj u a).2 (cl.isClique hu (List.mem_toFinset.2 ta) ua)
      have a2 := (oldAdj u b).2 (cl.isClique hu (List.mem_toFinset.2 tb) ub)
      exact absurd (sq (Sum.inr h) (Sum.inl u) (Sum.inl a) (Sum.inl b) (by simp) h1 a1 h2 a2) (fun e => ab (Sum.inl_injective e))
    · exact ⟨(a, b), List.mem_toFinset.2 r, h, hh, h1, h2⟩
    · exact ⟨(b, a), List.mem_toFinset.2 r, h, hh, h2, h1⟩
  have s2 : one.card ≤ 2 := by
    rcases isEmpty_or_nonempty H with em | em
    · have : one = ∅ := eq_empty_of_forall_notMem fun c hc => by obtain ⟨-, -, h, -⟩ := single c hc; exact em.false h
      rw [this]; simp
    choose! e e1 h e2 e3 e4 using single
    refine (card_le_card_of_injOn e e1 fun c hc c' hc' k => ?_).trans (few_extra i)
    have n := extra_ne i (e c) (List.mem_toFinset.1 (e1 c hc))
    have : h c = h c' := by
      by_contra m
      have := e3 c' hc'; have t := e4 c' hc'
      rw [← show e c = e c' from k] at this t
      exact n (Sum.inl_injective (sq (Sum.inr (h c)) (Sum.inr (h c')) _ _ (fun k => m (Sum.inr_injective k)) (e3 c hc) this (e4 c hc) t))
    rw [← e2 c hc, ← e2 c' hc', this]
  -- the count
  have total : ∑ c : G.ConnectedComponent, Fintype.card c.supp = Fintype.card H := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr ⟨fun p => p.2.1, fun h => ⟨G.connectedComponentMk h, h, rfl⟩, by rintro ⟨c, h, rfl⟩; rfl, fun h => rfl⟩
  have k1 : (colourings ((config i).ray θ)).ncard ≤ ∑ c, (blocked (zc c)).ncard := (Set.ncard_le_ncard cover (Set.toFinite _)).trans (Set.ncard_iUnion_le_of_fintype _)
  have k2 : 3 * ∑ c, (blocked (zc c)).ncard ≤ 8 * Fintype.card H + one.card := by
    rw [mul_sum, ← total, mul_sum, card_filter, ← sum_add_distrib]
    exact sum_le_sum fun c _ => bound c
  have k3 := many i hθ
  omega

/-- **057zzbf, the extension lemma**, from the inequality for components. -/
theorem sixMore (cb : ComponentBound) : SixMore := fun V _ _ y hy n ⟨i, f, inj, θ, hθ, φ, hφ⟩ => by
  classical
  let H := {v : V // v ∉ Set.range f}
  let g : Fin 25 ⊕ H → V := Sum.elim f Subtype.val
  have gi : Function.Bijective g := by
    constructor
    · rintro (a | a) (b | b) e
      · exact congrArg _ (inj e)
      · exact absurd ⟨a, e⟩ b.2
      · exact absurd ⟨b, e.symm⟩ a.2
      · exact congrArg _ (Subtype.ext e)
    · intro v
      by_cases h : v ∈ Set.range f
      · obtain ⟨a, rfl⟩ := h; exact ⟨Sum.inl a, rfl⟩
      · exact ⟨Sum.inr ⟨v, h⟩, rfl⟩
  have card : 25 + Fintype.card H = Fintype.card V := by
    rw [← Fintype.card_congr (Equiv.ofBijective g gi), Fintype.card_sum, Fintype.card_fin]
  let z : Fin 25 ⊕ H → E := Sum.elim ((config i).ray θ) fun h => φ (y h.1)
  have line : ∀ w, ∃ r : ℝ, r ≠ 0 ∧ φ (y (g w)) = r • z w := by
    rintro (v | h)
    · exact hφ v
    · exact ⟨1, one_ne_zero, by rw [one_smul]; rfl⟩
  have orth : ∀ v w, ⟪z v, z w⟫_ℝ = 0 ↔ ⟪y (g v), y (g w)⟫_ℝ = 0 := fun v w => by
    obtain ⟨r, r0, e⟩ := line v; obtain ⟨s, s0, e'⟩ := line w
    rw [← φ.inner_map_map (y (g v)), e, e', real_inner_smul_left, real_inner_smul_right, mul_eq_zero, mul_eq_zero, or_iff_right r0, or_iff_right s0]
  have adj : ∀ v w, (orthGraph z).Adj v w ↔ (orthGraph y).Adj (g v) (g w) := fun v w => and_congr gi.1.ne_iff.symm (orth v w)
  have hz : RealRays z := by
    refine ⟨fun v e => ?_, fun v w vw r e => ?_⟩
    · obtain ⟨r, r0, k⟩ := line v
      rw [e, smul_zero] at k; exact hy.1 _ (φ.map_eq_zero_iff.1 k)
    · obtain ⟨a, a0, k⟩ := line v; obtain ⟨b, b0, k'⟩ := line w
      refine hy.2 _ _ (gi.1.ne vw) (b * r * a⁻¹) (φ.injective ?_)
      rw [map_smul, k, k', e, smul_smul, smul_smul]; congr 1; field_simp
  obtain ⟨S, hS⟩ := six cb i hθ _ H z rfl (by omega) rfl hz
  rw [col_iff] at hS
  have m : ∀ v, g v ∈ S.map ⟨g, gi.1⟩ ↔ v ∈ S := fun v => mem_map' (⟨g, gi.1⟩ : _ ↪ _)
  refine ⟨S.map ⟨g, gi.1⟩, col_iff.2 ⟨fun a ha b hb k => ?_, fun a b c h1 h2 h3 => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := gi.2 a; obtain ⟨b, rfl⟩ := gi.2 b
    exact hS.1 a ((m a).1 ha) b ((m b).1 hb) ((adj a b).2 k)
  · obtain ⟨a, rfl⟩ := gi.2 a; obtain ⟨b, rfl⟩ := gi.2 b; obtain ⟨c, rfl⟩ := gi.2 c
    rw [m, m, m]; exact hS.2 a b c ((adj _ _).2 h1) ((adj _ _).2 h2) ((adj _ _).2 h3)

end EqualPairs
