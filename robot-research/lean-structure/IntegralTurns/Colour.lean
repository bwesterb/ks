import IntegralTurns.Space

/-! # Sections 2 and 3: the independent turns, the numbers of frames, and the colouring along the forest -/

open scoped InnerProductSpace
open SimpleGraph TriangleRules BowTies FrameRings

namespace IntegralTurns

/-! ### `D` integral turns without cycles at any pivot -/

/-- Inside each class compare every frame with the kept one: `∑ δ_v` turns, without cycles at any pivot. -/
theorem exists_independent {V Φ : Type} [Fintype V] [Fintype Φ] {mem : V → Φ → Prop} {S : Φ → Φ → Prop} {I : V → Φ → Φ → Prop} {K : V → Φ → Prop}
    (he : Equivalence S) (hI : Agrees mem S I) (hK : Selection mem I K) :
    ∃ Q : Finset (V × Sym2 Φ), Q.card = ∑ v, delta mem I v ∧ NoCycles Q ∧ ∀ q ∈ Q, ∃ F G, F ≠ G ∧ q.2 = s(F, G) ∧ I q.1 F G := by
  classical
  have hr : ∀ v F, ∃ G, mem v F → K v G ∧ I v F G := fun v F => by
    by_cases h : mem v F
    · obtain ⟨G, hG⟩ := hK.one v F h; exact ⟨G, fun _ => hG⟩
    · exact ⟨F, fun k => absurd k h⟩
  choose r hr using hr
  let P : Finset (Σ _ : V, Φ) := Finset.univ.sigma fun v => framesAt mem v \ framesAt K v
  have hP : ∀ p : Σ _ : V, Φ, p ∈ P ↔ mem p.1 p.2 ∧ ¬K p.1 p.2 := fun p => by simp [P, mem_framesAt]
  let f : (Σ _ : V, Φ) → V × Sym2 Φ := fun p => (p.1, s(p.2, r p.1 p.2))
  have inj : Set.InjOn f P := by
    rintro ⟨v, F⟩ h ⟨w, G⟩ h' e
    obtain ⟨h1, h2⟩ := (hP _).1 h
    obtain ⟨h3, h4⟩ := (hP _).1 h'
    simp only [f, Prod.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    rcases Sym2.eq_iff.1 e with ⟨rfl, -⟩ | ⟨e1, -⟩
    · rfl
    · exact absurd (e1 ▸ (hr v G h3).1) h2
  refine ⟨P.image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn inj, Finset.card_sigma]
    exact Finset.sum_congr rfl fun v _ => (delta_eq he hI hK v).1.symm
  · intro v
    have adj : ∀ A B, (fromEdgeSet {e : Sym2 Φ | (v, e) ∈ P.image f}).Adj A B → ¬K v A → B = r v A := by
      intro A B h hA
      obtain ⟨⟨w, F⟩, h1, h2⟩ := Finset.mem_image.1 ((fromEdgeSet_adj _).1 h).1
      obtain ⟨h3, h4⟩ := (hP _).1 h1
      simp only [f, Prod.mk.injEq] at h2
      obtain ⟨rfl, h2⟩ := h2
      rcases Sym2.eq_iff.1 h2 with ⟨rfl, e⟩ | ⟨-, e⟩
      · exact e.symm
      · exact absurd (e ▸ (hr w F h3).1) hA
    have br : ∀ A B, (fromEdgeSet {e : Sym2 Φ | (v, e) ∈ P.image f}).Adj A B → ¬K v A →
        (fromEdgeSet {e : Sym2 Φ | (v, e) ∈ P.image f}).IsBridge s(A, B) := by
      intro A B h hA
      rw [isBridge_iff]
      rintro ⟨p⟩
      cases p with
      | nil => exact h.ne rfl
      | cons k _ =>
        have e := (adj _ _ k.1 hA).trans (adj _ _ h hA).symm
        subst e
        exact k.2 ((fromEdgeSet_adj _).2 ⟨rfl, h.ne⟩)
    rw [isAcyclic_iff_forall_adj_isBridge]
    intro A B h
    by_cases hA : K v A
    · have hB : ¬K v B := by
        intro hB
        obtain ⟨⟨w, F⟩, h1, h2⟩ := Finset.mem_image.1 ((fromEdgeSet_adj _).1 h).1
        obtain ⟨h3, h4⟩ := (hP _).1 h1
        simp only [f, Prod.mk.injEq] at h2
        obtain ⟨rfl, h2⟩ := h2
        rcases Sym2.eq_iff.1 h2 with ⟨e, -⟩ | ⟨e, -⟩
        exacts [h4 (e ▸ hA), h4 (e ▸ hB)]
      rw [Sym2.eq_swap]; exact br B A h.symm hB
    · exact br A B h hA
  · intro q hq
    obtain ⟨⟨v, F⟩, h, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨h1, h2⟩ := (hP _).1 h
    exact ⟨F, r v F, fun e => h2 (e ▸ (hr v F h1).1), rfl, (hr v F h1).2⟩

/-! ### The numbers of frames -/

section Count
variable {V : Type} [Fintype V] {x : V → E}
open Classical

theorem frames_card : (Finset.univ.filter fun F : Frame (orthGraph x) => F.1.card = 3).card = numBases x ∧
    (Finset.univ.filter fun F : Frame (orthGraph x) => F.1.card = 2).card = numExtra x := by
  constructor
  · unfold numBases
    refine Finset.card_bij (fun F _ => F.1) (fun F hF => ?_) (fun F _ G _ e => Subtype.ext e) fun t ht => ?_
    · rw [mem_cliqueFinset_iff]; exact ⟨F.isClique, (Finset.mem_filter.1 hF).2⟩
    · rw [mem_cliqueFinset_iff] at ht
      exact ⟨⟨t, Or.inl ht⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht.card_eq⟩, rfl⟩
  · unfold numExtra ThreeLoose.numExtra
    symm
    have pair : ∀ e ∈ (ThreeLoose.extraGraph (orthGraph x)).edgeFinset, IsFrameSet (orthGraph x) e.toFinset ∧ e.toFinset.card = 2 := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have h : Partner (orthGraph x) a b := mem_edgeFinset.1 he
        have hc : (s(a, b)).toFinset = {a, b} := by ext; simp
        have h2 : ({a, b} : Finset V).card = 2 := Finset.card_pair h.1.ne
        rw [hc]
        refine ⟨Or.inr ⟨⟨?_, h2⟩, fun u => ?_⟩, h2⟩
        · intro p hp q hq hpq
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
          rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
          exacts [absurd rfl hpq, h.1, h.1.symm, absurd rfl hpq]
        · by_contra hn; push Not at hn
          exact h.2 ⟨u, (hn a (by simp)).symm, (hn b (by simp)).symm⟩
    refine Finset.card_bij (fun e he => ⟨e.toFinset, (pair e he).1⟩) (fun e he => Finset.mem_filter.2 ⟨Finset.mem_univ _, (pair e he).2⟩)
      (fun e he e' he' h => ?_) fun F hF => ?_
    · have h := congrArg Subtype.val h
      exact Sym2.ext fun a => by rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset]; exact Finset.ext_iff.1 h a
    · have h2 := (Finset.mem_filter.1 hF).2
      obtain ⟨a, b, hab, e⟩ := Finset.card_eq_two.1 h2
      have hc : (s(a, b)).toFinset = F.1 := by rw [e]; ext; simp
      refine ⟨s(a, b), ?_, Subtype.ext hc⟩
      have ha : a ∈ F := by rw [mem_frame, e]; simp
      have hb : b ∈ F := by rw [mem_frame, e]; simp
      have : Partner (orthGraph x) a b := by
        refine ⟨F.adj ha hb hab, ?_⟩
        rintro ⟨z, h1, h3⟩
        rcases F.2 with h | ⟨-, h⟩
        · rw [h.card_eq] at h2; omega
        · obtain ⟨w, hw, hn⟩ := h z
          rw [e] at hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          exacts [hn h1.symm, hn h3.symm]
      exact mem_edgeFinset.2 this

/-- `T + E` frames, `3 T + 2 E` incidences. -/
theorem frames_count : Fintype.card (Frame (orthGraph x)) = numBases x + numExtra x ∧
    ∑ v, (framesAt (fun v (F : Frame (orthGraph x)) => v ∈ F) v).card = 3 * numBases x + 2 * numExtra x := by
  have two : ∀ F : Frame (orthGraph x), F.1.card ≠ 3 ↔ F.1.card = 2 := fun F => by
    have := F.card_le; have := F.two_le; omega
  have hd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Frame (orthGraph x)))) (fun F => F.1.card = 3)
  simp only [two] at hd
  rw [frames_card.1, frames_card.2, Finset.card_univ] at hd
  refine ⟨hd.symm, ?_⟩
  have h1 : ∑ v, (framesAt (fun v (F : Frame (orthGraph x)) => v ∈ F) v).card = ∑ F : Frame (orthGraph x), F.1.card := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset (Frame (orthGraph x))))
      fun v F => v ∈ F
    refine Eq.trans ?_ (this.trans (Finset.sum_congr rfl fun F _ => ?_))
    · refine Finset.sum_congr rfl fun v _ => congrArg Finset.card ?_
      ext F; simp [framesAt, Finset.bipartiteAbove]
    · refine congrArg Finset.card ?_
      ext v; simp [Finset.bipartiteBelow, mem_frame]
  rw [h1, ← Finset.sum_filter_add_sum_filter_not _ fun F : Frame (orthGraph x) => F.1.card = 3]
  simp only [two]
  rw [Finset.sum_congr rfl fun F hF => (Finset.mem_filter.1 hF).2, Finset.sum_const, frames_card.1,
    Finset.sum_congr rfl fun F hF => (Finset.mem_filter.1 hF).2, Finset.sum_const, frames_card.2, smul_eq_mul, smul_eq_mul]
  ring
end Count

/-! ### Section 3 -/

variable {V : Type} {x : V → E} {O : ValuationSubring ℝ}

/-- **Section 3: a colouring**, if every base has at most one ray that is the pivot of an integral turn: these rays are 0. -/
theorem colourable (hx : IsRays x) (h : ∀ t : Finset V, (orthGraph x).IsNClique 3 t → ∀ a ∈ t, ∀ b ∈ t, Positive x O a → Positive x O b → a = b) :
    Colourable (orthGraph x) := by
  classical
  obtain ⟨L⟩ := exists_axes hx
  have hI := (realSystem hx L).agrees O
  rw [← integral_eq hx L] at hI
  obtain ⟨K, hK⟩ := exists_selection (realSystem hx L).rel_equiv hI
  have hT := hK.thin hI
  have kept : ∀ v (F : Frame (orthGraph x)), v ∈ F → K v F ∨ Positive x O v := fun v F hF => by
    by_cases k : K v F
    · exact Or.inl k
    · obtain ⟨G, h1, h2⟩ := hK.one v F hF
      exact Or.inr ⟨F, G, fun e => k (e ▸ h1), h2⟩
  let P : Frame (orthGraph x) → (V → Prop) → Prop := fun F s => (∀ v ∈ F, Positive x O v → ¬s v) ∧ (∀ v ∈ F, ∀ w ∈ F, s v → s w → v = w) ∧
    (F.1.card = 3 → ∃ v ∈ F, s v)
  have ext0 : ∀ (F : Frame (orthGraph x)) v, v ∈ F → ∃ s, P F s ∧ ¬s v := by
    intro F v hv
    by_cases h3 : F.1.card = 3
    · -- two of the rays are left, and at most one of them is not available
      have hc : 2 ≤ (F.1.erase v).card := by rw [Finset.card_erase_of_mem hv, h3]
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hc
      obtain ⟨av, ha⟩ := Finset.mem_erase.1 ha
      obtain ⟨bv, hb⟩ := Finset.mem_erase.1 hb
      obtain ⟨w, hw, wv, hn⟩ : ∃ w ∈ F, w ≠ v ∧ ¬Positive x O w := by
        by_cases pa : Positive x O a
        · exact ⟨b, hb, bv, fun pb => hab (h F.1 ⟨F.isClique, h3⟩ a ha b hb pa pb)⟩
        · exact ⟨a, ha, av, pa⟩
      exact ⟨fun u => u = w, ⟨fun u _ hp e => hn (e ▸ hp), fun u _ u' _ e e' => e.trans e'.symm, fun _ => ⟨w, hw, rfl⟩⟩, fun e => wv e.symm⟩
    · exact ⟨fun _ => False, ⟨fun _ _ _ => id, fun _ _ _ _ k => k.elim, fun k => absurd k h3⟩, id⟩
  obtain ⟨c, hc, hF⟩ := solve (hT.acyclic ((realSystem hx L).rigid O)) (A := fun v a => Positive x O v → ¬a) (P := P)
    (fun v => ⟨False, fun _ => id⟩) (fun F => by
      obtain ⟨v, hv, -⟩ := F.exists_ne (Classical.choose (Finset.card_pos.1 (by have := F.two_le; omega : 0 < F.1.card)))
      obtain ⟨s, h1, -⟩ := ext0 F v hv; exact ⟨s, h1⟩)
    (fun F s hs v hv => hs.1 v (hK.sub _ _ hv)) (fun F v a hv ha => by
      have hv := hK.sub _ _ hv
      by_cases h1 : a
      · refine ⟨fun u => u = v, ⟨fun u _ hp e => ha (e ▸ hp) h1, fun u _ u' _ e e' => e.trans e'.symm, fun _ => ⟨v, hv, rfl⟩⟩, ?_⟩
        exact propext ⟨fun _ => h1, fun _ => rfl⟩
      · obtain ⟨s, h2, h3⟩ := ext0 F v hv
        exact ⟨s, h2, propext ⟨fun k => absurd k h3, fun k => absurd k h1⟩⟩)
  have all : ∀ F : Frame (orthGraph x), ∃ s, P F s ∧ ∀ v ∈ F, (c v ↔ s v) := fun F => by
    obtain ⟨s, h1, h2⟩ := hF F
    refine ⟨s, h1, fun v hv => ?_⟩
    rcases kept v F hv with k | k
    · rw [h2 v k]
    · exact ⟨fun e => absurd e (hc v k), fun e => absurd e (h1.1 v hv k)⟩
  refine ⟨{v | c v}, fun v hv w hw ha => ?_, fun t ht => ?_⟩
  · obtain ⟨F, h1, h2⟩ := exists_frame ha
    obtain ⟨s, h3, h4⟩ := all F
    exact ha.ne (h3.2.1 v h1 w h2 ((h4 v h1).1 hv) ((h4 w h2).1 hw))
  · obtain ⟨s, h3, h4⟩ := all ⟨t, Or.inl ht⟩
    obtain ⟨v, hv, k⟩ := h3.2.2 ht.card_eq
    exact ⟨v, hv, (h4 v hv).2 k⟩

/-- **Section 4, last sentence**: if no two different frames have an integral turn, the graph of rays and frames is a forest and the rays have a
proper three-colouring (rays at a right angle get different colours). -/
theorem three_colours (hx : IsRays x) (h : ∀ v, ¬Positive x O v) : (rayFrameGraph (orthGraph x)).IsAcyclic ∧ (orthGraph x).Colorable 3 := by
  classical
  obtain ⟨L⟩ := exists_axes hx
  have hI := (realSystem hx L).agrees O
  rw [← integral_eq hx L] at hI
  have hK : Selection (realSystem hx L).mem (Integral x O) (realSystem hx L).mem := ⟨fun _ _ => id,
    fun v F hF => ⟨F, hF, (hI v F F hF hF).2 ((realSystem hx L).rel_equiv.refl F)⟩, fun v F G _ _ i => by
      by_contra hne; exact h v ⟨F, G, hne, i⟩⟩
  have ha := (hK.thin hI).acyclic ((realSystem hx L).rigid O)
  have e : keptGraph (realSystem hx L).mem = rayFrameGraph (orthGraph x) := by
    ext a b; rcases a with a | a <;> rcases b with b | b <;> exact Iff.rfl
  refine ⟨e ▸ ha, ?_⟩
  let P : Frame (orthGraph x) → (V → Fin 3) → Prop := fun F s => ∀ v ∈ F, ∀ w ∈ F, s v = s w → v = w
  obtain ⟨c, -, hF⟩ := solve ha (A := fun _ _ => True) (P := P) (fun _ => ⟨0, trivial⟩) (fun F => ⟨L.place F, L.inj F⟩)
    (fun _ _ _ _ _ => trivial) (fun F v a hv _ => ⟨fun w => Equiv.swap (L.place F v) a (L.place F w),
      fun u hu w hw k => L.inj F u hu w hw ((Equiv.swap (L.place F v) a).injective k), Equiv.swap_apply_left _ _⟩)
  refine ⟨Coloring.mk c fun {v w} hvw k => ?_⟩
  obtain ⟨F, h1, h2⟩ := exists_frame hvw
  obtain ⟨s, h3, h4⟩ := hF F
  exact hvw.ne (h3 v h1 w h2 ((h4 v h1).symm.trans (k.trans (h4 w h2))))

end IntegralTurns
