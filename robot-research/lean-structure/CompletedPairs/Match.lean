import CompletedPairs.Cliques
import CompletedPairs.Obstruction

/-! # Colouring as matching (section 5) -/

open scoped Classical
open Finset

namespace CompletedPairs

variable {V : Type} [Fintype V] {G : SimpleGraph V} {B : Finset (Finset V)}

/-- The retained rays: in at least three frames. -/
noncomputable def kept (G : SimpleGraph V) (B : Finset (Finset V)) : Finset V := univ.filter fun r => 3 ≤ #(star G B r)

/-- **The graph of the matching problem**, after the retained rays `A` got bit one and all others zero: frames without a ray of `A`, joined if they are the two frames of a ray. -/
def MG (G : SimpleGraph V) (B : Finset (Finset V)) (A : Finset V) : SimpleGraph (Frame G B) where
  Adj f g := f ≠ g ∧ Disjoint f.1 A ∧ Disjoint g.1 A ∧ ∃ r, star G B r = {f, g}
  symm := ⟨fun _ _ ⟨h, a, b, r, e⟩ => ⟨h.symm, b, a, r, e.trans (pair_comm _ _)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **The required vertices**: the remaining original bases. -/
noncomputable def need (G : SimpleGraph V) (B : Finset (Finset V)) (A : Finset V) : Finset (Frame G B) := univ.filter fun f => f.1 ∈ B ∧ Disjoint f.1 A

/-- **Disjoint families of cliques of size at least three are the independent sets of retained rays.** -/
theorem Sys.family_iff (S : Sys G B) (A : Finset V) : (∀ v ∈ A, ∀ w ∈ A, ¬G.Adj v w) ↔ ∀ v ∈ A, ∀ w ∈ A, v ≠ w → Disjoint (star G B v) (star G B w) := by
  constructor
  · intro h v hv w hw n
    rw [Finset.disjoint_left]
    exact fun f h1 h2 => h v hv w hw (S.frame_adj f n (mem_star.1 h1) (mem_star.1 h2))
  · intro h v hv w hw a
    obtain ⟨n, f, h1, h2⟩ := (S.adj_iff v w).1 a
    exact Finset.disjoint_left.1 (h v hv w hw n) (mem_star.2 h1) (mem_star.2 h2)

variable (G B) in
/-- The matching of a selection. -/
def toM (S A : Finset V) (i : ∀ v ∈ S, ∀ w ∈ S, ¬G.Adj v w) (Y : Sys G B) (e : S ∩ kept G B = A) : (MG G B A).Subgraph where
  verts := {f | ∃ r ∈ S, r ∈ f.1 ∧ r ∉ A}
  Adj f g := f ≠ g ∧ ∃ r ∈ S, star G B r = {f, g}
  adj_sub := by
    rintro f g ⟨n, r, hr, h⟩
    have rA : r ∉ A := fun k => by
      have := (mem_filter.1 (mem_inter.1 (e ▸ k)).2).2
      rw [h, card_pair n] at this; omega
    have dis : ∀ f : Frame G B, r ∈ f.1 → Disjoint f.1 A := fun f rf => Finset.disjoint_left.2 fun a af aA =>
      i r hr a (mem_inter.1 (e ▸ aA)).1 (Y.frame_adj f (fun q => rA (q ▸ aA)) rf af)
    exact ⟨n, dis f (mem_star.1 (h ▸ by simp)), dis g (mem_star.1 (h ▸ by simp)), r, h⟩
  edge_vert := by
    rintro f g ⟨n, r, hr, h⟩
    refine ⟨r, hr, mem_star.1 (h ▸ by simp), fun k => ?_⟩
    have := (mem_filter.1 (mem_inter.1 (e ▸ k)).2).2
    rw [h, card_pair n] at this; omega
  symm := ⟨fun _ _ ⟨n, r, hr, h⟩ => ⟨n.symm, r, hr, h.trans (pair_comm _ _)⟩⟩

/-- The selection of a matching. -/
noncomputable def toS (A : Finset V) (M : (MG G B A).Subgraph) : Finset V := univ.filter fun r => r ∈ A ∨ ∃ f g, M.Adj f g ∧ star G B r = {f, g}

/-- **Colouring is matching.**  Let every ray be in at least two frames, and let `A` be an independent set of retained rays.  The colourings in which exactly the retained rays of `A` get one
correspond one to one to the matchings that cover every remaining original base; the matching consists of the pairs of frames of the other chosen rays. -/
theorem Sys.colouring_matching (Y : Sys G B) (k2 : ∀ r, 2 ≤ #(star G B r)) {A : Finset V} (hA : A ⊆ kept G B) (iA : ∀ v ∈ A, ∀ w ∈ A, ¬G.Adj v w) :
    ∃ φ : {S : Finset V // Colouring G B S ∧ S ∩ kept G B = A} ≃ {M : (MG G B A).Subgraph // M.IsMatching ∧ (need G B A : Set (Frame G B)) ⊆ M.verts},
      ∀ S f g, (φ S).1.Adj f g ↔ f ≠ g ∧ ∃ r ∈ S.1, star G B r = {f, g} := by
  have two : ∀ r, r ∉ kept G B → ∀ f : Frame G B, r ∈ f.1 → ∃ g, f ≠ g ∧ star G B r = {f, g} := by
    intro r hr f rf
    have c : #(star G B r) = 2 := by
      have := k2 r
      have : ¬3 ≤ #(star G B r) := fun k => hr (mem_filter.2 ⟨mem_univ _, k⟩)
      omega
    obtain ⟨a, b, ab, e⟩ := card_eq_two.1 c
    have : f ∈ star G B r := mem_star.2 rf
    rw [e] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl
    · exact ⟨b, ab, e⟩
    · exact ⟨a, ab.symm, e.trans (pair_comm _ _)⟩
  have small : ∀ r f g, star G B r = {f, g} → r ∉ kept G B := fun r f g h k => by
    have := (mem_filter.1 k).2; have := card_le_two (a := f) (b := g); rw [h] at *; omega
  refine ⟨⟨fun S => ⟨toM G B S.1 A S.2.1.1 Y S.2.2, ?_, ?_⟩, fun M => ⟨toS A M.1, ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩, fun S f g => Iff.rfl⟩
  · -- a matching
    rintro f ⟨r, hr, rf, rA⟩
    have rk : r ∉ kept G B := fun k => rA (S.2.2 ▸ mem_inter.2 ⟨hr, k⟩)
    obtain ⟨g, n, h⟩ := two r rk f rf
    refine ⟨g, ⟨n, r, hr, h⟩, ?_⟩
    rintro g' ⟨n', r', hr', h'⟩
    have : r = r' := by
      by_contra q
      exact S.2.1.1 r hr r' hr' (Y.frame_adj f q rf (mem_star.1 (h' ▸ by simp)))
    subst this
    have : g' ∈ ({f, g} : Finset (Frame G B)) := by rw [← h, h']; simp
    simp only [mem_insert, mem_singleton] at this
    exact this.resolve_left n'.symm
  · -- it covers the bases
    intro f hf
    obtain ⟨-, fB, fA⟩ := mem_filter.1 (mem_coe.1 hf)
    obtain ⟨r, hr, rf⟩ := S.2.1.2 _ fB
    exact ⟨r, hr, rf, Finset.disjoint_left.1 fA rf⟩
  · -- independent
    intro v hv w hw a
    obtain ⟨n, f, vf, wf⟩ := (Y.adj_iff v w).1 a
    have av : ∀ v, v ∈ f.1 → (∃ a b, M.1.Adj a b ∧ star G B v = {a, b}) → ∃ g, M.1.Adj f g ∧ star G B v = {f, g} := by
      rintro v vf ⟨a, b, k, h⟩
      have : f ∈ star G B v := mem_star.2 vf
      rw [h] at this; simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl
      · exact ⟨b, k, h⟩
      · exact ⟨a, k.symm, h.trans (pair_comm _ _)⟩
    rcases (mem_filter.1 hv).2 with v1 | v1 <;> rcases (mem_filter.1 hw).2 with w1 | w1
    · exact iA v v1 w w1 a
    · obtain ⟨g, k, -⟩ := av w wf w1; exact Finset.disjoint_left.1 k.adj_sub.2.1 vf v1
    · obtain ⟨g, k, -⟩ := av v vf v1; exact Finset.disjoint_left.1 k.adj_sub.2.1 wf w1
    · obtain ⟨g, k, h⟩ := av v vf v1
      obtain ⟨g', k', h'⟩ := av w wf w1
      have := M.2.1.eq_of_adj_left k k'
      subst this
      exact n (Y.star_inj (k2 v) (h.trans h'.symm))
  · -- meets every base
    intro t ht
    let f : Frame G B := ⟨t, mem_union_left _ ht⟩
    by_cases d : Disjoint t A
    · obtain ⟨g, k, -⟩ := M.2.1 (M.2.2 (mem_coe.2 (mem_filter.2 ⟨mem_univ f, ht, d⟩)))
      obtain ⟨-, -, -, r, h⟩ := k.adj_sub
      exact ⟨r, mem_filter.2 ⟨mem_univ _, Or.inr ⟨f, g, k, h⟩⟩, mem_star.1 (show f ∈ star G B r by rw [h]; simp)⟩
    · obtain ⟨r, rt, rA⟩ := not_disjoint_iff.1 d
      exact ⟨r, mem_filter.2 ⟨mem_univ _, Or.inl rA⟩, rt⟩
  · -- the retained rays
    ext r
    simp only [toS, mem_inter, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h | ⟨f, g, -, h⟩, k⟩
      · exact h
      · exact absurd k (small r f g h)
    · exact fun h => ⟨Or.inl h, hA h⟩
  · -- inverse
    intro S
    refine Subtype.ext ?_
    ext r
    simp only [toS, mem_filter, mem_univ, true_and]
    constructor
    · rintro (h | ⟨f, g, ⟨-, s, hs, e⟩, h⟩)
      · exact (mem_inter.1 (S.2.2 ▸ h)).1
      · exact Y.star_inj (k2 r) (h.trans e.symm) ▸ hs
    · intro h
      by_cases k : r ∈ kept G B
      · exact Or.inl (S.2.2 ▸ mem_inter.2 ⟨h, k⟩)
      · obtain ⟨f, hf⟩ := card_pos.1 (by have := k2 r; omega : 0 < #(star G B r))
        obtain ⟨g, n, e⟩ := two r k f (mem_star.1 hf)
        exact Or.inr ⟨f, g, ⟨n, r, h, e⟩, e⟩
  · intro M
    have adj : ∀ f g, (f ≠ g ∧ ∃ r ∈ toS A M.1, star G B r = {f, g}) ↔ M.1.Adj f g := by
      intro f g
      constructor
      · rintro ⟨n, r, hr, h⟩
        rcases (mem_filter.1 hr).2 with k | ⟨a, b, k, h'⟩
        · exact absurd (hA k) (small r f g h)
        · have q := h.symm.trans h'
          have f1 : f ∈ ({a, b} : Finset (Frame G B)) := q ▸ by simp
          have g1 : g ∈ ({a, b} : Finset (Frame G B)) := q ▸ by simp
          simp only [mem_insert, mem_singleton] at f1 g1
          rcases f1 with rfl | rfl <;> rcases g1 with rfl | rfl
          · exact absurd rfl n
          · exact k
          · exact k.symm
          · exact absurd rfl n
      · intro k
        obtain ⟨n, -, -, r, h⟩ := k.adj_sub
        exact ⟨n, r, mem_filter.2 ⟨mem_univ _, Or.inr ⟨f, g, k, h⟩⟩, h⟩
    refine Subtype.ext (SimpleGraph.Subgraph.ext ?_ ?_)
    · ext f
      constructor
      · rintro ⟨r, hr, rf, rA⟩
        obtain ⟨a, b, k, h⟩ := (mem_filter.1 hr).2.resolve_left rA
        have : f ∈ star G B r := mem_star.2 rf
        rw [h] at this; simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        · exact k.fst_mem
        · exact k.snd_mem
      · intro hf
        obtain ⟨g, k, -⟩ := M.2.1 hf
        obtain ⟨-, fA, -, r, h⟩ := k.adj_sub
        have rf : r ∈ f.1 := mem_star.1 (show f ∈ star G B r by rw [h]; simp)
        exact ⟨r, mem_filter.2 ⟨mem_univ _, Or.inr ⟨f, g, k, h⟩⟩, rf, Finset.disjoint_left.1 fA rf⟩
    · funext f g; exact propext (adj f g)

/-- **The exact test for a colouring**: some independent set `A` of retained rays for which no set `U` of frames leaves more than `|U|` odd components made only of original bases. -/
theorem Sys.colourable_iff (Y : Sys G B) (k2 : ∀ r, 2 ≤ #(star G B r)) :
    (∃ S, Colouring G B S) ↔ ∃ A ⊆ kept G B, (∀ v ∈ A, ∀ w ∈ A, ¬G.Adj v w) ∧ ∀ U, oddIn (MG G B A) (need G B A) U ≤ #U := by
  constructor
  · rintro ⟨S, h⟩
    have iA : ∀ v ∈ S ∩ kept G B, ∀ w ∈ S ∩ kept G B, ¬G.Adj v w := fun v hv w hw => h.1 v (mem_inter.1 hv).1 w (mem_inter.1 hw).1
    obtain ⟨φ, -⟩ := Y.colouring_matching k2 inter_subset_right iA
    exact ⟨_, inter_subset_right, iA, (matching_iff _ _).1 ⟨_, (φ ⟨S, h, rfl⟩).2⟩⟩
  · rintro ⟨A, hA, iA, h⟩
    obtain ⟨φ, -⟩ := Y.colouring_matching k2 hA iA
    obtain ⟨M, hM⟩ := (matching_iff _ _).2 h
    exact ⟨_, (φ.symm ⟨M, hM⟩).2.1⟩

/-! ### No full base in a flat structure -/

/-- An edge between two original bases is an ordinary ray of both: in exactly these two bases and without an extra right angle. -/
theorem Sys.edge_bases (Y : Sys G B) {A : Finset V} {f g : Frame G B} (fB : f.1 ∈ B) (gB : g.1 ∈ B) (h : (MG G B A).Adj f g) :
    ∃ r, r ∈ f.1 ∧ r ∈ g.1 ∧ mul B r = 2 ∧ ext G B r = 0 := by
  obtain ⟨n, -, -, r, e⟩ := h
  have rf : r ∈ f.1 := mem_star.1 (show f ∈ star G B r by rw [e]; simp)
  have rg : r ∈ g.1 := mem_star.1 (show g ∈ star G B r by rw [e]; simp)
  have k := Y.k_eq r
  rw [e, card_pair n] at k
  have : 2 ≤ mul B r := one_lt_card.2 ⟨f.1, mem_filter.2 ⟨fB, rf⟩, g.1, mem_filter.2 ⟨gB, rg⟩, fun q => n (Subtype.ext q)⟩
  exact ⟨r, rf, rg, by omega, by omega⟩

/-- **Without a full base the original bases form paths and cycles**: each is joined to at most two others, for every `A` and after every deletion.  Flatness is not needed. -/
theorem Sys.two_next (Y : Sys G B) (nf : ∀ t ∈ B, ∃ r ∈ t, mul B r ≤ 1) (A : Finset V) (f : Frame G B) (fB : f.1 ∈ B) :
    #(univ.filter fun g : Frame G B => g.1 ∈ B ∧ (MG G B A).Adj f g) ≤ 2 := by
  obtain ⟨z, zf, hz⟩ := nf _ fB
  have ex : ∀ g ∈ univ.filter (fun g : Frame G B => g.1 ∈ B ∧ (MG G B A).Adj f g), ∃ r ∈ f.1.erase z, r ∈ g.1 ∧ star G B r = {f, g} := by
    intro g hg
    obtain ⟨-, gB, h⟩ := mem_filter.1 hg
    obtain ⟨n, -, -, r, e⟩ := h
    have rf : r ∈ f.1 := mem_star.1 (show f ∈ star G B r by rw [e]; simp)
    have rg : r ∈ g.1 := mem_star.1 (show g ∈ star G B r by rw [e]; simp)
    refine ⟨r, mem_erase.2 ⟨fun q => ?_, rf⟩, rg, e⟩
    have : 2 ≤ mul B r := one_lt_card.2 ⟨f.1, mem_filter.2 ⟨fB, rf⟩, g.1, mem_filter.2 ⟨gB, rg⟩, fun q => n (Subtype.ext q)⟩
    rw [q] at this; omega
  haveI : Nonempty V := ⟨z⟩
  choose! r r1 r2 r3 using ex
  have c : #(f.1.erase z) = 2 := by rw [card_erase_of_mem zf, (Y.clique _ fB).1]
  rw [← c]
  refine card_le_card_of_injOn r r1 fun g hg g' hg' e => ?_
  have q := (r3 g hg).symm.trans (e ▸ r3 g' hg')
  have : g ∈ ({f, g'} : Finset (Frame G B)) := q ▸ by simp
  simp only [mem_insert, mem_singleton] at this
  exact this.resolve_left fun k => (mem_filter.1 (mem_coe.1 hg)).2.2.1 k.symm

end CompletedPairs
