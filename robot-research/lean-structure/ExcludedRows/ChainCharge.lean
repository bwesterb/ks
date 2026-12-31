import ExcludedRows.Paths

/-!
# The chain saving (056t, section 2), without geometry

`LeafMap T g`: `g z x = some f` only if `z`, `x` are in a base `A`, `x`, `f` in another base `B`, `z` lies in two bases, and the other base of `f` has no other ray that lies in two
bases (`f` is a *leaf*).  `Chained g C z`: such an `x` and `f` are both candidates.  `charge_chain`: the theorem of 045c, with the pairs at unavailable candidates left out as in 056r, and
with no extra half at a marked `z` with `Chained g C z`.
-/

open Classical TriangleRules
open NoFourfold (Covered Shared through)
open FlatBudget (extraGraph Flat mem_through)

namespace ExcludedRows

open SharedOnce BlockedCandidates

/-- `g z x = some f`: the path `z`, `x`, `f` of centres, and `f` is a leaf. -/
def LeafMap {V : Type} (T : Finset (Finset V)) (g : V → V → Option V) : Prop :=
  ∀ z x f, g z x = some f → Shared T z ∧ x ≠ z ∧ f ≠ x ∧ (∃ A ∈ T, z ∈ A ∧ x ∈ A ∧ f ∉ A) ∧ (∃ B ∈ T, x ∈ B ∧ f ∈ B ∧
    ∃ D ∈ T, D ≠ B ∧ f ∈ D ∧ ∀ w ∈ D, w ≠ f → ¬Shared T w)

def Chained {V : Type} (g : V → V → Option V) (C : Finset V) (z : V) : Prop := ∃ x f, g z x = some f ∧ x ∈ C ∧ f ∈ C

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) (g : V → V → Option V) (C : Finset V)

/-- Twice the charge: `BlockedCandidates.dropCharge` without the extra half at a chained vertex. -/
noncomputable def chainCharge (v : V) : ℕ :=
  if Shared T v then (if Out T C v then 0 else rivals G T C v) + (if Marked T C v ∧ Joined T C v ∧ ¬Chained g C v then 1 else 0)
  else dropCharge T C G v
end

section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {g : V → V → Option V} {C : Finset V}

/-- The condition for the extra half. -/
def Half (K : SimpleGraph V) (mk : V → Prop) (g : V → V → Option V) (C : Finset V) (v : V) : Prop :=
  (∃ w, K.Adj v w ∧ (mk w ∨ K.degree w = 2)) ∧ ¬Chained g C v

lemma valN_le (hL : FlatBudget.Linear T) (hC : ∀ t ∈ T, (t ∩ C).card = 1 ∨ (t ∩ C).card = 2) (hF : Flat T) (v : V) :
    valN (pairG T C) (openC T C G) (fun v => v ∈ C ∧ Marked T C v) (Half (pairG T C) (fun v => v ∈ C ∧ Marked T C v) g C) v ≤
      if v ∈ C ∧ Covered T v then chainCharge G T g C v else 0 := by
  have old := drop_le (G := G) hL hC hF v
  have le : valN (pairG T C) (openC T C G) (fun v => v ∈ C ∧ Marked T C v) (Half (pairG T C) (fun v => v ∈ C ∧ Marked T C v) g C) v ≤
      val (pairG T C) (openC T C G) (fun v => v ∈ C ∧ Marked T C v) v := by
    unfold valN val Half; split_ifs with a b c <;> first | omega | exact absurd ⟨b.1, b.2.1⟩ c
  by_cases h : v ∈ C ∧ Covered T v
  swap
  · rw [if_neg h] at old ⊢; exact le.trans old
  rw [if_pos h] at old ⊢
  by_cases s : Shared T v
  swap
  · unfold chainCharge; rw [if_neg s]; exact le.trans old
  by_cases m : Marked T C v ∧ Chained g C v
  · -- no extra half
    have e : valN (pairG T C) (openC T C G) (fun v => v ∈ C ∧ Marked T C v) (Half (pairG T C) (fun v => v ∈ C ∧ Marked T C v) g C) v = (openC T C G).degree v := by
      unfold valN Half
      rw [if_neg (fun q => q.1 ⟨h.1, m.1⟩), if_neg (fun q => q.2.2 m.2), add_zero]
    rw [e]
    unfold chainCharge
    rw [if_pos s]
    refine le_add_right ?_
    split_ifs with o
    · exact (degree_zero fun w (hw : (openC T C G).Adj v w) => hw.2.1 o).le
    · rw [← degree_extraC h.1]; exact degree_mono (fun _ _ (q : (openC T C G).Adj _ _) => q.1) v
  · refine le.trans (old.trans (le_of_eq ?_))
    have e : (Marked T C v ∧ Joined T C v) ↔ (Marked T C v ∧ Joined T C v ∧ ¬Chained g C v) := by tauto
    unfold chainCharge dropCharge twiceCharge
    rw [if_pos s]
    by_cases o : Out T C v
    · rw [if_pos ⟨s, o⟩, if_pos o, zero_add]; simp only [e, if_pos s]
    · rw [if_neg (fun q => o q.2), if_neg o]; simp only [e, if_pos s]

/-- **Section 3 of 045c with unavailable candidates and the chain saving.** -/
theorem charge_chain (hg : LeafMap T g) (hT : ∀ t ∈ T, G.IsClique t)
    (hL : FlatBudget.Linear T) (hF : Flat T) (hC : ∀ t ∈ T, (t ∩ C).card = 1 ∨ (t ∩ C).card = 2)
    (hodd : ∀ k B v, OddCycles.IsOddCycle T k B v → ∃ i, v i ∉ C) (unc : GraphUncolourable G T) :
    2 ≤ ∑ v ∈ C with Covered T v, chainCharge G T g C v := by
  have col : (pairG T C).Colorable 2 := by
    by_contra hc
    obtain ⟨k, k1, od, v, vi, adj⟩ := odd_ring hc
    choose n vC vC' B hB l r using adj
    have : NeZero k := ⟨by omega⟩
    have two : (1 : ZMod k) + 1 ≠ 0 := by
      intro h
      have h : ((2 : ℕ) : ZMod k) = 0 := by push_cast; rw [← h]; norm_num
      rw [ZMod.natCast_eq_zero_iff] at h
      have := Nat.le_of_dvd (by norm_num) h
      obtain ⟨m, hm⟩ := od; omega
    obtain ⟨i, hi⟩ := hodd k B v ⟨k1, od, fun i j e => by
      by_contra ne
      have a : v j = v (i + 1) := (third hC (hB i) (e ▸ l j) (l i) (r i) (vC j) (vC i) (vC' i) (vi.ne (Ne.symm ne)) (n i).symm)
      have b : v i = v (j + 1) := (third hC (hB j) (e ▸ l i) (l j) (r j) (vC i) (vC j) (vC' j) (vi.ne ne) (n j).symm)
      have a := vi a; have b := vi b
      rw [a, add_assoc] at b
      exact two (by simpa using b), vi, hB, l, r⟩
    exact hi (vC i)
  obtain ⟨c⟩ := col
  have d2 : ∀ v, (pairG T C).degree v ≤ 2 := fun v => by
    by_cases hv : v ∈ C
    · have : (through T v).card ≤ 2 := hF v
      by_cases m : Marked T C v
      · have := degree_marked hL hC hv m; omega
      · rw [degree_unmarked hL hC hv m]; exact this
    · rw [degree_zero (K := pairG T C) fun w hw => hv hw.2.1]; exact Nat.zero_le _
  have d1 : ∀ v, v ∈ C ∧ Marked T C v → (pairG T C).degree v ≤ 1 := fun v h => by
    have := degree_marked hL hC h.1 h.2; have : (through T v).card ≤ 2 := hF v; omega
  have two_of : ∀ {x y z : V}, (pairG T C).Adj x y → (pairG T C).Adj x z → y ≠ z → 2 ≤ (pairG T C).degree x := fun {x y z} h1 h2 n => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_pair n]
    refine Finset.card_le_card fun w hw => (SimpleGraph.mem_neighborFinset _ _ _).2 ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have p := paths_need (K := pairG T C) (X := openC T C G) (mk := fun v => v ∈ C ∧ Marked T C v) (P := Half (pairG T C) (fun v => v ∈ C ∧ Marked T C v) g C)
    (c := fun v => decide (c v = 0)) d2 d1
    (fun u v h => by
      have := c.valid h
      revert this; generalize c u = p; generalize c v = q; revert p q; decide)
    (fun u v hu uv e dv h => by
      have flip : ∀ {a b}, (pairG T C).Adj a b → decide (c a = 0) ≠ decide (c b = 0) := fun h => by
        have := c.valid h
        revert this; generalize c _ = p; generalize c _ = q; revert p q; decide
      obtain ⟨a, dv1, b⟩ := two_missing d2 uv e (d1 u hu) dv
      refine ⟨?_, ?_⟩
      · obtain ⟨w, hw⟩ := Finset.card_pos.1 (show 0 < ((pairG T C).neighborFinset u).card by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega)
        rw [SimpleGraph.mem_neighborFinset] at hw
        refine ⟨w, hw, ?_⟩
        by_cases wv : w = v
        · subst wv
          rcases h with h | h
          · exact Or.inl h.1
          · exact absurd h.2 (flip hw)
        · exact Or.inr (b w ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hw).symm.trans e) hw.ne' wv)
      · rintro ⟨x, f, hgf, xC, fC⟩
        obtain ⟨su, xu, fx, ⟨A, hA, uA, xA, fA⟩, B, hB, xB, fB, D, hD, DB, fD, priv⟩ := hg u x f hgf
        have e1 : (pairG T C).Adj u x := ⟨xu.symm, hu.1, xC, A, hA, uA, xA⟩
        have e2 : (pairG T C).Adj x f := ⟨fx.symm, xC, fC, B, hB, xB, fB⟩
        have uf : u ≠ f := fun q => fA (q ▸ uA)
        have col1 : decide (c u = 0) = decide (c f = 0) := by
          have a := flip e1; have b := flip e2
          revert a b; generalize decide (c u = 0) = p; generalize decide (c x = 0) = q; generalize decide (c f = 0) = r; revert p q r; decide
        have cf : (pairG T C).connectedComponentMk f = (pairG T C).connectedComponentMk v :=
          (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj e2).symm.trans
            ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj e1).symm.trans e)
        have sf : (through T f).card = 2 := le_antisymm (hF f) (FlatBudget.shared_iff.1 ⟨D, hD, B, hB, DB, fD, fB⟩)
        by_cases fv : f = v
        · subst fv
          have nm : ¬(f ∈ C ∧ Marked T C f) := by
            rcases h with h | h
            · exact absurd col1 h.2
            · exact h.1
          have := degree_unmarked hL hC fC fun m => nm ⟨fC, m⟩
          omega
        · have df := b f cf uf.symm fv
          have nm : ¬Marked T C f := fun m => by have := d1 f ⟨fC, m⟩; omega
          -- the other candidate in the base of the leaf
          obtain ⟨w, wD, wC, wf⟩ : ∃ w ∈ D, w ∈ C ∧ w ≠ f := by
            by_contra q; push Not at q
            exact nm ⟨D, hD, fD, q⟩
          have e3 : (pairG T C).Adj f w := ⟨wf.symm, fC, wC, D, hD, fD, wD⟩
          have ns := priv w wD wf
          have cw : (through T w).card ≤ 1 := by
            rw [FlatBudget.shared_iff] at ns; omega
          have dw : (pairG T C).degree w ≤ 1 := by
            by_cases m : Marked T C w
            · have := degree_marked hL hC wC m; omega
            · rw [degree_unmarked hL hC wC m]; exact cw
          have wu : w ≠ u := fun q => ns (q ▸ su)
          have wv : w = v := by
            by_contra q
            have := b w ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj e3).symm.trans cf) wu q
            omega
          subst wv
          have mw : w ∈ C ∧ Marked T C w := by
            rcases h with h | h
            · exact h.1
            · exact absurd (col1.symm.trans h.2) (flip e3)
          have := degree_marked hL hC wC mw.2
          omega)
    (fun S h1 h2 => by
      by_contra no
      push Not at no
      have out : ∀ u ∈ S, ¬Out T C u := by
        rintro u uS ⟨uC, B, hB, uB, z, zB, zC, zu, mz⟩
        exact (h2 u z ⟨zu.symm, uC, zC, B, hB, uB, zB⟩).1 uS (h1 z ⟨zC, mz⟩)
      obtain ⟨A, hA, miss⟩ := unc {v | v ∈ S ∧ v ∈ C ∧ Covered T v} (by
        rintro u ⟨uS, uC, cu⟩ v ⟨vS, vC, cv⟩ h
        by_cases e : ∃ A ∈ T, u ∈ A ∧ v ∈ A
        · exact (h2 u v ⟨h.ne, uC, vC, e⟩).1 uS vS
        · push Not at e
          exact no u uS v vS ⟨⟨⟨⟨h, e⟩, cu, cv⟩, uC, vC⟩, out u uS, out v vS⟩)
      rcases hC A hA with h | h
      · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h
        have vm : v ∈ A ∩ C := by rw [hv]; simp
        obtain ⟨vA, vC⟩ := Finset.mem_inter.1 vm
        refine miss v vA ⟨h1 v ⟨vC, A, hA, vA, fun w wA wC => ?_⟩, vC, A, hA, vA⟩
        have : w ∈ A ∩ C := Finset.mem_inter.2 ⟨wA, wC⟩
        rw [hv] at this; exact Finset.mem_singleton.1 this
      · obtain ⟨u, v, uv, e⟩ := Finset.card_eq_two.1 h
        have um : u ∈ A ∩ C := by rw [e]; simp
        have vm : v ∈ A ∩ C := by rw [e]; simp
        obtain ⟨uA, uC⟩ := Finset.mem_inter.1 um
        obtain ⟨vA, vC⟩ := Finset.mem_inter.1 vm
        have := h2 u v ⟨uv, uC, vC, A, hA, uA, vA⟩
        by_cases uS : u ∈ S
        · exact miss u uA ⟨uS, uC, A, hA, uA⟩
        · exact miss v vA ⟨by by_contra vS; exact uS (this.2 vS), vC, A, hA, vA⟩)
  refine p.trans ((Finset.sum_le_sum fun v _ => valN_le hL hC hF v).trans (le_of_eq ?_))
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext v; simp) fun _ _ => rfl
end

end ExcludedRows
