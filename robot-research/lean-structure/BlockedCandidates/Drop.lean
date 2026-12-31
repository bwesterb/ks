import BlockedCandidates.Statement

/-!
# Discarding the extra pairs at a candidate that is not available (section 1), without geometry

`Out T C v`: `v` is a candidate and shares a base with a candidate `z` that is the only candidate of some other base.  A choice of one candidate in every base
takes `z`, hence never `v`; so all extra pairs at `v` can be left out.  `charge_drop`: the theorem of 045c (`SharedOnce.charge`) with these pairs left out.
The proof is that of `SharedOnce.charge`, with a smaller graph of extra pairs.
-/

open Classical TriangleRules
open NoFourfold (Covered Shared through)
open FlatBudget (extraGraph Flat mem_through)

namespace BlockedCandidates

open SharedOnce

section
variable {V : Type} (T : Finset (Finset V)) (C : Finset V)

/-- `v` is a candidate that no choice can take: a mate is a candidate and the only one of some base. -/
def Out (v : V) : Prop := v ∈ C ∧ ∃ B ∈ T, v ∈ B ∧ ∃ z ∈ B, z ∈ C ∧ z ≠ v ∧ Marked T C z

/-- Two candidates that are an extra pair, both available. -/
noncomputable def openC [Fintype V] (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := (extraC G T C).Adj u v ∧ ¬Out T C u ∧ ¬Out T C v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun v h => (extraC G T C).loopless.irrefl v h.1⟩

/-- Twice the charge with the pairs at `v` left out if `v` is not available. -/
noncomputable def dropCharge [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  if Shared T v ∧ Out T C v then (if Marked T C v ∧ Joined T C v then 1 else 0) else twiceCharge G T C v
end

lemma degree_mono {V : Type} [Fintype V] {X Y : SimpleGraph V} (h : ∀ u v, X.Adj u v → Y.Adj u v) (v : V) : X.degree v ≤ Y.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card fun w hw => (SimpleGraph.mem_neighborFinset _ _ _).2 (h _ _ ((SimpleGraph.mem_neighborFinset _ _ _).1 hw))

lemma val_mono {V : Type} [Fintype V] {K X Y : SimpleGraph V} {mk : V → Prop} {v : V} (h : X.degree v ≤ Y.degree v) : val K X mk v ≤ val K Y mk v := by
  unfold val; split_ifs <;> omega

/-- The empty graph. -/
lemma val_zero {V : Type} [Fintype V] {K X : SimpleGraph V} {mk : V → Prop} {v : V} (h : X.degree v = 0) : val K X mk v ≤ val K ⊥ mk v := by
  refine val_mono ?_; rw [h]; exact Nat.zero_le _

section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {C : Finset V}

lemma drop_le (hL : FlatBudget.Linear T) (hC : ∀ t ∈ T, (t ∩ C).card = 1 ∨ (t ∩ C).card = 2) (hF : Flat T) (v : V) :
    val (pairG T C) (openC T C G) (fun v => v ∈ C ∧ Marked T C v) v ≤ if v ∈ C ∧ Covered T v then dropCharge T C G v else 0 := by
  by_cases o : Shared T v ∧ Out T C v
  swap
  · unfold dropCharge; rw [if_neg o]
    exact (val_mono (Y := extraC G T C) (degree_mono (fun _ _ (h : (openC T C G).Adj _ _) => h.1) v)).trans (val_le hL hC hF v)
  have z : (openC T C G).degree v = 0 := degree_zero fun w hw => hw.2.1 o.2
  have b := (val_zero z).trans (val_mono (X := ⊥) (Y := extraC (⊥ : SimpleGraph V) T C) (K := pairG T C) (mk := fun v => v ∈ C ∧ Marked T C v) (v := v)
    (degree_mono (fun _ _ h => absurd h (by simp)) v))
  refine b.trans ((val_le hL hC hF v).trans ?_)
  split_ifs with h
  · unfold dropCharge twiceCharge
    rw [if_pos o, if_pos o.1]
    have : rivals (⊥ : SimpleGraph V) T C v = 0 := by
      unfold rivals; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ hw; exact hw.1.1
    rw [this, zero_add]
  · exact le_rfl
end

/-- **Section 3 of 045c with unavailable candidates.** -/
theorem charge_drop {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) (C : Finset V) (hT : ∀ t ∈ T, G.IsClique t)
    (hL : FlatBudget.Linear T) (hF : Flat T) (hC : ∀ t ∈ T, (t ∩ C).card = 1 ∨ (t ∩ C).card = 2)
    (hodd : ∀ k B v, OddCycles.IsOddCycle T k B v → ∃ i, v i ∉ C) (unc : GraphUncolourable G T) :
    2 ≤ ∑ v ∈ C with Covered T v, dropCharge T C G v := by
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
  have p := paths (K := pairG T C) (X := openC T C G) (mk := fun v => v ∈ C ∧ Marked T C v) (c := fun v => decide (c v = 0))
    (fun v => by
      by_cases hv : v ∈ C
      · have : (through T v).card ≤ 2 := hF v
        by_cases m : Marked T C v
        · have := degree_marked hL hC hv m; omega
        · rw [degree_unmarked hL hC hv m]; exact this
      · rw [degree_zero (K := pairG T C) fun w hw => hv hw.2.1]; exact Nat.zero_le _)
    (fun v h => by have := degree_marked hL hC h.1 h.2; have : (through T v).card ≤ 2 := hF v; omega)
    (fun u v h => by
      have := c.valid h
      revert this; generalize c u = p; generalize c v = q; revert p q; decide)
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
  refine p.trans ((Finset.sum_le_sum fun v _ => drop_le hL hC hF v).trans (le_of_eq ?_))
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext v; simp) fun _ _ => rfl

end BlockedCandidates
