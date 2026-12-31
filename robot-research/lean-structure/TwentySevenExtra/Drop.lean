import TwentySevenExtra.Paths
import BlockedCandidates.Drop

/-!
# The chain saving (056t, section 2), without geometry

`Spare T C v`: `v` is a candidate and the only one of some base; it lies in a base `A` with a candidate `w`, and `w` in another base `D` with a candidate `y` whose other base has no
other shared ray.  Then `v` need not pay for its mark: `charge_spared`.
-/

open Classical TriangleRules
open NoFourfold (Covered Shared through)
open FlatBudget (extraGraph Flat mem_through)
open SharedOnce BlockedCandidates

namespace TwentySevenExtra

/-- The path `v, w, y` of candidates with `v` marked and `y` in a base without other shared rays. -/
def Spare {V : Type} (T : Finset (Finset V)) (C : Finset V) (v : V) : Prop := v ∈ C ∧ Marked T C v ∧
  ∃ A ∈ T, v ∈ A ∧ ∃ w ∈ A, w ∈ C ∧ w ≠ v ∧ ∃ D ∈ T, D ≠ A ∧ w ∈ D ∧ ∃ y ∈ D, y ∈ C ∧ y ≠ w ∧
    ∃ F ∈ T, F ≠ D ∧ y ∈ F ∧ ∀ u ∈ F, u ≠ y → ¬Shared T u

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {C : Finset V}

lemma spare_end (hL : FlatBudget.Linear T) (hF : Flat T) (hC : ∀ t ∈ T, (t ∩ C).card = 1 ∨ (t ∩ C).card = 2) {v : V} (h : Spare T C v) {c : V → Bool}
    (hc : ∀ u v, (pairG T C).Adj u v → c u ≠ c v) : (v ∈ C ∧ Marked T C v) ∧ ∃ y, y ≠ v ∧
      (pairG T C).connectedComponentMk y = (pairG T C).connectedComponentMk v ∧ (pairG T C).degree y ≤ 1 ∧
      (((y ∈ C ∧ Marked T C y) ∧ c y = c v) ∨ (¬(y ∈ C ∧ Marked T C y) ∧ c y ≠ c v)) := by
  obtain ⟨vC, mv, A, hA, vA, w, wA, wC, wv, D, hD, DA, wD, y, yD, yC, yw, F, hF', FD, yF, pr⟩ := h
  refine ⟨⟨vC, mv⟩, ?_⟩
  have a1 : (pairG T C).Adj v w := ⟨wv.symm, vC, wC, A, hA, vA, wA⟩
  have a2 : (pairG T C).Adj w y := ⟨yw.symm, wC, yC, D, hD, wD, yD⟩
  have yA : y ∉ A := fun h => DA (hL.eq hD hA yw yD wD h wA)
  have col : c y = c v := by
    have := hc _ _ a1; have := hc _ _ a2
    generalize c v = p at *; generalize c w = q at *; generalize c y = r at *
    revert p q r; decide
  have co : (pairG T C).connectedComponentMk y = (pairG T C).connectedComponentMk v :=
    ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj a1).trans (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj a2)).symm
  by_cases my : Marked T C y
  · refine ⟨y, fun h => yA (h ▸ vA), co, ?_, Or.inl ⟨⟨yC, my⟩, col⟩⟩
    have := degree_marked hL hC yC my; have : (through T y).card ≤ 2 := hF y; omega
  obtain ⟨e, eF, eC, ey⟩ : ∃ e ∈ F, e ∈ C ∧ e ≠ y := by
    by_contra n; push Not at n
    exact my ⟨F, hF', yF, fun w hw hC => n w hw hC⟩
  have a3 : (pairG T C).Adj y e := ⟨ey.symm, yC, eC, F, hF', yF, eF⟩
  have pe := pr e eF ey
  have only : ∀ B ∈ T, e ∈ B → B = F := fun B hB h => by
    by_contra n; exact pe ⟨B, hB, F, hF', n, h, eF⟩
  have me : ¬Marked T C e := fun ⟨B, hB, eB, h⟩ => by
    obtain rfl := only B hB eB
    exact ey (h y yF yC).symm
  refine ⟨e, fun h => ?_, (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj a3).symm.trans co, ?_, Or.inr ⟨fun h => me h.2, ?_⟩⟩
  · subst h; exact yA (only A hA vA ▸ yF)
  · rw [degree_unmarked hL hC eC me]
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    rw [only a (mem_through.1 ha).1 (mem_through.1 ha).2, only b (mem_through.1 hb).1 (mem_through.1 hb).2]
  · rw [← col]; exact (hc _ _ a3).symm

lemma spare_le (hL : FlatBudget.Linear T) (hC : ∀ t ∈ T, (t ∩ C).card = 1 ∨ (t ∩ C).card = 2) (hF : Flat T) (v : V) :
    val' (pairG T C) (openC T C G) (fun v => v ∈ C ∧ Marked T C v) (Spare T C) v ≤
      if v ∈ C ∧ Covered T v then dropCharge T C G v - (if Spare T C v then 1 else 0) else 0 := by
  have d := drop_le (G := G) hL hC hF v
  unfold val'
  by_cases h : Spare T C v
  swap
  · simpa [h] using d
  rw [if_pos h, if_pos h]
  obtain ⟨vC, mv, A, hA, vA, w, wA, wC, wv, D, hD, DA, wD, -⟩ := h
  have a1 : (pairG T C).Adj v w := ⟨wv.symm, vC, wC, A, hA, vA, wA⟩
  have good : (w ∈ C ∧ Marked T C w) ∨ (pairG T C).degree w = 2 := by
    by_cases m : Marked T C w
    · exact Or.inl ⟨wC, m⟩
    · right
      rw [degree_unmarked hL hC wC m]
      have : ({A, D} : Finset (Finset V)) ⊆ through T w := fun X hX => by
        rcases Finset.mem_insert.1 hX with rfl | hX
        · exact mem_through.2 ⟨hA, wA⟩
        · rw [Finset.mem_singleton.1 hX]; exact mem_through.2 ⟨hD, wD⟩
      have := Finset.card_le_card this
      rw [Finset.card_pair DA.symm] at this
      have : (through T w).card ≤ 2 := hF w
      omega
  have cv : v ∈ C ∧ Covered T v := ⟨vC, A, hA, vA⟩
  rw [if_pos cv] at d ⊢
  have e : val (pairG T C) (openC T C G) (fun v => v ∈ C ∧ Marked T C v) v = (openC T C G).degree v + 1 := by
    unfold val
    rw [if_neg (fun n => n.1 ⟨vC, mv⟩), if_pos ⟨⟨vC, mv⟩, w, a1, good⟩]
  omega

/-- **Section 3 of 045c with unavailable candidates and spared marks.** -/
theorem charge_spared {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) (C : Finset V) (hT : ∀ t ∈ T, G.IsClique t)
    (hL : FlatBudget.Linear T) (hF : Flat T) (hC : ∀ t ∈ T, (t ∩ C).card = 1 ∨ (t ∩ C).card = 2)
    (hodd : ∀ k B v, OddCycles.IsOddCycle T k B v → ∃ i, v i ∉ C) (unc : GraphUncolourable G T) :
    2 ≤ ∑ v ∈ C with Covered T v, (dropCharge T C G v - if Spare T C v then 1 else 0) := by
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
  have p := paths_spared (hm := Spare T C) (K := pairG T C) (X := openC T C G) (mk := fun v => v ∈ C ∧ Marked T C v) (c := fun v => decide (c v = 0))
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
    (fun v hv => spare_end hL hF hC hv (fun u v h => by
      have := c.valid h
      revert this; generalize c u = p; generalize c v = q; revert p q; decide))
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
  refine p.trans ((Finset.sum_le_sum fun v _ => spare_le hL hC hF v).trans (le_of_eq ?_))
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext v; simp) fun _ _ => rfl

end TwentySevenExtra
