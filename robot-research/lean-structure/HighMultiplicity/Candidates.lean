import HighMultiplicity.Forks
import HighMultiplicity.Statement
import SharedOnce.Cand

/-! # The candidate charge for any multiplicities (section 4 of 046f), for bases -/

open Classical TriangleRules
open NoFourfold (Covered Shared through)
open FlatBudget (extraGraph sharedIn mem_through)
open SharedOnce (pairG extraC Marked Joined rivals twiceCharge third degree_pair degree_marked degree_unmarked degree_extraC degree_zero)

namespace HighMultiplicity

section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {C : Finset V}
  (hL : FlatBudget.Linear T) (hC : ∀ t ∈ T, (t ∩ C).card = 1 ∨ (t ∩ C).card = 2)

/-- The charge of the graph theorem is at most the charge of the text. -/
lemma fork_le (v : V) : fork (pairG T C) (extraC G T C) (mult T) (fun v => v ∈ C ∧ Marked T C v) v ≤
    if v ∈ C ∧ Covered T v then charges G T C v else 0 := by
  by_cases h : v ∈ C ∧ Covered T v
  swap
  · have no : ∀ w, ¬(pairG T C).Adj v w := fun w hw => h ⟨hw.2.1, by obtain ⟨A, hA, vA, -⟩ := hw.2.2.2; exact ⟨A, hA, vA⟩⟩
    have b : (extraC G T C).degree v = 0 := degree_zero fun w hw => h ⟨hw.2.1, hw.1.2.1⟩
    have c : company (pairG T C) (mult T) v = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun w _ hw => no w hw.1)
    unfold fork extraPay
    rw [b, c]; split_ifs <;> omega
  rw [ite_eq_left h]
  obtain ⟨hv, cv⟩ := h
  have t1 : 1 ≤ mult T v := FlatBudget.covered_iff.1 cv
  have sh : Shared T v ↔ 2 ≤ mult T v := FlatBudget.shared_iff
  unfold fork charges extraPay
  rw [degree_extraC hv]
  by_cases h3 : 3 ≤ mult T v
  · rw [ite_eq_right (by omega), ite_eq_left h3, ite_eq_left h3]
    refine Nat.add_le_add_left (Finset.card_le_card fun w hw => ?_) _
    obtain ⟨-, ⟨n, -, wC, A, hA, vA, wA⟩, s⟩ := Finset.mem_filter.1 hw
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, wC, n.symm, FlatBudget.shared_iff.2 s, A, hA, vA, wA⟩
  rw [ite_eq_right h3, ite_eq_right h3]
  unfold twiceCharge
  by_cases s : Shared T v
  · rw [ite_eq_right (by have := sh.1 s; omega), ite_eq_left s]
    refine Nat.add_le_add_left ?_ _
    by_cases p : mult T v = 2 ∧ (v ∈ C ∧ Marked T C v) ∧ 1 ≤ company (pairG T C) (mult T) v
    · rw [ite_eq_left p, ite_eq_left]
      obtain ⟨-, ⟨-, m⟩, c⟩ := p
      obtain ⟨w, hw⟩ := Finset.card_pos.1 c
      obtain ⟨-, ⟨n, -, wC, A, hA, vA, wA⟩, s⟩ := Finset.mem_filter.1 hw
      exact ⟨m, A, hA, vA, w, wA, wC, n.symm, FlatBudget.shared_iff.2 s⟩
    · rw [ite_eq_right p]; exact Nat.zero_le _
  · have r1 : mult T v ≤ 1 := by by_contra h; exact s (sh.2 (by omega))
    rw [ite_eq_right s, ite_eq_right (fun h => by omega : ¬(mult T v = 2 ∧ _)), add_zero]
    by_cases m : Marked T C v
    · rw [ite_eq_right fun h => h.2 ⟨hv, m⟩, ite_eq_left m]
    · rw [ite_eq_left ⟨r1, fun h => m h.2⟩, ite_eq_right m]

end

/-- **Section 4 of 046f.** -/
theorem branching : BranchingCharge := by
  intro V _ G T C hT hL hC hodd unc
  have col : (pairG T C).Colorable 2 := by
    by_contra hc
    obtain ⟨k, k1, od, v, vi, adj⟩ := SharedOnce.odd_ring hc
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
  have p := forks (K := pairG T C) (X := extraC G T C) (r := mult T) (mk := fun v => v ∈ C ∧ Marked T C v) (c := fun v => decide (c v = 0))
    (fun v => by
      by_cases hv : v ∈ C
      · rw [degree_pair hL hC hv]; exact Finset.card_filter_le _ _
      · rw [degree_zero (K := pairG T C) fun w hw => hv hw.2.1]; exact Nat.zero_le _)
    (fun v h => degree_marked hL hC h.1 h.2)
    (fun u v h => by
      have := c.valid h
      revert this; generalize c u = p; generalize c v = q; revert p q; decide)
    (fun S h1 h2 => by
      by_contra no
      push Not at no
      obtain ⟨A, hA, miss⟩ := unc {v | v ∈ S ∧ v ∈ C ∧ Covered T v} (by
        rintro u ⟨uS, uC, cu⟩ v ⟨vS, vC, cv⟩ h
        by_cases e : ∃ A ∈ T, u ∈ A ∧ v ∈ A
        · exact (h2 u v ⟨h.ne, uC, vC, e⟩).1 uS vS
        · push Not at e
          exact no u uS v vS ⟨⟨⟨h, e⟩, cu, cv⟩, uC, vC⟩)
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
  refine p.trans ((Finset.sum_le_sum fun v _ => fork_le v).trans (le_of_eq ?_))
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext v; simp) fun _ _ => rfl

end HighMultiplicity
