import DenseFifteen.Statement

/-!
# At most 11, 13, 15 centres among 9, 10, 11 bases, and the ten bases with 13 centres

A base with few centres is removed (`erase_inner`).  Ten bases with 13 centres: the degrees are 2 (four times) and 3 (six times), and two bases of degree
2 have no common ray (else eight bases with ten centres remain), so the classification of 046c applies; only the graph of 046d has a placement.
-/

open scoped InnerProductSpace

namespace DenseFifteen

open Classical TriangleRules SinksCandidates
open NoFourfold (Shared through)
open FlatBudget (Flat numShared mem_through shared_iff)
open FourLoose (home Mates tenBases no_three ends centres centres_orth graph_zero ends_joined tenBases_mates OneParameter)
open SixCycles (Joined)
open SharedOnce (Thin nb mem_nb)

variable {V : Type} [Fintype V] {x : V → E} {T S : Finset (Finset V)}

/-- All centres have their bases in the list. -/
lemma inner_self : (inner T T).card = numShared T := by
  unfold numShared; congr 1; ext v
  simp only [mem_inner, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.1, fun h => ⟨h, Finset.filter_subset _ _⟩⟩

section
variable (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : Flat T) (hS : S ⊆ T)
include hx hT hF hS

lemma erase_inner {A : Finset V} (hA : A ∈ S) : (inner T (S.erase A)).card + (nb (GB V) S A).card = (inner T S).card := by
  have e := sum_erase (H := GB V) hA
  rw [handshake hx hT hF hS, handshake hx hT hF ((Finset.erase_subset A S).trans hS)] at e
  omega

lemma low {k : ℕ} (h : 2 * (inner T S).card < (k + 1) * S.card) : ∃ A ∈ S, (nb (GB V) S A).card ≤ k := by
  by_contra hc
  push Not at hc
  have := Finset.card_nsmul_le_sum S (fun A => (nb (GB V) S A).card) (k + 1) fun A hA => hc A hA
  rw [handshake hx hT hF hS, smul_eq_mul, mul_comm] at this; omega

/-- With at most `k` neighbours for some base the bound for one base less gives a bound. -/
lemma step {k m n : ℕ} (hn : S.card = n + 1) (h : ∀ S' ⊆ T, S'.card = n → (inner T S').card ≤ m) (h' : 2 * (inner T S).card < (k + 1) * (n + 1)) :
    ∃ A ∈ S, (nb (GB V) S A).card ≤ k ∧ (inner T S).card ≤ m + (nb (GB V) S A).card := by
  obtain ⟨A, hA, h1⟩ := low hx hT hF hS (k := k) (by rw [hn]; exact h')
  have := erase_inner hx hT hF hS hA
  have := h _ ((Finset.erase_subset A S).trans hS) (by rw [Finset.card_erase_of_mem hA, hn]; rfl)
  exact ⟨A, hA, h1, by omega⟩

theorem nine (h : S.card = 9) : (inner T S).card ≤ 11 := by
  have h1 := six hx hT hF hS
  have h2 := no_nine hx hT hF hS h
  rw [h] at h1
  by_contra c
  have := Nat.pow_le_pow_left (show 13 ≤ (inner T S).card by omega) 2
  omega

omit hS in
theorem ten : ∀ S ⊆ T, S.card = 10 → (inner T S).card ≤ 13 := by
  intro S hS h
  have h1 := six hx hT hF hS
  rw [h] at h1
  have h15 : (inner T S).card ≤ 15 := by
    by_contra c
    have := Nat.pow_le_pow_left (show 16 ≤ (inner T S).card by omega) 2
    omega
  by_contra c
  rcases Nat.lt_or_ge (inner T S).card 15 with l | l
  · obtain ⟨A, _, a1, a2⟩ := step hx hT hF hS (k := 2) h (fun S' h' => nine hx hT hF h') (by omega)
    omega
  · obtain ⟨A, _, a1, a2⟩ := step hx hT hF hS (k := 3) h (fun S' h' => nine hx hT hF h') (by omega)
    omega

omit hS in
theorem eleven : ∀ S ⊆ T, S.card = 11 → (inner T S).card ≤ 15 := by
  intro S hS h
  have h1 := six hx hT hF hS
  rw [h] at h1
  have h17 : (inner T S).card ≤ 17 := by
    by_contra c
    have := Nat.pow_le_pow_left (show 18 ≤ (inner T S).card by omega) 2
    omega
  by_contra c
  rcases Nat.lt_or_ge (inner T S).card 17 with l | l
  · obtain ⟨A, _, a1, a2⟩ := step hx hT hF hS (k := 2) h (ten hx hT hF) (by omega)
    omega
  · obtain ⟨A, _, a1, a2⟩ := step hx hT hF hS (k := 3) h (ten hx hT hF) (by omega)
    omega

/-- **Ten bases with 13 centres** have the graph of 046d. -/
theorem shape_ten (h : S.card = 10) (h13 : (inner T S).card = 13) :
    ∃ B : Fin 10 → Finset V, Function.Injective B ∧ (∀ t, (∃ i, B i = t) ↔ t ∈ S) ∧ ∀ i j, i ≠ j → ((B i ∩ B j).Nonempty ↔ Joined 0 i j) := by
  have sub : ∀ A, S.erase A ⊆ T := fun A => (Finset.erase_subset A S).trans hS
  have d3 : ∀ A ∈ S, (nb (GB V) S A).card ≤ 3 := fun A hA => deg_three hx hT hF hS hA
  have d2 : ∀ A ∈ S, 2 ≤ (nb (GB V) S A).card := fun A hA => by
    have := erase_inner hx hT hF hS hA
    have := nine hx hT hF (sub A) (by rw [Finset.card_erase_of_mem hA, h])
    omega
  set S₃ := S.filter fun A => (nb (GB V) S A).card = 3 with e3
  set S₂ := S.filter fun A => ¬(nb (GB V) S A).card = 3 with e2
  have un : S₃ ∪ S₂ = S := Finset.filter_union_filter_not_eq _ _
  have m2 : ∀ A ∈ S₂, A ∈ S ∧ (nb (GB V) S A).card = 2 := fun A hA => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hA
    have := d3 A h1; have := d2 A h1; exact ⟨h1, by omega⟩
  have c : S₃.card + S₂.card = 10 := by rw [← h]; exact Finset.card_filter_add_card_filter_not _
  have tot : 3 * S₃.card + 2 * S₂.card = 26 := by
    have t3 : ∑ a ∈ S₃, (nb (GB V) S a).card = S₃.card * 3 := by
      rw [Finset.sum_congr rfl fun a ha => (Finset.mem_filter.1 ha).2, Finset.sum_const, smul_eq_mul]
    have t2 : ∑ a ∈ S₂, (nb (GB V) S a).card = S₂.card * 2 := by rw [Finset.sum_congr rfl fun a ha => (m2 a ha).2, Finset.sum_const, smul_eq_mul]
    have t : ∑ a ∈ S₃, (nb (GB V) S a).card + ∑ a ∈ S₂, (nb (GB V) S a).card = ∑ a ∈ S, (nb (GB V) S a).card := Finset.sum_filter_add_sum_filter_not S _ _
    rw [handshake hx hT hF hS, h13] at t; omega
  obtain ⟨g, B, h1, h2, h3⟩ := SixCycles.four_graphs (H := GB V) (S₃ := S₃) (S₂ := S₂) (Finset.disjoint_filter_filter_not _ _ _)
    (by rw [un]; exact Thin.sub (thinT hx hT hF) hS) (by omega) (by omega) (fun A hA => by rw [un]; exact (Finset.mem_filter.1 hA).2)
    (fun A hA => by rw [un]; exact (m2 A hA).2) (fun A hA A' hA' ad => by
      obtain ⟨a1, a2⟩ := m2 A hA
      obtain ⟨b1, b2⟩ := m2 A' hA'
      have q1 := erase_inner hx hT hF hS a1
      have mA : A' ∈ S.erase A := Finset.mem_erase.2 ⟨ad.ne', b1⟩
      have q2 := erase_inner hx hT hF (sub A) mA
      have : nb (GB V) (S.erase A) A' = (nb (GB V) S A').erase A := by ext c; simp only [mem_nb, Finset.mem_erase]; tauto
      rw [this, Finset.card_erase_of_mem (mem_nb.2 ⟨a1, ad.symm⟩), b2] at q2
      exact no_eight hx hT hF ((Finset.erase_subset _ _).trans (sub A)) (by rw [Finset.card_erase_of_mem mA, Finset.card_erase_of_mem a1, h]) (by omega))
  have BS : ∀ t, (∃ i, B i = t) ↔ t ∈ S := fun t => by rw [h2, ← Finset.mem_union, un]
  have Ba : ∀ i j, i ≠ j → ((B i ∩ B j).Nonempty ↔ Joined g i j) := fun i j ij => by
    rw [← h3, gb_adj]
    exact ⟨fun ⟨v, hv⟩ => ⟨h1.ne ij, v, Finset.mem_inter.1 hv⟩, fun ⟨_, v, hv⟩ => ⟨v, Finset.mem_inter.2 hv⟩⟩
  obtain rfl := graph_zero hx hT hF h1 (fun i => hS ((BS _).1 ⟨i, rfl⟩)) Ba
  exact ⟨B, h1, BS, Ba⟩

end

/-- The entry `i` of the list of the ten bases, with the place of the base. -/
lemma tenBases_get : ∀ i : Fin 10, ∀ j ∈ [(tenBases.getD i default).1, (tenBases.getD i default).2.1, (tenBases.getD i default).2.2], (home j).1 = i ∨ (home j).2 = i := by
  decide +kernel

lemma tenBases_get' : ∀ b ∈ tenBases, ∃ i : Fin 10, tenBases.getD i default = b := by
  intro b hb
  simp only [tenBases, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩, ⟨8, rfl⟩, ⟨9, rfl⟩]
lemma tenBases_mem : ∀ i : Fin 10, tenBases.getD i default ∈ tenBases := by decide +kernel

/-- **The seventeen rays** of the ten bases. -/
theorem active (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : Flat T) {B : Fin 10 → Finset V} (Bi : Function.Injective B) (BT : ∀ i, B i ∈ T)
    (Ba : ∀ i j, i ≠ j → ((B i ∩ B j).Nonempty ↔ Joined 0 i j)) :
    ∃ X : Fin 17 → V, Function.Injective X ∧ (∀ i, X i ∈ B (home i).1 ∧ X i ∈ B (home i).2) ∧
      ∀ i : Fin 10, B i = {X (tenBases.getD i default).1, X (tenBases.getD i default).2.1, X (tenBases.getD i default).2.2} := by
  obtain ⟨r, ri, hr⟩ := centres hF Bi BT Ba
  have pr : ∀ i : Fin 10, ∀ k l : Fin 13, k ≠ l → r k ∈ B i → r l ∈ B i → ∃ v ∈ B i, v ≠ r k ∧ v ≠ r l := fun i k l kl hk hl => by
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < (((B i).erase (r k)).erase (r l)).card by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨ri.ne kl.symm, hl⟩), Finset.card_erase_of_mem hk, (hT _ (BT i)).card_eq]; norm_num)
    simp only [Finset.mem_erase] at hv
    exact ⟨v, hv.2.2, hv.2.1, hv.1⟩
  obtain ⟨p6, m6, a6, b6⟩ := pr 6 5 6 (by decide) ((hr _ _).2 (by decide)) ((hr _ _).2 (by decide))
  obtain ⟨p7, m7, a7, b7⟩ := pr 7 7 8 (by decide) ((hr _ _).2 (by decide)) ((hr _ _).2 (by decide))
  obtain ⟨p8, m8, a8, b8⟩ := pr 8 9 10 (by decide) ((hr _ _).2 (by decide)) ((hr _ _).2 (by decide))
  obtain ⟨p9, m9, a9, b9⟩ := pr 9 11 12 (by decide) ((hr _ _).2 (by decide)) ((hr _ _).2 (by decide))
  have two : ∀ {v i j k}, v ∈ B i → v ∈ B j → v ∈ B k → i ≠ j → i ≠ k → j ≠ k → False := fun h1 h2 h3 n1 n2 n3 =>
    no_three hF (BT _) (BT _) (BT _) (Bi.ne n1) (Bi.ne n2) (Bi.ne n3) h1 h2 h3
  have nc : ∀ (i : Fin 10) (v : V) (a b : Fin 13), v ∈ B i → v ≠ r a → v ≠ r b → (∀ k, k = a ∨ k = b ∨ ((ends 0 k).1 ≠ i ∧ (ends 0 k).2 ≠ i)) → ∀ k, v ≠ r k := by
    rintro i v a b hv va vb h k rfl
    rcases h k with rfl | rfl | ⟨h1, h2⟩
    · exact va rfl
    · exact vb rfl
    · exact two ((hr k _).2 (Or.inl rfl)) ((hr k _).2 (Or.inr rfl)) hv (ends_joined 0 k).1 h1 h2
  have n6 := nc 6 p6 5 6 m6 a6 b6 (by decide +kernel)
  have n7 := nc 7 p7 7 8 m7 a7 b7 (by decide +kernel)
  have n8 := nc 8 p8 9 10 m8 a8 b8 (by decide +kernel)
  have n9 := nc 9 p9 11 12 m9 a9 b9 (by decide +kernel)
  have sep : ∀ {i j : Fin 10} {v w}, v ∈ B i → w ∈ B j → i ≠ j → ¬Joined 0 i j → v ≠ w := fun {i j v w} hv hw ij nj e =>
    nj ((Ba i j ij).1 ⟨v, Finset.mem_inter.2 ⟨hv, e ▸ hw⟩⟩)
  let X : Fin 17 → V := Fin.append r ![p6, p7, p8, p9]
  have X1 : ∀ k : Fin 13, X (Fin.castAdd 4 k) = r k := fun k => Fin.append_left _ _ _
  have X2 : ∀ k : Fin 4, X (Fin.natAdd 13 k) = ![p6, p7, p8, p9] k := fun k => Fin.append_right _ _ _
  have Xi : Function.Injective X := by
    have np : ∀ k l, ![p6, p7, p8, p9] k ≠ r l := fun k l => by fin_cases k <;> simp [n6 l, n7 l, n8 l, n9 l]
    have pp : Function.Injective ![p6, p7, p8, p9] := by
      have q1 := sep m6 m7 (by decide) (by decide); have q2 := sep m6 m8 (by decide) (by decide); have q3 := sep m6 m9 (by decide) (by decide)
      have q4 := sep m7 m8 (by decide) (by decide); have q5 := sep m7 m9 (by decide) (by decide); have q6 := sep m8 m9 (by decide) (by decide)
      intro k l h
      fin_cases k <;> fin_cases l <;> first | rfl | (simp at h; first | exact absurd h q1 | exact absurd h q2 | exact absurd h q3 | exact absurd h q4 | exact absurd h q5 | exact absurd h q6 | exact absurd h.symm q1 | exact absurd h.symm q2 | exact absurd h.symm q3 | exact absurd h.symm q4 | exact absurd h.symm q5 | exact absurd h.symm q6)
    intro k l
    refine Fin.addCases (m := 13) (n := 4) (motive := fun k => X k = X l → k = l) (fun k => ?_) (fun k => ?_) k <;>
      refine Fin.addCases (m := 13) (n := 4) (motive := fun l => X _ = X l → _ = l) (fun l => ?_) (fun l => ?_) l <;> intro h
    · rw [X1, X1] at h; rw [ri h]
    · rw [X1, X2] at h; exact absurd h.symm (np _ _)
    · rw [X2, X1] at h; exact absurd h (np _ _)
    · rw [X2, X2] at h; rw [pp h]
  have Xh : ∀ i, X i ∈ B (home i).1 ∧ X i ∈ B (home i).2 := by
    intro i
    refine Fin.addCases (m := 13) (n := 4) (motive := fun i => X i ∈ B (home i).1 ∧ X i ∈ B (home i).2) (fun k => ?_) (fun k => ?_) i
    · rw [X1]
      have : ∀ k : Fin 13, (home (Fin.castAdd 4 k)).1 = (ends 0 k).1 ∧ (home (Fin.castAdd 4 k)).2 = (ends 0 k).2 := by decide +kernel
      rw [(this k).1, (this k).2]
      exact ⟨(hr k _).2 (Or.inl rfl), (hr k _).2 (Or.inr rfl)⟩
    · rw [X2]
      fin_cases k
      · exact ⟨m6, m6⟩
      · exact ⟨m7, m7⟩
      · exact ⟨m8, m8⟩
      · exact ⟨m9, m9⟩
  refine ⟨X, Xi, Xh, fun i => ?_⟩
  obtain ⟨k1, k2, k3⟩ := tenBases_mates _ (tenBases_mem i)
  have inB : ∀ j ∈ [(tenBases.getD i default).1, (tenBases.getD i default).2.1, (tenBases.getD i default).2.2], X j ∈ B i := fun j hj => by
    rcases tenBases_get i j hj with e | e
    · exact e ▸ (Xh j).1
    · exact e ▸ (Xh j).2
  symm
  refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by
    rw [(hT _ (BT i)).card_eq, Finset.card_insert_of_notMem (by rw [Finset.mem_insert, Finset.mem_singleton]; exact fun h => h.elim (Xi.ne k1.1) (Xi.ne k2.1)), Finset.card_pair (Xi.ne k3.1)] <;> norm_num)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> exact inB _ (by simp)

/-- Active rays with a common base are at a right angle. -/
lemma active_orth (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) {B : Fin 10 → Finset V} (BT : ∀ i, B i ∈ T) {X : Fin 17 → V} (Xi : Function.Injective X)
    (Xh : ∀ i, X i ∈ B (home i).1 ∧ X i ∈ B (home i).2) {i j : Fin 17} (m : Mates i j) : ⟪x (X i), x (X j)⟫_ℝ = 0 := by
  obtain ⟨ij, h⟩ := m
  obtain ⟨t, t1, t2⟩ : ∃ t, X i ∈ B t ∧ X j ∈ B t := by
    rcases h with h | h | h | h
    · exact ⟨_, (Xh i).1, h ▸ (Xh j).1⟩
    · exact ⟨_, (Xh i).1, h ▸ (Xh j).2⟩
    · exact ⟨_, (Xh i).2, h ▸ (Xh j).1⟩
    · exact ⟨_, (Xh i).2, h ▸ (Xh j).2⟩
  exact ((hT _ (BT t)).isClique t1 t2 (Xi.ne ij)).2

/-- **Equality on ten bases.** -/
theorem equal_ten : EqualTen := by
  intro V _ x T hx hT hF h10 h13
  obtain ⟨B, Bi, BS, Ba⟩ := shape_ten hx hT hF subset_rfl h10 (inner_self.trans h13)
  obtain ⟨X, Xi, -, tr⟩ := active hT hF Bi (fun i => (BS _).1 ⟨i, rfl⟩) Ba
  refine ⟨X, Xi, ?_⟩
  ext t
  rw [← BS, List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨i, e⟩ => ⟨_, tenBases_mem i, e ▸ (tr i).symm⟩, fun ⟨b, hb, e⟩ => by
    obtain ⟨i, rfl⟩ := tenBases_get' b hb
    exact ⟨i, (tr i).trans e⟩⟩

end DenseFifteen
