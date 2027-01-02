import FewMarksPair.Main
import DenseStarts.Main
import OneFailure.Pairs
import AnyDeletion.Statement

/-! # What the ordinary rays generate (math-model 107u, section 4) -/

open Classical Finset TriangleRules
open TwoThreefold (bases mul mem_bases)
open LooseFull (kk Loose Full)
open SevenPairs (reached Recovered)

namespace FewMarksPair

/-- The ordinary rays as a set. -/
def ordSet {V : Type} [Fintype V] (x : V → E) : Set V := {v | mul (orthGraph x) v = 2}

/-- **Section 4, a loose base**: if no compatible pair has at most five marks, the ordinary rays generate all rays, or all but the loose base `t`; then the rays of `t` have degree three, their
neighbours outside `t` are three different ordinary rays, and each of these is 1 in every colouring of the rays outside `t`. -/
def LooseRow : Prop := ∀ (V : Type) [Fintype V] (x : V → E), OneCut.RayCritical x → Family (orthGraph x) → looses (orthGraph x) = 1 → fulls (orthGraph x) = 0 → extras (orthGraph x) = 0 →
  #(goodGraph (orthGraph x)).edgeFinset = 0 → reached x (ordSet x) = Set.univ ∨ ∃ t ∈ bases (orthGraph x), Loose (orthGraph x) t ∧ (reached x (ordSet x))ᶜ = t ∧
    (∀ v ∈ t, (orthGraph x).degree v = 3) ∧ ∃ w : V → V, (∀ v ∈ t, w v ∉ t ∧ mul (orthGraph x) (w v) = 2 ∧ (orthGraph x).Adj v (w v)) ∧ (∀ u ∈ t, ∀ v ∈ t, w u = w v → u = v) ∧
      ∀ c : Set V, (∀ v ∈ t, v ∉ c) → (∀ u ∈ c, ∀ v ∈ c, ¬(orthGraph x).Adj u v) → (∀ s ∈ bases (orthGraph x), s ≠ t → ∃ u ∈ s, u ∈ c) → ∀ v ∈ t, w v ∈ c

/-- **The two other rows**: all rays are generated. -/
def OtherRows : Prop := ∀ (V : Type) [Fintype V] (x : V → E), OneCut.RayCritical x → Family (orthGraph x) → looses (orthGraph x) = 0 → fulls (orthGraph x) + extras (orthGraph x) = 1 →
  #(goodGraph (orthGraph x)).edgeFinset = 0 → reached x (ordSet x) = Set.univ

variable {V : Type} [Fintype V] {x : V → E}

/-- The first field of `Family` holds for rays. -/
theorem unique_of_rays (n0 : ∀ v, x v ≠ 0) (ln : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) (u v a b : V) (n : u ≠ v) (h1 : (orthGraph x).Adj u a) (h2 : (orthGraph x).Adj v a)
    (h3 : (orthGraph x).Adj u b) (h4 : (orthGraph x).Adj v b) : a = b := by
  by_contra k
  exact OneCut.noSquare_orthGraph ⟨n0, ln⟩ u a v b n k h1 h2.symm h4 h3.symm

theorem missing (F : Family (orthGraph x)) {v : V} (h : v ∉ reached x (ordSet x)) :
    Outside (orthGraph x) v ∧ mul (orthGraph x) v = 1 ∧ ∀ a b, a ∈ reached x (ordSet x) → b ∈ reached x (ordSet x) → (orthGraph x).Adj v a → (orthGraph x).Adj v b → a = b := by
  have two : ∀ a b, a ∈ reached x (ordSet x) → b ∈ reached x (ordSet x) → (orthGraph x).Adj v a → (orthGraph x).Adj v b → a = b := fun a b ha hb h1 h2 => by
    by_contra n; exact h (.perp v a b ha hb n h1 h2)
  have m1 : mul (orthGraph x) v = 1 := (F.once_or_twice v).resolve_right fun k => h (.start v k)
  refine ⟨Or.inr ⟨m1, fun k => ?_⟩, m1, two⟩
  have : ords (orthGraph x) v ≤ 1 := card_le_one.2 fun a ha b hb => by
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact two a b (.start a ha.1) (.start b hb.1) ha.2 hb.2
  omega

theorem missing_card (F : Family (orthGraph x)) {n : ℕ} (h : #{v | Outside (orthGraph x) v} ≤ n) : #{v | v ∉ reached x (ordSet x)} ≤ n :=
  (card_le_card fun v hv => mem_filter.2 ⟨mem_univ _, (missing F (mem_filter.1 hv).2).1⟩).trans h

theorem otherRows (T : AnyDeletion.LeavesTwenty) : OtherRows := by
  intro V _ x hc F j fe g
  have h := ((theorem107u V (orthGraph x) F).2 (by omega)).resolve_left (by omega)
  have b : #{v | Outside (orthGraph x) v} ≤ 6 := h.trans (by split_ifs <;> omega)
  refine (T V x hc (by rcases F.order with h | h <;> omega) (ordSet x) fun p q r pq pr qr => ?_).resolve_right fun k => ?_
  · by_contra n
    push Not at n
    unfold looses at j; rw [card_eq_zero, filter_eq_empty_iff] at j
    refine j (base_of pq pr qr) fun v hv => ?_
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [(F.once_or_twice _).resolve_right n.1, (F.once_or_twice _).resolve_right n.2.1, (F.once_or_twice _).resolve_right n.2.2]
  · have c := missing_card F b
    rw [Set.ncard_eq_toFinset_card'] at k
    have : (reached x (ordSet x))ᶜ.toFinset = ({v | v ∉ reached x (ordSet x)} : Finset V) := by ext v; simp
    rw [this] at k; omega

theorem looseRow : LooseRow := by
  intro V _ x hc F j f e g
  have D := inequality V (orthGraph x) F (six_of_none (by omega))
  have h := ((theorem107u V (orthGraph x) F).2 (by omega)).resolve_left (by omega)
  rw [ite_eq_left j] at h
  have M4 := missing_card F h
  by_cases all : reached x (ordSet x) = Set.univ
  · exact Or.inl all
  right
  set R := reached x (ordSet x) with hR
  obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem _).1 all
  have three : ∀ v, 3 ≤ (orthGraph x).degree v := fun v => DenseStarts.three_of hc v
  -- every missing ray has a missing neighbour different from any given ray
  have nb : ∀ v, v ∉ R → ∀ a, ∃ b, b ∉ R ∧ b ≠ a ∧ (orthGraph x).Adj v b := fun v hv a => by
    by_contra k
    push Not at k
    have sub : ((orthGraph x).neighborFinset v).erase a ⊆ ({b | b ∈ R ∧ (orthGraph x).Adj v b} : Finset V) := fun b hb => by
      rw [mem_erase, SimpleGraph.mem_neighborFinset] at hb
      refine mem_filter.2 ⟨mem_univ _, ?_, hb.2⟩
      by_contra q; exact k b q hb.1 hb.2
    have c1 : #{b | b ∈ R ∧ (orthGraph x).Adj v b} ≤ 1 := card_le_one.2 fun p hp q hq => by
      simp only [mem_filter, mem_univ, true_and] at hp hq
      exact (missing F hv).2.2 p q hp.1 hq.1 hp.2 hq.2
    have c2 := (pred_card_le_card_erase (s := (orthGraph x).neighborFinset v) (a := a)).trans ((card_le_card sub).trans c1)
    have := three v
    rw [SimpleGraph.card_neighborFinset_eq_degree] at c2; omega
  have tri : ∃ p q r, p ∉ R ∧ q ∉ R ∧ r ∉ R ∧ (orthGraph x).Adj p q ∧ (orthGraph x).Adj p r ∧ (orthGraph x).Adj q r := by
    obtain ⟨a, ha, -, va⟩ := nb v hv v
    obtain ⟨b, hb, ba, vb⟩ := nb v hv a
    obtain ⟨c, hc', cv, ac⟩ := nb a ha v
    by_cases cb : c = b
    · subst cb; exact ⟨v, a, c, hv, ha, hc', va, vb, ac⟩
    obtain ⟨d, hd, dv, bd⟩ := nb b hb v
    by_cases da : d = a
    · subst da; exact ⟨v, b, d, hv, hb, hd, vb, va, bd⟩
    have dc : d ≠ c := fun q => by subst q; exact cv (F.unique a b v d ba.symm va.symm vb.symm ac bd).symm
    exfalso
    have sub : ({v, a, b, c, d} : Finset V) ⊆ ({v | v ∉ R} : Finset V) := fun w hw => by
      simp only [mem_insert, mem_singleton] at hw; refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
    have := card_le_card sub
    rw [card_insert_of_notMem (by simp [va.ne, vb.ne, cv.symm, dv.symm]), card_insert_of_notMem (by simp [ba.symm, ac.ne, Ne.symm da]), card_insert_of_notMem (by simp [Ne.symm cb, bd.ne]), card_pair dc.symm] at this
    omega
  obtain ⟨p, q, r, hp, hq, hr, pq, pr, qr⟩ := tri
  set t : Finset V := {p, q, r} with ht
  have tb : t ∈ bases (orthGraph x) := base_of pq pr qr
  have tc := (mem_bases.1 tb).2
  have tm : ∀ u ∈ t, u ∉ R := fun u hu => by
    simp only [ht, mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl | rfl <;> assumption
  have only : ∀ u, u ∉ R → u ∈ t := fun d hd => by
    by_contra n
    have sub : insert d t ⊆ ({v | v ∉ R} : Finset V) := insert_subset (mem_filter.2 ⟨mem_univ _, hd⟩) fun u hu => mem_filter.2 ⟨mem_univ _, tm u hu⟩
    have eq := eq_of_subset_of_card_le sub (by rw [card_insert_of_notMem n, tc]; exact M4)
    have mem : ∀ u, u ∉ R → u = d ∨ u ∈ t := fun u hu => by
      have : u ∈ insert d t := eq ▸ mem_filter.2 ⟨mem_univ _, hu⟩
      exact mem_insert.1 this
    obtain ⟨a, ha, ad, da⟩ := nb d hd d
    obtain ⟨b, hb, ba, db⟩ := nb d hd a
    exact n (F.close tb ((mem a ha).resolve_left ad) ((mem b hb).resolve_left db.ne') ba.symm da db)
  have lo : Loose (orthGraph x) t := fun u hu => (missing F (tm u hu)).2.1
  have inn : ∀ v ∈ t, #((orthGraph x).neighborFinset v ∩ t) = 2 := fun v hv => by
    rw [← al_in tb hv]; congr 1; ext w; simp [and_comm]
  have out1 : ∀ v ∈ t, #((orthGraph x).neighborFinset v \ t) ≤ 1 := fun v hv => card_le_one.2 fun a ha b hb => by
    simp only [mem_sdiff, SimpleGraph.mem_neighborFinset] at ha hb
    exact (missing F (tm v hv)).2.2 a b (by by_contra k; exact ha.2 (only a k)) (by by_contra k; exact hb.2 (only b k)) ha.1 hb.1
  have dsum : ∀ v, #((orthGraph x).neighborFinset v ∩ t) + #((orthGraph x).neighborFinset v \ t) = (orthGraph x).degree v := fun v => by
    rw [card_inter_add_card_sdiff, SimpleGraph.card_neighborFinset_eq_degree]
  have deg : ∀ v ∈ t, (orthGraph x).degree v = 3 := fun v hv => by
    have := three v
    have := inn v hv; have := out1 v hv; have := dsum v; omega
  have exw : ∀ v ∈ t, ∃ w, w ∉ t ∧ (orthGraph x).Adj v w ∧ ∀ w', w' ∉ t → (orthGraph x).Adj v w' → w' = w := fun v hv => by
    have c : #((orthGraph x).neighborFinset v \ t) = 1 := by have := inn v hv; have := dsum v; have := deg v hv; omega
    obtain ⟨w, hw⟩ := card_eq_one.1 c
    have m : ∀ w', w' ∈ (orthGraph x).neighborFinset v \ t ↔ w' = w := fun w' => by rw [hw, mem_singleton]
    simp only [mem_sdiff, SimpleGraph.mem_neighborFinset] at m
    exact ⟨w, ((m w).2 rfl).2, ((m w).2 rfl).1, fun w' h1 h2 => (m w').1 ⟨h2, h1⟩⟩
  choose! w w1 w2 w3 using exw
  -- the outer neighbours are ordinary
  have one : ∀ v ∈ t, 1 ≤ cost (orthGraph x) v := fun v hv => by
    have c := cost_nonneg (G := orthGraph x) v
    by_contra k
    have a := (F.range_of_cost (v := v) (by omega)).2 (lo v hv)
    rcases (missing F (tm v hv)).1 with b | b
    · have := lo v hv; omega
    · exact b.2 a
  have w4 : ∀ v ∈ t, mul (orthGraph x) (w v) = 2 := fun v hv => by
    refine (F.once_or_twice _).resolve_left fun k => ?_
    have a0 : ords (orthGraph x) v = 0 := by
      unfold ords; rw [card_eq_zero, filter_eq_empty_iff]
      intro u _ hu
      by_cases ut : u ∈ t
      · have := lo u ut; omega
      · rw [w3 v hv u ut hu.2] at hu; omega
    have c3 : cost (orthGraph x) v = 3 := by unfold cost; rw [lo v hv, a0]; norm_num
    have le : ∑ u ∈ t, cost (orthGraph x) u ≤ dSum (orthGraph x) := sum_le_sum_of_subset_of_nonneg (subset_univ t) fun u _ _ => cost_nonneg u
    rw [← add_sum_erase _ _ hv, c3] at le
    have l2 : (2 : ℤ) ≤ ∑ u ∈ t.erase v, cost (orthGraph x) u := by
      have := card_nsmul_le_sum (t.erase v) (fun u => cost (orthGraph x) u) 1 fun u hu => one u (mem_of_mem_erase hu)
      rw [card_erase_of_mem hv, tc] at this; simpa using this
    rw [f, j, e] at D; split_ifs at D <;> omega
  refine ⟨t, tb, lo, ?_, deg, w, fun v hv => ⟨w1 v hv, w4 v hv, w2 v hv⟩, fun u hu v hv q => ?_, fun c ct ci cm v hv => ?_⟩
  · ext u; exact ⟨fun h => only u h, fun h => tm u h⟩
  · by_contra n
    exact w1 u hu (F.close tb hu hv n (w2 u hu).symm (q ▸ (w2 v hv).symm))
  · by_contra n
    obtain ⟨a, b, d, hb, no⟩ := OneFailure.noColouring_of_ks hc.ks (insert v c) (fun a ha b hb ab => by
      have key : ∀ b ∈ c, ¬(orthGraph x).Adj v b := fun b hb k => by
        have bt : b ∉ t := fun q => ct b q hb
        exact n (w3 v hv b bt k ▸ hb)
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      exacts [ab.ne rfl, key b hb ab, key a ha ab.symm, ci a ha b hb ab])
    have sb : ({a, b, d} : Finset V) ∈ bases (orthGraph x) := base_of hb.1 hb.2.1 hb.2.2
    by_cases st : ({a, b, d} : Finset V) = t
    · have : v ∈ ({a, b, d} : Finset V) := st ▸ hv
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl
      exacts [no.1 (Or.inl rfl), no.2.1 (Or.inl rfl), no.2.2 (Or.inl rfl)]
    · obtain ⟨u, hu, uc⟩ := cm _ sb st
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      exacts [no.1 (Or.inr uc), no.2.1 (Or.inr uc), no.2.2 (Or.inr uc)]

end FewMarksPair
