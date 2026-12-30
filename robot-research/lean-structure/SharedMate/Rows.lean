import SharedMate.Graph

/-!
# The rows: the linear facts about the types hold in every configuration
-/

open scoped InnerProductSpace

namespace SharedMate

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

open Classical TriangleRules NoFourfold

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {z : ℕ → V}

lemma sum_ind {ι : Type*} (S : Finset ι) (f : ι → Bool) : ∑ p ∈ S, ind (f p) = ((S.filter fun p => f p = true).card : ℤ) := by
  rw [Finset.card_filter]; push_cast; rfl

namespace Conf
variable (H : Conf x T z)
include H

/-- A ray of `P` at a right angle to two different rays is their only common neighbour. -/
lemma two_nbrs {a b c d : V} (hab : a ≠ b) (h1 : (orthGraph x).Adj c a) (h2 : (orthGraph x).Adj c b)
    (h3 : (orthGraph x).Adj d a) (h4 : (orthGraph x).Adj d b) : c = d :=
  (H.ns c a d b h1 h3.symm h4 h2.symm).resolve_right hab

/-- Between two different bases without a common centre there is at most one extra pair. -/
lemma pair_le {s t : Finset V} (hs : s ∈ T) (ht : t ∈ T) :
    ∑ p ∈ s, (t.filter (Extra (orthGraph x) T p)).card ≤ 1 := by
  have := (e_base_le H.ns H.base hs ht).trans (show _ ≤ 1 by split_ifs <;> norm_num)
  unfold e at this
  simpa only [← Finset.card_filter] using this

/-! ### Sums over the groups -/

lemma qq_comm (a b : ℕ) : qq x T z a b = qq x T z b a := by
  unfold qq
  simp only [Finset.card_filter, Finset.sum_filter]
  have l : ∀ a b, ∑ p ∈ P T z, (if hh T z p = a then ∑ r ∈ P T z, (if hh T z r = b ∧ Extra (orthGraph x) T p r then 1 else 0) else 0) =
      ∑ p ∈ P T z, ∑ r ∈ P T z, if hh T z p = a ∧ hh T z r = b ∧ Extra (orthGraph x) T p r then 1 else 0 := fun a b => by
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with h
    · simp [h]
    · simp [h]
  rw [l, l, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
  rw [extra_comm r p]
  congr 1; exact propext ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩

lemma deg_row (g : ℕ) : ∑ p ∈ (P T z).filter (fun p => hh T z p = g), dd x T z p =
    qq x T z g 0 + qq x T z g 1 + qq x T z g 2 + qq x T z g 4 + qq x T z g 6 := by
  unfold qq dd
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  have := H.hh_mem hr
  simp only [grps, List.mem_cons, List.not_mem_nil, or_false] at this
  by_cases k : Extra (orthGraph x) T p r <;> rcases this with e | e | e | e | e <;> simp [k, e]

/-! ### Contacts -/

lemma con_row {c : ℕ} (hc : c < 3) : ∑ p ∈ P T z, ind (bit (uu x T z p) c) = (dat x T z).m c := by
  rw [sum_ind, m_eq hc, dd]
  congr 2; ext p
  simp only [Finset.mem_filter, bit_u hc, extra_comm (z c)]

lemma com_row {a b : ℕ} (hab : a < b) (hb : b < 3) :
    ∑ p ∈ P T z, wco a b (hh T z p) (uu x T z p) ≤ 1 - (dat x T z).common a b := by
  have ha : a < 3 := hab.trans hb
  have e : ∑ p ∈ P T z, wco a b (hh T z p) (uu x T z p) =
      (((P T z).filter fun p => (orthGraph x).Adj p (z a) ∧ (orthGraph x).Adj p (z b)).card : ℤ) := by
    unfold wco; rw [sum_ind]
    congr 2; ext p
    simp only [Finset.mem_filter, Bool.and_eq_true]
    refine and_congr_right fun hp => ?_
    rw [H.adj_priv ha hp, H.adj_priv hb hp]
  have f : (dat x T z).common a b = ((({z 0, z 1, z 2} : Finset V).filter fun p => (orthGraph x).Adj p (z a) ∧ (orthGraph x).Adj p (z b)).card : ℤ) := by
    have t : ∀ c < 3, ((dat x T z).adj c a && (dat x T z).adj c b).toNat = if (orthGraph x).Adj (z c) (z a) ∧ (orthGraph x).Adj (z c) (z b) then 1 else 0 := by
      intro c hc
      rw [← H.adj_iff hc ha, ← H.adj_iff hc hb]
      cases (dat x T z).adj c a <;> cases (dat x T z).adj c b <;> simp
    unfold Dat.common
    rw [t 0 (by norm_num), t 1 (by norm_num), t 2 (by norm_num), Finset.card_filter,
      Finset.sum_insert (by simp [H.ne01, H.ne02]), Finset.sum_pair H.ne12, add_assoc]
  rw [e, f]
  have : ((P T z ∪ {z 0, z 1, z 2}).filter fun p => (orthGraph x).Adj p (z a) ∧ (orthGraph x).Adj p (z b)).card ≤ 1 :=
    Finset.card_le_one.2 fun p hp r hr => by
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hp
      obtain ⟨-, h3, h4⟩ := Finset.mem_filter.1 hr
      exact H.two_nbrs (H.ne ha hb hab.ne) h1 h2 h3 h4
  rw [Finset.filter_union, Finset.card_union_of_disjoint] at this
  · have := Int.ofNat_le.2 this
    push_cast at this
    linarith
  · refine Finset.disjoint_left.2 fun u h1 h2 => ?_
    obtain ⟨-, k⟩ := mem_P.1 (Finset.mem_filter.1 h1).1
    have := (Finset.mem_filter.1 h2).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto

/-! ### Pairs of groups -/

/-- Private rays of bases with a common centre, or with centres at a right angle, are not at an extra right angle. -/
lemma no_extra {p r : V} (hp : p ∈ P T z) (hr : r ∈ P T z) {a b : ℕ} (ha : a < 3) (hb : b < 3)
    (h1 : bit (hh T z p) a = true) (h2 : bit (hh T z r) b = true) (h : a = b ∨ (orthGraph x).Adj (z a) (z b)) :
    ¬Extra (orthGraph x) T p r := by
  intro k
  have p1 : (orthGraph x).Adj p (z a) := (H.adj_priv ha hp).2 (by rw [h1]; rfl)
  have r1 : (orthGraph x).Adj r (z b) := (H.adj_priv hb hr).2 (by rw [h2]; rfl)
  rcases h with rfl | h
  · exact H.no_common k p1 r1
  · rcases H.ns p r (z b) (z a) k.1 r1 h.symm p1.symm with e | e
    · exact P_ne hp hb e
    · exact P_ne hr ha e

lemma zero_row {a b : ℕ} (ha : a ∈ grps) (hb : b ∈ grps) (h : (dat x T z).zero a b = true) : qq x T z a b = 0 := by
  refine Finset.sum_eq_zero fun p hp => Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun r hr => ?_)
  rintro ⟨e2, k⟩
  obtain ⟨hp, e1⟩ := Finset.mem_filter.1 hp
  have pos : ∀ g ∈ grps, ∀ p ∈ P T z, hh T z p = g → (dat x T z).N g ≠ 0 := fun g hg p hp e h0 => by
    have := H.card_group g
    rw [H.nn_eq g hg, h0, mul_zero, Finset.card_eq_zero] at this
    exact Finset.notMem_empty p (this ▸ Finset.mem_filter.2 ⟨hp, e⟩)
  have n1 := pos a ha p hp e1
  have n2 := pos b hb r hr e2
  have no := fun c d (hc : c < 3) (hd : d < 3) (h1 : bit a c = true) (h2 : bit b d = true) (h : c = d ∨ (dat x T z).adj c d = true) =>
    H.no_extra hp hr hc hd (e1 ▸ h1) (e2 ▸ h2) (h.imp_right (H.adj_iff hc hd).1) k
  have sy : ∀ c d, c < 3 → d < 3 → (dat x T z).adj c d = true → (dat x T z).adj d c = true := fun c d hc hd h =>
    (H.adj_iff hd hc).2 ((H.adj_iff hc hd).1 h).symm
  simp only [Dat.zero, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · exact n1 h
  · exact n2 h
  · obtain ⟨rfl, h⟩ := h
    have : ∃ c < 3, bit a c = true := by
      simp only [grps, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      exacts [absurd rfl h, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩]
    obtain ⟨c, hc, h⟩ := this
    exact no c c hc hc h h (Or.inl rfl)
  · exact no 0 0 (by norm_num) (by norm_num) h.1 h.2 (Or.inl rfl)
  · exact no 1 1 (by norm_num) (by norm_num) h.1 h.2 (Or.inl rfl)
  · exact no 2 2 (by norm_num) (by norm_num) h.1 h.2 (Or.inl rfl)
  · rcases h.2 with k | k
    · exact no 0 1 (by norm_num) (by norm_num) k.1 k.2 (Or.inr h.1)
    · exact no 1 0 (by norm_num) (by norm_num) k.1 k.2 (Or.inr (sy _ _ (by norm_num) (by norm_num) h.1))
  · rcases h.2 with k | k
    · exact no 0 2 (by norm_num) (by norm_num) k.1 k.2 (Or.inr h.1)
    · exact no 2 0 (by norm_num) (by norm_num) k.1 k.2 (Or.inr (sy _ _ (by norm_num) (by norm_num) h.1))
  · rcases h.2 with k | k
    · exact no 1 2 (by norm_num) (by norm_num) k.1 k.2 (Or.inr h.1)
    · exact no 2 1 (by norm_num) (by norm_num) k.1 k.2 (Or.inr (sy _ _ (by norm_num) (by norm_num) h.1))


end Conf
end SharedMate
