import AtMost36.Statement
import EndpointCaps.Centres

/-!
# The seven lines (handoff 004 of the math model), part 1

A flat system with four shared rays is known up to names once the number of bases with each set of shared rays
is known (`copy_of_counts`).  The set of shared rays in a base is written as a number below 16 (`mask`).
-/

namespace AtMost36

open Classical

set_option linter.unusedSectionVars false

section
variable {V : Type} [DecidableEq V]

/-- The set of the rays `c 0, …, c 3` in `t`, as a number: bit `i` for `c i`. -/
def mask (c : Fin 4 → V) (t : Finset V) : ℕ :=
  (if c 0 ∈ t then 1 else 0) + (if c 1 ∈ t then 2 else 0) + (if c 2 ∈ t then 4 else 0) + if c 3 ∈ t then 8 else 0

theorem testBit_mask (c : Fin 4 → V) (t : Finset V) (i : Fin 4) : (mask c t).testBit i = decide (c i ∈ t) := by
  unfold mask
  by_cases h0 : c 0 ∈ t <;> by_cases h1 : c 1 ∈ t <;> by_cases h2 : c 2 ∈ t <;> by_cases h3 : c 3 ∈ t <;>
    fin_cases i <;> simp [h0, h1, h2, h3] <;> decide

theorem mask_lt (c : Fin 4 → V) (t : Finset V) : mask c t < 16 := by unfold mask; split_ifs <;> norm_num

/-- The number of bases with the mask `m`. -/
def num (T : Finset (Finset V)) (c : Fin 4 → V) (m : ℕ) : ℕ := (T.filter fun t => mask c t = m).card

theorem sum_num (T : Finset (Finset V)) (c : Fin 4 → V) (Q : ℕ → Prop) [DecidablePred Q] :
    ∑ m ∈ (Finset.range 16).filter Q, num T c m = (T.filter fun t => Q (mask c t)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := mask c) (t := (Finset.range 16).filter Q)
    (fun t ht => by simpa [mask_lt] using (Finset.mem_filter.1 ht).2)]
  refine Finset.sum_congr rfl fun m hm => ?_
  unfold num
  rw [Finset.filter_filter]
  congr 1
  refine Finset.filter_congr fun t _ => ⟨fun h => ⟨by rw [h]; exact (Finset.mem_filter.1 hm).2, h⟩, fun h => h.2⟩

/-- What is used of a system: triples; every ray in one of them; four different rays `c i`, and every other ray in
one triple only. -/
structure Named (T : Finset (Finset V)) (c : Fin 4 → V) : Prop where
  inj : ∀ i j, c i = c j → i = j
  three : ∀ t ∈ T, t.card = 3
  cover : ∀ v, ∃ t ∈ T, v ∈ t
  uniq : ∀ v, (∀ i, c i ≠ v) → ∀ s ∈ T, ∀ t ∈ T, v ∈ s → v ∈ t → s = t
end

section
variable {V : Type} [Fintype V] [DecidableEq V] {T : Finset (Finset V)} {c : Fin 4 → V}

theorem exists_key (h : Named T c) : ∃ key : V → Fin 4 ⊕ {t // t ∈ T},
    (∀ v i, key v = .inl i ↔ v = c i) ∧ ∀ v t, key v = .inr t ↔ v ∈ t.1 ∧ ∀ i, c i ≠ v := by
  choose b hb hv using h.cover
  refine ⟨fun v => if hc : ∃ i, c i = v then .inl hc.choose else .inr ⟨b v, hb v⟩, fun v i => ?_, fun v t => ?_⟩
  · dsimp only
    split_ifs with hc
    · rw [Sum.inl.injEq]
      exact ⟨fun e => e ▸ hc.choose_spec.symm, fun e => h.inj _ _ (hc.choose_spec.trans e)⟩
    · exact ⟨fun e => by simp at e, fun e => absurd ⟨i, e.symm⟩ hc⟩
  · dsimp only
    split_ifs with hc
    · exact ⟨fun e => by simp at e, fun e => absurd hc.choose_spec (e.2 _)⟩
    · have hc : ∀ i, c i ≠ v := fun i e => hc ⟨i, e⟩
      rw [Sum.inr.injEq]
      exact ⟨fun e => e ▸ ⟨hv v, hc⟩, fun e => Subtype.ext (h.uniq v hc _ (hb v) _ t.2 (hv v) e.1)⟩

/-- Private rays of a base. -/
theorem card_private (h : Named T c) {t : Finset V} (ht : t ∈ T) :
    Fintype.card {v // v ∈ t ∧ ∀ i, c i ≠ v} + ((Finset.univ : Finset (Fin 4)).filter fun i : Fin 4 => (mask c t).testBit i).card = 3 := by
  rw [← h.three t ht, ← Finset.card_filter_add_card_filter_not (s := t) (fun v => ∀ i, c i ≠ v), Fintype.card_subtype]
  congr 1
  · congr 1; ext v; simp
  · refine Finset.card_bij (fun i _ => c i) ?_ (fun i _ j _ e => h.inj i j e) ?_
    · intro i hi
      simp only [testBit_mask, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi ⊢
      exact ⟨hi, fun h => h i rfl⟩
    · intro v hv
      simp only [Finset.mem_filter, not_forall, not_not] at hv
      obtain ⟨h1, i, rfl⟩ := hv
      exact ⟨i, by simpa [testBit_mask] using h1, rfl⟩
end

/-- **Two systems with the same numbers are copies of each other.** -/
theorem copy_of_counts {V V' : Type} [Fintype V] [Fintype V'] [DecidableEq V] [DecidableEq V']
    {T : Finset (Finset V)} {T' : Finset (Finset V')} {c : Fin 4 → V} {c' : Fin 4 → V'}
    (h : Named T c) (h' : Named T' c') (hn : ∀ m < 16, num T c m = num T' c' m) :
    ∃ e : V' ≃ V, T = T'.map (Finset.mapEmbedding e.toEmbedding).toEmbedding := by
  have fib : ∀ m, Nonempty ({t : {t // t ∈ T'} // mask c' t.1 = m} ≃ {t : {t // t ∈ T} // mask c t.1 = m}) := by
    intro m
    refine ⟨Fintype.equivOfCardEq ?_⟩
    have key : ∀ {W : Type} [DecidableEq W] (S : Finset (Finset W)) (d : Fin 4 → W),
        Fintype.card {t : {t // t ∈ S} // mask d t.1 = m} = num S d m := by
      intro W _ S d
      rw [Fintype.card_subtype]
      unfold num
      rw [← Finset.card_map (Function.Embedding.subtype _)]
      congr 1; ext t; simp [and_comm]
    rw [key, key]
    by_cases hm : m < 16
    · exact (hn m hm).symm
    · have z : ∀ {W : Type} [DecidableEq W] (S : Finset (Finset W)) (d : Fin 4 → W), num S d m = 0 := fun S d =>
        Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t _ e => hm (e ▸ mask_lt d t))
      rw [z, z]
  let β : {t // t ∈ T'} ≃ {t // t ∈ T} := Equiv.ofFiberEquiv fun m => (fib m).some
  have hβ : ∀ t, mask c (β t).1 = mask c' t.1 := fun t =>
    Equiv.ofFiberEquiv_map (f := fun t : {t // t ∈ T'} => mask c' t.1) (g := fun t : {t // t ∈ T} => mask c t.1)
      (fun m => (fib m).some) t
  obtain ⟨key, k1, k2⟩ := exists_key h
  obtain ⟨key', k1', k2'⟩ := exists_key h'
  have fib2 : ∀ a, Nonempty ({v // Sum.map id β (key' v) = a} ≃ {v // key v = a}) := by
    rintro (i | t)
    · have e1 : ∀ v, Sum.map id β (key' v) = .inl i ↔ v = c' i := fun v => by
        rw [← k1']; cases key' v <;> simp
      exact ⟨(Equiv.subtypeEquivRight e1).trans ((Equiv.ofUnique _ _).trans (Equiv.subtypeEquivRight fun v => k1 v i).symm)⟩
    · have e1 : ∀ v, Sum.map id β (key' v) = .inr t ↔ v ∈ (β.symm t).1 ∧ ∀ i, c' i ≠ v := fun v => by
        rw [← k2']; cases key' v <;> simp [Equiv.eq_symm_apply]
      refine ⟨(Equiv.subtypeEquivRight e1).trans (Equiv.trans (Fintype.equivOfCardEq ?_)
        (Equiv.subtypeEquivRight fun v => k2 v t).symm)⟩
      have a1 := card_private h' (β.symm t).2
      have a2 := card_private h t.2
      have := hβ (β.symm t)
      rw [Equiv.apply_symm_apply] at this
      rw [this] at a2
      omega
  let e : V' ≃ V := Equiv.ofFiberEquiv fun a => (fib2 a).some
  have he : ∀ v, key (e v) = Sum.map id β (key' v) := fun v =>
    Equiv.ofFiberEquiv_map (f := fun v => Sum.map id β (key' v)) (g := key) (fun a => (fib2 a).some) v
  have im : ∀ t, t.1.map e.toEmbedding = (β t).1 := by
    intro t
    refine Finset.eq_of_subset_of_card_le (fun w hw => ?_)
      (by rw [Finset.card_map, h.three _ (β t).2, h'.three _ t.2])
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hw
    change e v ∈ _
    have hv' := he v
    by_cases hc : ∃ i, c' i = v
    · obtain ⟨i, rfl⟩ := hc
      rw [(k1' _ i).2 rfl] at hv'
      rw [(k1 _ i).1 hv']
      have := congrArg (fun m : ℕ => m.testBit i) (hβ t)
      simp only [testBit_mask, decide_eq_decide] at this
      exact this.2 hv
    · have hc : ∀ i, c' i ≠ v := fun i e => hc ⟨i, e⟩
      rw [(k2' _ t).2 ⟨hv, hc⟩] at hv'
      exact ((k2 _ _).1 hv').1
  refine ⟨e, ?_⟩
  ext s
  simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
  constructor
  · intro hs
    refine ⟨(β.symm ⟨s, hs⟩).1, (β.symm ⟨s, hs⟩).2, ?_⟩
    rw [im, Equiv.apply_symm_apply]
  · rintro ⟨t, ht, rfl⟩
    rw [im ⟨t, ht⟩]; exact (β ⟨t, ht⟩).2

end AtMost36
