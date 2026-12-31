import LowMates.Extend
import TwoZeros.Main

/-! # Mates of degree at most three (math-model 051g, section 1) -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut OneSide ClosedNeighbourhood

namespace LowMates

variable {V : Type} {x : V → E} {u a b w : V} {S c : Set V}

/-- **A mate of degree at most three has at most one neighbour outside its base.** -/
theorem contact_unique [Finite V] (hx : IsRays x) (h : Mates x u a b) (hd : (horizontal x a).ncard ≤ 3) {w w' : V}
    (hw : w ∈ contacts x u a) (hw' : w' ∈ contacts x u a) : w = w' := by
  classical
  by_contra hne
  have wb : ∀ {w}, w ∈ contacts x u a → w ≠ b := by rintro w hw rfl; exact h.symm.not_rest hw.1
  have hs : (({u, b, w, w'} : Finset V) : Set V) ⊆ horizontal x a := by
    intro t ht
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl
    exacts [orth_symm h.left, h.orth, hw.2, hw'.2]
  have h4 : ({u, b, w, w'} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_eq_three.2 ⟨b, w, w', (wb hw).symm, (wb hw').symm, hne, rfl⟩]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(h.symm.ne_left hx).symm, Ne.symm hw.1.1, Ne.symm hw'.1.1⟩
  have := Set.ncard_le_ncard hs (Set.toFinite _)
  rw [Set.ncard_coe_finset, h4] at this
  omega

/-- A colouring of the rays of a set, as a colouring of the set. -/
theorem col_up {A : Set V} {c : Set A} (hc : IsColouring (fun w : A => x w) Set.univ c) : IsColouring x A (Subtype.val '' c) := by
  refine ⟨?_, ?_, fun T hT hA => ?_⟩
  · rintro _ ⟨w, -, rfl⟩; exact w.2
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne; exact hc.not_orth a ha b hb fun e => hne (by rw [e])
  · obtain ⟨i, hi⟩ := hc.meets (fun i => ⟨T i, hA i⟩) hT fun _ => trivial
    exact ⟨i, _, hi, rfl⟩

/-- The rays of `R` that are in a base inside `R`. -/
def covered (x : V → E) (u : V) : Set V := {w | w ∈ rest x u ∧ ∃ T : Fin 3 → V, IsBase x T ∧ (∀ i, T i ∈ rest x u) ∧ ∃ i, T i = w}

theorem covered_col (hS : IsColouring x (covered x u) S) : IsColouring x (rest x u) S :=
  ⟨fun _ h => (hS.subset h).1, hS.not_orth, fun T hT hA => hS.meets T hT fun i => ⟨hA i, T, hT, hA, i, rfl⟩⟩

/-- **051g, section 1.**  At most `N + 1` rays with a colouring; all mates of `u` have degree at most three.  Then `u` is 0 in
some colouring.  Inputs: a forced 1 needs `N - 1` rays, forbidding 00 needs `N - 3` rays, and the search for at least three pairs. -/
theorem zero_of_low {N : ℕ} (h1 : ForcedOne.OneNeeds (N - 1)) (h2 : ZeroZeroNeeds (N - 3)) (h3 : PairsSearch N) (hN : 4 ≤ N) [Fintype V]
    (hx : IsRays x) (hn : Fintype.card V ≤ N + 1) (hc : ∃ c, IsColouring x Set.univ c) (hd : MatesAtMost x u 3) :
    ∃ c, IsColouring x Set.univ c ∧ u ∉ c := by
  classical
  let e := Fintype.equivFin V
  let R := covered x u
  let z : R → E := fun w => x w
  have hz : IsRays z := isRays_sub hx
  let J := {q : V × V // Mates x u q.1 q.2 ∧ e q.1 < e q.2 ∧ (∃ w : R, Orth x q.1 w) ∧ ∃ w : R, Orth x q.2 w}
  let mt : J → Bool → V := fun k b => bif b then k.1.2 else k.1.1
  have hmt : ∀ k b, Mates x u (mt k b) (mt k (!b)) := by
    intro k b; cases b; exacts [k.2.1, k.2.1.symm]
  have ex : ∀ k b, ∃ w : R, Orth x (mt k b) w := by
    intro k b; cases b; exacts [k.2.2.2.1, k.2.2.2.2]
  choose s hs using ex
  have mti : ∀ k b k' b', mt k b = mt k' b' → k = k' ∧ b = b' := by
    intro k b k' b' hq
    have h2 : mt k (!b) = mt k' (!b') := (hmt k b).unique hx (hq ▸ hmt k' b')
    have l := k.2.2.1; have l' := k'.2.2.1
    cases b <;> cases b' <;> simp only [mt, Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false] at hq h2
    · exact ⟨Subtype.ext (Prod.ext hq h2), rfl⟩
    · rw [hq, h2] at l; exact absurd l (lt_asymm l')
    · rw [hq, h2] at l; exact absurd l (lt_asymm l')
    · exact ⟨Subtype.ext (Prod.ext h2 hq), rfl⟩
  have hsc : ∀ k b, (s k b : V) ∈ contacts x u (mt k b) := fun k b => ⟨(s k b).2.1, hs k b⟩
  have si : ∀ k b k' b', s k b = s k' b' → k = k' ∧ b = b' := fun k b k' b' hq =>
    mti k b k' b' (contacts_disjoint hx (hmt k b) (hmt k' b') (hsc k b) (hq ▸ hsc k' b'))
  -- the different rays
  let f : R ⊕ (J × Bool) ⊕ Unit → V := Sum.elim Subtype.val (Sum.elim (fun q => mt q.1 q.2) fun _ => u)
  have fi : Function.Injective f := by
    rintro (w | ⟨k, b⟩ | ⟨⟩) (w' | ⟨k', b'⟩ | ⟨⟩) hf
    · exact congrArg Sum.inl (Subtype.ext hf)
    · exact absurd (show (w : V) = mt k' b' from hf) fun h => (hmt k' b').not_rest (h ▸ w.2.1)
    · exact absurd (show (w : V) = u from hf) w.2.1.1
    · exact absurd (show mt k b = (w' : V) from hf) fun h => (hmt k b).not_rest (h ▸ w'.2.1)
    · obtain ⟨rfl, rfl⟩ := mti k b k' b' hf; rfl
    · exact absurd (show mt k b = u from hf) ((hmt k b).ne_left hx)
    · exact absurd (show u = (w' : V) from hf) (Ne.symm w'.2.1.1)
    · exact absurd (show u = mt k' b' from hf) (Ne.symm ((hmt k' b').ne_left hx))
    · rfl
  have count : Fintype.card R + 2 * Fintype.card J ≤ N := by
    have := Fintype.card_le_of_injective f fi
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_unit] at this
    omega
  -- a colouring of `R` without a bad pair
  obtain ⟨c, hc, hck⟩ : ∃ c : Set R, IsColouring z Set.univ c ∧ ∀ k, ¬(s k false ∈ c ∧ s k true ∈ c) := by
    obtain h0 | h0 | h0 | h0 : Fintype.card J = 0 ∨ Fintype.card J = 1 ∨ Fintype.card J = 2 ∨ 3 ≤ Fintype.card J := by omega
    · have := Fintype.card_eq_zero_iff.1 h0
      obtain ⟨c, hc⟩ := hc
      refine ⟨Subtype.val ⁻¹' (c ∩ R), col_sub ⟨fun _ h => h.2, fun a ha b hb => hc.not_orth a ha.1 b hb.1, fun T hT hA => ?_⟩,
        fun k => isEmptyElim k⟩
      obtain ⟨i, hi⟩ := hc.meets T hT fun _ => trivial
      exact ⟨i, hi, hA i⟩
    · obtain ⟨k, hk⟩ := Fintype.card_eq_one_iff.1 h0
      by_contra hn
      push Not at hn
      have := h1 R z (s k false) hz fun c hc => by
        obtain ⟨k', h, -⟩ := hn c hc
        rwa [hk k'] at h
      omega
    · obtain ⟨k, l, hkl, hall⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans h0)
      by_contra hn
      push Not at hn
      have := h2 R z (s k false) (s l false) hz (fun e => hkl (si _ _ _ _ e).1) fun c hc => by
        obtain ⟨k', h, -⟩ := hn c hc
        have : k' = k ∨ k' = l := by simpa [hall] using Finset.mem_univ k'
        rcases this with rfl | rfl
        exacts [Or.inl h, Or.inr h]
      omega
    · refine h3 R J z (x u) s (fun k b => x (mt k b)) h0 count ?_ ?_ si (fun k b => orth_symm (hmt k b).left)
        (fun k => (hmt k false).orth) hs
      · have e : Sum.elim z (Sum.elim (fun q : J × Bool => x (mt q.1 q.2)) fun _ : Unit => x u) = fun t => x (f t) := by
          funext t; rcases t with t | t | t <;> rfl
        rw [e]
        exact ⟨fun t => hx.ne_zero _, fun t t' hne => hx.not_parallel _ _ fun h => hne (fi h)⟩
      · rintro ⟨w, hw, T, hT, hA, i, rfl⟩
        exact ⟨fun i => ⟨T i, hA i, T, hT, hA, i, rfl⟩, hT, i, rfl⟩
  have hS := covered_col (col_up hc)
  obtain ⟨d, hd1, hd2, -⟩ := (extends_iff hx hS).2 fun a b h => by
    have noN : ∀ {a b}, Mates x u a b → ¬Needed x u (Subtype.val '' c) a := by
      rintro a b h ⟨p, q, pu, qu, ap, aq, pq, -, -⟩
      obtain ⟨hp, hq⟩ := second_base hx h pu qu ap aq pq
      exact hx.ne_of_orth pq (contact_unique hx h (hd a b h) hp hq)
    refine ⟨?_, fun k => noN h k.1, fun k => noN h k.2⟩
    intro k
    wlog hlt : e a < e b generalizing a b
    · exact this b a h.symm k.symm (lt_of_le_of_ne (not_lt.1 hlt) fun q => hx.ne_of_orth h.orth (e.injective q).symm)
    obtain ⟨⟨_, ⟨w, hw, rfl⟩, o⟩, ⟨_, ⟨w', hw', rfl⟩, o'⟩⟩ := k
    let k : J := ⟨(a, b), h, hlt, ⟨w, o⟩, ⟨w', o'⟩⟩
    have k0 : s k false = w := Subtype.ext (contact_unique hx h (hd _ _ h) (hsc k false) ⟨w.2.1, o⟩)
    have k1 : s k true = w' := Subtype.ext (contact_unique hx h.symm (hd _ _ h.symm) (hsc k true) ⟨w'.2.1, o'⟩)
    exact hck k ⟨k0 ▸ hw, k1 ▸ hw'⟩
  exact ⟨d, hd1, hd2⟩

/-- **051g as a number**: a forced 1 whose mates all have degree at most three needs `N + 2` rays. -/
theorem lowMatesNeed_of {N : ℕ} (h1 : ForcedOne.OneNeeds (N - 1)) (h2 : ZeroZeroNeeds (N - 3)) (h3 : PairsSearch N) (hN : 4 ≤ N) :
    LowMatesNeed (N + 2) := by
  intro Y _ y u hy hc hu hd
  by_contra hn
  obtain ⟨c, h, h'⟩ := zero_of_low h1 h2 h3 hN hy (by omega) hc fun a b h => hd a b h.left h.right h.orth
  exact h' (hu c h)

theorem oneNeeds_mono {M N : ℕ} (h : M ≤ N) (hN : ForcedOne.OneNeeds N) : ForcedOne.OneNeeds M :=
  fun Y _ y u hy hu => h.trans (hN Y y u hy hu)

theorem zeroZeroNeeds_mono {M N : ℕ} (h : M ≤ N) (hN : ZeroZeroNeeds N) : ZeroZeroNeeds M :=
  fun Y _ y a b hy hab hf => h.trans (hN Y y a b hy hab hf)

/-- **051g on 24 rays** (`ClosedNeighbourhood.LowMatesNeed 25`), from 037b, 051c and the search `low_degree_mates 24`. -/
theorem lowMatesNeed_25 (h1 : ForcedOne.OneNeeds 23) (h2 : ZeroZeroNeeds 20) (h3 : PairsSearch 23) : LowMatesNeed 25 :=
  lowMatesNeed_of (N := 23) (oneNeeds_mono (by norm_num) h1) h2 h3 (by norm_num)

/-- **051g in words**: at most 24 rays with a colouring, `u` is 1 in all of them.  Then some mate of `u` has degree at least 4. -/
theorem exists_mate_four (h1 : ForcedOne.OneNeeds 23) (h2 : ZeroZeroNeeds 20) (h3 : PairsSearch 23) [Fintype V] (hx : IsRays x)
    (hn : Fintype.card V ≤ 24) (hc : ∃ c, IsColouring x Set.univ c) (hu : ForcedOne.AlwaysOne x u) :
    ∃ a b, Mates x u a b ∧ 4 ≤ (horizontal x a).ncard := by
  by_contra hno
  push Not at hno
  have := lowMatesNeed_25 h1 h2 h3 V x u hx hc hu fun a b ha hb ab => by have := hno a b ⟨ha, hb, ab⟩; omega
  omega

/-- **On at most 23 rays the degree is exactly four** (with 037 as `OneDegree 19`); then there are exactly 23 rays. -/
theorem exists_mate_exactly_four (h1 : ForcedOne.OneNeeds 23) (h2 : ZeroZeroNeeds 20) (h3 : PairsSearch 23) (h4 : OneDegree 19)
    [Fintype V] (hx : IsRays x) (hn : Fintype.card V ≤ 23) (hc : ∃ c, IsColouring x Set.univ c) (hu : ForcedOne.AlwaysOne x u) :
    Fintype.card V = 23 ∧ (∀ w, Orth x u w → (horizontal x w).ncard ≤ 4) ∧ ∃ a b, Mates x u a b ∧ (horizontal x a).ncard = 4 := by
  have h0 := h1 V x u hx hu
  have hd : ∀ w, Orth x u w → (horizontal x w).ncard ≤ 4 := fun w o => by have := h4 V x u w hx hu o; omega
  obtain ⟨a, b, h, k⟩ := exists_mate_four h1 h2 h3 hx (by omega) hc hu
  exact ⟨by omega, hd, a, b, h, le_antisymm (hd a h.left) k⟩

end LowMates
