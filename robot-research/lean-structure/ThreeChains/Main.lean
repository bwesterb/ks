import ThreeChains.Statement
import ThreeChains.Count

/-!
# Counting the three chains eliminates the sign loss through 29 (math-model 107l): main theorems

READ THIS.  The theorem has no hypothesis.  `recovered_29` uses 087g, `order_30` uses 056x; `recovered_26` shows that through 26 rays not even 087g is needed.
-/

open scoped InnerProductSpace
open TriangleRules OneFailure AnyDeletion FieldRecovered
open TwoThreefold (bases)

namespace ThreeChains

variable {V : Type} {x : V → E} {F : Fin 3 → V} {S : Set V}

/-- The exceptional form as a situation with two named blockers of each axis. -/
theorem exists_sit {G : SimpleGraph V} {a b : V → Fin 3 → ℝ} (g : Good G F S a b) {α α' β β' γ γ' : ℝ} (X : Exceptional S a α α' β β' γ γ') : ∃ c p, Sit G F S a b c p ∧ ∀ s, 0 < p 0 s := by
  obtain ⟨s, hs, s', hs', -, r0, r0', a0⟩ := X.blk0
  obtain ⟨q, hq, q', hq', -, r1, r1', a1⟩ := X.blk1
  obtain ⟨t, ht, t', ht', -, r2, r2', a2⟩ := X.blk2
  let c : Fin 3 → Bool → V := ![fun m => cond m s s', fun m => cond m q q', fun m => cond m t t']
  let p : Fin 3 → Bool → ℝ := ![fun m => cond m α α', fun m => cond m β β', fun m => cond m γ γ']
  have α0 := X.pos.1; have α1 := X.pos.1.trans X.pos.2
  have d1 : β ≠ β' := fun h => by have := X.neg.1; rw [h] at this; exact absurd this (not_lt.2 (mul_self_nonneg _))
  have d2 : γ ≠ γ' := fun h => by have := X.neg.2; rw [h] at this; exact absurd this (not_lt.2 (mul_self_nonneg _))
  have A := X.prod; have B := X.rel
  have pn : α * α' * (β * β') ≠ 0 := mul_ne_zero (mul_ne_zero α0.ne' α1.ne') X.neg.1.ne
  have w : 1 + α * α' + α * α' * (γ * γ') = 0 := mul_left_cancel₀ pn (by linear_combination B * (α * α') + (α * α') * A)
  have v : 1 + γ * γ' + β * β' * (γ * γ') = 0 := by linear_combination (γ * γ') * B - A
  refine ⟨c, p, ⟨g.two, g.nor, fun i m => ?_, fun i m => ?_, fun i m => ?_, fun i v hv h => ?_, fun i m => ?_, fun i => ?_, fun i => ?_⟩, fun m => by cases m; exacts [α1, α0]⟩
  · fin_cases i <;> cases m <;> assumption
  · have z : ∀ {v : V} {d : Fin 3 → ℝ} {i : Fin 3}, Ray (a v) d → d i = 0 → a v i = 0 := fun ⟨r, _, h⟩ k => by rw [h, k, mul_zero]
    fin_cases i <;> cases m
    exacts [z r0' rfl, z r0 rfl, z r1' rfl, z r1 rfl, z r2' rfl, z r2 rfl]
  · have z : ∀ {v : V} {d : Fin 3 → ℝ} {i j : Fin 3} {k : ℝ}, Ray (a v) d → d j = k → d i = 1 → a v j = k * a v i := fun ⟨r, _, h⟩ k k' => by rw [h, h, k, k']; ring
    fin_cases i <;> cases m
    exacts [z r0' rfl rfl, z r0 rfl rfl, z r1' rfl rfl, z r1 rfl rfl, z r2' rfl rfl, z r2 rfl rfl]
  · fin_cases i
    · rcases a0 v hv h with k | k; exacts [⟨true, k⟩, ⟨false, k⟩]
    · rcases a1 v hv h with k | k; exacts [⟨true, k⟩, ⟨false, k⟩]
    · rcases a2 v hv h with k | k; exacts [⟨true, k⟩, ⟨false, k⟩]
  · fin_cases i <;> cases m
    exacts [X.pos.2.ne', X.pos.2.ne, d1.symm, d1, d2.symm, d2]
  · fin_cases i
    · show (1 + α * α') * (β * β') = -1; linear_combination B
    · show (1 + β * β') * (γ * γ') = -1; linear_combination v
    · show (1 + γ * γ') * (α * α') = -1; linear_combination w
  · fin_cases i
    · show α * α' * (γ * γ') = -(1 + α * α'); linear_combination w
    · show β * β' * (α * α') = -(1 + β * β'); linear_combination B
    · show γ * γ' * (β * β') = -(1 + γ * γ'); linear_combination v

/-- **The theorem of 107l.** -/
theorem theorem107l : Theorem107l := by
  classical
  intro V _ x S F hc n h hr ex hF
  have hx := hc.ks
  obtain ⟨f, b₀, hf, af, T, K, mov, iI⟩ := exists_second hc n h hr ex hF
  obtain ⟨d, e, b, e2, g⟩ := exists_good T K mov (by rw [iI]; exact ex)
  have en : ∀ i, e i ≠ 0 := fun i k => by have := e2 i; rw [k] at this; norm_num at this
  have iJ : ints S (fun v i => e i * co f x v (i + d)) = interiors x S F := by
    rw [← iI]; ext t
    refine and_congr_right fun _ => ⟨fun k i => ?_, fun k i => mul_ne_zero (en i) (k _)⟩
    have := k (i - d); simp only [sub_add_cancel] at this; exact right_ne_zero_of_mul this
  obtain ⟨α, α', β, β', γ, γ', X⟩ := exceptional_of g.nor g.two g.pos (by rw [iJ]; exact ex)
  have num := X.number
  obtain ⟨c, p, Y, pos⟩ := exists_sit g X
  rw [iJ] at num
  have ND := noDouble hx h hr ex hF
  obtain ⟨C, c7, hC, sep⟩ := three_chains Y ND pos
  let I : Finset V := (interiors x S F).toFinset
  have cI : I.card = (interiors x S F).ncard := (Set.ncard_eq_toFinset_card' _).symm
  have mI : ∀ t, t ∈ I ↔ t ∈ interiors x S F := fun t => Set.mem_toFinset
  have iS : ∀ t ∈ I, t ∈ S ∧ ∀ i, e i * co f x t (i + d) ≠ 0 := fun t ht => by rw [mI, ← iJ] at ht; exact ht
  have Cb : ∀ T ∈ C, T ∈ bases (orthGraph x) := fun T hT => by
    obtain ⟨i, s, y, z, m, hb, -⟩ := hC T hT
    have : T = {c i s, y, z} := by ext w; rw [m]; simp
    rw [this, TwoThreefold.bases]; exact SimpleGraph.mem_cliqueFinset_iff.2 (SimpleGraph.is3Clique_iff.2 ⟨_, _, _, hb.1, hb.2.1, hb.2.2, rfl⟩)
  have CF : ∀ T ∈ C, ∀ i, F i ∉ T := fun T hT i hi => by
    obtain ⟨j, s, y, z, m, hb, nF⟩ := hC T hT
    have e3 : i - d + d = i := sub_add_cancel i d
    have nF := nF (i - d); simp only [e3] at nF
    rw [m] at hi
    rcases hi with k | k | k
    exacts [h.out i (k ▸ Y.mem j s), nF.1 k.symm, nF.2 k.symm]
  have CI : ∀ T ∈ C, ∀ t ∈ I, t ∉ T := fun T hT t ht hi => by
    obtain ⟨j, s, y, z, m, hb, -⟩ := hC T hT
    rw [m] at hi
    rcases hi with k | k | k
    · exact (iS t ht).2 j (k ▸ Y.zero j s)
    · exact h.indep _ (Y.mem j s) t (iS t ht).1 (k ▸ hb.1)
    · exact h.indep _ (Y.mem j s) t (iS t ht).1 (k ▸ hb.2.1)
  -- the members of `S`
  let Q : Finset V := Finset.univ.image fun q : Fin 3 × Bool => c q.1 q.2
  have cQ : Q.card = 6 := by
    simp only [Q]
    rw [Finset.card_image_of_injective]
    · rfl
    · rintro ⟨i, s⟩ ⟨j, t⟩ k
      have k : c i s = c j t := k
      have ij : i = j := by by_contra n; exact Y.two.side (Y.mem i s) n (Y.zero i s) (k ▸ Y.zero j t)
      subst ij
      rcases bool_or s t with r | r
      · rw [r]
      · exfalso
        have h1 := Y.slope i s; have h2 := Y.slope i t
        rw [← k] at h2; rw [r] at h2
        exact Y.dif i s (mul_right_cancel₀ (Y.ne1 i s) (h1.symm.trans h2))
  have dQ : Disjoint Q I := Finset.disjoint_left.2 fun t h1 h2 => by
    obtain ⟨⟨i, s⟩, -, rfl⟩ := Finset.mem_image.1 h1; exact (iS _ h2).2 i (Y.zero i s)
  let S' : Finset V := S.toFinset
  have mS : ∀ s, s ∈ S' ↔ s ∈ S := fun s => Set.mem_toFinset
  have cS : 6 + I.card ≤ S'.card := by
    rw [← cQ, ← Finset.card_union_of_disjoint dQ]
    refine Finset.card_le_card fun t ht => (mS t).2 ?_
    rcases Finset.mem_union.1 ht with h1 | h1
    · obtain ⟨⟨i, s⟩, -, rfl⟩ := Finset.mem_image.1 h1; exact Y.mem i s
    · exact (iS t h1).1
  have t1 := count (square_of_ks hx) h T.two ND mS Cb CF sep
  have used : ∀ v, ∃ p q, Base (orthGraph x) v p q := fun v => by
    obtain ⟨D, hD⟩ := AnyDeletion.exists_deletion hc v
    obtain ⟨p, q, r, hb, hp, hq, hr⟩ := noColouring_of_ks hx D hD.indep
    by_cases h1 : p = v
    · exact ⟨q, r, h1 ▸ hb⟩
    by_cases h2 : q = v
    · exact ⟨p, r, h2 ▸ ⟨hb.1.symm, hb.2.2, hb.2.1⟩⟩
    by_cases h3 : r = v
    · exact ⟨p, q, h3 ▸ ⟨hb.2.1.symm, hb.2.2.symm, hb.1⟩⟩
    rcases hD.met p q r hb h1 h2 h3 with k | k | k
    exacts [absurd k hp, absurd k hq, absurd k hr]
  have t2 := many h (fun t ht => (iS t ht).1) used Cb CF CI
  refine ⟨by omega, by omega, num.1, num.2⟩

section
variable [Fintype V] (hc : OneCut.RayCritical x) (h : IsOneFailure (orthGraph x) S F) (hr : SevenPairs.reached x S = Set.univ) (ex : (interiors x S F).Nonempty)
include hc h hr ex

/-- **Through 29 rays `K = L` if there is an interior** (with 087g). -/
theorem recovered_29 (H : LooseFull.ThirteenBases) (n : Fintype.card V ≤ 29) : CosineField.cosField x = LinearRelations.partField x S := by
  by_contra k
  obtain ⟨h1, -, h2, -⟩ := theorem107l V x S F hc (by omega) h hr ex k
  have := H x hc.ks n; omega

/-- Through 26 rays without 087g. -/
theorem recovered_26 (n : Fintype.card V ≤ 26) : CosineField.cosField x = LinearRelations.partField x S := by
  by_contra k
  obtain ⟨-, h1, h2, -⟩ := theorem107l V x S F hc (by omega) h hr ex k
  omega

/-- **Order 30** (with 056x): only 12 or 13 bases and two or three interiors are left. -/
theorem order_30 (H : TwelveBases) (n : Fintype.card V = 30) (hF : CosineField.cosField x ≠ LinearRelations.partField x S) :
    ((bases (orthGraph x)).card = 12 ∨ (bases (orthGraph x)).card = 13) ∧ 2 ≤ (interiors x S F).ncard ∧ (interiors x S F).ncard ≤ 3 ∧ (bases (orthGraph x)).card + (interiors x S F).ncard ≤ 15 := by
  obtain ⟨h1, h3, h2, -⟩ := theorem107l V x S F hc (by omega) h hr ex hF
  have := H x hc.ks (by omega); omega

/-- **Order 31**: at most 14 bases. -/
theorem order_31 (n : Fintype.card V = 31) (hF : CosineField.cosField x ≠ LinearRelations.partField x S) : (bases (orthGraph x)).card + (interiors x S F).ncard ≤ 16 ∧ (bases (orthGraph x)).card ≤ 14 := by
  obtain ⟨h1, h3, h2, -⟩ := theorem107l V x S F hc (by omega) h hr ex hF
  omega

end

end ThreeChains
