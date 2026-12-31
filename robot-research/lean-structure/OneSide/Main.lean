import OneSide.Count
import OneSide.FiveSix

/-! # At least 23 rays on one side (math-model 051b) -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut FifteenActive SeventeenActive

namespace OneSide

variable {V : Type} [Fintype V] {x : V → E}

/-- A right angle among the neighbours of `v`: every ray of a critical set is in a base. -/
theorem exists_edge (hx : RayCritical x) (v : V) : ∃ a b, Orth x v a ∧ Orth x v b ∧ Orth x a b := by
  by_contra hn
  push Not at hn
  have hr := hx.ks.isRays
  obtain ⟨c, hc⟩ := colouring_of_needed (A := {w | w ≠ v}) hr (hx.needed v) (by simp)
  refine (isKS_iff.1 hx.ks).2 ⟨c, fun _ _ => trivial, hc.not_orth, fun T hT _ => ?_⟩
  refine hc.meets T hT fun i hi => ?_
  have h1 : ∀ j k, i ≠ j → i ≠ k → j ≠ k → False := fun j k ij ik jk =>
    hn (T j) (T k) (hi ▸ hT i j ij) (hi ▸ hT i k ik) (hT j k jk)
  fin_cases i
  exacts [h1 1 2 (by decide) (by decide) (by decide), h1 0 2 (by decide) (by decide) (by decide),
    h1 0 1 (by decide) (by decide) (by decide)]

/-- The counterexample as `Counter`. -/
theorem counter_of (hx : RayCritical x) {v : V} (h1 : ForcedOne.OneNeeds 23)
    {K : (outside x v).ConnectedComponent} (hK : AllZero x (side x v (part K)) v)
    (hlt : (side x v (part K)).ncard < 23) : Counter x v (part K) (rest K) := by
  classical
  have hr := hx.ks.isRays
  have sp := split_parts (v := v) hr
  refine ⟨hr, sp.sub K, Set.sdiff_subset, hK, fun S hS hE => ?_, fun h vh => ?_, exists_edge hx v⟩
  · have hs : Split x v (fun b : Bool => if b then part K else rest K) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro (_ | _); exacts [Set.sdiff_subset, sp.sub K]
      · intro w hw
        by_cases h : w ∈ part K
        exacts [⟨true, h⟩, ⟨false, hw, h⟩]
      · have key : ∀ a ∈ part K, ∀ b ∈ rest K, ¬Orth x a b := fun a ha b hb o => by
          obtain ⟨L, hL⟩ := sp.cover b hb.1
          exact hb.2 (sp.cross K L a ha b hL o ▸ hL)
        rintro (_ | _) (_ | _) a ha b hb o
        exacts [rfl, absurd (orth_symm o) (key b hb a ha), absurd o (key a ha b hb), rfl]
      · rintro (_ | _) (_ | _) a ha hb
        exacts [rfl, absurd hb ha.2, absurd ha hb.2, rfl]
    refine (isKS_iff.1 hx.ks).2 (hs.glue hr hS.1 ?_)
    rintro (_ | _); exacts [hE, hS.2]
  · have hin : h ∈ side x v (part K) := Or.inr (Or.inl vh)
    have : ¬AllOne x (side x v (part K)) h := fun k => absurd (k.card hr h1 hin) (by omega)
    rw [AllOne] at this
    push Not at this
    obtain ⟨c, hc, hh⟩ := this
    obtain ⟨h2, h3⟩ := of_colouring hr hc (hK c hc)
    exact ⟨_, ⟨h2, h3⟩, fun k => hh k.1⟩

theorem list_two {s : Set V} {a b : V} (ha : a ∈ s) (hb : b ∈ s) (ab : a ≠ b) (h : s.ncard = 2) :
    ∀ w ∈ s, w = a ∨ w = b := by
  have h2 : ({a, b} : Set V) ⊆ s := by rintro w (rfl | rfl) <;> assumption
  have := Set.eq_of_subset_of_ncard_le h2 (by rw [h, Set.ncard_pair ab]) (Set.toFinite _)
  intro w hw; rw [← this] at hw; exact hw

/-- **The bound for the side that forces `v` to 0** in a ray-critical real KS set with at most 31 rays. -/
theorem side_ge (h : Enumeration) (h16 : OnlyOne16) (h1 : ForcedOne.OneNeeds 23) (hs : SmallSides)
    (hx : RayCritical x) (hn : Fintype.card V ≤ 31) {v : V} {K : (outside x v).ConnectedComponent}
    (hK : AllZero x (side x v (part K)) v) : 15 ≤ (part K).ncard ∧ 23 ≤ (side x v (part K)).ncard := by
  classical
  have hr := hx.ks.isRays
  have h20 : ThreeLoose.ZeroNeeds 20 := zeroNeeds_twenty h h16
  have hA := (split_parts (v := v) hr).sub K
  have hedge := exists_edge hx v
  have h15 : 15 ≤ (part K).ncard := by
    by_contra hlt
    exact hlt (fifteen_of_searches h h16 hr hA hK (by omega) hedge).1
  refine ⟨h15, ?_⟩
  by_contra hlt
  push Not at hlt
  have H := counter_of hx h1 hK hlt
  have e1 := ncard_side hr hA
  have e2 := ncard_side hr H.subR
  have e3 := card_rest hr K
  obtain ⟨a, a', va, va', aa⟩ := hedge
  have naa := hr.ne_of_orth aa
  -- the number of horizontal rays
  have fin : ∀ s : Set V, s.Finite := fun s => s.toFinite
  have two : 2 ≤ (horizontal x v).ncard := by
    have : ({a, a'} : Set V) ⊆ horizontal x v := by rintro w (rfl | rfl) <;> assumption
    have := Set.ncard_le_ncard this (fin _)
    rwa [Set.ncard_pair naa] at this
  -- further horizontal rays
  have more : ∀ s : Set V, s ⊆ horizontal x v → s.ncard < (horizontal x v).ncard → ∃ w, Orth x v w ∧ w ∉ s := by
    intro s hs' hc
    obtain ⟨w, hw, k⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hc (fin _)
    exact ⟨w, hw, k⟩
  have full : ∀ s : Set V, s ⊆ horizontal x v → (horizontal x v).ncard ≤ s.ncard → ∀ w, Orth x v w → w ∈ s := by
    intro s hs' hc w hw
    rw [Set.eq_of_subset_of_ncard_le hs' hc (fin _)]; exact hw
  by_cases h17 : (part K).ncard ≤ 16
  · rcases (fifteen_of_searches h h16 hr hA hK h17 H.edge).2 with ⟨h6, h7⟩ | ⟨L, l, F, hb⟩
    · omega
    -- the four third rays
    have sub : l '' (actives : Set ℕ) ⊆ part K := by rintro _ ⟨i, hi, rfl⟩; exact F.mem i hi
    have F0 : IsFifteen x v (l '' (actives : Set ℕ)) L l :=
      ⟨hr, sub.trans hA, F.state, fun i hi => ⟨i, hi, rfl⟩, F.dir, fun w hw w' hw' n n' => by
        obtain ⟨i, hi, rfl⟩ := hw; exact absurd rfl (n i hi)⟩
    have hg := F0.hor (by rintro _ ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩) hb
    have : Nonempty V := ⟨v⟩
    choose! g g1 g2 using hg
    have P : Placed x v (part K) L l g := ⟨F, g1, g2⟩
    let D : Set V := g '' (hors : Set ℕ)
    have Ds : D ⊆ horizontal x v := by rintro _ ⟨k, hk, rfl⟩; exact g1 k hk
    have D4 : D.ncard = 4 := by
      rw [Set.InjOn.ncard_image (fun d hd e he k => by by_contra hne; exact P.inj hd he hne k), Set.ncard_coe_finset]
      decide
    have DD : ∀ a ∈ D, ∀ b ∈ D, ¬Orth x a b := by
      rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩; exact P.apart hi hj
    have mem : ∀ {w}, w ∈ D ↔ ∃ k ∈ hors, w = g k := by
      intro w; exact ⟨fun ⟨k, hk, e⟩ => ⟨k, hk, e.symm⟩, fun ⟨k, hk, e⟩ => ⟨k, hk, e.symm⟩⟩
    have k5 : 5 ≤ (horizontal x v).ncard := by
      by_contra hc
      have := full D Ds (by omega)
      exact DD _ (this a va) _ (this a' va') aa
    obtain ⟨e, ve, eD⟩ := more D Ds (by omega)
    have Ds5 : insert e D ⊆ horizontal x v := Set.insert_subset ve Ds
    have D5 : (insert e D).ncard = 5 := by rw [Set.ncard_insert_of_notMem eD (fin _), D4]
    rcases (by omega : (horizontal x v).ncard = 5 ∨ (horizontal x v).ncard = 6) with hk | hk
    · have all := full _ Ds5 (by omega)
      have : ∃ d ∈ hors, Orth x (g d) e := by
        rcases all a va with rfl | ha <;> rcases all a' va' with rfl | ha'
        · exact absurd rfl naa
        · obtain ⟨k, hk, rfl⟩ := mem.1 ha'; exact ⟨k, hk, orth_symm aa⟩
        · obtain ⟨k, hk, rfl⟩ := mem.1 ha; exact ⟨k, hk, aa⟩
        · exact absurd aa (DD _ ha _ ha')
      obtain ⟨d, hd, de⟩ := this
      exact P.five H hs ve (fun k hk' e' => eD (mem.2 ⟨k, hk', e'⟩))
        (fun w vw => by rcases all w vw with rfl | h; exacts [Or.inr rfl, Or.inl (mem.1 h)]) hd de (by omega)
    · obtain ⟨f, vf, fD⟩ := more _ Ds5 (by omega)
      have Ds6 : insert f (insert e D) ⊆ horizontal x v := Set.insert_subset vf Ds5
      have all := full _ Ds6 (by rw [Set.ncard_insert_of_notMem fD (fin _), D5, hk])
      have hc15 : (part K).ncard = 15 := by omega
      have L15 : ∀ w ∈ part K, ∃ i ∈ actives, w = l i := by
        have hl : Set.InjOn l (actives : Set ℕ) := by
          intro i hi j hj k
          by_contra hne
          have t : ∀ i ∈ actives, ∀ j ∈ actives, i ≠ j → ∃ m < 53, o i m = true ∧ o j m = false := by decide +kernel
          obtain ⟨m, hm, m1, m2⟩ := t i hi j hj hne
          have d1 := (F.dir i hi).inner (Dir.refl (L (cl m)))
          have d2 := (F.dir j hj).inner (Dir.refl (L (cl m)))
          rw [L.inner_map_map] at d1 d2
          have := (cl_zero (act_lt hj) hm).1 (d2.1 (k ▸ d1.2 ((cl_zero (act_lt hi) hm).2 m1)))
          rw [show bit rowsC j m = false from m2] at this; exact absurd this (by decide)
        have := Set.eq_of_subset_of_ncard_le sub (by
          rw [hl.ncard_image, Set.ncard_coe_finset, hc15]; decide) (fin _)
        intro w hw; rw [← this] at hw
        obtain ⟨i, hi, e⟩ := hw; exact ⟨i, hi, e.symm⟩
      refine P.six H hs (e := e) (f := f) ⟨ve, vf, fun k hk' e' => eD (mem.2 ⟨k, hk', e'⟩),
        fun k hk' e' => fD (Or.inr (mem.2 ⟨k, hk', e'⟩)), fun e' => fD (Or.inl e'.symm), fun w vw => ?_, L15⟩ (by omega)
      rcases all w vw with rfl | rfl | h
      exacts [Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl (mem.1 h)]
  · -- at least 17 active rays: two, three or four horizontal ones
    have s2 : ({a, a'} : Set V) ⊆ horizontal x v := by rintro w (rfl | rfl) <;> assumption
    have c2 : ({a, a'} : Set V).ncard = 2 := Set.ncard_pair naa
    by_cases k2 : (horizontal x v).ncard = 2
    · have := H.two h20 va va' aa (full {a, a'} s2 (by omega)); omega
    obtain ⟨b, vb, nb⟩ := more _ s2 (by omega)
    have s3 := Set.insert_subset (s := {a, a'}) (a := b) (t := horizontal x v) vb s2
    have c3 : (insert b ({a, a'} : Set V)).ncard = 3 := by rw [Set.ncard_insert_of_notMem nb (fin _), c2]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at nb
    by_cases k3 : (horizontal x v).ncard = 3
    · have all := full _ s3 (by omega)
      have := H.three hs h20 va va' vb aa (Ne.symm nb.1) (Ne.symm nb.2) (fun w vw => by
        rcases all w vw with h | h | h
        exacts [Or.inr (Or.inr h), Or.inl h, Or.inr (Or.inl h)]) (by omega)
      omega
    obtain ⟨c, vc, nc⟩ := more _ s3 (by omega)
    have s4 := Set.insert_subset (s := insert b {a, a'}) (a := c) (t := horizontal x v) vc s3
    have c4 : (insert c (insert b ({a, a'} : Set V))).ncard = 4 := by rw [Set.ncard_insert_of_notMem nc (fin _), c3]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at nc
    have all := full _ s4 (by omega)
    exact H.four hs va va' vb vc aa (Ne.symm nb.1) (Ne.symm nb.2) (Ne.symm nc.2.1) (Ne.symm nc.2.2) (Ne.symm nc.1)
      (fun w vw => by
        rcases all w vw with h | h | h | h
        exacts [Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inr (Or.inl h)), Or.inl h, Or.inr (Or.inl h)]) (by omega)

/-- **At least 23 rays on one side** (math-model 051b).  In a ray-critical real KS set with at most 31 rays delete a ray
`v` and its neighbours.  Then some component `K` has at least 15 rays, and with `v` and its neighbours at least 23; at
most `n - 23` rays are outside it (6, 7, 8 for 29, 30, 31 rays); every component contains three mutually orthogonal rays;
there are at most three components. -/
theorem twenty_three_on_one_side_of (h : Enumeration) (h16 : OnlyOne16) (h1 : ForcedOne.OneNeeds 23) (hs : SmallSides)
    (hx : RayCritical x) (hn : Fintype.card V ≤ 31) (v : V) :
    (∃ K : (outside x v).ConnectedComponent, 15 ≤ (part K).ncard ∧
      23 ≤ 1 + (horizontal x v).ncard + (part K).ncard ∧ (rest K).ncard + 23 ≤ Fintype.card V) ∧
    (∀ K : (outside x v).ConnectedComponent, HasTriangle x (part K)) ∧
    Nat.card (outside x v).ConnectedComponent ≤ 3 := by
  have hr := hx.ks.isRays
  obtain ⟨K, hK⟩ := exists_forcing hx v
  obtain ⟨h2, h3⟩ := side_ge h h16 h1 hs hx hn hK
  have h4 := card_rest hr K
  have h5 := components_le hx K
  have h6 := ncard_side hr ((split_parts (v := v) hr).sub K)
  exact ⟨⟨K, h2, by omega, by omega⟩, component_triangle hx, by omega⟩

end OneSide
