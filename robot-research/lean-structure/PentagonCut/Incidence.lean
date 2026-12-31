import PentagonCut.Pair

/-!
# Counting the incidences (055c, section 5)

Ordered pairs of different bases of `x`: `2 H` of them share a ray, `2 W + 2 ∑ r(u) r(v)` (extra pairs) are in contact, `2 U₀` do neither.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace PentagonCut

variable {V : Type} [Fintype V] {x : V → E}

open Classical in
/-- Ordered pairs of bases without a common ray but with a right angle between them. -/
noncomputable def inContact (x : V → E) : Finset (Finset V × Finset V) :=
  {p ∈ bases x ×ˢ bases x | Disjoint p.1 p.2 ∧ ∃ a ∈ p.1, ∃ b ∈ p.2, ⟪x a, x b⟫_ℝ = 0}

open Classical in
/-- Ordered pairs of bases without a common ray and without a right angle between them: `2 U₀`. -/
noncomputable def apart (x : V → E) : Finset (Finset V × Finset V) :=
  {p ∈ bases x ×ˢ bases x | Disjoint p.1 p.2 ∧ ¬∃ a ∈ p.1, ∃ b ∈ p.2, ⟪x a, x b⟫_ℝ = 0}

open Classical in
/-- `u` and `v` are mates: different rays in a common base. -/
noncomputable def mates (x : V → E) : Finset (V × V) := {p | p.1 ≠ p.2 ∧ ∃ t ∈ bases x, p.1 ∈ t ∧ p.2 ∈ t}

open Classical in
/-- An extra pair: a right angle in no base. -/
noncomputable def extras (x : V → E) : Finset (V × V) := {p | p.1 ≠ p.2 ∧ ⟪x p.1, x p.2⟫_ℝ = 0 ∧ ¬∃ t ∈ bases x, p.1 ∈ t ∧ p.2 ∈ t}

omit [Fintype V] in
theorem share_one (hx : IsRays x) {A B : Finset V} (hA : IsBase x A) (hB : IsBase x B) (hAB : A ≠ B) {u v : V} (u1 : u ∈ A) (u2 : u ∈ B)
    (v1 : v ∈ A) (v2 : v ∈ B) : u = v := by
  by_contra h
  exact h (SevenApart.triangle_share (SevenApart.noSquare hx) hA hB hAB u1 v1 u2 v2)

omit [Fintype V] in
/-- Two bases without a common ray have at most one right angle between them. -/
theorem one_contact (hx : IsRays x) {A B : Finset V} (hA : IsBase x A) (hB : IsBase x B) (d : Disjoint A B) {a b a' b' : V} (a1 : a ∈ A) (b1 : b ∈ B)
    (a2 : a' ∈ A) (b2 : b' ∈ B) (h : ⟪x a, x b⟫_ℝ = 0) (h' : ⟪x a', x b'⟫_ℝ = 0) : a = a' ∧ b = b' := by
  have dj := Finset.disjoint_left.1 d
  by_cases h1 : a = a'
  · subst h1
    refine ⟨rfl, ?_⟩
    by_contra h2
    exact no_second hx hB (dj a1) b1 b2 h2 h h'
  · by_cases h2 : b = b'
    · subst h2
      exact (no_second hx hA (fun h => dj h b1) a1 a2 h1 (by rwa [real_inner_comm]) (by rwa [real_inner_comm])).elim
    · exfalso
      refine BowTies.no_ring_of_four (NineRequired.bowRays hx) (a := a) (b := b) (c := b') (d := a') ?_ ?_ h (hB.isClique b1 b2 h2).2 ?_
        (hA.isClique a2 a1 (Ne.symm h1)).2
      · rintro rfl; exact dj a1 b2
      · rintro rfl; exact dj a2 b1
      · change ⟪x b', x a'⟫_ℝ = 0
        rw [real_inner_comm]; exact h'

open Classical in
/-- The pairs of bases that share a ray: `2 H = ∑ r (r - 1)`. -/
theorem sharing (hx : IsRays x) : {p ∈ bases x ×ˢ bases x | p.1 ≠ p.2 ∧ ¬Disjoint p.1 p.2}.card = ∑ v, mult (bases x) v * (mult (bases x) v - 1) := by
  have e : {p ∈ bases x ×ˢ bases x | p.1 ≠ p.2 ∧ ¬Disjoint p.1 p.2} = Finset.univ.biUnion fun v => {t ∈ bases x | v ∈ t}.offDiag := by
    ext ⟨A, B⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_offDiag, Finset.not_disjoint_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, v, h4, h5⟩; exact ⟨v, ⟨h1, h4⟩, ⟨h2, h5⟩, h3⟩
    · rintro ⟨v, ⟨h1, h4⟩, ⟨h2, h5⟩, h3⟩; exact ⟨⟨h1, h2⟩, h3, v, h4, h5⟩
  rw [e, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.offDiag_card]; unfold mult; rw [Nat.mul_sub, mul_one]
  · intro u _ v _ huv
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨A, B⟩ h1 h2
    simp only [Finset.mem_offDiag, Finset.mem_filter] at h1 h2
    exact huv (share_one hx (mem_bases.1 h1.1.1) (mem_bases.1 h1.2.1.1) h1.2.2 h1.1.2 h1.2.1.2 h2.1.2 h2.2.1.2)

open Classical in
/-- The pairs of bases in contact, by the unique right angle between them. -/
theorem contacts (hx : IsRays x) : (inContact x).card =
    (∑ p ∈ mates x, (mult (bases x) p.1 - 1) * (mult (bases x) p.2 - 1)) + ∑ p ∈ extras x, mult (bases x) p.1 * mult (bases x) p.2 := by
  let g : V × V → Finset (Finset V × Finset V) := fun p => {q ∈ bases x ×ˢ bases x | Disjoint q.1 q.2 ∧ p.1 ∈ q.1 ∧ p.2 ∈ q.2}
  have dis : Disjoint (mates x) (extras x) := Finset.disjoint_left.2 fun p h1 h2 => (Finset.mem_filter.1 h2).2.2.2 (Finset.mem_filter.1 h1).2.2
  have perp : ∀ p ∈ mates x ∪ extras x, p.1 ≠ p.2 ∧ ⟪x p.1, x p.2⟫_ℝ = 0 := fun p hp => by
    rcases Finset.mem_union.1 hp with h | h
    · obtain ⟨-, h1, t, ht, h2, h3⟩ := Finset.mem_filter.1 h
      exact ⟨h1, ((mem_bases.1 ht).isClique h2 h3 h1).2⟩
    · exact ⟨(Finset.mem_filter.1 h).2.1, (Finset.mem_filter.1 h).2.2.1⟩
  have e : inContact x = (mates x ∪ extras x).biUnion g := by
    ext ⟨A, B⟩
    simp only [inContact, g, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨h1, h2, a, ha, b, hb, h⟩
      have hab : a ≠ b := fun e => Finset.disjoint_left.1 h2 ha (e ▸ hb)
      refine ⟨(a, b), ?_, h1, h2, ha, hb⟩
      by_cases hc : ∃ t ∈ bases x, a ∈ t ∧ b ∈ t
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hab, hc⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hab, h, hc⟩)
    · rintro ⟨p, hp, h1, h2, h3, h4⟩
      exact ⟨h1, h2, _, h3, _, h4, (perp p hp).2⟩
  rw [e, Finset.card_biUnion, Finset.sum_union dis]
  · congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨-, hne, t, ht, p1, p2⟩ := Finset.mem_filter.1 hp
      have hB := fun {s} (h : s ∈ bases x) => mem_bases.1 h
      have : g p = ({s ∈ bases x | p.1 ∈ s}.erase t) ×ˢ ({s ∈ bases x | p.2 ∈ s}.erase t) := by
        ext ⟨A, B⟩
        simp only [g, Finset.mem_filter, Finset.mem_product, Finset.mem_erase]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
          exact ⟨⟨fun e => Finset.disjoint_left.1 h3 (e ▸ p2) h5, h1, h4⟩, fun e => Finset.disjoint_left.1 h3 h4 (e ▸ p1), h2, h5⟩
        · rintro ⟨⟨n1, h1, h4⟩, n2, h2, h5⟩
          refine ⟨⟨h1, h2⟩, Finset.disjoint_left.2 fun w w1 w2 => ?_, h4, h5⟩
          have nw1 : w ≠ p.1 := fun e => n2 (by
            by_contra hBt; exact hne (share_one hx (hB h2) (hB ht) hBt (e ▸ w2) p1 h5 p2))
          have nw2 : w ≠ p.2 := fun e => n1 (by
            by_contra hAt; exact hne (share_one hx (hB h1) (hB ht) hAt h4 p1 (e ▸ w1) p2))
          have wt : w ∈ t := by
            by_contra hw
            exact no_second hx (hB ht) hw p1 p2 hne ((hB h1).isClique w1 h4 nw1).2 ((hB h2).isClique w2 h5 nw2).2
          exact n1 (by by_contra hAt; exact nw1 (share_one hx (hB h1) (hB ht) hAt w1 wt h4 p1))
      rw [this, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨ht, p1⟩), Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨ht, p2⟩)]
      rfl
    · refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨-, hne, h0, hno⟩ := Finset.mem_filter.1 hp
      have hB := fun {s} (h : s ∈ bases x) => mem_bases.1 h
      have : g p = {s ∈ bases x | p.1 ∈ s} ×ˢ {s ∈ bases x | p.2 ∈ s} := by
        ext ⟨A, B⟩
        simp only [g, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩; exact ⟨⟨h1, h4⟩, h2, h5⟩
        · rintro ⟨⟨h1, h4⟩, h2, h5⟩
          refine ⟨⟨h1, h2⟩, Finset.disjoint_left.2 fun w w1 w2 => ?_, h4, h5⟩
          have nw1 : w ≠ p.1 := fun e => hno ⟨B, h2, e ▸ w2, h5⟩
          have nw2 : w ≠ p.2 := fun e => hno ⟨A, h1, h4, e ▸ w1⟩
          exact hno ⟨{w, p.1, p.2}, mem_bases.2 (SimpleGraph.is3Clique_iff.2 ⟨w, p.1, p.2, (hB h1).isClique w1 h4 nw1, (hB h2).isClique w2 h5 nw2,
            ⟨hne, h0⟩, rfl⟩), by simp, by simp⟩
      rw [this, Finset.card_product]
      rfl
  · intro p hp q hq hpq
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨A, B⟩ h1 h2
    simp only [g, Finset.mem_filter, Finset.mem_product] at h1 h2
    obtain ⟨⟨hA, hB⟩, hd, a1, b1⟩ := h1
    obtain ⟨-, -, a2, b2⟩ := h2
    have := one_contact hx (mem_bases.1 hA) (mem_bases.1 hB) hd a1 b1 a2 b2
      (perp p hp).2 (perp q hq).2
    exact hpq (Prod.ext this.1 this.2)

open Classical in
/-- **055c, section 5, the incidence identity**: `T (T - 1) = 2 H + 2 W + 2 ∑ r(u) r(v) + 2 U₀`, every sum over ordered pairs. -/
theorem incidences (hx : IsRays x) : (bases x).card * ((bases x).card - 1) = (∑ v, mult (bases x) v * (mult (bases x) v - 1)) +
    (∑ p ∈ mates x, (mult (bases x) p.1 - 1) * (mult (bases x) p.2 - 1)) + (∑ p ∈ extras x, mult (bases x) p.1 * mult (bases x) p.2) + (apart x).card := by
  rw [← sharing hx, add_assoc (Finset.card _), ← contacts hx, add_assoc]
  have h1 := Finset.card_filter_add_card_filter_not (s := (bases x).offDiag) (fun p => Disjoint p.1 p.2)
  have h2 := Finset.card_filter_add_card_filter_not (s := {p ∈ bases x ×ˢ bases x | Disjoint p.1 p.2}) (fun p => ∃ a ∈ p.1, ∃ b ∈ p.2, ⟪x a, x b⟫_ℝ = 0)
  rw [Finset.filter_filter, Finset.filter_filter] at h2
  have ne : ∀ {A B}, A ∈ bases x → Disjoint A B → A ≠ B := fun {A B} hA h e => by
    subst e
    have := (mem_bases.1 hA).card_eq
    rw [disjoint_self.1 h] at this
    simp at this
  have e1 : {p ∈ (bases x).offDiag | Disjoint p.1 p.2} = {p ∈ bases x ×ˢ bases x | Disjoint p.1 p.2} := by
    ext ⟨A, B⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product]
    exact ⟨fun ⟨⟨a, b, _⟩, d⟩ => ⟨⟨a, b⟩, d⟩, fun ⟨⟨a, b⟩, d⟩ => ⟨⟨a, b, ne a d⟩, d⟩⟩
  have e2 : {p ∈ (bases x).offDiag | ¬Disjoint p.1 p.2} = {p ∈ bases x ×ˢ bases x | p.1 ≠ p.2 ∧ ¬Disjoint p.1 p.2} := by
    ext ⟨A, B⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product]
    tauto
  rw [e1, e2, Finset.offDiag_card] at h1
  unfold inContact apart
  rw [Nat.mul_sub, mul_one]
  omega

open Classical in
/-- `m(v)`: the number of extra neighbours. -/
noncomputable def extraDeg (x : V → E) (v : V) : ℕ := (Finset.univ.filter fun u => (v, u) ∈ extras x).card

open Classical in
/-- **055c, section 5, the bound used for (6)**: `∑ (2 r(v) - 1) m(v) ≤ K`, for rays that are all in bases. -/
theorem extra_budget (hx : IsRays x) (cov : ∀ v, 1 ≤ mult (bases x) v) : (∑ v, (2 * mult (bases x) v - 1) * extraDeg x v) +
    (∑ v, mult (bases x) v * (mult (bases x) v - 1)) + (∑ p ∈ mates x, (mult (bases x) p.1 - 1) * (mult (bases x) p.2 - 1)) ≤
      (bases x).card * ((bases x).card - 1) := by
  rw [incidences hx]
  have fib : ∀ f : V → ℕ, ∑ p ∈ extras x, f p.1 = ∑ v, f v * extraDeg x v := fun f => by
    rw [← Finset.sum_fiberwise_of_maps_to (s := extras x) (t := Finset.univ) (g := Prod.fst) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => f v) (fun p hp => by rw [(Finset.mem_filter.1 hp).2]), Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    refine Finset.card_bij (fun p _ => p.2) (fun p hp => ?_) (fun p hp q hq h => ?_) fun u hu => ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← h2]; exact h1⟩
    · exact Prod.ext ((Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hq).2.symm) h
    · exact ⟨(v, u), Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hu).2, rfl⟩, rfl⟩
  have sym : ∑ p ∈ extras x, mult (bases x) p.2 = ∑ p ∈ extras x, mult (bases x) p.1 := by
    refine Finset.sum_bij (fun p _ => p.swap) (fun p hp => ?_) (fun p _ q _ h => Prod.swap_injective h) (fun p hp => ⟨p.swap, ?_, Prod.swap_swap p⟩)
      fun _ _ => rfl
    all_goals
      obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hp
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.symm, by rw [Prod.fst_swap, Prod.snd_swap, real_inner_comm]; exact h2,
        fun ⟨t, ht, a, b⟩ => h3 ⟨t, ht, b, a⟩⟩
  have h1 : ∑ p ∈ extras x, (2 * mult (bases x) p.1 - 1) ≤ ∑ p ∈ extras x, mult (bases x) p.1 * mult (bases x) p.2 := by
    have h2 : ∑ p ∈ extras x, (2 * mult (bases x) p.1 - 1) + (extras x).card = ∑ p ∈ extras x, (mult (bases x) p.1 + mult (bases x) p.2) := by
      rw [Finset.sum_add_distrib, sym, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by have := cov p.1; omega
    have h3 : ∑ p ∈ extras x, (mult (bases x) p.1 + mult (bases x) p.2) ≤ ∑ p ∈ extras x, (mult (bases x) p.1 * mult (bases x) p.2 + 1) :=
      Finset.sum_le_sum fun p _ => by
        obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (cov p.1)
        obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (cov p.2)
        rw [ha, hb]; nlinarith [Nat.zero_le (a * b)]
    have h4 : ∑ p ∈ extras x, (mult (bases x) p.1 * mult (bases x) p.2 + 1) = ∑ p ∈ extras x, mult (bases x) p.1 * mult (bases x) p.2 + (extras x).card := by
      rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_ones]
    rw [h4] at h3
    omega
  rw [fib fun v => 2 * mult (bases x) v - 1] at h1
  omega

end PentagonCut
