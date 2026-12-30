import SharedOnce.Core
import SevenCaps.Main
import OneException.Main

/-!
# Five odd rings give a colouring

The five rays of the perfect matching of the core get 1; the other bases, at most seven, are met by the rays near one direction,
chosen orthogonal to the at most two rays that form an extra pair with a shared ray.
-/

open scoped InnerProductSpace
open Classical TriangleRules
open NoFourfold (Covered Shared through)
open OddCycles FlatBudget

namespace SharedOnce
variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-! ### From five rings to a web -/

/-- An odd ring meets the bases in an even number of rays. -/
lemma ring_even (hT : Turns.Bases x T) {R U : Finset V} (two : ∀ v ∈ U, (linked T v).card = 2)
    (f : ∀ v ∈ R, (linked T v).card = 2 ∧ ∀ A ∈ linked T v, ∃ w ∈ A, w ≠ v ∧ w ∈ R ∧ ∀ u ∈ A, u ∈ R → u = v ∨ u = w) :
    ∀ v ∈ U, ∀ A ∈ linked T v, ∀ u ∈ A, ∀ w ∈ A, v ≠ u → v ≠ w → u ≠ w →
      (decide (v ∈ R) ^^ (decide (u ∈ R) ^^ decide (w ∈ R))) = false := by
  intro v hv A hA u hu w hw vu vw uw
  have vA := (Finset.mem_filter.1 hA).2.1
  have cA := (hT A (Finset.mem_filter.1 hA).1).card_eq
  have eA : ({v, u, w} : Finset V) = A := Finset.eq_of_subset_of_card_le (by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
    (by rw [cA, Finset.card_eq_three.2 ⟨v, u, w, vu, vw, uw, rfl⟩])
  have g : ∀ a ∈ A, a ∈ R → ∃ b ∈ A, b ≠ a ∧ b ∈ R ∧ ∀ c ∈ A, c ∈ R → c = a ∨ c = b := fun a ha hR =>
    (f a hR).2 A (linked_move (two v hv) hA ha)
  have inA : ∀ b ∈ A, b = v ∨ b = u ∨ b = w := fun b hb => by rw [← eA] at hb; simpa using hb
  by_cases a1 : v ∈ R <;> by_cases a2 : u ∈ R <;> by_cases a3 : w ∈ R <;> simp only [a1, a2, a3, decide_true, decide_false] <;>
    first
    | rfl
    | exfalso
  · obtain ⟨b, -, -, -, hb⟩ := g v vA a1
    have h1 := (hb u hu a2).resolve_left vu.symm
    have h2 := (hb w hw a3).resolve_left vw.symm
    exact uw (h1.trans h2.symm)
  · obtain ⟨b, bA, bv, bR, -⟩ := g v vA a1
    rcases inA b bA with rfl | rfl | rfl <;> contradiction
  · obtain ⟨b, bA, bv, bR, -⟩ := g u hu a2
    rcases inA b bA with rfl | rfl | rfl <;> contradiction
  · obtain ⟨b, bA, bv, bR, -⟩ := g w hw a3
    rcases inA b bA with rfl | rfl | rfl <;> contradiction

/-- **Five odd rings**: four of them, with the types they give. -/
lemma exists_web (hx : BowTies.IsRays x) (hT : Turns.Bases x T) (hF : FlatBudget.Flat T) (h5 : 5 ≤ (oddRings T).card) :
    ∃ U : Finset V, ∃ q : V → F, Web T U q ∧ U.Nonempty ∧ ∀ s, s ≠ zero → (U.filter fun v => q v = s).card + 11 ≤ U.card := by
  have nb : ∀ v, (linked T v).card ≤ 2 := fun v => le_trans (Finset.card_le_card fun B hB =>
    FlatBudget.mem_through.2 ⟨(Finset.mem_filter.1 hB).1, (Finset.mem_filter.1 hB).2.1⟩) (hF v)
  obtain ⟨R₁, h1, R₂, h2, R₃, h3, n12, n13, n23⟩ := Finset.two_lt_card.1 (show 2 < (oddRings T).card by omega)
  obtain ⟨R₄, h4, n4⟩ : ∃ R₄ ∈ oddRings T, R₄ ∉ ({R₁, R₂, R₃, symmDiff R₁ (symmDiff R₂ R₃)} : Finset (Finset V)) := by
    by_contra hc
    push Not at hc
    have := (Finset.card_le_card (show oddRings T ⊆ _ from fun R hR => hc R hR)).trans Finset.card_le_four
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at n4
  obtain ⟨n14, n24, n34, n0⟩ := n4
  obtain ⟨o1, -, f1⟩ := ring_facts nb h1
  obtain ⟨o2, -, f2⟩ := ring_facts nb h2
  obtain ⟨o3, -, f3⟩ := ring_facts nb h3
  obtain ⟨o4, -, f4⟩ := ring_facts nb h4
  let U := R₁ ∪ (R₂ ∪ (R₃ ∪ R₄))
  let q : V → F := fun v => (decide (v ∈ R₁), decide (v ∈ R₂), decide (v ∈ R₃), decide (v ∈ R₄))
  have two : ∀ v ∈ U, (linked T v).card = 2 := fun v hv => by
    simp only [U, Finset.mem_union] at hv
    rcases hv with h | h | h | h
    · exact (f1 v h).1
    · exact (f2 v h).1
    · exact (f3 v h).1
    · exact (f4 v h).1
  have mem : ∀ v, v ∈ U ↔ q v ≠ zero := fun v => by
    simp only [U, q, zero, o, Finset.mem_union, ne_eq, Prod.mk.injEq, decide_eq_false_iff_not]; tauto
  have hN : Web T U q := ⟨mem, two, fun v hv A hA u hu w hw a b c =>
    Prod.ext (ring_even hT two f1 v hv A hA u hu w hw a b c) (Prod.ext (ring_even hT two f2 v hv A hA u hu w hw a b c)
      (Prod.ext (ring_even hT two f3 v hv A hA u hu w hw a b c) (ring_even hT two f4 v hv A hA u hu w hw a b c)))⟩
  have s1 : R₁ ⊆ U := fun v h => by simp [U, h]
  have s2 : R₂ ⊆ U := fun v h => by simp [U, h]
  have s3 : R₃ ⊆ U := fun v h => by simp [U, h]
  have s4 : R₄ ⊆ U := fun v h => by simp [U, h]
  have one : ∀ {R : Finset V}, R ⊆ U → Odd R.card → ∀ b : Bool,
      decide (Odd (U.filter fun v => (b && decide (v ∈ R)) = true).card) = b := by
    intro R hR h b
    cases b
    · simp
    · have : (U.filter fun v => (true && decide (v ∈ R)) = true) = R := by
        ext v; simp only [Bool.true_and, decide_eq_true_eq, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hR h, h⟩⟩
      rw [this]; simpa using h
  have par : ∀ a, decide (Odd (on U q a).card) = wt a := by
    intro a
    have e := parity U (fun v => a.1 && decide (v ∈ R₁)) fun v => (a.2.1 && decide (v ∈ R₂)) ^^ ((a.2.2.1 && decide (v ∈ R₃)) ^^
      (a.2.2.2 && decide (v ∈ R₄)))
    rw [parity U (fun v => a.2.1 && decide (v ∈ R₂)), parity U (fun v => a.2.2.1 && decide (v ∈ R₃)), one s1 o1, one s2 o2, one s3 o3,
      one s4 o4] at e
    refine Eq.trans ?_ (e.trans (by simp [wt, dot, full]))
    rfl
  have od : ∀ a, wt a = true → Odd (on U q a).card := fun a h => by have := par a; rw [h] at this; simpa using this
  have ev : ∀ a, wt a = false → Even (on U q a).card := fun a h => by have := par a; rw [h] at this; simpa using this
  have ne : ∀ a, a ≠ zero → (on U q a).Nonempty := by
    intro a ha
    by_cases hw : wt a = true
    · exact Finset.card_pos.1 (od a hw).pos
    by_contra hc
    have h : ∀ v, dot a (q v) = false := fun v => by
      by_cases hv : v ∈ U
      · by_contra h
        exact hc ⟨v, Finset.mem_filter.2 ⟨hv, by simpa using h⟩⟩
      · have : q v = zero := by by_contra h; exact hv ((mem v).2 h)
        rw [this]; simp [dot, zero, o]
    have eq : ∀ {R S : Finset V}, (∀ v, (decide (v ∈ R) ^^ decide (v ∈ S)) = false) → R = S := fun h => by
      ext v; simpa using h v
    obtain ⟨a1, a2, a3, a4⟩ := a
    cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;>
      simp only [dot, q, Bool.true_and, Bool.false_and, Bool.false_xor, Bool.xor_false] at h <;>
      first
      | exact ha rfl
      | exact hw rfl
      | exact n12 (eq h)
      | exact n13 (eq h)
      | exact n23 (eq h)
      | exact n14 (eq h).symm
      | exact n24 (eq h).symm
      | exact n34 (eq h).symm
      | skip
    refine n0 (Finset.ext fun v => ?_)
    have := h v
    rw [Finset.mem_symmDiff, Finset.mem_symmDiff]
    by_cases b1 : v ∈ R₁ <;> by_cases b2 : v ∈ R₂ <;> by_cases b3 : v ∈ R₃ <;> by_cases b4 : v ∈ R₄ <;> simp [b1, b2, b3, b4] at this ⊢
  exact ⟨U, q, hN, (Finset.card_pos.1 o1.pos).mono s1, fun s hs => rare hx hT hN ne od ev hs⟩

/-! ### The colouring -/

/-- A direction orthogonal to two vectors. -/
lemma exists_normal {Z : Finset V} (h : Z.card ≤ 2) (x : V → E) : ∃ p : E, p ≠ 0 ∧ ∀ z ∈ Z, ⟪p, x z⟫_ℝ = 0 := by
  let K := Submodule.span ℝ ((Z.image x : Finset E) : Set E)
  have hK : Module.finrank ℝ K ≤ 2 := (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans h)
  have : Kᗮ ≠ ⊥ := fun e => by
    have := Submodule.finrank_add_finrank_orthogonal K
    rw [e, finrank_bot, finrank_euclideanSpace, Fintype.card_fin] at this
    omega
  obtain ⟨p, hp, p0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  refine ⟨p, p0, fun z hz => ?_⟩
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal K p).1 hp _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem x hz)))

/-- **At most four odd rings.** -/
theorem fourRings : FourRings := by
  intro V _ x T hx hT hF unc hw ht hM hB
  by_contra h5
  obtain ⟨U, q, hN, ne, rare⟩ := exists_web hx hT hF (by omega)
  have shU : ∀ v ∈ U, Shared T v := fun v hv => by
    obtain ⟨A, hA, -, vA⟩ := other hN hv ∅
    obtain ⟨B, hB, n, vB⟩ := other hN hv A
    exact ⟨A, hA, B, hB, n.symm, vA, vB⟩
  have sub : U ⊆ Finset.univ.filter (Shared T) := fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, shU v hv⟩
  have h13 : U.card ≤ 13 := (Finset.card_le_card sub).trans hw
  obtain ⟨c13, c10, m, hm⟩ := core_ten hx hT hF hN h13 rare ne
  -- all shared rays lie on the rings
  have allU : ∀ v, Shared T v → v ∈ U := fun v hv => by
    rw [Finset.eq_of_subset_of_card_le sub (by rw [c13]; exact hw)]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
  let L := T.filter fun A => A ∉ core T U
  have cL : L.card ≤ 7 := by
    have := Finset.card_filter_add_card_filter_not (s := T) (fun A => A ∈ core T U)
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (show core T U ⊆ T from Finset.filter_subset _ _), c10] at this
    change _ + L.card = _ at this
    omega
  -- the rays with an extra pair at a shared ray
  let Z := (Finset.univ.filter (Shared T)).biUnion fun v => (extraGraph (orthGraph x) T).neighborFinset v
  have cZ : Z.card ≤ 2 := Finset.card_biUnion_le.trans hM
  obtain ⟨p, p0, hp⟩ := exists_normal cZ x
  obtain ⟨u, up, hu⟩ := SevenCaps.uncovered hx.ne_zero p0 (F := L) (fun t h => hT t (Finset.mem_filter.1 h).1) cL
  have : Nonempty V := ⟨ne.choose⟩
  -- the rays of the matching
  have hr : ∀ A ∈ core T U, ∃ v ∈ U, v ∈ A ∧ v ∈ m A := fun A hA => (hm A hA).2.1.2
  choose! r rU rA rm using hr
  have mT : ∀ A ∈ core T U, m A ∈ T ∧ m A ≠ A := fun A hA => ⟨(mem_core.1 (hm A hA).1).1, (hm A hA).2.1.1.symm⟩
  have only : ∀ A ∈ core T U, ∀ D ∈ T, r A ∈ D → D = A ∨ D = m A := fun A hA D hD h => by
    by_contra hc
    push Not at hc
    exact hc.2 (flat_three hF (mem_core.1 hA).1 hD (mT A hA).1 (rA A hA) h (rm A hA) hc.1.symm (mT A hA).2.symm)
  have coreD : ∀ A ∈ core T U, ∀ D ∈ T, r A ∈ D → D ∈ core T U := fun A hA D hD h => mem_core.2 ⟨hD, _, h, rU A hA⟩
  -- a shared ray and a ray of a shared base or an extra pair
  have alt : ∀ {v w : V}, (orthGraph x).Adj v w → Covered T v → Covered T w → (∃ D ∈ T, v ∈ D ∧ w ∈ D) ∨ (extraGraph (orthGraph x) T).Adj v w := by
    intro v w a cv cw
    by_cases h : ∃ D ∈ T, v ∈ D ∧ w ∈ D
    · exact Or.inl h
    · push Not at h; exact Or.inr ⟨⟨a, h⟩, cv, cw⟩
  have rr : ∀ A ∈ core T U, ∀ B ∈ core T U, ¬(orthGraph x).Adj (r A) (r B) := by
    intro A hA B hB a
    rcases alt a ⟨A, (mem_core.1 hA).1, rA A hA⟩ ⟨B, (mem_core.1 hB).1, rA B hB⟩ with ⟨D, hD, h1, h2⟩ | h
    · -- `D` is in both pairs of the matching
      have key : B = A ∨ B = m A := by
        rcases only A hA D hD h1 with e | e <;> rcases only B hB D hD h2 with e' | e'
        · exact Or.inl (e'.symm.trans e)
        · right; rw [← e, e', (hm B hB).2.2]
        · exact Or.inr (e'.symm.trans e)
        · left; rw [← (hm B hB).2.2, ← e', e, (hm A hA).2.2]
      rcases key with e | e
      · exact a.ne (by rw [e])
      · refine (mT A hA).2.symm (share_two hx hT (mem_core.1 hA).1 (mT A hA).1 a.ne (rA A hA) ?_ (rm A hA) (by rw [← e]; exact rA B hB))
        have := rm B hB
        rwa [e, (hm A hA).2.2, ← e] at this
    · have : 0 < numInner (orthGraph x) T := Finset.card_pos.2 ⟨s(r A, r B), Finset.mem_filter.2
        ⟨by rw [SimpleGraph.mem_edgeFinset]; exact h, by simp [shU _ (rU A hA), shU _ (rU B hB)]⟩⟩
      omega
  have rz : ∀ A ∈ core T U, ∀ D ∈ L, ∀ z ∈ D, Exchange.Near u (x z) → ¬(orthGraph x).Adj (r A) z := by
    intro A hA D hD z zD hz a
    obtain ⟨hD, nD⟩ := Finset.mem_filter.1 hD
    rcases alt a ⟨A, (mem_core.1 hA).1, rA A hA⟩ ⟨D, hD, zD⟩ with ⟨D', hD', h1, h2⟩ | h
    · have hc := coreD A hA D' hD' h1
      have : z ∈ U := allU z ⟨D, hD, D', hD', fun e => nD (e ▸ hc), zD, h2⟩
      exact nD (mem_core.2 ⟨hD, z, zD, this⟩)
    · have : z ∈ Z := Finset.mem_biUnion.2 ⟨r A, Finset.mem_filter.2 ⟨Finset.mem_univ _, shU _ (rU A hA)⟩, by
        rw [SimpleGraph.mem_neighborFinset]; exact h⟩
      exact Exchange.near_not_orth up hz (hp z this)
  obtain ⟨t, ht, hc⟩ := unc {v | (∃ A ∈ core T U, v = r A) ∨ (∃ D ∈ L, v ∈ D) ∧ Exchange.Near u (x v)} (by
    rintro v (⟨A, hA, rfl⟩ | ⟨⟨D, hD, vD⟩, hv⟩) w (⟨B, hB, rfl⟩ | ⟨⟨D', hD', wD⟩, hw⟩)
    · exact rr A hA B hB
    · exact rz A hA D' hD' w wD hw
    · exact fun a => rz B hB D hD v vD hv a.symm
    · exact fun a => Exchange.near_not_orth hv hw a.2)
  by_cases h : t ∈ core T U
  · exact hc (r t) (rA t h) (Or.inl ⟨t, h, rfl⟩)
  · have tL : t ∈ L := Finset.mem_filter.2 ⟨ht, h⟩
    obtain ⟨a, at', ha⟩ := hu t tL
    exact hc a at' (Or.inr ⟨⟨t, tL, at'⟩, ha⟩)

end SharedOnce
