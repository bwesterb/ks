import FifthNeighbour.Selections

/-! The theorem for any pole and any list of bases, and section 7: horizontals that can be ignored. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches

set_option linter.unusedSectionVars false

namespace FifthNeighbour

/-- **The theorem for any vector `p ≠ 0` and any list `T` of bases**: if no choice of 1s off the line of `p` meets `T`, and the
bases of `T` without a ray perpendicular to `p` are five on thirteen rays, at least five rays are perpendicular to `p`. -/
theorem five_horizontals {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p : E} (hx : IsRays x) (hT : Bases x T)
    (hp : p ≠ 0) (hB : Blocks x T p) (h5 : (untouched x T p).card = 5) (h13 : (usedRays x T p).card = 13) :
    5 ≤ (Finset.univ.filter fun h => Horizontal x p h).card := by
  by_contra! hH
  -- two rays occur twice
  have h1 := sum_used (x := x) (p := p) hT
  have h2 : ∀ u, mult x T p u ≤ 2 := fun u => by have := mult_le hx hT hp hB u; omega
  have h3 : ∑ u ∈ usedRays x T p, mult x T p u ≤ ∑ u ∈ usedRays x T p, (1 + if mult x T p u = 2 then 1 else 0) := by
    refine Finset.sum_le_sum fun u _ => ?_
    have := h2 u
    split_ifs <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter] at h3
  obtain ⟨u, hu, w, hw, n⟩ := Finset.one_lt_card.1 (by omega : 1 < ((usedRays x T p).filter fun u => mult x T p u = 2).card)
  obtain ⟨a, b, h, h', k, k', X, Y, A, g, D, C⟩ := exists_conf hx hT hp hB h5 (by omega) n (Finset.mem_filter.1 hu).2
    (Finset.mem_filter.1 hw).2
  obtain ⟨b, k, k', X, Y, A, g, D, I, O, C, S | S⟩ := C.shapes hx hT hp
  · exact C.not_together hx hT hp hB S
  · exact C.not_apart hx hT hp hB S

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p : E}

/-- The horizontal `s` has no neighbour in the untouched bases. -/
def NoContact (x : V → E) (T : Finset (Finset V)) (p : E) (s : V) : Prop := ∀ u ∈ usedRays x T p, ¬Orth x s u

/-- **The horizontals of section 7 that can be ignored**, besides a set `H` of others:
1. unpaired, no neighbour in the untouched bases;
2. unpaired, at most the neighbour `u` in the untouched bases, and every base at `s` contains `u`;
3. a pair, one of which has no neighbour in the untouched bases, while every base at the other one contains both. -/
def Idle (x : V → E) (T : Finset (Finset V)) (p : E) (H : Finset V) (s : V) : Prop :=
  (∀ s', Horizontal x p s' → ¬Orth x s s') ∧ (NoContact x T p s ∨
      ∃ u, (∀ w ∈ usedRays x T p, Orth x s w → w = u) ∧ ∀ t ∈ T, s ∈ t → u ∈ t) ∨
    ∃ s', Horizontal x p s' ∧ s' ∉ H ∧ Orth x s s' ∧
      (NoContact x T p s ∧ (∀ t ∈ T, s' ∈ t → s ∈ t) ∨ NoContact x T p s' ∧ ∀ t ∈ T, s ∈ t → s' ∈ t)

/-- **Section 7.**  Under the same hypotheses, whatever four horizontals are put aside, another one is not of the three kinds. -/
theorem busy_horizontal (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (h5 : (untouched x T p).card = 5)
    (h13 : (usedRays x T p).card = 13) {H : Finset V} (hH : H.card ≤ 4) :
    ∃ s, Horizontal x p s ∧ s ∉ H ∧ ¬Idle x T p H s := by
  by_contra! idle
  let R : V → Prop := fun u => Horizontal x p u → u ∈ H
  let ι : {u // R u} ↪ V := Function.Embedding.subtype R
  let x' : {u // R u} → E := fun u => x u
  let T' : Finset (Finset {u // R u}) := Finset.univ.filter fun t => t.map ι ∈ T
  have hx' : IsRays x' := ⟨fun u => hx.ne_zero u, fun u w n => hx.not_parallel u w fun e => n (Subtype.ext e)⟩
  have lift : ∀ t : Finset V, (∀ u ∈ t, R u) → ∃ t' : Finset {u // R u}, t'.map ι = t := by
    intro t ht
    refine ⟨t.subtype R, ?_⟩
    rw [Finset.subtype_map]
    exact Finset.filter_true_of_mem ht
  have mem' : ∀ {t : Finset {u // R u}}, t ∈ T' ↔ t.map ι ∈ T := by intro t; simp [T']
  have hT' : Bases x' T' := by
    intro t ht
    have b := hT _ (mem'.1 ht)
    refine ⟨fun u hu w hw n => ?_, by rw [← b.2, Finset.card_map]⟩
    have n' : (u : V) ≠ w := fun e => n (Subtype.ext e)
    exact ⟨n, (b.1 (Finset.mem_coe.2 (Finset.mem_map_of_mem ι hu)) (Finset.mem_coe.2 (Finset.mem_map_of_mem ι hw)) n').2⟩
  have unt : (untouched x' T' p).map (Finset.mapEmbedding ι).toEmbedding = untouched x T p := by
    ext t
    rw [Finset.mem_map]
    constructor
    · rintro ⟨t', ht', rfl⟩
      obtain ⟨h1, h2⟩ := mem_untouched.1 ht'
      refine mem_untouched.2 ⟨mem'.1 h1, fun u hu => ?_⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hu
      exact h2 w hw
    · intro ht
      obtain ⟨h1, h2⟩ := mem_untouched.1 ht
      obtain ⟨t', rfl⟩ := lift t fun u hu q => absurd q (h2 u hu)
      exact ⟨t', mem_untouched.2 ⟨mem'.2 h1, fun u hu => h2 _ (Finset.mem_map_of_mem ι hu)⟩, rfl⟩
  have use : (usedRays x' T' p).map ι = usedRays x T p := by
    ext u
    unfold usedRays
    rw [← unt]
    simp only [Finset.mem_map, Finset.mem_biUnion, id]
    constructor
    · rintro ⟨w, ⟨t, ht, hw⟩, rfl⟩; exact ⟨_, ⟨t, ht, rfl⟩, Finset.mem_map_of_mem ι hw⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, hu⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hu
      exact ⟨w, ⟨t, ht, hw⟩, rfl⟩
  have few : (Finset.univ.filter fun h => Horizontal x' p h).card ≤ 4 := by
    refine le_trans ?_ hH
    rw [← Finset.card_map ι]
    refine Finset.card_le_card fun u hu => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hu
    exact w.2 (Finset.mem_filter.1 hw).2
  -- so the bases without other horizontals have a choice off the pole
  have nB : ¬Blocks x' T' p := fun hB' => by
    have := five_horizontals hx' hT' hp hB' (by rw [← h5, ← unt, Finset.card_map]) (by rw [← h13, ← use, Finset.card_map])
    omega
  unfold Blocks at nB
  push Not at nB
  obtain ⟨c', c1, c2, c3⟩ := nB
  -- drop the unused neighbours of the other horizontals
  let c0 : Set V := {u | (∃ w ∈ c', (w : V) = u) ∧ (u ∈ usedRays x T p ∨ ∀ s, Horizontal x p s → s ∉ H → ¬Orth x s u)}
  have c0R : ∀ u ∈ c0, R u := by rintro _ ⟨⟨w, -, rfl⟩, -⟩; exact w.2
  have c0f : ∀ u ∈ c0, ∀ w ∈ c0, ¬Orth x u w := by
    rintro _ ⟨⟨u, hu, rfl⟩, -⟩ _ ⟨⟨w, hw, rfl⟩, -⟩ o
    exact c1 u hu w hw (fun e => orth_ne hx o (congrArg _ e)) o
  have c0p : ∀ u ∈ c0, ∀ r : ℝ, x u ≠ r • p := by rintro _ ⟨⟨u, hu, rfl⟩, -⟩; exact c2 u hu
  have c0m : ∀ t ∈ T, (∀ u ∈ t, R u) → ∃ u ∈ t, u ∈ c0 := by
    intro t ht hR
    obtain ⟨t', rfl⟩ := lift t hR
    obtain ⟨w, hw, hwc⟩ := c3 t' (mem'.2 ht)
    have hw' := Finset.mem_map_of_mem ι hw
    refine ⟨ι w, hw', ⟨w, hwc, rfl⟩, ?_⟩
    by_cases hu : t'.map ι ∈ untouched x T p
    · exact Or.inl (Finset.mem_biUnion.2 ⟨_, hu, hw'⟩)
    · right
      intro s hs hsH o
      -- a touched base with a neighbour of another horizontal contains it
      obtain ⟨g, hg, gh⟩ : ∃ g ∈ t'.map ι, Horizontal x p g := by
        by_contra! q; exact hu (mem_untouched.2 ⟨ht, q⟩)
      have gH := hR g hg gh
      have b := hT _ ht
      have o' : (g : V) ≠ ι w → Orth x g (ι w) := fun n => base_orth b hg hw' n
      by_cases e : g = ι w
      · -- `w` is horizontal: its mate `s` would not be idle
        have ow : Orth x s g := e ▸ o
        rcases idle s hs hsH with ⟨q, -⟩ | ⟨s', hs', hs'H, os, -⟩
        · exact q g gh ow
        · exact hs'H (mate_unique hx hp hs hs' gh os ow ▸ gH)
      · by_cases wh : Horizontal x p (ι w)
        · rcases idle s hs hsH with ⟨q, -⟩ | ⟨s', hs', hs'H, os, -⟩
          · exact q _ wh o
          · exact hs'H (mate_unique hx hp hs hs' wh os o ▸ w.2 wh)
        · exact hsH (foot_unique hx hp ⟨wh, c2 w hwc⟩ hs gh o (o' e) ▸ gH)
  -- the other horizontals that are selected
  let G : Set V := {s | Horizontal x p s ∧ s ∉ H ∧ ((∀ s', Horizontal x p s' → ¬Orth x s s') ∧ (NoContact x T p s ∨
      ∃ u, (∀ w ∈ usedRays x T p, Orth x s w → w = u) ∧ (∀ t ∈ T, s ∈ t → u ∈ t) ∧ u ∉ c0) ∨
    ∃ s', Horizontal x p s' ∧ s' ∉ H ∧ Orth x s s' ∧ NoContact x T p s ∧ (∀ t ∈ T, s' ∈ t → s ∈ t) ∧
      (NoContact x T p s' ∧ (∀ t ∈ T, s ∈ t → s' ∈ t) → Fintype.equivFin V s < Fintype.equivFin V s'))}
  have G0 : ∀ s ∈ G, ∀ u ∈ c0, ¬Orth x s u := by
    rintro s ⟨hs, hsH, h⟩ u hu o
    have hu' := hu
    obtain ⟨⟨w, hw, rfl⟩, h'⟩ := hu
    have used := h'.resolve_right fun q => q s hs hsH o
    rcases h with ⟨-, q | ⟨u, q, -, q'⟩⟩ | ⟨s', -, -, -, q, -⟩
    · exact q _ used o
    · exact q' (q _ used o ▸ hu')
    · exact q _ used o
  have GG : ∀ s ∈ G, ∀ s' ∈ G, ¬Orth x s s' := by
    rintro s ⟨hs, hsH, h⟩ s' ⟨hs', hsH', h'⟩ o
    rcases h with ⟨q, -⟩ | ⟨r, hr, -, or, n1, b1, l1⟩
    · exact q s' hs' o
    rcases h' with ⟨q, -⟩ | ⟨r', hr', -, or', n2, b2, l2⟩
    · exact q s hs (osymm o)
    obtain rfl := mate_unique hx hp hs hr hs' or o
    obtain rfl := mate_unique hx hp hs' hr' hs or' (osymm o)
    exact lt_asymm (l1 ⟨n2, b2⟩) (l2 ⟨n1, b1⟩)
  obtain ⟨t, ht, hm⟩ := hB (c0 ∪ G)
    (by
      rintro u (hu | hu) w (hw | hw) _ o
      exacts [c0f u hu w hw o, G0 w hw u hu (osymm o), G0 u hu w hw o, GG u hu w hw o])
    (by
      rintro u (hu | hu)
      exacts [c0p u hu, hu.1.off hx hp])
  by_cases hR : ∀ u ∈ t, R u
  · obtain ⟨u, hu, hc⟩ := c0m t ht hR
    exact hm u hu (Or.inl hc)
  push Not at hR
  obtain ⟨s, hst, hR⟩ := hR
  obtain ⟨hs, hsH⟩ : Horizontal x p s ∧ s ∉ H := Classical.not_imp.1 hR
  rcases idle s hs hsH with ⟨q, q' | ⟨u, q1, q2⟩⟩ | ⟨s', hs', hsH', o, q⟩
  · exact hm s hst (Or.inr ⟨hs, hsH, Or.inl ⟨q, Or.inl q'⟩⟩)
  · by_cases hu : u ∈ c0
    · exact hm u (q2 t ht hst) (Or.inl hu)
    · exact hm s hst (Or.inr ⟨hs, hsH, Or.inl ⟨q, Or.inr ⟨u, q1, q2, hu⟩⟩⟩)
  · have ne : Fintype.equivFin V s ≠ Fintype.equivFin V s' := fun e => orth_ne hx o ((Fintype.equivFin V).injective e)
    -- one of the pair is selected, and it lies in every base at the other
    have key : ∀ s s', Horizontal x p s → s ∉ H → Horizontal x p s' → s' ∉ H → Orth x s s' → NoContact x T p s →
        (∀ t ∈ T, s' ∈ t → s ∈ t) → Fintype.equivFin V s ≠ Fintype.equivFin V s' → (s ∈ t ∨ s' ∈ t) → False := by
      intro s s' hs hsH hs' hsH' o n1 b1 ne hst
      have st : s ∈ t := hst.elim id (b1 t ht)
      by_cases q : NoContact x T p s' ∧ ∀ t ∈ T, s ∈ t → s' ∈ t
      · rcases lt_or_gt_of_ne ne with l | l
        · exact hm s st (Or.inr ⟨hs, hsH, Or.inr ⟨s', hs', hsH', o, n1, b1, fun _ => l⟩⟩)
        · exact hm s' (q.2 t ht st) (Or.inr ⟨hs', hsH', Or.inr ⟨s, hs, hsH, osymm o, q.1, q.2, fun _ => l⟩⟩)
      · exact hm s st (Or.inr ⟨hs, hsH, Or.inr ⟨s', hs', hsH', o, n1, b1, fun h => absurd h q⟩⟩)
    rcases q with ⟨n1, b1⟩ | ⟨n1, b1⟩
    · exact key s s' hs hsH hs' hsH' o n1 b1 ne (Or.inl hst)
    · exact key s' s hs' hsH' hs hsH (osymm o) n1 b1 ne.symm (Or.inr hst)

end FifthNeighbour
