import SlidingBasis.Statement
import LooseFull.Family

/-! # Counting, and one move -/

open scoped Classical
open Finset TriangleRules
open TwoThreefold (bases mul)
open OneCut (RayCritical)
open LooseFull (Bas bg Full Thin base_adj base_card base_eq mul_eq mem_of_two)
open scoped InnerProductSpace

namespace SlidingBasis

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S F : Finset V}

/-- Every member is in two bases. -/
theorem Choice.twice (c : Choice G S F) (T : (bases G).card = 13) (h2 : ∀ v, mul G v ≤ 2) : ∀ s ∈ S, mul G s = 2 := by
  have h : 12 ≤ ∑ s ∈ S, mul G s := by
    have e : ((bases G).erase F).card = 12 := by rw [card_erase_of_mem c.base, T]
    rw [← e]
    refine (card_le_card (t := S.biUnion fun s => (bases G).filter fun t => s ∈ t) fun t ht => ?_).trans card_biUnion_le
    obtain ⟨n, b⟩ := mem_erase.1 ht
    obtain ⟨v, vS, vt⟩ := c.meets t b n
    exact mem_biUnion.2 ⟨v, vS, mem_filter.2 ⟨b, vt⟩⟩
  intro s hs
  by_contra n
  have : ∑ s ∈ S, mul G s < ∑ s ∈ S, 2 := sum_lt_sum (fun v _ => h2 v) ⟨s, hs, lt_of_le_of_ne (h2 s) n⟩
  rw [sum_const, c.six] at this; simp at this; omega

theorem Choice.one (c : Choice G S F) : ∀ t ∈ bases G, t ≠ F → ∃! s, s ∈ S ∧ s ∈ t := fun t ht n => by
  obtain ⟨v, vS, vt⟩ := c.meets t ht n
  refine ⟨v, ⟨vS, vt⟩, fun w ⟨wS, wt⟩ => ?_⟩
  by_contra k
  exact c.indep w wS v vS (base_adj ht wt vt k)

/-- Six independent rays in two bases each miss exactly one base. -/
theorem exists_choice (T : (bases G).card = 13) (h2 : ∀ s ∈ S, mul G s = 2) (six : S.card = 6) (i : ∀ v ∈ S, ∀ w ∈ S, ¬G.Adj v w) : ∃ F, Choice G S F := by
  set M := S.biUnion fun s => (bases G).filter fun t => s ∈ t with hM
  have cM : M.card = 12 := by
    rw [hM, card_biUnion fun s hs w hw n => disjoint_left.2 fun t a b => i s hs w hw (base_adj (mem_filter.1 a).1 (mem_filter.1 a).2 (mem_filter.1 b).2 n),
      sum_congr rfl fun s hs => (mul_eq s).symm.trans (h2 s hs), sum_const, six]; rfl
  have sub : M ⊆ bases G := fun t ht => by obtain ⟨s, -, h⟩ := mem_biUnion.1 ht; exact (mem_filter.1 h).1
  have c1 : (bases G \ M).card = 1 := by rw [card_sdiff_of_subset sub, T, cM]
  obtain ⟨F, hF⟩ := card_eq_one.1 c1
  have mF : F ∈ bases G \ M := hF ▸ mem_singleton_self F
  refine ⟨F, six, (mem_sdiff.1 mF).1, i, fun t ht n => ?_, fun v hv h => (mem_sdiff.1 mF).2 (mem_biUnion.2 ⟨v, hv, mem_filter.2 ⟨(mem_sdiff.1 mF).1, h⟩⟩)⟩
  have : t ∈ M := by
    by_contra k
    have : t ∈ bases G \ M := mem_sdiff.2 ⟨ht, k⟩
    rw [hF] at this; exact n (mem_singleton.1 this)
  obtain ⟨s, sS, h⟩ := mem_biUnion.1 this
  exact ⟨s, sS, (mem_filter.1 h).2⟩

/-- **One move** keeps the rays independent, if the ray that enters has only one blocker. -/
theorem Choice.move (c : Choice G S F) (hG : Thin G) (h2 : ∀ v, mul G v ≤ 2) {a y : V} {B D S' : Finset V} (m : Move G S F S' D a y B)
    (u : ∀ s ∈ S, G.Adj a s → s = y) : Choice G S' D := by
  have aS : a ∉ S := fun h => c.misses a h m.aF
  have ay : a ≠ y := fun e => aS (e ▸ m.yS)
  have aD : a ∉ D := fun h => m.D_ne (base_eq hG m.D_base m.B_base ay h m.yD m.aB m.yB)
  have only : ∀ t ∈ bases G, y ∈ t → t = B ∨ t = D := fun t ht hy => by
    by_contra k
    rw [not_or] at k
    have : 3 ≤ mul G y := by
      rw [mul_eq, ← card_eq_three.2 ⟨t, B, D, k.1, k.2, m.D_ne.symm, rfl⟩]
      refine card_le_card fun s hs => ?_
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact mem_filter.2 ⟨ht, hy⟩
      · exact mem_filter.2 ⟨m.B_base, m.yB⟩
      · exact mem_filter.2 ⟨m.D_base, m.yD⟩
    have := h2 y; omega
  rw [m.new]
  refine ⟨by rw [card_insert_of_notMem fun h => aS (mem_of_mem_erase h), card_erase_of_mem m.yS, c.six], m.D_base, fun v hv w hw k => ?_, fun t ht n => ?_, fun v hv h => ?_⟩
  · rcases mem_insert.1 hv with e | hv' <;> rcases mem_insert.1 hw with e' | hw'
    · exact k.ne (e.trans e'.symm)
    · exact (mem_erase.1 hw').1 (u w (mem_erase.1 hw').2 (e ▸ k))
    · exact (mem_erase.1 hv').1 (u v (mem_erase.1 hv').2 (e' ▸ k.symm))
    · exact c.indep v (mem_erase.1 hv').2 w (mem_erase.1 hw').2 k
  · by_cases tF : t = F
    · exact ⟨a, mem_insert_self _ _, tF ▸ m.aF⟩
    · obtain ⟨s, sS, st⟩ := c.meets t ht tF
      by_cases sy : s = y
      · subst sy
        rcases only t ht st with rfl | rfl
        · exact ⟨a, mem_insert_self _ _, m.aB⟩
        · exact absurd rfl n
      · exact ⟨s, mem_insert_of_mem (mem_erase.2 ⟨sy, sS⟩), st⟩
  · rcases mem_insert.1 hv with rfl | hv
    · exact aD h
    · exact c.indep v (mem_erase.1 hv).2 y m.yS (base_adj m.D_base h m.yD (mem_erase.1 hv).1)

/-- The member in the other base of a ray of `F` blocks it. -/
theorem Move.adj {a y : V} {B D S' : Finset V} (c : Choice G S F) (m : Move G S F S' D a y B) : G.Adj a y :=
  base_adj m.B_base m.aB m.yB fun e => c.misses y m.yS (e ▸ m.aF)

/-- Every ray of `F` in two bases can be moved in. -/
theorem Choice.exists_move (c : Choice G S F) (tw : ∀ s ∈ S, mul G s = 2) {a : V} (aF : a ∈ F) (h2 : mul G a = 2) {B : Finset V} (hB : B ∈ bases G) (aB : a ∈ B) (n : B ≠ F) :
    ∃ S' D y, Move G S F S' D a y B := by
  obtain ⟨y, yS, yB⟩ := c.meets B hB n
  obtain ⟨D, hD, yD, ne, -⟩ := LooseFull.other (tw y yS) hB yB
  exact ⟨_, D, y, aF, aB, yB, yD, hB, hD, n, ne, yS, rfl⟩

variable {x : V → E}

theorem Family.thin (h : Family x) : Thin (orthGraph x) := fun _ _ _ _ huv a b c d => LooseFull.one_normal h.ks huv a b c d
theorem Family.le_two (h : Family x) (v : V) : mul (orthGraph x) v ≤ 2 := by have := h.once_or_twice v; omega

/-- **The family is ray-critical**, from 087g, as in 094b. -/
theorem Family.critical (h : Family x) (H : LooseFull.ThirteenBases) : RayCritical x := by
  refine ⟨h.ks, fun q => ?_⟩
  let y : {w // w ≠ q} → E := fun w => x w
  have hno : ¬IsKS y := by
    intro hy
    have c : Fintype.card {w // w ≠ q} < Fintype.card V := Fintype.card_subtype_lt (x := q) fun n => n rfl
    have h1 := H y hy (by have := h.order; omega)
    have h2 : (bases (orthGraph y)).card ≤ ((bases (orthGraph x)).filter fun t => q ∉ t).card := by
      refine card_le_card_of_injOn (fun t => t.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_
      · intro t ht
        rw [mem_coe] at ht
        rw [mem_coe, mem_filter]
        refine ⟨SimpleGraph.mem_cliqueFinset_iff.2 ⟨?_, by rw [card_map, base_card ht]⟩, ?_⟩
        · intro a ha b hb hab
          rw [mem_coe, mem_map] at ha hb
          obtain ⟨a', ha, rfl⟩ := ha
          obtain ⟨b', hb, rfl⟩ := hb
          exact ⟨hab, (base_adj ht ha hb fun e => hab (congrArg _ e)).2⟩
        · rw [mem_map]; rintro ⟨a, -, e⟩; exact a.2 e
      · intro s _ t _ e; exact map_injective _ e
    have h3 := card_filter_add_card_filter_not (s := bases (orthGraph x)) fun t => q ∈ t
    rw [h.thirteen, ← mul_eq] at h3
    have := h.once_or_twice q
    omega
  have : ∃ c : Set {w // w ≠ q}, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪y v, y w⟫_ℝ ≠ 0) ∧
      ¬∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ⟪y u, y v⟫_ℝ = 0 ∧ ⟪y u, y w⟫_ℝ = 0 ∧ ⟪y v, y w⟫_ℝ = 0 ∧
        u ∉ c ∧ v ∉ c ∧ w ∉ c := by
    by_contra hc; push Not at hc
    refine hno ⟨fun v => h.ks.ne_zero v, fun v w hvw => h.ks.not_parallel v w fun e => hvw (Subtype.ext e), fun c h1 => ?_⟩
    obtain ⟨u, v, w, h⟩ := hc c h1
    exact ⟨u, v, w, h⟩
  obtain ⟨c, h1, h2⟩ := this
  refine ⟨Subtype.val '' c, ?_, ?_, ?_⟩
  · rintro ⟨w, -, e⟩; exact w.2 e
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hvw
    exact h1 v hv w hw (fun e => hvw.1 (congrArg _ e)) hvw.2
  · intro t ht hq
    by_contra hno
    push Not at hno
    obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := card_eq_three.1 (base_card (G := orthGraph x) ht)
    have ma : a ∈ ({a, b, d} : Finset V) := by simp
    have mb : b ∈ ({a, b, d} : Finset V) := by simp
    have md : d ∈ ({a, b, d} : Finset V) := by simp
    refine h2 ⟨⟨a, fun e => hq (e ▸ ma)⟩, ⟨b, fun e => hq (e ▸ mb)⟩, ⟨d, fun e => hq (e ▸ md)⟩,
      fun e => ab (congrArg Subtype.val e), fun e => ad (congrArg Subtype.val e),
      fun e => bd (congrArg Subtype.val e), (base_adj ht ma mb ab).2, (base_adj ht ma md ad).2,
      (base_adj ht mb md bd).2, fun m => hno a ma ⟨_, m, rfl⟩, fun m => hno b mb ⟨_, m, rfl⟩,
      fun m => hno d md ⟨_, m, rfl⟩⟩

/-- Every ray of the missed base has a blocker. -/
theorem Choice.blocked (c : Choice (orthGraph x) S F) (h : IsKS x) : ∀ a ∈ F, ∃ s ∈ S, (orthGraph x).Adj a s := by
  intro a aF
  by_contra no
  push Not at no
  obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, hu, hv, hw⟩ := h.uncolourable (fun z => z = a ∨ z ∈ S) fun v hv w hw n o => by
    rcases hv with rfl | hv <;> rcases hw with rfl | hw
    · exact n rfl
    · exact no w hw ⟨n, o⟩
    · exact no v hv ⟨n.symm, by rw [real_inner_comm]; exact o⟩
    · exact c.indep v hv w hw ⟨n, o⟩
  have t : ({u, v, w} : Finset V) ∈ bases (orthGraph x) := SimpleGraph.mem_cliqueFinset_iff.2 (SimpleGraph.is3Clique_triple_iff.2 ⟨⟨uv, o1⟩, ⟨uw, o2⟩, ⟨vw, o3⟩⟩)
  have key : ∀ z, z ∈ ({u, v, w} : Finset V) → ¬(z = a ∨ z ∈ S) := fun z hz => by
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  by_cases e : ({u, v, w} : Finset V) = F
  · exact key a (e ▸ aF) (Or.inl rfl)
  · obtain ⟨s, sS, st⟩ := c.meets _ t e
    exact key s st (Or.inr sS)

/-- The number of members that block `a`. -/
noncomputable def blk (G : SimpleGraph V) (S : Finset V) (a : V) : ℕ := (S.filter fun s => G.Adj a s).card

/-- The blockers of the three rays and the interiors are six. -/
theorem Choice.sum_blk (c : Choice G S F) (hG : Thin G) : ∑ a ∈ F, blk G S a + (interior G S F).card = 6 := by
  have e : ((S.filter fun s => ∃ a ∈ F, G.Adj a s)).card = ∑ a ∈ F, blk G S a := by
    unfold blk
    rw [← card_biUnion fun a ha b hb n => disjoint_left.2 fun s h1 h2 => ?_]
    · congr 1; ext s; simp only [mem_filter, mem_biUnion]; tauto
    · exact c.misses s (mem_filter.1 h1).1 (mem_of_two hG c.base ha hb n (mem_filter.1 h1).2 (mem_filter.1 h2).2)
  rw [← e, ← c.six, ← card_filter_add_card_filter_not (s := S) fun s => ∃ a ∈ F, G.Adj a s]
  congr 2; unfold interior; ext s; simp

end SlidingBasis
