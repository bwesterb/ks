import NineCover.Active
import TwoFullTriples.Final
import ForcedCosts.Main
import NineTransfer.Main

/-!
# Nine bases that forbid a ray at one cover at least 22 rays, even if that ray is external (math-model 056bm)

* **`external_nine`**: exactly the statement `NineTransfer.ExternalNine`, from the hypotheses `Searches`.
* `external_nine_of_nineBases`: the same with the theorem of 056bj (`ForcedCosts.NineBases`) instead of its search and of the uniqueness of 056bi.
* `plane_zero`: "all rays lying in any given plane can be assigned zero simultaneously".
* `one_horizontal`: with at most one horizontal ray nine bases never forbid `X`: any number of rays, no search.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open Exchange HeightSupports
open TwoThreefold (bases NoSquare)
open TypeCosts (Colours)
open CubicArrows (cover)

set_option linter.unusedSectionVars false

namespace NineCover

/-- **Everything that is not proved here**: results of computer searches.
`two`: 056bj (`nine_cost.py`).  `three`: section 2 of 056bm (`three_cost.py`).  `seventeen`: 030c, the 57 graphs.  `fifteen`, `sixteen`: 028b, 030.
`full`: 056am, two full bases.  `five`: section 3 of 056bi (`k = 3, 4` excluded).  `twenty`: the theorem of 056bi (two horizontal rays, at most 20 rays). -/
structure Searches : Prop where
  two : TwoGroupSearch
  three : ThreeGroupSearch
  fifteen : FifteenActive.Enumeration
  sixteen : SeventeenActive.OnlyOne16
  seventeen : TwoZeros.Search17With EighteenActive.graphs17
  full : TwoFullTriples.SearchEmpty 1
  five : ForcedCosts.CoplanarFive
  twenty : ForcedCosts.UniqueTwenty

variable {Y : Type} [Fintype Y] {y : Y → E} {X : E}

local notation "𝔹" => bases (orthGraph y)
local notation "ℙ" => flat y X

theorem cut_bases : Cutting.bases y = 𝔹 := by ext t; rw [Cutting.mem_bases, mem_bases']

section
variable {Z : Type} [Fintype Z] (e : Z ≃ Y)

theorem adj_rename {a b : Z} : (orthGraph (y ∘ e)).Adj a b ↔ (orthGraph y).Adj (e a) (e b) :=
  ⟨fun h => ⟨fun k => h.1 (e.injective k), h.2⟩, fun h => ⟨fun k => h.1 (congrArg e k), h.2⟩⟩

theorem mem_rename {t : Finset Z} : t ∈ bases (orthGraph (y ∘ e)) ↔ t.map e.toEmbedding ∈ 𝔹 := by
  rw [mem_bases', mem_bases']
  refine ⟨fun h => ⟨?_, by rw [Finset.card_map, h.card_eq]⟩, fun h => ⟨fun a ha b hb n => (adj_rename e).2 (h.isClique (by simpa using ha) (by simpa using hb) fun k => n (e.injective k)), by
    rw [← h.card_eq, Finset.card_map]⟩⟩
  intro a ha b hb n
  obtain ⟨a, ha', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha)
  obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb)
  exact (adj_rename e).1 (h.isClique ha' hb' fun k => n (congrArg _ k))

theorem bases_rename : (bases (orthGraph (y ∘ e))).map ⟨Finset.map e.toEmbedding, Finset.map_injective _⟩ = 𝔹 := by
  ext t
  rw [Finset.mem_map]
  have k : (t.map e.symm.toEmbedding).map e.toEmbedding = t := by ext; simp
  exact ⟨by rintro ⟨s, hs, rfl⟩; exact (mem_rename e).1 hs, fun ht => ⟨t.map e.symm.toEmbedding, (mem_rename e).2 (by rwa [k]), k⟩⟩

theorem flat_rename : (flat (y ∘ e) X).map e.toEmbedding = ℙ := by
  ext a
  rw [Finset.mem_map, mem_flat]
  exact ⟨by rintro ⟨i, hi, rfl⟩; exact (mem_flat (y := y ∘ e)).1 hi, fun h => ⟨e.symm a, (mem_flat (y := y ∘ e)).2 (by simpa using h), by simp⟩⟩

theorem pairs_rename : (pairsOf (bases (orthGraph (y ∘ e))) (flat (y ∘ e) X)).card = (pairsOf 𝔹 ℙ).card := by
  rw [← Finset.card_map ⟨Finset.map e.toEmbedding, Finset.map_injective _⟩]
  congr 1; ext t
  unfold pairsOf
  rw [← bases_rename e, ← flat_rename e]
  simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨s, ⟨hs, p, h1, h2⟩, rfl⟩
    exact ⟨⟨s, hs, rfl⟩, e p, Finset.mem_map_of_mem e.toEmbedding h1, p, h2, rfl⟩
  · rintro ⟨⟨s, hs, rfl⟩, p, h1, q, h2, rfl⟩
    exact ⟨s, ⟨hs, q, by simpa using h1, h2⟩, rfl⟩

/-- The situation for other names of the rays. -/
theorem Blocks.rename (S : Blocks y X) : Blocks (y ∘ e) X := by
  refine ⟨⟨fun _ => S.rays.ne_zero _, fun _ _ n => S.rays.not_parallel _ _ fun k => n (e.injective k)⟩, ?_, fun v => ?_, S.pole, fun c h1 h2 => ?_⟩
  · rw [← S.nine, ← bases_rename e, Finset.card_map]
  · obtain ⟨t, ht, h⟩ := S.covered (e v)
    rw [← bases_rename e, Finset.mem_map] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    obtain ⟨w, hw, k⟩ := Finset.mem_map.1 h
    exact ⟨s, hs, e.injective k ▸ hw⟩
  · obtain ⟨t, ht, h⟩ := S.blocks (e '' c) (by rintro _ ⟨a, ha, rfl⟩; exact h1 a ha) (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ k; exact h2 a ha b hb ((adj_rename e).2 k))
    rw [← bases_rename e, Finset.mem_map] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    exact ⟨s, hs, fun a ha hc => h (e a) (Finset.mem_map_of_mem _ ha) ⟨a, hc, rfl⟩⟩

end

namespace Blocks
variable (S : Blocks y X)
include S

/-- "Trying `v` at one means giving `H` zero": every colouring of the nine bases has a 1 in `H`. -/
theorem one_in {c : Set Y} (hc : Colours (orthGraph y) 𝔹 c) : ∃ p ∈ ℙ, p ∈ c := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht, h⟩ := S.blocks c (fun a ha => not_flat.1 fun k => hcon a k ha) hc.indep
  obtain ⟨a, a1, a2⟩ := hc.meets t ht
  exact h a a1 a2

/-- **At least two horizontal rays**, no search: nine bases have a colouring, and they never force a ray to 1 (057c). -/
theorem two_flat : 2 ≤ (ℙ).card := by
  have hF : ∀ t ∈ 𝔹, IsBase y t := fun t ht => mem_bases'.1 ht
  have col : ∃ c, Colours (orthGraph y) 𝔹 c := by
    by_contra hno
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (by rw [S.nine]; norm_num : 0 < (𝔹).card)
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by rw [(hF t ht).card_eq]; norm_num : 0 < t.card)
    have := TypeCosts.zero_nine S.rays hF (u := a) fun c hc => absurd ⟨c, hc⟩ hno
    have : 0 < ((𝔹).filter fun t => a ∈ t).card := Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, ha⟩⟩
    have := S.nine
    omega
  by_contra hcon
  have one := Finset.card_le_one.1 (by omega : (ℙ).card ≤ 1)
  obtain ⟨c, hc⟩ := col
  obtain ⟨p, hp, -⟩ := S.one_in hc
  have := (TypeCosts.one_ten S.rays hF (u := p) ⟨⟨c, hc⟩, fun c hc => by obtain ⟨q, q1, q2⟩ := S.one_in hc; rwa [one p hp q q1]⟩).2.2.1
  have := S.nine
  omega

/-- **At most six pair contexts**, by 056am: "at least three bases are entirely active". -/
theorem pairs_six (h : TwoFullTriples.SearchEmpty 1) : (pairsOf 𝔹 ℙ).card ≤ 6 := by
  have h3 := TwoFullTriples.three_full h S.with_pole (fun t ht => (S.up_base t ht).1) S.up_card.le S.forces
  have h1 := Finset.card_filter_add_card_filter_not (s := 𝔹) (fun t => ∃ p ∈ t, p ∈ ℙ)
  have h2 : ((up y).filter (OneFullTriple.IsFull (pt y X) none)).card ≤ ((𝔹).filter fun t => ¬∃ p ∈ t, p ∈ ℙ).card := by
    rw [← Finset.card_map ⟨Finset.map Function.Embedding.some, Finset.map_injective _⟩ (s := (𝔹).filter _)]
    refine Finset.card_le_card fun t' ht' => ?_
    obtain ⟨h, h3⟩ := Finset.mem_filter.1 ht'
    obtain ⟨t, ht, rfl⟩ := mem_up.1 h
    exact Finset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨mem_bases'.2 ht, fun ⟨p, p1, p2⟩ => (h3 _ (some_mem.2 p1)).2 (flat_some p2)⟩)
  have := S.nine
  unfold pairsOf
  omega

/-- 21 rays: the form on the labels `0, ..., 20`. -/
theorem form21 (h : Fintype.card Y = 21) : ∃ (B : Finset (Finset (Fin 21))) (P : Finset (Fin 21)) (F : SimpleGraph (Fin 21)), P.card = (ℙ).card ∧
    (pairsOf B P).card = (pairsOf 𝔹 ℙ).card ∧ Form B P F := by
  let e : Fin 21 ≃ Y := (Fintype.equivFinOfCardEq h).symm
  obtain ⟨F, -, hF⟩ := (S.rename e).form
  exact ⟨_, _, F, by rw [← flat_rename e, Finset.card_map], pairs_rename e, hF⟩

/-- **056bi section 3**, `k ≥ 5`: 21 rays, three of them horizontal. -/
theorem pairs_five (h : ForcedCosts.CoplanarFive) (h21 : Fintype.card Y = 21) (h3 : (ℙ).card = 3) : 5 ≤ (pairsOf 𝔹 ℙ).card := by
  obtain ⟨a, b, d, ab, ad, bd, e⟩ := Finset.card_eq_three.1 h3
  have z : ∀ p, p = a ∨ p = b ∨ p = d → ⟪X, y p⟫_ℝ = 0 := fun p hp => mem_flat.1 (by rw [e]; simpa using hp)
  have k := h Y y a b d X S.rays h21 (by rw [cut_bases, S.nine]) (fun v => by rw [cut_bases]; exact S.covered v) ab ad bd S.pole (z a (by simp)) (z b (by simp))
    (z d (by simp)) fun c hc => by
      rw [cut_bases] at hc
      obtain ⟨p, p1, p2⟩ := S.one_in hc
      rw [e] at p1
      simp only [Finset.mem_insert, Finset.mem_singleton] at p1
      rcases p1 with rfl | rfl | rfl <;> simp [p2]
  rw [cut_bases] at k
  rw [S.pairs_sum, e, Finset.sum_insert (by simp [ab, ad]), Finset.sum_insert (by simpa using bd), Finset.sum_singleton, ← add_assoc]
  exact k

/-- **The proof of 056bm**, with the case of exactly two horizontal rays (056bj, and 056bi for at most 20 rays) as the hypothesis `h2`. -/
theorem core (h2 : Fintype.card Y ≤ 21 → (ℙ).card ≠ 2) (h3 : ThreeGroupSearch) (h15 : FifteenActive.Enumeration) (h16 : SeventeenActive.OnlyOne16)
    (h17 : TwoZeros.Search17With EighteenActive.graphs17) (h6 : TwoFullTriples.SearchEmpty 1) (h5 : ForcedCosts.CoplanarFive) : 22 ≤ Fintype.card Y := by
  by_contra hlt
  have a := S.two_flat
  have b := h2 (by omega)
  have c := S.eighteen h15 h16 h17 (by omega)
  have d := S.act_card
  have h21 : Fintype.card Y = 21 := by omega
  have k3 : (ℙ).card = 3 := by omega
  obtain ⟨B, P, F, e1, e2, hF⟩ := S.form21 h21
  exact h3 B P F (e1.trans k3) (by rw [e2]; exact S.pairs_five h5 h21 k3) (by rw [e2]; exact S.pairs_six h6) hF

/-- **056bj for two horizontal rays that are all of `H`**, from its search (21 rays) and 056bi (fewer rays). -/
theorem not_two (h : TwoGroupSearch) (h6 : TwoFullTriples.SearchEmpty 1) (h20 : ForcedCosts.UniqueTwenty) (hc : Fintype.card Y ≤ 21) : (ℙ).card ≠ 2 := by
  intro k2
  by_cases h21 : Fintype.card Y = 21
  · obtain ⟨B, P, F, e1, e2, hF⟩ := S.form21 h21
    exact h B P F (e1.trans k2) (by rw [e2, ← k2]; exact S.flat_le_pairs) (by rw [e2]; exact S.pairs_six h6) hF
  · obtain ⟨c, hc, hz⟩ := ForcedCosts.small_free_ten h20 S.rays (F := 𝔹) (fun t ht => mem_bases'.1 ht) (by rw [S.nine]; norm_num) (by
      refine (Set.ncard_le_card _).trans ?_
      rw [Nat.card_eq_fintype_card]; omega) (Z := ℙ) k2.le
    obtain ⟨p, p1, p2⟩ := S.one_in hc
    exact hz p p1 p2

end Blocks

/-- **The theorem of 056bm: exactly the statement `ExternalNine` of the library `NineTransfer`.**  Nine geometric bases, all right angles and all bases of their rays
counted, that forbid the ray `X`, which may be external, cover at least 22 rays. -/
theorem external_nine (H : Searches) : NineTransfer.ExternalNine := fun {_ _} _ _ h1 h9 hc h0 hb =>
  have S : Blocks _ _ := ⟨h1, h9, hc, h0, hb⟩
  S.core (S.not_two H.two H.full H.twenty) H.three H.fifteen H.sixteen H.seventeen H.full H.five

/-- The same from the *theorem* of 056bj: then neither its search nor 056bi's uniqueness is used. -/
theorem external_nine_of_nineBases (h2 : ForcedCosts.NineBases) (h3 : ThreeGroupSearch) (h15 : FifteenActive.Enumeration) (h16 : SeventeenActive.OnlyOne16)
    (h17 : TwoZeros.Search17With EighteenActive.graphs17) (h6 : TwoFullTriples.SearchEmpty 1) (h5 : ForcedCosts.CoplanarFive) : NineTransfer.ExternalNine :=
  fun {Y _} y X h1 h9 hc h0 hb => by
  have S : Blocks y X := ⟨h1, h9, hc, h0, hb⟩
  refine S.core (fun h21 k2 => ?_) h3 h15 h16 h17 h6 h5
  obtain ⟨a, b, -, e⟩ := Finset.card_eq_two.1 k2
  obtain ⟨c, hc, ha, hb⟩ := h2 Y y a b h1 h21 (by rw [cut_bases, h9])
  rw [cut_bases] at hc
  obtain ⟨p, p1, p2⟩ := S.one_in hc
  rw [e] at p1
  simp only [Finset.mem_insert, Finset.mem_singleton] at p1
  rcases p1 with rfl | rfl
  exacts [ha p2, hb p2]

/-- **"In particular with nine geometric bases on at most 21 rays, all rays lying in any given plane can be assigned zero simultaneously"**; the plane is the
one at a right angle to `X`. -/
theorem plane_zero (H : NineTransfer.ExternalNine) (h1 : Cutting.IsRays y) (h9 : (𝔹).card = 9) (hc : ∀ v, ∃ t ∈ 𝔹, v ∈ t) (h21 : Fintype.card Y ≤ 21) (h0 : X ≠ 0) :
    ∃ c, Colours (orthGraph y) 𝔹 c ∧ ∀ a, ⟪X, y a⟫_ℝ = 0 → a ∉ c := by
  by_contra hno
  have := H y X h1 h9 hc h0 fun c c1 c2 => by
    by_contra hcon
    push Not at hcon
    exact hno ⟨c, ⟨c2, hcon⟩, fun a ha hac => c1 a hac ha⟩
  omega

/-- **At most one horizontal ray: nine bases never forbid `X`**; any number of rays, no search. -/
theorem one_horizontal (h1 : Cutting.IsRays y) (h9 : (𝔹).card = 9) (hc : ∀ v, ∃ t ∈ 𝔹, v ∈ t) (h0 : X ≠ 0) (h : (ℙ).card ≤ 1) :
    ∃ c, Colours (orthGraph y) 𝔹 c ∧ ∀ a, ⟪X, y a⟫_ℝ = 0 → a ∉ c := by
  by_contra hno
  have S : Blocks y X := ⟨h1, h9, hc, h0, fun c c1 c2 => by
    by_contra hcon
    push Not at hcon
    exact hno ⟨c, ⟨c2, hcon⟩, fun a ha hac => c1 a hac ha⟩⟩
  have := S.two_flat
  omega

end NineCover
