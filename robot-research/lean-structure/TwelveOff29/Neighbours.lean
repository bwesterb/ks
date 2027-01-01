import TwelveOff29.Statement
import OrdinaryMatching.Main
import NineRequired.Main

/-!
# The neighbours of a partial selection (090, section 1)

`neighbours_span`: if an independent selection in an uncolourable system leaves at most eight bases without a selected ray, the neighbours of the selection in those bases lie in no plane.  The only input is 027c, proved in
`NineRequired`.  `three_surviving`, `two_origins`: the two consequences that 087e, section 2, uses.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate

namespace TwelveOff29

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

theorem base_iff {t : Finset V} : t ∈ bases 𝔾 ↔ Exchange.IsBase x t := SixUntouched.mem_clique

/-- **027c for a direction**: at most eight bases have a choice of one ray in each, no two at a right angle and none at a right angle to the direction `n`, whether or not `n` is the direction of a ray. -/
theorem choice_along (hx : Cutting.IsRays x) {n : E} (hn : n ≠ 0) {F : Finset (Finset V)} (hF : ∀ t ∈ F, t ∈ bases 𝔾) (h8 : F.card ≤ 8) :
    ∃ c : Set V, Cutting.NoRightAngle x c ∧ (∀ u ∈ c, ⟪n, x u⟫_ℝ ≠ 0) ∧ ∀ t ∈ F, ∃ u ∈ t, u ∈ c := by
  by_cases h : ∃ (v : V) (r : ℝ), x v = r • n
  · obtain ⟨v, r, hv⟩ := h
    have r0 : r ≠ 0 := by rintro rfl; exact hx.ne_zero v (by rw [hv, zero_smul])
    obtain ⟨c, h1, h2, h3⟩ := NineRequired.exists_choice hx (v := v) (F := F.filter fun t => v ∉ t) (fun t ht => ⟨base_iff.1 (hF t (Finset.mem_filter.1 ht).1), (Finset.mem_filter.1 ht).2⟩)
      ((Finset.card_filter_le _ _).trans h8)
    refine ⟨c, h1, fun u hu e => ?_, fun t ht => ?_⟩
    · by_cases uv : u = v
      · subst uv
        rw [hv, real_inner_smul_right, mul_eq_zero, or_iff_right r0, inner_self_eq_zero] at e; exact hn e
      · exact h1 v h2 u hu (Ne.symm uv) (by rw [hv, real_inner_smul_left, e, mul_zero])
    · by_cases vt : v ∈ t
      · exact ⟨v, vt, h2⟩
      · exact h3 t (Finset.mem_filter.2 ⟨ht, vt⟩)
  · push Not at h
    let y : Option V → E := fun o => o.elim n x
    have hy : Cutting.IsRays y := by
      refine ⟨fun o => ?_, fun o o' ne r e => ?_⟩
      · cases o; exacts [hn, hx.ne_zero _]
      · cases o with
        | none => cases o' with
          | none => exact ne rfl
          | some w => exact h w r e
        | some v => cases o' with
          | none =>
            change n = r • x v at e
            have r0 : r ≠ 0 := by rintro rfl; exact hn (by rw [e, zero_smul])
            exact h v r⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ r0, one_smul])
          | some w => exact hx.not_parallel v w (fun k => ne (congrArg some k)) r e
    obtain ⟨c, h1, h2, h3⟩ := NineRequired.exists_choice hy (v := none) (F := F.image fun t => t.map Function.Embedding.some) (fun t ht => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨a, b⟩ := mem_bases.1 (hF s hs)
      refine ⟨⟨fun u hu v hv uv => ?_, by rw [Finset.card_map, b]⟩, by simp⟩
      obtain ⟨u, mu, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hu)
      obtain ⟨v, mv, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hv)
      exact ⟨uv, (a u mu v mv fun k => uv (congrArg some k)).2⟩) (Finset.card_image_le.trans h8)
    refine ⟨{u | some u ∈ c}, fun u hu v hv uv => h1 _ hu _ hv fun k => uv (Option.some.inj k), fun u hu => h1 none h2 (some u) hu (by simp), fun t ht => ?_⟩
    obtain ⟨o, ho, oc⟩ := h3 _ (Finset.mem_image_of_mem _ ht)
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 ho
    exact ⟨u, hu, oc⟩

theorem mem_surviving {G : SimpleGraph V} {S : Finset V} {y : V} : y ∈ surviving G S ↔ (∃ u ∈ S, G.Adj u y) ∧ ∃ t ∈ bases G, y ∈ t ∧ Disjoint t S := by simp [surviving]

/-- **090, section 1**: the surviving neighbours of an independent selection that leaves at most eight bases unhit lie in no plane (`n` is the normal of a plane). -/
theorem neighbours_span (hK : IsKS x) {S : Finset V} (ind : ∀ v ∈ S, ∀ w ∈ S, ¬(𝔾).Adj v w) (h8 : ((bases 𝔾).filter fun t => Disjoint t S).card ≤ 8) {n : E} (hn : n ≠ 0) :
    ∃ y ∈ surviving 𝔾 S, ⟪n, x y⟫_ℝ ≠ 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨c, h1, h2, h3⟩ := choice_along ⟨hK.ne_zero, hK.not_parallel⟩ hn (F := (bases 𝔾).filter fun t => Disjoint t S) (fun t ht => (Finset.mem_filter.1 ht).1) h8
  have cross : ∀ u ∈ S, ∀ v ∈ c, (∃ t ∈ bases 𝔾, v ∈ t ∧ Disjoint t S) → ¬(𝔾).Adj u v := fun u hu v hv ht a => h2 v hv (hno v (mem_surviving.2 ⟨⟨u, hu, a⟩, ht⟩))
  obtain ⟨t, ht, miss⟩ := unc hK ({v | v ∈ S} ∪ {v | v ∈ c ∧ ∃ t ∈ bases 𝔾, v ∈ t ∧ Disjoint t S}) (by
    rintro v (hv | ⟨hv, tv⟩) w (hw | ⟨hw, tw⟩) a
    · exact ind v hv w hw a
    · exact cross v hv w hw tw a
    · exact cross w hw v hv tv a.symm
    · exact h1 v hv w hw a.1 a.2)
  have d : Disjoint t S := Finset.disjoint_left.2 fun v hv hS => miss v hv (Or.inl hS)
  obtain ⟨v, hv, vc⟩ := h3 t (Finset.mem_filter.2 ⟨ht, d⟩)
  exact miss v hv (Or.inr ⟨vc, t, ht, hv, d⟩)

/-- The same as in the text: they span the space. -/
theorem neighbours_span_top (hK : IsKS x) {S : Finset V} (ind : ∀ v ∈ S, ∀ w ∈ S, ¬(𝔾).Adj v w) (h8 : ((bases 𝔾).filter fun t => Disjoint t S).card ≤ 8) :
    Submodule.span ℝ (x '' {y | y ∈ surviving 𝔾 S}) = ⊤ := by
  by_contra h
  have h' : (Submodule.span ℝ (x '' {y | y ∈ surviving 𝔾 S}))ᗮ ≠ ⊥ := fun k => h (Submodule.orthogonal_eq_bot_iff.1 k)
  obtain ⟨n, hn, n0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h'
  obtain ⟨y, hy, k⟩ := neighbours_span hK ind h8 n0
  exact k (by rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).1 hn _ (Submodule.subset_span ⟨y, hy, rfl⟩))

/-- At least three of them. -/
theorem three_surviving (hK : IsKS x) {S : Finset V} (ind : ∀ v ∈ S, ∀ w ∈ S, ¬(𝔾).Adj v w) (h8 : ((bases 𝔾).filter fun t => Disjoint t S).card ≤ 8) : 3 ≤ (surviving 𝔾 S).card := by
  have h := neighbours_span_top hK ind h8
  have e : x '' {y | y ∈ surviving 𝔾 S} = (((surviving 𝔾 S).image x : Finset E) : Set E) := by rw [Finset.coe_image]; rfl
  rw [e] at h
  have a := finrank_span_finset_le_card (R := ℝ) ((surviving 𝔾 S).image x)
  change Module.finrank ℝ (Submodule.span ℝ _) ≤ _ at a
  rw [h, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at a
  exact a.trans Finset.card_image_le

/-- And they do not all come from one selected ray `z`, whose neighbours lie in a plane. -/
theorem two_origins (hK : IsKS x) {S : Finset V} (ind : ∀ v ∈ S, ∀ w ∈ S, ¬(𝔾).Adj v w) (h8 : ((bases 𝔾).filter fun t => Disjoint t S).card ≤ 8) (z : V) :
    ∃ u ∈ S, u ≠ z ∧ ∃ y ∈ surviving 𝔾 S, (𝔾).Adj u y := by
  obtain ⟨y, hy, k⟩ := neighbours_span hK ind h8 (hK.ne_zero z)
  obtain ⟨⟨u, hu, a⟩, -⟩ := mem_surviving.1 hy
  exact ⟨u, hu, by rintro rfl; exact k a.2, y, hy, a⟩

/-- **A selection without two rays in a common base**, all in two bases, hits twice as many bases as it has rays. -/
theorem hit_twice {G : SimpleGraph V} {S : Finset V} (h2 : ∀ v ∈ S, mul G v = 2) (ap : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ¬Together G v w) :
    ((bases G).filter fun t => Disjoint t S).card + 2 * S.card = (bases G).card := by
  have e : (bases G).filter (fun t => ¬Disjoint t S) = S.biUnion fun v => (bases G).filter fun t => v ∈ t := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.not_disjoint_iff]
    exact ⟨fun ⟨a, v, b, c⟩ => ⟨v, c, a, b⟩, fun ⟨v, c, a, b⟩ => ⟨a, v, b, c⟩⟩
  have c : (S.biUnion fun v => (bases G).filter fun t => v ∈ t).card = 2 * S.card := by
    rw [Finset.card_biUnion, Finset.sum_congr rfl fun v hv => show ((bases G).filter fun t => v ∈ t).card = 2 from h2 v hv, Finset.sum_const, smul_eq_mul, mul_comm]
    intro v hv w hw n
    refine Finset.disjoint_left.2 fun t h h' => ap v hv w hw n ⟨t, (Finset.mem_filter.1 h).1, (Finset.mem_filter.1 h).2, (Finset.mem_filter.1 h').2⟩
  have := Finset.card_filter_add_card_filter_not (s := bases G) fun t => Disjoint t S
  rw [e, c] at this; exact this

/-- Without extra pairs of ordinary rays such a selection is independent. -/
theorem independent {G : SimpleGraph V} (N : NoPair G) {S : Finset V} (h2 : ∀ v ∈ S, mul G v = 2) (ap : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ¬Together G v w) : ∀ v ∈ S, ∀ w ∈ S, ¬G.Adj v w :=
  fun v hv w hw a => N v w ⟨a, ap v hv w hw a.ne⟩ (h2 v hv) (h2 w hw)

/-- **087e, section 2, test 2**, for twelve bases without an extra pair of ordinary rays. -/
theorem matching_rows (hK : IsKS x) (h12 : (bases 𝔾).card = 12) (N : NoPair 𝔾) {S : Finset V} (h2 : ∀ v ∈ S, mul 𝔾 v = 2) (ap : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ¬Together 𝔾 v w) (hS : 2 ≤ S.card) :
    3 ≤ (surviving 𝔾 S).card ∧ ∀ z ∈ S, ∃ u ∈ S, u ≠ z ∧ ∃ y ∈ surviving 𝔾 S, (𝔾).Adj u y := by
  have c := hit_twice h2 ap
  have i := independent N h2 ap
  have h8 : ((bases 𝔾).filter fun t => Disjoint t S).card ≤ 8 := by omega
  exact ⟨three_surviving hK i h8, fun z _ => two_origins hK i h8 z⟩

/-- **No six ordinary rays, no two in a common base** (088, section 4): they would be a colouring. -/
theorem no_perfect (hK : IsKS x) (h12 : (bases 𝔾).card = 12) (N : NoPair 𝔾) {S : Finset V} (h2 : ∀ v ∈ S, mul 𝔾 v = 2) (ap : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ¬Together 𝔾 v w) : S.card ≤ 5 := by
  by_contra h
  have c := hit_twice h2 ap
  have e : (bases 𝔾).filter (fun t => Disjoint t S) = ∅ := Finset.card_eq_zero.1 (by omega)
  obtain ⟨t, ht, miss⟩ := unc hK {v | v ∈ S} (independent N h2 ap)
  have : t ∈ (∅ : Finset (Finset V)) := e ▸ Finset.mem_filter.2 ⟨ht, Finset.disjoint_left.2 fun v hv hS => miss v hv hS⟩
  exact absurd this (Finset.notMem_empty _)

end TwelveOff29
