import EndPrices.Price
import SharedWinner.Main

/-!
# Matching the two ends of extra right angles: the theorems

Proofs of the statements of `Statement.lean`.
-/

namespace EndPrices

open Classical TriangleRules
open SharedWinner (basesAt Shared)
open ThreeLoose (numExtra)

theorem touchedTheorem : TouchedTheorem := fun _ _ hx hf v => touched_flat hf (noSquare_of hx) v

theorem pairTheorem : PairTheorem := fun _ _ hx hU hf _ _ h =>
  pair_flat hf (noSquare_of hx) h (four_left hx hU h)

theorem pathsTheorem : PathsTheorem := by
  intro V _ G x hx hf
  have hN := noSquare_of hx
  refine ⟨sharedNbrs_eq, nbrs_eq hN, ?_, ?_⟩
  · have h := paths_general hN (Finset.univ.filter (IsShared G))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h
  · have h := paths_general hN (Finset.univ.filter fun v => ¬IsShared G v)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    refine le_trans (Finset.sum_le_sum fun v _ => ?_) h
    have e3 : {u ∈ partners G v | IsShared G u}.card + {u ∈ partners G v | ¬IsShared G u}.card =
        mm G v := card_not _ _
    have e4 : {u ∈ partners G v | IsShared G u}.card = qq G v := rfl
    refine add_le_add le_rfl ?_
    split_ifs
    · exact le_rfl
    · omega

theorem priceTheorem : PriceTheorem := by
  intro V _ G x hx hU hf h α β f w ha hb hA hw
  have hN := noSquare_of hx
  have hP := pairTheorem G x hx hU hf
  refine (price_exact hN hf hP ha hb hA).trans (add_le_add le_rfl (Finset.sum_le_sum fun v _ => ?_))
  have hz := zz_le hN hf (fun t ht => dd_le ht) v
  refine hw (cls G v) _ _ _ (qq_le v) ?_ (by have := kk_le hP v; unfold kk at this; exact this)
  cases h : cls G v <;> rw [h] at hz <;> exact hz

/-! ### The table -/

/-- **The table, for graphs**: all that is used of the embedding and of "no colouring" is that there is no
ring of four and that (1) holds for every extra pair. -/
theorem table_graph {V : Type} [Fintype V] {G : SimpleGraph V} (hN : NoSquare G) (hf : Flat G)
    (hP : ∀ v u, Partner G v u → kk G v + kk G u + 4 ≤ (bases G).card) :
    (Fintype.card V = 29 →
      ((bases G).card = 11 → numExtra G ≤ 40) ∧ ((bases G).card = 12 → numExtra G ≤ 39) ∧
      ((bases G).card = 13 → numExtra G ≤ 38) ∧ ((bases G).card = 14 → numExtra G ≤ 36)) ∧
    (Fintype.card V = 30 →
      ((bases G).card = 11 → numExtra G ≤ 44) ∧ ((bases G).card = 12 → numExtra G ≤ 43) ∧
      ((bases G).card = 13 → numExtra G ≤ 42) ∧ ((bases G).card = 14 → numExtra G ≤ 40)) := by
  have hD : ∀ t ∈ bases G, dd G t ≤ 3 := fun t ht => dd_le ht
  obtain ⟨c1, c2⟩ := counts hf
  refine ⟨fun hn => ⟨fun hT => ?_, fun hT => ?_, fun hT => ?_, fun hT => ?_⟩,
    fun hn => ⟨fun hT => ?_, fun hT => ?_, fun hT => ?_, fun hT => ?_⟩⟩
  · have h := row_sound hN hf hP hD row29_11 hT row29_11_valid
    rw [show numShared G = 4 by omega, show numPrivate G = 25 by omega] at h
    simp [row29_11] at h; omega
  · have h := row_sound hN hf hP hD row29_12 hT row29_12_valid
    rw [show numShared G = 7 by omega, show numPrivate G = 22 by omega] at h
    simp [row29_12] at h; omega
  · have h := row_sound hN hf hP hD row29_13 hT row29_13_valid
    have h0 : 0 ≤ ∑ v, gainThirteen (cls G v) (zz G v) (mm G v) (qq G v) :=
      Finset.sum_nonneg fun v _ => gainThirteen_nonneg _ _ _ _
    rw [show numShared G = 10 by omega, show numPrivate G = 19 by omega] at h
    simp [row29_13] at h; omega
  · have h := row_sound hN hf hP hD row29_14 hT row29_14_valid
    rw [show numShared G = 13 by omega, show numPrivate G = 16 by omega] at h
    simp [row29_14] at h; omega
  · have h := row_sound hN hf hP hD row30_11 hT row30_11_valid
    rw [show numShared G = 3 by omega, show numPrivate G = 27 by omega] at h
    simp [row30_11] at h; omega
  · have h := row_sound hN hf hP hD row30_12 hT row30_12_valid
    rw [show numShared G = 6 by omega, show numPrivate G = 24 by omega] at h
    simp [row30_12] at h; omega
  · have h := row_sound hN hf hP hD row30_13 hT row30_13_valid
    rw [show numShared G = 9 by omega, show numPrivate G = 21 by omega] at h
    simp [row30_13] at h; omega
  · have h := row_sound hN hf hP hD row30_14 hT row30_14_valid
    rw [show numShared G = 12 by omega, show numPrivate G = 18 by omega] at h
    simp [row30_14] at h; omega

theorem tableTheorem : TableTheorem := fun G x hx hU hf =>
  table_graph (noSquare_of hx) hf (pairTheorem G x hx hU hf)

/-! ### Near equality, 13 bases on 29 rays -/

theorem nearThirteen : NearThirteen := by
  intro V _ G x hx hU hf hn hT
  have hN := noSquare_of hx
  have hP := pairTheorem G x hx hU hf
  have hD : ∀ t ∈ bases G, dd G t ≤ 3 := fun t ht => dd_le ht
  obtain ⟨c1, c2⟩ := counts hf
  have h := row_sound hN hf hP hD row29_13 hT row29_13_valid
  rw [show numShared G = 10 by omega, show numPrivate G = 19 by omega] at h
  simp only [row29_13] at h
  set g : V → ℤ := fun v => gainThirteen (cls G v) (zz G v) (mm G v) (qq G v) with hg
  have h : 2 * 174 * (numExtra G : ℤ) + ∑ v, g v ≤ 13386 := h.trans (by norm_num)
  have g0 : ∀ v, 0 ≤ g v := fun v => gainThirteen_nonneg _ _ _ _
  have hdeg := degree_eq hN (G := G)
  have priv : ∀ v, ¬IsShared G v → mm G v ≤ 1 → 170 ≤ g v := by
    intro v hv hm
    simp only [hg, show cls G v = false from decide_eq_false hv]
    interval_cases mm G v <;> simp [gainThirteen]
  have low : ∀ v, G.degree v < 4 → ¬IsShared G v ∧ mm G v ≤ 1 := by
    intro v hv
    have h1 := hdeg v
    have h2 := numBases_eq hf v
    split_ifs at h2 with hs
    · omega
    · exact ⟨hs, by omega⟩
  have sh : ∀ v, IsShared G v → mm G v = 0 → 86 ≤ g v ∧ (g v < 194 → 3 ≤ zz G v) := by
    intro v hv hm
    have hz := zz_le hN hf hD v
    simp only [show cls G v = true from decide_eq_true hv, maxz] at hz
    simp only [hg, show cls G v = true from decide_eq_true hv, hm]
    interval_cases zz G v <;> simp [gainThirteen]
  have hsum : 170 * ((({v | G.degree v = 3} : Finset V).card : ℕ) : ℤ) ≤ ∑ v, g v := by
    rw [Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    split_ifs with hv
    · have := low v (by omega)
      simpa using priv v this.1 this.2
    · simpa using g0 v
  refine ⟨by push_cast at h; omega, fun hE => ?_⟩
  rw [hE] at h
  have total : ∑ v, g v ≤ 162 := by push_cast at h; omega
  have one : ∀ v, g v ≤ 162 := fun v =>
    (Finset.single_le_sum (f := g) (fun v _ => g0 v) (Finset.mem_univ v)).trans total
  refine ⟨fun v => ?_, fun v u hv mv hu mu => ?_, fun v hv mv => (sh v hv mv).2 (by have := one v; omega)⟩
  · by_contra hlt
    have := low v (by omega)
    have := priv v this.1 this.2
    have := one v
    omega
  · by_contra hvu
    have h2 : g v + g u ≤ ∑ v, g v := by
      rw [← Finset.sum_pair hvu]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => g0 v
    have := (sh v hv mv).1
    have := (sh u hu mu).1
    omega

/-! ### Loose bases and bow-ties -/

/-- Every ray in one base or two, a base with at most one shared ray, 11 bases on 29 rays:
`30 E + 8 (shared rays without a shared extra neighbour) ≤ 1162`. -/
theorem bowties_graph {V : Type} [Fintype V] {G : SimpleGraph V} (hN : NoSquare G) (hf : Flat G)
    (hP : ∀ v u, Partner G v u → kk G v + kk G u + 4 ≤ (bases G).card) (h1 : ∀ t ∈ bases G, dd G t ≤ 1)
    (hn : Fintype.card V = 29) (hT : (bases G).card = 11) :
    30 * numExtra G + 8 * ({v | IsShared G v ∧ qq G v = 0} : Finset V).card ≤ 1162 := by
  obtain ⟨c1, c2⟩ := counts hf
  have h := row_sound hN hf hP h1 rowBowTies hT rowBowTies_valid
  rw [show numShared G = 4 by omega, show numPrivate G = 25 by omega] at h
  have hs : 8 * ((({v | IsShared G v ∧ qq G v = 0} : Finset V).card : ℕ) : ℤ) ≤
      ∑ v, gainBowTies (cls G v) (zz G v) (mm G v) (qq G v) := by
    rw [Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    split_ifs with hv
    · rw [show cls G v = true from decide_eq_true hv.1, hv.2]; simp [gainBowTies]
    · simpa using gainBowTies_nonneg _ _ _ _
  simp only [rowBowTies] at h
  push_cast at h
  omega

section Pieces
open BowTies ThreeLoose
variable {V : Type} [Fintype V] {x : V → E} {L : Fin 3 → Fin 3 → V} {W : Fin 4 → Fin 5 → V}

theorem card_of_pieces (hx : IsRays x) (hP : Pieces x L W) : Fintype.card V = 29 := by
  let F : (Fin 3 × Fin 3) ⊕ (Fin 4 × Fin 5) → V :=
    Sum.elim (fun p => L p.1 p.2) fun p => W p.1 p.2
  have hF : Function.Bijective F := by
    constructor
    · rintro (⟨j, a⟩ | ⟨i, a⟩) (⟨k, b⟩ | ⟨l, b⟩) h
      · change L j a = L k b at h
        by_cases hjk : j = k
        · subst hjk
          by_cases hab : a = b
          · rw [hab]
          · have h0 := hP.base j a b hab
            unfold Orth at h0
            rw [h, inner_self_eq_zero] at h0
            exact absurd h0 (hx.ne_zero _)
        · exact absurd h (hP.apart_LL j k hjk a b)
      · exact absurd h (hP.apart_LW j l a b)
      · exact absurd h.symm (hP.apart_LW k i b a)
      · change W i a = W l b at h
        by_cases hil : i = l
        · subst hil
          rw [(hP.bowtie i).different h]
        · exact absurd h (hP.apart_WW i l hil a b)
    · intro v
      rcases hP.cover v with ⟨j, a, h⟩ | ⟨i, a, h⟩
      · exact ⟨Sum.inl (j, a), h.symm⟩
      · exact ⟨Sum.inr (i, a), h.symm⟩
  rw [← Fintype.card_of_bijective hF]
  simp

/-- An index base as a triangle of the graph. -/
theorem image_base (hx : IsRays x) {B : Fin 3 → V} (hB : IsBase x B) : Finset.univ.image B ∈ bases (orthGraph x) := by
  have : Finset.univ.image B = {B 0, B 1, B 2} := by
    ext v; simp [Fin.exists_fin_succ, eq_comm]
  rw [this]
  have adj : ∀ i j, i ≠ j → (orthGraph x).Adj (B i) (B j) := fun i j hij => ⟨fun h => by
    have h0 := hB i j hij
    unfold Orth at h0
    rw [h, inner_self_eq_zero] at h0
    exact hx.ne_zero _ h0, hB i j hij⟩
  exact base_of (adj 0 1 (by decide)) (adj 0 2 (by decide)) (adj 1 2 (by decide))

theorem centre_shared (hx : IsRays x) (hP : Pieces x L W) (i : Fin 4) : IsShared (orthGraph x) (W i 0) := by
  have hb := hP.bowtie i
  have m1 := image_base hx hb.base₁
  have m2 := image_base hx hb.base₂
  have hne : Finset.univ.image ![W i 0, W i 1, W i 2] ≠ Finset.univ.image ![W i 0, W i 3, W i 4] := by
    intro h
    have : W i 1 ∈ Finset.univ.image ![W i 0, W i 3, W i 4] := by
      rw [← h]; exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 this
    fin_cases a
    · exact absurd (hb.different ha) (by decide)
    · exact absurd (hb.different ha) (by decide)
    · exact absurd (hb.different ha) (by decide)
  unfold IsShared Shared
  rw [← Finset.card_pair hne]
  refine Finset.card_le_card fun t ht => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rw [mem_basesAt]
  rcases ht with rfl | rfl
  · exact ⟨m1, Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩⟩
  · exact ⟨m2, Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩⟩

/-- What the structure of three loose bases and four bow-ties gives. -/
theorem pieces_facts (h : IsKS x) (hP : Pieces x L W) :
    Flat (orthGraph x) ∧ (∀ t ∈ bases (orthGraph x), dd (orthGraph x) t ≤ 1) ∧
      Fintype.card V = 29 ∧ (bases (orthGraph x)).card = 11 ∧ 4 ≤ numShared (orthGraph x) := by
  have hF := SharedWinner.flat_of_pieces h.isRays hP
  have hcov : ∀ v, 1 ≤ numBases (orthGraph x) v := by
    intro v
    rcases hP.cover v with ⟨j, a, rfl⟩ | ⟨i, a, rfl⟩
    · exact Finset.card_pos.2 ⟨_, mem_basesAt.2 ⟨image_base h.isRays (hP.base j),
        Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩⟩⟩
    · have hb := hP.bowtie i
      have : (∃ c, ![W i 0, W i 1, W i 2] c = W i a) ∨ ∃ c, ![W i 0, W i 3, W i 4] c = W i a := by
        fin_cases a
        · exact Or.inl ⟨0, rfl⟩
        · exact Or.inl ⟨1, rfl⟩
        · exact Or.inl ⟨2, rfl⟩
        · exact Or.inr ⟨1, rfl⟩
        · exact Or.inr ⟨2, rfl⟩
      rcases this with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact Finset.card_pos.2 ⟨_, mem_basesAt.2 ⟨image_base h.isRays hb.base₁,
          Finset.mem_image.2 ⟨c, Finset.mem_univ _, hc⟩⟩⟩
      · exact Finset.card_pos.2 ⟨_, mem_basesAt.2 ⟨image_base h.isRays hb.base₂,
          Finset.mem_image.2 ⟨c, Finset.mem_univ _, hc⟩⟩⟩
  have hf : EndPrices.Flat (orthGraph x) := by
    intro v
    have h1 : numBases (orthGraph x) v ≤ 2 := hF.two v
    have := hcov v
    omega
  have hn := card_of_pieces h.isRays hP
  have h4 : 4 ≤ numShared (orthGraph x) := by
    have hinj : Function.Injective fun i : Fin 4 => W i 0 := by
      intro i j hij
      by_contra hne
      exact hP.apart_WW i j hne 0 0 hij
    have : (Finset.univ.image fun i : Fin 4 => W i 0).card = 4 := by
      rw [Finset.card_image_of_injective _ hinj]; simp
    rw [← this]
    refine Finset.card_le_card fun v hv => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, centre_shared h.isRays hP i⟩
  have hT : (bases (orthGraph x)).card ≤ 3 + 2 * 4 := (Mates.card_pieces h.isRays hP).2
  obtain ⟨c1, c2⟩ := counts hf
  exact ⟨hf, fun t ht => Finset.card_le_one.2 fun a ha b hb =>
    hF.one t ht a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 (Finset.mem_filter.1 ha).2
      (Finset.mem_filter.1 hb).2, hn, by omega, h4⟩

end Pieces

theorem piecesTheorem : PiecesTheorem := by
  intro V _ x h L W hP
  obtain ⟨hf, h1, hn, hT, -⟩ := pieces_facts h hP
  have := bowties_graph (noSquare_of h.embedding) hf
    (pairTheorem _ x h.embedding h.uncol hf) h1 hn hT
  exact ⟨SharedWinner.thirtyTwoPieces x h L W hP, by omega⟩

theorem piecesSmallest : PiecesSmallest := by
  intro V _ x h hn hT hl
  obtain ⟨b, L, W, hP, hb⟩ := ThreeLoose.pieces_of_count h hl (by omega)
  obtain rfl : b = 4 := by omega
  exact piecesTheorem x h.ks L W hP

theorem nearPieces : NearPieces := by
  intro V _ x h L W hP hc
  obtain ⟨hf, h1, hn, hT, h4⟩ := pieces_facts h hP
  have := bowties_graph (noSquare_of h.embedding) hf
    (pairTheorem _ x h.embedding h.uncol hf) h1 hn hT
  have e : ({v | IsShared (orthGraph x) v ∧ qq (orthGraph x) v = 0} : Finset V) =
      Finset.univ.filter (IsShared (orthGraph x)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro hv
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u hu hs => ?_)
    exact hc v u hv hs (Finset.mem_filter.1 hu).2.1
  rw [e] at this
  unfold numShared at h4
  omega

end EndPrices
