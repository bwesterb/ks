import ThreeBowTies.LastCases

/-!
# The main theorems
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace ThreeBowTies

open EndPrices WeightedWinners
open SharedWinner (Shared mem_basesAt)
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ### The structure given by lists  (from `EndPrices.Main`, there for three loose bases and four bow-ties) -/

section Pieces
open BowTies ThreeLoose
variable {V : Type} [Fintype V] {x : V → E} {L : Fin 5 → Fin 3 → V} {W : Fin 3 → Fin 5 → V}

theorem card_of_pieces (hx : IsRays x) (hP : Pieces x L W) : Fintype.card V = 30 := by
  let F : (Fin 5 × Fin 3) ⊕ (Fin 3 × Fin 5) → V :=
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

theorem centre_shared (hx : IsRays x) (hP : Pieces x L W) (i : Fin 3) : IsShared (orthGraph x) (W i 0) := by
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

/-- What the structure of five loose bases and three bow-ties gives. -/
theorem fam_of_pieces (h : IsKS x) (hP : Pieces x L W) : Fam 3 (orthGraph x) x := by
  have hF := SharedWinner.flat_of_pieces h.isRays hP
  have hcov : ∀ v, 1 ≤ numBases (orthGraph x) v := by
    intro v
    rcases hP.cover v with ⟨j, a, rfl⟩ | ⟨i, a, rfl⟩
    · exact Finset.card_pos.2 ⟨_, EndPrices.mem_basesAt.2 ⟨image_base h.isRays (hP.base j),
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
      · exact Finset.card_pos.2 ⟨_, EndPrices.mem_basesAt.2 ⟨image_base h.isRays hb.base₁,
          Finset.mem_image.2 ⟨c, Finset.mem_univ _, hc⟩⟩⟩
      · exact Finset.card_pos.2 ⟨_, EndPrices.mem_basesAt.2 ⟨image_base h.isRays hb.base₂,
          Finset.mem_image.2 ⟨c, Finset.mem_univ _, hc⟩⟩⟩
  have hf : EndPrices.Flat (orthGraph x) := by
    intro v
    have h1 : numBases (orthGraph x) v ≤ 2 := hF.two v
    have := hcov v
    omega
  have hn := card_of_pieces h.isRays hP
  have h3 : 3 ≤ numShared (orthGraph x) := by
    have hinj : Function.Injective fun i : Fin 3 => W i 0 := by
      intro i j hij
      by_contra hne
      exact hP.apart_WW i j hne 0 0 hij
    have : (Finset.univ.image fun i : Fin 3 => W i 0).card = 3 := by
      rw [Finset.card_image_of_injective _ hinj]; simp
    rw [← this]
    refine Finset.card_le_card fun v hv => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, centre_shared h.isRays hP i⟩
  have hT : (bases (orthGraph x)).card ≤ 5 + 2 * 3 := (Mates.card_pieces h.isRays hP).2
  obtain ⟨c1, c2⟩ := counts hf
  exact ⟨h.embedding, fun v w hne ho => ⟨hne, ho⟩, h.uncol, hf, fun t ht => Finset.card_le_one.2 fun a ha b hb =>
    hF.one t ht a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 (Finset.mem_filter.1 ha).2
      (Finset.mem_filter.1 hb).2, by omega, by omega⟩

end Pieces

/-! ### The theorems -/

/-- **At least 33 extra pairs**, for a graph that contains all right angles. -/
theorem Fam.extra {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E} (S : Fam 3 G x) : 33 ≤ numExtra G := by
  by_contra h
  obtain ⟨g, Om, H⟩ := S.gains
  obtain ⟨c, L, N⟩ := S.exists_num
  obtain ⟨e32, b0, l0, Z, m⟩ := only_334 S N H (by omega)
  have key : ∀ σ : Equiv.Perm (Fin 3), mm G (c (σ 0)) = 4 → mm G (c (σ 1)) = 3 → mm G (c (σ 2)) = 3 → False :=
    fun σ m0 m1 m2 => by
      have := last_334 S (N.perm σ (Equiv.refl _)) H e32 l0 m0 m1 m2
      linarith
  rcases m with ⟨m0, m1, m2⟩ | ⟨m0, m1, m2⟩ | ⟨m0, m1, m2⟩
  · exact key (Equiv.refl _) m0 m1 m2
  · exact key (Equiv.swap 0 1) (by simpa using m1) (by simpa using m0)
      (by rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; exact m2)
  · exact key (Equiv.swap 0 2) (by simpa using m2)
      (by rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; exact m1) (by simpa using m0)

/-- All right angles: the extra pairs and 33 in bases. -/
theorem Fam.edges {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E} (S : Fam 3 G x) :
    G.edgeFinset.card = numExtra G + 33 := by
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 := sum_mm (G := G)
  have h3 : ∀ v, G.degree v = mm G v + (mates G v).card := fun v => by
    have := card_not (G.neighborFinset v) (Partner G v)
    rw [G.card_neighborFinset_eq_degree] at this
    rw [← this]
    unfold mm
    congr 2 <;> ext u <;> simp only [partners, mates, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have h4 : ∑ v, (mates G v).card = 66 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (IsShared G),
      Finset.sum_congr rfl fun v hv => S.card_mates (Finset.mem_filter.1 hv).2,
      Finset.sum_congr rfl fun v hv => S.card_mates_private (Finset.mem_filter.1 hv).2, Finset.sum_const, Finset.sum_const,
      S.card_shared]
    have := S.card_private
    simp only [smul_eq_mul]
    omega
  simp only [h3, Finset.sum_add_distrib] at h1
  omega

/-- **math-model 042.** -/
theorem thirtyThree : ThirtyThree := fun _ h _ _ hP => (fam_of_pieces h hP).extra

theorem sixtySix : SixtySix := fun _ h _ _ hP => by
  have S := fam_of_pieces h hP
  have := S.edges; have := S.extra
  omega

theorem thirtyThreeFlat : ThirtyThreeFlat := fun x h h30 h11 hf h1 =>
  Fam.extra (G := orthGraph x) (x := x) ⟨h.embedding, fun v w hne ho => ⟨hne, ho⟩, h.uncol, hf, h1, by omega, h11⟩

end ThreeBowTies
