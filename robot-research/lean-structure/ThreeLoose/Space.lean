import ThreeLoose.Score
import ThreeLoose.Forest

/-! # Loose bases and bow-ties in space -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies

namespace ThreeLoose

variable {V : Type} {x : V → E}

/-! ### Loose bases stop a colouring -/

/-- Right angles between the bases of a family, in the form of the score lemma. -/
def between (x : V → E) {J : Type} (L : J → Fin 3 → V) (j : J) (a : Fin 3) (k : J) (b : Fin 3) :
    Prop := Orth x (L j a) (L k b)

theorem between_onePair (hx : IsRays x) {J : Type} {L : J → Fin 3 → V} (hB : ∀ j, IsBase x (L j))
    (hA : ∀ j k, j ≠ k → Apart (L j) (L k)) : OnePair (between x L) :=
  ⟨fun _ _ _ _ h => h.symm, fun j k hjk _ _ _ _ h h' =>
    bases_unique hx (hB j) (hB k) (hA j k hjk) h h'⟩

/-- In a system, loose bases stop every colouring of the rest. -/
theorem stopped_of_isKS (h : IsKS x) {J : Type} {L : J → Fin 3 → V} (hL : ∀ j, IsLoose x (L j))
    {c : Set V} (hc : IsColouring x (core L) c) : Stopped (fun j => blocked x c (L j)) (between x L) := by
  intro s hs
  by_contra hn
  push Not at hn
  have hs' : ∀ j, ∀ v ∈ c, ¬Orth x v (L j (s j)) := by
    intro j v hv o
    exact hs j (Finset.mem_filter.2 ⟨Finset.mem_univ _, v, hv, o⟩)
  refine (isKS_iff.1 h).2 ⟨c ∪ {v | ∃ j, v = L j (s j)}, fun _ _ => trivial, ?_, ?_⟩
  · rintro v (hv | ⟨j, rfl⟩) w (hw | ⟨k, rfl⟩) hvw
    · exact hc.not_orth v hv w hw hvw
    · exact hs' k v hv
    · exact fun o => hs' j w hw o.symm
    · exact hn j k (by rintro rfl; exact hvw rfl)
  · intro T hT _
    by_cases hcore : ∀ i, T i ∈ core L
    · obtain ⟨i, hi⟩ := hc.meets T hT hcore
      exact ⟨i, Or.inl hi⟩
    · simp only [core, Set.mem_ofPred_eq, not_forall, not_not] at hcore
      obtain ⟨i, j, a, e⟩ := hcore
      have hall := (hL j).loose T hT ⟨i, a, e⟩
      choose f hf using hall
      have hinj : Function.Injective f := by
        intro p q e
        exact hT.inj h.isRays (by rw [hf p, hf q, e])
      obtain ⟨p, hp⟩ := (Finite.injective_iff_surjective.1 hinj) (s j)
      exact ⟨p, Or.inr ⟨j, by rw [hf p, hp]⟩⟩

/-! ### Loose bases and bow-ties -/

section Pieces
variable {t b : ℕ} {L : Fin t → Fin 3 → V} {W : Fin b → Fin 5 → V}

theorem Pieces.isLoose (hP : Pieces x L W) (j : Fin t) : IsLoose x (L j) := by
  refine ⟨hP.base j, ?_⟩
  rintro T hT ⟨i, a, e⟩
  rcases hP.only T hT with ⟨k, hk⟩ | ⟨k, h, hk⟩
  · obtain ⟨a', ha'⟩ := hk i
    have : j = k := by
      by_contra hjk
      exact hP.apart_LL j k hjk a a' (e.symm.trans ha')
    subst this
    exact hk
  · obtain ⟨a', -, ha'⟩ := hk i
    exact absurd (e.symm.trans ha') (hP.apart_LW j k a a')

/-- If no two centres are at a right angle, "all centres are 1" is a colouring of the core. -/
theorem centres_col (hx : IsRays x) (hP : Pieces x L W)
    (hno : ∀ i k, i ≠ k → ¬Orth x (W i 0) (W k 0)) :
    IsColouring x (core L) {v | ∃ i, v = W i 0} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ j a e
    exact hP.apart_LW j i a 0 e.symm
  · rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩ hne
    exact hno i k (by rintro rfl; exact hne rfl)
  · intro T hT hTc
    rcases hP.only T hT with ⟨j, hj⟩ | ⟨i, h, hi⟩
    · obtain ⟨a, ha⟩ := hj 0
      exact absurd ha (hTc 0 j a)
    · choose f hf hf' using hi
      have hinj : ∀ a a', a ≠ a' → f a ≠ f a' := fun a a' hne e =>
        hne (hT.inj hx (by rw [hf' a, hf' a', e]))
      have key : ∀ (h : Fin 2) (p q r : Fin 5), InHalf h p → InHalf h q → InHalf h r → p ≠ q →
          p ≠ r → q ≠ r → p = 0 ∨ q = 0 ∨ r = 0 := by decide
      rcases key h _ _ _ (hf 0) (hf 1) (hf 2) (hinj 0 1 (by decide)) (hinj 0 2 (by decide))
        (hinj 1 2 (by decide)) with e | e | e
      · exact ⟨0, i, by rw [hf' 0, e]⟩
      · exact ⟨1, i, by rw [hf' 1, e]⟩
      · exact ⟨2, i, by rw [hf' 2, e]⟩

/-- A right angle of a centre to a loose base costs one of the two that are possible. -/
theorem centre_cost (hx : IsRays x) (hP : Pieces x L W) (j : Fin t) :
    ∑ i, (pairs x (L j) (W i)).card + (blocked x {v | ∃ i, v = W i 0} (L j)).card ≤ 2 * b := by
  let β : Fin b → Finset (Fin 3) := fun i => Finset.univ.filter fun a => Orth x (L j a) (W i 0)
  have h1 : blocked x {v | ∃ i, v = W i 0} (L j) ⊆ Finset.univ.biUnion β := by
    intro a ha
    obtain ⟨-, _, ⟨i, rfl⟩, o⟩ := Finset.mem_filter.1 ha
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, o.symm⟩⟩
  have h2 : ∀ i ∈ (Finset.univ : Finset (Fin b)), (pairs x (L j) (W i)).card + (β i).card ≤ 2 := by
    intro i _
    rcases (β i).eq_empty_or_nonempty with e | ⟨a, ha⟩
    · rw [e]
      exact base_bowtie_pairs_le_two hx (hP.base j) (hP.bowtie i) (hP.apart_LW j i)
    · have hp := base_centre_unique hx (hP.base j) (hP.bowtie i) (hP.apart_LW j i)
        (Finset.mem_filter.1 ha).2
      have hβ : (β i).card ≤ 1 := by
        rw [Finset.card_le_one]
        have : ∀ a' ∈ β i, a' = a := by
          intro a' ha'
          have hm : (a', (0 : Fin 5)) ∈ pairs x (L j) (W i) :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ha').2⟩
          rw [hp, Finset.mem_singleton] at hm
          exact congrArg Prod.fst hm
        intro a1 h1 a2 h2
        rw [this a1 h1, this a2 h2]
      rw [hp, Finset.card_singleton]
      omega
  have h3 := Finset.sum_le_sum h2
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_comm] at h3
  have h4 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
  omega

/-- The pairs `i < k`. -/
def lt2 (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2

/-- The right angles between different pieces. -/
noncomputable def numBetween (x : V → E) (L : Fin t → Fin 3 → V) (W : Fin b → Fin 5 → V) : ℕ :=
  ∑ p ∈ lt2 b, (pairs x (W p.1) (W p.2)).card + ∑ j, ∑ i, (pairs x (L j) (W i)).card +
    ∑ p ∈ lt2 t, (pairs x (L p.1) (L p.2)).card

/-- Every extra right angle is one between different pieces. -/
theorem extra_le_between [Fintype V] (hx : IsRays x) (hP : Pieces x L W) :
    numExtra (orthGraph x) ≤ numBetween x L W := by
  let A := (lt2 b).biUnion fun p =>
    (pairs x (W p.1) (W p.2)).image fun a => s(W p.1 a.1, W p.2 a.2)
  let B := (Finset.univ : Finset (Fin t)).biUnion fun j => (Finset.univ : Finset (Fin b)).biUnion
    fun i => (pairs x (L j) (W i)).image fun a => s(L j a.1, W i a.2)
  let C := (lt2 t).biUnion fun p =>
    (pairs x (L p.1) (L p.2)).image fun a => s(L p.1 a.1, L p.2 a.2)
  have hsub : (extraGraph (orthGraph x)).edgeFinset ⊆ A ∪ B ∪ C := by
    intro e he
    induction e with
    | _ v w =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have hp : Partner (orthGraph x) v w := he
      obtain ⟨⟨hne, o⟩, hn⟩ := hp
      have hn' : ∀ z, Orth x v z → Orth x w z → False := fun z h1 h2 =>
        hn ⟨z, ⟨hx.ne_of_orth h1, h1⟩, ⟨hx.ne_of_orth h2, h2⟩⟩
      have memA : ∀ i k a a', i < k → Orth x (W i a) (W k a') → s(W i a, W k a') ∈ A := by
        intro i k a a' hik h
        exact Finset.mem_biUnion.2 ⟨(i, k), Finset.mem_filter.2 ⟨Finset.mem_univ _, hik⟩,
          Finset.mem_image.2 ⟨(a, a'), Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩⟩
      have memC : ∀ i k a a', i < k → Orth x (L i a) (L k a') → s(L i a, L k a') ∈ C := by
        intro i k a a' hik h
        exact Finset.mem_biUnion.2 ⟨(i, k), Finset.mem_filter.2 ⟨Finset.mem_univ _, hik⟩,
          Finset.mem_image.2 ⟨(a, a'), Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩⟩
      have memB : ∀ j i a a', Orth x (L j a) (W i a') → s(L j a, W i a') ∈ B := by
        intro j i a a' h
        exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
          Finset.mem_image.2 ⟨(a, a'), Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩⟩⟩
      simp only [Finset.mem_union]
      rcases hP.cover v with ⟨j, a, rfl⟩ | ⟨i, a, rfl⟩ <;>
        rcases hP.cover w with ⟨k, a', rfl⟩ | ⟨k, a', rfl⟩
      · rcases lt_trichotomy j k with h | rfl | h
        · exact Or.inr (memC _ _ _ _ h o)
        · exfalso
          have third : ∀ k l : Fin 3, k ≠ l → ∃ m, k ≠ m ∧ l ≠ m := by decide
          obtain ⟨m, h1, h2⟩ := third a a' (fun e => hne (by rw [e]))
          exact hn' _ (hP.base j _ _ h1) (hP.base j _ _ h2)
        · rw [Sym2.eq_swap]
          exact Or.inr (memC _ _ _ _ h (Orth.symm o))
      · exact Or.inl (Or.inr (memB _ _ _ _ o))
      · rw [Sym2.eq_swap]
        exact Or.inl (Or.inr (memB _ _ _ _ (Orth.symm o)))
      · rcases lt_trichotomy i k with h | rfl | h
        · exact Or.inl (Or.inl (memA _ _ _ _ h o))
        · exfalso
          have key : ∀ j j' : Fin 5, j ≠ j' → ∃ m k l, j ≠ m ∧ j' ≠ m ∧ InHalf k j ∧ InHalf k m ∧
              InHalf l m ∧ InHalf l j' := by decide
          obtain ⟨m, k, l, h1, h2, h3, h4, h5, h6⟩ := key a a' (fun e => hne (by rw [e]))
          exact hn' _ ((hP.bowtie i).orth h3 h4 h1) ((hP.bowtie i).orth h6 h5 h2)
        · rw [Sym2.eq_swap]
          exact Or.inl (Or.inl (memA _ _ _ _ h (Orth.symm o)))
  have hA : A.card ≤ ∑ p ∈ lt2 b, (pairs x (W p.1) (W p.2)).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
  have hC : C.card ≤ ∑ p ∈ lt2 t, (pairs x (L p.1) (L p.2)).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
  have hB : B.card ≤ ∑ j, ∑ i, (pairs x (L j) (W i)).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (A ∪ B) C
  have h3 := Finset.card_union_le A B
  unfold numExtra numBetween
  omega

theorem lt2_card (n : ℕ) : (lt2 n).card = n.choose 2 := by
  have h := Finset.sum_range_id_mul_two n
  have h1 : (lt2 n).card = ∑ i ∈ Finset.range n, i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => i) n, lt2, Finset.card_filter,
      ← Finset.univ_product_univ, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.card_filter]
    rw [← Fin.card_Iio k]
    congr 1
    ext i
    simp
  rw [h1, Finset.sum_range_id, Nat.choose_two_right]

/-- A system of loose bases and bow-ties blocks at least three loose rays in every colouring of the
core, if every loose base has a ray without a right angle to another loose base. -/
theorem three_blocked (h : IsKS x) {J : Type} [Fintype J] {L : J → Fin 3 → V}
    (hL : ∀ j, IsLoose x (L j)) (hA : ∀ j k, j ≠ k → Apart (L j) (L k))
    (hg : ∀ j, ∃ g, ∀ k b, j ≠ k → ¬Orth x (L j g) (L k b)) {c : Set V}
    (hc : IsColouring x (core L) c) : 3 ≤ ∑ j, (blocked x c (L j)).card := by
  choose g hg using hg
  have h1 := score_general (between_onePair h.isRays (fun j => (hL j).base) hA) g
    (fun j k b hjk => hg j k b hjk) (stopped_of_isKS h hL hc)
  have h2 : ∑ j, scoreG (blocked x c (L j)) (g j) ≤ ∑ j, ((blocked x c (L j)).card : ℚ) / 3 :=
    Finset.sum_le_sum fun j _ => by rw [← score_eq]; exact score_le _ _
  rw [← Finset.sum_div] at h2
  have h3 : (3 : ℚ) ≤ ∑ j, ((blocked x c (L j)).card : ℚ) := by
    have := h1.trans h2
    rw [le_div_iff₀ (by norm_num)] at this
    linarith
  exact_mod_cast h3

/-- **Upper bound**, any number of bow-ties and loose bases. -/
theorem between_le (h : IsKS x) (hP : Pieces x L W)
    (hg : ∀ j, ∃ g, ∀ k b, j ≠ k → ¬Orth x (L j g) (L k b)) :
    numBetween x L W + 2 ≤ 3 * b.choose 2 + 2 * (t * b) + t.choose 2 := by
  have hx := h.isRays
  have hr : ∑ p ∈ lt2 t, (pairs x (L p.1) (L p.2)).card ≤ t.choose 2 := by
    have := Finset.sum_le_card_nsmul (lt2 t) (fun p => (pairs x (L p.1) (L p.2)).card) 1
      fun p hp => bases_pairs_le_one hx (hP.base _) (hP.base _)
        (hP.apart_LL _ _ (Finset.mem_filter.1 hp).2.ne)
    simpa [lt2_card] using this
  have hp3 : ∀ p ∈ lt2 b, (pairs x (W p.1) (W p.2)).card ≤ 3 := fun p hp =>
    bowties_pairs_le_three hx (hP.bowtie _) (hP.bowtie _) (hP.apart_WW _ _ (Finset.mem_filter.1 hp).2.ne)
  have hq : ∑ j, ∑ i, (pairs x (L j) (W i)).card +
      ∑ j, (blocked x {v | ∃ i, v = W i 0} (L j)).card ≤ 2 * (t * b) := by
    rw [← Finset.sum_add_distrib]
    have := Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => centre_cost hx hP j
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  unfold numBetween
  by_cases hno : ∀ i k, i ≠ k → ¬Orth x (W i 0) (W k 0)
  · have h3 := three_blocked h hP.isLoose hP.apart_LL hg (centres_col hx hP hno)
    have hp := Finset.sum_le_card_nsmul _ _ _ hp3
    rw [lt2_card, smul_eq_mul] at hp
    omega
  · have : ∃ i k, i < k ∧ Orth x (W i 0) (W k 0) := by
      push Not at hno
      obtain ⟨i, k, hik, o⟩ := hno
      rcases lt_or_gt_of_ne hik with h | h
      exacts [⟨i, k, h, o⟩, ⟨k, i, h, o.symm⟩]
    obtain ⟨i, k, hik, o⟩ := this
    have hm : (i, k) ∈ lt2 b := Finset.mem_filter.2 ⟨Finset.mem_univ _, hik⟩
    have h1 : (pairs x (W i) (W k)).card = 1 := by
      rw [bowties_centres hx (hP.bowtie _) (hP.bowtie _) (hP.apart_WW _ _ hik.ne) o,
        Finset.card_singleton]
    have h2 := Finset.sum_le_card_nsmul ((lt2 b).erase (i, k)) _ 3 fun p hp =>
      hp3 p (Finset.mem_of_mem_erase hp)
    have h4 := Finset.add_sum_erase (lt2 b) (fun p => (pairs x (W p.1) (W p.2)).card) hm
    rw [Finset.card_erase_of_mem hm, lt2_card, smul_eq_mul] at h2
    have h5 : 0 < b.choose 2 := by rw [← lt2_card]; exact Finset.card_pos.2 ⟨_, hm⟩
    simp only at h4
    omega

end Pieces

end ThreeLoose
