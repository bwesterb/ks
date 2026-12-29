import BowTies.Space

/-! # Right angles between bases and bow-ties: theorems -/

open scoped InnerProductSpace
open Classical TriangleRules

namespace BowTies

variable {V : Type} {x : V → E}

/-! ### Small facts -/

theorem Orth.symm {v w : V} (h : Orth x v w) : Orth x w v := sym0 h

theorem IsRays.ne_of_orth (hx : IsRays x) {v w : V} (h : Orth x v w) : v ≠ w := by
  rintro rfl
  exact hx.ne_zero v (inner_self_eq_zero.1 h)

theorem _root_.TriangleRules.IsKS.isRays (h : IsKS x) : IsRays x := ⟨h.ne_zero, h.not_parallel⟩

theorem IsBase.inj (hx : IsRays x) {B : Fin 3 → V} (hB : IsBase x B) : Function.Injective B := by
  intro i j e
  by_contra h
  exact hx.ne_of_orth (hB i j h) e

/-- "A Kochen-Specker system" of the library `Smallest` is the same as "rays without a colouring"
in the sense of `IsColouring`. -/
theorem isKS_iff : IsKS x ↔ IsRays x ∧ ¬∃ c, IsColouring x Set.univ c := by
  constructor
  · refine fun h => ⟨h.isRays, ?_⟩
    rintro ⟨c, hc⟩
    obtain ⟨u, v, w, -, -, -, uv, uw, vw, hu, hv, hw⟩ := h.uncolourable c hc.not_orth
    obtain ⟨i, hi⟩ := hc.meets ![u, v, w] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption | (apply sym0; assumption))
      (fun _ => trivial)
    fin_cases i
    exacts [hu hi, hv hi, hw hi]
  · rintro ⟨hx, h⟩
    refine ⟨hx.ne_zero, hx.not_parallel, fun c hc => ?_⟩
    by_contra hn
    refine h ⟨c, fun _ _ => trivial, hc, fun T hT _ => ?_⟩
    by_contra hm
    push Not at hm
    exact hn ⟨T 0, T 1, T 2, hx.ne_of_orth (hT 0 1 (by decide)), hx.ne_of_orth (hT 0 2 (by decide)),
      hx.ne_of_orth (hT 1 2 (by decide)), hT 0 1 (by decide), hT 0 2 (by decide), hT 1 2 (by decide),
      hm 0, hm 1, hm 2⟩

/-! ### 1. No ring of four; bases -/

/-- **No ring of four right angles** in ℝ³: rays `a ⊥ b ⊥ c ⊥ d ⊥ a` with `a ≠ c` and `b ≠ d` do
not exist.  (Neighbours in the ring are different by themselves.) -/
theorem no_ring_of_four (hx : IsRays x) {a b c d : V} (ac : a ≠ c) (bd : b ≠ d)
    (hab : Orth x a b) (hbc : Orth x b c) (hcd : Orth x c d) (hda : Orth x d a) : False := by
  obtain ⟨r, hr⟩ := perp_unique (hx.ne_zero b) (hx.ne_zero a) (hx.not_parallel b d bd) hab
    (sym0 hda) (sym0 hbc) hcd
  exact hx.not_parallel a c ac r hr

/-- Two right angles between two bases without a common ray are the same right angle. -/
theorem bases_unique (hx : IsRays x) {A B : Fin 3 → V} (hA : IsBase x A) (hB : IsBase x B)
    (hAB : Apart A B) {i i' j j' : Fin 3} (h : Orth x (A i) (B j)) (h' : Orth x (A i') (B j')) :
    i = i' ∧ j = j' := by
  have third : ∀ k l : Fin 3, k ≠ l → ∃ m, k ≠ m ∧ l ≠ m := by decide
  by_cases hi : i = i' <;> by_cases hj : j = j'
  · exact ⟨hi, hj⟩
  · subst hi
    obtain ⟨m, h1, h2⟩ := third j j' hj
    exact (no_ring_of_four hx (hAB i m) (fun e => hj (hB.inj hx e)) h (hB _ _ h1)
      (hB _ _ h2.symm) h'.symm).elim
  · subst hj
    obtain ⟨m, h1, h2⟩ := third i i' hi
    exact (no_ring_of_four hx (hAB m j).symm (fun e => hi (hA.inj hx e)) h.symm (hA _ _ h1)
      (hA _ _ h2.symm) h').elim
  · exact (no_ring_of_four hx (hAB i j') (hAB i' j).symm h (hB _ _ hj) h'.symm
      (hA _ _ (Ne.symm hi))).elim

/-- **At most one right angle between two bases** without a common ray. -/
theorem bases_pairs_le_one (hx : IsRays x) {A B : Fin 3 → V} (hA : IsBase x A) (hB : IsBase x B)
    (hAB : Apart A B) : (pairs x A B).card ≤ 1 := by
  rw [Finset.card_le_one]
  rintro ⟨i, j⟩ h ⟨i', j'⟩ h'
  simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at h h'
  obtain ⟨rfl, rfl⟩ := bases_unique hx hA hB hAB h h'
  rfl

/-! ### Halves of a bow-tie -/

/-- Place `j` belongs to the first (`k = 0`) or second (`k = 1`) base of a bow-tie. -/
def InHalf (k : Fin 2) (j : Fin 5) : Prop := j = 0 ∨ j.val = 2 * k.val + 1 ∨ j.val = 2 * k.val + 2

instance (k j) : Decidable (InHalf k j) := by unfold InHalf; infer_instance

theorem IsBowTie.half {W : Fin 5 → V} (hW : IsBowTie x W) (k : Fin 2) :
    ∃ g : Fin 3 → Fin 5, Function.Injective g ∧ (∀ j, InHalf k j → ∃ i, g i = j) ∧
      IsBase x (fun i => W (g i)) := by
  fin_cases k
  · refine ⟨![0, 1, 2], by decide, by decide, ?_⟩
    convert hW.base₁ using 1
    ext i; fin_cases i <;> rfl
  · refine ⟨![0, 3, 4], by decide, by decide, ?_⟩
    convert hW.base₂ using 1
    ext i; fin_cases i <;> rfl

theorem IsBowTie.orth {W : Fin 5 → V} (hW : IsBowTie x W) {k : Fin 2} {i j : Fin 5}
    (hi : InHalf k i) (hj : InHalf k j) (hij : i ≠ j) : Orth x (W i) (W j) := by
  obtain ⟨g, -, hg, hb⟩ := hW.half k
  obtain ⟨a, rfl⟩ := hg i hi
  obtain ⟨b, rfl⟩ := hg j hj
  exact hb a b (fun e => hij (by rw [e]))

theorem exists_half : ∀ j : Fin 5, ∃ k, InHalf k j := by decide

theorem base_half_unique (hx : IsRays x) {A : Fin 3 → V} {W : Fin 5 → V} (hA : IsBase x A)
    (hW : IsBowTie x W) (hAW : Apart A W) {k : Fin 2} {i i' : Fin 3} {j j' : Fin 5}
    (hj : InHalf k j) (hj' : InHalf k j') (h : Orth x (A i) (W j)) (h' : Orth x (A i') (W j')) :
    i = i' ∧ j = j' := by
  obtain ⟨g, -, hg, hb⟩ := hW.half k
  obtain ⟨a, rfl⟩ := hg j hj
  obtain ⟨b, rfl⟩ := hg j' hj'
  obtain ⟨e1, e2⟩ := bases_unique hx hA hb (fun i j => hAW i (g j)) h h'
  exact ⟨e1, by rw [e2]⟩

theorem half_half_unique (hx : IsRays x) {W U : Fin 5 → V} (hW : IsBowTie x W)
    (hU : IsBowTie x U) (hWU : Apart W U) {k l : Fin 2} {i i' j j' : Fin 5}
    (hi : InHalf k i) (hi' : InHalf k i') (hj : InHalf l j) (hj' : InHalf l j')
    (h : Orth x (W i) (U j)) (h' : Orth x (W i') (U j')) : i = i' ∧ j = j' := by
  obtain ⟨g, -, hg, hb⟩ := hW.half k
  obtain ⟨a, rfl⟩ := hg i hi
  obtain ⟨b, rfl⟩ := hg i' hi'
  obtain ⟨e1, e2⟩ := base_half_unique hx hb hU (fun i j => hWU (g i) j) hj hj' h h'
  exact ⟨by rw [e1], e2⟩

/-! ### 1b. A ray or a base and a bow-tie -/

/-- **A ray outside a bow-tie is at a right angle to at most one of its five rays.** -/
theorem ray_bowtie_unique (hx : IsRays x) {W : Fin 5 → V} (hW : IsBowTie x W) {r : V}
    (hr : ∀ j, r ≠ W j) {j j' : Fin 5} (h : Orth x r (W j)) (h' : Orth x r (W j')) : j = j' := by
  by_contra hj
  have key : ∀ j j' : Fin 5, j ≠ j' → ∃ m k l, j ≠ m ∧ j' ≠ m ∧ InHalf k j ∧ InHalf k m ∧
      InHalf l m ∧ InHalf l j' := by decide
  obtain ⟨m, k, l, h1, h2, h3, h4, h5, h6⟩ := key j j' hj
  exact no_ring_of_four hx (hr m) (fun e => hj (hW.different e)) h (hW.orth h3 h4 h1)
    (hW.orth h5 h6 h2.symm) h'.symm

/-- **At most two right angles between a base and a bow-tie** without a common ray.  (This holds for
every base, loose or not.) -/
theorem base_bowtie_pairs_le_two (hx : IsRays x) {A : Fin 3 → V} {W : Fin 5 → V}
    (hA : IsBase x A) (hW : IsBowTie x W) (hAW : Apart A W) : (pairs x A W).card ≤ 2 := by
  let S (k : Fin 2) := (pairs x A W).filter (fun ij => InHalf k ij.2)
  have hS : ∀ k, (S k).card ≤ 1 := by
    intro k
    rw [Finset.card_le_one]
    rintro ⟨i, j⟩ h ⟨i', j'⟩ h'
    simp only [S, pairs, Finset.mem_filter, Finset.mem_univ, true_and] at h h'
    obtain ⟨rfl, rfl⟩ := base_half_unique hx hA hW hAW h.2 h'.2 h.1 h'.1
    rfl
  have hsub : pairs x A W ⊆ S 0 ∪ S 1 := by
    intro ij h
    obtain ⟨k, hk⟩ := exists_half ij.2
    rw [Finset.mem_union]
    fin_cases k
    · exact Or.inl (Finset.mem_filter.2 ⟨h, hk⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨h, hk⟩)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have := hS 0
  have := hS 1
  omega

/-- If a ray of the base is at a right angle to the centre, this is the only right angle between the
base and the bow-tie. -/
theorem base_centre_unique (hx : IsRays x) {A : Fin 3 → V} {W : Fin 5 → V}
    (hA : IsBase x A) (hW : IsBowTie x W) (hAW : Apart A W) {i : Fin 3} (h : Orth x (A i) (W 0)) :
    pairs x A W = {(i, 0)} := by
  ext ⟨i', j'⟩
  simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · intro h'
    obtain ⟨k, hk⟩ := exists_half j'
    obtain ⟨e1, e2⟩ := base_half_unique hx hA hW hAW (Or.inl rfl) hk h h'
    exact ⟨e1.symm, e2.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact h

/-! ### 2. Two bow-ties -/

/-- The block `(k, l)` of the right angles between two bow-ties: base `k` of the first with base `l`
of the second. -/
noncomputable def block (x : V → E) (W U : Fin 5 → V) (k l : Fin 2) : Finset (Fin 5 × Fin 5) :=
  (pairs x W U).filter (fun ij => InHalf k ij.1 ∧ InHalf l ij.2)

theorem mem_block {W U : Fin 5 → V} {k l : Fin 2} {ij : Fin 5 × Fin 5} :
    ij ∈ block x W U k l ↔ Orth x (W ij.1) (U ij.2) ∧ InHalf k ij.1 ∧ InHalf l ij.2 := by
  simp [block, pairs]

theorem block_card (hx : IsRays x) {W U : Fin 5 → V} (hW : IsBowTie x W) (hU : IsBowTie x U)
    (hWU : Apart W U) (k l : Fin 2) : (block x W U k l).card ≤ 1 := by
  rw [Finset.card_le_one]
  rintro ⟨i, j⟩ h ⟨i', j'⟩ h'
  rw [mem_block] at h h'
  obtain ⟨rfl, rfl⟩ := half_half_unique hx hW hU hWU h.2.1 h'.2.1 h.2.2 h'.2.2 h.1 h'.1
  rfl

/-- If there are four right angles, every block has one that lies in no other block. -/
theorem own_pair (hx : IsRays x) {W U : Fin 5 → V} (hW : IsBowTie x W) (hU : IsBowTie x U)
    (hWU : Apart W U) (h4 : 4 ≤ (pairs x W U).card) (k l : Fin 2) :
    ∃ i j, Orth x (W i) (U j) ∧ InHalf k i ∧ InHalf l j ∧ i ≠ 0 ∧ j ≠ 0 := by
  by_contra hn
  push Not at hn
  let I : Finset (Fin 2 × Fin 2) := Finset.univ.erase (k, l)
  have hsub : pairs x W U ⊆ I.biUnion (fun kl => block x W U kl.1 kl.2) := by
    rintro ⟨i, j⟩ h
    have ho : Orth x (W i) (U j) := by simpa [pairs] using h
    have comb : ∀ (k l : Fin 2) (i j : Fin 5), (InHalf k i → InHalf l j → i ≠ 0 → j = 0) →
        ∃ kl : Fin 2 × Fin 2, kl ≠ (k, l) ∧ InHalf kl.1 i ∧ InHalf kl.2 j := by decide
    obtain ⟨kl, h1, h2, h3⟩ := comb k l i j (hn i j ho)
    exact Finset.mem_biUnion.2 ⟨kl, Finset.mem_erase.2 ⟨h1, Finset.mem_univ _⟩,
      mem_block.2 ⟨ho, h2, h3⟩⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 := h1.trans (Finset.sum_le_card_nsmul I _ 1 (fun kl _ => block_card hx hW hU hWU _ _))
  have h3 : I.card = 3 := by simp [I]
  rw [h3] at h2
  simp at h2
  omega

/-- **At most three right angles between two bow-ties on ten different rays**, all 25 pairs of rays
counted (arms and centres).  No condition on the planes. -/
theorem bowties_pairs_le_three (hx : IsRays x) {W U : Fin 5 → V} (hW : IsBowTie x W)
    (hU : IsBowTie x U) (hWU : Apart W U) : (pairs x W U).card ≤ 3 := by
  by_contra h4
  have own := own_pair hx hW hU hWU (by omega)
  obtain ⟨i1, j1, o1, p1, q1, m1, n1⟩ := own 0 0
  obtain ⟨i2, j2, o2, p2, q2, m2, n2⟩ := own 0 1
  obtain ⟨i3, j3, o3, p3, q3, m3, n3⟩ := own 1 0
  obtain ⟨i4, j4, o4, p4, q4, m4, n4⟩ := own 1 1
  have hUW : Apart U W := fun i j => (hWU j i).symm
  have dis : ∀ i j : Fin 5, InHalf 0 i → InHalf 1 j → i ≠ 0 → i ≠ j := by decide
  have i12 : i1 ≠ i2 := by
    rintro rfl
    exact dis _ _ q1 q2 n1 (ray_bowtie_unique hx hU (hWU i1) o1 o2)
  have i34 : i3 ≠ i4 := by
    rintro rfl
    exact dis _ _ q3 q4 n3 (ray_bowtie_unique hx hU (hWU i3) o3 o4)
  have j13 : j1 ≠ j3 := by
    rintro rfl
    exact dis _ _ p1 p3 m1 (ray_bowtie_unique hx hW (hUW j1) o1.symm o3.symm)
  have j24 : j2 ≠ j4 := by
    rintro rfl
    exact dis _ _ p2 p4 m2 (ray_bowtie_unique hx hW (hUW j2) o2.symm o4.symm)
  have z : ∀ k, InHalf k 0 := fun k => Or.inl rfl
  obtain ⟨r, hr⟩ := four_arms (c := x (W 0)) (a := x (W i1)) (a' := x (W i2)) (b := x (W i3))
    (b' := x (W i4)) (f := x (U 0)) (d := x (U j1)) (d' := x (U j3)) (e := x (U j2))
    (e' := x (U j4)) (hx.ne_zero _) (hx.ne_zero _) (hx.ne_zero _) (hx.ne_zero _) (hx.ne_zero _)
    (hx.ne_zero _) (hx.ne_zero _) (hx.ne_zero _) (hx.ne_zero _)
    (hW.orth (z 0) p1 m1.symm) (hW.orth (z 0) p2 m2.symm) (hW.orth p1 p2 i12)
    (hW.orth (z 1) p3 m3.symm) (hW.orth (z 1) p4 m4.symm) (hW.orth p3 p4 i34)
    (hU.orth (z 0) q1 n1.symm) (hU.orth (z 0) q3 n3.symm) (hU.orth q1 q3 j13)
    (hU.orth q2 (z 1) n2) (hU.orth q4 (z 1) n4) (hU.orth q2 q4 j24)
    o1.symm o2.symm o3.symm o4.symm
  exact hx.not_parallel (U j3) (U j2)
    (fun e => dis _ _ q3 q2 n3 (hU.different e)) r hr

/-- **Perpendicular centres**: then this is the only right angle between the two bow-ties. -/
theorem bowties_centres (hx : IsRays x) {W U : Fin 5 → V} (hW : IsBowTie x W)
    (hU : IsBowTie x U) (hWU : Apart W U) (h : Orth x (W 0) (U 0)) : pairs x W U = {(0, 0)} := by
  ext ⟨i, j⟩
  simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · intro h'
    obtain ⟨k, hk⟩ := exists_half i
    obtain ⟨l, hl⟩ := exists_half j
    obtain ⟨e1, e2⟩ := half_half_unique hx hW hU hWU (Or.inl rfl) hk (Or.inl rfl) hl h h'
    exact ⟨e1.symm, e2.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact h

/-- **At most one of the right angles between two bow-ties involves a centre.** -/
theorem bowties_centre_pair_unique (hx : IsRays x) {W U : Fin 5 → V} (hW : IsBowTie x W)
    (hU : IsBowTie x U) (hWU : Apart W U) :
    ((pairs x W U).filter (fun ij => ij.1 = 0 ∨ ij.2 = 0)).card ≤ 1 := by
  have hUW : Apart U W := fun i j => (hWU j i).symm
  rw [Finset.card_le_one]
  rintro ⟨i, j⟩ h ⟨i', j'⟩ h'
  simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at h h'
  obtain ⟨o, h⟩ := h
  obtain ⟨o', h'⟩ := h'
  have mixed : ∀ i j : Fin 5, Orth x (W 0) (U j) → Orth x (W i) (U 0) → i = 0 ∧ j = 0 := by
    intro i j a b
    by_cases hi : i = 0
    · subst hi
      exact ⟨rfl, ray_bowtie_unique hx hU (hWU 0) a b⟩
    by_cases hj : j = 0
    · subst hj
      exact ⟨ray_bowtie_unique hx hW (hUW 0) b.symm a.symm, rfl⟩
    obtain ⟨k, hk⟩ := exists_half i
    obtain ⟨l, hl⟩ := exists_half j
    exact (no_ring_of_four hx (hWU 0 0) (hWU i j).symm a (hU.orth hl (Or.inl rfl) hj) b.symm
      (hW.orth hk (Or.inl rfl) hi)).elim
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl
  · rw [ray_bowtie_unique hx hU (hWU 0) o o']
  · obtain ⟨rfl, rfl⟩ := mixed _ _ o o'; rfl
  · obtain ⟨rfl, rfl⟩ := mixed _ _ o' o; rfl
  · rw [ray_bowtie_unique hx hW (hUW 0) o.symm o'.symm]

/-! ### 3. The cell lemma -/

/-- At most one ray of a base is less than 45 degrees from `p`. -/
theorem near_unique (hx : IsRays x) {B : Fin 3 → V} (hB : IsBase x B) {p : E} {i j : Fin 3}
    (hi : Near p (x (B i))) (hj : Near p (x (B j))) : i = j := by
  by_contra h
  exact near_not_orth (hx.ne_zero _) (hx.ne_zero _) hi hj (hB i j h)

/-- **Cell lemma.**  `x` a Kochen-Specker system, `B j` loose bases (any number of them, not
necessarily all), `p` a direction in no gap of a `B j`.  Then every colouring `c` of the core has a 1
at a right angle to a loose ray that is less than 45 degrees from `p`. -/
theorem cell_lemma (h : IsKS x) {J : Type} (B : J → Fin 3 → V) (hB : ∀ j, IsLoose x (B j))
    (p : E) (hp : ∀ j, ¬InGap x (B j) p) (c : Set V) (hc : IsColouring x (core B) c) :
    ∃ v ∈ c, ∃ j i, Near p (x (B j i)) ∧ Orth x v (B j i) := by
  by_contra hn
  push Not at hn
  refine (isKS_iff.1 h).2 ⟨c ∪ {v | ∃ j i, v = B j i ∧ Near p (x v)}, fun _ _ => trivial, ?_, ?_⟩
  · rintro v (hv | ⟨j, i, rfl, hv⟩) w (hw | ⟨j', i', rfl, hw⟩) hvw
    · exact hc.not_orth v hv w hw hvw
    · exact hn v hv j' i' hw
    · exact fun o => hn w hw j i hv o.symm
    · exact near_not_orth (h.ne_zero _) (h.ne_zero _) hv hw
  · intro T hT _
    by_cases hcore : ∀ i, T i ∈ core B
    · obtain ⟨i, hi⟩ := hc.meets T hT hcore
      exact ⟨i, Or.inl hi⟩
    · simp only [core, Set.mem_ofPred_eq] at hcore
      push Not at hcore
      obtain ⟨i, j, k, e⟩ := hcore
      have hall := (hB j).loose T hT ⟨i, k, e⟩
      choose g hg using hall
      have hinj : Function.Injective g := by
        intro a b hab
        apply hT.inj h.isRays
        rw [hg, hg, hab]
      obtain ⟨m, hm⟩ := _root_.not_forall_not.1 (hp j)
      obtain ⟨a, rfl⟩ := Finite.surjective_of_injective hinj m
      exact ⟨a, Or.inr ⟨j, g a, hg a, by rw [hg a]; exact hm⟩⟩

/-! ### 4. Rays that are always 0 or always 1 -/

/-- A colouring of `S` restricted to a part `C` is a colouring of `C`. -/
theorem IsColouring.restrict {S C c : Set V} (h : IsColouring x S c) (hC : C ⊆ S) :
    IsColouring x C (c ∩ C) where
  subset := Set.inter_subset_right
  not_orth := fun v hv w hw => h.not_orth v hv.1 w hw.1
  meets := by
    intro T hT hTC
    obtain ⟨i, hi⟩ := h.meets T hT (fun i => hC (hTC i))
    exact ⟨i, hi, hTC i⟩

/-- **If `u` or `v` is 1 in every colouring of `C`, then `u × v` is 0 in every colouring of
`C ∪ {u × v}`.**  `w` is the vertex of the ray of `u × v` (it may already belong to `C`). -/
theorem cross_always_zero (hx : IsRays x) {C : Set V} {u v w : V}
    (huv : ∀ c, IsColouring x C c → u ∈ c ∨ v ∈ c) {r : ℝ} (hw : x w = r • cross (x u) (x v)) :
    ∀ c, IsColouring x (C ∪ {w}) c → w ∉ c := by
  intro c hc hwc
  have wu : Orth x w u := by
    unfold Orth; rw [hw, real_inner_smul_left, cross_orth_left, mul_zero]
  have wv : Orth x w v := by
    unfold Orth; rw [hw, real_inner_smul_left, cross_orth_right, mul_zero]
  rcases huv _ (hc.restrict Set.subset_union_left) with h | h
  · exact hc.not_orth w hwc u h.1 (hx.ne_of_orth wu) wu
  · exact hc.not_orth w hwc v h.1 (hx.ne_of_orth wv) wv

/-- **A ray is 1 in every colouring if it lies in a base whose two other rays are never 1.** -/
theorem always_one {C : Set V} {B : Fin 3 → V} (hB : IsBase x B) (hBC : ∀ i, B i ∈ C)
    (h1 : ∀ c, IsColouring x C c → B 1 ∉ c) (h2 : ∀ c, IsColouring x C c → B 2 ∉ c) :
    ∀ c, IsColouring x C c → B 0 ∈ c := by
  intro c hc
  obtain ⟨i, hi⟩ := hc.meets B hB hBC
  fin_cases i
  · exact hi
  · exact absurd hi (h1 c hc)
  · exact absurd hi (h2 c hc)

/-- **A base hung on three rays.**  `B` a base of rays outside `C`; the only ray of `C` at a right
angle to `B i` is `w i`.  A colouring `c` of `C` can be continued to `C` and `B` exactly if `w 0`,
`w 1`, `w 2` are not all 1. -/
theorem hung_base_stops (hx : IsRays x) {C : Set V} {B w : Fin 3 → V} (hB : IsBase x B)
    (hBC : ∀ i, B i ∉ C) (hwC : ∀ i, w i ∈ C)
    (hw : ∀ i, ∀ v ∈ C, Orth x (B i) v ↔ v = w i) {c : Set V} (hc : IsColouring x C c) :
    (∃ c', IsColouring x (C ∪ Set.range B) c' ∧ c' ∩ C = c) ↔ ¬∀ i, w i ∈ c := by
  constructor
  · rintro ⟨c', hc', rfl⟩ hall
    obtain ⟨i, hi⟩ := hc'.meets B hB (fun i => Or.inr ⟨i, rfl⟩)
    have o := (hw i (w i) (hwC i)).2 rfl
    exact hc'.not_orth _ hi _ (hall i).1 (hx.ne_of_orth o) o
  · intro hn
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    have hno : ∀ v ∈ c, ¬Orth x (B i) v := by
      intro v hv o
      rw [(hw i v (hc.subset hv)).1 o] at hv
      exact hi hv
    refine ⟨insert (B i) c, ⟨?_, ?_, ?_⟩, ?_⟩
    · rintro v (rfl | hv)
      · exact Or.inr ⟨i, rfl⟩
      · exact Or.inl (hc.subset hv)
    · rintro v (rfl | hv) v' (rfl | hv') hne
      · exact absurd rfl hne
      · exact hno v' hv'
      · exact fun o => hno v hv o.symm
      · exact hc.not_orth v hv v' hv' hne
    · intro T hT hTS
      by_cases hTC : ∀ k, T k ∈ C
      · obtain ⟨k, hk⟩ := hc.meets T hT hTC
        exact ⟨k, Or.inr hk⟩
      push Not at hTC
      obtain ⟨k, hk⟩ := hTC
      obtain ⟨l, hl⟩ := (hTS k).resolve_left hk
      have third : ∀ k l : Fin 3, k ≠ l → ∃ m, k ≠ m ∧ l ≠ m := by decide
      have hall : ∀ m, ∃ l, B l = T m := by
        intro m
        rcases hTS m with hm | hm
        swap
        · exact hm
        exfalso
        have hmk : k ≠ m := by rintro rfl; exact hk hm
        obtain ⟨n, hkn, hmn⟩ := third k m hmk
        have em : T m = w l := (hw l _ hm).1 (by rw [hl]; exact hT k m hmk)
        rcases hTS n with hn | ⟨l', hl'⟩
        · have en : T n = w l := (hw l _ hn).1 (by rw [hl]; exact hT k n hkn)
          exact hmn (hT.inj hx (em.trans en.symm))
        · have hll : l ≠ l' := by
            rintro rfl
            exact hkn (hT.inj hx (hl.symm.trans hl'))
          obtain ⟨s, h1, h2⟩ := third l l' hll
          refine no_ring_of_four hx (a := T m) (b := B l) (c := B s) (d := B l') ?_
            (fun e => hll (hB.inj hx e)) ?_ (hB _ _ h1) (hB _ _ h2.symm) ?_
          · intro e; exact hBC s (e ▸ hm)
          · rw [hl]; exact hT m k hmk.symm
          · rw [hl']; exact hT n m hmn.symm
      choose g hg using hall
      have hinj : Function.Injective g := by
        intro a b hab
        apply hT.inj hx
        rw [← hg, ← hg, hab]
      obtain ⟨a, rfl⟩ := Finite.surjective_of_injective hinj i
      exact ⟨a, Or.inl (hg a).symm⟩
    · ext v
      constructor
      · rintro ⟨rfl | hv, hvC⟩
        · exact absurd hvC (hBC i)
        · exact hv
      · exact fun hv => ⟨Or.inr hv, hc.subset hv⟩

end BowTies
