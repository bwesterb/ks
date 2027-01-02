import MissingSignPaths.Graph

/-! # The number of paths: `m = N - 2 - s - T` (math-model 107p, section 1) -/

open OneFailure FieldRecovered
open scoped Classical
open TwoThreefold (bases)

namespace MissingSignPaths

variable {V : Type} [Fintype V] {G : SimpleGraph V} {F : Fin 3 → V} {S : Set V} {a b : V → Fin 3 → ℝ}

theorem mem_bases {t : Finset V} : t ∈ bases G ↔ ∃ p q r, Base G p q r ∧ t = {p, q, r} := by
  unfold bases
  rw [SimpleGraph.mem_cliqueFinset_iff]
  constructor
  · intro h
    obtain ⟨p, q, r, h1, h2, h3, e⟩ := SimpleGraph.is3Clique_iff.1 h
    exact ⟨p, q, r, ⟨h1, h2, h3⟩, e⟩
  · rintro ⟨p, q, r, h, rfl⟩
    exact SimpleGraph.is3Clique_triple_iff.2 ⟨h.1, h.2.1, h.2.2⟩

/-- A base through two given rays is given by them. -/
theorem base_of_mem {t : Finset V} (ht : t ∈ bases G) {y z : V} (yt : y ∈ t) (zt : z ∈ t) (n : y ≠ z) : ∃ s, Base G s y z ∧ t = {s, y, z} := by
  obtain ⟨p, q, r, h, rfl⟩ := mem_bases.1 ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at yt zt
  have h1 := h.1; have h2 := h.2.1; have h3 := h.2.2
  rcases yt with rfl | rfl | rfl <;> rcases zt with rfl | rfl | rfl <;> first | exact absurd rfl n | skip
  · exact ⟨r, ⟨h2.symm, h3.symm, h1⟩, by ext; simp; tauto⟩
  · exact ⟨q, ⟨h1.symm, h3, h2⟩, by ext; simp; tauto⟩
  · exact ⟨r, ⟨h3.symm, h2.symm, h1.symm⟩, by ext; simp; tauto⟩
  · exact ⟨p, ⟨h1, h2, h3⟩, rfl⟩
  · exact ⟨q, ⟨h3, h1.symm, h2.symm⟩, by ext; simp; tauto⟩
  · exact ⟨p, ⟨h2, h1, h3.symm⟩, by ext; simp; tauto⟩

section
variable (P : Pl G F S a b)
include P

theorem Pl.injF {i j : Fin 3} (e : F i = F j) : i = j := by by_contra n; exact (P.T.fail.base i j n).ne e

theorem Pl.bases_eq {t t' : Finset V} (ht : t ∈ bases G) (ht' : t' ∈ bases G) {y z : V} (n : y ≠ z) (yt : y ∈ t) (zt : z ∈ t) (yt' : y ∈ t') (zt' : z ∈ t') : t = t' := by
  obtain ⟨s, h, rfl⟩ := base_of_mem ht yt zt n; obtain ⟨s', h', rfl⟩ := base_of_mem ht' yt' zt' n
  rw [P.thin n h.1.symm h'.1.symm h.2.1.symm h'.2.1.symm]

/-- The missed base. -/
noncomputable def frameSet (F : Fin 3 → V) : Finset V := Finset.univ.image F

/-- The mates: rays in a coordinate plane that are neither axes nor in `S`. -/
noncomputable def mates (F : Fin 3 → V) (S : Set V) (a : V → Fin 3 → ℝ) : Finset V := Finset.univ.filter fun v => (∀ i, v ≠ F i) ∧ v ∉ S ∧ ∃ i, a v i = 0

/-- The old bases, and the sides. -/
noncomputable def olds (G : SimpleGraph V) (F : Fin 3 → V) : Finset (Finset V) := (bases G).filter fun t => t ≠ frameSet F ∧ ∃ i, F i ∈ t
noncomputable def sides (G : SimpleGraph V) (F : Fin 3 → V) : Finset (Finset V) := (bases G).filter fun t => ∀ i, F i ∉ t

theorem Pl.frame_mem : frameSet F ∈ bases G := mem_bases.2 ⟨F 0, F 1, F 2, ⟨P.T.fail.base 0 1 (by decide), P.T.fail.base 0 2 (by decide), P.T.fail.base 1 2 (by decide)⟩, by
  ext v; simp [frameSet, Fin.exists_fin_succ, eq_comm]⟩

/-- **Every other base has a member of `S`.** -/
theorem Pl.met {t : Finset V} (ht : t ∈ bases G) (n : t ≠ frameSet F) : ∃ s ∈ S, s ∈ t := by
  obtain ⟨p, q, r, h, rfl⟩ := mem_bases.1 ht
  rcases P.T.fail.met p q r h with k | k | k | k
  · exact ⟨p, k, by simp⟩
  · exact ⟨q, k, by simp⟩
  · exact ⟨r, k, by simp⟩
  · refine absurd (Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_).symm n
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      rcases k i with e | e | e <;> simp [e]
    · rw [frameSet, Finset.card_image_of_injective _ fun i j e => P.injF e, Finset.card_univ, Fintype.card_fin]; exact Finset.card_le_three

/-- **An old base**: an axis `F i`, a blocker of it and the mate. -/
theorem Pl.old_rule {t : Finset V} (h : t ∈ olds G F) : ∃ i, ∃ s ∈ S, ∃ z ∈ mates F S a, a s i = 0 ∧ a z i = 0 ∧ Base G (F i) s z ∧ t = {F i, s, z} := by
  obtain ⟨ht, n, i, hi⟩ := Finset.mem_filter.1 h
  obtain ⟨s, hs, st⟩ := P.met ht n
  obtain ⟨z, hb, e⟩ := base_of_mem ht hi st (P.T.out hs i)
  have s0 := (P.adjF (P.T.out hs i)).1 hb.2.2
  have z0 := (P.adjF (G.ne_of_adj hb.1).symm).1 hb.1.symm
  refine ⟨i, s, hs, z, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j e' => ?_, fun zS => P.T.fail.indep z zS s hs hb.2.1, i, z0⟩, s0, z0, ⟨hb.2.2, hb.1.symm, hb.2.1.symm⟩, by rw [e]; ext; simp; tauto⟩
  have ij : i ≠ j := fun k => hb.1.ne (by rw [e', k])
  exact P.T.side hs ij s0 ((P.adjF (P.T.out hs j)).1 (e' ▸ hb.2.1))

/-- A mate is in an old base. -/
theorem Pl.mate_rule {v : V} (h : v ∈ mates F S a) : ∃ t ∈ olds G F, v ∈ t := by
  obtain ⟨-, ax, vS, i, v0⟩ := Finset.mem_filter.1 h
  obtain ⟨p, q, hb⟩ := P.cov v
  have ht : ({v, p, q} : Finset V) ∈ bases G := mem_bases.2 ⟨v, p, q, hb, rfl⟩
  have n : ({v, p, q} : Finset V) ≠ frameSet F := fun e => by
    have : v ∈ frameSet F := by rw [← e]; simp
    obtain ⟨j, -, k⟩ := Finset.mem_image.1 this; exact ax j k.symm
  refine ⟨_, Finset.mem_filter.2 ⟨ht, n, ?_⟩, by simp⟩
  obtain ⟨s, hs, st⟩ := P.met ht n
  have sv : s ≠ v := fun e => vS (e ▸ hs)
  obtain ⟨j, hj⟩ := P.plane s hs
  obtain ⟨z, hb', e⟩ := base_of_mem ht st (show v ∈ ({v, p, q} : Finset V) by simp) sv
  by_contra k
  push Not at k
  exact (P.interior (s := s) (y := v) (z := z) ⟨hb'.2.2, hb'.1.symm, hb'.2.1.symm⟩ hs hj (ax j) fun h => k j (by rw [e, ← h]; simp)).1 i v0

/-- **A side**: a blocker and two interiors. -/
theorem Pl.side_rule {t : Finset V} (h : t ∈ sides G F) : ∃ s ∈ S, ∃ i, a s i = 0 ∧ ∃ y z, Base G s y z ∧ Int a y ∧ Int a z ∧ t = {s, y, z} := by
  obtain ⟨ht, n⟩ := Finset.mem_filter.1 h
  obtain ⟨s, hs, st⟩ := P.met ht fun e => n 0 (by rw [e]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
  obtain ⟨i, hi⟩ := P.plane s hs
  obtain ⟨y, yt, ys⟩ : ∃ y ∈ t, y ≠ s := by
    obtain ⟨p, q, r, hb, rfl⟩ := mem_bases.1 ht
    by_cases k : p = s
    · exact ⟨q, by simp, fun e => hb.1.ne (k.trans e.symm)⟩
    · exact ⟨p, by simp, k⟩
  obtain ⟨z, hb, e⟩ := base_of_mem ht st yt ys.symm
  have := P.interior (s := s) (y := y) (z := z) ⟨hb.2.2, hb.1.symm, hb.2.1.symm⟩ hs hi (fun h => n i (h ▸ yt)) fun h => n i (by rw [e, ← h]; simp)
  exact ⟨s, hs, i, hi, y, z, ⟨hb.2.2, hb.1.symm, hb.2.1.symm⟩, this.1, this.2, by rw [e]; ext; simp; tauto⟩

theorem Pl.card_mates : (mates F S a).card = (olds G F).card := by
  have ex : ∀ v ∈ mates F S a, ∃ t ∈ olds G F, v ∈ t := fun v hv => P.mate_rule hv
  choose t ht vt using ex
  refine Finset.card_bij t ht (fun v hv w hw e => ?_) fun u hu => ?_
  · obtain ⟨i, s, hs, z, hz, -, -, -, et⟩ := P.old_rule (ht v hv)
    have one : ∀ v ∈ mates F S a, v ∈ ({F i, s, z} : Finset V) → v = z := fun v hv h => by
      obtain ⟨-, ax, vS, -⟩ := Finset.mem_filter.1 hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h; exacts [absurd h (ax i), absurd (h ▸ hs) vS, h]
    rw [one v hv (et ▸ vt v hv), one w hw (et ▸ e ▸ vt w hw)]
  · obtain ⟨i, s, hs, z, hz, s0, z0, hb, et⟩ := P.old_rule hu
    refine ⟨z, hz, ?_⟩
    obtain ⟨j, s', hs', z', hz', s0', z0', hb', et'⟩ := P.old_rule (ht z hz)
    have h := vt z hz
    obtain ⟨-, ax, vS, -⟩ := Finset.mem_filter.1 hz
    have e : z = z' := by
      rw [et'] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h; exacts [absurd h (ax j), absurd (h ▸ hs') vS, h]
    have ij : i = j := by by_contra n; exact P.side ax n z0 (e ▸ z0')
    refine P.bases_eq (Finset.mem_filter.1 (ht z hz)).1 (Finset.mem_filter.1 hu).1 (ax i) (vt z hz) ?_ (by rw [et]; simp) (by rw [et]; simp)
    rw [et', ij]; simp

theorem Pl.card_sides : (sides G F).card = (H G S a).edgeFinset.card := by
  have ex : ∀ t ∈ sides G F, ∃ e ∈ (H G S a).edgeFinset, ∀ v : Ints a, v ∈ e ↔ v.1 ∈ t := fun t ht => by
    obtain ⟨s, hs, i, s0, y, z, hb, hy, hz, rfl⟩ := P.side_rule ht
    refine ⟨s(⟨y, hy⟩, ⟨z, hz⟩), SimpleGraph.mem_edgeFinset.2 ⟨i, s, hs, s0, hb⟩, fun v => ?_⟩
    simp only [Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl) <;> simp
    · rintro (h | h | h)
      · exact absurd s0 (h ▸ v.2 i)
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
  choose e he em using ex
  refine Finset.card_bij e he (fun t ht t' ht' k => ?_) fun u hu => ?_
  · obtain ⟨s, hs, i, s0, y, z, hb, hy, hz, et⟩ := P.side_rule ht
    have h1 := (em t ht ⟨y, hy⟩).2 (by rw [et]; simp); have h2 := (em t ht ⟨z, hz⟩).2 (by rw [et]; simp)
    exact P.bases_eq (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht').1 hb.2.2.ne (by rw [et]; simp) (by rw [et]; simp) ((em t' ht' ⟨y, hy⟩).1 (k ▸ h1)) ((em t' ht' ⟨z, hz⟩).1 (k ▸ h2))
  · induction u using Sym2.ind with
    | _ y z =>
      obtain ⟨i, s, hs, s0, hb⟩ := SimpleGraph.mem_edgeFinset.1 hu
      have ht : ({s, y.1, z.1} : Finset V) ∈ sides G F := Finset.mem_filter.2 ⟨mem_bases.2 ⟨_, _, _, hb, rfl⟩, fun j h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h; exacts [P.T.out hs j h, P.int_ne y.2 j h.symm, P.int_ne z.2 j h.symm]⟩
      refine ⟨_, ht, ?_⟩
      have h1 := (em _ ht y).2 (by simp); have h2 := (em _ ht z).2 (by simp)
      exact (Sym2.mem_and_mem_iff fun e => hb.2.2.ne (congrArg Subtype.val e)).1 ⟨h1, h2⟩

/-- **The number of paths**: `m = N - 2 - s - T`, with the numbers `n = N - 3 - s - q` and `R = T - 1 - q`. -/
theorem Pl.count : Fintype.card (Ints a) + (3 + S.ncard + (olds G F).card) = Fintype.card V ∧ (sides G F).card + (1 + (olds G F).card) = (bases G).card ∧
    Fintype.card (H G S a).ConnectedComponent + (2 + S.ncard + (bases G).card) = Fintype.card V := by
  have h1 : Fintype.card (Ints a) + (3 + S.ncard + (olds G F).card) = Fintype.card V := by
    have e : (Finset.univ : Finset V) = ((Finset.univ.filter fun v => Int a v) ∪ mates F S a) ∪ (frameSet F ∪ S.toFinset) := by
      ext v; simp only [Finset.mem_univ, true_iff, Finset.mem_union, Finset.mem_filter, true_and, mates, Set.mem_toFinset, frameSet, Finset.mem_image]
      by_cases h : ∃ i, v = F i
      · obtain ⟨i, rfl⟩ := h; exact Or.inr (Or.inl ⟨i, rfl⟩)
      push Not at h
      by_cases h' : v ∈ S
      · exact Or.inr (Or.inr h')
      by_cases k : Int a v
      · exact Or.inl (Or.inl k)
      · unfold Int at k; push Not at k; exact Or.inl (Or.inr ⟨h, h', k⟩)
    have d1 : Disjoint (Finset.univ.filter fun v => Int a v) (mates F S a) := Finset.disjoint_left.2 fun v h k => by
      obtain ⟨-, -, -, i, hi⟩ := Finset.mem_filter.1 k; exact (Finset.mem_filter.1 h).2 i hi
    have d2 : Disjoint (frameSet F) S.toFinset := Finset.disjoint_left.2 fun v h k => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; exact P.T.fail.out i (Set.mem_toFinset.1 k)
    have d3 : Disjoint ((Finset.univ.filter fun v => Int a v) ∪ mates F S a) (frameSet F ∪ S.toFinset) := Finset.disjoint_left.2 fun v h k => by
      rcases Finset.mem_union.1 k with k | k
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 k
        rcases Finset.mem_union.1 h with h | h
        · exact P.int_ne (Finset.mem_filter.1 h).2 i rfl
        · exact (Finset.mem_filter.1 h).2.1 i rfl
      · have k := Set.mem_toFinset.1 k
        rcases Finset.mem_union.1 h with h | h
        · obtain ⟨i, hi⟩ := P.plane v k; exact (Finset.mem_filter.1 h).2 i hi
        · exact (Finset.mem_filter.1 h).2.2.1 k
    have c := congrArg Finset.card e
    rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d1, Finset.card_union_of_disjoint d2, P.card_mates, frameSet, Finset.card_image_of_injective _ fun i j e => P.injF e,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, ← Set.ncard_eq_toFinset_card'] at c
    rw [Fintype.card_subtype]; omega
  have h2 : (sides G F).card + (1 + (olds G F).card) = (bases G).card := by
    have c := Finset.card_filter_add_card_filter_not (s := bases G) (fun t => ∀ i, F i ∉ t)
    have e : ((bases G).filter fun t => ¬∀ i, F i ∉ t) = insert (frameSet F) (olds G F) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_insert, olds, not_forall, not_not]
      constructor
      · rintro ⟨h, k⟩; by_cases e : t = frameSet F
        exacts [Or.inl e, Or.inr ⟨h, e, k⟩]
      · rintro (rfl | h)
        exacts [⟨P.frame_mem, 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, ⟨h.1, h.2.2⟩]
    rw [e, Finset.card_insert_of_notMem fun h => (Finset.mem_filter.1 h).2.1 rfl] at c
    unfold sides; omega
  have h3 := P.paths
  rw [← P.card_sides] at h3
  exact ⟨h1, h2, by omega⟩

end

end MissingSignPaths
