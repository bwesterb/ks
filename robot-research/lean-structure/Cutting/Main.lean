import Cutting.Proofs

/-!
# Cutting a system at a ray: the main theorems

Text: `notebook/32`, sections 1 and 2; `notebook/33`, sections 1 and 2; Theorem E and the counting
rules of `agents/outside/EVERY/PROOF.md`, sections 0 and 1.  Definitions: `Statement.lean`.
`IsKS x` does not say that every ray lies in a base; only `once_each` needs that.
-/

open scoped InnerProductSpace
open TriangleRules Exchange

namespace Cutting

variable {V : Type} {x : V → E}

/-! ### 1. Cutting at a ray -/

/-- **Cutting at a ray.**  Let `v` be a ray of a Kochen-Specker system, finite or not.  In the set
of `v` and all rays of the bases that miss `v`, the ray `v` is 0 in every colouring. -/
theorem always_zero (h : IsKS x) (v : V) : AlwaysZero x (raysOff x v) v :=
  alwaysZero_off_iff.2 (forces_basesOff h v)

/-- The same as a statement on the list of bases that miss `v`. -/
theorem forced (h : IsKS x) (v : V) : Forces x (basesOff x v) v := forces_basesOff h v

/-- The two readings agree, for any vectors: "`v` is 0 in every colouring of the set of `v` and the
bases that miss it" and "every set of rays with `v` and without a right angle misses one of these
bases". -/
theorem always_zero_iff_forced {v : V} :
    AlwaysZero x (raysOff x v) v ↔ Forces x (basesOff x v) v := alwaysZero_off_iff

/-! ### 2. Three sets that force a 0 -/

/-- **Three sets that force a 0.**  Let `t` be a base of a set of rays (any vectors).  The set has no
colouring exactly when each ray of `t` is always 0 in the set of that ray and the bases that miss
it. -/
theorem three_sets {t : Finset V} (ht : IsBase x t) :
    (¬∃ c, IsColouring x Set.univ c) ↔ ∀ v ∈ t, AlwaysZero x (raysOff x v) v := by
  rw [noColouring_iff]
  simp only [always_zero_iff_forced]
  exact uncolourable_iff (Ok := NoRightAngle x) (T := {t | IsBase x t}) (t := t) ht

/-- For rays: a set with a base `t` is a Kochen-Specker system exactly when the three rays of `t` are
forced to 0. -/
theorem isKS_iff_three_sets (hx : IsRays x) {t : Finset V} (ht : IsBase x t) :
    IsKS x ↔ ∀ v ∈ t, AlwaysZero x (raysOff x v) v := by
  classical
  refine ⟨fun h v _ => always_zero h v, fun h => ⟨hx.ne_zero, hx.not_parallel, fun c hc => ?_⟩⟩
  obtain ⟨s, hs, hm⟩ := noColouring_iff.1 ((three_sets ht).2 h) c hc
  obtain ⟨a, b, d, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 hs
  exact ⟨a, b, d, h1.1, h2.1, h3.1, h1.2, h2.2, h3.2, hm a (by simp), hm b (by simp), hm d (by simp)⟩

/-! ### 3. A forced 0 is a covering -/

/-- **A forced 0 is a covering.**  If `v` is always 0 in the set of `v` and the bases that miss it,
these bases take care of every direction `p` at 45 degrees **or less** from `v`: for some base that
misses `v`, all three rays are at 45 degrees or more from `p`.  The set may be infinite. -/
theorem covers_cap {v : V} (hv : x v ≠ 0) (h : AlwaysZero x (raysOff x v) v) (p : E)
    (hp : ‖p‖ ^ 2 * ‖x v‖ ^ 2 ≤ 2 * ⟪p, x v⟫_ℝ ^ 2) : ∃ t, IsBase x t ∧ v ∉ t ∧ InGap x t p := by
  obtain ⟨t, ht, -, hg⟩ := forced_cover (always_zero_iff_forced.1 h) hv hp
  exact ⟨t, ht.1, ht.2, hg⟩

/-- The same with angles between vectors (0 to 180 degrees; `Real.pi / 4` is 45 degrees). -/
theorem covers_cap_angle {v : V} (hx : ∀ w, x w ≠ 0) (h : AlwaysZero x (raysOff x v) v) {p : E}
    (hp : p ≠ 0) (ha : InnerProductGeometry.angle p (x v) ≤ Real.pi / 4) :
    ∃ t, IsBase x t ∧ v ∉ t ∧ ∀ a ∈ t, Real.pi / 4 ≤ InnerProductGeometry.angle p (x a) ∧
      InnerProductGeometry.angle p (x a) ≤ 3 * (Real.pi / 4) := by
  obtain ⟨t, ht, hvt, hg⟩ := covers_cap (hx v) h p ((closed_iff_angle hp (hx v)).2 (Or.inl ha))
  refine ⟨t, ht, hvt, fun a hat => ?_⟩
  have := hg a hat
  rwa [near_iff_angle hp (hx a), not_or, not_lt, not_lt] at this

/-! ### 4. Counting -/

/-- From rays to bases: if a forced 0 needs `3k - 1` rays, it needs `k` bases.  With 20 rays: seven
bases. -/
theorem price_of_rays {k : ℕ} (h : RayPrice (3 * k - 1)) : BasePrice k := by
  classical
  intro V x v F hx hF hf
  have h1 := h x v (insert v (F.biUnion id)) hx (by simp) ((alwaysZero_iff_forces (by simp)).2
    (hf.mono fun t ht => ⟨(hF t ht).1, fun a ha => by
      simp only [Finset.coe_insert, Finset.coe_biUnion, id, Set.mem_insert_iff, Set.mem_iUnion,
        Finset.mem_coe]
      exact Or.inr ⟨t, ht, ha⟩⟩))
  have h2 := Finset.card_insert_le v (F.biUnion id)
  have h3 : (F.biUnion id).card ≤ F.card * 3 :=
    Finset.card_biUnion_le_card_mul _ _ _ fun t ht => (hF t ht).1.card_eq.le
  omega

section Count
variable [Fintype V]

/-- **At most `T - k`.**  If a forced 0 needs `k` bases that miss it, every ray of a system with `T`
bases lies in at most `T - k` of them. -/
theorem through_le {k : ℕ} (hk : BasePrice k) (h : IsKS x) (v : V) :
    (through x v).card + k ≤ (bases x).card := by
  simpa using drop_count hk (IsKS.isRays' h) ∅ (v := v) (by simp) (by simpa using forced h v)

/-- **Dropped together.**  If `v` is still forced to 0 without the bases in `D` (which miss `v`),
then `D` has at most `T - k(v) - k` members, `k(v)` = number of bases through `v`. -/
theorem dropped_together {k : ℕ} (hk : BasePrice k) (h : IsKS x) {v : V} (D : Finset (Finset V))
    (hD : ∀ t ∈ D, IsBase x t ∧ v ∉ t) (hf : Forces x (basesOff x v \ (D : Set (Finset V))) v) :
    D.card + (through x v).card + k ≤ (bases x).card := drop_count hk (IsKS.isRays' h) D hD hf

/-- The last row of the table (`k = 10`, 11 bases): with at most `k + 1` bases, and every ray in a
base, every ray lies in one base only and there are `3T` rays. -/
theorem once_each {k : ℕ} (hk : BasePrice k) (h : IsKS x) (hT : (bases x).card ≤ k + 1)
    (hc : ∀ v, ∃ t, IsBase x t ∧ v ∈ t) : Fintype.card V = 3 * (bases x).card := by
  classical
  have h1 : ∀ v, (through x v).card = 1 := fun v => by
    have := through_le hk h v
    obtain ⟨t, ht⟩ := hc v
    have := Finset.card_pos.2 ⟨t, mem_through.2 ht⟩
    omega
  have h2 : ∑ v : V, (through x v).card = ∑ t ∈ bases x, t.card := by
    simp only [through, Finset.card_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => by simp
  rw [Finset.sum_congr rfl fun v _ => h1 v,
    Finset.sum_congr rfl fun t ht => (mem_bases.1 ht).card_eq] at h2
  simpa [mul_comm] using h2

end Count

/-- (0.1) A base `A` is needed to force `v` exactly when it lies in every list of bases that forces
`v`. -/
theorem needed_iff_in_all {v : V} {A : Finset V} :
    ¬Forces x (basesOff x v \ {A}) v ↔ ∀ F ⊆ basesOff x v, Forces x F v → A ∈ F := by
  constructor
  · intro hn F hF hf
    by_contra hAF
    exact hn (hf.mono fun t ht => ⟨hF ht, fun e => hAF (e ▸ ht)⟩)
  · exact fun hall hf => (hall _ Set.sdiff_subset hf).2 rfl

/-- (0.5) `A` is needed to force `v` exactly when `v` is 1 in some assignment that fails at `A`
only. -/
theorem needed_iff_one {v : V} {A : Finset V} :
    ¬Forces x (basesOff x v \ {A}) v ↔ ∃ c, ColoursBut x A c ∧ v ∈ c := by
  constructor
  · intro hn
    unfold Forces at hn
    push Not at hn
    obtain ⟨c, hc, hv, hm⟩ := hn
    refine ⟨c, ⟨hc, fun t ht hne => ?_⟩, hv⟩
    by_cases hvt : v ∈ t
    · exact ⟨v, hvt, hv⟩
    · exact hm t ⟨⟨ht, hvt⟩, hne⟩
  · rintro ⟨c, hc, hv⟩ hf
    obtain ⟨t, ht, hm⟩ := hf c hc.noRightAngle hv
    obtain ⟨a, ha, hac⟩ := hc.base t ht.1.1 ht.2
    exact hm a ha hac

/-- (0.4) What is true of spare bases (those that can be dropped one at a time): if there are more
than `T - k(v) - k` of them in `D`, some assignment with `v = 1` fails at two or more bases of `D`
and nowhere else. -/
theorem spare_pair [Fintype V] {k : ℕ} (hk : BasePrice k) (h : IsKS x) {v : V}
    (D : Finset (Finset V)) (hD : ∀ t ∈ D, IsBase x t ∧ v ∉ t)
    (hs : ∀ A ∈ D, Forces x (basesOff x v \ {A}) v)
    (hc : (bases x).card < D.card + (through x v).card + k) :
    ∃ c, NoRightAngle x c ∧ v ∈ c ∧ (∀ t, IsBase x t → t ∉ D → ∃ a ∈ t, a ∈ c) ∧
      ∃ A ∈ D, ∃ B ∈ D, A ≠ B ∧ (∀ a ∈ A, a ∉ c) ∧ ∀ a ∈ B, a ∉ c := by
  have hn : ¬Forces x (basesOff x v \ (D : Set (Finset V))) v := fun hf =>
    absurd (dropped_together hk h D hD hf) (by omega)
  unfold Forces at hn
  push Not at hn
  obtain ⟨c, hfree, hv, hm⟩ := hn
  have hout : ∀ t, IsBase x t → t ∉ D → ∃ a ∈ t, a ∈ c := fun t ht htD => by
    by_cases hvt : v ∈ t
    · exact ⟨v, hvt, hv⟩
    · exact hm t ⟨⟨ht, hvt⟩, htD⟩
  obtain ⟨A, hA, hAm⟩ := forced h v c hfree hv
  have hAD : A ∈ D := by
    by_contra hAD
    obtain ⟨a, ha, hac⟩ := hout A hA.1 hAD
    exact hAm a ha hac
  obtain ⟨B, hB, hBm⟩ := hs A hAD c hfree hv
  have hBD : B ∈ D := by
    by_contra hBD
    obtain ⟨a, ha, hac⟩ := hout B hB.1.1 hBD
    exact hBm a ha hac
  exact ⟨c, hfree, hv, hout, A, hAD, B, hBD, fun e => hB.2 e.symm, hAm, hBm⟩

/-- **Theorem E.**  The bases of a closed family at `v` can be dropped together: `v` is forced to 0
by the other bases that miss `v`. -/
theorem closed_family (h : IsKS x) {v : V} {F' : Set (Finset V)} {y : Finset V → V}
    (hF : IsClosedFamily x v F' y) : Forces x (basesOff x v \ F') v := by
  refine forces_iff.1 (closed_drop (forces_iff.2 (forced h v)) y hF.mem
    (fun B hB => ⟨fun e => (hF.base B hB).2 (e ▸ hF.mem B hB), fun ha => hF.not_next B hB ha.2⟩)
    (fun B hB t ht => hF.only B hB t ht.1)
    (fun B hB B' hB' ha => hF.apart B hB B' hB' ha.1 ha.2) fun B hB z hz ha => ?_)
  by_cases hvz : v = z
  · exact absurd (by rw [real_inner_comm, hvz]; exact ha.2) (hF.not_next B hB)
  · rcases hF.neighbours B hB z hz ha.2 with h | h
    · exact Or.inl ⟨hvz, h⟩
    · exact Or.inr fun t ht => h t ht.1

/-- Theorem E, counted: a closed family at `v` has at most `T - k(v) - k` bases. -/
theorem closed_family_count [Fintype V] {k : ℕ} (hk : BasePrice k) (h : IsKS x) {v : V}
    (F' : Finset (Finset V)) {y : Finset V → V} (hF : IsClosedFamily x v F' y) :
    F'.card + (through x v).card + k ≤ (bases x).card :=
  dropped_together hk h F' hF.base (closed_family h hF)

/-- Corollary E1: bases `B` that miss `v`, each with a ray `p B` whose only neighbour outside `B` is a
neighbour `w B` of `v`, form a closed family. -/
theorem leaves_closed (hx : IsRays x) {v : V} {L : Set (Finset V)} {p w : Finset V → V}
    (hL : ∀ B ∈ L, IsBase x B ∧ v ∉ B ∧ p B ∈ B)
    (hw : ∀ B ∈ L, ⟪x v, x (w B)⟫_ℝ = 0 ∧
      ∀ z, z ≠ p B → ⟪x (p B), x z⟫_ℝ = 0 → z ∈ B ∨ z = w B) :
    IsClosedFamily x v L p := by
  have hvw : ∀ B ∈ L, v ≠ w B := fun B hB e => hx.ne_zero v
    (inner_self_eq_zero.1 (by have := (hw B hB).1; rwa [← e] at this))
  have next : ∀ B ∈ L, ⟪x v, x (p B)⟫_ℝ ≠ 0 := fun B hB h => by
    rcases (hw B hB).2 v (fun e => (hL B hB).2.1 (e ▸ (hL B hB).2.2))
      (by rw [real_inner_comm]; exact h) with h | h
    · exact (hL B hB).2.1 h
    · exact hvw B hB h
  have only : ∀ B ∈ L, ∀ t, IsBase x t → p B ∈ t → t = B := fun B hB t ht hpt => by
    obtain ⟨b, hb, d, hd, hbp, hdp, hbd⟩ := exists_mates ht hpt
    have := (hw B hB).2 b hbp (base_orth ht hpt hb hbp.symm)
    have := (hw B hB).2 d hdp (base_orth ht hpt hd hdp.symm)
    by_cases hbB : b ∈ B
    · exact base_eq hx (hL B hB).1 ht hbp.symm (hL B hB).2.2 hbB hpt hb
    · by_cases hdB : d ∈ B
      · exact base_eq hx (hL B hB).1 ht hdp.symm (hL B hB).2.2 hdB hpt hd
      · exact absurd ((by tauto : b = w B).trans (by tauto : d = w B).symm) hbd
  refine ⟨fun B hB => ⟨(hL B hB).1, (hL B hB).2.1⟩, fun B hB => (hL B hB).2.2,
    fun B hB t ht h => only B hB t ht h ▸ hB, next, ?_, ?_⟩
  · intro B hB B' hB' hne ho
    rcases (hw B hB).2 _ (Ne.symm hne) ho with h | h
    · exact hne (by rw [only B' hB' B (hL B hB).1 h])
    · exact next B' hB' (h ▸ (hw B hB).1)
  · intro B hB z hz ho
    rcases (hw B hB).2 z (fun e => hz (e ▸ (hL B hB).2.2)) ho with h | h
    · exact absurd h hz
    · exact Or.inl (h ▸ (hw B hB).1)

/-- Corollary E1, counted: at most `T - k(v) - k` bases that miss `v` have a ray whose only neighbour
outside the base is a neighbour of `v`. -/
theorem leaves_count [Fintype V] {k : ℕ} (hk : BasePrice k) (h : IsKS x) {v : V}
    (L : Finset (Finset V)) {p w : Finset V → V}
    (hL : ∀ B ∈ L, IsBase x B ∧ v ∉ B ∧ p B ∈ B)
    (hw : ∀ B ∈ L, ⟪x v, x (w B)⟫_ℝ = 0 ∧
      ∀ z, z ≠ p B → ⟪x (p B), x z⟫_ℝ = 0 → z ∈ B ∨ z = w B) :
    L.card + (through x v).card + k ≤ (bases x).card :=
  closed_family_count hk h L (leaves_closed (IsKS.isRays' h) hL hw)

/-! ### 5. A needed base -/

/-- **A needed base**, first part.  If `c` is right everywhere except at the base `B` of a system,
every ray `a` of `B` has a neighbour outside `B` that is 1 in `c` (one `c` for all three rays).  `B`
need not be loose. -/
theorem needed_base_one (h : IsKS x) {B : Finset V} {c : Set V} (hc : ColoursBut x B c) :
    ∀ a ∈ B, ∃ v ∈ c, v ∉ B ∧ ⟪x a, x v⟫_ℝ = 0 := fun _ ha =>
  let ⟨v, hv, hvB, hav⟩ := needed_nb (ks_miss' h) (free_iff.2 hc.noRightAngle)
    (fun t ht hne => hc.base t ht hne) ha
  ⟨v, hv, hvB, hav.2⟩

/-- **A needed base**, first part as in the text: every ray of a needed base has a neighbour outside
the base that the other bases do not force to 0. -/
theorem needed_base (h : IsKS x) {B : Finset V} (hB : ∃ c, ColoursBut x B c) :
    ∀ a ∈ B, ∃ v, v ∉ B ∧ ⟪x a, x v⟫_ℝ = 0 ∧ ¬Forces x {t | IsBase x t ∧ t ≠ B} v := by
  obtain ⟨c, hc⟩ := hB
  intro a ha
  obtain ⟨v, hv, hvB, hav⟩ := needed_base_one h hc a ha
  refine ⟨v, hvB, hav, fun hf => ?_⟩
  obtain ⟨t, ht, hm⟩ := hf c hc.noRightAngle hv
  obtain ⟨u, hu, huc⟩ := hc.base t ht.1 ht.2
  exact hm u hu huc

/-- Second part, for any ray `a`: if the right angle of `a` and `v` is needed (some assignment is
wrong only there), the bases that miss `a` do not force `v` to 0. -/
theorem needed_angle {c : Set V} {a v : V} (hc : WrongOnlyAt x c a v) :
    ¬Forces x (basesOff x a) v := by
  intro hf
  obtain ⟨t, ht, hm⟩ := hf (c \ {a}) (fun u hu w hw hne ho => by
    rcases hc.other u hu.1 w hw.1 hne ho with e | e
    · exact hu.2 e.1
    · exact hw.2 e.2) ⟨hc.right, fun e => hc.ne (Set.mem_singleton_iff.1 e).symm⟩
  obtain ⟨u, hu, huc⟩ := hc.base t ht.1
  exact hm u hu ⟨huc, fun e => ht.2 (Set.mem_singleton_iff.1 e ▸ hu)⟩

/-- Second part, for a ray `a` that lies in the base `B` only. -/
theorem needed_angle_private {B : Finset V} {c : Set V} {a v : V}
    (hB : ∀ t, IsBase x t → a ∈ t → t = B) (hc : WrongOnlyAt x c a v) :
    ¬Forces x {t | IsBase x t ∧ t ≠ B} v := fun hf =>
  needed_angle hc fun c' h1 h2 => by
    obtain ⟨t, ht, hm⟩ := hf (c' \ {a}) (h1.mono Set.sdiff_subset)
      ⟨h2, fun e => hc.ne (Set.mem_singleton_iff.1 e).symm⟩
    refine ⟨t, ⟨ht.1, fun ha => ht.2 (hB t ht.1 ha)⟩, fun u hu huc => hm u hu ⟨huc, fun e => ?_⟩⟩
    exact ht.2 (hB t ht.1 (Set.mem_singleton_iff.1 e ▸ hu))

/-- **A needed base**, second part as in the text: `B` a loose base, all right angles between its rays
and rays outside needed.  Then the other bases force no neighbour of `B` to 0. -/
theorem needed_loose_base {B : Finset V} (hB : IsLooseBase x B)
    (hn : ∀ a ∈ B, ∀ v, v ∉ B → ⟪x a, x v⟫_ℝ = 0 → ∃ c, WrongOnlyAt x c a v) :
    ∀ a ∈ B, ∀ v, v ∉ B → ⟪x a, x v⟫_ℝ = 0 → ¬Forces x {t | IsBase x t ∧ t ≠ B} v := by
  intro a ha v hv ho
  obtain ⟨c, hc⟩ := hn a ha v hv ho
  exact needed_angle_private (fun t ht hat => hB.2 t ht a hat ha) hc

end Cutting
