import PrescribedCuts.Deleted
import PrescribedCuts.Failures

/-! Section 5: equality at an extra pair. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches WindingNumber TypeCosts
set_option linter.unusedSectionVars false

namespace PrescribedCuts

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {X h u w y v : V}

/-- **"Equivalently count `r − 1` at its mates and `r` at other neighbours."** -/
theorem beside_sum (hx : IsRays x) (hT : Bases x T) (v : V) :
    beside x T v = ∑ u with Orth x v u, (through T u - if MateIn T v u then 1 else 0) := by
  have e1 : {t ∈ T | v ∉ t ∧ ∃ u ∈ t, Orth x v u} = (Finset.univ.filter fun u => Orth x v u).biUnion fun u => {t ∈ T | v ∉ t ∧ u ∈ t} := by
    ext t; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2, u, h3, h4⟩ => ⟨u, h4, h1, h2, h3⟩, fun ⟨u, h4, h1, h2, h3⟩ => ⟨h1, h2, u, h3, h4⟩⟩
  unfold beside
  rw [e1, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u hu => ?_
    have ou := (Finset.mem_filter.1 hu).2
    have ne : u ≠ v := (orth_ne hx ou).symm
    have sp : ({t ∈ T | v ∉ t ∧ u ∈ t}).card + ({t ∈ T | v ∈ t ∧ u ∈ t}).card = through T u := by
      unfold through
      rw [← Finset.card_filter_add_card_filter_not (s := {t ∈ T | u ∈ t}) (fun t => v ∉ t)]
      congr 2 <;> ext t <;> simp only [Finset.mem_filter] <;> tauto
    have one : ({t ∈ T | v ∈ t ∧ u ∈ t}).card = if MateIn T v u then 1 else 0 := by
      split_ifs with m
      · obtain ⟨-, t, ht, h1, h2⟩ := m
        refine Finset.card_eq_one.2 ⟨t, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨ht, h1, h2⟩, fun s hs => ?_⟩⟩
        obtain ⟨hs, k1, k2⟩ := Finset.mem_filter.1 hs
        exact base_ext hx (hT s hs) (hT t ht) ne k2 k1 h2 h1
      · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t ht k => m ⟨ne, t, ht, k⟩)
    omega
  · intro u hu w hw n
    refine Finset.disjoint_left.2 fun t h1 h2 => ?_
    obtain ⟨ht, nv, h1⟩ := Finset.mem_filter.1 h1
    exact nv (third_mem hx (hT t ht) h1 (Finset.mem_filter.1 h2).2.2 n (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hw).2)

/-- **`t = T − r(X) − k(X)`.** -/
theorem untouched_count (hT : Bases x T) (X : V) : (untouched x T (x X)).card + (through T X + beside x T X) = T.card := by
  have e : T.filter (fun t => ¬∀ u ∈ t, ⟪x X, x u⟫_ℝ ≠ 0) = {t ∈ T | X ∈ t} ∪ {t ∈ T | X ∉ t ∧ ∃ u ∈ t, Orth x X u} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨ht, k⟩
      push Not at k
      by_cases c : X ∈ t
      · exact Or.inl ⟨ht, c⟩
      · exact Or.inr ⟨ht, c, k⟩
    · rintro (⟨ht, c⟩ | ⟨ht, c, u, hu, o⟩)
      · obtain ⟨w, hw, n⟩ := Finset.exists_mem_ne (by rw [(hT t ht).2]; norm_num) X
        exact ⟨ht, fun k => k w hw (base_orth (hT t ht) c hw n.symm)⟩
      · exact ⟨ht, fun k => k u hu o⟩
  unfold untouched through beside
  rw [← Finset.card_filter_add_card_filter_not (s := T) fun t => ∀ u ∈ t, ⟪x X, x u⟫_ℝ ≠ 0, e, Finset.card_union_of_disjoint]
  · congr!
  · exact Finset.disjoint_left.2 fun t h1 h2 => absurd (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2.1

/-- In a list with all bases, "no common basis" means: no ray is perpendicular to both. -/
theorem no_common (hT : ∀ t, (orthGraph x).IsNClique 3 t → t ∈ T) (hx : IsRays x) (o : Orth x X h) (hn : ∀ t ∈ T, ¬(X ∈ t ∧ h ∈ t)) (u : V) :
    ¬(Orth x X u ∧ Orth x h u) := by
  rintro ⟨h1, h2⟩
  exact hn {X, h, u} (hT _ (SimpleGraph.is3Clique_iff.2 ⟨X, h, u, ⟨orth_ne hx o, o⟩, ⟨orth_ne hx h1, h1⟩, ⟨orth_ne hx h2, h2⟩, rfl⟩)) (by simp)

section
variable (hx : IsRays x) (hT : Bases x T) (o : Orth x X h) (hn : ∀ u, ¬(Orth x X u ∧ Orth x h u))
include hx hT o hn

/-- **`k(h) − r(X)` untouched bases contain a neighbour of `h`**: no occurrence is lost to a basis that touches a neighbour of `X`. -/
theorem meeting_count : meeting x T (x X) h + through T X = beside x T h := by
  have e : {t ∈ T | h ∉ t ∧ ∃ u ∈ t, Orth x h u} = {t ∈ untouched x T (x X) | ∃ u ∈ t, Orth x h u} ∪ {t ∈ T | X ∈ t} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_union, mem_untouched]
    constructor
    · rintro ⟨ht, nh, u, hu, ou⟩
      by_cases c : X ∈ t
      · exact Or.inr ⟨ht, c⟩
      refine Or.inl ⟨⟨ht, fun w hw ow => ?_⟩, u, hu, ou⟩
      have n : u ≠ w := by rintro rfl; exact hn u ⟨ow, ou⟩
      have nw : w ≠ h := by rintro rfl; exact nh hw
      exact c (common_unique hx nw (osymm ow) (osymm o) (base_orth (hT t ht) hw hu n.symm) ou ▸ hu)
    · rintro (⟨⟨ht, k⟩, u, hu, ou⟩ | ⟨ht, c⟩)
      · exact ⟨ht, fun hh => k h hh o, u, hu, ou⟩
      · refine ⟨ht, fun hh => ?_, X, c, osymm o⟩
        obtain ⟨y, z, h1, h2, h3, rfl⟩ := tri_mem (hT t ht) c
        simp only [Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with rfl | rfl | rfl
        · exact orth_ne hx o rfl
        · exact hn z ⟨h2.2, h3.2⟩
        · exact hn y ⟨h1.2, osymm h3.2⟩
  unfold beside meeting through
  rw [e, Finset.card_union_of_disjoint]
  refine Finset.disjoint_left.2 fun t h1 h2 => ?_
  obtain ⟨h1, -⟩ := Finset.mem_filter.1 h1
  obtain ⟨ht, c⟩ := Finset.mem_filter.1 h2
  exact (active_of_untouched hx hT h1 c).2 1 (one_smul ℝ _).symm

variable (hB : Blocks x T (x X))
include hB

/-- **The inequality**: `k(X) + k(h) ≤ T − 4` for every perpendicular pair without a common perpendicular ray, if `X` cannot be zero. -/
theorem pair_le : beside x T X + beside x T h + 4 ≤ T.card := by
  have hp := hx.ne_zero X
  obtain ⟨a, b, A⟩ := exists_axes hp
  have := unpaired_le hx hT hp (blocked_empty.2 hB) (fun u hu => absurd hu (Set.notMem_empty u)) A (h := h) o (fun h' hh' o' => absurd ⟨hh', o'⟩ (hn h')) fun i => by
    unfold mark; refine ite_eq_right ?_; rintro ⟨u, -, -, ⟨k, -⟩ | ⟨k, -⟩⟩ <;> exact k
  unfold budgetK at this
  rw [marks_empty] at this
  have h1 := untouched_count hT X
  have h2 := meeting_count hx hT o hn
  omega

/-- **Section 5.**  `X ⊥ h`, no ray is perpendicular to both, `X` cannot be zero, and `k(X) + k(h) = T − 4`.  Exactly four bases `B 0, …, B 3` contain no neighbour of `X` and none of `h`; each of
them can be omitted alone, with a colouring `c i` in which `X` and `h` are zero; every ray that differs from `X`, `h` and is perpendicular to neither is 1 in exactly one of the four. -/
theorem equal_pair (hk : beside x T X + beside x T h + 4 = T.card) : ∃ (c : ZMod 4 → Set V) (B : ZMod 4 → Finset V), Function.Injective B ∧
    (∀ t, (∃ i, B i = t) ↔ t ∈ T ∧ ∀ u ∈ t, ¬Orth x X u ∧ ¬Orth x h u) ∧
    (∀ i, Colours (orthGraph x) (T.erase (B i)) (c i) ∧ X ∉ c i ∧ h ∉ c i) ∧
    ∀ y, y ≠ X → y ≠ h → ¬Orth x X y → ¬Orth x h y → (ones c y).card = 1 := by
  have hp := hx.ne_zero X
  have h1 := untouched_count hT X
  have h2 := meeting_count hx hT o hn
  obtain ⟨c, B, F⟩ := four_failures_hor hx hT hp hB (h := h) o (fun h' hh' o' => absurd ⟨hh', o'⟩ (hn h')) (by omega)
  refine ⟨c, B, F.different, fun t => (F.range t).trans ?_, fun i => ⟨⟨fun u hu w hw a => F.free i u hu w hw a.1 a.2, fun t ht => ?_⟩, fun k => F.off i X k 1 (one_smul ℝ _).symm,
    F.never h rfl i⟩, fun y n1 n2 n3 n4 => F.once y ⟨n3, fun r e => ?_⟩ fun k => n4 k.2⟩
  · constructor
    · rintro ⟨ht, k⟩
      exact ⟨(mem_untouched.1 ht).1, fun u hu => ⟨(mem_untouched.1 ht).2 u hu, fun ou => k u hu ⟨active_of_untouched hx hT ht hu, ou⟩⟩⟩
    · rintro ⟨ht, k⟩
      exact ⟨mem_untouched.2 ⟨ht, fun u hu => (k u hu).1⟩, fun u hu ku => (k u hu).2 ku.2⟩
  · obtain ⟨n, ht⟩ := Finset.mem_erase.1 ht
    by_contra! k
    exact n ((F.miss i t ht).1 k)
  · exact hx.not_parallel X y n1.symm r e

/-- **"If deleting any two of these four requirements forces `y` to one, then `y` must be a neighbour of `X` or `h`, and cannot be either."** -/
theorem equal_pair_forced (hk : beside x T X + beside x T h + 4 = T.card) {t₁ t₂ : Finset V} (h1 : t₁ ∈ T) (k1 : ∀ u ∈ t₁, ¬Orth x X u ∧ ¬Orth x h u)
    (h2 : t₂ ∈ T) (k2 : ∀ u ∈ t₂, ¬Orth x X u ∧ ¬Orth x h u) (n : t₁ ≠ t₂)
    (hf : ∀ c, Colours (orthGraph x) (T \ {t₁, t₂}) c → X ∉ c → h ∉ c → y ∈ c) : (Orth x X y ∨ Orth x h y) ∧ y ≠ X ∧ y ≠ h := by
  obtain ⟨c, B, -, R, C, U⟩ := equal_pair hx hT o hn hB hk
  obtain ⟨i, rfl⟩ := (R t₁).2 ⟨h1, k1⟩
  obtain ⟨j, rfl⟩ := (R t₂).2 ⟨h2, k2⟩
  have mono : ∀ m, m = i ∨ m = j → y ∈ c m := fun m hm => hf _ ⟨(C m).1.indep, fun t ht => (C m).1.meets t (by
    obtain ⟨ht, k⟩ := Finset.mem_sdiff.1 ht
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at k
    exact Finset.mem_erase.2 ⟨by rcases hm with rfl | rfl; exacts [k.1, k.2], ht⟩)⟩ (C m).2.1 (C m).2.2
  have nX : y ≠ X := by rintro rfl; exact (C i).2.1 (mono i (Or.inl rfl))
  have nh : y ≠ h := by rintro rfl; exact (C i).2.2 (mono i (Or.inl rfl))
  refine ⟨?_, nX, nh⟩
  by_contra! q
  refine n (congrArg B (Finset.card_le_one.1 (U y nX nh q.1 q.2).le i ?_ j ?_))
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, mono i (Or.inl rfl)⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, mono j (Or.inr rfl)⟩

end

/-- The two definitions of "different rays" agree. -/
theorem rays_of (h : Cutting.IsRays x) : IsRays x := ⟨h.ne_zero, h.not_parallel⟩

/-- **"Two of the four bases cannot be private cubic predecessors of such a ray in the sense of 056bh"**: if the two bases are marked from `y` (two sources, or a direct and an indirect one), `y` is a
neighbour of `X` or `h` and is neither of them. -/
theorem equal_pair_sources (hl : SeparatedTargets.Listed x T) (o : Orth x X h) (hn : ∀ u, ¬(Orth x X u ∧ Orth x h u)) (hk : beside x T X + beside x T h + 4 = T.card)
    {t₁ t₂ : Finset V} (h1 : t₁ ∈ T) (k1 : ∀ u ∈ t₁, ¬Orth x X u ∧ ¬Orth x h u) (h2 : t₂ ∈ T) (k2 : ∀ u ∈ t₂, ¬Orth x X u ∧ ¬Orth x h u) (n : t₁ ≠ t₂)
    (hP : CubicArrows.Discharged (orthGraph x) T {y} {t₁, t₂}) : (Orth x X y ∨ Orth x h y) ∧ y ≠ X ∧ y ≠ h := by
  refine equal_pair_forced (rays_of hl.rays) hl.base o hn (fun c c1 _ => ?_) hk h1 k1 h2 k2 n fun c hc _ _ => ?_
  · by_contra! k
    exact hl.none c ⟨fun u hu w hw a => c1 u hu w hw a.1 a.2, k⟩
  · obtain ⟨z, rfl, hz⟩ := hP.one_of hl.none hc
    exact hz

end PrescribedCuts
