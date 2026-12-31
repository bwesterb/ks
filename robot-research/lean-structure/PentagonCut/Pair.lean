import PentagonCut.Octants
import PentagonCut.Twelve
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# From twelve bases to a forced pair on ten bases (055c)

* `connected_of_forcedPair`: the reduction of section 1, for any number of rays;
* `forcedPair_of_count`: what section 1 proves about a counterexample to the forced-pair theorem;
* `near_eq`: formula (1);  `conflict_mass`: inequality (6), for any random strengths.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace PentagonCut

variable {V : Type} {x : V → E} {F : Finset (Finset V)}

/-! ### Restriction to a set of rays -/

section restrict
variable {U : Set V} {L : Finset (Finset {v // v ∈ U})}

theorem ColoursList.down {s : Set V} (h : ColoursList x (up L) s) : ColoursList (fun v : {v // v ∈ U} => x v.1) L {a | a.1 ∈ s} := by
  refine ⟨fun a ha b hb hne => h.1 a.1 ha b.1 hb fun e => hne (Subtype.ext e), fun t ht => ?_⟩
  obtain ⟨a, ha, has⟩ := h.2 _ (mem_up.2 ⟨t, ht, rfl⟩)
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
  exact ⟨b, hb, has⟩

theorem ColoursList.lift {s : Set {v // v ∈ U}} (h : ColoursList (fun v : {v // v ∈ U} => x v.1) L s) : ColoursList x (up L) (Subtype.val '' s) := by
  refine ⟨?_, fun t ht => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    exact h.1 a ha b hb fun e => hne (by rw [e])
  · obtain ⟨r, hr, rfl⟩ := mem_up.1 ht
    obtain ⟨a, ha, has⟩ := h.2 r hr
    exact ⟨a.1, mem_map_sub.2 ha, a, has, rfl⟩

theorem ForcedAt.down {a : {v // v ∈ U}} (h : ForcedAt x (up L) a.1) : ForcedAt (fun v : {v // v ∈ U} => x v.1) L a := fun s hs => by
  obtain ⟨b, hb, e⟩ := h _ hs.lift
  rwa [show b = a from Subtype.ext e] at hb

theorem isRays_sub (hx : IsRays x) : IsRays (fun v : {v // v ∈ U} => x v.1) :=
  ⟨fun v => hx.ne_zero v.1, fun a b h => hx.not_parallel a.1 b.1 fun e => h (Subtype.ext e)⟩

/-- The bases of the restricted family. -/
theorem up_bases [Fintype V] [Fintype {v // v ∈ U}] (hF : ∀ t, t ∈ F ↔ IsBase x t ∧ ∀ a ∈ t, a ∈ U) :
    up (bases fun v : {v // v ∈ U} => x v.1) = F := by
  classical
  have k : ∀ s : Finset {v // v ∈ U}, IsBase (fun v : {v // v ∈ U} => x v.1) s ↔ IsBase x (s.map (Function.Embedding.subtype _)) := fun s => by
    rw [← clique_up]
    have : orthGraph (fun v : {v // v ∈ U} => x v.1) = inside x U := by
      ext a b
      exact ⟨fun h => ⟨fun e => h.1 (Subtype.ext e), h.2⟩, fun h => ⟨fun e => h.1 (by rw [e]), h.2⟩⟩
    unfold IsBase; rw [this]
  ext t
  rw [mem_up, hF]
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨(k s).1 (mem_bases.1 hs), fun a ha => ?_⟩
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 ha
    exact b.2
  · rintro ⟨h1, h2⟩
    have e : (t.subtype (· ∈ U)).map (Function.Embedding.subtype _) = t := by rw [Finset.subtype_map, Finset.filter_eq_self]; exact h2
    exact ⟨t.subtype _, mem_bases.2 ((k _).2 (by rw [e]; exact h1)), e⟩

end restrict

/-- A forced ray of a colourable list is in a base. -/
theorem ForcedAt.covered {v : V} (h : ForcedAt x F v) (hc : ∃ s, ColoursList x F s) : ∃ t ∈ F, v ∈ t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨s, h1, h2⟩ := hc
  refine (h (s \ {v}) ⟨fun a ha b hb => h1 a ha.1 b hb.1, fun t ht => ?_⟩).2 rfl
  obtain ⟨a, ha, has⟩ := h2 t ht
  exact ⟨a, ha, has, fun e => hcon t ht (e ▸ ha)⟩

/-- **055c, section 1, the reduction, for any number of rays**: a separating pentagon at twelve bases gives a forced pair with `|cos| ≤ 1/3` on ten
bases and at least four rays fewer. -/
theorem TwelveCut.pair [Fintype V] {c : Fin 5 → V} {A B : Set V} {i : Fin 5} {t₁ t₂ : Finset V} (hx : IsRays x) (h : TwelveCut x c A B i t₁ t₂)
    {N : ℕ} (hV : Fintype.card V ≤ N + 4) : ¬ForcedPair N := by
  classical
  intro hP
  let U : Set V := {v | ∃ t ∈ side x c B, v ∈ t}
  have : Fintype {v // v ∈ U} := Fintype.ofFinite _
  have e : up (Cutting.bases fun v : {v // v ∈ U} => x v.1) = side x c B := by
    refine up_bases fun t => ⟨fun ht => ⟨side_base t ht, fun a ha => ⟨t, ht, ha⟩⟩, fun ⟨h1, h2⟩ => mem_side.2 ⟨h1, fun a ha => ?_⟩⟩
    obtain ⟨s, hs, has⟩ := h2 a ha
    exact (mem_side.1 hs).2 a has
  have col : ∃ s, ColoursList x (side x c B) s := by obtain ⟨s, h1, h2, -⟩ := h.colours; exact ⟨s, h1, h2⟩
  have f1 : ForcedAt x (side x c B) (c i) := fun s hs => (h.forced s hs.1 hs.2).1
  have f2 : ForcedAt x (side x c B) (c (i + 2)) := fun s hs => (h.forced s hs.1 hs.2).2
  have u1 : c i ∈ U := f1.covered col
  have u2 : c (i + 2) ∈ U := f2.covered col
  have card : Fintype.card {v // v ∈ U} ≤ N := by
    have h1 : U ⊆ Aᶜ := by
      rintro v ⟨t, ht, hvt⟩ hvA
      rcases (mem_side.1 ht).2 v hvt with h' | ⟨j, h'⟩
      · exact (h.cut.off_left v hvA).1 h'
      · exact (h.cut.off_left v hvA).2 j h'
    have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
    have h3 := Set.ncard_add_ncard_compl A
    have h4 : 4 ≤ A.ncard := by rcases h.size with h' | h' <;> omega
    rw [Nat.card_eq_fintype_card] at h3
    have h5 : Fintype.card {v // v ∈ U} = U.ncard := by rw [← Nat.card_eq_fintype_card]; rfl
    omega
  have := hP {v // v ∈ U} (fun v => x v.1) ⟨c i, u1⟩ ⟨c (i + 2), u2⟩ (isRays_sub hx) card (by rw [← card_up, e]; exact h.ten)
    (by obtain ⟨s, hs⟩ := col; rw [← e] at hs; exact ⟨_, hs.down⟩) (fun e' => ?_) (ForcedAt.down (by rw [e]; exact f1)) (ForcedAt.down (by rw [e]; exact f2))
  · exact absurd h.angle (not_le.2 this)
  · -- the two vertices are different
    have e' : c i = c (i + 2) := congrArg Subtype.val e'
    have w := h.angle
    rw [← e'] at w
    have k : TwoTerminals.absCos (x (c i)) (x (c i)) ^ 2 = 1 := by rw [absCos_sq, cosSq_self (hx.ne_zero _)]
    have := absCos_nonneg (x (c i)) (x (c i))
    nlinarith

/-- **055c, Theorem**, from the forced-pair theorem on `N` rays: exactly twelve bases and at most `N + 4` rays; then deleting a pentagon leaves a
connected graph. -/
theorem connected_of_forcedPair [Fintype V] {c : Fin 5 → V} (h6 : SixBases) (hS : SixSingleton) (h3 : ThreeTriangles) (hT : TwelveSearch) {N : ℕ}
    (hP : ForcedPair N) (hK : RayCritical x) (hc : IsPentagon x c) (h12 : (bases x).card = 12) (hV : Fintype.card V ≤ N + 4) : (rest x c).Connected := by
  by_contra hcon
  obtain ⟨A, B, i, t₁, t₂, h⟩ := twelve h6 hS h3 hT hK hc h12 hcon
  exact h.pair hK.rays hV hP

/-! ### What section 1 says about a counterexample -/

/-- A neighbour of a forced ray is in at most `|F| - 9` bases. -/
theorem forced_neighbour (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) {a v : V} (ha : ForcedAt x F a) (h : ⟪x a, x v⟫_ℝ = 0) : mult F v + 9 ≤ F.card := by
  classical
  have hc := card_avoid F v
  have h2 := mult_le F v
  by_contra hcon
  obtain ⟨s, s1, s2, s3⟩ := one_can hx (F := {t ∈ F | v ∉ t}) (fun t ht => hF t (Finset.mem_filter.1 ht).1) (by omega) (hx.ne_zero v)
  have n1 : NoRightAngle x ({v} ∪ s) := noRight_union (noRight_single v) s1 (by rintro _ rfl; exact s3)
  have hv := ha _ ⟨n1, fun t ht => by
    by_cases h : v ∈ t
    · exact ⟨v, h, Or.inl rfl⟩
    · obtain ⟨a, ha, has⟩ := s2 t (Finset.mem_filter.2 ⟨ht, h⟩); exact ⟨a, ha, Or.inr has⟩⟩
  refine n1 a hv v (Or.inl rfl) (fun e => ?_) h
  rw [e, inner_self_eq_zero] at h
  exact hx.ne_zero v h

/-- **055c, section 1**: the forced-pair theorem on at most 26 rays follows from `PairCount` and 037b (a forced one needs 23 rays). -/
theorem forcedPair_of_count (h23 : TypeCosts.ForcedOneNeeds 23) (hC : PairCount) : ForcedPair 26 := by
  classical
  intro V _ x a b hx hV h10 hcol hab fa fb
  by_contra hlow
  let U : Set V := {v | ∃ t ∈ bases x, v ∈ t}
  have : Fintype {v // v ∈ U} := Fintype.ofFinite _
  let y : {v // v ∈ U} → E := fun v => x v.1
  have e : up (bases y) = bases x := up_bases fun t => ⟨fun ht => ⟨mem_bases.1 ht, fun a ha => ⟨t, ht, ha⟩⟩, fun h => mem_bases.2 h.1⟩
  have hy : IsRays y := isRays_sub hx
  have ty : (bases y).card = 10 := by rw [← card_up, e]; exact h10
  have ca := fa.covered hcol
  have cb := fb.covered hcol
  have ga : ForcedAt y (bases y) ⟨a, ca⟩ := ForcedAt.down (by rw [e]; exact fa)
  have gb : ForcedAt y (bases y) ⟨b, cb⟩ := ForcedAt.down (by rw [e]; exact fb)
  have nab : (⟨a, ca⟩ : {v // v ∈ U}) ≠ ⟨b, cb⟩ := fun h => hab (congrArg Subtype.val h)
  have by' : ∀ t ∈ bases y, IsBase y t := fun t ht => mem_bases.1 ht
  have cov : ∀ v, 1 ≤ mult (bases y) v := fun v => by
    rw [← mult_up, e]
    obtain ⟨t, ht, hv⟩ := v.2
    exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hv⟩⟩
  have hroom := room hy by' nab ga gb
  rw [ty] at hroom
  have ex : PairExample y ⟨a, ca⟩ ⟨b, cb⟩ :=
    { rays := hy, ten := ty, ne := nab, first := ga, second := gb, low := not_lt.1 hlow, covered := cov
      colours := by obtain ⟨s, hs⟩ := hcol; rw [← e] at hs; exact ⟨_, hs.down⟩
      priv := fun v hv => by
        have h1 := cov v
        have h2 : mult (bases y) v + 9 ≤ 10 := by
          rw [← ty]; exact hv.elim (forced_neighbour hy by' ga) (forced_neighbour hy by' gb)
        omega
      room := fun v => by have := (hroom v).1; omega
      room' := fun v hv => by have := (hroom v).2 hv; omega }
  have low := h23 _ y (bases y) ⟨a, ca⟩ hy (fun t => mem_bases) fun s hs => ga s ⟨fun p hp q hq hne h => hs.indep p hp q hq ⟨hne, h⟩, hs.meets⟩
  have := hC _ y _ _ ex low
  have : Fintype.card {v // v ∈ U} ≤ Fintype.card V := Fintype.card_subtype_le _
  omega

/-! ### Formula (1) -/

open Classical in
/-- **055c, formula (1)**: `k(v)` is the sum over the rays `u` at a right angle to `v` of the number of bases of `u`, less one for a mate. -/
theorem near_eq [Fintype V] (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (v : V) :
    near x F v = ∑ u with u ≠ v ∧ ⟪x v, x u⟫_ℝ = 0, (mult F u - if ∃ t ∈ F, v ∈ t ∧ u ∈ t then 1 else 0) := by
  have e : ({t ∈ F | v ∉ t ∧ ∃ a ∈ t, ⟪x v, x a⟫_ℝ = 0} : Finset _) =
      (Finset.univ.filter fun u => u ≠ v ∧ ⟪x v, x u⟫_ℝ = 0).biUnion fun u => {t ∈ F | u ∈ t ∧ v ∉ t} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, a, h3, h4⟩; exact ⟨a, ⟨fun e => h2 (e ▸ h3), h4⟩, h1, h3, h2⟩
    · rintro ⟨a, ⟨-, h4⟩, h1, h3, h2⟩; exact ⟨h1, h2, a, h3, h4⟩
  unfold near
  rw [e, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u hu => ?_
    have hu := (Finset.mem_filter.1 hu).2
    have h1 := Finset.card_filter_add_card_filter_not (s := {t ∈ F | u ∈ t}) (fun t => v ∈ t)
    rw [Finset.filter_filter, Finset.filter_filter] at h1
    have h2 : {t ∈ F | u ∈ t ∧ v ∈ t}.card = if ∃ t ∈ F, v ∈ t ∧ u ∈ t then 1 else 0 := by
      split_ifs with h
      · obtain ⟨t, ht, hv, hut⟩ := h
        refine Finset.card_eq_one.2 ⟨t, ?_⟩
        ext s
        simp only [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨hs, h3, h4⟩ => ?_, by rintro rfl; exact ⟨ht, hut, hv⟩⟩
        by_contra hne
        exact hu.1 (SevenApart.triangle_share (SevenApart.noSquare hx) (hF s hs) (hF t ht) hne h3 h4 hut hv)
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun t ht h' => h ⟨t, ht, h'.2, h'.1⟩
    unfold mult; omega
  · intro u hu w hw huw
    rw [Function.onFun, Finset.disjoint_left]
    intro t h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact no_second hx (hF t h1.1) h1.2.2 h1.2.1 h2.2.1 huw (Finset.mem_filter.1 hu).2.2 (Finset.mem_filter.1 hw).2.2

/-! ### Inequality (6) -/

section conflict
open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω]

/-- With the strengths `S`, the ray `v` wins a base of `F`. -/
def Wins (F : Finset (Finset V)) (S : V → ℝ) (v : V) : Prop := ∃ t ∈ F, v ∈ t ∧ ∀ u ∈ t, u ≠ v → S u < S v

/-- `u` is a *blocker* of `v`: at a right angle to it, and either in no common base, or both rays are in at least two bases. -/
def Blocker (x : V → E) (F : Finset (Finset V)) (v u : V) : Prop :=
  u ≠ v ∧ ⟪x v, x u⟫_ℝ = 0 ∧ ((¬∃ t ∈ F, v ∈ t ∧ u ∈ t) ∨ 2 ≤ mult F v ∧ 2 ≤ mult F u)

/-- If no winner loses a comparison with a blocker, the winners give a colouring; so every forced ray wins. -/
theorem forced_wins (hF : ∀ t ∈ F, IsBase x t) {S : V → ℝ} (tie : ∀ t ∈ F, ∀ a ∈ t, ∀ b ∈ t, a ≠ b → S a ≠ S b) {lose : V → V → Prop}
    (hl : ∀ v u, Blocker x F v u → lose v u ∨ lose u v) (none : ∀ v, Wins F S v → ∀ u, Blocker x F v u → ¬lose v u) {a : V} (ha : ForcedAt x F a) :
    Wins F S a := by
  classical
  let s : Set V := {v | Wins F S v ∧ (2 ≤ mult F v ∨ ∀ t ∈ F, v ∈ t → ∀ u ∈ t, 2 ≤ mult F u → ¬Wins F S u)}
  have symm : ∀ v u, Blocker x F v u → Blocker x F u v := fun v u ⟨h1, h2, h3⟩ => ⟨h1.symm, by rwa [real_inner_comm],
    h3.imp (fun h ⟨t, ht, p, q⟩ => h ⟨t, ht, q, p⟩) fun h => ⟨h.2, h.1⟩⟩
  have noB : ∀ v ∈ s, ∀ u ∈ s, ¬Blocker x F v u := fun v hv u hu h => (hl v u h).elim (none v hv.1 u h) (none u hu.1 v (symm v u h))
  have only : ∀ v, ¬2 ≤ mult F v → ∀ t ∈ F, ∀ t' ∈ F, v ∈ t → v ∈ t' → t = t' := fun v h t ht t' ht' h1 h2 => by
    unfold mult at h
    exact Finset.card_le_one.1 (Nat.le_of_lt_succ (not_le.1 h)) t (Finset.mem_filter.2 ⟨ht, h1⟩) t' (Finset.mem_filter.2 ⟨ht', h2⟩)
  refine (ha s ⟨fun v hv u hu hne h => ?_, fun t ht => ?_⟩).1
  · by_cases hc : ∃ t ∈ F, v ∈ t ∧ u ∈ t
    · obtain ⟨t, ht, h1, h2⟩ := hc
      by_cases rv : 2 ≤ mult F v
      · by_cases ru : 2 ≤ mult F u
        · exact noB v hv u hu ⟨hne.symm, h, Or.inr ⟨rv, ru⟩⟩
        · exact hu.2.resolve_left ru t ht h2 v h1 rv hv.1
      · by_cases ru : 2 ≤ mult F u
        · exact hv.2.resolve_left rv t ht h1 u h2 ru hu.1
        · obtain ⟨⟨t₁, k1, k2, k3⟩, -⟩ := hv
          obtain ⟨⟨t₂, l1, l2, l3⟩, -⟩ := hu
          rw [only v rv t₁ k1 t ht k2 h1] at k3
          rw [only u ru t₂ l1 t ht l2 h2] at l3
          exact lt_asymm (k3 u h2 hne.symm) (l3 v h1 hne)
    · exact noB v hv u hu ⟨hne.symm, h, Or.inl hc⟩
  · obtain ⟨m, hm, hmax⟩ := t.exists_max_image S (Finset.card_pos.1 (by rw [(hF t ht).card_eq]; norm_num))
    have wm : Wins F S m := ⟨t, ht, hm, fun u hu hne => lt_of_le_of_ne (hmax u hu) (tie t ht u hu m hm hne)⟩
    by_cases rm : 2 ≤ mult F m
    · exact ⟨m, hm, wm, Or.inl rm⟩
    · by_cases hs : ∃ u ∈ t, 2 ≤ mult F u ∧ Wins F S u
      · obtain ⟨u, hu, h1, h2⟩ := hs; exact ⟨u, hu, h2, Or.inl h1⟩
      · push Not at hs
        exact ⟨m, hm, wm, Or.inr fun t' ht' hm' u hu => by rw [only m rm t' ht' t ht hm' hm] at hu; exact hs u hu⟩

/-- **055c, inequality (6)**, for any random strengths `S` without ties in a base and any rule `lose` that gives every blocker pair a loser (so also with
positive multipliers): the probability that `a` and `b` both win, plus the probabilities that a ray wins and loses to a blocker, is at least 1. -/
theorem conflict_mass [Fintype V] (hF : ∀ t ∈ F, IsBase x t) (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Ω → V → ℝ}
    (tie : ∀ᵐ ω ∂μ, ∀ t ∈ F, ∀ a ∈ t, ∀ b ∈ t, a ≠ b → S ω a ≠ S ω b) {lose : Ω → V → V → Prop}
    (hl : ∀ ω v u, Blocker x F v u → lose ω v u ∨ lose ω u v) {a b : V} (ha : ForcedAt x F a) (hb : ForcedAt x F b) :
    1 ≤ μ {ω | Wins F (S ω) a ∧ Wins F (S ω) b} + ∑ v, μ {ω | Wins F (S ω) v ∧ ∃ u, Blocker x F v u ∧ lose ω v u} := by
  set J := {ω | Wins F (S ω) a ∧ Wins F (S ω) b}
  set P := fun v => {ω | Wins F (S ω) v ∧ ∃ u, Blocker x F v u ∧ lose ω v u}
  have h1 : μ (J ∪ ⋃ v, P v) = 1 := by
    rw [← measure_univ (μ := μ)]
    refine measure_congr (Filter.eventuallyEqSet_univ.2 ?_)
    filter_upwards [tie] with ω h
    by_cases hp : ∃ v, ω ∈ P v
    · exact Or.inr (Set.mem_iUnion.2 hp)
    · push Not at hp
      have none : ∀ v, Wins F (S ω) v → ∀ u, Blocker x F v u → ¬lose ω v u := fun v hv u hu h => hp v ⟨hv, u, hu, h⟩
      exact Or.inl ⟨forced_wins hF h (hl ω) none ha, forced_wins hF h (hl ω) none hb⟩
  rw [← h1]
  exact (measure_union_le _ _).trans (by gcongr; exact measure_iUnion_fintype_le _ _)

end conflict

end PentagonCut
