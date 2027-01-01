import ForcedZeroBound.Main

/-! # Every one of twenty active rays is essential through eleven bases missing the pole (math-model 030k) -/

open scoped InnerProductSpace
open Classical
open TriangleRules (E IsKS orthGraph orthGraph_adj)
open TwoThreefold (bases mul mem_bases base_eq noSquare unc)
open CommonMate (Extra extraDeg)
open BowTies (IsRays)
open NineOff (numB mul_eq)
open ForcedZeroBound

namespace EssentialActive

variable {V : Type} [Fintype V] {x : V → E}

/-! ### Words -/

/-- **The active rays**: outside `X` and its plane. -/
noncomputable def active (x : V → E) (X : V) : Finset V := Finset.univ.filter fun a => a ≠ X ∧ ¬(orthGraph x).Adj X a

/-- **The bases that miss `X`.** -/
noncomputable def away (x : V → E) (X : V) : Finset (Finset V) := (bases (orthGraph x)).filter fun t => X ∉ t

/-- **After the deletion of `D` there is a colouring selecting `X`.** -/
def Selects (x : V → E) (X : V) (D : Finset V) : Prop :=
  ∃ c : Finset V, X ∈ c ∧ Disjoint c D ∧ (∀ a ∈ c, ∀ b ∈ c, ¬(orthGraph x).Adj a b) ∧ ∀ t ∈ bases (orthGraph x), Disjoint t D → ∃ a ∈ t, a ∈ c

/-- The contexts of an active problem: the bases inside `A` and the pairs in `P`. -/
noncomputable def contexts (x : V → E) (A : Finset V) (P : Finset (Finset V)) : Finset (Finset V) := basesIn x A ∪ P

/-- **The setting of section 1**, as in `ForcedZeroBound.Setting` but without a bound on the number of contexts. -/
structure Problem (x : V → E) (p : E) (A : Finset V) (P : Finset (Finset V)) : Prop where
  rays : IsRays x
  pole : p ≠ 0
  active : ∀ a ∈ A, ⟪p, x a⟫_ℝ ≠ 0 ∧ ∀ r : ℝ, x a ≠ r • p
  inside : ∀ q ∈ P, q ⊆ A
  pairs : ∀ q ∈ P, ∃ a b, q = {a, b} ∧ (orthGraph x).Adj a b ∧ ∃ h, Normal x q h ∧ ⟪h, p⟫_ℝ = 0

/-! ### What is assumed -/

/-- **030i**: if at most eleven bases miss a ray of an uncolourable family, at least twenty rays are active. -/
def Twelve : Prop := ∀ {V : Type} [Fintype V] (x : V → E) (X : V), IsKS x → (away x X).card ≤ 11 → 20 ≤ (active x X).card

/-- **091w**: at most nine contexts on at most nineteen active rays can be met. -/
def NineContexts : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (p : E) (A : Finset V) (P : Finset (Finset V)), Problem x p A P → A.card ≤ 19 → (contexts x A P).card ≤ 9 → ∃ c, Choice x A P c

/-- **The run of 030k**, `twenty_delete.py`, with the diagrams of 030g: twenty active rays and eleven contexts.  Ten of the contexts lie inside a part `A'` of eighteen or nineteen
rays; they cannot be met, but can be after every removal of rays of `A'`; if there are eighteen, they are 091.  The eleventh contains all rays outside `A'`.
Then some selection has none of the conflicts of section 2: the pole can be zero.  (The 623 retained cases all closed.) -/
def Twenty : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (p : E) (A A' : Finset V) (P : Finset (Finset V)), Problem x p A P → A.card = 20 → (contexts x A P).card = 11 →
    A' ⊆ A → A'.card = 18 ∨ A'.card = 19 → (contexts x A' (within P A')).card = 10 → (∀ c, ¬Choice x A' (within P A') c) →
    (∀ A'' ⊂ A', ∃ c, Choice x A'' (within P A'') c) → (A'.card = 18 → Is091 x p A' (within P A')) → (∃ t ∈ contexts x A P, A \ A' ⊆ t) → ∃ S, Selection x p A P S

/-- **All that is assumed.** -/
structure Runs : Prop where
  r030i : Twelve
  r091w : NineContexts
  r091g : Eighteen
  r030k : Twenty

/-! ### Section 1 -/

theorem Problem.part {p : E} {A A' : Finset V} {P : Finset (Finset V)} (S : Problem x p A P) (s : A' ⊆ A) : Problem x p A' (within P A') :=
  ⟨S.rays, S.pole, fun a ha => S.active a (s ha), fun _ hq => (Finset.mem_filter.1 hq).2, fun q hq => S.pairs q (Finset.mem_filter.1 hq).1⟩

/-- No pair is a base. -/
theorem Problem.card {p : E} {A : Finset V} {P : Finset (Finset V)} (S : Problem x p A P) : (contexts x A P).card = (basesIn x A).card + P.card := by
  refine Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun t h1 h2 => ?_)
  have h3 := (mem_bases.1 (Finset.mem_filter.1 h1).1).2
  obtain ⟨a, b, e, n, -⟩ := S.pairs t h2
  rw [e, Finset.card_pair n.ne] at h3
  omega

theorem contexts_part (A' : Finset V) {A : Finset V} (P : Finset (Finset V)) (s : A' ⊆ A) : contexts x A' (within P A') = (contexts x A P).filter fun t => t ⊆ A' := by
  ext t
  simp only [contexts, basesIn, within, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    exacts [⟨Or.inl ⟨a, b.trans s⟩, b⟩, ⟨Or.inr a, b⟩]
  · rintro ⟨⟨a, -⟩ | a, b⟩
    exacts [Or.inl ⟨a, b⟩, Or.inr ⟨a, b⟩]

/-- **The reduction**: twenty active rays, at most eleven contexts that cover them.  If the contexts cannot all be met after the deletion of some ray, then the pole can be zero. -/
theorem reduce (R : Runs) {p : E} {A : Finset V} {P : Finset (Finset V)} (S : Problem x p A P) (h20 : A.card = 20) (h11 : (contexts x A P).card ≤ 11)
    (cov : ∀ a ∈ A, ∃ t ∈ contexts x A P, a ∈ t) {a : V} (ha : a ∈ A) (B : ∀ c, ¬Choice x (A.erase a) (within P (A.erase a)) c) : ∃ T, Selection x p A P T := by
  obtain ⟨A', hA', low⟩ := Finset.exists_min_image ((A.erase a).powerset.filter fun A' => ∀ c, ¬Choice x A' (within P A') c) Finset.card
    ⟨A.erase a, Finset.mem_filter.2 ⟨Finset.mem_powerset_self _, B⟩⟩
  obtain ⟨s, B'⟩ := Finset.mem_filter.1 hA'
  rw [Finset.mem_powerset] at s
  have sA : A' ⊆ A := s.trans (Finset.erase_subset _ _)
  have c19 : A'.card ≤ 19 := by have := Finset.card_le_card s; rw [Finset.card_erase_of_mem ha] at this; omega
  have S' := S.part sA
  have ten : 10 ≤ (contexts x A' (within P A')).card := by
    by_contra n
    obtain ⟨c, hc⟩ := R.r091w x p A' _ S' c19 (by omega)
    exact B' c hc
  have spl := Finset.card_filter_add_card_filter_not (s := contexts x A P) fun t => t ⊆ A'
  rw [← contexts_part A' P sA] at spl
  -- the context of the deleted ray
  obtain ⟨t, ht, a_t⟩ := cov a ha
  have out : ∀ b ∈ A, b ∉ A' → ∀ r ∈ contexts x A P, b ∈ r → r ∈ (contexts x A P).filter fun t => ¬t ⊆ A' := fun b _ nb r hr br => Finset.mem_filter.2 ⟨hr, fun k => nb (k br)⟩
  have aA' : a ∉ A' := fun k => (Finset.mem_erase.1 (s k)).1 rfl
  have t1 := out a ha aA' t ht a_t
  have pos := Finset.card_pos.2 ⟨t, t1⟩
  have one : ((contexts x A P).filter fun t => ¬t ⊆ A').card = 1 := by omega
  have all : A \ A' ⊆ t := fun b hb => by
    obtain ⟨b1, b2⟩ := Finset.mem_sdiff.1 hb
    obtain ⟨r, hr, br⟩ := cov b b1
    have := Finset.card_le_one.1 one.le r (out b b1 b2 r hr br) t t1
    exact this ▸ br
  have e10 : (contexts x A' (within P A')).card = 10 := by omega
  have min : ∀ A'' ⊂ A', ∃ c, Choice x A'' (within P A'') c := fun A'' ss => by
    by_contra n
    push Not at n
    have := low A'' (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (ss.1.trans s), n⟩)
    have := Finset.card_lt_card ss
    omega
  have m91 : A'.card ≤ 18 → Is091 x p A' (within P A') := fun k =>
    R.r091g x p A' _ ⟨S'.rays, S'.pole, S'.active, S'.inside, S'.pairs, by rw [← S'.card]; omega⟩ k B'
  have k18 : A'.card = 18 ∨ A'.card = 19 := by
    by_cases k : A'.card ≤ 18
    · obtain ⟨z, -, -, U, r, e, -, -, -, eA, -⟩ := m91 k
      left; rw [eA]; simp
    · right; omega
  exact R.r030k x p A A' P S h20 (by omega) sA k18 e10 B' min (fun k => m91 k.le) ⟨t, ht, all⟩

/-! ### The problem of a family -/

theorem problem (h : IsKS x) (X : V) : Problem x (x X) (active x X) (pairsOf x X) := by
  refine ⟨⟨h.ne_zero, h.not_parallel⟩, h.ne_zero X, fun a ha => ?_, fun q hq a ha => ?_, fun q hq => ?_⟩
  · obtain ⟨-, n, k⟩ := Finset.mem_filter.1 ha
    exact ⟨fun o => k ⟨n.symm, o⟩, fun r => h.not_parallel _ _ n.symm r⟩
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨-, t2, -⟩ := Finset.mem_filter.1 ht
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun e => t2 (e ▸ a1), a2⟩
  · obtain ⟨t, ht, Xt, k, kt, a, rfl⟩ := of_pairsOf h hq
    have c := Finset.card_erase_of_mem kt
    rw [(mem_bases.1 ht).2] at c
    obtain ⟨u, v, uv, e⟩ := Finset.card_eq_two.1 c
    have ut : u ∈ t.erase k := by rw [e]; simp
    have vt : v ∈ t.erase k := by rw [e]; simp
    exact ⟨u, v, e, adj_of ht (Finset.mem_erase.1 ut).2 (Finset.mem_erase.1 vt).2 uv, x k, normal_erase h ht kt, a.symm.2⟩

theorem contexts_le (h : IsKS x) (X : V) : (contexts x (active x X) (pairsOf x X)).card ≤ (away x X).card := by
  rw [(problem h X).card]
  have i : (pairsOf x X).card ≤ (touching x X).card := Finset.card_image_le
  have d : Disjoint (basesIn x (active x X)) (touching x X) := Finset.disjoint_left.2 fun t h1 h2 => by
    obtain ⟨-, -, k, kt, a⟩ := Finset.mem_filter.1 h2
    exact (Finset.mem_filter.1 ((Finset.mem_filter.1 h1).2 kt)).2.2 a
  have u : basesIn x (active x X) ∪ touching x X ⊆ away x X := fun t ht => by
    rcases Finset.mem_union.1 ht with ht | ht
    · obtain ⟨a, b⟩ := Finset.mem_filter.1 ht; exact Finset.mem_filter.2 ⟨a, fun k => (Finset.mem_filter.1 (b k)).2.1 rfl⟩
    · obtain ⟨a, b, -⟩ := Finset.mem_filter.1 ht; exact Finset.mem_filter.2 ⟨a, b⟩
  have c := Finset.card_le_card u
  rw [Finset.card_union_of_disjoint d] at c
  omega

/-- Every base away from `X` gives a context containing its active rays. -/
theorem context_of (h : IsKS x) {X : V} {t : Finset V} (ht : t ∈ bases (orthGraph x)) (Xt : X ∉ t) :
    (t ∈ basesIn x (active x X) ∧ ∀ k ∈ t, ¬(orthGraph x).Adj X k) ∨ ∃ k ∈ t, (orthGraph x).Adj X k ∧ t.erase k ∈ pairsOf x X := by
  by_cases hh : ∃ k ∈ t, (orthGraph x).Adj X k
  · obtain ⟨k, kt, a⟩ := hh
    exact Or.inr ⟨k, kt, a, mem_pairsOf h ht Xt kt a⟩
  · push Not at hh
    exact Or.inl ⟨Finset.mem_filter.2 ⟨ht, fun a ha => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun e => Xt (e ▸ ha), hh a ha⟩⟩, hh⟩

/-- The family without one ray. -/
theorem bases_sub (a : V) (t : Finset {v : V // v ≠ a}) : t ∈ bases (orthGraph fun v : {v : V // v ≠ a} => x v) ↔ t.map (Function.Embedding.subtype _) ∈ bases (orthGraph x) := by
  rw [mem_bases, mem_bases, Finset.card_map]
  refine and_congr_left fun _ => ⟨fun h u hu v hv n => ?_, fun h u hu v hv n => ?_⟩
  · obtain ⟨u', hu', rfl⟩ := Finset.mem_map.1 hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 hv
    have := h u' hu' v' hv' (fun e => n (by rw [e]))
    exact orthGraph_adj.2 ⟨n, (orthGraph_adj.1 this).2⟩
  · have := h u (Finset.mem_map_of_mem _ hu) v (Finset.mem_map_of_mem _ hv) (fun e => n (Subtype.ext e))
    exact orthGraph_adj.2 ⟨n, (orthGraph_adj.1 this).2⟩

/-- **Every active ray is in a context**: otherwise the family without it is uncolourable, with nineteen active rays, against 030i. -/
theorem covered (H : Twelve) (h : IsKS x) {X : V} (h11 : (away x X).card ≤ 11) (h20 : (active x X).card = 20) {a : V} (ha : a ∈ active x X) : ∃ t ∈ bases (orthGraph x), a ∈ t := by
  by_contra none
  push Not at none
  obtain ⟨-, aX, na⟩ := Finset.mem_filter.1 ha
  let W := {v : V // v ≠ a}
  let y : W → E := fun v => x v
  have ks : IsKS y := by
    refine ⟨fun v => h.ne_zero v, fun v w n => h.not_parallel v w fun e => n (Subtype.ext e), fun c hc => ?_⟩
    obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, m⟩ := h.uncolourable {v | ∃ k : v ≠ a, (⟨v, k⟩ : W) ∈ c} (by
      rintro v ⟨v1, v2⟩ w ⟨w1, w2⟩ n
      exact hc _ v2 _ w2 fun e => n (congrArg Subtype.val e))
    have b : ({u, v, w} : Finset V) ∈ bases (orthGraph x) :=
      TwoThreefold.triangle (orthGraph_adj.2 ⟨uv, o1⟩) (orthGraph_adj.2 ⟨uw, o2⟩) (orthGraph_adj.2 ⟨vw, o3⟩)
    have nb := none _ b
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at nb
    refine ⟨⟨u, Ne.symm nb.1⟩, ⟨v, Ne.symm nb.2.1⟩, ⟨w, Ne.symm nb.2.2⟩, fun e => uv (congrArg Subtype.val e), fun e => uw (congrArg Subtype.val e), fun e => vw (congrArg Subtype.val e), o1, o2, o3, ?_, ?_, ?_⟩
    exacts [fun k => m.1 ⟨_, k⟩, fun k => m.2.1 ⟨_, k⟩, fun k => m.2.2 ⟨_, k⟩]
  have aX' : X ≠ a := Ne.symm aX
  have c1 : (away y ⟨X, aX'⟩).card ≤ (away x X).card := by
    refine Finset.card_le_card_of_injOn (fun t => t.map (Function.Embedding.subtype _)) (fun t ht => ?_) fun t _ s _ e => Finset.map_injective _ e
    simp only [away, Finset.coe_filter, Set.mem_setOf_eq] at ht
    obtain ⟨t1, t2⟩ := ht
    refine Finset.mem_filter.2 ⟨(bases_sub a t).1 t1, fun k => t2 ?_⟩
    obtain ⟨X', k1, k2⟩ := Finset.mem_map.1 k
    have : X' = ⟨X, aX'⟩ := Subtype.ext k2
    exact this ▸ k1
  have c2 : (active y ⟨X, aX'⟩).card ≤ ((active x X).erase a).card := by
    refine Finset.card_le_card_of_injOn (fun v => v.1) (fun v hv => ?_) fun v _ w _ e => Subtype.ext e
    simp only [active, Finset.coe_filter, Set.mem_setOf_eq] at hv
    obtain ⟨-, v1, v2⟩ := hv
    exact Finset.mem_erase.2 ⟨v.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun e => v1 (Subtype.ext e), fun k => v2 (orthGraph_adj.2 ⟨Ne.symm v1, (orthGraph_adj.1 k).2⟩)⟩⟩
  rw [Finset.card_erase_of_mem ha] at c2
  have := H y ⟨X, aX'⟩ ks (by omega)
  omega

/-- A choice on the part of the contexts without `a` gives the colouring. -/
theorem selects_of_choice (h : IsKS x) {X a : V} {c : Finset V} (C : Choice x ((active x X).erase a) (within (pairsOf x X) ((active x X).erase a)) c) (aX : a ≠ X) : Selects x X {a} := by
  have act : ∀ b ∈ c, b ≠ a ∧ b ≠ X ∧ ¬(orthGraph x).Adj X b := fun b hb => by
    obtain ⟨b1, b2⟩ := Finset.mem_erase.1 (C.sub hb); exact ⟨b1, (Finset.mem_filter.1 b2).2⟩
  refine ⟨insert X c, Finset.mem_insert_self _ _, Finset.disjoint_singleton_right.2 fun k => ?_, fun u hu v hv e => ?_, fun t ht d => ?_⟩
  · rcases Finset.mem_insert.1 k with k | k
    exacts [aX k, (act a k).1 rfl]
  · rcases Finset.mem_insert.1 hu with hu | hu <;> rcases Finset.mem_insert.1 hv with hv | hv
    · exact e.ne (hu.trans hv.symm)
    · exact (act v hv).2.2 (hu ▸ e)
    · exact (act u hu).2.2 (hv ▸ e.symm)
    · exact C.indep u hu v hv e
  · have na := Finset.disjoint_singleton_right.1 d
    by_cases Xt : X ∈ t
    · exact ⟨X, Xt, Finset.mem_insert_self _ _⟩
    rcases context_of h ht Xt with ⟨t1, -⟩ | ⟨k, kt, xk, hk⟩
    · obtain ⟨t2, t3⟩ := Finset.mem_filter.1 t1
      obtain ⟨b, b1, b2⟩ := C.bases t (Finset.mem_filter.2 ⟨t2, fun b hb => Finset.mem_erase.2 ⟨fun e => na (e ▸ hb), t3 hb⟩⟩)
      exact ⟨b, b1, Finset.mem_insert_of_mem b2⟩
    · obtain ⟨b, b1, b2⟩ := C.pairs _ (Finset.mem_filter.2 ⟨hk, fun b hb => Finset.mem_erase.2 ⟨fun e => na (e ▸ (Finset.mem_erase.1 hb).2), (problem h X).inside _ hk hb⟩⟩)
      exact ⟨b, (Finset.mem_erase.1 b1).2, Finset.mem_insert_of_mem b2⟩

/-- **Larger deletions**: the colouring is restricted. -/
theorem Selects.mono {X : V} {D D' : Finset V} (s : D ⊆ D') (X' : X ∉ D') : Selects x X D → Selects x X D' := by
  rintro ⟨c, h1, -, h3, h4⟩
  refine ⟨c \ D', Finset.mem_sdiff.2 ⟨h1, X'⟩, Finset.sdiff_disjoint, fun a ha b hb => h3 a (Finset.mem_sdiff.1 ha).1 b (Finset.mem_sdiff.1 hb).1, fun t ht d => ?_⟩
  obtain ⟨a, a1, a2⟩ := h4 t ht (d.mono_right s)
  exact ⟨a, a1, Finset.mem_sdiff.2 ⟨a2, Finset.disjoint_left.1 d a1⟩⟩

/-- **The theorem of 030k**: an uncolourable family of any order, a ray `X` of it, at most eleven bases missing `X`, exactly twenty active rays.  After the deletion of any active rays, at
least one, there is a colouring selecting `X`. -/
theorem essential (R : Runs) (h : IsKS x) {X : V} (h11 : (away x X).card ≤ 11) (h20 : (active x X).card = 20) {D : Finset V} (hD : D ⊆ active x X) (ne : D.Nonempty) : Selects x X D := by
  obtain ⟨a, aD⟩ := ne
  have ha := hD aD
  have aX := (Finset.mem_filter.1 ha).2.1
  refine Selects.mono (Finset.singleton_subset_iff.2 aD) (fun k => (Finset.mem_filter.1 (hD k)).2.1 rfl) ?_
  by_contra n
  have cov : ∀ b ∈ active x X, ∃ t ∈ contexts x (active x X) (pairsOf x X), b ∈ t := fun b hb => by
    obtain ⟨t, ht, bt⟩ := covered R.r030i h h11 h20 hb
    obtain ⟨-, bX, nb⟩ := Finset.mem_filter.1 hb
    have Xt : X ∉ t := fun k => nb (adj_of ht k bt bX.symm)
    rcases context_of h ht Xt with ⟨t1, -⟩ | ⟨k, kt, xk, hk⟩
    · exact ⟨t, Finset.mem_union_left _ t1, bt⟩
    · exact ⟨_, Finset.mem_union_right _ hk, Finset.mem_erase.2 ⟨fun e => nb (e ▸ xk), bt⟩⟩
  obtain ⟨T, hT⟩ := reduce R (problem h X) h20 ((contexts_le h X).trans h11) cov ha fun c C => n (selects_of_choice h C aX)
  refine no_ks h (A := active x X) (P := pairsOf x X) (fun b hb => (Finset.mem_filter.1 hb).2) hT (fun t ht Xt k => fun b hb => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun e => Xt (e ▸ hb), k b hb⟩)
    fun t ht Xt k kt a => mem_pairsOf h ht Xt kt a

/-- **A direction that is not in the family is adjoined**: the larger family is uncolourable too. -/
theorem adjoin (h : IsKS x) {p : E} (p0 : p ≠ 0) (np : ∀ v, ∀ r : ℝ, x v ≠ r • p) : IsKS (fun v : Option V => v.elim p x) := by
  refine ⟨fun v => ?_, fun v w n r => ?_, fun c hc => ?_⟩
  · cases v
    exacts [p0, h.ne_zero _]
  · rcases v with _ | v <;> rcases w with _ | w
    · exact absurd rfl n
    · exact np w r
    · intro e
      change p = r • x v at e
      have r0 : r ≠ 0 := by rintro rfl; exact p0 (by rw [e, zero_smul])
      exact np v r⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ r0, one_smul])
    · exact h.not_parallel v w (fun e => n (by rw [e])) r
  · obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, m⟩ := h.uncolourable {v | some v ∈ c} fun v hv w hw n => hc _ hv _ hw fun e => n (Option.some.inj e)
    exact ⟨some u, some v, some w, by simpa using uv, by simpa using uw, by simpa using vw, o1, o2, o3, m⟩

/-! ### Section 3, by hand -/

/-- **A ray `v` whose mates are all private** or horizontal: if `X` can be selected after the deletion of `v`, then `v` has an active extra neighbour.  (Private: in one base only.) -/
theorem extra_of_private (h : IsKS x) {X v : V} (hv : v ∈ active x X) (S : Selects x X {v})
    (priv : ∀ t ∈ bases (orthGraph x), v ∈ t → ∀ w ∈ t, w ≠ v → ¬(orthGraph x).Adj X w → mul (orthGraph x) w = 1) : ∃ y ∈ active x X, Extra (orthGraph x) v y := by
  by_contra none
  push Not at none
  obtain ⟨c, h1, h2, h3, h4⟩ := S
  have vc : v ∉ c := Finset.disjoint_singleton_right.1 h2
  obtain ⟨-, vX, nv⟩ := Finset.mem_filter.1 hv
  obtain ⟨t, ht, miss⟩ := unc h {u | u = v ∨ u ∈ c ∧ ¬(orthGraph x).Adj v u} (by
    rintro u (rfl | hu) w (rfl | hw) e
    · exact e.ne rfl
    · exact hw.2 e
    · exact hu.2 e.symm
    · exact h3 u hu.1 w hw.1 e)
  have vt : v ∉ t := fun k => miss v k (Or.inl rfl)
  obtain ⟨b, bt, bc⟩ := h4 t ht (Finset.disjoint_singleton_right.2 vt)
  have vb : (orthGraph x).Adj v b := by by_contra k; exact miss b bt (Or.inr ⟨bc, k⟩)
  have bX : ¬(orthGraph x).Adj X b := h3 X h1 b bc
  by_cases tg : ∃ s ∈ bases (orthGraph x), v ∈ s ∧ b ∈ s
  · obtain ⟨s, hs, vs, bs⟩ := tg
    have one := priv s hs vs b bs vb.ne.symm bX
    rw [mul_eq] at one
    have := Finset.card_le_one.1 one.le t (Finset.mem_filter.2 ⟨ht, bt⟩) s (Finset.mem_filter.2 ⟨hs, bs⟩)
    exact vt (this ▸ vs)
  · refine none b (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun e => ?_, bX⟩) ⟨vb, tg⟩
    exact nv (e ▸ vb.symm)

/-- **An active ray in just one base**: the same, whatever its mates. -/
theorem extra_of_one (h : IsKS x) {X v : V} (hv : v ∈ active x X) (S : Selects x X {v}) (one : mul (orthGraph x) v = 1) : ∃ y ∈ active x X, Extra (orthGraph x) v y := by
  by_contra none
  push Not at none
  obtain ⟨c, h1, h2, h3, h4⟩ := S
  have vc : v ∉ c := Finset.disjoint_singleton_right.1 h2
  obtain ⟨-, vX, nv⟩ := Finset.mem_filter.1 hv
  rw [mul_eq] at one
  obtain ⟨s, hs⟩ := Finset.card_eq_one.1 one
  obtain ⟨s1, vs⟩ := Finset.mem_filter.1 (hs ▸ Finset.mem_singleton_self s : s ∈ (bases (orthGraph x)).filter fun t => v ∈ t)
  have only : ∀ t ∈ bases (orthGraph x), v ∈ t → t = s := fun t ht vt => Finset.mem_singleton.1 (hs ▸ Finset.mem_filter.2 ⟨ht, vt⟩)
  by_cases hit : ∃ b ∈ s, b ∈ c
  · obtain ⟨t, ht, miss⟩ := unc h {u | u ∈ c} fun u hu w hw e => h3 u hu w hw e
    by_cases vt : v ∈ t
    · obtain ⟨b, b1, b2⟩ := hit
      exact miss b (only t ht vt ▸ b1) b2
    · obtain ⟨b, bt, bc⟩ := h4 t ht (Finset.disjoint_singleton_right.2 vt)
      exact miss b bt bc
  · push Not at hit
    have free : ∀ b ∈ c, ¬(orthGraph x).Adj v b := fun b bc vb => by
      refine none b (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun e => nv (e ▸ vb.symm), h3 X h1 b bc⟩) ⟨vb, ?_⟩
      rintro ⟨t, ht, vt, bt⟩
      exact hit b (only t ht vt ▸ bt) bc
    obtain ⟨t, ht, miss⟩ := unc h {u | u = v ∨ u ∈ c} (by
      rintro u (rfl | hu) w (rfl | hw) e
      · exact e.ne rfl
      · exact free w hw e
      · exact free u hu e.symm
      · exact h3 u hu w hw e)
    obtain ⟨b, bt, bc⟩ := h4 t ht (Finset.disjoint_singleton_right.2 fun k => miss v k (Or.inl rfl))
    exact miss b bt (Or.inr bc)

/-- **Exactly one shared active mate `w`**, in a base `v, w, p` of active rays: if `X` can be selected after the deletion of `p`, then `v` has an active extra neighbour. -/
theorem extra_of_one_shared (h : IsKS x) {X v w p : V} (hv : v ∈ active x X) (hb : {v, w, p} ∈ bases (orthGraph x)) (vw : v ≠ w) (vp : v ≠ p) (S : Selects x X {p})
    (priv : ∀ t ∈ bases (orthGraph x), v ∈ t → ∀ u ∈ t, u ≠ v → u ≠ w → ¬(orthGraph x).Adj X u → mul (orthGraph x) u = 1) (pX : ¬(orthGraph x).Adj X p) :
    ∃ y ∈ active x X, Extra (orthGraph x) v y := by
  by_contra none
  push Not at none
  obtain ⟨c, h1, h2, h3, h4⟩ := S
  have pc : p ∉ c := Finset.disjoint_singleton_right.1 h2
  obtain ⟨-, vX, nv⟩ := Finset.mem_filter.1 hv
  have only : ∀ {u}, mul (orthGraph x) u = 1 → ∀ t ∈ bases (orthGraph x), ∀ s ∈ bases (orthGraph x), u ∈ t → u ∈ s → t = s := fun {u} one t ht s hs ut us => by
    rw [mul_eq] at one
    exact Finset.card_le_one.1 one.le t (Finset.mem_filter.2 ⟨ht, ut⟩) s (Finset.mem_filter.2 ⟨hs, us⟩)
  have pw : p ≠ w := by
    rintro rfl
    have := (mem_bases.1 hb).2
    simp [vw] at this
  have p1 := priv _ hb (by simp) p (by simp) vp.symm pw pX
  by_cases hit : v ∈ c ∨ w ∈ c
  · -- the third slot is restored at zero
    obtain ⟨t, ht, miss⟩ := unc h {u | u ∈ c} fun u hu w hw e => h3 u hu w hw e
    by_cases pt : p ∈ t
    · have e := only p1 t ht _ hb pt (by simp)
      rcases hit with k | k
      exacts [miss v (by rw [e]; simp) k, miss w (by rw [e]; simp) k]
    · obtain ⟨b, bt, bc⟩ := h4 t ht (Finset.disjoint_singleton_right.2 pt)
      exact miss b bt bc
  · push Not at hit
    obtain ⟨t, ht, miss⟩ := unc h {u | u = v ∨ u ∈ c ∧ ¬(orthGraph x).Adj v u} (by
      rintro u (rfl | hu) w (rfl | hw) e
      · exact e.ne rfl
      · exact hw.2 e
      · exact hu.2 e.symm
      · exact h3 u hu.1 w hw.1 e)
    have vt : v ∉ t := fun k => miss v k (Or.inl rfl)
    have pt : p ∉ t := fun k => vt (by rw [only p1 t ht _ hb k (by simp)]; simp)
    obtain ⟨b, bt, bc⟩ := h4 t ht (Finset.disjoint_singleton_right.2 pt)
    have vb : (orthGraph x).Adj v b := by by_contra k; exact miss b bt (Or.inr ⟨bc, k⟩)
    have bX : ¬(orthGraph x).Adj X b := h3 X h1 b bc
    by_cases tg : ∃ s ∈ bases (orthGraph x), v ∈ s ∧ b ∈ s
    · obtain ⟨s, hs, vs, bs⟩ := tg
      have one := priv s hs vs b bs vb.ne.symm (fun e => hit.2 (e ▸ bc)) bX
      exact vt (only one t ht s hs bt bs ▸ vs)
    · refine none b (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun e => ?_, bX⟩) ⟨vb, tg⟩
      exact nv (e ▸ vb.symm)

/-- The number of active rays. -/
theorem active_card (X : V) : (active x X).card + (orthGraph x).degree X + 1 = Fintype.card V := by
  have e : active x X = Finset.univ \ insert X ((orthGraph x).neighborFinset X) := by
    ext a; simp [active]
  have n : X ∉ (orthGraph x).neighborFinset X := by simp
  have c := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert X ((orthGraph x).neighborFinset X)))
  rw [← e, Finset.card_insert_of_notMem n, Finset.card_univ, SimpleGraph.card_neighborFinset_eq_degree] at c
  omega

theorem away_card (X : V) : (away x X).card + mul (orthGraph x) X = numB x := by
  have e := Finset.card_filter_add_card_filter_not (s := bases (orthGraph x)) fun t => X ∈ t
  rw [← mul_eq] at e
  unfold away numB; omega

/-- **The example**: 29 rays; `X` has eight neighbours and at most eleven bases miss it (threefold with two extra neighbours at fourteen bases; twofold with four at thirteen; fourfold
with none at fourteen).  A private ray whose only extra neighbour lies in the plane of `X` is impossible. -/
theorem no_private (R : Runs) (h : IsKS x) (h29 : Fintype.card V = 29) {X : V} (d : (orthGraph x).degree X = 8) (h11 : numB x ≤ mul (orthGraph x) X + 11) {v y : V} (vX : v ≠ X)
    (one : mul (orthGraph x) v = 1) (yX : (orthGraph x).Adj X y) (a : Extra (orthGraph x) v y) : ∃ z, z ≠ y ∧ Extra (orthGraph x) v z := by
  have nv : ¬(orthGraph x).Adj X v := fun k => a.2 ⟨_, TwoThreefold.triangle k yX a.1, by simp, by simp⟩
  have hv : v ∈ active x X := Finset.mem_filter.2 ⟨Finset.mem_univ _, vX, nv⟩
  have c1 := active_card (x := x) X
  have c2 := away_card (x := x) X
  obtain ⟨z, hz, k⟩ := extra_of_one h hv (essential R h (by omega) (by omega) (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)) one
  exact ⟨z, fun e => (Finset.mem_filter.1 hz).2.2 (e ▸ yX), k⟩

end EssentialActive
