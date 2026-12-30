import FiveLoose.Reduce
import FiveLoose.Chain
import FiveLoose.Cond

/-!
# The two remaining lists are labelled lists

`Lbl`: names for all rays outside the loose bases, such that the bases are those of `bases4` or `bases3`.  `build4`, `build3`: the case
of equality with four bases through `h` and four loose ones, or three and five, has such names.
-/

open Classical
open TriangleRules Exchange Cutting SharedDegree OneException FiveLoose.Search
open scoped InnerProductSpace

namespace FiveLoose
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {h : V}

/-- The base with the labels `t`. -/
noncomputable def bT (g : ℕ → V) (t : ℕ × ℕ × ℕ) : Finset V := {g t.1, g t.2.1, g t.2.2}

theorem mem_bT {g : ℕ → V} {t : ℕ × ℕ × ℕ} {v : V} : v ∈ bT g t ↔ ∃ a, inT a t ∧ v = g a := by
  simp only [bT, inT, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (e | e | e)
    exacts [⟨_, Or.inl rfl, e⟩, ⟨_, Or.inr (Or.inl rfl), e⟩, ⟨_, Or.inr (Or.inr rfl), e⟩]
  · rintro ⟨a, rfl | rfl | rfl, e⟩
    exacts [Or.inl e, Or.inr (Or.inl e), Or.inr (Or.inr e)]

/-- Names `g 0 = h, g 1, …` for the rays outside the loose bases. -/
structure Lbl (T : Finset (Finset V)) (h : V) (k L0 : ℕ) (bases : List (ℕ × ℕ × ℕ)) (g : ℕ → V) : Prop where
  zero : g 0 = h
  cov : ∀ A ∈ T, A ∈ loose T h ∨ ∃ t ∈ bases, A = bT g t
  y : ∀ t ∈ bases, isY k t → bT g t ∈ sideY T h
  z : ∀ t ∈ bases, ¬isY k t → bT g t ∈ sideZ T h
  num : L0 + 3 * (loose T h).card = 30
  small : ∀ t ∈ bases, ∀ a, inT a t → a < L0

set_option linter.unusedSectionVars false

namespace Lbl
variable {k L0 : ℕ} {bases : List (ℕ × ℕ × ℕ)} {g : ℕ → V} (Λ : Lbl T h k L0 bases g) (S : Indep x T h)
include Λ S

omit Λ S in
theorem loose_free {A : Finset V} (hA : A ∈ loose T h) : A ∈ free T h ∧ A ∉ sideY T h := by
  rw [loose_eq] at hA; exact Finset.mem_sdiff.1 hA

omit S in
theorem mem {t : ℕ × ℕ × ℕ} (ht : t ∈ bases) : bT g t ∈ T := by
  by_cases e : isY k t
  · exact (mem_free.1 (Y_sub (Λ.y t ht e))).1
  · exact (mem_Z.1 (Λ.z t ht e)).1

theorem inj (hn : (Partial.raysOf T).card ≤ 30) : ∀ a < L0, ∀ b < L0, g a = g b → a = b := by
  have h1 := (S.numbers hn).2.1
  have h2 : Partial.raysOf T ⊆ Partial.raysOf (loose T h) ∪ (Finset.range L0).image g := fun v hv => by
    obtain ⟨A, hA, hvA⟩ := mem_rays.1 hv
    rcases Λ.cov A hA with h3 | ⟨t, ht, rfl⟩
    · exact Finset.mem_union_left _ (mem_rays.2 ⟨A, h3, hvA⟩)
    · obtain ⟨a, ha, rfl⟩ := mem_bT.1 hvA
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Λ.small t ht a ha)))
  have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
  have h4 : (Partial.raysOf (loose T h)).card ≤ (loose T h).card * 3 := by
    unfold Partial.raysOf
    exact Finset.card_biUnion_le_card_mul _ _ _ fun A hA => (S.three (mem_loose.1 hA).1).le
  have h5 := Λ.num
  have h6 := Finset.card_image_le (s := Finset.range L0) (f := g)
  rw [Finset.card_range] at h6
  have h7 := Finset.injOn_of_card_image_eq (s := Finset.range L0) (f := g) (by rw [Finset.card_range]; omega)
  exact fun a ha b hb e => h7 (by simpa using ha) (by simpa using hb) e

theorem lab (hn : (Partial.raysOf T).card ≤ 30) {a : ℕ} (ha : a < L0) {t : ℕ × ℕ × ℕ} (ht : t ∈ bases) (hh : g a ∈ bT g t) : inT a t := by
  obtain ⟨b, hb, e⟩ := mem_bT.1 hh
  rw [Λ.inj S hn a ha b (Λ.small t ht b hb) e]; exact hb

theorem Y_form {A : Finset V} (hA : A ∈ sideY T h) : ∃ t ∈ bases, isY k t ∧ A = bT g t := by
  rcases Λ.cov A (mem_free.1 (Y_sub hA)).1 with h1 | ⟨t, ht, rfl⟩
  · exact absurd hA (loose_free h1).2
  · refine ⟨t, ht, ?_, rfl⟩
    by_contra e; exact (mem_Z.1 (Λ.z t ht e)).2 (Y_sub hA)

theorem Z_form {A : Finset V} (hA : A ∈ sideZ T h) : ∃ t ∈ bases, ¬isY k t ∧ A = bT g t := by
  rcases Λ.cov A (mem_Z.1 hA).1 with h1 | ⟨t, ht, rfl⟩
  · exact absurd (loose_free h1).1 (mem_Z.1 hA).2
  · exact ⟨t, ht, fun e => (mem_Z.1 hA).2 (Y_sub (Λ.y t ht e)), rfl⟩

theorem P (hn : (Partial.raysOf T).card ≤ 30) {a : ℕ} (ha : a < L0) (h0 : a ≠ 0) (h1 : ∃ t ∈ bases, ¬isY k t ∧ inT a t) (h2 : ∀ t ∈ bases, isY k t → ¬inT a t) :
    g a ∈ sideP T h := by
  obtain ⟨t, ht, h3, h4⟩ := h1
  refine Indep.mem_P.2 ⟨fun e => h0 (Λ.inj S hn a ha 0 (by omega) (e.trans Λ.zero.symm)), ⟨_, Λ.z t ht h3, mem_bT.2 ⟨a, h4, rfl⟩⟩, fun A hA hh => ?_⟩
  obtain ⟨t', ht', h5, rfl⟩ := Λ.Y_form S hA
  exact h2 t' ht' h5 (Λ.lab S hn ha ht' hh)

theorem P_inv {v : V} (hv : v ∈ sideP T h) : ∃ a < L0, v = g a ∧ a ≠ 0 ∧ (∃ t ∈ bases, ¬isY k t ∧ inT a t) ∧ ∀ t ∈ bases, isY k t → ¬inT a t := by
  obtain ⟨h1, ⟨A, hA, h2⟩, h3⟩ := Indep.mem_P.1 hv
  obtain ⟨t, ht, h4, rfl⟩ := Λ.Z_form S hA
  obtain ⟨a, ha, rfl⟩ := mem_bT.1 h2
  exact ⟨a, Λ.small t ht a ha, rfl, fun e => h1 (e ▸ Λ.zero), ⟨t, ht, h4, ha⟩, fun t' ht' h5 h6 => h3 _ (Λ.y t' ht' h5) (mem_bT.2 ⟨a, h6, rfl⟩)⟩

theorem out {a : ℕ} (ha : ∃ t ∈ bases, inT a t) : ∀ A ∈ loose T h, g a ∉ A := fun A hA hh => by
  obtain ⟨t, ht, h1⟩ := ha
  obtain ⟨h2, h3, h4⟩ := mem_loose.1 hA
  refine h4 _ (Λ.mem ht) ⟨fun e => ?_, g a, fun e => h3 (e ▸ hh), hh, mem_bT.2 ⟨a, h1, rfl⟩⟩
  by_cases e' : isY k t
  · exact (loose_free hA).2 (e ▸ Λ.y t ht e')
  · exact (mem_Z.1 (Λ.z t ht e')).2 (e ▸ (loose_free hA).1)

/-! ### Selections -/

theorem no_sel (hn : (Partial.raysOf T).card ≤ 30) {a b : ℕ} {e₁ e₂ : ℕ × ℕ × ℕ} {l : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))} (H : MOK k bases a b e₁ e₂ l) :
    ¬Ext x {g a, g b} (loose T h) := by
  obtain ⟨m1, m2, i1, i2, a0, b0, z1, z2, hab, hl, hnd, hcov, hne, hdis⟩ := H
  rintro ⟨c, c1, c2, c3⟩
  have ca := c2 (g a) (by simp)
  have cb := c2 (g b) (by simp)
  have ha := Λ.small _ m1 _ i1
  have hb := Λ.small _ m2 _ i2
  have pa := Λ.P S hn ha a0 ⟨_, m1, z1, i1⟩ fun t ht e => (hab t ht e).1
  have pb := Λ.P S hn hb b0 ⟨_, m2, z2, i2⟩ fun t ht e => (hab t ht e).2
  have bi : ∀ t ∈ bases, ∀ t' ∈ bases, bT g t = bT g t' → t = t' := fun t ht t' ht' e => by
    by_contra n
    have key : ∀ c, inT c t → inT c t' := fun c hc => Λ.lab S hn (Λ.small t ht c hc) ht' (e ▸ mem_bT.2 ⟨c, hc, rfl⟩)
    rcases hdis t ht t' ht' n with e | e | e
    exacts [e (key _ (Or.inl rfl)), e (key _ (Or.inr (Or.inl rfl))), e (key _ (Or.inr (Or.inr rfl)))]
  -- the matching
  obtain ⟨M, hM, hMm⟩ : ∃ M, Matchable (ordGraph h) M ∧ ∀ C, C ∈ M ↔ ∃ t ∈ l.flatMap fun p => [p.1, p.2], C = bT g t := by
    clear hcov hne
    induction l with
    | nil => exact ⟨∅, matchable_empty, by simp⟩
    | cons p l ih =>
      rw [List.flatMap_cons] at hnd
      obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 hnd
      obtain ⟨M, hM, h1⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) n2
      obtain ⟨q1, q2, d, hd, d0, hd'⟩ := hl p List.mem_cons_self
      have hd1 : inT d p.1 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; exact hd
      have inb : ∀ t ∈ l.flatMap fun p => [p.1, p.2], t ∈ bases := fun t ht => by
        obtain ⟨q, hq, h2⟩ := List.mem_flatMap.1 ht
        obtain ⟨h3, h4, -⟩ := hl q (List.mem_cons_of_mem _ hq)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl <;> assumption
      have n12 : p.1 ≠ p.2 := by simpa using n1
      have a1 : bT g p.1 ∉ M := fun e => by
        obtain ⟨t, ht, e⟩ := (h1 _).1 e
        exact n3 p.1 (by simp) t ht (bi _ q1 _ (inb t ht) e)
      have a2 : bT g p.2 ∉ M := fun e => by
        obtain ⟨t, ht, e⟩ := (h1 _).1 e
        exact n3 p.2 (by simp) t ht (bi _ q2 _ (inb t ht) e)
      have a3 : (ordGraph h).Adj (bT g p.1) (bT g p.2) := ⟨fun e => n12 (bi _ q1 _ q2 e), g d,
        fun e => d0 (Λ.inj S hn d (Λ.small _ q1 _ hd1) 0 (by have := Λ.small _ q1 _ hd1; omega) (e.trans Λ.zero.symm)), mem_bT.2 ⟨d, hd1, rfl⟩, mem_bT.2 ⟨d, hd', rfl⟩⟩
      refine ⟨_, matchable_add hM a1 a2 a3, fun C => ?_⟩
      · rw [@Finset.mem_insert _ (_) _ _ _, @Finset.mem_insert _ (_) _ _ _, h1, List.flatMap_cons]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (e | e | ⟨t, ht, e⟩)
          exacts [⟨_, Or.inl (Or.inl rfl), e⟩, ⟨_, Or.inl (Or.inr rfl), e⟩, ⟨t, Or.inr ht, e⟩]
        · rintro ⟨t, (rfl | rfl) | ht, e⟩
          exacts [Or.inl e, Or.inr (Or.inl e), Or.inr (Or.inr ⟨t, ht, e⟩)]
  have inb : ∀ t ∈ l.flatMap fun p => [p.1, p.2], t ∈ bases := fun t ht => by
    obtain ⟨q, hq, h2⟩ := List.mem_flatMap.1 ht
    obtain ⟨h3, h4, -⟩ := hl q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl <;> assumption
  have hMT : M ⊆ T := fun C hC => by
    obtain ⟨t, ht, rfl⟩ := (hMm C).1 hC; exact Λ.mem (inb t ht)
  have n1 : bT g e₁ ∉ M := fun e => by
    obtain ⟨t, ht, e⟩ := (hMm _).1 e; exact (hne t ht).1 (bi _ m1 _ (inb t ht) e).symm
  have n2 : bT g e₂ ∉ M := fun e => by
    obtain ⟨t, ht, e⟩ := (hMm _).1 e; exact (hne t ht).2 (bi _ m2 _ (inb t ht) e).symm
  have ma : g a ∈ bT g e₁ := mem_bT.2 ⟨a, i1, rfl⟩
  have mb : g b ∈ bT g e₂ := mem_bT.2 ⟨b, i2, rfl⟩
  have hc' : Ind x (c \ {h}) := fun u hu v hv => c1 u hu.1 v hv.1
  obtain ⟨c', hc'', h6, -⟩ := S.repair subset_rfl hMT hM hc' (fun e => absurd rfl e.2) fun A hA hAM => by
    rcases Λ.cov A hA with h7 | ⟨t, ht, rfl⟩
    · obtain ⟨v, hv, hvc⟩ := c3 A h7
      refine ⟨v, hv, ⟨hvc, fun e => (mem_loose.1 h7).2.1 ((show v = h from e) ▸ hv)⟩, fun C hC hvC => (mem_loose.1 h7).2.2 C (hMT hC) ⟨fun e => hAM (e ▸ hC), v,
        fun e => (mem_loose.1 h7).2.1 (e ▸ hv), hv, hvC⟩⟩
    · rcases hcov t ht with rfl | rfl | h8
      · exact ⟨_, ma, ⟨ca, (Indep.mem_P.1 pa).1⟩, fun C hC e => hAM (S.P_private pa hA (hMT hC) ma e ▸ hC)⟩
      · exact ⟨_, mb, ⟨cb, (Indep.mem_P.1 pb).1⟩, fun C hC e => hAM (S.P_private pb hA (hMT hC) mb e ▸ hC)⟩
      · exact absurd ((hMm _).2 ⟨t, h8, rfl⟩) hAM
  obtain ⟨B, hB, h7⟩ := S.nocol hc''
  obtain ⟨v, hv, hvc⟩ := h6 B hB
  exact h7 v hv hvc

/-! ### Partners -/

/-- The squared cosines of `g a` with the partners `R` have sum at least 1. -/
theorem partners (hn : (Partial.raysOf T).card ≤ 30) {a : ℕ} {b₁ : ℕ × ℕ × ℕ} {s N : List (ℕ × ℕ × ℕ)} {R : List ℕ} (H : POK k L0 bases a b₁ s N R) :
    1 ≤ (R.map fun r => cosSq x (g a) (g r)).sum := by
  obtain ⟨hb, h0, ha, hz, a0, haY, hs, hsn, hdis, hN, hNl, hNb, hRn, hR⟩ := H
  have al := Λ.small _ hb _ ha
  have hP := Λ.P S hn al a0 ⟨_, hb, hz, ha⟩ haY
  have hB : bT g b₁ ∈ marked T h := mem_marked.2 ⟨Λ.mem hb, mem_bT.2 ⟨0, h0, Λ.zero.symm⟩⟩
  have bi : ∀ t ∈ bases, ∀ t' ∈ bases, bT g t = bT g t' → t = t' := fun t ht t' ht' e => by
    by_contra n
    have key : ∀ c, inT c t → inT c t' := fun c hc => Λ.lab S hn (Λ.small t ht c hc) ht' (e ▸ mem_bT.2 ⟨c, hc, rfl⟩)
    rcases hdis t ht t' ht' n with e | e | e
    exacts [e (key _ (Or.inl rfl)), e (key _ (Or.inr (Or.inl rfl))), e (key _ (Or.inr (Or.inr rfl)))]
  set s' := (s.map (bT g)).toFinset with hs'
  have hsub : s' ⊆ sideY T h := fun A hA => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hA); exact Λ.y t (hs t ht).1 (hs t ht).2
  have hcard : s'.card = s.length := by
    rw [hs', List.toFinset_card_of_nodup, List.length_map]
    exact List.Nodup.map_on (fun t ht t' ht' e => bi t (hs t ht).1 t' (hs t' ht').1 e) hsn
  have hNs : nbZ T h (bT g b₁) s' ⊆ (N.map (bT g)).toFinset := fun B hB => by
    obtain ⟨⟨h1, h2⟩, A, hA, -, u, hu, uA, uB⟩ := Indep.mem_nbZ.1 hB
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hA)
    obtain ⟨t, ht, h3, rfl⟩ := Λ.Z_form S h2
    obtain ⟨c, hc, rfl⟩ := mem_bT.1 uA
    refine List.mem_toFinset.2 (List.mem_map.2 ⟨t, hN t ht h3 (fun e => h1 (e ▸ rfl)) ⟨t', ht', c, ?_, fun e => hu (e ▸ Λ.zero), ?_⟩, rfl⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hc
    · exact Λ.lab S hn (Λ.small _ (hs t' ht').1 _ hc) ht uB
  have h1 := (Finset.card_le_card hNs).trans (List.toFinset_card_le _)
  rw [List.length_map] at h1
  have h2 := S.hall (Indep.marked_mem_Z hB) hsub
  have h3 := S.partners hn hB hP (mem_bT.2 ⟨a, ha, rfl⟩) hsub (by omega)
  refine h3.trans ?_
  have e : (R.map fun r => cosSq x (g a) (g r)).sum = ∑ r ∈ R.toFinset, cosSq x (g a) (g r) := (List.sum_toFinset _ hRn).symm
  rw [e]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := R.toFinset.image g) (fun p hp => ?_) fun _ _ _ => cosSq_nonneg _).trans
    (Finset.sum_image_le_of_nonneg fun _ _ => cosSq_nonneg _)
  obtain ⟨hp, p1, p2⟩ := Finset.mem_filter.1 hp
  obtain ⟨r, hr, rfl, r0, r1, r2⟩ := Λ.P_inv S hp
  rcases hR r hr r0 r1 r2 with rfl | h4 | ⟨t, ht, h4⟩
  · exact absurd rfl p1
  · exact Finset.mem_image_of_mem _ (List.mem_toFinset.2 h4)
  · refine absurd (mem_rays.2 ⟨bT g t, ?_, mem_bT.2 ⟨r, h4, rfl⟩⟩) p2
    obtain ⟨q1, q2, q3, t', ht', c, hc, c0, hc'⟩ := hNb t ht
    have hc : inT c t' := by simpa [inT] using hc
    have ht'b := (hs t' ht').1
    exact Indep.mem_nbZ.2 ⟨⟨fun e => q3 (bi _ q1 _ hb e), Λ.z t q1 q2⟩, bT g t', List.mem_toFinset.2 (List.mem_map.2 ⟨t', ht', rfl⟩),
      fun e => q2 (bi _ ht'b _ q1 e ▸ (hs t' ht').2), g c, fun e => c0 (Λ.inj S hn c (Λ.small _ ht'b _ hc) 0 (by omega) (e.trans Λ.zero.symm)),
      mem_bT.2 ⟨c, hc, rfl⟩, mem_bT.2 ⟨c, hc', rfl⟩⟩

/-- Everything but selections and extensions. -/
theorem cfg (hn : (Partial.raysOf T).card ≤ 30) {P : Par} (hK : P.K = (loose T h).card) (hL : P.L0 = L0) (hall : ∀ a < L0, ∃ t ∈ bases, inT a t)
    (hd : ∀ t ∈ bases, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) (h1 : ∀ p ∈ P.prs, ¬Ext x {g p.1, g p.2} (loose T h))
    (h2 : ∀ A ∈ P.alts, ∃ e ∈ A, ∀ L' ⊆ loose T h, L'.card ≤ e.2.2 → Ext x {g e.1, g e.2.1} L') : Cfg P bases x g (loose T h) := by
  subst hL
  have i := Λ.inj S hn
  refine ⟨S.rays, fun A hA => S.base A (mem_loose.1 hA).1, fun A hA B hB n => Finset.disjoint_left.2 fun v hv => S.free_disj (loose_free hA).1 (loose_free hB).1 n hv,
    hK.symm, fun a ha => Λ.out S (hall a ha), i, fun t ht => ?_, h1, h2⟩
  have hT := Λ.mem ht
  have m : ∀ c, inT c t → g c ∈ bT g t := fun c hc => mem_bT.2 ⟨c, hc, rfl⟩
  have key : ∀ c d, inT c t → inT d t → c ≠ d → (orthGraph x).Adj (g c) (g d) := fun c d hc hd n =>
    S.adj hT (m c hc) (m d hd) fun e => n (i c (Λ.small t ht c hc) d (Λ.small t ht d hd) e)
  obtain ⟨d1, d2, d3⟩ := hd t ht
  exact ⟨key _ _ (Or.inl rfl) (Or.inr (Or.inl rfl)) d1, key _ _ (Or.inl rfl) (Or.inr (Or.inr rfl)) d2, key _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) d3⟩

omit Λ in
/-- Two different close rays extend. -/
theorem ext_of {kk : ℕ} {τ : ℝ} (hk : Pick kk τ) {p q : V} (hp : ∀ A ∈ loose T h, p ∉ A) (hq : ∀ A ∈ loose T h, q ∉ A) (n : p ≠ q) (hτ : τ ≤ cosSq x p q)
    {L' : Finset (Finset V)} (hL : L' ⊆ loose T h) (hc : L'.card ≤ kk) : Ext x {p, q} L' := by
  obtain ⟨c, h1, h2, h3, h4⟩ := hk x L' p q S.rays (fun A hA => ⟨S.base A (mem_loose.1 (hL hA)).1, hp A (hL hA), hq A (hL hA)⟩)
    (fun A hA B hB n => Finset.disjoint_left.2 fun v hv => S.free_disj (loose_free (hL hA)).1 (loose_free (hL hB)).1 n hv) hc n hτ
  refine ⟨c, ind_iff.2 h1, fun u hu => ?_, h4⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl <;> assumption

omit Λ in
/-- One ray extends over at most seven bases. -/
theorem ext_one {p : V} (hp : ∀ A ∈ loose T h, p ∉ A) {L' : Finset (Finset V)} (hL : L' ⊆ loose T h) (hc : L'.card ≤ 7) : Ext x {p, p} L' := by
  obtain ⟨c, h1, h2, h3⟩ := fixed S.rays (T := L') (fun A hA => S.base A (mem_loose.1 (hL hA)).1) L' subset_rfl p (fun A hA => hp A (hL hA)) hc
  exact ⟨c, h1, fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hu; exact hu ▸ h2, h3⟩

end Lbl
end FiveLoose
