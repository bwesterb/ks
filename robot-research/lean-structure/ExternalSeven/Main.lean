import ExternalSeven.Count
import TwoHighStars.Pair

/-!
# Rays that can be removed, the bound of 101zi through thirty rays, and its corollary
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches SixUntouched
open Classical Finset
open FrameRings (isKS_iff_not_colourable)
namespace ExternalSeven

variable {V : Type} [Fintype V] {x : V → E} {p : E}

/-- A ray in no base. -/
def Bare (x : V → E) (v : V) : Prop := ∀ t ∈ allBases x, v ∉ t

/-- **Removing**: rays in no base and thin horizontal rays can all be restored in a colouring. -/
theorem no_partial (h : IsKS x) (hp : p ≠ 0) {D : Finset V} (hD : ∀ d ∈ D, Bare x d ∨ d ∈ thin x p) :
    ¬∃ c : Set V, (∀ v ∈ c, v ∉ D) ∧ (∀ v ∈ c, ∀ w ∈ c, ¬Orth x v w) ∧
      ∀ t ∈ allBases x, Disjoint t D → ∃ v ∈ t, v ∈ c := by
  rintro ⟨c, c1, c2, c3⟩
  have hx := h.isRays
  -- a thin ray is 1 exactly if all its neighbours in bases are 0
  let c' : Set V := {v | ¬Bare x v ∧ (v ∈ c ∨ v ∈ D ∧ ∀ w, Orth x v w → ¬Bare x w → w ∉ c)}
  have hor : ∀ d ∈ D, ¬Bare x d → Horizontal x p d := fun d hd hb => (mem_filter.1 ((hD d hd).resolve_left hb)).2.1
  have pairs : ∀ d ∈ D, ¬Bare x d → ∀ w, Orth x d w → ¬Bare x w → Active x p w := by
    intro d hd hb w o hw
    obtain ⟨-, -, u, v, -, au, av, -, -, all⟩ := mem_filter.1 ((hD d hd).resolve_left hb)
    have : ∃ t ∈ allBases x, w ∈ t := by unfold Bare at hw; push Not at hw; exact hw
    rcases all w o this with rfl | rfl
    · exact mult_active hx (bas x) au
    · exact mult_active hx (bas x) av
  rw [isKS_iff_not_colourable hx] at h
  refine h ⟨c', ?_, ?_⟩
  · rintro v ⟨v1, v2⟩ w ⟨w1, w2⟩ ⟨n, o⟩
    have o : Orth x v w := o
    rcases v2 with v2 | ⟨v2, v3⟩ <;> rcases w2 with w2 | ⟨w2, w3⟩
    · exact c2 v v2 w w2 o
    · exact w3 v (osymm o) v1 v2
    · exact v3 w o w1 w2
    · exact (pairs v v2 v1 w o w1).1 (hor w w2 w1)
  · intro t ht
    have ht : t ∈ allBases x := SimpleGraph.mem_cliqueFinset_iff.2 ht
    have nb : ∀ v ∈ t, ¬Bare x v := fun v hv hb => hb t ht hv
    by_cases hd : Disjoint t D
    · obtain ⟨v, hv, hc⟩ := c3 t ht hd
      exact ⟨v, hv, nb v hv, Or.inl hc⟩
    · rw [not_disjoint_iff] at hd
      obtain ⟨d, dt, dD⟩ := hd
      by_cases hc : ∃ v ∈ t, v ∈ c
      · obtain ⟨v, hv, hc⟩ := hc; exact ⟨v, hv, nb v hv, Or.inl hc⟩
      · push Not at hc
        refine ⟨d, dt, nb d dt, Or.inr ⟨dD, fun w o hw hwc => ?_⟩⟩
        obtain ⟨-, -, u, v, ht', -, -, hu, hv, all⟩ := mem_filter.1 ((hD d dD).resolve_left (nb d dt))
        have : ∃ t ∈ allBases x, w ∈ t := by unfold Bare at hw; push Not at hw; exact hw
        -- the base `t` is the base `{d, u, v}`
        obtain ⟨z, zt, zd⟩ : ∃ z ∈ t, z ≠ d := by
          by_contra hno; push Not at hno
          have := card_le_one.2 fun a ha b hb => (hno a ha).trans (hno b hb).symm
          rw [(bas x t ht).2] at this; omega
        have zz := all z (base_orth (bas x t ht) dt zt zd.symm) ⟨t, ht, zt⟩
        have e : t = {d, u, v} := by
          refine base_ext hx (bas x t ht) (bas x _ ht') zd.symm dt zt (by simp) ?_
          rcases zz with rfl | rfl <;> simp
        have : w ∈ t := by rw [e]; rcases all w o this with rfl | rfl <;> simp
        exact hc w this hwc

/-- The rest without a colouring. -/
theorem rest_ks (h : IsKS x) (hp : p ≠ 0) {D : Finset V} (hD : ∀ d ∈ D, Bare x d ∨ d ∈ thin x p) :
    IsKS (fun v : {v // v ∉ D} => x v) := by
  have ry : IsRays (fun v : {v // v ∉ D} => x v) :=
    ⟨fun _ => h.ne_zero _, fun _ _ hvw => h.not_parallel _ _ fun e => hvw (Subtype.ext e)⟩
  rw [isKS_iff_not_colourable ry]
  rintro ⟨c, h1, h2⟩
  refine no_partial h hp hD ⟨Subtype.val '' c, ?_, ?_, ?_⟩
  · rintro _ ⟨v, -, rfl⟩; exact v.2
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ o
    exact h1 v hv w hw ⟨fun e => orth_ne h.isRays o (congrArg Subtype.val e), o⟩
  · intro t ht hd
    rw [disjoint_left] at hd
    have cl : (orthGraph fun v : {v // v ∉ D} => x v).IsNClique 3 (t.subtype fun v => v ∉ D) := by
      refine ⟨?_, ?_⟩
      rotate_left
      · rw [card_subtype, filter_true_of_mem fun v hv => hd hv]; exact (bas x t ht).2
      intro a ha b hb hab
      rw [mem_coe, mem_subtype] at ha hb
      exact ⟨hab, base_orth (bas x t ht) ha hb fun e => hab (Subtype.ext e)⟩
    obtain ⟨v, hv, hc⟩ := h2 _ cl
    exact ⟨v, mem_subtype.1 hv, v, hc, rfl⟩

theorem noThin : NoThin := by
  intro V _ x p hc hp no
  by_contra hne
  obtain ⟨h, hh⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨c, h1, h2, h3⟩ := hc.needed h
  refine no_partial hc.ks hp (D := {h}) (fun d hd => Or.inr (mem_singleton.1 hd ▸ hh)) ⟨c, ?_, ?_, ?_⟩
  · intro v hv hd; rw [mem_singleton.1 hd] at hv; exact h1 hv
  · intro v hv w hw o; exact h2 v hv w hw ⟨orth_ne hc.ks.isRays o, o⟩
  · intro t ht hd; exact h3 t ht (disjoint_singleton_right.1 hd)

/-- **`b ≤ T - 13`** through thirty rays. -/
theorem thin_le (H : LooseFull.ThirteenBases) (h : IsKS x) (hp : p ≠ 0) (no : Absent x p) (h30 : Fintype.card V ≤ 30)
    (hT : 13 ≤ (allBases x).card) : (thin x p).card + 13 ≤ (allBases x).card := by
  by_cases h0 : (thin x p).card = 0
  · omega
  have hx := h.isRays
  let y : {v // v ∉ thin x p} → E := fun v => x v
  have hy : IsKS y := rest_ks h hp fun d hd => Or.inr hd
  have cy : Fintype.card {v // v ∉ thin x p} ≤ 29 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]; omega
  have h1 : 13 ≤ (allBases y).card := by
    rw [show allBases y = TwoThreefold.bases (orthGraph y) by ext t; simp only [allBases, TwoThreefold.bases, SimpleGraph.mem_cliqueFinset_iff]]
    exact H y hy cy
  have h2 : (allBases y).card ≤ ((allBases x).filter fun t => ¬∃ h ∈ t, h ∈ thin x p).card := by
    refine card_le_card_of_injOn (fun t => t.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ fun s _ t _ e => map_injective _ e
    intro t ht
    have ht := bas y t (mem_coe.1 ht)
    rw [mem_coe, mem_filter]
    refine ⟨SimpleGraph.mem_cliqueFinset_iff.2 ⟨?_, by rw [card_map]; exact ht.2⟩, ?_⟩
    · intro a ha b hb hab
      rw [mem_coe, mem_map] at ha hb
      obtain ⟨a', ha, rfl⟩ := ha
      obtain ⟨b', hb, rfl⟩ := hb
      exact ⟨hab, (ht.1 ha hb fun e => hab (congrArg _ e)).2⟩
    · rintro ⟨h, hh, ht⟩
      obtain ⟨a, -, rfl⟩ := mem_map.1 hh
      exact a.2 ht
  have h3 := card_filter_add_card_filter_not (s := allBases x) fun t => ∃ h ∈ t, h ∈ thin x p
  have h4 : (thin x p).card ≤ ((allBases x).filter fun t => ∃ h ∈ t, h ∈ thin x p).card := by
    have ex : ∀ h ∈ thin x p, ∃ t ∈ allBases x, h ∈ t := fun h hh => by
      obtain ⟨-, -, u, v, ht, -⟩ := mem_filter.1 hh; exact ⟨_, ht, by simp⟩
    choose! τ t1 t2 using ex
    refine card_le_card_of_injOn τ (fun h hh => mem_coe.2 (mem_filter.2 ⟨t1 h hh, h, t2 h hh, hh⟩)) ?_
    intro h hh k hk e
    by_contra n
    have ho := base_orth (bas x _ (t1 h hh)) (t2 h hh) (e ▸ t2 k hk) n
    obtain ⟨-, h1, u, v, -, au, av, -, -, all⟩ := mem_filter.1 hh
    have k1 := (mem_filter.1 hk).2.1
    rcases all k ho ⟨_, t1 k hk, t2 k hk⟩ with rfl | rfl
    · exact (mult_active hx (bas x) au).1 k1
    · exact (mult_active hx (bas x) av).1 k1
  omega

/-- Through thirty rays, from thirteen bases on: without a repeated anchor `N ≥ T + 16`. -/
theorem sixteen_more (H : LooseFull.ThirteenBases) (S : Six x p) (h30 : Fintype.card V ≤ 30)
    (hT : 13 ≤ (allBases x).card) (h1 : ∀ u, mult x (allBases x) p u ≤ 1) :
    (allBases x).card + 16 ≤ Fintype.card V := by
  have a := allDifferent V x p S h1
  have b := thin_le H S.ks S.pole S.absent h30 hT
  omega

theorem atFifteen (H : LooseFull.ThirteenBases) : AtFifteen := by
  intro V _ x p S h30 hT
  have hr : ∃ u, 2 ≤ mult x (allBases x) p u := by
    by_contra h; push Not at h
    have := sixteen_more H S h30 (by omega) fun u => by have := h u; omega
    omega
  have := repeated V x p S hr
  exact ⟨hr, by omega⟩

/-- **101zi, corollary.** -/
theorem sevenUntouched (P : EveryPlane) (H : LooseFull.ThirteenBases) : SevenUntouched := by
  intro V _ x h h30 hT p hp no
  have h6 := P x h h30 p hp
  by_contra hlt
  have S : Six x p := ⟨h, hp, no, by omega⟩
  by_cases hr : ∃ u, 2 ≤ mult x (allBases x) p u
  · have := repeated V x p S hr; omega
  · push Not at hr
    have := sixteen_more H S h30 (by omega) fun u => by have := hr u; omega
    omega

end ExternalSeven
