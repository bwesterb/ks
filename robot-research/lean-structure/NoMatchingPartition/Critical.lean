import NoMatchingPartition.Statement
import FourAngles.Partition
import FourAngles.Conic
import BowTies.Main

/-! # Ray-critical systems, and passing to a set of rays -/

open scoped InnerProductSpace
open TriangleRules BowTies FourAngles

namespace NoMatchingPartition

variable {V ι : Type} {x : V → E} {S : Set V}

theorem orth_symm {v w : V} (h : Orth x v w) : Orth x w v := by unfold Orth at *; rwa [real_inner_comm]

theorem orth_ne (R : IsRays x) {v w : V} (h : Orth x v w) : v ≠ w := by
  rintro rfl; exact R.ne_zero v (inner_self_eq_zero.1 h)

theorem base_inj (R : IsRays x) {T : Fin 3 → V} (h : IsBase x T) : Function.Injective T := fun i j e => by
  by_contra hn; exact orth_ne R (h i j hn) e

/-- A smallest system is ray-critical. -/
theorem _root_.TriangleRules.IsSmallestKS.rayCritical [Fintype V] (hx : IsSmallestKS x) : RayCritical x :=
  ⟨hx.ks.isRays, (isKS_iff.1 hx.ks).2, fun v => exists_colouring hx fun e => (e ▸ Set.mem_univ v : v ∈ ({v}ᶜ : Set V)) rfl⟩

/-- Every proper part of a ray-critical system has a colouring. -/
theorem RayCritical.part (C : RayCritical x) {v : V} (hv : v ∉ S) : ∃ c, IsColouring x S c := by
  obtain ⟨c, hc⟩ := C.deleted v
  exact ⟨c ∩ S, Set.inter_subset_right, fun a ha b hb => hc.not_orth a ha.1 b hb.1, fun T hT hS => by
    obtain ⟨i, hi⟩ := hc.meets T hT (fun i e => hv (e ▸ hS i))
    exact ⟨i, hi, hS i⟩⟩

/-- Every ray lies in a base. -/
theorem RayCritical.in_base (C : RayCritical x) (v : V) : ∃ T, IsBase x T ∧ ∃ i, T i = v := by
  by_contra hn
  push Not at hn
  obtain ⟨c, hc⟩ := C.deleted v
  exact C.uncolourable ⟨c, Set.subset_univ _, hc.not_orth, fun T hT _ => hc.meets T hT fun i => hn T hT i⟩

/-- Every ray of a base has a neighbour outside the base. -/
theorem RayCritical.third (C : RayCritical x) {T : Fin 3 → V} (hT : IsBase x T) (i : Fin 3) : ∃ w, Orth x (T i) w ∧ ∀ j, w ≠ T j := by
  by_contra hn
  push Not at hn
  obtain ⟨c, hc⟩ := C.deleted (T i)
  have hi : T i ∉ c := fun h => hc.subset h rfl
  by_cases h : ∃ j, T j ∈ c
  · -- another ray of the base is 1: the colouring is one of the whole system
    obtain ⟨j, hj⟩ := h
    refine C.uncolourable ⟨c, Set.subset_univ _, hc.not_orth, fun U hU _ => ?_⟩
    by_cases hU' : ∃ k, U k = T i
    · obtain ⟨k, hk⟩ := hU'
      -- the other two rays of `U` are the other two of `T`
      have inj := base_inj C.rays hU
      have h3 : ∀ m, ∃ l, U m = T l := fun m => by
        by_cases hm : m = k
        · exact ⟨i, by rw [hm, hk]⟩
        · exact hn (U m) (by rw [← hk]; exact hU k m (Ne.symm hm))
      choose l hl using h3
      have linj : Function.Injective l := fun a b e => inj (by rw [hl, hl, e])
      obtain ⟨m, hm⟩ := (Finite.injective_iff_surjective.1 linj) j
      exact ⟨m, by rw [hl, hm]; exact hj⟩
    · push Not at hU'
      exact hc.meets U hU hU'
  · -- otherwise the ray can be 1
    push Not at h
    refine C.uncolourable ⟨insert (T i) c, Set.subset_univ _, ?_, fun U hU _ => ?_⟩
    · have k : ∀ a ∈ c, ¬Orth x (T i) a := fun a ha o => by
        obtain ⟨j, hj⟩ := hn a o
        exact h j (hj ▸ ha)
      rintro a (rfl | ha) b (rfl | hb) hab o
      · exact hab rfl
      · exact k b hb o
      · exact k a ha (orth_symm o)
      · exact hc.not_orth a ha b hb hab o
    · by_cases hU' : ∃ k, U k = T i
      · obtain ⟨k, hk⟩ := hU'; exact ⟨k, Or.inl hk⟩
      · push Not at hU'
        obtain ⟨k, hk⟩ := hc.meets U hU hU'
        exact ⟨k, Or.inr hk⟩

/-! ### The rays `S` as a system of their own -/

theorem sub_rays (R : IsRays x) : IsRays fun a : S => x a :=
  ⟨fun a => R.ne_zero a, fun a b hab => R.not_parallel a b fun e => hab (Subtype.ext e)⟩

theorem colouring_up {c : Set S} (h : IsColouring (fun a : S => x a) Set.univ c) : IsColouring x S (Subtype.val '' c) := by
  refine ⟨by rintro _ ⟨a, -, rfl⟩; exact a.2, ?_, fun T hT hS => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact h.not_orth a ha b hb fun e => hab (congrArg _ e)
  · obtain ⟨i, hi⟩ := h.meets (fun i => ⟨T i, hS i⟩) (fun i j hij => hT i j hij) fun _ => trivial
    exact ⟨i, _, hi, rfl⟩

theorem colouring_down {c : Set V} (h : IsColouring x S c) : IsColouring (fun a : S => x a) Set.univ (Subtype.val ⁻¹' c) :=
  ⟨Set.subset_univ _, fun a ha b hb hab => h.not_orth a ha b hb fun e => hab (Subtype.ext e),
    fun T hT _ => h.meets (fun i => (T i).1) (fun i j hij => hT i j hij) fun i => (T i).2⟩

theorem forced_sub (a : S) : ForcedOneIn (fun a : S => x a) Set.univ a ↔ ForcedOneIn x S a.1 := by
  constructor
  · exact fun h => ⟨a.2, fun c hc => h.2 _ (colouring_down hc)⟩
  · refine fun h => ⟨trivial, fun c hc => ?_⟩
    obtain ⟨b, hb, e⟩ := h.2 _ (colouring_up hc)
    rwa [← Subtype.ext e]

theorem forced_image : {v | ForcedOneIn x S v} = Subtype.val '' {a : S | ForcedOneIn (fun a : S => x a) Set.univ a} := by
  ext v
  constructor
  · exact fun h => ⟨⟨v, h.1⟩, (forced_sub _).2 h, rfl⟩
  · rintro ⟨a, h, rfl⟩; exact (forced_sub a).1 h

theorem forced_count : {v | ForcedOneIn x S v}.ncard = {a : S | ForcedOneIn (fun a : S => x a) Set.univ a}.ncard := by
  rw [forced_image, Set.ncard_image_of_injective _ Subtype.val_injective]

theorem bases_count : (baseSets x S).ncard = (baseSets (fun a : S => x a) Set.univ).ncard := by
  have : baseSets x S = Set.image Subtype.val '' baseSets (fun a : S => x a) Set.univ := by
    ext B
    constructor
    · rintro ⟨T, hT, hS, rfl⟩
      exact ⟨_, ⟨fun i => ⟨T i, hS i⟩, fun i j hij => hT i j hij, fun _ => trivial, rfl⟩, by rw [← Set.range_comp]; rfl⟩
    · rintro ⟨_, ⟨T, hT, -, rfl⟩, rfl⟩
      exact ⟨fun i => (T i).1, fun i j hij => hT i j hij, fun i => (T i).2, by rw [← Set.range_comp]; rfl⟩
  rw [this, Set.ncard_image_of_injective _ (Set.image_injective.2 Subtype.val_injective)]

/-- 057zzw for a set of rays. -/
theorem AtMostThree057zzw.on (H : AtMostThree057zzw) [Fintype V] (R : IsRays x) (hS : S.ncard ≤ 24) (hc : ∃ c, IsColouring x S c) :
    {v | ForcedOneIn x S v}.ncard ≤ 3 := by
  classical
  obtain ⟨c, hc⟩ := hc
  rw [forced_count]
  exact H _ (sub_rays R) (by rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]) ⟨_, colouring_down hc⟩

/-- 057zzx for a set of rays. -/
theorem AtLeastSix057zzx.on (H : AtLeastSix057zzx) [Fintype V] (R : IsRays x) (hS : S.ncard ≤ 25) (hc : ∃ c, IsColouring x S c)
    (h4 : 4 ≤ {v | ForcedOneIn x S v}.ncard) : (∀ c, IsColouring x S c → 6 ≤ c.ncard) ∧ 11 ≤ (baseSets x S).ncard := by
  classical
  obtain ⟨c, hc⟩ := hc
  rw [forced_count] at h4
  obtain ⟨h1, h2⟩ := H _ (sub_rays R) (by rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]) ⟨_, colouring_down hc⟩ h4
  refine ⟨fun d hd => (h1 _ (colouring_down hd)).trans_eq ?_, by rwa [bases_count]⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, Subtype.image_preimage_coe, Set.inter_eq_right.2 hd.subset]

/-- 057zzg for a set of rays: forcing a one needs at least 24 rays. -/
theorem ZeroPossible057zzg.on (H : ZeroPossible057zzg) [Fintype V] (R : IsRays x) {v : V} (h : ForcedOneIn x S v) : 24 ≤ S.ncard := by
  classical
  by_contra hn
  obtain ⟨c, hc, hv⟩ := H _ (sub_rays (S := S) R) (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; omega) ⟨v, h.1⟩
  exact hv (((forced_sub ⟨v, h.1⟩).2 h).2 c hc)

end NoMatchingPartition
