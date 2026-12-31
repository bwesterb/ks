import FiveMoreRays.Reduce
import ThreeOnAPlane.Main

/-! # What the extension theorems say about a forced one (051h, first page; 051i, "Proof of the consequence") -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive ThreeOnAPlane

namespace FiveMoreRays

variable {Y : Type} {y : Y → E}

/-! ### Subsystems as systems -/

/-- The rays of `T` as a system of its own. -/
abbrev part (y : Y → E) (T : Set Y) : T → E := fun w => y w

lemma part_rays (hy : IsRays y) (T : Set Y) : IsRays (part y T) :=
  ⟨fun w => hy.ne_zero w, fun v w hvw r => hy.not_parallel v w (fun e => hvw (Subtype.ext e)) r⟩

lemma part_col {T : Set Y} {c : Set T} (h : IsColouring (part y T) Set.univ c) : IsColouring y T (Subtype.val '' c) := by
  obtain ⟨-, h2, h3⟩ := isCol_iff.1 h
  refine isCol_iff.2 ⟨by rintro _ ⟨w, -, rfl⟩; exact w.2, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact h2 a ha b hb fun e => hab (e ▸ rfl)
  · intro a ha b hb d hd o1 o2 o3
    rcases h3 ⟨a, ha⟩ trivial ⟨b, hb⟩ trivial ⟨d, hd⟩ trivial o1 o2 o3 with h | h | h
    exacts [Or.inl ⟨_, h, rfl⟩, Or.inr (Or.inl ⟨_, h, rfl⟩), Or.inr (Or.inr ⟨_, h, rfl⟩)]

lemma part_copy {T : Set Y} {n : ℕ} {X : ℕ → E} {l : ℕ → T} (h : HasCopy (part y T) n X l) : HasCopy y n X fun i => (l i : Y) :=
  ⟨fun _ hi _ hj e => h.1 hi hj (Subtype.ext e), h.2⟩

lemma part_card [Fintype Y] (T : Set Y) [Fintype T] : Fintype.card T = T.ncard := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- A restored ray: if all neighbours of `v` in `T` can be 0 together without `v`, then `v` can be 1. -/
lemma forced_blocks {T : Set Y} {v : Y} (hf : ForcedIn y T v) (hv : v ∈ T) :
    ¬CanBeZero (part y (T \ {v})) (plane (part y (T \ {v})) (y v)) := by
  rintro ⟨c, hc, h0⟩
  have hc' := part_col hc
  have hz : ∀ t ∈ (Subtype.val '' c : Set Y), ¬Orth y v t := by
    rintro _ ⟨t, ht, rfl⟩ o
    exact h0 t o ht
  have := extend (M := T) Set.sdiff_subset hc' (I := {v}) (by intro x hx; obtain rfl : x = v := hx; exact ⟨hv, fun h => h.2 rfl⟩)
    (by rintro _ rfl; exact hz) (by rintro _ rfl _ rfl h; exact absurd rfl h) (by
      rintro a ⟨ha, ha'⟩ b hb d hd o1 o2 o3
      have : a = v := by by_contra h; exact ha' ⟨ha, h⟩
      exact Or.inl (Or.inr this))
  exact hf _ this (Or.inr rfl)

section
variable [Fintype Y] (hy : IsRays y) {u : Y} (hu : ForcedOne.AlwaysOne y u)
include hy hu

omit [Fintype Y] hy in
lemma no_free (h : ∀ u, ∃ c, IsColouring y Set.univ c ∧ u ∉ c) : False := by
  obtain ⟨c, hc, h'⟩ := h u; exact h' (hu c hc)

/-- **051h, consequence.**  A system of at most 25 rays that forces a one does not force a 0 on any subset of at most twenty rays. -/
theorem not_forced_twenty (hA : StaysFree 5 20 ex) (hs : Searches) (hc : Fintype.card Y ≤ 25) {T : Set Y} (hT : T.ncard ≤ 20) {v : Y}
    (hv : v ∈ T) : ¬ForcedIn y T v := by
  classical
  intro hf
  have hF : Forced (part y T) ⟨v, hv⟩ := fun c hc h => hf _ (part_col hc) ⟨_, h, rfl⟩
  obtain ⟨-, ht⟩ := forced_unique hs (part_rays hy T) (by rw [part_card]; exact hT) hF
  obtain ⟨l, -, hl⟩ := ThreeOnAPlane.IsTwenty.hasCopy ht
  exact no_free hu (hA Y y _ hy (part_copy ⟨hl.1.injOn, hl.2⟩) hc)

/-- **051i, consequence.**  If 051f holds, a system of at most 25 rays that forces a one does not force a 0 on any subset of at most
21 rays. -/
theorem not_forced_twentyone (hA : StaysFree 5 20 ex) (hB : StaysFree 5 20 TwoZeros.vec20) (hC : StaysFree 5 20 exB) (hs : Searches)
    (h2 : OnlyOneTwoZeros) (hc : Fintype.card Y ≤ 25) {T : Set Y} (hT : T.ncard ≤ 21) {v : Y} (hv : v ∈ T) : ¬ForcedIn y T v := by
  classical
  intro hf
  set R : Set Y := T \ {v} with hR
  have hRc : Fintype.card R ≤ 20 := by
    rw [part_card, hR, Set.ncard_sdiff_singleton_of_mem hv]; omega
  have hn := hy.ne_zero v
  have hb := forced_blocks hf hv
  have hrays := part_rays hy R
  obtain ⟨S, hS, hi, -⟩ := (detects hs hrays hRc hn hb).exists
  rcases sizes hs hrays hRc hn hS hi with e | e | e
  · have h20 := two_marked hs hrays hRc hn hS hi e
    obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.1 e
    obtain ⟨l, hl⟩ := h2 R (part y R) a b hrays h20 hab (by
      intro c hc'
      by_contra hh
      push Not at hh
      exact hi.blocks ⟨c, hc', by rintro w (rfl | rfl); exacts [hh.1, hh.2]⟩)
    exact no_free hu (hB Y y _ hy (part_copy hl) hc)
  · obtain ⟨-, -, -, l, hl, -⟩ := three_marked hs hrays hRc hn hS hi e
    exact no_free hu (hC Y y _ hy (part_copy ⟨hl.1.injOn, hl.2⟩) hc)
  · obtain ⟨-, -, l, hl, rfl⟩ := four_marked hs hrays hRc hn hS hi e
    -- with `v` back these are the twenty rays with a forced 0
    obtain ⟨hinj, L, hL⟩ := hl
    let l' : ℕ → Y := fun i => if i = 19 then v else l i
    have l19 : l' 19 = v := by simp [l']
    have lo : ∀ i < 19, l' i = l i := fun i hi => by have : i ≠ 19 := by omega
                                                     simp [l', this]
    have o8 : ⟪y v, y (l 8)⟫_ℝ = 0 := hS ⟨8, by decide, rfl⟩
    have o10 : ⟪y v, y (l 10)⟫_ℝ = 0 := hS ⟨10, by decide, rfl⟩
    have e8 : ⟪ex 19, ex 8⟫_ℝ = 0 := inner_ex_zero.2 (by decide +kernel)
    have e10 : ⟪ex 19, ex 10⟫_ℝ = 0 := inner_ex_zero.2 (by decide +kernel)
    obtain ⟨r8, s8, q8⟩ := hL 8 (by norm_num)
    obtain ⟨r10, s10, q10⟩ := hL 10 (by norm_num)
    have q8 : y (l 8) = r8 • L (ex 8) := q8
    have q10 : y (l 10) = r10 • L (ex 10) := q10
    have n19 : L (ex 19) ≠ 0 := fun h => ex_ne_zero (i := 19) (by norm_num) (by simpa using h)
    have p8 : ⟪L (ex 19), y (l 8)⟫_ℝ = 0 := by
      rw [q8, real_inner_smul_right, LinearIsometryEquiv.inner_map_map, e8, mul_zero]
    have p10 : ⟪L (ex 19), y (l 10)⟫_ℝ = 0 := by
      rw [q10, real_inner_smul_right, LinearIsometryEquiv.inner_map_map, e10, mul_zero]
    have hne : (l 8 : Y) ≠ l 10 := fun e => by
      have := hinj (show 8 < 19 by norm_num) (show 10 < 19 by norm_num) (Subtype.ext e); omega
    obtain ⟨r, hr⟩ := BowTies.perp_unique (hy.ne_zero (l 8)) n19 (hy.not_parallel _ _ hne) p8 p10 o8 o10
    have hr0 : r ≠ 0 := by rintro rfl; exact hn (by rw [hr, zero_smul])
    refine no_free hu (hA Y y l' hy ⟨?_, L, ?_⟩ hc)
    · intro i hi j hj e
      have hi : i < 20 := hi
      have hj : j < 20 := hj
      by_cases i19 : i = 19
      · by_cases j19 : j = 19
        · omega
        · rw [i19, l19, lo j (by omega)] at e
          exact absurd e.symm (l j).2.2
      · by_cases j19 : j = 19
        · rw [j19, l19, lo i (by omega)] at e
          exact absurd e (l i).2.2
        · rw [lo i (by omega), lo j (by omega)] at e
          exact hinj (show i < 19 by omega) (show j < 19 by omega) (Subtype.ext e)
    · intro i hi
      by_cases i19 : i = 19
      · subst i19; exact ⟨r, hr0, by rw [l19]; exact hr⟩
      · obtain ⟨s, hs, e⟩ := hL i (by omega)
        exact ⟨s, hs, by rw [lo i (by omega)]; exact e⟩

/-- **Every neighbour of a forced one needs at least 22 rays to force its 0** (051i), on at most 25 rays. -/
theorem neighbour_needs (hA : StaysFree 5 20 ex) (hB : StaysFree 5 20 TwoZeros.vec20) (hC : StaysFree 5 20 exB) (hs : Searches)
    (h2 : OnlyOneTwoZeros) (hc : Fintype.card Y ≤ 25) {v : Y} (ho : Orth y v u) : ForcedIn y Set.univ v ∧
      ∀ T : Set Y, v ∈ T → ForcedIn y T v → 22 ≤ T.ncard := by
  refine ⟨fun c hc hv => hc.not_orth v hv u (hu c hc) (one' hy ho) ho, fun T hv hf => ?_⟩
  by_contra hh
  exact not_forced_twentyone hy hu hA hB hC hs h2 hc (by omega) hv hf

end

/-! ### An arbitrary plane -/

/-- One more ray `n`. -/
def more (y : Y → E) (n : E) : Option Y → E := fun o => o.elim n y

lemma more_rays (hy : IsRays y) {n : E} (hn : n ≠ 0) (hno : ∀ j, ¬∃ r : ℝ, y j = r • n) : IsRays (more y n) := by
  refine ⟨by rintro (_ | j); exacts [hn, hy.ne_zero j], ?_⟩
  rintro (_ | v) (_ | w) hvw r
  · exact absurd rfl hvw
  · exact fun e => hno w ⟨r, e⟩
  · intro e
    have e : n = r • y v := e
    have hr : r ≠ 0 := by rintro rfl; exact hn (by rw [e, zero_smul])
    exact hno v ⟨r⁻¹, by rw [e, smul_smul, inv_mul_cancel₀ hr, one_smul]⟩
  · exact hy.not_parallel v w (fun e => hvw (e ▸ rfl)) r

/-- The old part of a colouring. -/
lemma more_col {n : E} {T : Set (Option Y)} {c : Set (Option Y)} (h : IsColouring (more y n) T c) :
    IsColouring y (some ⁻¹' T) (some ⁻¹' c) := by
  obtain ⟨h1, h2, h3⟩ := isCol_iff.1 h
  exact isCol_iff.2 ⟨fun x hx => h1 hx, fun a ha b hb hab => h2 _ ha _ hb fun e => hab (Option.some.inj e),
    fun a ha b hb d hd o1 o2 o3 => h3 _ ha _ hb _ hd o1 o2 o3⟩

/-- **051i, an arbitrary plane.**  If 051f holds and `y` has at most 24 rays and forces a one, then for every plane (its normal `n` need
not be a ray) and every subset `T` of at most twenty rays, all rays of `T` in the plane can be 0 together. -/
theorem plane_free [Fintype Y] (hy : IsRays y) {u : Y} (hu : ForcedOne.AlwaysOne y u) (hA : StaysFree 5 20 ex)
    (hB : StaysFree 5 20 TwoZeros.vec20) (hC : StaysFree 5 20 exB) (hs : Searches) (h2 : OnlyOneTwoZeros) (hc : Fintype.card Y ≤ 24)
    {n : E} (hn : n ≠ 0) {T : Set Y} (hT : T.ncard ≤ 20) : ∃ c, IsColouring y T c ∧ ∀ w ∈ T, ⟪n, y w⟫_ℝ = 0 → w ∉ c := by
  classical
  by_contra hno
  push Not at hno
  by_cases hp : ∃ j, ∃ r : ℝ, y j = r • n
  · -- the normal is a ray `j`
    obtain ⟨j, r, e⟩ := hp
    refine not_forced_twentyone hy hu hA hB hC hs h2 (by omega) (T := insert j T) ((Set.ncard_insert_le j T).trans (by omega))
      (Set.mem_insert _ _) fun c hc' hj => ?_
    obtain ⟨k1, k2, k3⟩ := isCol_iff.1 hc'
    have hcT : IsColouring y T (c ∩ T) := isCol_iff.2 ⟨Set.inter_subset_right, fun a ha b hb => k2 a ha.1 b hb.1,
      fun a ha b hb d hd o1 o2 o3 => by
        rcases k3 a (Or.inr ha) b (Or.inr hb) d (Or.inr hd) o1 o2 o3 with h | h | h
        exacts [Or.inl ⟨h, ha⟩, Or.inr (Or.inl ⟨h, hb⟩), Or.inr (Or.inr ⟨h, hd⟩)]⟩
    obtain ⟨w, hw, o, hwc⟩ := hno _ hcT
    have o' : Orth y j w := by unfold Orth; rw [e, real_inner_smul_left, o, mul_zero]
    exact k2 j hj w hwc.1 (one' hy o') o'
  · -- the normal is added
    have hno' : ∀ j, ¬∃ r : ℝ, y j = r • n := fun j h => hp ⟨j, h⟩
    have hz := more_rays hy hn hno'
    have hu' : ForcedOne.AlwaysOne (more y n) (some u) := fun c hc => hu _ (more_col (T := Set.univ) hc)
    refine not_forced_twentyone hz hu' hA hB hC hs h2 (by rw [Fintype.card_option]; omega) (T := insert none (some '' T))
      ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_image_of_injective _ (Option.some_injective _)]; omega)) (v := none)
      (Set.mem_insert _ _) fun c hc' hj => ?_
    have hcT := more_col hc'
    have eT : (some ⁻¹' (insert none (some '' T)) : Set Y) = T := by ext x; simp
    rw [eT] at hcT
    obtain ⟨w, hw, o, hwc⟩ := hno _ hcT
    exact hc'.not_orth none hj (some w) hwc (by simp) o

end FiveMoreRays
