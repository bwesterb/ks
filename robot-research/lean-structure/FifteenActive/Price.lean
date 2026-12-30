import FifteenActive.Main
import ThreeLoose.Statement

/-! # Active rays and the price of a forced 0 (`ZeroNeeds` of `ThreeLoose`)

Not in the text of 028.  A ray `v` is forced to 0 if no colouring has `v = 1`.  Then the rays are a
GHZ proof for `v`.  A *side ray* is a ray at a right angle to `v`.  With at most one side ray, a ray
of the set without `v` is forced to 0 already; so a smallest set has two side rays. -/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace FifteenActive

variable {Y : Type} {y : Y → E} {v : Y}

/-- `v` is 0 in every colouring (also when there is no colouring). -/
def Forced (y : Y → E) (v : Y) : Prop := ∀ c, IsColouring y Set.univ c → v ∉ c

theorem isColouring_of {c : Set Y} (hy : IsRays y)
    (h1 : ∀ a ∈ c, ∀ b ∈ c, a ≠ b → ⟪y a, y b⟫_ℝ ≠ 0) (h2 : ∀ t ∈ bases y, ∃ a ∈ t, a ∈ c) :
    IsColouring y Set.univ c := by
  classical
  refine ⟨fun _ _ => trivial, h1, fun T hT _ => ?_⟩
  have hinj : Function.Injective T := by
    intro i j e
    by_contra h
    have := hT i j h
    rw [Orth, e] at this
    exact hy.ne_zero _ (inner_self_eq_zero.1 this)
  obtain ⟨a, ha, hac⟩ := h2 (Finset.univ.image T) ⟨by
    rw [Finset.card_image_of_injective _ hinj]; simp, by
    intro a ha b hb hab
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    exact hT i j fun e => hab (by rw [e])⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
  exact ⟨i, hac⟩

theorem IsColouring.hits {c : Set Y} (h : IsColouring y Set.univ c) {t : Finset Y}
    (ht : t ∈ bases y) : ∃ a ∈ t, a ∈ c := by
  classical
  obtain ⟨h3, ho⟩ := ht
  obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.1 h3
  obtain ⟨i, hi⟩ := h.meets ![a, b, d] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact ho _ (by simp) _ (by simp) (by first | assumption | (apply Ne.symm; assumption)))
    (fun _ => trivial)
  exact ⟨_, by fin_cases i <;> simp, hi⟩

/-- A forced 0 gives a GHZ proof for its ray: the bases, and `v` alone as one more context. -/
theorem ghz_of_forced (hy : IsRays y) (hf : Forced y v) :
    IsGHZ y (y v) (bases y ∪ {{v}}) where
  state := hy.ne_zero v
  ne_zero := hy.ne_zero
  not_parallel := hy.not_parallel
  orth := by
    rintro t (ht | rfl)
    · exact ht.2
    · intro a ha b hb hab
      rw [Finset.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
  spans := by
    rintro t (ht | rfl)
    · exact mem_span_base hy.ne_zero ht _
    · exact Submodule.subset_span ⟨v, by simp, rfl⟩
  no_choice := by
    intro c hc
    by_contra hn
    push Not at hn
    obtain ⟨a, ha, hac⟩ := hn {v} (Or.inr rfl)
    rw [Finset.mem_singleton] at ha
    subst ha
    exact hf c (isColouring_of hy hc fun t ht => hn t (Or.inl ht)) hac

/-- **At most one side ray: a smaller forced 0.** -/
theorem smaller (hy : IsRays y) (hf : Forced y v)
    (h1 : ∀ a b, a ≠ v → b ≠ v → ⟪y a, y v⟫_ℝ = 0 → ⟪y b, y v⟫_ℝ = 0 → a = b) :
    ∃ z : {w // w ≠ v}, Forced (fun w : {w // w ≠ v} => y w.1) z := by
  classical
  set yz : {w // w ≠ v} → E := fun w => y w.1 with hyz
  have hz : IsRays yz := ⟨fun w => hy.ne_zero _, fun a b hab r =>
    hy.not_parallel _ _ (fun e => hab (Subtype.ext e)) r⟩
  -- a colouring of the rest contains a side ray
  have key : ∀ c, IsColouring yz Set.univ c → ∃ k ∈ c, ⟪y k.1, y v⟫_ℝ = 0 := by
    intro c hc
    by_contra hn
    push Not at hn
    refine hf {w | w = v ∨ ∃ h : w ≠ v, (⟨w, h⟩ : {w // w ≠ v}) ∈ c} (isColouring_of hy ?_ ?_)
      (Or.inl rfl)
    · rintro a (rfl | ⟨ha, hac⟩) b (rfl | ⟨hb, hbc⟩) hab
      · exact absurd rfl hab
      · rw [real_inner_comm]; exact hn _ hbc
      · exact hn _ hac
      · exact hc.not_orth _ hac _ hbc fun e => hab (congrArg Subtype.val e)
    · rintro t ⟨h3, ho⟩
      by_cases hvt : v ∈ t
      · exact ⟨v, hvt, Or.inl rfl⟩
      · have hb : t.subtype (fun w => w ≠ v) ∈ bases yz := by
          refine ⟨?_, fun a ha b hb hab => ho _ (Finset.mem_subtype.1 ha) _ (Finset.mem_subtype.1 hb)
            fun e => hab (Subtype.ext e)⟩
          rw [Finset.card_subtype, Finset.filter_true_of_mem, h3]
          rintro w hw rfl; exact hvt hw
        obtain ⟨a, ha, hac⟩ := IsColouring.hits hc hb
        exact ⟨a.1, Finset.mem_subtype.1 ha, Or.inr ⟨a.2, hac⟩⟩
  by_cases hex : ∃ c, IsColouring yz Set.univ c
  · obtain ⟨c, hc⟩ := hex
    obtain ⟨k, hkc, hk⟩ := key c hc
    have only : ∀ c, IsColouring yz Set.univ c → k ∈ c := by
      intro c hc
      obtain ⟨k', hk', h'⟩ := key c hc
      have : k' = k := Subtype.ext (h1 _ _ k'.2 k.2 h' hk)
      rwa [← this]
    -- `k` lies in a base of the rest
    by_cases hb : ∃ t ∈ bases yz, k ∈ t
    · obtain ⟨t, ht, hkt⟩ := hb
      obtain ⟨a, hat, hak⟩ : ∃ a ∈ t, a ≠ k := by
        by_contra hn
        push Not at hn
        have := Finset.card_le_card (fun a ha => Finset.mem_singleton.2 (hn a ha) : t ⊆ {k})
        rw [ht.1, Finset.card_singleton] at this
        omega
      exact ⟨a, fun c hc hac => hc.not_orth _ hac _ (only c hc) hak (ht.2 _ hat _ hkt hak)⟩
    · exfalso
      refine (only (c \ {k}) (isColouring_of hz ?_ ?_)).2 rfl
      · intro a ha b hb hab; exact hc.not_orth _ ha.1 _ hb.1 hab
      · intro t ht
        obtain ⟨a, ha, hac⟩ := IsColouring.hits hc ht
        exact ⟨a, ha, hac, by rintro rfl; exact hb ⟨t, ht, ha⟩⟩
  · by_cases hne : Nonempty {w // w ≠ v}
    · obtain ⟨z⟩ := hne
      exact ⟨z, fun c hc => absurd ⟨c, hc⟩ hex⟩
    · exfalso
      refine hex ⟨∅, isColouring_of hz (by simp) ?_⟩
      rintro t ⟨h3, -⟩
      obtain ⟨a, -⟩ := Finset.card_pos.1 (by omega : 0 < t.card)
      exact absurd ⟨a⟩ hne

/-- The side rays of `v`. -/
noncomputable def sides [Fintype Y] (y : Y → E) (v : Y) : Finset Y := by
  classical exact Finset.univ.filter fun w => w ≠ v ∧ ⟪y w, y v⟫_ℝ = 0

open Classical in
theorem card_eq [Fintype Y] (hy : IsRays y) (v : Y) :
    Fintype.card {w // Active y (y v) w} + (sides y v).card + 1 = Fintype.card Y := by
  have h := card_active_add_degree hy.not_parallel v
  have e : (orthGraph y).degree v = (sides y v).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w
    rw [SimpleGraph.mem_neighborFinset, orthGraph_adj, real_inner_comm]
    simp [sides, ne_comm]
  rw [← e]; exact h

open Classical in
/-- Induction: it is enough to look at a forced 0 with two side rays. -/
theorem zeroNeeds_of {N : ℕ} (h : ∀ (Y : Type) [Fintype Y] (y : Y → E) (v : Y), IsRays y → Forced y v →
    2 ≤ (sides y v).card → N ≤ Fintype.card Y) : ThreeLoose.ZeroNeeds N := by
  suffices H : ∀ (n : ℕ) (Y : Type) [Fintype Y] (y : Y → E) (v : Y), Fintype.card Y = n → IsRays y →
      Forced y v → N ≤ Fintype.card Y from fun Y _ y v hy hf => H _ Y y v rfl hy hf
  intro n
  induction n with
  | zero => intro Y _ y v h0; exact absurd h0 (Fintype.card_pos_iff.2 ⟨v⟩).ne'
  | succ n ih =>
    intro Y _ y v hn hy hf
    by_cases h2 : 2 ≤ (sides y v).card
    · exact h Y y v hy hf h2
    · obtain ⟨z, hz⟩ := smaller hy hf fun a b ha hb h1 h2' =>
        Finset.card_le_one.1 (show (sides y v).card ≤ 1 by omega) a (by simp [sides, ha, h1]) b
          (by simp [sides, hb, h2'])
      have hc : Fintype.card {w // w ≠ v} = n := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
      have := ih {w // w ≠ v} _ z hc ⟨fun w => hy.ne_zero _, fun a b hab r =>
        hy.not_parallel _ _ (fun e => hab (Subtype.ext e)) r⟩ hz
      omega

/-- At least `N` active rays for every GHZ proof: a forced 0 needs `N + 3` rays. -/
theorem zeroNeeds_of_atLeast {N : ℕ} (h : AtLeast N) : ThreeLoose.ZeroNeeds (N + 3) := by
  classical
  refine zeroNeeds_of fun Y _ y v hy hf h2 => ?_
  have h1 := h _ _ _ _ (ghz_of_forced hy hf).active fun w => w.2
  have h3 := card_eq hy v
  omega

open Classical in
/-- With exactly fifteen active rays there are four side rays, so at least twenty rays. -/
theorem four_sides [Fintype Y] (h : OnlyOne) (hy : IsRays y) (hf : Forced y v)
    (h15 : Fintype.card {w // Active y (y v) w} = 15) : 4 ≤ (sides y v).card := by
  have hg := (ghz_of_forced hy hf).active
  obtain ⟨l, hl, hP⟩ := h _ _ _ _ hg (fun w => w.2) h15
  have hC := contexts_unique hg hl hP
  obtain ⟨L, hL, rp, hrp, hp⟩ := hP.isExample
  -- the third ray of the base of a pair
  have side : ∀ k ∈ hors, ∃ w ∈ sides y v, ∃ r : ℝ, r ≠ 0 ∧ y w = r • L (ex k) := by
    intro k hk
    obtain ⟨i, hi, j, hj, hij, hpr, oi, oj⟩ : ∃ i ∈ actives, ∃ j ∈ actives, i ≠ j ∧
        ({i, j} : Finset ℕ) ∈ pairs ∧ oZ k i = true ∧ oZ k j = true := by
      revert k; decide +kernel
    have hinC : ({l i, l j} : Finset {w // Active y (y v) w}) ∈
        activeContexts y (y v) (bases y ∪ {{v}}) := by
      rw [hC]
      refine ⟨{i, j}, Finset.mem_union_right _ hpr, fun m hm => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact or_congr (hl.injOn.eq_iff hm hi) (hl.injOn.eq_iff hm hj)
    obtain ⟨t, ht, hnt, hm⟩ := hinC
    rcases ht with ⟨h3, ho⟩ | rfl
    swap
    · exact absurd (one_smul ℝ _).symm (hnt v (by simp) 1)
    have hit : (l i).1 ∈ t := (hm _).1 (by simp)
    have hjt : (l j).1 ∈ t := (hm _).1 (by simp)
    have hlij : (l i).1 ≠ (l j).1 := fun e => hij (hl.injOn hi hj (Subtype.ext e))
    obtain ⟨w, hwt, hw⟩ : ∃ w ∈ t, w ∉ ({(l i).1, (l j).1} : Finset Y) := by
      by_contra hn
      push Not at hn
      have := Finset.card_le_card hn
      have := Finset.card_le_two (a := (l i).1) (b := (l j).1)
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    have hwv : ⟪y w, y v⟫_ℝ = 0 := by
      by_contra hne
      have := (hm ⟨w, hne, hnt w hwt⟩).2 hwt
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with e | e
      · exact hw.1 (congrArg Subtype.val e)
      · exact hw.2 (congrArg Subtype.val e)
    refine ⟨w, by
      simp only [sides, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rintro rfl; exact hnt w hwt 1 (one_smul _ _).symm, hwv⟩, ?_⟩
    obtain ⟨r, -, e⟩ := hL i hi
    obtain ⟨s, -, e'⟩ := hL j hj
    obtain ⟨q, hq⟩ := perp_unique (hy.ne_zero _) (hy.ne_zero _) (ho _ hit _ hjt hlij)
      ((map_ne_zero_iff L L.injective).2 (ex_ne_zero (hors_lt hk)))
      (ho _ hwt _ hit hw.1) (ho _ hwt _ hjt hw.2)
      (by simp only at e; rw [e, real_inner_smul_right, L.inner_map_map, inner_ex_zero.2 oi, mul_zero])
      (by simp only at e'; rw [e', real_inner_smul_right, L.inner_map_map, inner_ex_zero.2 oj, mul_zero])
    exact ⟨q, by rintro rfl; exact hy.ne_zero w (by rw [hq, zero_smul]), hq⟩
  have : Nonempty Y := ⟨v⟩
  choose! f hf1 hf2 using side
  have hinj : Set.InjOn f (hors : Set ℕ) := by
    intro a ha b hb hab
    by_contra hne
    obtain ⟨r, hr, e⟩ := hf2 a ha
    obtain ⟨s, hs, e'⟩ := hf2 b hb
    refine ex_not_parallel (hors_lt ha) (hors_lt hb) hne (s⁻¹ * r) ?_
    apply L.injective
    rw [map_smul, mul_smul, eq_inv_smul_iff₀ hs, ← e', ← hab, e]
  calc 4 = hors.card := by decide
    _ = (hors.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card fun w hw => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hw; exact hf1 k hk

/-- The case that is missing: a forced 0 with exactly sixteen active and exactly two side rays,
nineteen rays in all. -/
def NoSixteenTwo : Prop :=
  ∀ (Y : Type) [Fintype Y] (y : Y → E) (v : Y) [Fintype {w // Active y (y v) w}], IsRays y →
    Forced y v → Fintype.card {w // Active y (y v) w} = 16 → (sides y v).card ≠ 2

/-- Given the enumeration, a forced 0 needs nineteen rays. -/
theorem zeroNeeds_19 (h : Enumeration) : ThreeLoose.ZeroNeeds 19 := by
  classical
  refine zeroNeeds_of fun Y _ y v hy hf h2 => ?_
  have h1 := h.1 _ _ _ _ (ghz_of_forced hy hf).active fun w => w.2
  have h3 := card_eq hy v
  by_cases h15 : Fintype.card {w // Active y (y v) w} = 15
  · have := four_sides h.2 hy hf h15; omega
  · omega

/-- **A forced 0 needs twenty rays**, given the enumeration and one more case (`NoSixteenTwo`). -/
theorem zeroNeeds_20 (h : Enumeration) (h' : NoSixteenTwo) : ThreeLoose.ZeroNeeds 20 := by
  classical
  refine zeroNeeds_of fun Y _ y v hy hf h2 => ?_
  have h1 := h.1 _ _ _ _ (ghz_of_forced hy hf).active fun w => w.2
  have h3 := card_eq hy v
  by_cases h15 : Fintype.card {w // Active y (y v) w} = 15
  · have := four_sides h.2 hy hf h15; omega
  · by_cases h16 : Fintype.card {w // Active y (y v) w} = 16
    · have := h' Y y v hy hf h16; omega
    · omega

end FifteenActive
