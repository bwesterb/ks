import FiveOnAPlane.Statement

/-! # Sets of rays off a plane that force a 1 into the plane

`n` is the normal.  A set `B` of rays off the plane (active rays) *blocks* if every set of rays of `B` without a right
angle misses a base inside `B`, or a pair at a right angle that a ray of the plane completes to a base.  These are the
"contradictory subsets" of math-model 053, section 1. -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive ThreeOnAPlane

namespace FiveOnAPlane

variable {Y : Type} {y : Y → E} {n : E}

/-- A requirement for "the plane is 0": a base, or a pair at a right angle that a ray of the plane completes. -/
def Req (y : Y → E) (n : E) (t : Finset Y) : Prop :=
  t ∈ bases y ∨ t.card = 2 ∧ (∀ a ∈ t, ∀ b ∈ t, a ≠ b → ⟪y a, y b⟫_ℝ = 0) ∧
    ∃ h ∈ plane y n, ∀ a ∈ t, ⟪y h, y a⟫_ℝ = 0

/-- `B` blocks: no set of rays of `B` without a right angle satisfies all requirements inside `B`. -/
def Blocks (y : Y → E) (n : E) (B : Set Y) : Prop :=
  ∀ c ⊆ B, (∀ a ∈ c, ∀ b ∈ c, a ≠ b → ⟪y a, y b⟫_ℝ ≠ 0) → ∃ t : Finset Y, (t : Set Y) ⊆ B ∧ Req y n t ∧ ∀ a ∈ t, a ∉ c

/-- Two rays of the plane at a right angle, and a ray at a right angle to both: it is on the normal. -/
theorem third_pole (hy : IsRays y) (hn : n ≠ 0) {h a b : Y} (h1 : ⟪n, y h⟫_ℝ = 0) (h2 : ⟪n, y a⟫_ℝ = 0)
    (ha : ⟪y h, y a⟫_ℝ = 0) (b1 : ⟪y b, y h⟫_ℝ = 0) (b2 : ⟪y b, y a⟫_ℝ = 0) : Dir (y b) n :=
  dir_perp (hy.ne_zero h) (hy.ne_zero a) ha (hy.ne_zero b) hn b1 b2 h1 h2

/-- Not active: in the plane, or on the normal. -/
theorem not_active {w : Y} (hy : IsRays y) (h : ¬Active y n w) : w ∈ plane y n ∨ Dir (y w) n := by
  simp only [Active, not_and_or, not_not, not_forall] at h
  rcases h with h | ⟨r, h⟩
  · exact Or.inl (symm0 h)
  · exact Or.inr ⟨r, by rintro rfl; exact hy.ne_zero w (by rw [h, zero_smul]), h⟩

theorem not_active_pole {w : Y} (h : Dir (y w) n) : ¬Active y n w := fun ha => by
  obtain ⟨r, -, e⟩ := h; exact ha.2 r e

theorem not_active_plane {w : Y} (h : w ∈ plane y n) : ¬Active y n w := fun ha => ha.1 (symm0 h)

theorem pole_plane {w : Y} (hn : n ≠ 0) (h : Dir (y w) n) : w ∉ plane y n := fun hw => by
  have hw : ⟪n, y w⟫_ℝ = 0 := hw
  exact hn (inner_self_eq_zero.1 (((Dir.refl n).inner h).1 hw))

/-- A base with a ray `h` of the plane and no ray on the normal: the two others are active. -/
theorem two_active (hy : IsRays y) (hn : n ≠ 0) {h a b : Y} (hh : h ∈ plane y n) (ha : ⟪y h, y a⟫_ℝ = 0)
    (hb : ⟪y h, y b⟫_ℝ = 0) (hab : ⟪y a, y b⟫_ℝ = 0) (pa : ¬Dir (y a) n) (pb : ¬Dir (y b) n) :
    Active y n a ∧ Active y n b := by
  constructor
  · by_contra hc
    rcases not_active hy hc with h1 | h1
    exacts [pb (third_pole hy hn hh h1 ha (symm0 hb) (symm0 hab)), pa h1]
  · by_contra hc
    rcases not_active hy hc with h1 | h1
    exacts [pa (third_pole hy hn hh h1 hb (symm0 ha) hab), pb h1]

/-- **If the plane cannot be 0, the active rays block.** -/
theorem blocks_active (hy : IsRays y) (hn : n ≠ 0) (hz : ¬CanBeZero y (plane y n)) : Blocks y n {w | Active y n w} := by
  classical
  intro c hcA hc
  by_contra hno
  push Not at hno
  refine hz ⟨c ∪ {w | Dir (y w) n}, isColouring_of hy ?_ ?_, ?_⟩
  · rintro a (ha | ha) b (hb | hb) hab
    · exact hc a ha b hb hab
    · intro h; exact (hcA ha).1 (((Dir.refl _).inner hb).1 h)
    · intro h; exact (hcA hb).1 (symm0 ((ha.inner (Dir.refl _)).1 h))
    · exact absurd (not_dir hy.not_parallel (ha.trans hb.symm)).symm hab
  · intro t ht
    by_cases hp : ∃ w ∈ t, Dir (y w) n
    · obtain ⟨w, hw, hd⟩ := hp; exact ⟨w, hw, Or.inr hd⟩
    push Not at hp
    by_cases ha : ∀ w ∈ t, Active y n w
    · obtain ⟨a, h1, h2⟩ := hno t (fun w hw => ha w hw) (Or.inl ht); exact ⟨a, h1, Or.inl h2⟩
    push Not at ha
    obtain ⟨h, hht, hna⟩ := ha
    have hh := (not_active hy hna).resolve_right (hp h hht)
    obtain ⟨a, b, hab, e⟩ := Finset.card_eq_two.1 (show (t.erase h).card = 2 by rw [Finset.card_erase_of_mem hht, ht.1])
    have ma : a ∈ t.erase h := by rw [e]; simp
    have mb : b ∈ t.erase h := by rw [e]; simp
    obtain ⟨na, ma⟩ := Finset.mem_erase.1 ma
    obtain ⟨nb, mb⟩ := Finset.mem_erase.1 mb
    have oa := ht.2 h hht a ma na.symm
    have ob := ht.2 h hht b mb nb.symm
    obtain ⟨Aa, Ab⟩ := two_active hy hn hh oa ob (ht.2 a ma b mb hab) (hp a ma) (hp b mb)
    obtain ⟨w, hw, hwc⟩ := hno {a, b} (by
      intro w hw; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl; exacts [Aa, Ab]) (Or.inr ⟨Finset.card_pair hab, fun u hu v hv => ht.2 u (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption) v (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption), h, hh, by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption⟩)
    refine ⟨w, ?_, Or.inl hwc⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
  · rintro w hw (hc' | hc')
    exacts [not_active_plane hw (hcA hc'), pole_plane hn hc' hw]

/-- The requirements inside `B`, as contexts on the rays of `B`. -/
def reqs (y : Y → E) (n : E) (B : Set Y) : Set (Finset B) := {t | Req y n (t.map (Function.Embedding.subtype _))}

theorem ghz_of_blocks (hy : IsRays y) (hn : n ≠ 0) {B : Set Y} (h : Blocks y n B) :
    IsGHZ (fun w : B => y w) n (reqs y n B) where
  state := hn
  ne_zero w := hy.ne_zero _
  not_parallel v w hvw r := hy.not_parallel _ _ (fun e => hvw (Subtype.ext e)) r
  orth := by
    intro t ht a ha b hb hab
    have k : ∀ a ∈ t, (a : Y) ∈ t.map (Function.Embedding.subtype _) := fun a ha => Finset.mem_map_of_mem _ ha
    rcases ht with ht | ht
    exacts [ht.2 _ (k a ha) _ (k b hb) fun e => hab (Subtype.ext e), ht.2.1 _ (k a ha) _ (k b hb) fun e => hab (Subtype.ext e)]
  spans := by
    classical
    intro t ht
    have e : (fun w : B => y w) '' (t : Set B) = y '' ((t.map (Function.Embedding.subtype _) : Finset Y) : Set Y) := by
      rw [Finset.coe_map, Set.image_image]; rfl
    rw [e]
    rcases ht with ht | ⟨h2, ho, h, hh, hh'⟩
    · exact mem_span_base hy.ne_zero ht n
    · obtain ⟨a, b, hab, e⟩ := Finset.card_eq_two.1 h2
      rw [e] at ho hh' ⊢
      rw [Finset.coe_insert, Finset.coe_singleton, Set.image_pair]
      obtain ⟨r, s, e⟩ := mem_span_pair (hy.ne_zero a) (hy.ne_zero b) (hy.ne_zero h) (ho a (by simp) b (by simp) hab)
        (hh' a (by simp)) (hh' b (by simp)) (symm0 hh)
      exact Submodule.mem_span_pair.2 ⟨r, s, e.symm⟩
  no_choice := by
    intro c hc
    obtain ⟨t, htB, ht, hm⟩ := h (Subtype.val '' c) (by rintro _ ⟨a, -, rfl⟩; exact a.2) (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab; exact hc a ha b hb fun e => hab (congrArg _ e))
    classical
    refine ⟨t.subtype (· ∈ B), ?_, fun a ha hac => hm a.1 (Finset.mem_subtype.1 ha) ⟨a, hac, rfl⟩⟩
    change Req y n _
    rwa [Finset.subtype_map_of_mem fun x hx => htB hx]

/-- If a ray can be left out of the contexts, it can be left out of `B`. -/
theorem blocks_without (B : Set Y) (w : B)
    (h : IsGHZ (fun u : {u // u ≠ w} => y u.1) n (without (reqs y n B) w)) : Blocks y n (B \ {w.1}) := by
  classical
  intro c hcB hc
  obtain ⟨t', ⟨t, ht, hwt, hm⟩, hmiss⟩ := h.no_choice {u | (u.1 : Y) ∈ c} fun a ha b hb hab =>
    hc _ ha _ hb fun e => hab (Subtype.ext (Subtype.ext e))
  refine ⟨t.map (Function.Embedding.subtype _), ?_, ht, ?_⟩
  · intro a ha
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha)
    exact ⟨a.2, fun e => hwt (by rwa [← Subtype.ext e])⟩
  · intro a ha
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
    exact hmiss ⟨a', fun e => hwt (e ▸ ha')⟩ ((hm _).2 ha')

/-- **A smallest blocking set.** -/
theorem exists_least [Fintype Y] (hy : IsRays y) (hn : n ≠ 0) (hz : ¬CanBeZero y (plane y n)) :
    ∃ B : Finset Y, (∀ w ∈ B, Active y n w) ∧ Blocks y n B ∧ ∀ w ∈ B, ¬Blocks y n ((B : Set Y) \ {w}) := by
  classical
  let F : Finset (Finset Y) := Finset.univ.filter fun B => (∀ w ∈ B, Active y n w) ∧ Blocks y n B
  have hF : F.Nonempty := ⟨Finset.univ.filter fun w => Active y n w, by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, imp_self, implies_true]
    simpa using blocks_active hy hn hz⟩
  obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image F Finset.card hF
  simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hB hmin
  refine ⟨B, hB.1, hB.2, fun w hw h => ?_⟩
  have := hmin (B.erase w) ⟨fun u hu => hB.1 u (Finset.mem_of_mem_erase hu), by rwa [Finset.coe_erase]⟩
  rw [Finset.card_erase_of_mem hw] at this
  have := Finset.card_pos.2 ⟨w, hw⟩
  omega

/-- What a smallest blocking set gives for the searches. -/
theorem least_minimal (hy : IsRays y) (hn : n ≠ 0) {B : Finset Y} (hA : ∀ w ∈ B, Active y n w)
    (hB : Blocks y n B) (hm : ∀ w ∈ B, ¬Blocks y n ((B : Set Y) \ {w})) :
    IsGHZ (fun w : (B : Set Y) => y w) n (reqs y n B) ∧ (∀ w, Active (fun w : (B : Set Y) => y w) n w) ∧
      bases (fun w : (B : Set Y) => y w) ⊆ reqs y n B ∧
      ∀ w, ¬IsGHZ (fun u : {u : (B : Set Y) // u ≠ w} => y u.1) n (without (reqs y n B) w) := by
  refine ⟨ghz_of_blocks hy hn hB, fun w => hA w w.2, fun t ht => Or.inl ⟨by rw [Finset.card_map, ht.1], ?_⟩, fun w h =>
    hm w w.2 (blocks_without _ w h)⟩
  intro a ha b hb hab
  obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
  obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
  exact ht.2 a' ha' b' hb' fun e => hab (congrArg _ e)

end FiveOnAPlane
