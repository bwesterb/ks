import CommonMate.Sum
import TwoThreefold.System
import NineRequired.Main

/-!
# All neighbours of a ray in three bases private (math-model 056y, section 5), and the end of the example in section 3

The text calls section 5 "using the earlier computer-assisted bounds".  Of these, 027c (`NineRequired`), the consequence of 057c that is
used, 024d (`FiveUntouched`, by `TwoThreefold.load_bound`) and the consequence of 058 section 4 are theorems here: no hypothesis is left.
-/

open scoped InnerProductSpace
open Classical BowTies TwoThreefold
open TriangleRules hiding sg sg_sq sg_ne
open QuadrantSwitches (CannotBeZero ks_cannotBeZero allBases untouched mult meeting)

namespace CommonMate

variable {V : Type} [Fintype V] {x : V → E} {o v y z w u : V}

local notation "G" => orthGraph x

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-! ### The example of section 3, last step -/

/-- **On at most thirty rays**: in the example (`T = 12`, `r(v) = r(z) = 3`, `v`, `y` mates with base `{v, y, w}`, `z`, `y` extra,
`k(v) = 3`) both `w` and `y` are private, and `y` has a second extra neighbour, also private. -/
theorem twelve_example_private (h : IsKS x) (h30 : Fintype.card V ≤ 30) (h12 : (bases G).card = 12) (hz : Act G v z) (hv3 : mul G v = 3)
    (hz3 : mul G z = 3) (hB : {v, y, w} ∈ bases G) (zy : Extra G z y) (k : load G v = 3) :
    mul G w = 1 ∧ mul G y = 1 ∧ ∃ u, u ≠ z ∧ Extra G y u ∧ mul G u = 1 := by
  obtain ⟨vy, vw, yw⟩ := triad hB
  have hx := (ks_cannotBeZero h v).1
  have a := (twelve_example h h12 hz hv3 hz3 hB zy).2.2.2 k
  have b := load_bound h h30 y
  have m1 := together_mul (tog hB (by simp) (by simp) : Together G v w)
  have m2 := together_mul (tog hB (by simp) (by simp) : Together G v y)
  have y1 : mul G y = 1 := by omega
  have e : both G v z = 1 := by
    rw [(both_eq hx hz).2 y vy zy.1, if_pos (tog hB (by simp) (by simp)), if_neg zy.2]
  obtain ⟨-, ⟨u, a1, a2, a3, a4, a5, -⟩, -⟩ := equality_mate hx (ks_cannotBeZero h v).2 hz hB zy.1 ((tight_iff hx).2 (by omega))
  have nt : ¬Together G y u := by
    rintro ⟨s, hs, h1, h2⟩
    have := Finset.card_le_one.1 (show (Finset.filter (fun t => y ∈ t) (bases G)).card ≤ 1 from y1.le) s
      (Finset.mem_filter.2 ⟨hs, h1⟩) _ (Finset.mem_filter.2 ⟨hB, by simp⟩)
    rw [this] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with q | q | q
    exacts [a2 q, a1.ne' q, a3 q]
  exact ⟨by omega, y1, u, a4, ⟨a1, nt⟩, (a5.resolve_left fun q => nt q.1).2⟩

/-! ### Nine bases force nothing to 1 -/

/-- A choice of 1s without a right angle. -/
def Free (x : V → E) (c : Set V) : Prop := ∀ u ∈ c, ∀ w ∈ c, ¬(orthGraph x).Adj u w

/-- **At most nine bases can be coloured with a given ray at 0** (the part of 057c that is used; from 027c: at most eight bases never
force a zero). -/
theorem nine_zero (hx : IsRays x) {F : Finset (Finset V)} (hF : F ⊆ bases G) (h9 : F.card ≤ 9) (p : V) :
    ∃ c, Free x c ∧ p ∉ c ∧ ∀ t ∈ F, ∃ u ∈ t, u ∈ c := by
  -- a ray `h ≠ p` of a base `t`, joined to `p` if `p` is in a base at all
  have main : ∀ t ∈ F, ∀ h ∈ t, ∃ c, Free x c ∧ h ∈ c ∧ ∀ t ∈ F, ∃ u ∈ t, u ∈ c := by
    intro t ht h hh
    have c8 : (F.filter fun s => h ∉ s).card ≤ 8 := by
      have := Finset.card_filter_add_card_filter_not (s := F) (fun s => h ∈ s)
      have : 0 < (F.filter fun s => h ∈ s).card := Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hh⟩⟩
      omega
    obtain ⟨c, h1, h2, h3⟩ := NineRequired.exists_choice (x := x) ⟨hx.ne_zero, hx.not_parallel⟩ (v := h)
      (F := F.filter fun s => h ∉ s) (fun s hs =>
        ⟨SimpleGraph.mem_cliqueFinset_iff.1 (hF (Finset.mem_filter.1 hs).1), (Finset.mem_filter.1 hs).2⟩) c8
    refine ⟨c, fun u hu w hw a => h1 u hu w hw a.1 a.2, h2, fun s hs => ?_⟩
    by_cases q : h ∈ s
    exacts [⟨h, q, h2⟩, h3 s (Finset.mem_filter.2 ⟨hs, q⟩)]
  by_cases a : ∃ t ∈ F, p ∈ t
  · obtain ⟨t, ht, hp⟩ := a
    obtain ⟨h, hh, n, -⟩ := third (hF ht) p p
    obtain ⟨c, h1, h2, h3⟩ := main t ht h hh
    exact ⟨c, h1, fun q => h1 p q h h2 ((mem_bases.1 (hF ht)).1 p hp h hh n.symm), h3⟩
  · push Not at a
    rcases F.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
    · exact ⟨∅, by simp [Free], by simp, by simp⟩
    obtain ⟨h, hh, -, -⟩ := third (hF ht) p p
    obtain ⟨c, h1, -, h3⟩ := main t ht h hh
    refine ⟨c \ {p}, fun u hu w hw => h1 u hu.1 w hw.1, fun q => q.2 rfl, fun t ht => ?_⟩
    obtain ⟨u, h1, h2⟩ := h3 t ht
    exact ⟨u, h1, h2, fun q => a t ht (Set.mem_singleton_iff.1 q ▸ h1)⟩

/-- A Kochen-Specker system has no colouring, in terms of the graph. -/
lemma no_colouring (h : IsKS x) {c : Set V} (hc : Free x c) (hm : ∀ t ∈ bases G, ∃ u ∈ t, u ∈ c) : False := by
  obtain ⟨t, ht, h1⟩ := unc h c (fun v hv w hw a => hc v hv w hw a)
  obtain ⟨u, h2, h3⟩ := hm t ht
  exact h1 u h2 h3

/-- **At most `T - 10` neighbours of `o` can be dropped at once** (from 058, section 4): private extra neighbours of `o` without a further
extra neighbour.  At twelve bases: at most two. -/
theorem drop_private (h : IsKS x) (o : V) {S : Finset V} (hS : ∀ p ∈ S, Extra G o p ∧ mul G p = 1 ∧ ∀ q, Extra G p q → q = o) :
    S.card + 10 ≤ (bases G).card := by
  by_contra hc
  have hx := (ks_cannotBeZero h o).1
  -- the base of a member
  have key : ∀ p ∈ S, ∃ b, b ∈ bases G ∧ p ∈ b ∧ ∀ s ∈ bases G, p ∈ s → s = b := by
    intro p hp
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (hS p hp).2.1
    have mb : ∀ s, s ∈ bases G ∧ p ∈ s ↔ s = b := fun s => by
      rw [← Finset.mem_filter (p := fun s => p ∈ s), hb, Finset.mem_singleton]
    exact ⟨b, ((mb b).2 rfl).1, ((mb b).2 rfl).2, fun s h1 h2 => (mb s).1 ⟨h1, h2⟩⟩
  choose! f f1 f2 f3 using key
  have nadj : ∀ p ∈ S, ∀ q ∈ S, ¬(G).Adj p q := fun p hp q hq a =>
    (hS p hp).1.2 ⟨_, triangle (hS p hp).1.1 (hS q hq).1.1 a, by simp, by simp⟩
  have inj : Set.InjOn f S := fun p hp q hq e => by
    by_contra n
    exact nadj p hp q hq ((mem_bases.1 (f1 p hp)).1 p (f2 p hp) q (e ▸ f2 q hq) n)
  have sub : S.image f ⊆ bases G := Finset.image_subset_iff.2 f1
  obtain ⟨c, c1, c2, c3⟩ := nine_zero hx (F := bases G \ S.image f) Finset.sdiff_subset (by
    rw [Finset.card_sdiff_of_subset sub, Finset.card_image_of_injOn inj]; omega) o
  -- drop all members, then select those whose base is missed
  let d : Set V := {u | (u ∈ c ∧ u ∉ S) ∨ (u ∈ S ∧ ∀ w ∈ f u, w ∈ c → w ∈ S)}
  have sel : ∀ p ∈ S, (∀ w ∈ f p, w ∈ c → w ∈ S) → ∀ w, (G).Adj p w → w ∉ d := by
    rintro p hp hm w a (⟨w1, w2⟩ | ⟨w1, -⟩)
    · by_cases t : Together G p w
      · obtain ⟨s, hs, h1, h2⟩ := t
        rw [f3 p hp s hs h1] at h2
        exact w2 (hm w h2 w1)
      · exact c2 ((hS p hp).2.2 w ⟨a, t⟩ ▸ w1)
    · exact nadj p hp w w1 a
  refine no_colouring h (c := d) (fun u hu w hw a => ?_) fun t ht => ?_
  · rcases id hu with ⟨u1, u2⟩ | ⟨u1, u2⟩
    · rcases id hw with ⟨w1, w2⟩ | ⟨w1, w2⟩
      · exact c1 u u1 w w1 a
      · exact sel w w1 w2 u a.symm hu
    · exact sel u u1 u2 w a hw
  · by_cases q : t ∈ S.image f
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 q
      by_cases m : ∀ w ∈ f p, w ∈ c → w ∈ S
      · exact ⟨p, f2 p hp, Or.inr ⟨hp, m⟩⟩
      · push Not at m
        obtain ⟨w, w1, w2, w3⟩ := m
        exact ⟨w, w1, Or.inl ⟨w2, w3⟩⟩
    · obtain ⟨u, u1, u2⟩ := c3 t (Finset.mem_sdiff.2 ⟨ht, q⟩)
      exact ⟨u, u1, Or.inl ⟨u2, fun hu => q (f3 u hu t ht u1 ▸ Finset.mem_image_of_mem f hu)⟩⟩

/-! ### Private neighbours: the lower bound -/

/-- With private neighbours only, `k(o) = m(o)` (every ray in a base, or at least every extra neighbour of `o`). -/
theorem load_private (hp : ∀ y, (G).Adj o y → mul G y = 1) : load G o = extraDeg G o := by
  unfold load extraDeg
  rw [Finset.card_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases a : (G).Adj o y
  · by_cases t : Together G o y <;> simp [a, t, cost, Extra, hp y a]
  · simp [a, Extra]

/-- **The lower bound of section 5**: if `r(o) = T - 9` (the largest possible value) and all mates of `o` are private, `o` has at least two
extra neighbours. -/
theorem two_extra (h : IsKS x) (h9 : (bases G).card ≤ mul G o + 9) (hp : ∀ y, Mate G o y → mul G y = 1) : 2 ≤ extraDeg G o := by
  by_contra hc
  have hx := (ks_cannotBeZero h o).1
  obtain ⟨p, hp1⟩ : ∃ p, ∀ q, Extra G o q → q = p := by
    rcases (Finset.univ.filter fun y => Extra G o y).eq_empty_or_nonempty with e | ⟨p, hp⟩
    · exact ⟨o, fun q hq => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ q, hq⟩) (by rw [e]; simp)⟩
    · exact ⟨p, fun q hq => Finset.card_le_one.1 (show (Finset.univ.filter fun y => Extra G o y).card ≤ 1 by
        unfold extraDeg at hc; omega) q (Finset.mem_filter.2 ⟨Finset.mem_univ q, hq⟩) p hp⟩
  obtain ⟨c, c1, c2, c3⟩ := nine_zero hx (F := (bases G).filter fun s => o ∉ s) (Finset.filter_subset _ _) (by
    have := Finset.card_filter_add_card_filter_not (s := bases G) (fun s => o ∈ s)
    have : mul G o = ((bases G).filter fun s => o ∈ s).card := rfl
    omega) p
  refine no_colouring h (c := insert o {u | u ∈ c ∧ ¬(G).Adj o u}) ?_ fun t ht => ?_
  · rintro u (rfl | hu) w (rfl | hw) a
    exacts [a.ne rfl, hw.2 a, hu.2 a.symm, c1 u hu.1 w hw.1 a]
  · by_cases ot : o ∈ t
    · exact ⟨o, ot, Or.inl rfl⟩
    · obtain ⟨u, u1, u2⟩ := c3 t (Finset.mem_filter.2 ⟨ht, ot⟩)
      refine ⟨u, u1, Or.inr ⟨u2, fun a => ?_⟩⟩
      by_cases m : Together G o u
      · obtain ⟨s, hs, h1, h2⟩ := id m
        exact ot (Finset.card_le_one.1 (show (Finset.filter (fun t => u ∈ t) (bases G)).card ≤ 1 from (hp u ⟨a, m⟩).le) t
          (Finset.mem_filter.2 ⟨ht, u1⟩) s (Finset.mem_filter.2 ⟨hs, h2⟩) ▸ h1)
      · exact c2 (hp1 u ⟨a, m⟩ ▸ u2)

/-! ### Counting slots -/

/-- The multiplicities add up to `3 T`. -/
lemma sum_mul : ∑ v, mul G v = 3 * (bases G).card := by
  have : ∑ v, mul G v = ∑ t ∈ bases G, t.card := by
    simp only [mul, SixResidual.times, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp
  rw [this, Finset.sum_congr rfl fun t ht => (mem_bases.1 ht).2, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **The groups of different neighbours of `o` use different slots** of the untouched bases. -/
lemma sum_meeting (hx : IsRays x) {A : Finset V} (hA : ∀ h ∈ A, (G).Adj o h) :
    ∑ h ∈ A, meeting x (allBases x) (x o) h ≤ 3 * (free G o).card := by
  have hT := QuadrantSwitches.allBases_bases x
  have hp := hx.ne_zero o
  have e : ∑ u, mult x (allBases x) (x o) u = 3 * (free G o).card := by
    rw [QuadrantSwitches.sum_mult]
    have : ∀ t ∈ untouched x (allBases x) (x o), {u ∈ t | u ∈ (Finset.univ : Finset V)}.card = 3 := fun t ht => by
      simp only [Finset.mem_univ, Finset.filter_true]; exact (hT t (QuadrantSwitches.mem_untouched.1 ht).1).2
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm, free_eq hx]
  rw [← e]
  have : ∀ h ∈ A, meeting x (allBases x) (x o) h = ∑ u, if Orth x h u then mult x (allBases x) (x o) u else 0 := fun h hh => by
    rw [← QuadrantSwitches.sum_neighbours hx hT hp (hA h hh).2, Finset.sum_filter]
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases m : mult x (allBases x) (x o) u = 0
  · simp [m]
  have a := QuadrantSwitches.mult_active hx hT m
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have : (A.filter fun h => Orth x h u).card ≤ 1 := Finset.card_le_one.2 fun h hh k hk =>
    QuadrantSwitches.foot_unique hx hp a (hA h (Finset.mem_filter.1 hh).1).2 (hA k (Finset.mem_filter.1 hk).1).2
      (Finset.mem_filter.1 hh).2 (Finset.mem_filter.1 hk).2
  calc _ ≤ 1 * _ := Nat.mul_le_mul_right _ this
    _ = _ := one_mul _

/-- `u ⊥ h` active: `cost G h u ≤` the number of untouched bases with a neighbour of `h`. -/
lemma cost_le_meeting (hx : IsRays x) {h : V} (oh : (G).Adj o h) (hu : (G).Adj h u) (a : Act G o u) :
    cost G h u ≤ meeting x (allBases x) (x o) h := by
  rw [← mult_cost hx a oh hu.symm, ← QuadrantSwitches.sum_neighbours hx (QuadrantSwitches.allBases_bases x) (hx.ne_zero o) oh.2]
  exact Finset.single_le_sum (f := mult x (allBases x) (x o)) (fun _ _ => Nat.zero_le _) (Finset.mem_filter.2 ⟨Finset.mem_univ u, hu.2⟩)

lemma cost_le_meeting_two (hx : IsRays x) {h u' : V} (oh : (G).Adj o h) (hu : (G).Adj h u) (a : Act G o u) (hu' : (G).Adj h u')
    (a' : Act G o u') (n : u ≠ u') : cost G h u + cost G h u' ≤ meeting x (allBases x) (x o) h := by
  rw [← mult_cost hx a oh hu.symm, ← mult_cost hx a' oh hu'.symm,
    ← QuadrantSwitches.sum_neighbours hx (QuadrantSwitches.allBases_bases x) (hx.ne_zero o) oh.2, ← Finset.sum_pair n]
  refine Finset.sum_le_sum_of_subset fun q hq => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl
  exacts [Finset.mem_filter.2 ⟨Finset.mem_univ _, hu.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu'.2⟩]

/-! ### The upper bound -/

/-- A neighbour `u` of a neighbour `h` of `o` is active, if `h` is an extra neighbour of `o`, or `u` one of `h`. -/
lemma act_of {h' : V} (oh : (G).Adj o h') (hu : (G).Adj h' u) (n : u ≠ o) (e : ¬Together G o h' ∨ ¬Together G h' u) : Act G o u := by
  refine ⟨n, fun a => ?_⟩
  have t := triangle oh a hu
  rcases e with e | e
  exacts [e ⟨_, t, by simp, by simp⟩, e ⟨_, t, by simp, by simp⟩]

/-- **The upper bound of section 5.**  Twelve bases on at most thirty rays, `r(o) = 3`, all others in one or two bases, all neighbours of
`o` private, and every mate of `o` has an extra neighbour: then `o` has at most three extra neighbours. -/
theorem three_extra (h : Around x o) (h30 : Fintype.card V ≤ 30) (h12 : (bases G).card = 12) (h3 : mul G o = 3)
    (hp : ∀ y, (G).Adj o y → mul G y = 1) (hm : ∀ q, Mate G o q → ∃ u, Extra G q u) : extraDeg G o ≤ 3 := by
  by_contra hc
  have hx := (ks_cannotBeZero h.ks o).1
  have hv := (ks_cannotBeZero h.ks o).2
  have hT := QuadrantSwitches.allBases_bases x
  have hp0 := hx.ne_zero o
  have k4 : load G o = 4 := by
    have := load_bound h.ks h30 o
    have := load_private hp
    omega
  have f5 : (free G o).card = 5 := by have := untouched_count hx o; omega
  have f5' : (untouched x (allBases x) (x o)).card = 5 := by rw [← free_eq hx, f5]
  let P := Finset.univ.filter fun y => Extra G o y
  have P4 : P.card = 4 := (load_private hp).symm.trans k4
  have mP : ∀ {p}, p ∈ P ↔ Extra G o p := by simp [P]
  let S := P.filter fun p => ∀ q, Extra G p q → q = o
  have S2 : S.card ≤ 2 := by
    have := drop_private h.ks o (S := S) fun p hq => by
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hq
      exact ⟨mP.1 a, hp p (mP.1 a).1, b⟩
    omega
  -- an extra neighbour of `o` meets at most one untouched base
  have me : ∀ p ∈ P, meeting x (allBases x) (x o) p ≤ 1 := fun p hq => by
    have := QuadrantSwitches.unpaired_bound hx hv (h := p) (mP.1 hq).1.2 fun h' a b => (mP.1 hq).2
      ⟨_, triangle (mP.1 hq).1 ((adj_iff hx).2 a) ((adj_iff hx).2 b), by simp, by simp⟩
    omega
  -- the ordinary rays
  let O := Finset.univ.filter fun v => mul G v = 2
  have O4 : 4 ≤ O.card := by
    have a := sum_mul (x := x)
    have b : ∑ v, mul G v = ∑ v, (1 + (if mul G v = 2 then 1 else 0) + if v = o then 2 else 0) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases e : v = o
      · subst e; simp [h3]
      · have := h.others v e
        have := h.covered v
        rcases (by omega : mul G v = 1 ∨ mul G v = 2) with q | q <;> simp [q, e]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_ite_eq' Finset.univ o] at b
    simp only [Finset.sum_const, Finset.card_univ, Finset.mem_univ, if_true, smul_eq_mul, mul_one] at b
    have : O.card = (Finset.univ.filter fun v => mul G v = 2).card := rfl
    omega
  have actO : ∀ v ∈ O, Act G o v := fun v hq => by
    have := (Finset.mem_filter.1 hq).2
    exact ⟨by rintro rfl; omega, fun a => by have := hp v a; omega⟩
  -- the repeated ones
  let R := Finset.univ.filter fun v => 2 ≤ mult x (allBases x) (x o) v
  have R2 : R.card ≤ 2 := by
    have := QuadrantSwitches.two_repeated hx hT hp0 hv.blocks f5'
    convert this using 2
    ext v; simp [R]
  -- the others have a mate among the extra neighbours of `o`
  have mate : ∀ v ∈ O \ R, ∃ p ∈ P, (G).Adj p v ∧ Together G p v := by
    intro v hq
    obtain ⟨vO, vR⟩ := Finset.mem_sdiff.1 hq
    have a := actO v vO
    have m2 := (Finset.mem_filter.1 vO).2
    have lt : mult x (allBases x) (x o) v < mul G v := by
      have : ¬2 ≤ mult x (allBases x) (x o) v := fun c => vR (Finset.mem_filter.2 ⟨Finset.mem_univ v, c⟩)
      omega
    obtain ⟨t, ht, nt⟩ : ∃ t ∈ bases G, v ∈ t ∧ t ∉ free G o := by
      by_contra! c
      rw [mult_free hx] at lt
      refine absurd lt (not_lt.2 (Finset.card_le_card fun t ht => ?_))
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
      exact Finset.mem_filter.2 ⟨c t h1 h2, h2⟩
    obtain ⟨vt, nt⟩ := nt
    rw [mem_free] at nt
    push Not at nt
    obtain ⟨p, pt, op⟩ := nt ht
    have pv : p ≠ v := by rintro rfl; exact a.2 op
    refine ⟨p, mP.2 ⟨op, ?_⟩, (mem_bases.1 ht).1 p pt v vt pv, t, ht, pt, vt⟩
    rintro ⟨s, hs, h1, h2⟩
    have := Finset.card_le_one.1 (show (Finset.filter (fun t => p ∈ t) (bases G)).card ≤ 1 from (hp p op).le) s
      (Finset.mem_filter.2 ⟨hs, h2⟩) t (Finset.mem_filter.2 ⟨ht, pt⟩)
    exact a.2 ((mem_bases.1 ht).1 o (this ▸ h1) v vt a.1.symm)
  choose! f fP fa ft using mate
  have cf : ∀ v ∈ O \ R, cost G (f v) v = 1 := fun v hq =>
    cost_one.2 (Or.inl ⟨ft v hq, (Finset.mem_filter.1 (Finset.mem_sdiff.1 hq).1).2⟩)
  have acts : ∀ p ∈ P, ∀ u, (G).Adj p u → u ≠ o → Act G o u := fun p hq u a n =>
    act_of (mP.1 hq).1 a n (Or.inl (mP.1 hq).2)
  have fS : ∀ v ∈ O \ R, f v ∈ S := by
    intro v hq
    refine Finset.mem_filter.2 ⟨fP v hq, fun u e => ?_⟩
    by_contra n
    have vu : v ≠ u := by rintro rfl; exact e.2 (ft v hq)
    have := cost_le_meeting_two hx (mP.1 (fP v hq)).1 (fa v hq) (actO v (Finset.mem_sdiff.1 hq).1) e.1 (acts _ (fP v hq) u e.1 n) vu
    have := me _ (fP v hq)
    have := cf v hq
    have : cost G (f v) u = mul G u := if_neg e.2
    have := h.covered u
    omega
  have finj : Set.InjOn f ↑(O \ R) := by
    intro v hq w hq' e
    by_contra n
    have := cost_le_meeting_two hx (mP.1 (fP v hq)).1 (fa v hq) (actO v (Finset.mem_sdiff.1 hq).1) (e ▸ fa w hq')
      (actO w (Finset.mem_sdiff.1 hq').1) n
    have := me _ (fP v hq)
    have := cf v hq
    have := cf w hq'
    rw [← e] at this
    omega
  have OR : O.card ≤ (O \ R).card + R.card := by
    have a := Finset.card_sdiff_add_card_inter O R
    have b := Finset.card_le_card (Finset.inter_subset_right (s₁ := O) (s₂ := R)); omega
  have im : ((O \ R).image f).card = (O \ R).card := Finset.card_image_of_injOn finj
  have imS : (O \ R).image f ⊆ S := Finset.image_subset_iff.2 fS
  have imc := Finset.card_le_card imS
  -- so there are exactly two repeated rays, and each of the four extra neighbours meets a base
  have R2' : R.card = 2 := by omega
  have one : ∀ p ∈ P, 1 ≤ meeting x (allBases x) (x o) p := by
    intro p hq
    by_cases s : p ∈ S
    · have : (O \ R).image f = S := Finset.eq_of_subset_of_card_le imS (by omega)
      rw [← this] at s
      obtain ⟨v, hv', rfl⟩ := Finset.mem_image.1 s
      have := cost_le_meeting hx (mP.1 hq).1 (fa v hv') (actO v (Finset.mem_sdiff.1 hv').1)
      have := cf v hv'
      omega
    · have : ∃ q, Extra G p q ∧ q ≠ o := by
        by_contra! c; exact s (Finset.mem_filter.2 ⟨hq, c⟩)
      obtain ⟨u, e, n⟩ := this
      have := cost_le_meeting hx (mP.1 hq).1 e.1 (acts p hq u e.1 n)
      have : cost G p u = mul G u := if_neg e.2
      have := h.covered u
      omega
  -- the bases of the two repeated rays
  obtain ⟨r, r', rr, eR⟩ := Finset.card_eq_two.1 R2'
  have top : ∀ v ∈ R, mult x (allBases x) (x o) v + 3 = (untouched x (allBases x) (x o)).card := fun v hq => by
    have := (Finset.mem_filter.1 hq).2
    have := QuadrantSwitches.multiplicity hx hv v
    omega
  have pairs : ∀ v ∈ R, ∃ h h', (G).Adj o h ∧ (G).Adj o h' ∧ (G).Adj h h' ∧ Orth x h v ∧
      5 ≤ meeting x (allBases x) (x o) h + meeting x (allBases x) (x o) h' ∧
      ∀ w, QuadrantSwitches.SameGroup x (x o) v w → 2 ≤ mult x (allBases x) (x o) w → w = v := by
    intro v hq
    obtain ⟨h, h', y', z', z'', a, b, c, d, e1, e2, e3, -, -, d1, d2, d3, only, all⟩ :=
      QuadrantSwitches.top_structure hx hT hp0 hv.blocks (top v hq)
    refine ⟨h, h', (adj_iff hx).2 a, (adj_iff hx).2 b, (adj_iff hx).2 c, d, ?_, fun w s m => ?_⟩
    · rw [← f5']
      unfold meeting
      refine le_trans (Finset.card_le_card fun t ht => ?_) (Finset.card_union_le _ _)
      obtain ⟨w, wt, s⟩ := all t ht
      have m0 : mult x (allBases x) (x o) w ≠ 0 := Finset.card_ne_zero.2 ⟨t, Finset.mem_filter.2 ⟨ht, wt⟩⟩
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases only w s m0 with rfl | rfl | rfl | rfl
      exacts [Or.inl ⟨ht, _, wt, d⟩, Or.inl ⟨ht, _, wt, e1⟩, Or.inr ⟨ht, _, wt, e2⟩, Or.inr ⟨ht, _, wt, e3⟩]
    · rcases only w s (by omega) with q | q | q | q
      · exact q
      all_goals subst q; omega
  have rR : r ∈ R := by rw [eR]; simp
  have rR' : r' ∈ R := by rw [eR]; simp
  obtain ⟨h1, k1, a1, b1, c1, d1, e1, u1⟩ := pairs r rR
  obtain ⟨h2, k2, a2, b2, c2, d2, e2, u2⟩ := pairs r' rR'
  have B1 := triangle a1 b1 c1
  have B2 := triangle a2 b2 c2
  have actR : ∀ v ∈ R, QuadrantSwitches.Active x (x o) v := fun v hq =>
    QuadrantSwitches.mult_active hx hT (by have := (Finset.mem_filter.1 hq).2; omega)
  have ne12 : ({o, h1, k1} : Finset V) ≠ {o, h2, k2} := by
    intro e
    have m : h2 ∈ ({o, h1, k1} : Finset V) := by rw [e]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    have M : QuadrantSwitches.Mates x (x o) h1 h2 := by
      rcases m with m | m | m
      · exact absurd m a2.ne'
      · exact ⟨a1.2, a2.2, Or.inl m.symm⟩
      · exact ⟨a1.2, a2.2, Or.inr (m ▸ c1.2)⟩
    exact rr (u1 r' ⟨actR r rR, actR r' rR', Or.inr ⟨h1, h2, M, d1, d2⟩⟩ (Finset.mem_filter.1 rR').2).symm
  -- the third base through `o`
  obtain ⟨B3, B3b, oB3, n31, n32⟩ : ∃ B ∈ bases G, o ∈ B ∧ B ≠ {o, h1, k1} ∧ B ≠ {o, h2, k2} := by
    by_contra! c
    have : mul G o ≤ ({{o, h1, k1}, {o, h2, k2}} : Finset (Finset V)).card := Finset.card_le_card fun t ht => by
      obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
      by_cases q : t = {o, h1, k1}
      · rw [q]; simp
      · rw [c t t1 t2 q]; simp
    have := this.trans Finset.card_le_two
    omega
  obtain ⟨h3', k3, a3, b3, c3, eB⟩ := TriangleRules.tri_mem (SimpleGraph.mem_cliqueFinset_iff.1 B3b) oB3
  rw [eB] at B3b n31 n32
  have e3 : ∀ q, q ∈ ({o, h3', k3} : Finset V) → (G).Adj o q → 1 ≤ meeting x (allBases x) (x o) q := by
    intro q hq a
    obtain ⟨u, e⟩ := hm q ⟨a, _, B3b, by simp, hq⟩
    have uo : u ≠ o := by rintro rfl; exact e.2 ⟨_, B3b, hq, by simp⟩
    have := cost_le_meeting hx a e.1 (act_of a e.1 uo (Or.inr e.2))
    have : cost G q u = mul G u := if_neg e.2
    have := h.covered u
    omega
  -- sixteen slots
  have diff : ∀ {s t : Finset V}, s ∈ bases G → t ∈ bases G → o ∈ s → o ∈ t → s ≠ t → ∀ q ∈ s, q ≠ o → q ∉ t :=
    fun hs ht os ot n q qs qo qt => n (base_eq (sq hx) hs ht qo qs os qt ot)
  have nP : ∀ {s : Finset V}, s ∈ bases G → o ∈ s → ∀ q ∈ s, q ∉ P := fun hs os q qs c => (mP.1 c).2 ⟨_, hs, os, qs⟩
  have p1 : Disjoint ({h1, k1} : Finset V) {h2, k2} := Finset.disjoint_left.2 fun q q1 q2 => by
    have : q ≠ o := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at q1
      rcases q1 with rfl | rfl; exacts [a1.ne', b1.ne']
    exact diff B1 B2 (by simp) (by simp) ne12 q (Finset.mem_insert_of_mem q1) this (Finset.mem_insert_of_mem q2)
  have p2 : Disjoint ({h1, k1} ∪ {h2, k2} : Finset V) {h3', k3} := Finset.disjoint_left.2 fun q q1 q2 => by
    have : q ≠ o := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at q2
      rcases q2 with rfl | rfl; exacts [a3.ne', b3.ne']
    rcases Finset.mem_union.1 q1 with q1 | q1
    · exact diff B1 B3b (by simp) (by simp) n31.symm q (Finset.mem_insert_of_mem q1) this (Finset.mem_insert_of_mem q2)
    · exact diff B2 B3b (by simp) (by simp) n32.symm q (Finset.mem_insert_of_mem q1) this (Finset.mem_insert_of_mem q2)
  have p3 : Disjoint ({h1, k1} ∪ {h2, k2} ∪ {h3', k3} : Finset V) P := Finset.disjoint_left.2 fun q q1 q2 => by
    rcases Finset.mem_union.1 q1 with q1 | q1
    · rcases Finset.mem_union.1 q1 with q1 | q1
      exacts [nP B1 (by simp) q (Finset.mem_insert_of_mem q1) q2, nP B2 (by simp) q (Finset.mem_insert_of_mem q1) q2]
    · exact nP B3b (by simp) q (Finset.mem_insert_of_mem q1) q2
  have tot := sum_meeting hx (o := o) (A := {h1, k1} ∪ {h2, k2} ∪ {h3', k3} ∪ P) fun q hq => by
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with ((((rfl | rfl) | (rfl | rfl)) | (rfl | rfl)) | hq)
    exacts [a1, b1, a2, b2, a3, b3, (mP.1 hq).1]
  rw [Finset.sum_union p3, Finset.sum_union p2, Finset.sum_union p1, Finset.sum_pair c1.ne, Finset.sum_pair c2.ne, Finset.sum_pair c3.ne,
    f5] at tot
  have := e3 h3' (by simp) a3
  have := e3 k3 (by simp) b3
  have : P.card • 1 ≤ ∑ p ∈ P, meeting x (allBases x) (x o) p := Finset.card_nsmul_le_sum _ _ _ one
  rw [P4, smul_eq_mul] at this
  omega

/-- **Corollary of section 5**, no hypothesis left: a ray-critical Kochen-Specker system on at most 30 rays with exactly twelve bases,
`o` in three of them, every other ray in one or two, all neighbours of `o` private.  Then `2 ≤ k(o) = m(o) ≤ 3`. -/
theorem two_or_three (h : Around x o) (hcrit : ∀ v, Needed G v) (h30 : Fintype.card V ≤ 30) (h12 : (bases G).card = 12)
    (h3 : mul G o = 3) (hp : ∀ y, (G).Adj o y → mul G y = 1) :
    2 ≤ load G o ∧ load G o = extraDeg G o ∧ extraDeg G o ≤ 3 := by
  refine ⟨?_, load_private hp, three_extra h h30 h12 h3 hp fun q m => private_extra hcrit h.ks (hp q m.1)⟩
  rw [load_private hp]
  exact two_extra h.ks (by omega) fun y m => hp y m.1

/-- `r(o) + 9 ≤ T` in every Kochen-Specker system (027c), the hypothesis of `inequality_three`. -/
theorem mul_nine (h : IsKS x) (o : V) : mul G o + 9 ≤ (bases G).card := by
  have := NineRequired.members_le (x := x) (F := bases G) ⟨h.ne_zero, h.not_parallel⟩
    (fun t ht => SimpleGraph.mem_cliqueFinset_iff.1 ht) (fun c hc => unc h c fun v hv w hw a => hc v hv w hw a.1 a.2) o
  exact this

/-- **Inequality (3) for every number `T` of bases**, without the hypothesis on `r(o)`. -/
theorem inequality_three_all (h : Around x o) :
    ∑ v with Act G o v, (total G v - ((bases G).card - 4 - mul G o)) ≤
      (Finset.univ.filter fun w => Mate G o w ∧ mul G w = 1 ∧ extraDeg G w = 1).card
      + 3 * (Finset.univ.filter fun y => Mate G o y ∧ mul G y = 2).card
      + (Finset.univ.filter fun p => Extra G o p ∧ mul G p = 1 ∧ extraDeg G p = 2).card
      + 2 * (Finset.univ.filter fun y => Extra G o y ∧ mul G y = 2).card := inequality_three h (mul_nine h.ks o)

end CommonMate
