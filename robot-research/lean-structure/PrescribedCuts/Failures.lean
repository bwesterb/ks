import PrescribedCuts.Penalties

/-! Section 4: four selections that miss four different bases. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches WindingNumber
set_option linter.unusedSectionVars false

namespace PrescribedCuts

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E} {u w z h v : V} {g₀ : Set V} {q : ZMod 4}

/-- **The slots of selection `i`**: quadrant `i`, from the angle `ρ` of the group `g₀` on.  The groups before `ρ` are in the next quadrant (half-open convention).  In the group `g₀`, on the border,
the slot of the parity of `q` is taken from the two adjacent quadrants. -/
noncomputable def turnSlots (φ : Set V → ℝ) (g₀ : Set V) (q i : ZMod 4) (g : Set V) : ZMod 4 :=
  if g = g₀ then (if i = q ∨ i = q + 2 then i else i + 1) else if φ g < φ g₀ then i + 1 else i

theorem phase_up (hx : IsRays x) (hp : p ≠ 0) (X : Axes p a b) (o : ActiveOrth x p u w) (e : colour x p a b w = colour x p a b u + 1) :
    blockPhase x p a b (block x p u) < blockPhase x p a b (block x p w) := by
  rw [blockPhase_eq hx hp X o.1.2, blockPhase_eq hx hp X o.2.1.2]
  have := (geo_obtuse hp X o.1 o.2.1 o.2.2).2 e
  unfold phase
  exact div_lt_div_of_pos_right (Real.arctan_strictMono this) (by have := Real.pi_pos; positivity)

theorem turn_independent (hx : IsRays x) (hp : p ≠ 0) (X : Axes p a b) (g₀ : Set V) (q i : ZMod 4) :
    Independent x p a b (turnSlots (blockPhase x p a b) g₀ q i) := by
  have key : ∀ g, turnSlots (blockPhase x p a b) g₀ q i g = i + 1 ∧ blockPhase x p a b g ≤ blockPhase x p a b g₀ ∨
      turnSlots (blockPhase x p a b) g₀ q i g = i ∧ blockPhase x p a b g₀ ≤ blockPhase x p a b g := by
    intro g
    unfold turnSlots
    split_ifs with h1 h2 h2
    · exact Or.inr ⟨rfl, by rw [h1]⟩
    · exact Or.inl ⟨rfl, by rw [h1]⟩
    · exact Or.inl ⟨rfl, h2.le⟩
    · exact Or.inr ⟨rfl, not_lt.1 h2⟩
  rintro u w o ⟨e1, e2⟩
  have n := colour_ne hp X o
  rcases key (block x p u) with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rcases key (block x p w) with ⟨k3, k4⟩ | ⟨k3, k4⟩
  · exact n (by rw [e1, e2, k1, k3])
  · exact absurd (phase_up hx hp X (active_symm o) (by rw [e1, e2, k1, k3])) (not_lt.2 (k2.trans k4))
  · exact absurd (phase_up hx hp X o (by rw [e1, e2, k1, k3])) (not_lt.2 (k4.trans k2))
  · exact n (by rw [e1, e2, k1, k3])

section four
variable (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (X : Axes p a b) {u₀ : V}
  (hq : ∀ u, Active x p u → block x p u = g₀ → colour x p a b u = q ∨ colour x p a b u = q + 2)
include hx hp X hq

/-- The 1s of selection `i`. -/
noncomputable abbrev turnPick (x : V → E) (p a b : E) (g₀ : Set V) (q i : ZMod 4) : Set V := pick x p a b (turnSlots (blockPhase x p a b) g₀ q i)

theorem ones_group (hu : Active x p u) (e : block x p u = g₀) : (ones (turnPick x p a b g₀ q) u).card = 2 := by
  have z : ∀ c q : ZMod 4, (c = q ∨ c = q + 2) → (Finset.univ.filter fun i => c = if i = q ∨ i = q + 2 then i else i + 1).card = 2 := by decide
  rw [← z _ _ (hq u hu e)]
  unfold ones
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem_pick_active hu, e]; unfold turnSlots; rw [ite_eq_left rfl]

omit hx hp X hq in
theorem ones_active (hu : Active x p u) (n : block x p u ≠ g₀) : (ones (turnPick x p a b g₀ q) u).card = 1 := by
  have z : ∀ (P : Bool) (c : ZMod 4), (Finset.univ.filter fun i => c = if P then i + 1 else i).card = 1 := by decide
  rw [← z (decide (blockPhase x p a b (block x p u) < blockPhase x p a b g₀)) (colour x p a b u)]
  unfold ones
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem_pick_active hu]; unfold turnSlots; rw [ite_eq_right n]; simp only [decide_eq_true_eq]

omit hx hp X hq in
theorem ones_horizontal (hu : Horizontal x p u) (n : block x p u ≠ g₀) : (ones (turnPick x p a b g₀ q) u).card = 2 := by
  have z : ∀ (P : Bool) (c : ZMod 4), (Finset.univ.filter fun i => (c = if P then i + 1 else i) ∨ c = (if P then i + 1 else i) + 2).card = 2 := by decide
  rw [← z (decide (blockPhase x p a b (block x p u) < blockPhase x p a b g₀)) (colour x p a b u)]
  unfold ones
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine (bit_hor hu).trans ?_
  unfold turnSlots; rw [ite_eq_right n]; simp only [decide_eq_true_eq]

omit hx hp X hq in
/-- A horizontal ray of the group `g₀` keeps its bit. -/
theorem horizontal_group (hu : Horizontal x p u) (e : block x p u = g₀) :
    ((colour x p a b u = q + 1 ∨ colour x p a b u = q + 3) → ∀ i, u ∉ turnPick x p a b g₀ q i) ∧
      ((colour x p a b u = q ∨ colour x p a b u = q + 2) → ∀ i, u ∈ turnPick x p a b g₀ q i) := by
  have k : ∀ i, u ∈ turnPick x p a b g₀ q i ↔ (colour x p a b u = (if i = q ∨ i = q + 2 then i else i + 1) ∨
      colour x p a b u = (if i = q ∨ i = q + 2 then i else i + 1) + 2) := fun i => by
    refine (bit_hor hu).trans ?_
    unfold turnSlots; rw [ite_eq_left e]
  have z : ∀ c q i : ZMod 4, ((c = q + 1 ∨ c = q + 3) → ¬(c = (if i = q ∨ i = q + 2 then i else i + 1) ∨ c = (if i = q ∨ i = q + 2 then i else i + 1) + 2)) ∧
      ((c = q ∨ c = q + 2) → (c = (if i = q ∨ i = q + 2 then i else i + 1) ∨ c = (if i = q ∨ i = q + 2 then i else i + 1) + 2)) := by decide
  exact ⟨fun h i => (k i).not.2 ((z _ _ i).1 h), fun h i => (k i).2 ((z _ _ i).2 h)⟩

include hT in
/-- An untouched basis is met by three selections, or by all four if it has a ray in the group. -/
theorem met_count {t : Finset V} (ht : t ∈ untouched x T p) :
    (Finset.univ.filter fun i => ∀ u ∈ t, u ∉ turnPick x p a b g₀ q i).card = if ∃ u ∈ t, block x p u = g₀ then 0 else 1 := by
  have act := fun u hu => active_of_untouched hx hT ht (u := u) hu
  have ht3 := hT t (mem_untouched.1 ht).1
  have e1 : (Finset.univ.filter fun i => ∀ u ∈ t, u ∉ turnPick x p a b g₀ q i) = (t.biUnion (ones (turnPick x p a b g₀ q)))ᶜ := by
    ext i; simp [ones]
  have dis : ∀ u ∈ t, ∀ w ∈ t, u ≠ w → Disjoint (ones (turnPick x p a b g₀ q) u) (ones (turnPick x p a b g₀ q) w) := by
    intro u hu w hw n
    refine Finset.disjoint_left.2 fun i h1 h2 => ?_
    simp only [ones, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact (pick_ok hx hp X (turn_independent hx hp X g₀ q i)).1 u h1 w h2 n (base_orth ht3 hu hw n)
  have e2 : (t.biUnion (ones (turnPick x p a b g₀ q))).card = ∑ u ∈ t, (1 + if block x p u = g₀ then 1 else 0) := by
    rw [Finset.card_biUnion dis]
    refine Finset.sum_congr rfl fun u hu => ?_
    split_ifs with c
    · exact ones_group hx hp X hq (act u hu) c
    · exact ones_active (act u hu) c
  rw [e1, Finset.card_compl, e2, Finset.sum_add_distrib, Finset.sum_const, ht3.2, ← Finset.card_filter]
  have c4 : Fintype.card (ZMod 4) = 4 := ZMod.card 4
  rw [c4]
  split_ifs with c
  · obtain ⟨u, hu, e⟩ := c
    have : (t.filter fun u => block x p u = g₀) = {u} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hw, k⟩ => ?_, by rintro rfl; exact ⟨hu, e⟩⟩
      exact one_per_base hx hT hp ht hw hu ((together_active (act w hw) (act u hu)).1 ((block_eq hx hp).1 (k.trans e.symm)))
    rw [this]; simp
  · push Not at c
    rw [Finset.filter_eq_empty_iff.2 fun u hu => c u hu]; simp

include hT hB in
/-- **Section 4 for any group whose active rays all lie on one line** (their slots have the parity of `q`), with exactly `t − 4` occurrences. -/
theorem four_failures_of (hc : (∑ u with block x p u = g₀, mult x T p u) + 4 = (untouched x T p).card) : ∃ B : ZMod 4 → Finset V,
    FourFailures x T p {u | Active x p u ∧ block x p u = g₀} {h | Horizontal x p h ∧ block x p h = g₀ ∧ (colour x p a b h = q + 1 ∨ colour x p a b h = q + 3)}
      {h | Horizontal x p h ∧ block x p h = g₀ ∧ (colour x p a b h = q ∨ colour x p a b h = q + 2)} (turnPick x p a b g₀ q) B := by
  have ind := turn_independent hx hp X g₀ q
  have cnt := fun t ht => met_count hx hT hp X hq (t := t) ht
  have sel : ∀ i, ∃ t ∈ untouched x T p, ∀ u ∈ t, u ∉ turnPick x p a b g₀ q i := fun i => by
    obtain ⟨k1, k2, -⟩ := pick_ok hx hp X (ind i)
    obtain ⟨t, ht, n⟩ := hB _ k1 k2
    exact ⟨t, ((pick_misses hx hT hp X (ind i) ht).1 n).1, n⟩
  choose B hB1 hB2 using sel
  have uniq : ∀ t ∈ untouched x T p, ∀ i j, (∀ u ∈ t, u ∉ turnPick x p a b g₀ q i) → (∀ u ∈ t, u ∉ turnPick x p a b g₀ q j) → i = j := by
    intro t ht i j h1 h2
    refine Finset.card_le_one.1 (by rw [cnt t ht]; split_ifs <;> norm_num) i ?_ j ?_
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩
  have inj : Function.Injective B := fun i j e => uniq _ (hB1 i) i j (hB2 i) (e ▸ hB2 j)
  let D := (untouched x T p).filter fun t => ∀ u ∈ t, ¬block x p u = g₀
  have hD : ∀ i, B i ∈ D := fun i => by
    refine Finset.mem_filter.2 ⟨hB1 i, fun u hu e => ?_⟩
    have := cnt _ (hB1 i)
    rw [ite_eq_left ⟨u, hu, e⟩, Finset.card_eq_zero] at this
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i, hB2 i⟩) (by rw [this]; simp)
  have cD : D.card = 4 := by
    have e1 : ∑ u with block x p u = g₀, mult x T p u = ((untouched x T p).filter fun t => ∃ u ∈ t, block x p u = g₀).card := by
      rw [sum_mult_of_le_one]
      · congr 1; ext t; simp
      · intro t ht u hu w hw c d
        have au := active_of_untouched hx hT ht hu; have aw := active_of_untouched hx hT ht hw
        exact one_per_base hx hT hp ht hu hw ((together_active au aw).1 ((block_eq hx hp).1 ((Finset.mem_filter.1 c).2.trans (Finset.mem_filter.1 d).2.symm)))
    have e2 := Finset.card_filter_add_card_filter_not (s := untouched x T p) (fun t => ∃ u ∈ t, block x p u = g₀)
    have e3 : ((untouched x T p).filter fun t => ¬∃ u ∈ t, block x p u = g₀) = D := by ext t; simp [D]
    rw [e3] at e2; omega
  have im : Finset.univ.image B = D := by
    refine Finset.eq_of_subset_of_card_le (fun t ht => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht; exact hD i
    · rw [Finset.card_image_of_injective _ inj, cD]; exact le_of_eq (ZMod.card 4).symm
  refine ⟨B, fun i => (pick_ok hx hp X (ind i)).1, fun i => (pick_ok hx hp X (ind i)).2.1, fun i t ht => ⟨fun n => ?_, fun e => e ▸ hB2 i⟩, inj, fun t => ?_,
    fun u hu => ones_group hx hp X hq hu.1 hu.2, fun u hu n => ones_active hu fun e => n ⟨hu, e⟩, fun h hh => (horizontal_group hh.1 hh.2.1).1 hh.2.2,
    fun h hh => (horizontal_group hh.1 hh.2.1).2 hh.2.2, fun h hh n1 n2 => ones_horizontal hh fun e => ?_⟩
  · have hu := ((pick_misses hx hT hp X (ind i) ht).1 n).1
    have : t ∈ D := by
      refine Finset.mem_filter.2 ⟨hu, fun u h1 e => ?_⟩
      have := cnt t hu
      rw [ite_eq_left ⟨u, h1, e⟩, Finset.card_eq_zero] at this
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i, n⟩) (by rw [this]; simp)
    rw [← im] at this
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 this
    rw [uniq _ hu i j n (hB2 j)]
  · have : (∃ i, B i = t) ↔ t ∈ D := by rw [← im]; simp
    rw [this]
    refine Finset.mem_filter.trans (and_congr_right fun ht => forall₂_congr fun u hu => ?_)
    exact ⟨fun n k => n k.2, fun n k => n ⟨active_of_untouched hx hT ht hu, k⟩⟩
  · have z : ∀ c q : ZMod 4, (c = q + 1 ∨ c = q + 3) ∨ c = q ∨ c = q + 2 := by decide
    rcases z (colour x p a b h) q with k | k
    · exact n1 ⟨hh, e, k⟩
    · exact n2 ⟨hh, e, k⟩

end four

/-! ### The two kinds of groups of the text -/

theorem mates_of_block (hx : IsRays x) (hp : p ≠ 0) (hh : Horizontal x p h) {h' : V} (hh' : Horizontal x p h') (e : block x p h = block x p h') : Mates x p h h' := by
  rcases (block_eq hx hp).1 e with rfl | ⟨k, k', f, f', m⟩
  · exact Mates.refl hh
  · obtain rfl := foot_eq hx hp f ⟨hh, Or.inl rfl⟩
    obtain rfl := foot_eq hx hp f' ⟨hh', Or.inl rfl⟩
    exact m

/-- If no horizontal ray at a right angle to `h` has an active neighbour, the group of `h` consists of the active neighbours of `h`. -/
theorem active_block_hor (hx : IsRays x) (hp : p ≠ 0) (hh : Horizontal x p h) (hn : ∀ h', Horizontal x p h' → Orth x h h' → ∀ u, Active x p u → ¬Orth x h' u)
    (hu : Active x p u) : block x p u = block x p h ↔ Orth x h u := by
  constructor
  · intro e
    rcases (block_eq hx hp).1 e with rfl | ⟨k, k', ⟨hk, f⟩, f', m⟩
    · exact absurd hh hu.1
    · obtain rfl := foot_eq hx hp f' ⟨hh, Or.inl rfl⟩
      rcases f with rfl | ⟨-, o⟩
      · exact absurd hk hu.1
      · rcases m.2.2 with rfl | o'
        · exact o
        · exact absurd o (hn k hk (osymm o') u hu)
  · exact fun o => ((block_eq hx hp).2 (together_hor hh (Or.inr hu) o)).symm

/-- The same with given axes and the explicit selections. -/
theorem four_failures_axes (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (X : Axes p a b) (hh : Horizontal x p h)
    (hn : ∀ h', Horizontal x p h' → Orth x h h' → ∀ u, Active x p u → ¬Orth x h' u) (hc : meeting x T p h + 4 = (untouched x T p).card) :
    ∃ B, FourFailures x T p {u | Active x p u ∧ Orth x h u} {h} {h' | Horizontal x p h' ∧ Orth x h h'}
      (turnPick x p a b (block x p h) (colour x p a b h + 1)) B := by
  have H := fun u hu => active_block_hor hx hp hh hn (u := u) hu
  have z : ∀ c q : ZMod 4, (c = q + 1 ∨ c = q + 3) → (c = q + 1 ∨ c = q + 1 + 2) := by decide
  obtain ⟨B, h1⟩ := four_failures_of hx hT hp hB X (g₀ := block x p h) (q := colour x p a b h + 1)
    (fun u hu e => z _ _ (colour_hor hx hp X hh (Or.inr hu) ((H u hu).1 e))) (by
      rw [← hc, ← sum_neighbours hx hT hp hh, Finset.sum_filter, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h0 : mult x T p u = 0
      · simp [h0]
      · rw [if_congr (H u (mult_active hx hT h0)) rfl rfl])
  have e1 : {u | Active x p u ∧ block x p u = block x p h} = {u | Active x p u ∧ Orth x h u} := Set.ext fun u => and_congr_right fun hu => H u hu
  have z1 : ∀ c : ZMod 4, c = c + 1 + 1 ∨ c = c + 1 + 3 := by decide
  have z2 : ∀ c d : ZMod 4, (d = c + 1 ∨ d = c + 3) → ¬(d = c + 1 + 1 ∨ d = c + 1 + 3) ∧ (d = c + 1 ∨ d = c + 1 + 2) := by decide
  have M : ∀ h', Horizontal x p h' → block x p h' = block x p h → h' = h ∨ Orth x h h' := fun h' hh' e =>
    (mates_of_block hx hp hh hh' e.symm).2.2.imp Eq.symm id
  have e2 : {h' | Horizontal x p h' ∧ block x p h' = block x p h ∧ (colour x p a b h' = colour x p a b h + 1 + 1 ∨ colour x p a b h' = colour x p a b h + 1 + 3)} = {h} := by
    ext h'
    constructor
    · rintro ⟨hh', e, k⟩
      exact (M h' hh' e).resolve_right fun o => (z2 _ _ (colour_hor hx hp X hh (Or.inl hh') o)).1 k
    · rintro rfl
      exact ⟨hh, rfl, z1 _⟩
  have e3 : {h' | Horizontal x p h' ∧ block x p h' = block x p h ∧ (colour x p a b h' = colour x p a b h + 1 ∨ colour x p a b h' = colour x p a b h + 1 + 2)} =
      {h' | Horizontal x p h' ∧ Orth x h h'} := by
    ext h'
    constructor
    · rintro ⟨hh', e, k⟩
      refine ⟨hh', (M h' hh' e).resolve_left ?_⟩
      rintro rfl
      revert k; generalize colour x p a b h' = c; revert c; decide
    · rintro ⟨hh', o⟩
      exact ⟨hh', ((block_eq hx hp).2 (together_hor hh (Or.inl hh') o)).symm, (z2 _ _ (colour_hor hx hp X hh (Or.inl hh') o)).2⟩
  rw [e1, e2, e3] at h1
  exact ⟨B, h1⟩

/-- **Section 4, the group of an unpaired horizontal ray `h`**; more generally `h` may have a mate, if the mate has no active neighbour.  If a neighbour of `h` occurs in exactly `t − 4`
untouched bases, there are four selections with `X` zero, `c 0, …, c 3`, that miss exactly one basis each, the four untouched bases without a neighbour of `h`; the active neighbours of `h`
are 1 in two of them, every other active ray in one, `h` in none, every other horizontal ray in two (a mate of `h` in all). -/
theorem four_failures_hor (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (hh : Horizontal x p h)
    (hn : ∀ h', Horizontal x p h' → Orth x h h' → ∀ u, Active x p u → ¬Orth x h' u) (hc : meeting x T p h + 4 = (untouched x T p).card) :
    ∃ c B, FourFailures x T p {u | Active x p u ∧ Orth x h u} {h} {h' | Horizontal x p h' ∧ Orth x h h'} c B := by
  obtain ⟨a, b, X⟩ := exists_axes hp
  obtain ⟨B, h⟩ := four_failures_axes hx hT hp hB X hh hn hc
  exact ⟨_, B, h⟩

/-- **Section 4, a free ray `v`**: an active ray without a horizontal neighbour, in exactly `t − 4` untouched bases.  Four selections with `X` zero that miss exactly one basis each, the four
untouched bases without `v`; `v` is 1 in two of them, every other active ray in one, every horizontal ray in two. -/
theorem four_failures_free (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (hv : Active x p v) (hn : ∀ h, Horizontal x p h → ¬Orth x h v)
    (hc : mult x T p v + 4 = (untouched x T p).card) : ∃ c B, FourFailures x T p {v} ∅ ∅ c B := by
  obtain ⟨a, b, X⟩ := exists_axes hp
  have H := fun u => block_alone hx hp hv hn (u := u)
  obtain ⟨B, h1⟩ := four_failures_of hx hT hp hB X (g₀ := block x p v) (q := colour x p a b v) (fun u _ e => Or.inl (by rw [(H u).1 e])) (by
    rw [← hc]; congr 1
    exact (Finset.sum_congr (by ext u; simp [H]) fun _ _ => rfl).trans (Finset.sum_singleton (mult x T p) v))
  have e1 : {u | Active x p u ∧ block x p u = block x p v} = {v} := Set.ext fun u => ⟨fun h => (H u).1 h.2, by rintro rfl; exact ⟨hv, rfl⟩⟩
  have e2 : ∀ P : V → Prop, {h | Horizontal x p h ∧ block x p h = block x p v ∧ P h} = ∅ := fun P => by
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hh, e, -⟩
    exact hv.1 ((H h).1 e ▸ hh)
  rw [e1, e2, e2] at h1
  exact ⟨_, B, h1⟩

/-! ### Location -/

/-- **Location with prescriptions.**  `J` is any set of the four missed bases.  If the requested zeros and ones together count less than `|J|`, some selection that misses a member of `J` obeys
all requests. -/
theorem FourFailures.locate {A H₀ H₁ : Set V} {c : ZMod 4 → Set V} {B : ZMod 4 → Finset V} (F : FourFailures x T p A H₀ H₁ c B) (hx : IsRays x) (hp : p ≠ 0)
    {J : Finset (Finset V)} (hJ : ∀ t ∈ J, ∃ i, B i = t) (P₀ P₁ : Finset V)
    (hc : ∑ u ∈ P₀, zeroCharge x p A H₀ H₁ u + ∑ u ∈ P₁, oneCharge x p A H₀ H₁ u < J.card) : ∃ i, B i ∈ J ∧ Obeys P₀ P₁ (c i) := by
  have c4 : Fintype.card (ZMod 4) = 4 := ZMod.card 4
  have le4 : ∀ s : Finset (ZMod 4), s.card ≤ 4 := fun s => (Finset.card_le_univ s).trans c4.le
  have k0 : ∀ u, (ones c u).card ≤ zeroCharge x p A H₀ H₁ u := by
    intro u
    unfold zeroCharge requestPrice
    split_ifs with h1 h2 h3 h4 h5
    · refine le_of_eq (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ => F.never u h1 i))
    · exact le4 _
    · exact (F.twice u h3).le
    · exact (F.once u h4 h3).le
    · exact (F.other u h5 h1 h2).le
    · refine le_of_eq (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ hi => ?_))
      exact ((off_iff hx hp).1 (F.off i u hi)).elim h5 h4
  have cc : ∀ u, (ones c u)ᶜ.card = 4 - (ones c u).card := fun u => by rw [Finset.card_compl, c4]
  have k1 : ∀ u, (ones c u)ᶜ.card ≤ oneCharge x p A H₀ H₁ u := by
    intro u
    unfold oneCharge requestPrice
    split_ifs with h1 h2 h3 h4 h5 h6
    · exact le4 _
    · refine le_of_eq (Finset.card_eq_zero.2 ?_)
      ext i; simp [ones, F.always u h2 i]
    · rw [cc, F.twice u h3]
    · rw [cc, F.once u h5 h3]
    · rw [cc, F.other u h6 h1 h2]
    · exact absurd ((off_iff hx hp).1 h4) (not_or.2 ⟨h6, h5⟩)
    · exact le4 _
  let I : Finset (ZMod 4) := Finset.univ.filter fun i => B i ∈ J
  have cI : I.card = J.card := by
    rw [← Finset.card_image_of_injective I F.different]
    congr 1; ext t
    simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨i, h, rfl⟩; exact h, fun h => by obtain ⟨i, rfl⟩ := hJ t h; exact ⟨i, h, rfl⟩⟩
  have bad : (P₀.biUnion (ones c) ∪ P₁.biUnion fun u => (ones c u)ᶜ).card < I.card := by
    rw [cI]
    refine lt_of_le_of_lt ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_biUnion_le.trans ?_) (Finset.card_biUnion_le.trans ?_))) hc
    · exact Finset.sum_le_sum fun u _ => k0 u
    · exact Finset.sum_le_sum fun u _ => k1 u
  obtain ⟨i, hi, n⟩ := Finset.exists_mem_notMem_of_card_lt_card bad
  simp only [Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and] at n
  refine ⟨i, (Finset.mem_filter.1 hi).2, fun u hu h => n.1 u hu (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩), fun u hu => ?_⟩
  by_contra h
  exact n.2 u hu (Finset.mem_compl.2 fun k => h (Finset.mem_filter.1 k).2)

end PrescribedCuts
