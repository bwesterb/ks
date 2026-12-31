import PrescribedCuts.Octants

/-!
# Which terminal values survive a plane cut (math-model 056ax): main theorems

`x` finitely many different rays, `T` any list of bases, `p ≠ 0` the direction from which one looks (`p = x X` in the text, or no ray on the line of `p`: "`X` possibly absent"), `a`, `b` axes of the
horizontal plane.  No hypothesis on colourings of the whole list, except where the text has one.
-/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches WindingNumber TypeCosts
set_option linter.unusedSectionVars false

namespace PrescribedCuts

variable {V : Type} [Fintype V] {x : V → E} {T D : Finset (Finset V)} {p a b n : E} {P₀ P₁ : Set V} {X u w h v y : V}

/-! ### Section 1 -/

/-- **The assignment of a choice of slots.**  If the selected active rays are independent, no two 1s are perpendicular, `X` is 0, every basis is met except possibly some untouched ones, and if no
chosen slot is marked, the prescriptions are obeyed. -/
theorem assignment (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (A : Axes p a b) {s : Set V → ZMod 4} (hs : Independent x p a b s) :
    (∀ u ∈ pick x p a b s, ∀ w ∈ pick x p a b s, u ≠ w → ⟪x u, x w⟫_ℝ ≠ 0) ∧ (∀ u ∈ pick x p a b s, ∀ r : ℝ, x u ≠ r • p) ∧
      (∀ t ∈ T, (∀ u ∈ t, u ∉ pick x p a b s) → t ∈ untouched x T p) ∧
      ((∀ u ∈ P₁, Off x p u) → (∀ g, ¬Marked x p a b P₀ P₁ g (s g)) → Obeys P₀ P₁ (pick x p a b s)) :=
  ⟨(pick_ok hx hp A hs).1, (pick_ok hx hp A hs).2.1, fun _ ht n => ((pick_misses hx hT hp A hs ht).1 n).1, fun h1 k => pick_obeys h1 hx hp k⟩

/-- **The prices 1, 2, 3**: `Z = 1` for one active zero, `3` for one active one, `2` for either bit on a horizontal. -/
theorem prices (hx : IsRays x) (hp : p ≠ 0) :
    (Active x p u → marks x p a b {u} ∅ = 1 ∧ marks x p a b ∅ {u} = 3) ∧ (Horizontal x p u → marks x p a b {u} ∅ = 2 ∧ marks x p a b ∅ {u} = 2) := by
  constructor
  · intro hu
    obtain ⟨h1, h2⟩ := marks_single (a := a) (b := b) hx hp hu.2
    rw [h1, h2]; unfold requestPrice; rw [ite_eq_left hu, ite_eq_left hu]; exact ⟨rfl, rfl⟩
  · intro hu
    obtain ⟨h1, h2⟩ := marks_single (a := a) (b := b) hx hp (hu.off hx hp)
    have n : ¬Active x p u := fun k => k.1 hu
    rw [h1, h2]; unfold requestPrice; rw [ite_eq_right n, ite_eq_right n, ite_eq_left hu]; exact ⟨rfl, rfl⟩

/-- **The theorem of section 1.**  If no assignment with the prescriptions meets every basis with `X` zero, then `K ≥ 0`, `c(G) ≤ K` for every group, and the sum of `c(G)` over an antichain of
groups is at most `K = t − 4 + Z`.  A one may not be requested on the line of `p` (`h1`); that request cannot be met and costs nothing. -/
theorem penalties (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocked x T p P₀ P₁) (h1 : ∀ u ∈ P₁, Off x p u) (A : Axes p a b) :
    0 ≤ budgetK x T p a b P₀ P₁ ∧ (∀ g, rise (net x T p a b P₀ P₁ g) ≤ budgetK x T p a b P₀ P₁) ∧
      ∀ C : Finset (Set V), (∀ g ∈ C, ∀ g' ∈ C, ¬ZeroReach (block x p) (ActiveOrth x p) (colour x p a b) g g') →
        ∑ g ∈ C, rise (net x T p a b P₀ P₁ g) ≤ budgetK x T p a b P₀ P₁ :=
  ⟨budget_nonneg hx hT hp hB h1 A, group_bound hx hT hp hB h1 A, antichain_bound hx hT hp hB h1 A⟩

/-- **Equality** (third point of the introduction, with prescriptions): if `c(G) = K` for some group, there are four independent choices of slots, and in each of them (bases met) − (marked slots
chosen) is exactly `t − 1`. -/
theorem equality_choices (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocked x T p P₀ P₁) (h1 : ∀ u ∈ P₁, Off x p u) (A : Axes p a b) {g : Set V}
    (hg : rise (net x T p a b P₀ P₁ g) = budgetK x T p a b P₀ P₁) :
    ∃ s : ZMod 4 → Set V → ZMod 4, ∀ i, Independent x p a b (s i) ∧ ∑ g, net x T p a b P₀ P₁ g (s i g) = (untouched x T p).card - 1 := by
  have hd := antichain_dual (grp := block x p) (adj := ActiveOrth x p) (groups_proper hp A) {g} (by simpa using not_self hx hp A g)
  refine ⟨better (net x T p a b P₀ P₁) _ _, fun i => weights_equal (fun _ _ => active_symm) (groups_proper hp A) (net_free hx hT hp hB h1 A) hd ?_ i⟩
  rw [budget_eq hx hT hp hB h1 A, ← hg]; simp

/-- **"At equality in the original group bound we obtain four assignments, each missing exactly one untouched basis."** -/
theorem equality_misses (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (A : Axes p a b) {g : Set V}
    (hg : rise (net x T p a b ∅ ∅ g) = (untouched x T p).card - 4) :
    ∃ s : ZMod 4 → Set V → ZMod 4, ∀ i, Independent x p a b (s i) ∧ ∃! t, t ∈ T ∧ ∀ u ∈ t, u ∉ pick x p a b (s i) := by
  have m0 : ∀ g i, mark x p a b (∅ : Set V) ∅ g i = 0 := fun g i => by
    unfold mark; rw [ite_eq_right]; rintro ⟨u, -, -, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> exact h
  obtain ⟨s, hs⟩ := equality_choices hx hT hp (blocked_empty.2 hB) (by simp) A (g := g) (by rw [hg]; unfold budgetK; rw [marks_empty]; simp)
  refine ⟨s, fun i => ⟨(hs i).1, ?_⟩⟩
  obtain ⟨ind, e⟩ := hs i
  unfold net at e
  simp only [m0] at e
  have e2 := sum_occurs hx hT ind
  have e3 : ((met x T p a b (s i)).card : ℤ) = (untouched x T p).card - 1 := by rw [← e, ← e2]; push_cast; simp
  have c := Finset.card_sdiff_add_card_eq_card (show met x T p a b (s i) ⊆ untouched x T p from Finset.filter_subset _ _)
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 (show (untouched x T p \ met x T p a b (s i)).card = 1 by omega)
  have k : ∀ t' ∈ T, (∀ u ∈ t', u ∉ pick x p a b (s i)) ↔ t' ∈ untouched x T p \ met x T p a b (s i) := fun t' ht' =>
    (pick_misses hx hT hp A ind ht').trans Finset.mem_sdiff.symm
  have ht0 : t ∈ untouched x T p \ met x T p a b (s i) := by rw [ht]; exact Finset.mem_singleton_self t
  have htT := (mem_untouched.1 (Finset.mem_sdiff.1 ht0).1).1
  exact ⟨t, ⟨htT, (k t htT).2 ht0⟩, fun t' h' => Finset.mem_singleton.1 (ht ▸ (k t' h'.1).1 h'.2)⟩

/-! ### Section 2 -/

/-- **The cover with the same budget.**  Weight `1 + wᵢ(G)` (nonnegative) on slot `i` of `G`: directed simple cycles visit the slots at least so often, with total winding at most `g + t − 1`, and
`e + ∑ (θ − 90°)/90° ≤ K` (1); between two groups a step costs `(θ − 90°)/90°` for the turn `θ` of any two perpendicular active rays that give it. -/
theorem cover (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocked x T p P₀ P₁) (h1 : ∀ u ∈ P₁, Off x p u) (A : Axes p a b) :
    (∀ s : Slot (blocks x p) 4, (cutWeight x T p a b P₀ P₁ s : ℤ) = 1 + net x T p a b P₀ P₁ s.1 s.2) ∧
    (∃ L : List (List (Slot (blocks x p) 4)), RingCover (cutGraph x p a b) (cutWeight x T p a b P₀ P₁) L ∧
      (L.map (winding (slotAngle (blockPhase x p a b)))).sum ≤ (blocks x p).card + (untouched x T p).card - 1 ∧
      ∑ s, ((ringVisits L s : ℝ) - cutWeight x T p a b P₀ P₁ s) + total (slotPrice (blockPhase x p a b)) L ≤ budgetK x T p a b P₀ P₁) ∧
    ∀ u w, ∀ o : ActiveOrth x p u w, block x p u ≠ block x p w →
      slotPrice (blockPhase x p a b) (⟨_, mem_blocks o.1.2⟩, colour x p a b u) ((⟨_, mem_blocks o.2.1.2⟩, colour x p a b w) : Slot (blocks x p) 4) =
        (turn p a b (x u) (x w) - Real.pi / 2) / (Real.pi / 2) :=
  ⟨cutWeight_eq, slots_cover hx hT hp hB h1 A, fun _ _ o n => slot_price_rays hx hT hp A o n⟩

/-- **The starting point of 051n** (`WindingNumber.groups_free`: no choice of slots works), derived from the assignment of section 1. -/
theorem old_stuck (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (A : Axes p a b) (s : Set V → ZMod 4)
    (hs : ∀ u w, ActiveOrth x p u w → ¬(colour x p a b u = s (group x p u) ∧ colour x p a b w = s (group x p w))) :
    ∃ t ∈ untouched x T p, ∀ u ∈ t, colour x p a b u ≠ s (group x p u) := by
  have ind : Independent x p a b s := fun u w o => by rw [block_active o.1, block_active o.2.1]; exact hs u w o
  obtain ⟨k1, k2, -⟩ := pick_ok hx hp A ind
  obtain ⟨t, ht, n⟩ := hB _ k1 k2
  have hu := ((pick_misses hx hT hp A ind ht).1 n).1
  refine ⟨t, hu, fun u h e => n u h ((mem_pick_active (active_of_untouched hx hT hu h)).2 ?_)⟩
  rw [block_active (active_of_untouched hx hT hu h)]; exact e

/-- **Section 3 of 051n** (`slots_from_pole`: only the groups with active rays, no prescriptions) follows from `old_stuck`. -/
theorem old_cover (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (A : Axes p a b) :
    ∃ L : List (List (Slot (activeGroups x p) 4)),
      RingCover (slotGraph (activeGraph x p) (group x p) (colour x p a b) (activeGroups x p)) (fun s => 1 + occ x T p a b s.1 s.2) L ∧
      (L.map (winding (slotAngle (groupPhase x p a b)))).sum ≤ (activeGroups x p).card + (untouched x T p).card - 1 ∧
      ∑ s, ((ringVisits L s : ℝ) - (1 + occ x T p a b s.1 s.2 : ℕ)) + total (slotPrice (groupPhase x p a b)) L ≤ (untouched x T p).card - 4 := by
  obtain ⟨L, h1, h2, h3⟩ := slot_cover ({ WindingNumber.dial hx hT hp A with stuck := old_stuck hx hT hp hB A } :
    Clock (activeGraph x p) (group x p) (colour x p a b) (untouched x T p) (activeGroups x p) (groupPhase x p a b))
  refine ⟨L, h1, by linarith, ?_⟩
  rw [untouched_three hT] at h3
  push_cast at h3
  have : ∀ s : Slot (activeGroups x p) 4, (slotWeight (group x p) (colour x p a b) (untouched x T p) s : ℝ) = (1 + occ x T p a b s.1 s.2 : ℕ) := fun _ => rfl
  simp only [this] at h3
  linarith

/-! ### Section 3 -/

/-- **The example of the introduction**: `t = 6`, deleting the two untouched bases `D` forces the active ray `y` to one if `X` is zero.  An active `v` outside the group of `y` that still occurs twice in
untouched bases has a horizontal neighbour with a perpendicular horizontal mate. -/
theorem two_deleted (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (h6 : (untouched x T p).card = 6) (hD : D ⊆ untouched x T p) (h2 : D.card = 2) (hy : Active x p y)
    (hF : Forces x (T \ D) p y) (hv : Active x p v) (n : ¬SameGroup x p v y) (hm : 2 ≤ mult x (T \ D) p v) :
    ∃ h h', Horizontal x p h ∧ Horizontal x p h' ∧ Orth x h v ∧ Orth x h h' ∧ 1 ≤ meeting x (T \ D) p h' := by
  obtain ⟨h, h', k1, k2, k3, k4, k5⟩ := deleted_pair hx hT hp hD hy hF hv n (by omega)
  exact ⟨h, h', k1, k2, k3, k4, by omega⟩

/-- **"Outside the group of `y` every unpaired horizontal has neighbours in at most one remaining untouched basis, and so has a free singleton."** -/
theorem two_deleted_one (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (h6 : (untouched x T p).card = 6) (hD : D ⊆ untouched x T p) (h2 : D.card = 2) (hy : Active x p y)
    (hF : Forces x (T \ D) p y) :
    (∀ h, Horizontal x p h → ¬Orth x h y → (∀ h', Horizontal x p h' → ¬Orth x h h') → meeting x (T \ D) p h ≤ 1) ∧
      ∀ v, Active x p v → v ≠ y → (∀ h, Horizontal x p h → ¬Orth x h v) → mult x (T \ D) p v ≤ 1 := by
  obtain ⟨-, k1, -, k3⟩ := deleted_tests hx hT hp hD hy hF
  exact ⟨fun h hh n m => by have := k1 h hh n fun h' hh' o => absurd o (m h' hh'); omega, fun v hv n m => by have := k3 v hv n m; omega⟩

/-- **One simple directed cycle.**  In the situation of `two_deleted` (more generally `t = |D| + 4`): every group has `c(G) ≤ 1`; one with `c(G) = 1` is constant plus one on a proper run; and if at
least two groups have `c(G) > 0`, there is a simple directed cycle of right angles between active rays of different groups that visits all of them, enters each at the first slot of its run and leaves
it at the last; it leaves a constant group one quarter turn before its entry; every turn lies strictly between 90 and 180 degrees, and the excesses over 90 degrees add up to 90 degrees. -/
theorem deleted_cycle (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hD : D ⊆ untouched x T p) (ht : (untouched x T p).card = D.card + 4) (hy : Active x p y)
    (hF : Forces x (T \ D) p y) (A : Axes p a b) :
    (∀ g, rise (net x (T \ D) p a b {y} ∅ g) ≤ 1) ∧ (∀ g, 0 < rise (net x (T \ D) p a b {y} ∅ g) → ∃ I O, Run (net x (T \ D) p a b {y} ∅ g) I O) ∧
    ((∃ g g', g ≠ g' ∧ 0 < rise (net x (T \ D) p a b {y} ∅ g) ∧ 0 < rise (net x (T \ D) p a b {y} ∅ g')) →
      ∃ l : List (Arrow (block x p) (ActiveOrth x p)), IsCycle from' to' l ∧ (∀ g, 0 < rise (net x (T \ D) p a b {y} ∅ g) → g ∈ l.map from') ∧
      (∀ e ∈ l, ∀ e' ∈ l, to' e = from' e' →
        (0 < rise (net x (T \ D) p a b {y} ∅ (to' e)) ∧ Run (net x (T \ D) p a b {y} ∅ (to' e)) (colour x p a b e.1.2) (colour x p a b e'.1.1)) ∨
        ((∀ i j, net x (T \ D) p a b {y} ∅ (to' e) i = net x (T \ D) p a b {y} ∅ (to' e) j) ∧ colour x p a b e'.1.1 = colour x p a b e.1.2 - 1 ∧
          ∃ h h', Horizontal x p h ∧ Horizontal x p h' ∧ Orth x h h' ∧ Orth x h e.1.2 ∧ Orth x h' e'.1.1)) ∧
      (l.map fun e => turn p a b (x e.1.1) (x e.1.2) - Real.pi / 2).sum = Real.pi / 2 ∧
      ∀ e ∈ l, Real.pi / 2 < turn p a b (x e.1.1) (x e.1.2) ∧ turn p a b (x e.1.1) (x e.1.2) < Real.pi) := by
  obtain ⟨r, L, hL, hb⟩ := deleted_ring hx hT hp hD hy hF ht A
  refine ⟨r, fun g hg => run_of_rise (le_antisymm (r g) hg), fun two => ?_⟩
  obtain ⟨-, -, l, h1, h2, h3, h4, h5⟩ := one_ring hx (Bases.rest hT) hp A hL hb two
  exact ⟨l, h1, h2, h3, h4, fun e he => ⟨(h5 e he).1, (h5 e he).2.1⟩⟩

/-! ### Section 4: `four_failures_hor`, `four_failures_free` in `Failures.lean` give `FourFailures`; its consequences -/

section locate
variable {A H₀ H₁ : Set V} {c : ZMod 4 → Set V} {B : ZMod 4 → Finset V} (F : FourFailures x T p A H₀ H₁ c B) (hx : IsRays x) (hp : p ≠ 0)
include F hx hp

/-- **Location with prescribed zeros**: fewer than `|J|` zeros on active rays outside the group, `J` any set of the four bases: some selection misses a member of `J` and obeys all these requests. -/
theorem locate_zeros {J : Finset (Finset V)} (hJ : ∀ t ∈ J, t ∈ untouched x T p ∧ ∀ u ∈ t, u ∉ A) {P : Finset V} (hP : ∀ u ∈ P, Active x p u ∧ u ∉ A) (hc : P.card < J.card) :
    ∃ i, B i ∈ J ∧ ∀ u ∈ P, u ∉ c i := by
  have : ∑ u ∈ P, zeroCharge x p A H₀ H₁ u ≤ ∑ _u ∈ P, 1 := Finset.sum_le_sum fun u hu => by
    unfold zeroCharge requestPrice
    split_ifs with h1 h2 h3 h4 h5
    · exact Nat.zero_le _
    · exfalso
      have o := F.once u (hP u hu).1 (hP u hu).2
      have : ones c u = Finset.univ := by ext i; simp [ones, F.always u h2 i]
      rw [this, Finset.card_univ, ZMod.card] at o; omega
    · exact absurd h3 (hP u hu).2
    · exact le_rfl
    · exact absurd (hP u hu).1 h4
    · exact Nat.zero_le _
  obtain ⟨i, h1, h2⟩ := F.locate hx hp (fun t ht => (F.range t).2 (hJ t ht)) P ∅ (by simp at this ⊢; omega)
  exact ⟨i, h1, h2.1⟩

/-- **"A one requested in `G` occurs in some column missing a member of any three-element `J`."** -/
theorem locate_one {J : Finset (Finset V)} (hJ : ∀ t ∈ J, t ∈ untouched x T p ∧ ∀ u ∈ t, u ∉ A) (h3 : 3 ≤ J.card) (hu : u ∈ A) : ∃ i, B i ∈ J ∧ u ∈ c i := by
  have t := F.twice u hu
  have : ∑ w ∈ ({u} : Finset V), oneCharge x p A H₀ H₁ w ≤ 2 := by
    rw [Finset.sum_singleton]
    unfold oneCharge
    split_ifs with h1 h2
    · exfalso
      have : ones c u = ∅ := Finset.filter_eq_empty_iff.2 fun i _ => F.never u h1 i
      rw [this] at t; simp at t
    · omega
    · exact le_rfl
  obtain ⟨i, h1, h2⟩ := F.locate hx hp (fun t ht => (F.range t).2 (hJ t ht)) ∅ {u} (by simp only [Finset.sum_empty, zero_add]; omega)
  exact ⟨i, h1, h2.2 u (Finset.mem_singleton_self u)⟩

end locate

/-- **`t = 6`, a repeated ray `v` without a horizontal neighbour**: four assignments with `X` zero that miss the four untouched bases outside the two on `v`; every other active `y` is 0 in three of
them and 1 in one. -/
theorem repeated_ray (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (hv : Active x p v) (hn : ∀ h, Horizontal x p h → ¬Orth x h v)
    (h6 : (untouched x T p).card = 6) (h2 : mult x T p v = 2) : ∃ c B, FourFailures x T p {v} ∅ ∅ c B ∧ (∀ t, (∃ i, B i = t) ↔ t ∈ untouched x T p ∧ v ∉ t) ∧
      ∀ y, Active x p y → y ≠ v → (ones c y).card = 1 ∧ (ones c y)ᶜ.card = 3 := by
  obtain ⟨c, B, F⟩ := four_failures_free hx hT hp hB hv hn (by omega)
  refine ⟨c, B, F, fun t => (F.range t).trans (and_congr_right fun _ => ⟨fun k hv => k v hv rfl, fun k u hu e => k (by rwa [← show u = v from e])⟩), fun y hy n => ?_⟩
  have := F.once y hy n
  exact ⟨this, by rw [Finset.card_compl, this, ZMod.card]⟩

/-! ### Section 5: for an uncolourable list with all bases -/

/-- **Section 5 in the words of the text**: all bases of the rays, no colouring, `X ⊥ h` without a common basis, `k(X) + k(h) = T − 4`. -/
theorem extra_pair (hx : IsRays x) (hu : NoColours (orthGraph x) (allBases x)) (o : Orth x X h) (hn : ∀ t ∈ allBases x, ¬(X ∈ t ∧ h ∈ t))
    (hk : beside x (allBases x) X + beside x (allBases x) h + 4 = (allBases x).card) :
    ∃ (c : ZMod 4 → Set V) (B : ZMod 4 → Finset V), Function.Injective B ∧
    (∀ t, (∃ i, B i = t) ↔ t ∈ allBases x ∧ ∀ u ∈ t, ¬Orth x X u ∧ ¬Orth x h u) ∧
    (∀ i, Colours (orthGraph x) ((allBases x).erase (B i)) (c i) ∧ X ∉ c i ∧ h ∉ c i) ∧
    (∀ y, y ≠ X → y ≠ h → ¬Orth x X y → ¬Orth x h y → (ones c y).card = 1) ∧
    ∀ y i j, i ≠ j → (∀ c, Colours (orthGraph x) (allBases x \ {B i, B j}) c → y ∈ c) → (Orth x X y ∨ Orth x h y) ∧ y ≠ X ∧ y ≠ h := by
  have hn' := no_common (T := allBases x) (fun t ht => mem_allBases.2 ht) hx o hn
  have hB : Blocks x (allBases x) (x X) := fun c h1 _ => by
    by_contra! k
    exact hu c ⟨fun u hu w hw a => h1 u hu w hw a.1 a.2, k⟩
  obtain ⟨c, B, h1, h2, h3, h4⟩ := equal_pair hx (allBases_bases x) o hn' hB hk
  refine ⟨c, B, h1, h2, h3, h4, fun y i j n hf => ?_⟩
  obtain ⟨k1, k2⟩ := (h2 (B i)).1 ⟨i, rfl⟩
  obtain ⟨k3, k4⟩ := (h2 (B j)).1 ⟨j, rfl⟩
  exact equal_pair_forced hx (allBases_bases x) o hn' hB hk k1 k2 k3 k4 (fun e => n (h1 e)) fun c hc _ _ => hf c hc

end PrescribedCuts
