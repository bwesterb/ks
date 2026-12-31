import SwitchOffCap.Finite

/-!
# Switching off a whole cap costs fourteen rays: main theorems (math-model 065)  READ THIS

Definitions: `Statement.lean`.  The exact value with its examples: `Examples.lean` (`cost`).  No hypothesis from a computation is used: the enumeration of
graphs is run by the kernel (`Runs.lean`, `RunsRef.lean`).
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open Exchange Cutting

namespace SwitchOffCap

variable {V : Type} {x : V → E} {A : Set V}

/-! ### Caps and coherence -/

/-- Two vectors less than 45 degrees from the line of `p`: with the signs of `p·u`, `p·v` their dot product is positive. -/
theorem near_pos {p u v : E} (hu : Near p u) (hv : Near p v) : 0 < ⟪p, u⟫_ℝ * ⟪p, v⟫_ℝ * ⟪u, v⟫_ℝ := by
  unfold Near at hu hv
  have p0 : 0 < ⟪p, p⟫_ℝ := self_pos (by rintro rfl; simp at hu)
  simp only [← real_inner_self_eq_norm_sq] at hu hv
  set P := ⟪p, p⟫_ℝ
  set a := ⟪p, u⟫_ℝ
  set b := ⟪p, v⟫_ℝ
  -- Cauchy-Schwarz for the parts of `u` and `v` at a right angle to `p`
  have cs := real_inner_mul_inner_self_le (P • u - a • p) (P • v - b • p)
  have e1 : ∀ w z : E, ⟪P • w - ⟪p, w⟫_ℝ • p, P • z - ⟪p, z⟫_ℝ • p⟫_ℝ = P * (P * ⟪w, z⟫_ℝ - ⟪p, w⟫_ℝ * ⟪p, z⟫_ℝ) := by
    intro w z
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm p w]; ring
  rw [e1 u v, e1 u u, e1 v v] at cs
  have a2 : 0 < a ^ 2 := by nlinarith [mul_nonneg p0.le (real_inner_self_nonneg (x := u))]
  have b2 : 0 < b ^ 2 := by nlinarith [mul_nonneg p0.le (real_inner_self_nonneg (x := v))]
  have U0 : 0 ≤ P * ⟪u, u⟫_ℝ - a * a := by have := real_inner_mul_inner_self_le p u; linarith
  have V0 : 0 ≤ P * ⟪v, v⟫_ℝ - b * b := by have := real_inner_mul_inner_self_le p v; linarith
  have k : (P * ⟪u, v⟫_ℝ - a * b) ^ 2 < (a * b) ^ 2 := by
    have h1 : (P * ⟪u, v⟫_ℝ - a * b) ^ 2 ≤ (P * ⟪u, u⟫_ℝ - a * a) * (P * ⟪v, v⟫_ℝ - b * b) := by
      have : P ^ 2 * (P * ⟪u, v⟫_ℝ - a * b) ^ 2 ≤ P ^ 2 * ((P * ⟪u, u⟫_ℝ - a * a) * (P * ⟪v, v⟫_ℝ - b * b)) := by nlinarith [cs]
      exact le_of_mul_le_mul_left this (by positivity)
    have h2 : (P * ⟪u, u⟫_ℝ - a * a) * (P * ⟪v, v⟫_ℝ - b * b) ≤ (P * ⟪u, u⟫_ℝ - a * a) * b ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) U0
    have h3 : (P * ⟪u, u⟫_ℝ - a * a) * b ^ 2 < a ^ 2 * b ^ 2 := mul_lt_mul_of_pos_right (by nlinarith) b2
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ < _ := h3
      _ = _ := by ring
  have k2 : 0 < P * (a * b * ⟪u, v⟫_ℝ) := by nlinarith [sq_nonneg (P * ⟪u, v⟫_ℝ)]
  exact pos_of_mul_pos_right k2 p0.le

/-- **Rays in one open cap of 45 degrees are coherent**: orient them towards the pole. -/
theorem InCap.coherent {p : E} (h : InCap x p A) : Coherent x A := by
  refine ⟨fun a => if 0 < ⟪p, x a⟫_ℝ then 1 else -1, fun a _ => by dsimp only; split_ifs <;> simp, fun a ha b hb _ => ?_⟩
  have k := near_pos (h a ha) (h b hb)
  rw [real_inner_smul_left, real_inner_smul_right]
  dsimp only
  rcases lt_trichotomy ⟪p, x a⟫_ℝ 0 with a0 | a0 | a0
  · rcases lt_trichotomy ⟪p, x b⟫_ℝ 0 with b0 | b0 | b0
    · rw [ite_eq_right (not_lt.2 a0.le), ite_eq_right (not_lt.2 b0.le)]
      have := pos_of_mul_pos_right k (mul_pos_of_neg_of_neg a0 b0).le
      linarith
    · rw [b0] at k; simp at k
    · rw [ite_eq_right (not_lt.2 a0.le), ite_eq_left b0]
      have := neg_of_mul_pos_right k (mul_neg_of_neg_of_pos a0 b0).le
      linarith
  · rw [a0] at k; simp at k
  · rcases lt_trichotomy ⟪p, x b⟫_ℝ 0 with b0 | b0 | b0
    · rw [ite_eq_left a0, ite_eq_right (not_lt.2 b0.le)]
      have := neg_of_mul_pos_right k (mul_neg_of_pos_of_neg a0 b0).le
      linarith
    · rw [b0] at k; simp at k
    · rw [ite_eq_left a0, ite_eq_left b0]
      have := pos_of_mul_pos_right k (mul_pos a0 b0).le
      linarith

/-! ### Section 1: the pentagon rule -/

/-- In `ℤ/5`: a set without a pattern `i, i+1, i+3` has at most three members, and three only if they are consecutive. -/
theorem five_places : ∀ I : Finset (ZMod 5), (∀ i, ¬(i ∈ I ∧ i + 1 ∈ I ∧ i + 3 ∈ I)) → I.card ≤ 3 ∧ (I.card = 3 → ∃ i, I = {i, i + 1, i + 2}) := by
  decide

/-- **The pentagon rule.**  `y 0, …, y 4` five different rays, each at a right angle to the next (cyclically), `n i` the normal of `y i`, `y (i+1)`.  If
the normals with index in `I` can be oriented with positive mutual dot products, then `I` has at most three members, and three only if they are
consecutive. -/
theorem pentagon_rule {y n : ZMod 5 → E} (R : Ring 5 y n) {I : Finset (ZMod 5)} (h : Coherent n I) :
    I.card ≤ 3 ∧ (I.card = 3 → ∃ i, I = {i, i + 1, i + 2}) := by
  refine five_places I fun i ⟨h1, h2, h3⟩ => ?_
  have ne : ∀ j : ZMod 5, j ≠ 0 → i ≠ i + j := fun j hj e => hj (by simpa using e.symm)
  have np := R.not_parallel
  have o1 := R.orth i
  have o2 := R.orth (i + 1)
  have o3 := R.orth (i + 2)
  have o4 := R.orth (i + 3)
  have o5 := R.orth (i + 4)
  have r1 := R.right i
  have r2 := R.right (i + 1)
  have r3 := R.right (i + 3)
  have a1 : i + 1 + 1 = i + 2 := by ring
  have a2 : i + 2 + 1 = i + 3 := by ring
  have a3 : i + 3 + 1 = i + 4 := by ring
  have a4 : i + 4 + 1 = i := by rw [add_assoc, show (4 : ZMod 5) + 1 = 0 by decide, add_zero]
  rw [a1] at o2 r2; rw [a2] at o3; rw [a3] at o4 r3; rw [a4] at o5
  have d : ∀ j k : ZMod 5, j ≠ k → i + j ≠ i + k := fun j k hjk e => hjk (add_left_cancel e)
  have z : i = i + 0 := (add_zero i).symm
  -- the diagonals are not right angles
  have uniq : ∀ a b c d : ZMod 5, a ≠ b → c ≠ d → ⟪y c, y a⟫_ℝ = 0 → ⟪y c, y b⟫_ℝ = 0 → ⟪y d, y a⟫_ℝ = 0 → ⟪y d, y b⟫_ℝ = 0 → False := by
    intro a b c d ab cd h1 h2 h3 h4
    obtain ⟨r, hr⟩ := BowTies.perp_unique (R.ne_zero a) (R.ne_zero c) (np a b ab) h1 h2 h3 h4
    exact np c d cd r hr
  have ac : ⟪y i, y (i + 2)⟫_ℝ ≠ 0 := fun o => uniq (i + 2) (i + 4) i (i + 3) (d _ _ (by decide)) (ne 3 (by decide)) o (sy o5) (sy o3) o4
  have be : ⟪y (i + 1), y (i + 4)⟫_ℝ ≠ 0 := fun o => uniq (i + 2) (i + 4) (i + 1) (i + 3) (d _ _ (by decide)) (d _ _ (by decide)) o2 o (sy o3) o4
  have ce : ⟪y (i + 2), y (i + 4)⟫_ℝ ≠ 0 := fun o => uniq i (i + 2) (i + 1) (i + 4) (ne 2 (by decide)) (d _ _ (by decide)) (sy o1) o2 o5 (sy o)
  have k := three_negative (R.ne_zero i) (R.ne_zero (i + 1)) (R.ne_zero (i + 2)) (R.ne_zero (i + 3)) (np i (i + 1) (ne 1 (by decide)))
    (np (i + 1) (i + 2) (d _ _ (by decide))) (np (i + 3) (i + 4) (d _ _ (by decide))) (np (i + 2) (i + 4) (d _ _ (by decide))) o1 o2 o3 o4 o5 ac be ce
    (R.normal_ne i) (R.normal_ne (i + 1)) (R.normal_ne (i + 3)) (R.left i) r1 (R.left (i + 1)) r2 (R.left (i + 3)) r3
  exact absurd (h.triple R.normal_ne h1 h2 h3) (not_lt.2 k.le)

/-- **Orientation of a ring of five** (065, section 1): signs exist that make all five diagonals positive. -/
theorem diagonals_positive {y n : ZMod 5 → E} (R : Ring 5 y n) (i : ZMod 5) (h : ∀ j, ⟪y j, y (j + 2)⟫_ℝ ≠ 0) :
    0 < ⟪y i, y (i + 2)⟫_ℝ * ⟪y i, y (i + 3)⟫_ℝ * ⟪y (i + 1), y (i + 3)⟫_ℝ * ⟪y (i + 1), y (i + 4)⟫_ℝ * ⟪y (i + 2), y (i + 4)⟫_ℝ := by
  have o1 := R.orth i
  have o2 := R.orth (i + 1)
  have o3 := R.orth (i + 2)
  have o4 := R.orth (i + 3)
  have o5 := R.orth (i + 4)
  have e2 := h (i + 2)
  have e4 := h (i + 4)
  rw [show i + 1 + 1 = i + 2 by ring] at o2
  rw [show i + 2 + 1 = i + 3 by ring] at o3
  rw [show i + 3 + 1 = i + 4 by ring] at o4
  rw [show i + 4 + 1 = i by rw [add_assoc, show (4 : ZMod 5) + 1 = 0 by decide, add_zero]] at o5
  rw [show i + 2 + 2 = i + 4 by ring] at e2
  rw [show i + 4 + 2 = i + 1 by rw [add_assoc, show (4 : ZMod 5) + 2 = 1 by decide]] at e4
  exact diagonals_pos (R.ne_zero _) (R.ne_zero _) (R.not_parallel _ _ fun e => absurd (add_left_cancel e) (by decide)) o1 o2 o3 o4 o5 (h i)
    (fun o => e4 (sy o)) e2

/-- **An island selection meets a ring of five whose five bases are required.**  If no ray of the ring is less than 45 degrees from `p`, then two of the
bases `y i, y (i+1), n i` have no ray in the cap about `p`.  So `p` is in no island of a system that contains the five bases. -/
theorem pentagon_island {y n : ZMod 5 → E} (R : Ring 5 y n) {p : E} (hp : ∀ i, ¬Near p (y i)) :
    ∃ i j, i ≠ j ∧ (∀ v, v = y i ∨ v = y (i + 1) ∨ v = n i → ¬Near p v) ∧ ∀ v, v = y j ∨ v = y (j + 1) ∨ v = n j → ¬Near p v := by
  classical
  let I : Finset (ZMod 5) := Finset.univ.filter fun i => Near p (n i)
  have h := (pentagon_rule R (I := I) (InCap.coherent (p := p) fun i hi => (Finset.mem_filter.1 hi).2)).1
  have c : 1 < Iᶜ.card := by rw [Finset.card_compl, ZMod.card]; omega
  obtain ⟨i, hi, j, hj, ne⟩ := Finset.one_lt_card.1 c
  have miss : ∀ i ∈ Iᶜ, ∀ v, v = y i ∨ v = y (i + 1) ∨ v = n i → ¬Near p v := by
    rintro i hi v (rfl | rfl | rfl)
    exacts [hp _, hp _, fun k => (Finset.mem_compl.1 hi) (Finset.mem_filter.2 ⟨Finset.mem_univ _, k⟩)]
  exact ⟨i, j, ne, miss i hi, miss j hj⟩

/-- **With four of the five bases required** (all but `y k, y (k+1), n k`): if no ray of the ring is in the cap about `p` and at most one required base
has no ray in the cap, then exactly one is missed, and the three others are consecutive. -/
theorem pentagon_island_four {y n : ZMod 5 → E} (R : Ring 5 y n) {p : E} {k j : ZMod 5} (one : ∀ i, i ≠ k → i ≠ j → Near p (n i)) :
    j ≠ k ∧ ¬Near p (n j) ∧ ¬Near p (n k) ∧ ∃ i, ∀ l, Near p (n l) ↔ l = i ∨ l = i + 1 ∨ l = i + 2 := by
  classical
  let I : Finset (ZMod 5) := Finset.univ.filter fun i => Near p (n i)
  have h := pentagon_rule R (I := I) (InCap.coherent (p := p) fun i hi => (Finset.mem_filter.1 hi).2)
  have mem : ∀ i, i ∈ I ↔ Near p (n i) := fun i => by simp [I]
  have sub : (({k, j} : Finset (ZMod 5))ᶜ) ⊆ I := fun i hi => by
    rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact (mem i).2 (one i hi.1 hi.2)
  have c1 := Finset.card_le_card sub
  rw [Finset.card_compl, ZMod.card] at c1
  have c2 : ({k, j} : Finset (ZMod 5)).card ≤ 2 := Finset.card_le_two
  have c3 : I.card = 3 := by have := h.1; omega
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_compl, ZMod.card, c3]; omega)
  have jk : j ≠ k := by
    rintro rfl
    have : ({j, j} : Finset (ZMod 5)).card = 1 := by simp
    omega
  obtain ⟨i, hi⟩ := h.2 c3
  refine ⟨jk, fun e => ?_, fun e => ?_, i, fun l => ?_⟩
  · have := (mem j).2 e; rw [← eq] at this; simp at this
  · have := (mem k).2 e; rw [← eq] at this; simp at this
  · rw [← mem, hi]; simp

/-! ### Section 2: the bound -/

/-- **A part that cannot be coloured** (1): `W` any finite set of rays, `A` coherent, all rays of `A` equal to 0.  If the bases and right angles inside
`W`, with the marked edges, cannot be satisfied, then `W` has at least 7 rays, and at least 14 together with the marked rays that are normals of edges
in `W`. -/
theorem part_bound (hx : IsRays x) (hA : Coherent x A) {W : Finset V} (h : Stuck x A W) :
    7 ≤ W.card ∧ 14 ≤ W.card + (normals x A (W : Set V)).ncard := bound hx hA h

/-- In a selection every base has exactly one ray with the value 1. -/
theorem exactly_one {c : Set V} (h : NoRightAngle x c) {t : Finset V} (ht : IsBase x t) (hc : ∃ a ∈ t, a ∈ c) : ∃! a, a ∈ t ∧ a ∈ c := by
  obtain ⟨a, ha, ac⟩ := hc
  refine ⟨a, ⟨ha, ac⟩, fun b hb => ?_⟩
  by_contra ne
  exact h b hb.2 a ac ne (ht.1 hb.1 ha ne).2

/-- If `A` cannot be 0 for some list of bases, then some connected component of the graph of the unmarked rays cannot be coloured. -/
theorem exists_component (hA : Coherent x A) {T : Set (Finset V)} (hT : ∀ t ∈ T, IsBase x t) (h : ¬CanSwitchOff x T A) :
    ∃ K : (H x A).ConnectedComponent, Stuck x A K.supp := by
  classical
  by_contra n
  push Not at n
  have k : ∀ K : (H x A).ConnectedComponent, _ := fun K => not_not.1 (n K)
  choose c h1 h2 h3 using k
  have conn : ∀ {a b}, (H x A).Adj a b → (H x A).connectedComponentMk a = (H x A).connectedComponentMk b :=
    fun h => SimpleGraph.ConnectedComponent.sound h.reachable
  refine h ⟨{a | a ∉ A ∧ a ∈ c ((H x A).connectedComponentMk a)}, ?_, fun a ha k => k.1 ha, fun t ht => ?_⟩
  · intro a ha b hb ne o
    have j : (H x A).Adj a b := ⟨ha.1, hb.1, ne, o⟩
    exact h1 _ a ha.2 b (by rw [conn j]; exact hb.2) j
  · obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := Finset.card_eq_three.1 (hT t ht).2
    obtain ⟨⟨-, o1⟩, ⟨-, o2⟩, ⟨-, o3⟩⟩ := SimpleGraph.is3Clique_triple_iff.1 (hT _ ht)
    -- two vertices of the base outside `A`, the third inside
    have two : ∀ {a b d : V}, a ∉ A → b ∉ A → d ∈ A → a ≠ b → ⟪x a, x b⟫_ℝ = 0 → ⟪x a, x d⟫_ℝ = 0 → ⟪x b, x d⟫_ℝ = 0 →
        ∃ u, (u = a ∨ u = b) ∧ u ∉ A ∧ u ∈ c ((H x A).connectedComponentMk u) := by
      intro a b d ha hb hd ne o1 o2 o3
      have j : (H x A).Adj a b := ⟨ha, hb, ne, o1⟩
      rcases h3 ((H x A).connectedComponentMk a) a rfl b (conn j).symm d ⟨j, hd, sy o2, sy o3⟩ with k | k
      · exact ⟨a, Or.inl rfl, ha, k⟩
      · exact ⟨b, Or.inr rfl, hb, by rw [← conn j]; exact k⟩
    have put : ∀ {u a b d : V}, u ∉ A → u ∈ c ((H x A).connectedComponentMk u) → u = a ∨ u = b ∨ u = d →
        ∃ u ∈ ({a, b, d} : Finset V), u ∈ {a | a ∉ A ∧ a ∈ c ((H x A).connectedComponentMk a)} := fun h1 h2 h3 => ⟨_, by simpa using h3, h1, h2⟩
    by_cases aA : a ∈ A
    · have bA : b ∉ A := fun k => hA.not_orth aA k ab o1
      have dA : d ∉ A := fun k => hA.not_orth aA k ad o2
      obtain ⟨u, hu, h1, h2⟩ := two bA dA aA bd o3 (sy o1) (sy o2)
      exact put h1 h2 (by tauto)
    by_cases bA : b ∈ A
    · have dA : d ∉ A := fun k => hA.not_orth bA k bd o3
      obtain ⟨u, hu, h1, h2⟩ := two aA dA bA ad o2 o1 (sy o3)
      exact put h1 h2 (by tauto)
    by_cases dA : d ∈ A
    · obtain ⟨u, hu, h1, h2⟩ := two aA bA dA ab o1 o2 o3
      exact put h1 h2 (by tauto)
    · have j1 : (H x A).Adj a b := ⟨aA, bA, ab, o1⟩
      have j2 : (H x A).Adj a d := ⟨aA, dA, ad, o2⟩
      have j3 : (H x A).Adj b d := ⟨bA, dA, bd, o3⟩
      rcases h2 ((H x A).connectedComponentMk a) a rfl b (conn j1).symm d (conn j2).symm j1 j3 j2 with k | k | k
      · exact put aA k (Or.inl rfl)
      · exact put bA (by rw [← conn j1]; exact k) (Or.inr (Or.inl rfl))
      · exact put dA (by rw [← conn j2]; exact k) (Or.inr (Or.inr rfl))

/-- **The component statement.**  A finite family, `A` coherent; if the rays of `A` cannot be 0 together (for some list `T` of bases), then **one** connected
component `K` of the graph of the unmarked rays cannot be coloured; it contains no ray of `A`, has at least 7 rays, and at least 14 together with the rays
of `A` that are normals of its edges. -/
theorem component [Finite V] (hx : IsRays x) (hA : Coherent x A) {T : Set (Finset V)} (hT : ∀ t ∈ T, IsBase x t) (h : ¬CanSwitchOff x T A) :
    ∃ K : (H x A).ConnectedComponent, Stuck x A K.supp ∧ (∀ a ∈ K.supp, a ∉ A) ∧ 7 ≤ K.supp.ncard ∧ 14 ≤ K.supp.ncard + (normals x A K.supp).ncard := by
  classical
  obtain ⟨K, hK⟩ := exists_component hA hT h
  have fin := K.supp.toFinite
  have b := bound hx hA (W := fin.toFinset) (by rwa [fin.coe_toFinset])
  rw [fin.coe_toFinset, ← Set.ncard_eq_toFinset_card _ fin] at b
  refine ⟨K, hK, fun a ha aA => ?_, b⟩
  -- a ray of `A` is alone in its component
  have alone : K.supp ⊆ {a} := by
    intro u hu
    have r : (H x A).Reachable a u := SimpleGraph.ConnectedComponent.exact (ha.trans hu.symm)
    obtain ⟨w⟩ := r
    cases w with
    | nil => rfl
    | cons j _ => exact absurd aA j.1
  have := Set.ncard_le_ncard alone
  rw [Set.ncard_singleton] at this
  omega

/-- **The lower bound.**  `A` coherent (any number `r` of rays): if they cannot be 0 together, the family has at least 14 and at least `r + 7` rays.
(For `r = 1, 2` the bound is true, but not sharp.) -/
theorem lower_bound [Fintype V] (hx : IsRays x) {A : Finset V} (hA : Coherent x (A : Set V)) {T : Set (Finset V)} (hT : ∀ t ∈ T, IsBase x t)
    (h : ¬CanSwitchOff x T A) : max 14 (A.card + 7) ≤ Fintype.card V := by
  classical
  obtain ⟨K, -, hKA, h7, h14⟩ := component hx hA hT h
  have dis : Disjoint K.supp (A : Set V) := Set.disjoint_left.2 hKA
  have un := Set.ncard_union_eq dis
  have le : (K.supp ∪ (A : Set V)).ncard ≤ Fintype.card V := by rw [← Nat.card_eq_fintype_card]; exact Set.ncard_le_card _
  rw [Set.ncard_coe_finset] at un
  have nA : (normals x (A : Set V) K.supp).ncard ≤ A.card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun p ⟨_, _, _, _, m⟩ => m.2.1) (Finset.finite_toSet A)
  exact max_le (by omega) (by omega)

/-- **On any thirteen real rays (or fewer), all rays in any one open cap of 45 degrees can be 0 together**, with all bases of the family required. -/
theorem thirteen [Fintype V] (hx : IsRays x) (h13 : Fintype.card V ≤ 13) (p : E) : CanSwitchOff x (allBases x) {a | Near p (x a)} := by
  classical
  by_contra h
  have e : (({a | Near p (x a)} : Finset V) : Set V) = {a | Near p (x a)} := by ext a; simp
  have := lower_bound hx (A := ({a | Near p (x a)} : Finset V)) (T := allBases x) (by rw [e]; exact InCap.coherent (p := p) fun a ha => ha) (fun t ht => ht)
    (by rw [e]; exact h)
  omega

/-- The same for any coherent set on at most thirteen rays. -/
theorem thirteen_coherent [Fintype V] (hx : IsRays x) (h13 : Fintype.card V ≤ 13) (hA : Coherent x A) : CanSwitchOff x (allBases x) A := by
  classical
  by_contra h
  have e : ((A.toFinite.toFinset : Finset V) : Set V) = A := A.toFinite.coe_toFinset
  have := lower_bound hx (A := A.toFinite.toFinset) (T := allBases x) (by rw [e]; exact hA) (fun t ht => ht) (by rw [e]; exact h)
  omega

/-- **Forced cuts in a Kochen-Specker system.**  For every direction `p`: after switching off the open cap of 45 degrees about `p`, one connected component of the
remaining graph cannot be coloured, has at least 7 rays, and at least 14 with the rays of the cap that are normals of its edges. -/
theorem kochen_specker_cut [Fintype V] (h : IsKS x) (p : E) : ∃ K : (H x {a | Near p (x a)}).ConnectedComponent,
    (∀ a ∈ K.supp, ¬Near p (x a)) ∧ 7 ≤ K.supp.ncard ∧ 14 ≤ K.supp.ncard + (normals x {a | Near p (x a)} K.supp).ncard := by
  have hx : IsRays x := ⟨h.ne_zero, h.not_parallel⟩
  obtain ⟨K, -, h1, h2⟩ := component hx (InCap.coherent (p := p) (A := {a | Near p (x a)}) fun a ha => ha) (T := allBases x) (fun t ht => ht) (by
    rintro ⟨c, nr, -, mt⟩
    obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, nu, nv, nw⟩ := h.uncolourable c nr
    classical
    obtain ⟨a, ha, ac⟩ := mt {u, v, w} (SimpleGraph.is3Clique_triple_iff.2 ⟨⟨uv, o1⟩, ⟨uw, o2⟩, ⟨vw, o3⟩⟩)
    rcases (by simpa using ha : a = u ∨ a = v ∨ a = w) with rfl | rfl | rfl
    exacts [nu ac, nv ac, nw ac])
  exact ⟨K, h1, h2⟩

end SwitchOffCap
