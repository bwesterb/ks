import OppositeSlots.Core
import SmallCuts.Angle

/-!
# Main theorems (math-model 060m)

`identity`, `positive`, `smallForcesSmall`, `oneOpposite` are in `Core.lean`.  Here: the twelve rays as a graph (`oneExtra`, `oneExtraPartial`) and the
gadget of Clifton (`extraIsClifton`, `cliftonIsExtra`).  Every excluded right angle closes a ring of four right angles, which does not exist in ℝ³
(`BowTies.no_ring_of_four`); which ring, is found by `decide`.
-/

open scoped InnerProductSpace
open TriangleRules BowTies ThreeSquares

namespace OppositeSlots

variable {r h : Fin 6 → E} {S : Set (Fin 6)}

instance : DecidableRel prescribed := fun u v => by
  rcases u with i | i <;> rcases v with j | j <;> unfold prescribed <;> infer_instance

/-! ### The graph -/

theorem orth_prescribed (hr : ClosedRing r) (hh : ThirdSlots r h) {u v : Label} (p : prescribed u v) : Orth (twelve r h) u v := by
  rcases u with i | i <;> rcases v with j | j
  · rcases p with rfl | rfl
    exacts [hr.perp i, sym0 (hr.perp j)]
  · rcases p with rfl | rfl
    exacts [sym0 (hh.left i), sym0 (hh.right j)]
  · rcases p with rfl | rfl
    exacts [hh.left j, hh.right i]
  · exact p.elim

/-- No ring of four right angles among the labels in use. -/
theorem no_ring (hd : IsRays (fun u : {u // present S u} => twelve r h u)) {u v w z : Label} (pu : present S u) (pv : present S v) (pw : present S w)
    (pz : present S z) (uw : u ≠ w) (vz : v ≠ z) (h1 : Orth (twelve r h) u v) (h2 : Orth (twelve r h) v w) (h3 : Orth (twelve r h) w z)
    (h4 : Orth (twelve r h) z u) : False :=
  no_ring_of_four hd (a := ⟨u, pu⟩) (b := ⟨v, pv⟩) (c := ⟨w, pw⟩) (d := ⟨z, pz⟩) (fun e => uw (congrArg Subtype.val e))
    (fun e => vz (congrArg Subtype.val e)) h1 h2 h3 h4

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1024 in
/-- **All pairs**: a pair that is not prescribed joins opposite third slots, or `r i` and `r (i + 2)`, or closes a ring of four with two rays of the
ring. -/
theorem all_pairs : ∀ u v : Label, u ≠ v → ¬prescribed u v →
    (∃ i, u = .inr i ∧ v = .inr (i + 3)) ∨ (∃ i, u = .inl i ∧ v = .inl (i + 2) ∨ v = .inl i ∧ u = .inl (i + 2)) ∨
    ∃ p q : Fin 6, prescribed v (.inl p) ∧ prescribed (.inl p) (.inl q) ∧ prescribed (.inl q) u ∧ u ≠ .inl p ∧ v ≠ .inl q := by
  decide +kernel

/-- `r i ⟂ r (i + 2)` and `r j ⟂ r (j + 2)`, `i ≠ j`, close a ring of four. -/
theorem two_short : ∀ i j : Fin 6, i ≠ j → ∃ p : Fin 4 → Fin 6, p 0 ≠ p 2 ∧ p 1 ≠ p 3 ∧ ∀ k, p (k + 1) = p k + 1 ∨ p k = p (k + 1) + 1 ∨
    (p k = i ∧ p (k + 1) = i + 2) ∨ (p (k + 1) = i ∧ p k = i + 2) ∨ (p k = j ∧ p (k + 1) = j + 2) ∨ (p (k + 1) = j ∧ p k = j + 2) := by
  decide +kernel

theorem orth_symm {u v : Label} (o : Orth (twelve r h) u v) : Orth (twelve r h) v u := sym0 o

theorem short_unique (hr : ClosedRing r) (hd : IsRays r) {i j : Fin 6} (oi : Orth r i (i + 2)) (oj : Orth r j (j + 2)) : i = j := by
  by_contra ij
  obtain ⟨p, h1, h2, h3⟩ := two_short i j ij
  have o : ∀ k, Orth r (p k) (p (k + 1)) := by
    intro k
    rcases h3 k with e | e | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩
    · rw [e]; exact hr.perp _
    · rw [e]; exact sym0 (hr.perp _)
    · rw [e, e']; exact oi
    · rw [e, e']; exact sym0 oi
    · rw [e, e']; exact oj
    · rw [e, e']; exact sym0 oj
  exact no_ring_of_four hd h1 h2 (o 0) (o 1) (o 2) (o 3)

theorem ring_rays (hd : IsRays (fun u : {u // present S u} => twelve r h u)) : IsRays r :=
  ⟨fun i => hd.ne_zero ⟨.inl i, trivial⟩, fun i j ij => hd.not_parallel ⟨.inl i, trivial⟩ ⟨.inl j, trivial⟩ fun e => ij (Sum.inl.inj (congrArg Subtype.val e))⟩

/-- `r i ⟂ r (i + 2)`: then `h i` and `h (i + 1)` are not in use. -/
theorem short_absent (hr : ClosedRing r) (hh : ThirdSlots r h) (hd : IsRays (fun u : {u // present S u} => twelve r h u)) {i : Fin 6}
    (o : Orth r i (i + 2)) : i ∉ S ∧ i + 1 ∉ S := by
  have n : i + 2 ≠ i + 1 := by clear o; revert i; decide
  have n' : i ≠ i + 1 := by clear o n; revert i; decide
  have e : i + 2 = i + 1 + 1 := by rw [add_assoc]; rfl
  have P := @orth_prescribed _ _ hr hh
  constructor <;> intro hi
  · exact no_ring hd (u := .inl i) (v := .inl (i + 2)) (w := .inl (i + 1)) (z := .inr i) trivial trivial trivial hi (by simpa using n') (by simp) o
      (P (Or.inr e)) (P (Or.inr rfl)) (P (Or.inl rfl))
  · exact no_ring hd (u := .inl i) (v := .inl (i + 2)) (w := .inr (i + 1)) (z := .inl (i + 1)) trivial trivial hi trivial (by simp) (by simpa using n) o
      (P (Or.inr e)) (P (Or.inl rfl)) (P (Or.inr rfl))

/-- `r i ⟂ r (i + 2)` and an opposite right angle in use exclude each other. -/
theorem short_opposite (hr : ClosedRing r) (hh : ThirdSlots r h) (hd : IsRays (fun u : {u // present S u} => twelve r h u)) {i j : Fin 6}
    (o : Orth r i (i + 2)) (hj : j ∈ S) (hj' : j + 3 ∈ S) (o' : Orth h j (j + 3)) : False := by
  obtain ⟨a1, a2⟩ := short_absent hr hh hd o
  have P := @orth_prescribed _ _ hr hh
  have c : ∀ i j : Fin 6, j = i ∨ j = i + 1 ∨ j + 3 = i ∨ j + 3 = i + 1 ∨ (j = i + 2 ∧ i = j + 3 + 1) ∨ (j + 3 = i + 2 ∧ i = j + 1) := by decide
  rcases c i j with e | e | e | e | ⟨e, e'⟩ | ⟨e, e'⟩
  · exact a1 (e ▸ hj)
  · exact a2 (e ▸ hj)
  · exact a1 (e ▸ hj')
  · exact a2 (e ▸ hj')
  · exact no_ring hd (u := .inl i) (v := .inl (i + 2)) (w := .inr j) (z := .inr (j + 3)) trivial trivial hj hj' (by simp) (by simp) o
      (P (Or.inl e.symm)) o' (P (Or.inr e'))
  · exact no_ring hd (u := .inl i) (v := .inl (i + 2)) (w := .inr (j + 3)) (z := .inr j) trivial trivial hj' hj (by simp) (by simp) o
      (P (Or.inl e.symm)) (sym0 o') (P (Or.inr e'))

/-- The shape of an extra edge, with its right angle. -/
theorem extra_shape (hr : ClosedRing r) (hh : ThirdSlots r h) (hd : IsRays (fun u : {u // present S u} => twelve r h u)) {e : Sym2 Label}
    (he : e ∈ extraPairs r h S) :
    (∃ i ∈ S, i + 3 ∈ S ∧ Orth h i (i + 3) ∧ e = s(.inr i, .inr (i + 3))) ∨ ∃ i, Orth r i (i + 2) ∧ e = s(.inl i, .inl (i + 2)) := by
  obtain ⟨u, v, rfl, uv, pu, pv, np, o⟩ := he
  have P := @orth_prescribed _ _ hr hh
  rcases all_pairs u v uv np with ⟨i, rfl, rfl⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨p, q, h1, h2, h3, h4, h5⟩
  · exact Or.inl ⟨i, pu, pv, o, rfl⟩
  · exact Or.inr ⟨i, o, rfl⟩
  · exact Or.inr ⟨i, sym0 o, Sym2.eq_swap⟩
  · exact (no_ring hd pu pv (w := .inl p) (z := .inl q) trivial trivial h4 h5 o (P h1) (P h2) (P h3)).elim

theorem same_pair : ∀ i : Fin 6, (s(.inr (i + 3), .inr (i + 3 + 3)) : Sym2 Label) = s(.inr i, .inr (i + 3)) := fun i => by
  rw [add33]; exact Sym2.eq_swap

/-- **At most one extra edge**, also if only some third slots are in use. -/
theorem oneExtraPartial : OneExtraPartial := by
  intro r h S hr hh hd
  constructor
  · rw [Set.ncard_le_one_iff]
    intro e e' he he'
    rcases extra_shape hr hh hd he with ⟨i, hi, hi', o, rfl⟩ | ⟨i, o, rfl⟩ <;> rcases extra_shape hr hh hd he' with ⟨j, hj, hj', o', rfl⟩ | ⟨j, o', rfl⟩
    · rcases oneOpposite r h hr (ring_rays hd) hh i j o o' with rfl | rfl
      · rfl
      · exact (same_pair i).symm
    · exact (short_opposite hr hh hd o' hi hi' o).elim
    · exact (short_opposite hr hh hd o hj hj' o').elim
    · rw [short_unique hr (ring_rays hd) o o']
  · intro e he
    rcases extra_shape hr hh hd he with ⟨i, hi, hi', o, rfl⟩ | ⟨i, o, rfl⟩
    · exact Or.inl ⟨i, hi, hi', rfl⟩
    · obtain ⟨a1, a2⟩ := short_absent hr hh hd o
      exact Or.inr ⟨i, a1, a2, rfl⟩

/-- **At most one extra edge** for twelve different rays, and it joins opposite third slots. -/
theorem oneExtra : OneExtra := by
  intro r h hr hh hd
  obtain ⟨h1, h2⟩ := oneExtraPartial r h Set.univ hr hh ⟨fun u => hd.ne_zero _, fun u v uv => hd.not_parallel _ _ fun e => uv (Subtype.ext e)⟩
  refine ⟨h1, fun e he => ?_⟩
  rcases h2 e he with ⟨i, -, -, e⟩ | ⟨i, hi, -⟩
  · exact ⟨i, e⟩
  · exact (hi trivial).elim

/-! ### The gadget of Clifton -/

theorem flip {u v : E} (hv : v ≠ 0) {c : ℝ} (e : v = c • u) : u = c⁻¹ • v := by
  have : c ≠ 0 := by rintro rfl; exact hv (by rw [e, zero_smul])
  rw [e, smul_smul, inv_mul_cancel₀ this, one_smul]

/-- A third slot at a right angle to the opposite one is on no line of the ring. -/
theorem slot_new (hr : ClosedRing r) (hd : IsRays r) (hh : ThirdSlots r h) (o : Orth h 0 3) (j : Fin 6) (c : ℝ) : h 0 ≠ c • r j := by
  intro e
  have hc : c ≠ 0 := by rintro rfl; exact hh.ne_zero 0 (by rw [e, zero_smul])
  have t : ∀ {w : E}, ⟪h 0, w⟫_ℝ = 0 → ⟪r j, w⟫_ℝ = 0 := by
    intro w hw
    rw [e, real_inner_smul_left] at hw
    exact (mul_eq_zero.1 hw).resolve_left hc
  have t0 := t (hh.left 0)
  have t1 : ⟪r j, r 1⟫_ℝ = 0 := t (hh.right 0)
  have t3 : ⟪r j, h 3⟫_ℝ = 0 := t o
  have self : ∀ i, ⟪r i, r i⟫_ℝ ≠ 0 := fun i e => hr.ne_zero i (inner_self_eq_zero.1 e)
  have p01 : ⟪r 0, r 1⟫_ℝ = 0 := hr.perp 0
  have p12 : ⟪r 1, r 2⟫_ℝ = 0 := hr.perp 1
  have p23 : ⟪r 2, r 3⟫_ℝ = 0 := hr.perp 2
  have p34 : ⟪r 3, r 4⟫_ℝ = 0 := hr.perp 3
  have p45 : ⟪r 4, r 5⟫_ℝ = 0 := hr.perp 4
  have p50 : ⟪r 5, r 0⟫_ℝ = 0 := hr.perp 5
  have l3 : ⟪h 3, r 3⟫_ℝ = 0 := hh.left 3
  have l4 : ⟪h 3, r 4⟫_ℝ = 0 := hh.right 3
  fin_cases j
  · exact self 0 t0
  · exact self 1 t1
  · -- r 2 and r 4 are both at a right angle to r 3 and h 3
    obtain ⟨c, hc⟩ := perp_unique (hr.ne_zero 3) (hr.ne_zero 2) (orth_not_parallel (hr.ne_zero 3) (hh.ne_zero 3) (sym0 l3)) p23 t3 (sym0 p34) (sym0 l4)
    exact hd.not_parallel 2 4 (by decide) c hc
  · exact no_ring_of_four hd (a := 3) (b := 0) (c := 1) (d := 2) (by decide) (by decide) t0 p01 p12 p23
  · exact no_ring_of_four hd (a := 4) (b := 1) (c := 0) (d := 5) (by decide) (by decide) t1 (sym0 p01) (sym0 p50) (sym0 p45)
  · -- r 5 and r 3 are both at a right angle to r 4 and h 3
    obtain ⟨c, hc⟩ := perp_unique (hr.ne_zero 4) (hr.ne_zero 5) (orth_not_parallel (hr.ne_zero 4) (hh.ne_zero 3) (sym0 l4)) (sym0 p45) t3 p34 (sym0 l3)
    exact hd.not_parallel 5 3 (by decide) c hc

theorem eight_rot (i : Fin 6) : eight (rot i r) (rot i h) 0 = eight r h i := by
  simp only [eight, rot, zero_add, add_zero]

/-- The labels of the eight rays, for `i = 0`. -/
def lab : Fin 8 → Label := ![.inl 2, .inl 5, .inr 3, .inr 0, .inl 0, .inl 4, .inl 1, .inl 3]

theorem eight_lab (k : Fin 8) : eight r h 0 k = twelve r h (lab k) := by fin_cases k <;> rfl

theorem lab_present (k : Fin 8) : present {0, 3} (lab k) := by fin_cases k <;> simp [lab, present]

theorem rays_pair (hr : ClosedRing r) (hd : IsRays r) (hh : ThirdSlots r h) (o : Orth h 0 3) :
    IsRays (fun u : {u // present {0, 3} u} => twelve r h u) := by
  have n0 := slot_new hr hd hh o
  have n3 : ∀ (j : Fin 6) (c : ℝ), h 3 ≠ c • r j := by
    intro j c e
    have := slot_new (hr.rot 3) (rays_rot hd 3) (hh.rot 3) (sym0 o) (j + 3) c
    apply this
    show h 3 = c • r (3 + (j + 3))
    rw [show (3 : Fin 6) + (j + 3) = j by clear e this; revert j; decide]
    exact e
  have nz : ∀ u, twelve r h u ≠ 0 := by rintro (i | i); exacts [hr.ne_zero i, hh.ne_zero i]
  refine ⟨fun u => nz u, ?_⟩
  rintro ⟨u, pu⟩ ⟨v, pv⟩ uv c e
  have uv : u ≠ v := fun e => uv (Subtype.ext e)
  change twelve r h v = c • twelve r h u at e
  have e' := flip (nz v) e
  rcases u with i | i <;> rcases v with j | j
  · exact hd.not_parallel i j (fun e => uv (by rw [e])) c e
  · rcases pv with rfl | rfl
    exacts [n0 i c e, n3 i c e]
  · rcases pu with rfl | rfl
    exacts [n0 j _ e', n3 j _ e']
  · rcases pu with rfl | rfl <;> rcases pv with rfl | rfl
    · exact uv rfl
    · exact orth_not_parallel (hh.ne_zero 0) (hh.ne_zero 3) o c e
    · exact orth_not_parallel (hh.ne_zero 3) (hh.ne_zero 0) (sym0 o) c e
    · exact uv rfl

instance (i j : Fin 8) : Decidable (SmallCuts.joined SmallCuts.clifton i j) := inferInstance

/-- The gadget in the labels of the ring: the prescribed right angles and the opposite one. -/
theorem table : (∀ i j, lab i = lab j → i = j) ∧ ∀ i j, SmallCuts.joined SmallCuts.clifton i j ↔
    prescribed (lab i) (lab j) ∨ (lab i = .inr 0 ∧ lab j = .inr 3) ∨ (lab i = .inr 3 ∧ lab j = .inr 0) := by
  decide +kernel

theorem clifton_zero (hr : ClosedRing r) (hd : IsRays r) (hh : ThirdSlots r h) (o : Orth h 0 3) :
    IsRays (eight r h 0) ∧ SmallCuts.IsClifton (eight r h 0) Set.univ 0 1 := by
  have hp := rays_pair hr hd hh o
  have inj := table.1
  refine ⟨⟨fun k => ?_, fun k l kl c => ?_⟩, id, ⟨Function.injective_id, by simp, fun k l => ?_⟩, rfl, rfl⟩
  · rw [eight_lab]; exact hp.ne_zero ⟨_, lab_present k⟩
  · rw [eight_lab, eight_lab]
    exact hp.not_parallel ⟨_, lab_present k⟩ ⟨_, lab_present l⟩ (fun e => kl (inj _ _ (congrArg Subtype.val e))) c
  · rw [table.2 k l, id, id, Orth, eight_lab, eight_lab]
    constructor
    · intro q
      by_cases np : prescribed (lab k) (lab l)
      · exact Or.inl np
      right
      have ne : lab k ≠ lab l := fun e => by
        rw [e] at q; exact hp.ne_zero ⟨_, lab_present l⟩ (inner_self_eq_zero.1 q)
      have m1 : s(lab k, lab l) ∈ extraPairs r h {0, 3} := ⟨_, _, rfl, ne, lab_present k, lab_present l, np, q⟩
      have m2 : s(.inr 0, .inr 3) ∈ extraPairs r h {0, 3} := ⟨_, _, rfl, by decide, Or.inl rfl, Or.inr rfl, by decide, o⟩
      have := ((Set.ncard_le_one_iff (Set.toFinite _)).1 (oneExtraPartial r h {0, 3} hr hh hp).1) m1 m2
      exact Sym2.eq_iff.1 this
    · rintro (p | ⟨e, e'⟩ | ⟨e, e'⟩)
      · exact orth_prescribed hr hh p
      · rw [e, e']; exact o
      · rw [e, e']; exact sym0 o

/-- **An extra edge gives the gadget of Clifton**, with the two remaining rays of the ring as marks. -/
theorem extraIsClifton : ExtraIsClifton := by
  intro r h hr hd hh i o
  have := clifton_zero (hr.rot i) (rays_rot hd i) (hh.rot i) (by simpa only [Orth, rot, add_zero] using o)
  rw [eight_rot] at this
  have an : TwoTerminals.absCos (eight r h i 0) (eight r h i 1) ≤ 1 / 3 := this.2.angle this.1
  exact ⟨this.1, this.2, an⟩

/-- **Every gadget of Clifton comes from a ring.** -/
theorem cliftonIsExtra : CliftonIsExtra := by
  intro x hx hp
  have o : ∀ i j, SmallCuts.joined SmallCuts.clifton i j → ⟪x i, x j⟫_ℝ = 0 := fun i j => (hp.2.2 i j).2
  let m : Fin 6 → Fin 8 := ![4, 6, 0, 7, 5, 1]
  have hr : ClosedRing (fun i => x (m i)) := ⟨fun i => hx.ne_zero _, fun i => o _ _ (by revert i; decide +kernel)⟩
  have hd : IsRays (fun i => x (m i)) := ⟨fun i => hx.ne_zero _, fun i j ij => hx.not_parallel _ _ (by revert i j; decide)⟩
  obtain ⟨h, h1, h2, h3⟩ := exists_slots hr
  refine ⟨_, fun i => if i = 0 then x 3 else if i = 3 then x 2 else h i, hr, hd, ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩, ?_, ?_⟩
  · split_ifs; exacts [hx.ne_zero _, hx.ne_zero _, h1 i]
  · split_ifs with e e'
    · subst e; exact o 3 4 (by decide +kernel)
    · subst e'; exact o 2 7 (by decide +kernel)
    · exact h2 i
  · split_ifs with e e'
    · subst e; exact o 3 6 (by decide +kernel)
    · subst e'; exact o 2 5 (by decide +kernel)
    · exact h3 i
  · exact o 3 2 (by decide +kernel)
  · funext k; fin_cases k <;> rfl

end OppositeSlots
