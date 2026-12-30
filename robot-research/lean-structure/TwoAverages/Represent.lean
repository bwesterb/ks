import TwoAverages.Statement
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! # Representatives of bases: from a choice without contacts to a colouring -/

open Classical TriangleRules

namespace TwoAverages

/-! ### Selecting alternate points along a map -/

/-- For a map without odd cycles (other than fixed points) there is a set `S` that contains all fixed points and,
for every other `x`, exactly one of `x` and `f x`... more precisely `x ∈ S` if and only if `f x ∉ S`. -/
lemma alternate {X : Type} [Finite X] (f : X → X)
    (hf : ∀ x, x ∈ Function.periodicPts f → f x ≠ x → Even (Function.minimalPeriod f x)) :
    ∃ S : Set X, (∀ x, f x = x → x ∈ S) ∧ ∀ x, f x ≠ x → (x ∈ S ↔ f x ∉ S) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X
  let Base : X → Prop := fun z => z ∈ Function.periodicPts f ∧ ∀ m, e z ≤ e (f^[m] z)
  have reach : ∀ x, ∃ m, Base (f^[m] x) := by
    intro x
    obtain ⟨i, j, hij, h⟩ : ∃ i j : ℕ, i < j ∧ f^[i] x = f^[j] x := by
      have : ¬Function.Injective fun m : ℕ => f^[m] x := not_injective_infinite_finite _
      simp only [Function.Injective, not_forall] at this
      obtain ⟨i, j, h, ne⟩ := this
      rcases lt_or_gt_of_ne ne with l | l
      · exact ⟨i, j, l, h⟩
      · exact ⟨j, i, l, h.symm⟩
    have per : f^[i] x ∈ Function.periodicPts f := by
      refine Function.mk_mem_periodicPts (n := j - i) (by omega) ?_
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, h]
    obtain ⟨m, hm⟩ : ∃ m, ∀ m', e (f^[m] (f^[i] x)) ≤ e (f^[m'] (f^[i] x)) := by
      let g : ℕ → Fin n := fun m => e (f^[m] (f^[i] x))
      obtain ⟨y, ⟨m, rfl⟩, hy⟩ := (Set.range g).toFinite.exists_minimal (Set.range_nonempty g)
      refine ⟨m, fun m' => ?_⟩
      rcases le_total (g m) (g m') with h | h
      · exact h
      · exact hy ⟨m', rfl⟩ h
    refine ⟨m + i, ?_⟩
    rw [Function.iterate_add_apply]
    refine ⟨?_, fun m' => ?_⟩
    · obtain ⟨k, k0, hk⟩ := per
      exact ⟨k, k0, hk.apply_iterate m⟩
    · rw [← Function.iterate_add_apply f m' m (f^[i] x)]; exact hm _
  let d : X → ℕ := fun x => Nat.find (reach x)
  have d0 : ∀ x, Base x → d x = 0 := fun x h => (Nat.find_eq_zero (reach x)).2 h
  have dn : ∀ x, ¬Base x → d x = d (f x) + 1 := by
    intro x h
    refine (Nat.find_eq_iff _).2 ⟨?_, fun m hm => ?_⟩
    · exact Nat.find_spec (reach (f x))
    · cases m with
      | zero => exact h
      | succ m => exact Nat.find_min (reach (f x)) (by simpa [d] using hm)
  refine ⟨{x | Even (d x)}, fun x h => ?_, fun x h => ?_⟩
  · have : Base x := by
      refine ⟨Function.mk_mem_periodicPts one_pos h, fun m => ?_⟩
      rw [Function.iterate_fixed h]
    show Even (d x)
    rw [d0 x this]; exact Even.zero
  · show Even (d x) ↔ ¬Even (d (f x))
    by_cases b : Base x
    · have ev := hf x b.1 h
      have pp := Function.minimalPeriod_pos_of_mem_periodicPts b.1
      set c := Function.minimalPeriod f x with hc
      have fx : f^[c] x = x := Function.iterate_minimalPeriod
      have : d (f x) = c - 1 := by
        refine (Nat.find_eq_iff _).2 ⟨?_, fun m hm hb => ?_⟩
        · rw [← Function.iterate_succ_apply, show (c - 1).succ = c by omega, fx]; exact b
        · rw [← Function.iterate_succ_apply] at hb
          have h1 := b.2 m.succ
          have h2 := hb.2 (c - m.succ)
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), fx] at h2
          have : f^[m.succ] x = x := (e.injective (le_antisymm h1 h2)).symm
          have := Function.IsPeriodicPt.minimalPeriod_le (n := m.succ) (by omega) this
          omega
      rw [d0 x b, this]
      obtain ⟨k, hk⟩ := ev
      simp only [Even.zero, true_iff, Nat.not_even_iff_odd]
      exact ⟨k - 1, by omega⟩
    · rw [dn x b, Nat.even_add_one]

/-! ### The arrows -/

section
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)}

/-- Two members of `T` that share two vertices are equal. -/
lemma same_base (hT : ∀ t ∈ T, t.Nonempty ∧ G.IsClique t) (hs : Separate G T) {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T)
    {u v : V} (uv : u ≠ v) (uA : u ∈ A) (vA : v ∈ A) (uB : u ∈ B) (vB : v ∈ B) : A = B := by
  have key : ∀ {A B : Finset V}, A ∈ T → B ∈ T → u ∈ A → v ∈ A → u ∈ B → v ∈ B → A ⊆ B := by
    intro A B hA hB uA vA uB vB w hw
    by_contra n
    exact uv (hs B hB w n u uB v vB ((hT A hA).2 hw uA fun h => n (h ▸ uB)) ((hT A hA).2 hw vA fun h => n (h ▸ vB)))
  exact (key hA hB uA vA uB vB).antisymm (key hB hA uB vB uA vA)

/-- Three members of `T` do not form a triangle. -/
lemma no_three (hT : ∀ t ∈ T, t.Nonempty ∧ G.IsClique t) (hs : Separate G T) {A B C : Finset V} (hA : A ∈ T) (hB : B ∈ T)
    (hC : C ∈ T) {u v w : V} (uv : u ≠ v) (vw : v ≠ w) (uw : u ≠ w) (uA : u ∈ A) (vA : v ∈ A) (vB : v ∈ B) (wB : w ∈ B)
    (wC : w ∈ C) (uC : u ∈ C) : A = B := by
  have : w ∈ A := by
    by_contra n
    exact uv (hs A hA w n u uA v vA ((hT C hC).2 wC uC uw.symm) ((hT B hB).2 wB vB vw.symm))
  exact same_base hT hs hA hB vw vA this vB wB

variable (hT : ∀ t ∈ T, t.Nonempty ∧ G.IsClique t) (hs : Separate G T) (f : Finset V → V) (hf : ∀ A ∈ T, f A ∈ A)
  (free : ∀ A ∈ T, ∀ B ∈ T, Disjoint A B → ¬G.Adj (f A) (f B))
include hT hs hf free

/-- Joined representatives: one of them lies in the base of the other. -/
lemma meet {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) (h : G.Adj (f A) (f B)) : f B ∈ A ∨ f A ∈ B := by
  have nd : ¬Disjoint A B := fun d => free A hA B hB d h
  obtain ⟨z, zA, zB⟩ := Finset.not_disjoint_iff.1 nd
  by_contra hc
  push Not at hc
  have h1 : f A ≠ z := fun e => hc.2 (e ▸ zB)
  have h2 : f B ≠ z := fun e => hc.1 (e ▸ zA)
  exact h1 (hs A hA (f B) hc.1 (f A) (hf A hA) z zA h.symm ((hT B hB).2 (hf B hB) zB h2))

omit hT hs hf free in
/-- `Par x y`: the base `B` is the only one that chooses `x`, and it contains the representative `y`. -/
def Par (T : Finset (Finset V)) (f : Finset V → V) (x y : V) : Prop :=
  x ≠ y ∧ ∃ B ∈ T, f B = x ∧ (∀ B' ∈ T, f B' = x → B' = B) ∧ y ∈ B ∧ ∃ C ∈ T, f C = y

lemma par_unique {x y y' : V} (h : Par T f x y) (h' : Par T f x y') : y = y' := by
  obtain ⟨xy, B, hB, hx, un, yB, C, hC, hy⟩ := h
  obtain ⟨xy', B', hB', hx', -, yB', C', hC', hy'⟩ := h'
  obtain rfl := un B' hB' hx'
  by_contra ne
  have adj : G.Adj (f C) (f C') := by rw [hy, hy']; exact (hT _ hB).2 yB yB' ne
  rcases meet hT hs f hf free hC hC' adj with h | h
  · have := same_base hT hs hC hB ne (hy ▸ hf C hC) (hy' ▸ h) yB yB'
    exact xy (by rw [← hx, ← hy, this])
  · have := same_base hT hs hC' hB ne (hy ▸ h) (hy' ▸ hf C' hC') yB yB'
    exact xy' (by rw [← hx, ← hy', this])

lemma par_of_mem {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) (h : G.Adj (f A) (f B)) (m : f B ∈ A) :
    Par T f (f A) (f B) := by
  refine ⟨h.ne, A, hA, rfl, fun A' hA' e => ?_, m, B, hB, rfl⟩
  rcases meet hT hs f hf free hA' hB (by rw [e]; exact h) with h' | h'
  · exact same_base hT hs hA' hA h.ne (e ▸ hf A' hA') h' (hf A hA) m
  · rw [e] at h'
    have := same_base hT hs hA hB h.ne (hf A hA) m h' (hf B hB)
    exact absurd (by rw [this]) h.ne

lemma par_total {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) (h : G.Adj (f A) (f B)) :
    Par T f (f A) (f B) ∨ Par T f (f B) (f A) := by
  rcases meet hT hs f hf free hA hB h with m | m
  · exact Or.inl (par_of_mem hT hs f hf free hA hB h m)
  · exact Or.inr (par_of_mem hT hs f hf free hB hA h.symm m)

/-- **From representatives to a colouring.** -/
theorem colour (odd : NoOddCycle T) : ¬GraphUncolourable G T := by
  intro unc
  let X := {x : V // x ∈ T.image f}
  have mX : ∀ {x : V}, (∃ C ∈ T, f C = x) → x ∈ T.image f := fun ⟨C, hC, h⟩ => Finset.mem_image.2 ⟨C, hC, h⟩
  let F : X → X := fun x => if h : ∃ y, Par T f x.1 y then ⟨h.choose, mX h.choose_spec.2.choose_spec.2.2.2.2⟩ else x
  have F1 : ∀ x : X, F x ≠ x → Par T f x.1 (F x).1 := by
    intro x hx
    by_cases h : ∃ y, Par T f x.1 y
    · have : (F x).1 = h.choose := by simp only [F, dite_eq_left h]
      rw [this]; exact h.choose_spec
    · exact absurd (by simp only [F, dite_eq_right h]) hx
  have F2 : ∀ x y : X, Par T f x.1 y.1 → F x = y := by
    intro x y hxy
    have h : ∃ y, Par T f x.1 y := ⟨y.1, hxy⟩
    have : (F x).1 = h.choose := by simp only [F, dite_eq_left h]
    exact Subtype.ext (this.trans (par_unique hT hs f hf free h.choose_spec hxy))
  obtain ⟨S, S1, S2⟩ := alternate F (by
    intro x per hx
    by_contra ev
    have ho := Nat.not_even_iff_odd.1 ev
    set c := Function.minimalPeriod F x with hc
    have c1 : c ≠ 1 := fun h => hx (Function.minimalPeriod_eq_one_iff_isFixedPt.1 h)
    have c0 : 0 < c := ho.pos
    have : NeZero c := ⟨c0.ne'⟩
    have inj := Function.iterate_injOn_Iio_minimalPeriod (f := F) (x := x)
    have step : ∀ m, F (F^[m] x) ≠ F^[m] x := by
      intro m hm
      have hk : F^[c] x = x := Function.iterate_minimalPeriod
      -- a fixed point on the orbit would fix `x`
      have fix : ∀ k, F^[k + m] x = F^[m] x := fun k => by
        rw [Function.iterate_add_apply]; exact Function.iterate_fixed hm k
      have h1 := fix (c * m - m + 0)
      have : c * m - m + 0 + m = c * m := by have := Nat.le_mul_of_pos_left m c0; omega
      have h3 : F^[c * m] x = x := (Function.isPeriodicPt_minimalPeriod F x).mul_const m
      rw [this, h3] at h1
      rw [← h1] at hm; exact hx hm
    let v : ZMod c → X := fun i => F^[i.val] x
    have next : ∀ i, v (i + 1) = F (v i) := by
      intro i
      simp only [v]
      rw [← Function.iterate_succ_apply' F, ZMod.val_add, ZMod.val_one'' c1]
      exact Function.iterate_mod_minimalPeriod_eq
    have P : ∀ i, Par T f (v i).1 (v (i + 1)).1 := fun i => by rw [next]; exact F1 _ (step _)
    choose B hB h1 h2 h3 h4 using fun i => (P i).2
    have vinj : Function.Injective v := by
      intro i j h
      exact ZMod.val_injective c (inj (ZMod.val_lt i) (ZMod.val_lt j) h)
    refine odd c (by omega) ho B (fun i => (v i).1) (fun i j h => vinj (Subtype.ext ?_))
      (fun i j h => vinj (Subtype.ext h)) hB fun i => ⟨?_, h3 i⟩
    · rw [← h1 i, ← h1 j, h]
    · have := hf _ (hB i); rwa [h1 i] at this)
  let c : Set V := {x | ∃ h : x ∈ T.image f, (⟨x, h⟩ : X) ∈ S}
  have np : ∀ x y : X, x ∈ S → y ∈ S → ¬Par T f x.1 y.1 := by
    intro x y hx hy h
    have e := F2 x y h
    have : F x ≠ x := by rw [e]; intro e'; exact h.1 (by rw [e'])
    exact (S2 x this).1 hx (e ▸ hy)
  obtain ⟨A, hA, miss⟩ := unc c (by
    rintro x ⟨hx, xS⟩ y ⟨hy, yS⟩ adj
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hy
    rcases par_total hT hs f hf free hA hB adj with h | h
    · exact np ⟨_, hx⟩ ⟨_, hy⟩ xS yS h
    · exact np ⟨_, hy⟩ ⟨_, hx⟩ yS xS h)
  let x : X := ⟨f A, mX ⟨A, hA, rfl⟩⟩
  have xS : x ∉ S := fun h => miss _ (hf A hA) ⟨x.2, h⟩
  have fx : F x ≠ x := fun h => xS (S1 x h)
  have yS : F x ∈ S := by by_contra h; exact xS ((S2 x fx).2 h)
  obtain ⟨-, B, hB, -, un, yB, -⟩ := F1 x fx
  obtain rfl := un A hA rfl
  exact miss _ yB ⟨(F x).2, yS⟩

omit hT hs hf free in
theorem unc_of_noChoice (_ : ∀ t ∈ T, t.Nonempty ∧ G.IsClique t) (h : NoChoice G T) : GraphUncolourable G T := by
  intro c hc
  by_contra hn
  push Not at hn
  choose f h1 h2 using hn
  obtain ⟨A, B, -, adj⟩ := h (fun A => f A.1 A.2) fun A => h1 A.1 A.2
  exact hc _ (h2 A.1 A.2) _ (h2 B.1 B.2) adj

end

/-- **Section 1.** -/
theorem representatives : Representatives := fun {V} G T hT hs odd =>
  ⟨fun unc f hf => by
    by_contra hc
    push Not at hc
    obtain ⟨A₀, hA₀, -⟩ := unc ∅ (by simp)
    let g : Finset V → V := fun A => if h : A ∈ T then f ⟨A, h⟩ else f ⟨A₀, hA₀⟩
    have hg : ∀ A (h : A ∈ T), g A = f ⟨A, h⟩ := fun A h => by simp only [g, dite_eq_left h]
    refine colour hT hs g (fun A hA => ?_) (fun A hA B hB d => ?_) odd unc
    · rw [hg A hA]; exact hf ⟨A, hA⟩
    · rw [hg A hA, hg B hB]; exact hc ⟨A, hA⟩ ⟨B, hB⟩ d, unc_of_noChoice hT⟩

/-! ### Few repeated occurrences -/

/-- If the list has at most four more occurrences than vertices, no cycle uses an odd number of bases. -/
theorem noOdd_of_card {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} (hT : ∀ t ∈ T, t.Nonempty ∧ G.IsClique t)
    (hs : Separate G T) (h : ∑ t ∈ T, t.card ≤ (T.biUnion id).card + 4) : NoOddCycle T := by
  intro k k1 ho B v Bi vi hB hv
  have : NeZero k := ⟨by omega⟩
  by_cases k3 : k = 3
  · subst k3
    have h01 : (0 : ZMod 3) ≠ 1 := by decide
    have h12 : (1 : ZMod 3) ≠ 2 := by decide
    have h02 : (0 : ZMod 3) ≠ 2 := by decide
    have a := hv 0; have b := hv 1; have c := hv 2
    rw [show (0 : ZMod 3) + 1 = 1 by decide] at a
    rw [show (1 : ZMod 3) + 1 = 2 by decide] at b
    rw [show (2 : ZMod 3) + 1 = 0 by decide] at c
    exact h01 (Bi (no_three hT hs (hB 0) (hB 1) (hB 2) (vi.ne h01) (vi.ne h12) (vi.ne h02) a.1 a.2 b.1 b.2 c.1 c.2))
  · have k5 : 5 ≤ k := by obtain ⟨m, rfl⟩ := ho; omega
    have dc : ∑ t ∈ T, t.card = ∑ u ∈ T.biUnion id, {t ∈ T | u ∈ t}.card := by
      have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := T) (t := T.biUnion id) (fun t u => u ∈ t)
      refine Eq.trans ?_ this
      refine Finset.sum_congr rfl fun t ht => ?_
      congr 1; ext u
      simp only [Finset.bipartiteAbove, Finset.mem_filter, Finset.mem_biUnion, id]
      exact ⟨fun h => ⟨⟨t, ht, h⟩, h⟩, fun h => h.2⟩
    have one : ∀ u ∈ T.biUnion id, 1 ≤ {t ∈ T | u ∈ t}.card := by
      intro u hu
      obtain ⟨t, ht, hu⟩ := Finset.mem_biUnion.1 hu
      exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hu⟩⟩
    have two : ∀ i, 2 ≤ {t ∈ T | v i ∈ t}.card := by
      intro i
      have ne : B i ≠ B (i - 1) := by
        refine Bi.ne fun e => ?_
        have : (1 : ZMod k) = 0 := by simpa using e.symm
        have := congrArg ZMod.val this
        rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this; omega
      rw [← Finset.card_pair ne]
      refine Finset.card_le_card fun t ht => ?_
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact Finset.mem_filter.2 ⟨hB _, (hv i).1⟩
      · rw [Finset.mem_singleton.1 ht]
        refine Finset.mem_filter.2 ⟨hB _, ?_⟩
        have := (hv (i - 1)).2; rwa [sub_add_cancel] at this
    let U : Finset V := Finset.univ.image v
    have cU : U.card = k := by rw [Finset.card_image_of_injective _ vi, Finset.card_univ, ZMod.card]
    have sU : U ⊆ T.biUnion id := by
      intro u hu
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
      exact Finset.mem_biUnion.2 ⟨B i, hB i, (hv i).1⟩
    have low : ∑ u ∈ T.biUnion id, (1 + if u ∈ U then 1 else 0) ≤ ∑ u ∈ T.biUnion id, {t ∈ T | u ∈ t}.card := by
      refine Finset.sum_le_sum fun u hu => ?_
      split
      · next h => obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; exact two i
      · exact one u hu
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 sU] at low
    simp only [Finset.sum_const, smul_eq_mul, mul_one, cU] at low
    omega

end TwoAverages
