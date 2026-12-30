import OddCycles.Statement
import OddCycles.Area
import TwoAverages.Main

/-! # Section 2 of 045b: the two experiments with odd cycles -/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace OddCycles

section
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)}
open TwoAverages

variable (hT : ∀ t ∈ T, t.Nonempty ∧ G.IsClique t) (hs : Separate G T) (f : Finset V → V) (hf : ∀ A ∈ T, f A ∈ A)
  (free : ∀ A ∈ T, ∀ B ∈ T, Disjoint A B → ¬G.Adj (f A) (f B))
include hT hs hf free

/-- **From representatives to a colouring** (section 1 of 045), with the odd cycle that is in the way: its rays are the
representatives of its bases.  The proof is that of `TwoAverages.colour`. -/
theorem colour (odd : ∀ k B v, IsOddCycle T k B v → ¬∀ i, f (B i) = v i) : ¬GraphUncolourable G T := by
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
    refine odd c B (fun i => (v i).1) ⟨by omega, ho, fun i j h => vinj (Subtype.ext ?_), fun i j h => vinj (Subtype.ext h), hB,
      fun i => ?_, h3⟩ h1
    · show (v i).1 = (v j).1
      rw [← h1 i, ← h1 j, h]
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

end

section
variable {V : Type} {x : V → E} {T : Finset (Finset V)}
open TwoAverages
open Turns (nx nx_norm nx_zero)
open PatternRule (dir)

/-- All rays of `R` are candidates. -/
def keep (x : V → E) (R : Finset V) : Set E := {p | ∀ v ∈ R, Cand p (nx x v)}

lemma measurable_keep (R : Finset V) : MeasurableSet (keep x R) := by
  have : keep x R = ⋂ v ∈ R, {p | Cand p (nx x v)} := by ext; simp [keep]
  rw [this]; exact Finset.measurableSet_biInter _ fun v _ => measurable_cand _

variable (hx : BowTies.IsRays x) (hT : Turns.Bases x T)
include hx hT

/-- The share of an odd ring. -/
lemma keep_le {R : Finset V} (hR : R ∈ oddRings T) : dir.real (keep x R) ≤ (1 - √DD) / 2 := by
  obtain ⟨-, k, B, v, hB, e⟩ := Finset.mem_filter.1 hR
  have : keep x R = {p | Hold (fun i => nx x (v i)) p} := by
    ext p
    exact ⟨fun h i => h _ ((e _).2 ⟨i, rfl⟩), fun h u hu => by obtain ⟨i, rfl⟩ := (e _).1 hu; exact h i⟩
  rw [this]
  refine share_le hB.odd (fun i => nx_norm hx.ne_zero _) fun i => nx_zero ?_
  refine ((hT _ (hB.mem i)).isClique (hB.left i) (hB.right i) (hB.rays_inj.ne fun h => ?_)).2
  have : (1 : ZMod k) = 0 := by simpa using h.symm
  have := congrArg ZMod.val this
  rw [ZMod.val_one'' hB.one_lt.ne', ZMod.val_zero] at this; omega

/-- A choice without contacts leaves an odd cycle. -/
lemma conflict (unc : GraphUncolourable (orthGraph x) T) (f : {A // A ∈ T} → V) (hf : ∀ A, f A ∈ A.1)
    (free : ∀ A B : {A // A ∈ T}, Disjoint A.1 B.1 → ¬(orthGraph x).Adj (f A) (f B))
    (odd : ∀ k B v, (hB : IsOddCycle T k B v) → ¬∀ i, f ⟨B i, hB.mem i⟩ = v i) : False := by
  obtain ⟨A₀, hA₀, -⟩ := unc ∅ (by simp)
  let g : Finset V → V := fun A => if h : A ∈ T then f ⟨A, h⟩ else f ⟨A₀, hA₀⟩
  have hg : ∀ A (h : A ∈ T), g A = f ⟨A, h⟩ := fun A h => by simp only [g, dite_eq_left h]
  refine colour (clique hT) (separate_of_rays hx hT) g (fun A hA => ?_) (fun A hA B hB d => ?_) (fun k B v hB e => ?_) unc
  · rw [hg A hA]; exact hf ⟨A, hA⟩
  · rw [hg A hA, hg B hB]; exact free ⟨A, hA⟩ ⟨B, hB⟩ d
  · exact odd k B v hB fun i => by rw [← hg]; exact e i

/-- **The first experiment** (044): some winner is beaten by a mark. -/
lemma some_win (unc : GraphUncolourable (orthGraph x) T) {p : E}
    (hp : ∀ u v : {v // v ∈ T.biUnion id}, (orthGraph x).Adj u.1 v.1 → ⟪p, nx x u⟫_ℝ ^ 2 ≠ ⟪p, nx x v⟫_ℝ ^ 2) :
    ∃ A ∈ T, ∃ v ∈ A, p ∈ Wev x T A v := by
  have mem : ∀ {A v}, A ∈ T → v ∈ A → v ∈ T.biUnion id := fun hA hv => Finset.mem_biUnion.2 ⟨_, hA, hv⟩
  have ex : ∀ A : {A // A ∈ T}, ∃ v ∈ A.1, ∀ w ∈ A.1, w ≠ v → ⟪p, nx x w⟫_ℝ ^ 2 < ⟪p, nx x v⟫_ℝ ^ 2 := by
    intro A
    obtain ⟨v, hv, m⟩ := A.1.exists_max_image (fun v => ⟪p, nx x v⟫_ℝ ^ 2) (clique hT A.1 A.2).1
    exact ⟨v, hv, fun w hw ne => lt_of_le_of_ne (m w hw)
      (hp ⟨w, mem A.2 hw⟩ ⟨v, mem A.2 hv⟩ ((hT A.1 A.2).isClique hw hv ne))⟩
  choose f h1 h2 using ex
  obtain ⟨A, B, d, e⟩ : ∃ A B : {A // A ∈ T}, Disjoint A.1 B.1 ∧ (orthGraph x).Adj (f A) (f B) := by
    by_contra hc
    push Not at hc
    refine conflict hx hT unc f h1 hc fun k B v hB e => ?_
    -- the strengths decrease along the cycle
    have : NeZero k := ⟨by have := hB.one_lt; omega⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun i => ⟪p, nx x (v i)⟫_ℝ ^ 2) ⟨0, Finset.mem_univ _⟩
    have ne : v (i + 1) ≠ v i := hB.rays_inj.ne fun h => by
      have : (1 : ZMod k) = 0 := by simpa using h
      have := congrArg ZMod.val this
      rw [ZMod.val_one'' hB.one_lt.ne', ZMod.val_zero] at this; omega
    have e' := e i
    have := h2 ⟨B i, hB.mem i⟩ _ (hB.right i) (by rw [e']; exact ne)
    rw [e'] at this
    exact absurd (hi (i + 1) (Finset.mem_univ _)) (not_le.2 this)
  have key : ∀ A B : {A // A ∈ T}, Disjoint A.1 B.1 → (orthGraph x).Adj (f A) (f B) →
      ⟪p, nx x (f A)⟫_ℝ ^ 2 < ⟪p, nx x (f B)⟫_ℝ ^ 2 → ∃ A ∈ T, ∃ v ∈ A, p ∈ Wev x T A v := fun A B d e l =>
    ⟨A.1, A.2, f A, h1 A, h2 A, f B, Finset.mem_filter.2 ⟨mem B.2 (h1 B), e, B.1, B.2, d, h1 B⟩, l⟩
  rcases lt_or_gt_of_ne (hp ⟨_, mem A.2 (h1 A)⟩ ⟨_, mem B.2 (h1 B)⟩ e) with l | l
  · exact key A B d e l
  · exact key B A d.symm e.symm l

theorem first (unc : GraphUncolourable (orthGraph x) T) : 1 ≤ ∑ A ∈ T, ∑ v ∈ A, dir.real (Wev x T A v) := by
  have h : ∀ᵐ p ∂dir, p ∈ ⋃ a ∈ T.sigma fun A => A, Wev x T a.1 a.2 := by
    filter_upwards [no_ties hx] with p hp
    obtain ⟨A, hA, v, hv, hw⟩ := some_win hx hT unc hp
    exact Set.mem_iUnion₂.2 ⟨⟨A, v⟩, Finset.mem_sigma.2 ⟨hA, hv⟩, hw⟩
  have e : dir.real (⋃ a ∈ T.sigma fun A => A, Wev x T a.1 a.2) = 1 :=
    (measureReal_congr (Filter.eventuallyEqSet_univ.2 h)).trans probReal_univ
  rw [Finset.sum_sigma', ← e]
  exact measureReal_biUnion_finset_le _ _

/-- The second experiment at one direction. -/
lemma chg_point (unc : GraphUncolourable (orthGraph x) T) {p : E}
    (hp : ∀ u v : {v // v ∈ T.biUnion id}, (orthGraph x).Adj u.1 v.1 → ⟪p, nx x u⟫_ℝ ^ 2 ≠ ⟪p, nx x v⟫_ℝ ^ 2) :
    0 ≤ ∑ A ∈ T, ∑ v ∈ A, chg x T A v p ∧
      ((∀ R ∈ oddRings T, p ∉ keep x R) → 2 ≤ ∑ A ∈ T, ∑ v ∈ A, chg x T A v p) := by
  have mem : ∀ {A v}, A ∈ T → v ∈ A → v ∈ T.biUnion id := fun hA hv => Finset.mem_biUnion.2 ⟨_, hA, hv⟩
  let S : {A // A ∈ T} → Finset V := fun A => A.1.filter fun v => Cand p (nx x v)
  let C : {A // A ∈ T} × V → {A // A ∈ T} × V → Prop := fun a b => Disjoint a.1.1 b.1.1 ∧ (orthGraph x).Adj a.2 b.2
  have hS : ∀ A, (S A).card = 1 ∨ (S A).card = 2 := by
    intro A
    obtain ⟨v, hv⟩ := (clique hT A.1 A.2).1
    obtain ⟨b, c, eA, bv, cv, bc, fr⟩ := mates hx hT A.2 hv
    have s := SharedWinner.norm_sq' fr p
    have hb : b ∈ A.1 := by rw [eA]; simp
    have hc : c ∈ A.1 := by rw [eA]; simp
    have t1 := hp ⟨v, mem A.2 hv⟩ ⟨b, mem A.2 hb⟩ ((hT A.1 A.2).isClique hv hb bv.symm)
    have le : (S A).card ≤ 3 := (Finset.card_filter_le _ _).trans (hT A.1 A.2).card_eq.le
    have ne0 : (S A).card ≠ 0 := by
      intro h
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
      have h1 := not_lt.1 (h hv); have h2 := not_lt.1 (h hb); have h3 := not_lt.1 (h hc)
      exact t1 (by linarith)
    have ne3 : (S A).card ≠ 3 := by
      intro h
      have := Finset.filter_card_eq (h.trans (hT A.1 A.2).card_eq.symm)
      have h1 : _ < _ := this v hv; have h2 : _ < _ := this b hb; have h3 : _ < _ := this c hc
      linarith
    omega
  suffices main : ∀ t : ℝ, t ≤ ∑ A : {A // A ∈ T}, ∑ v ∈ S A, (twiceCharge S C (A, v) : ℝ) → t ≤ ∑ A ∈ T, ∑ v ∈ A, chg x T A v p by
    refine ⟨main 0 (by positivity), fun out => main 2 ?_⟩
    have ch := charge S C hS (fun a b h => ⟨h.1.symm, h.2.symm⟩) (fun a b h e => by
        have := h.1; rw [e] at this
        obtain ⟨v, hv⟩ := (clique hT b.1.1 b.1.2).1
        exact Finset.disjoint_left.1 this hv hv)
      fun f hf => by
        by_contra hc
        push Not at hc
        refine conflict hx hT unc f (fun A => (Finset.mem_filter.1 (hf A)).1) (fun A B d e => hc A B ⟨d, e⟩) fun k B v hB e => ?_
        have : NeZero k := ⟨by have := hB.one_lt; omega⟩
        refine out (Finset.univ.image v) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun u hu => ?_, k, B, v, hB, fun u => by simp [eq_comm]⟩)
          fun u hu => ?_
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
          exact mem (hB.mem i) (hB.left i)
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
          rw [← e i]; exact (Finset.mem_filter.1 (hf ⟨B i, hB.mem i⟩)).2
    exact_mod_cast ch
  intro t ch
  have cC : ∀ a b, C a b ↔ Disjoint a.1.1 b.1.1 ∧ (orthGraph x).Adj a.2 b.2 := fun _ _ => Iff.rfl
  clear_value C
  refine ch.trans ?_
  rw [← Finset.sum_coe_sort T]
  refine Finset.sum_le_sum fun A _ => ?_
  -- outside the candidates the charge is 0
  have zero : ∀ v ∈ A.1, v ∉ S A → chg x T A.1 v p = 0 := by
    intro v hv h
    have h : ¬Cand p (nx x v) := fun c => h (Finset.mem_filter.2 ⟨hv, c⟩)
    unfold chg
    rw [Set.indicator_of_notMem fun hh => h hh.1, Finset.sum_eq_zero, sub_zero]
    exact fun B _ => Finset.sum_eq_zero fun y _ => Set.indicator_of_notMem (fun hh => h hh.1) _
  rw [← Finset.sum_subset (Finset.filter_subset _ _ : S A ⊆ A.1) zero]
  refine Finset.sum_le_sum fun v hvS => ?_
  obtain ⟨hv, cv⟩ := Finset.mem_filter.1 hvS
  -- the number of candidate marks
  have hl : (load S C (A, v) : ℝ) = ∑ B ∈ partners x T A.1 v, ∑ y ∈ B.filter fun y => (orthGraph x).Adj v y,
      Set.indicator {p | Cand p (nx x v) ∧ Cand p (nx x y)} (1 : E → ℝ) p := by
    unfold load
    push_cast
    let g : Finset V → ℝ := fun B => (((B.filter fun v => Cand p (nx x v)).filter fun w => Disjoint A.1 B ∧ (orthGraph x).Adj v w).card : ℝ)
    have eg : ∀ B : {A // A ∈ T}, (((S B).filter fun w => C (A, v) (B, w)).card : ℝ) = g B.1 := fun B => by
      simp only [g]; congr 2; ext w; simp only [cC, S, Finset.mem_filter]
    refine (Finset.sum_congr rfl fun B _ => eg B).trans ?_
    rw [Finset.sum_coe_sort T g]
    simp only [g]
    have sub : partners x T A.1 v ⊆ T := Finset.filter_subset _ _
    rw [← Finset.sum_subset sub]
    · refine Finset.sum_congr rfl fun B hB => ?_
      have d := (Finset.mem_filter.1 hB).2.1
      have : ∀ y, Set.indicator {p | Cand p (nx x v) ∧ Cand p (nx x y)} (1 : E → ℝ) p = if Cand p (nx x y) then 1 else 0 := fun y => by
        rw [Set.indicator_apply]
        simp only [Set.mem_ofPred_eq, cv, true_and, Pi.one_apply]
      simp only [this]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_filter, Finset.filter_filter]
      congr 2; ext y; simp only [d, true_and, Finset.mem_filter]; tauto
    · intro B hB h
      rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy ⟨d, e⟩
      exact h (Finset.mem_filter.2 ⟨hB, d, y, (Finset.mem_filter.1 hy).1, e⟩)
  unfold chg
  rw [← hl]
  have pos : (∃ y ∈ marks x T A.1 v, Cand p (nx x y)) ↔ load S C (A, v) ≠ 0 := by
    unfold load
    rw [ne_eq, Finset.sum_eq_zero_iff]
    push Not
    constructor
    · rintro ⟨y, hy, c⟩
      obtain ⟨-, e, B, hB, d, hyB⟩ := Finset.mem_filter.1 hy
      exact ⟨⟨B, hB⟩, Finset.mem_univ _, Finset.card_ne_zero.2 ⟨y, by
        rw [Finset.mem_filter, cC]; exact ⟨Finset.mem_filter.2 ⟨hyB, c⟩, d, e⟩⟩⟩
    · rintro ⟨B, -, h⟩
      obtain ⟨y, hy⟩ := Finset.card_ne_zero.1 h
      rw [Finset.mem_filter, cC] at hy
      obtain ⟨h1, d, e⟩ := hy
      obtain ⟨hyB, c⟩ := Finset.mem_filter.1 h1
      exact ⟨y, Finset.mem_filter.2 ⟨mem B.2 hyB, e, B.1, B.2, d, hyB⟩, c⟩
  unfold twiceCharge
  simp only
  by_cases one : (S A).card = 1
  · rw [ite_eq_left one, Set.indicator_of_notMem, sub_zero]
    rintro ⟨-, ⟨w, hw, ne, cw⟩, -⟩
    obtain ⟨u, hu⟩ := Finset.card_eq_one.1 one
    have h1 : w ∈ S A := Finset.mem_filter.2 ⟨hw, cw⟩
    rw [hu, Finset.mem_singleton] at h1 hvS
    exact ne (h1.trans hvS.symm)
  · rw [ite_eq_right one]
    by_cases l : load S C (A, v) = 0
    · rw [l, Set.indicator_of_notMem fun hh => pos.1 hh.2.2 l]; simp
    · rw [Set.indicator_of_mem]
      · rw [Nat.cast_sub (by omega)]; simp
      · refine ⟨cv, ?_, pos.2 l⟩
        obtain ⟨w, hw, ne⟩ := Finset.exists_mem_ne (show 1 < (S A).card by have := hS A; omega) v
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
        exact ⟨w, h1, ne, h2⟩

/-- The mean of the second experiment. -/
theorem second (unc : GraphUncolourable (orthGraph x) T) :
    2 - (1 - √DD) * (oddRings T).card ≤ ∑ A ∈ T, ∑ v ∈ A, ((partners x T A v).card * h0 - dir.real (Bev x T A v)) := by
  have i : ∀ A ∈ T, Integrable (fun p => ∑ v ∈ A, chg x T A v p) dir := fun A hA =>
    integrable_finsetSum _ fun v hv => (chg_int hx hT hA hv).1
  have e : ∫ p, ∑ A ∈ T, ∑ v ∈ A, chg x T A v p ∂dir = ∑ A ∈ T, ∑ v ∈ A, ((partners x T A v).card * h0 - dir.real (Bev x T A v)) := by
    rw [integral_finsetSum _ i]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [integral_finsetSum _ fun v hv => (chg_int hx hT hA hv).1]
    exact Finset.sum_congr rfl fun v hv => (chg_int hx hT hA hv).2
  rw [← e]
  have ind : ∀ R, Integrable ((keep x R).indicator (1 : E → ℝ)) dir := fun R =>
    (integrable_const (1:ℝ)).indicator (measurable_keep R)
  have c : ∫ p, (2 - ∑ R ∈ oddRings T, 2 * (keep x R).indicator (1 : E → ℝ) p) ∂dir = 2 - ∑ R ∈ oddRings T, 2 * dir.real (keep x R) := by
    rw [integral_sub (integrable_const _) (integrable_finsetSum _ fun R _ => (ind R).const_mul 2),
      integral_finsetSum _ fun R _ => (ind R).const_mul 2]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun R _ => ?_
      rw [integral_const_mul, integral_indicator_one (measurable_keep R)]
  have low : 2 - (1 - √DD) * (oddRings T).card ≤ 2 - ∑ R ∈ oddRings T, 2 * dir.real (keep x R) := by
    have := Finset.sum_le_sum fun R (hR : R ∈ oddRings T) => mul_le_mul_of_nonneg_left (keep_le hx hT hR) (zero_le_two (α := ℝ))
    rw [Finset.sum_const, nsmul_eq_mul] at this
    linarith
  refine low.trans ?_
  rw [← c]
  refine integral_mono_ae ((integrable_const _).sub (integrable_finsetSum _ fun R _ => (ind R).const_mul 2)) (integrable_finsetSum _ i) ?_
  filter_upwards [no_ties hx] with p hp
  obtain ⟨h1, h2⟩ := chg_point hx hT unc hp
  have pos : ∀ R ∈ oddRings T, 0 ≤ 2 * (keep x R).indicator (1 : E → ℝ) p := fun R _ =>
    mul_nonneg zero_le_two (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  by_cases h : ∀ R ∈ oddRings T, p ∉ keep x R
  · exact (sub_le_self _ (Finset.sum_nonneg pos)).trans (h2 h)
  · push Not at h
    obtain ⟨R, hR, hp⟩ := h
    have := Finset.single_le_sum pos hR
    rw [Set.indicator_of_mem hp] at this
    simp only [Pi.one_apply] at this
    linarith

end

end OddCycles
