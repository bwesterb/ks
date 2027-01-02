import WeightTwentyThree.Main

/-!
# Eight independent units at weight twenty-three (math-model 107zu): READ THIS

Rays with positive integer weights `w`, `tau x v ≤ w v` (the number of all bases through `v`); `q x w v`: the sum of the weights of the neighbours.
-/

open scoped InnerProductSpace
open Classical
open Finset

namespace EightAtTwentyThree

open TriangleRules (E)
open FifteenOff (Indep)
open RotatingSectors (IsB)
open WeightedCircle (nbrs)
open LayersOfWeight
open OneDoubledRay (avail)
open ThreeMarks (ne_of_orth Full)
open WeightTwentyThree

/-- **107zt**: no such system of weight 23 with all weights one. -/
def UnitRun : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (w : V → ℕ), Flat x w → ¬∀ v, w v = 1

/-- **The search of section 2**: no such system of weight 23 with greatest weight two and the two local bounds of 107zr. -/
def DoubledRun : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (w : V → ℕ), Flat x w → (∀ v, 3 ≤ #(nbrs x v)) → (∀ v, 2 * w v + 2 ≤ q x w v) → (∀ v, w v ≤ 2) → ¬∃ v, w v = 2

variable {V : Type} [Fintype V] {x : V → E} {w : V → ℕ}

/-- **The theorem.** -/
theorem eight (H : Nineteen) (N : NoHeavy) (U : UnitRun) (D : DoubledRun) (hx : BowTies.IsRays x) (w1 : ∀ v, 1 ≤ w v) (wt : ∀ v, tau x v ≤ w v) (hW : ∑ v, w v = 23) :
    ∃ S, Indep x S ∧ 8 ≤ ∑ v ∈ S, w v := by
  by_contra no
  push Not at no
  have F : Flat x w := ⟨hx, w1, wt, hW, fun S h => by have := no S h; omega⟩
  obtain ⟨a, b, c, -, -⟩ := flat H N F
  refine D V x w F b c (fun v => by rcases a v with h | h <;> omega) ?_
  by_contra k
  push Not at k
  exact U V x w F fun v => (a v).resolve_right (k v)

/-- The 45 degree cap. -/
theorem cap (hx : BowTies.IsRays x) (w : V → ℕ) (hW : 24 ≤ ∑ v, w v) : ∃ S, Indep x S ∧ 8 ≤ ∑ v ∈ S, w v := by
  obtain ⟨S, iS, hS⟩ := first hx.1 w
  refine ⟨S, iS, ?_⟩
  have each : ∀ v, (w v : ℝ) * (1 - 1 / √2) ≤ (w v : ℝ) * pp (WeightedCircle.len x w v / w v) := fun v =>
    mul_le_mul_of_nonneg_left (pp_cap (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
  have s := (sum_le_sum fun v (_ : v ∈ univ) => each v).trans hS
  rw [← sum_mul] at s
  have W : (24 : ℝ) ≤ ∑ v, (w v : ℝ) := by exact_mod_cast hW
  have r : 1 / √2 < 17 / 24 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (24 / 17 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have : (7 : ℝ) < ∑ v ∈ S, (w v : ℝ) := by nlinarith
  exact_mod_cast this

section
variable (H : Nineteen) (N : NoHeavy) (U : UnitRun) (D : DoubledRun)
include H N U D

/-- **All weights**: an independent set of weight `k`, as long as `3 k ≤ W + 2` and `k ≤ 8`, except `k = 7` at weight 19 and `k = 8` at weight 22. -/
theorem all_weights (hx : BowTies.IsRays x) (w1 : ∀ v, 1 ≤ w v) (wt : ∀ v, tau x v ≤ w v) {k : ℕ} (h : 3 * k ≤ ∑ v, w v + 2) (k8 : k ≤ 8)
    (e19 : ∑ v, w v = 19 → k ≤ 6) (e22 : ∑ v, w v = 22 → k ≤ 7) : ∃ S, Indep x S ∧ k ≤ ∑ v ∈ S, w v := by
  by_cases h21 : ∑ v, w v ≤ 21
  · rcases H V x w hx w1 wt h21 with ⟨S, iS, hS⟩ | ⟨h19, I⟩
    · exact ⟨S, iS, by omega⟩
    · have : ∃ S, Indep x S ∧ 6 ≤ ∑ v ∈ S, w v := by
        rcases I with I | I
        · exact six_any ok16 I
        · exact six_any ok19 I
      obtain ⟨S, iS, hS⟩ := this
      exact ⟨S, iS, (e19 h19).trans hS⟩
  · by_cases h22 : ∑ v, w v = 22
    · obtain ⟨S, iS, hS⟩ := twenty_up hx w (by omega)
      exact ⟨S, iS, (e22 h22).trans hS⟩
    · by_cases h23 : ∑ v, w v = 23
      · obtain ⟨S, iS, hS⟩ := eight H N U D hx w1 wt h23
        exact ⟨S, iS, k8.trans hS⟩
      · obtain ⟨S, iS, hS⟩ := cap hx w (by omega)
        exact ⟨S, iS, k8.trans hS⟩

/-- **A third through weight 24**, except at 19 and 22. -/
theorem third (hx : BowTies.IsRays x) (w1 : ∀ v, 1 ≤ w v) (wt : ∀ v, tau x v ≤ w v) (h24 : ∑ v, w v ≤ 24) (n19 : ∑ v, w v ≠ 19) (n22 : ∑ v, w v ≠ 22) :
    ∃ S, Indep x S ∧ ∑ v, w v ≤ 3 * ∑ v ∈ S, w v := by
  obtain ⟨S, iS, hS⟩ := all_weights H N U D hx w1 wt (k := (∑ v, w v + 2) / 3) (by omega) (by omega) (fun h => absurd h n19) fun h => absurd h n22
  exact ⟨S, iS, by omega⟩

/-! ### Section 1: saturation at 22 -/

/-- **Every ray belongs to an independent seven** when there is no independent eight at weight 22. -/
theorem saturated (hx : BowTies.IsRays x) (w1 : ∀ v, 1 ≤ w v) (wt : ∀ v, tau x v ≤ w v) (hW : ∑ v, w v = 22) (no : ∀ S, Indep x S → ∑ v ∈ S, w v ≤ 7) (v : V) :
    ∃ S, v ∈ S ∧ Indep x S ∧ ∑ u ∈ S, w u = 7 := by
  let w' : V → ℕ := fun u => w u + if u = v then 1 else 0
  have s : ∀ S : Finset V, ∑ u ∈ S, w' u = ∑ u ∈ S, w u + if v ∈ S then 1 else 0 := fun S => by
    simp only [w']; rw [sum_add_distrib, sum_ite_eq']
  obtain ⟨S, iS, hS⟩ := eight H N U D hx (w := w') (fun u => (w1 u).trans (Nat.le_add_right _ _)) (fun u => (wt u).trans (Nat.le_add_right _ _)) (by rw [s, hW]; simp)
  have := no S iS
  rw [s] at hS
  split_ifs at hS with h
  · exact ⟨S, h, iS, by omega⟩
  · omega

/-- **An external ray** `y`: if at most one base contains it with two of the rays, and both of these have `τ < w`, then some independent seven of the system is compatible with `y`.
(No two perpendicular neighbours: then there is no such base.) -/
theorem external (hx : BowTies.IsRays x) (w1 : ∀ v, 1 ≤ w v) (wt : ∀ v, tau x v ≤ w v) (hW : ∑ v, w v = 22) (no : ∀ S, Indep x S → ∑ v ∈ S, w v ≤ 7)
    {y : E} (y0 : y ≠ 0) (ny : ∀ v, ∀ r : ℝ, x v ≠ r • y)
    (one : ∀ a b a' b', ⟪y, x a⟫_ℝ = 0 → ⟪y, x b⟫_ℝ = 0 → ⟪x a, x b⟫_ℝ = 0 → ⟪y, x a'⟫_ℝ = 0 → ⟪y, x b'⟫_ℝ = 0 → ⟪x a', x b'⟫_ℝ = 0 → a' = a ∨ a' = b)
    (room : ∀ a b, ⟪y, x a⟫_ℝ = 0 → ⟪y, x b⟫_ℝ = 0 → ⟪x a, x b⟫_ℝ = 0 → tau x a < w a) :
    ∃ S, Indep x S ∧ (∀ v ∈ S, ⟪y, x v⟫_ℝ ≠ 0) ∧ ∑ v ∈ S, w v = 7 := by
  let z : Option V → E := fun v => v.elim y x
  have hz : BowTies.IsRays z := by
    refine ⟨fun v => ?_, fun v u n r => ?_⟩
    · cases v; exacts [y0, hx.1 _]
    · cases v with
      | none => cases u with
        | none => exact absurd rfl n
        | some u => exact ny u r
      | some v => cases u with
        | none =>
          intro h
          change y = r • x v at h
          have r0 : r ≠ 0 := by rintro rfl; exact y0 (by rw [h, zero_smul])
          exact ny v r⁻¹ (by rw [h, smul_smul, inv_mul_cancel₀ r0, one_smul])
        | some u => exact hx.2 v u (fun e => n (by rw [e])) r
  let w' : Option V → ℕ := fun v => v.elim 1 w
  -- the two other members of a base with `y`
  have mates : ∀ t, IsB z t → none ∈ t → ∃ a b : V, a ≠ b ∧ t = {none, some a, some b} ∧ ⟪y, x a⟫_ℝ = 0 ∧ ⟪y, x b⟫_ℝ = 0 ∧ ⟪x a, x b⟫_ℝ = 0 := by
    intro t B ht
    have c2 : #(t.erase none) = 2 := by rw [card_erase_of_mem ht, B.1]
    obtain ⟨a, b, ab, e⟩ := card_eq_two.1 c2
    obtain ⟨a1, a2⟩ := mem_erase.1 (show a ∈ t.erase none by rw [e]; simp)
    obtain ⟨b1, b2⟩ := mem_erase.1 (show b ∈ t.erase none by rw [e]; simp)
    obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.1 a1
    obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.1 b1
    exact ⟨a, b, fun h => ab (by rw [h]), by rw [← e, insert_erase ht], B.2 _ ht _ a2 a1.symm, B.2 _ ht _ b2 b1.symm, B.2 _ a2 _ b2 ab⟩
  have uniq : ∀ t t', IsB z t → IsB z t' → none ∈ t → none ∈ t' → t = t' := by
    intro t t' B B' h h'
    obtain ⟨a, b, ab, e, h1, h2, h3⟩ := mates t B h
    obtain ⟨a', b', ab', e', h1', h2', h3'⟩ := mates t' B' h'
    have p := one a b a' b' h1 h2 h3 h1' h2' h3'
    have p' := one a b b' a' h1 h2 h3 h2' h1' (by rw [real_inner_comm]; exact h3')
    rw [e, e']
    rcases p with rfl | rfl <;> rcases p' with rfl | rfl
    · exact absurd rfl ab'
    · rfl
    · ext u; simp; tauto
    · exact absurd rfl ab'
  have tz : ∀ v, tau z v ≤ w' v := by
    intro v
    cases v with
    | none =>
      refine card_le_one.2 fun t ht t' ht' => ?_
      simp only [mem_filter, mem_univ, true_and] at ht ht'
      exact uniq t t' ht.1 ht'.1 ht.2 ht'.2
    | some v =>
      have old : #(univ.filter fun t : Finset (Option V) => (IsB z t ∧ some v ∈ t) ∧ none ∉ t) ≤ tau x v := by
        unfold tau
        refine card_le_card_of_injOn (fun t => t.eraseNone) (fun t ht => ?_) fun t ht t' ht' h => ?_
        · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ht ⊢
          obtain ⟨⟨B, vt⟩, nt⟩ := ht
          refine ⟨⟨?_, fun a ha b hb ab => ?_⟩, mem_eraseNone.2 vt⟩
          · rw [← card_map Function.Embedding.some, map_some_eraseNone, erase_eq_of_notMem nt]; exact B.1
          · exact B.2 _ (mem_eraseNone.1 ha) _ (mem_eraseNone.1 hb) fun e => ab (Option.some.inj e)
        · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ht ht'
          ext u
          cases u with
          | none => exact ⟨fun k => absurd k ht.2, fun k => absurd k ht'.2⟩
          | some u => rw [← mem_eraseNone, ← mem_eraseNone]; exact Finset.ext_iff.1 h u
      have new : #(univ.filter fun t : Finset (Option V) => (IsB z t ∧ some v ∈ t) ∧ ¬none ∉ t) ≤ 1 := card_le_one.2 fun t ht t' ht' => by
        simp only [mem_filter, mem_univ, true_and, not_not] at ht ht'
        exact uniq t t' ht.1.1 ht'.1.1 ht.2 ht'.2
      have s : tau z (some v) = #(univ.filter fun t : Finset (Option V) => (IsB z t ∧ some v ∈ t) ∧ none ∉ t) + #(univ.filter fun t : Finset (Option V) => (IsB z t ∧ some v ∈ t) ∧ ¬none ∉ t) := by
        have := card_filter_add_card_filter_not (s := univ.filter fun t : Finset (Option V) => IsB z t ∧ some v ∈ t) fun t => none ∉ t
        rw [filter_filter, filter_filter] at this
        unfold tau; rw [this]; congr!
      change tau z (some v) ≤ w v
      rcases Nat.eq_zero_or_pos #(univ.filter fun t : Finset (Option V) => (IsB z t ∧ some v ∈ t) ∧ ¬none ∉ t) with k | k
      · have := wt v; omega
      · obtain ⟨t, ht⟩ := card_pos.1 k
        simp only [mem_filter, mem_univ, true_and, not_not] at ht
        obtain ⟨a, b, ab, e, h1, h2, h3⟩ := mates t ht.1.1 ht.2
        have vt := ht.1.2
        rw [e] at vt
        have : tau x v < w v := by
          simp only [mem_insert, mem_singleton, reduceCtorEq, false_or, Option.some.injEq] at vt
          rcases vt with rfl | rfl
          · exact room _ _ h1 h2 h3
          · exact room _ _ h2 h1 (by rw [real_inner_comm]; exact h3)
        omega
  obtain ⟨S, iS, hS⟩ := eight H N U D hz (w := w') (fun v => by cases v; exacts [le_rfl, w1 _]) tz (by rw [Fintype.sum_option]; simp only [w', Option.elim]; omega)
  have iS' : Indep x S.eraseNone := fun a ha b hb ab => iS _ (mem_eraseNone.1 ha) _ (mem_eraseNone.1 hb) fun e => ab (Option.some.inj e)
  have l := no _ iS'
  have su : ∑ v ∈ S, w' v = (if none ∈ S then 1 else 0) + ∑ v ∈ S.eraseNone, w v := by
    have e : S = (if none ∈ S then {none} else ∅) ∪ S.eraseNone.map Function.Embedding.some := by
      ext u; cases u <;> by_cases h : none ∈ S <;> simp [h]
    have d : Disjoint (if none ∈ S then {none} else ∅) (S.eraseNone.map Function.Embedding.some) := by
      split_ifs <;> simp
    conv_lhs => rw [e]
    rw [sum_union d, sum_map]
    congr 1
    split_ifs <;> simp [w']
  rw [su] at hS
  by_cases h : none ∈ S
  · rw [ite_eq_left h] at hS
    exact ⟨S.eraseNone, iS', fun v hv => iS none h (some v) (mem_eraseNone.1 hv) (by simp), by omega⟩
  · rw [ite_eq_right h] at hS; omega

/-! ### Section 1: weight 26 -/

omit H N U D in
/-- The rest of a ray and the ray. -/
theorem adjoin (v : V) {S : Finset (rest x v)} (iS : Indep (fun u : rest x v => x u) S) : ∃ S', Indep x S' ∧ ∑ u ∈ S', w u = (∑ u ∈ S, w u.1) + w v := by
  let S' := S.map (Function.Embedding.subtype fun u => u ∈ rest x v)
  have vS : v ∉ S' := fun h => by obtain ⟨u, -, e⟩ := mem_map.1 h; exact (mem_rest.1 u.2).1 e
  refine ⟨insert v S', fun a ha b hb ab => ?_, by rw [sum_insert vS, sum_map]; simp only [Function.Embedding.subtype_apply]; ring⟩
  rcases mem_insert.1 ha with e | ha' <;> rcases mem_insert.1 hb with e' | hb'
  · exact absurd (e.trans e'.symm) ab
  · obtain ⟨u, -, rfl⟩ := mem_map.1 hb'; rw [e]; exact (mem_rest.1 u.2).2
  · obtain ⟨u, -, rfl⟩ := mem_map.1 ha'; rw [e', real_inner_comm]; exact (mem_rest.1 u.2).2
  · obtain ⟨a, ha1, rfl⟩ := mem_map.1 ha'
    obtain ⟨b, hb1, rfl⟩ := mem_map.1 hb'
    exact iS a ha1 b hb1 fun e => ab (by rw [e])

/-- **At weight 26 without an independent nine**: `q ≥ 2 w + 1`, and `q ≥ 2 w + 2` where `w ≥ 3`. -/
theorem twenty_six (hx : BowTies.IsRays x) (w1 : ∀ v, 1 ≤ w v) (wt : ∀ v, tau x v ≤ w v) (hW : ∑ v, w v = 26) (no : ∀ S, Indep x S → ∑ v ∈ S, w v ≤ 8) (v : V) :
    2 * w v + 1 ≤ q x w v ∧ (3 ≤ w v → 2 * w v + 2 ≤ q x w v) := by
  have nv : v ∉ nbrs x v := fun h => ne_of_orth hx (mem_nbrs.1 h) rfl
  have sp : ∑ u : rest x v, w u.1 + w v + q x w v = 26 := by
    have := sum_sdiff (f := w) (subset_univ (insert v (nbrs x v)))
    rw [sum_insert nv, hW] at this
    have e : ∑ u : rest x v, w u.1 = ∑ u ∈ rest x v, w u := sum_coe_sort _ w
    rw [e]; unfold rest q; omega
  have hy : BowTies.IsRays fun u : rest x v => x u := ⟨fun u => hx.1 u, fun u u' n => hx.2 u u' fun e => n (Subtype.ext e)⟩
  have v1 := w1 v
  have key : ∀ k, k + w v = 9 → 3 * k ≤ ∑ u : rest x v, w u.1 + 2 → (∑ u : rest x v, w u.1 = 19 → k ≤ 6) → (∑ u : rest x v, w u.1 = 22 → k ≤ 7) → False := by
    intro k hk h1 h2 h3
    obtain ⟨S, iS, hS⟩ := all_weights H N U D hy (w := fun u => w u.1) (fun u => w1 u) (fun u => (tau_sub x _ u).trans (wt u)) h1 (by omega) h2 h3
    obtain ⟨S', i', e⟩ := adjoin (w := w) v iS
    have := no S' i'
    have : k ≤ ∑ u ∈ S, w u.1 := hS
    omega
  have v8 : w v ≤ 8 := by have := no {v} (fun a ha b hb ab => absurd ((mem_singleton.1 ha).trans (mem_singleton.1 hb).symm) ab); simpa using this
  constructor
  · by_contra k
    exact key (9 - w v) (by omega) (by omega) (by omega) (by omega)
  · intro r3
    by_contra k
    exact key (9 - w v) (by omega) (by omega) (by omega) (by omega)

/-! ### Nine bases -/

omit H N U D in
/-- The available rays of a full list, weighted by the number of bases of the list through them, as a system. -/
theorem list_system (hx : BowTies.IsRays x) {T : Finset (Finset V)} (full : Full x T) (A : Finset V) :
    BowTies.IsRays (fun v : avail T A => x v) ∧ (∀ v : avail T A, 1 ≤ free T A v) ∧ ∀ v : avail T A, tau (fun v : avail T A => x v) v ≤ free T A v := by
  have pos : ∀ v : avail T A, free T A v = times T v ∧ 1 ≤ times T v := fun v => by
    obtain ⟨h, t, ht, vt⟩ := (mem_filter.1 v.2).2
    exact ⟨by unfold free; rw [ite_eq_right h], card_pos.2 ⟨t, mem_filter.2 ⟨ht, vt⟩⟩⟩
  refine ⟨⟨fun u => hx.1 u, fun u u' n => hx.2 u u' fun e => n (Subtype.ext e)⟩, fun v => by rw [(pos v).1]; exact (pos v).2, fun v => ?_⟩
  rw [(pos v).1]
  unfold tau times
  refine card_le_card_of_injOn (fun t => t.map (Function.Embedding.subtype fun v => v ∈ avail T A)) (fun t ht => ?_) fun t _ t' _ h => map_injective _ h
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ht ⊢
  refine ⟨full _ (base_map ht.1) fun u hu => ?_, mem_map.2 ⟨v, ht.2, rfl⟩⟩
  obtain ⟨u, -, rfl⟩ := mem_map.1 hu
  exact (mem_filter.1 u.2).2.2

omit H N U D in
theorem sum_avail (T : Finset (Finset V)) (A : Finset V) : ∑ v : avail T A, free T A v = ∑ v, free T A v := by
  rw [sum_coe_sort (avail T A) (free T A)]
  refine sum_subset (subset_univ _) fun v _ hv => ?_
  by_contra h
  refine hv (mem_filter.2 ⟨mem_univ _, ?_⟩)
  unfold free at h; split_ifs at h with k
  · exact absurd rfl h
  · obtain ⟨t, ht⟩ := card_pos.1 (Nat.pos_of_ne_zero h)
    exact ⟨k, t, (mem_filter.1 ht).1, (mem_filter.1 ht).2⟩

omit H N U D in
theorem lift {P : Finset V} {S : Finset P} (iS : Indep (fun v : P => x v) S) (f : V → ℕ) :
    Indep x (S.map (Function.Embedding.subtype fun v => v ∈ P)) ∧ ∑ v ∈ S.map (Function.Embedding.subtype fun v => v ∈ P), f v = ∑ v ∈ S, f v.1 := by
  refine ⟨fun a ha b hb ab => ?_, by rw [sum_map]; rfl⟩
  obtain ⟨a, ha', rfl⟩ := mem_map.1 ha
  obtain ⟨b, hb', rfl⟩ := mem_map.1 hb
  exact iS a ha' b hb' fun e => ab (by rw [e])

/-- **Nine bases and at most four marked slots: eight are met** (107zg once more). -/
theorem four_marks (hx : BowTies.IsRays x) {T : Finset (Finset V)} (hT : ∀ t ∈ T, IsB x t) (c : #T = 9) (full : Full x T) (A : Finset V) (hA : ∑ v ∈ A, times T v ≤ 4) :
    ∃ S, Indep x S ∧ Disjoint S A ∧ (∀ v ∈ S, ∃ t ∈ T, v ∈ t) ∧ 8 ≤ hits T S := by
  refine avoid hT (fun _ => le_rfl) ?_
  have tot := free_total hT A
  obtain ⟨a, b, d⟩ := list_system hx full A
  have e := sum_avail T A
  obtain ⟨S, iS, hS⟩ := all_weights H N U D a b d (k := 8) (by omega) le_rfl (by omega) (by omega)
  obtain ⟨i, s⟩ := lift iS (free T A)
  exact ⟨_, i, by rw [s]; exact hS⟩

omit H N U D in
/-- A failure as a system of weight at least 22 without an independent eight. -/
theorem failure (hx : BowTies.IsRays x) {T : Finset (Finset V)} (hT : ∀ t ∈ T, IsB x t) (A : Finset V) (fail : ¬∃ S, Indep x S ∧ Disjoint S A ∧ 8 ≤ hits T S) :
    (∀ S : Finset (avail T A), Indep (fun v : avail T A => x v) S → Disjoint (S.map (Function.Embedding.subtype fun v => v ∈ avail T A)) A ∧
      ∑ u ∈ S, free T A u.1 ≤ hits T (S.map (Function.Embedding.subtype fun v => v ∈ avail T A))) ∧
    ∀ S : Finset (avail T A), Indep (fun v : avail T A => x v) S → ∑ u ∈ S, free T A u.1 ≤ 7 := by
  have met : ∀ S : Finset (avail T A), Indep (fun v : avail T A => x v) S → Disjoint (S.map (Function.Embedding.subtype fun v => v ∈ avail T A)) A ∧
      ∑ u ∈ S, free T A u.1 ≤ hits T (S.map (Function.Embedding.subtype fun v => v ∈ avail T A)) := fun S iS => by
    refine ⟨disjoint_left.2 fun u hu k => by obtain ⟨u, -, rfl⟩ := mem_map.1 hu; exact (mem_filter.1 u.2).2.1 k, ?_⟩
    obtain ⟨i, s⟩ := lift iS (times T)
    refine le_trans (le_of_eq ?_) (s.symm.le.trans (weight_hits hT i))
    exact sum_congr rfl fun u _ => by unfold free; rw [ite_eq_right (mem_filter.1 u.2).2.1]
  refine ⟨met, fun S iS => ?_⟩
  by_contra k
  exact fail ⟨_, (lift iS (times T)).1, (met S iS).1, by have := (met S iS).2; omega⟩

theorem weight_22 (hx : BowTies.IsRays x) {T : Finset (Finset V)} (hT : ∀ t ∈ T, IsB x t) (c : #T = 9) (full : Full x T) (A : Finset V) (hA : ∑ v ∈ A, times T v ≤ 5)
    (fail : ¬∃ S, Indep x S ∧ Disjoint S A ∧ 8 ≤ hits T S) : ∑ u : avail T A, free T A u.1 = 22 := by
  have tot := free_total hT A
  obtain ⟨a, b, d⟩ := list_system hx full A
  have e := sum_avail T A
  by_contra k
  obtain ⟨S, iS, hS⟩ := all_weights H N U D a b d (k := 8) (by omega) le_rfl (by omega) (by omega)
  have := (failure hx hT A fail).2 S iS
  have : 8 ≤ ∑ u ∈ S, free T A u.1 := hS
  omega

/-- **A failure with at most five marks**: every available ray is part of an independent choice of available rays that meets (at least) seven of the nine bases. -/
theorem prescribe (hx : BowTies.IsRays x) {T : Finset (Finset V)} (hT : ∀ t ∈ T, IsB x t) (c : #T = 9) (full : Full x T) (A : Finset V) (hA : ∑ v ∈ A, times T v ≤ 5)
    (fail : ¬∃ S, Indep x S ∧ Disjoint S A ∧ 8 ≤ hits T S) {v : V} (hv : v ∈ avail T A) : ∃ S, v ∈ S ∧ Indep x S ∧ Disjoint S A ∧ 7 ≤ hits T S := by
  obtain ⟨a, b, d⟩ := list_system hx full A
  obtain ⟨met, no⟩ := failure hx hT A fail
  obtain ⟨S, vS, iS, hS⟩ := saturated H N U D a b d (weight_22 H N U D hx hT c full A hA fail) no ⟨v, hv⟩
  have h7 : ∑ u ∈ S, free T A u.1 = 7 := hS
  exact ⟨_, mem_map.2 ⟨_, vS, rfl⟩, (lift iS (times T)).1, (met S iS).1, by have := (met S iS).2; omega⟩

/-- The same for an external ray `y` without two perpendicular available neighbours. -/
theorem prescribe_external (hx : BowTies.IsRays x) {T : Finset (Finset V)} (hT : ∀ t ∈ T, IsB x t) (c : #T = 9) (full : Full x T) (A : Finset V) (hA : ∑ v ∈ A, times T v ≤ 5)
    (fail : ¬∃ S, Indep x S ∧ Disjoint S A ∧ 8 ≤ hits T S) {y : E} (y0 : y ≠ 0) (ny : ∀ v ∈ avail T A, ∀ r : ℝ, x v ≠ r • y)
    (apart : ∀ a ∈ avail T A, ∀ b ∈ avail T A, ⟪y, x a⟫_ℝ = 0 → ⟪y, x b⟫_ℝ = 0 → ⟪x a, x b⟫_ℝ ≠ 0) :
    ∃ S, Indep x S ∧ Disjoint S A ∧ (∀ v ∈ S, ⟪y, x v⟫_ℝ ≠ 0) ∧ 7 ≤ hits T S := by
  obtain ⟨a, b, d⟩ := list_system hx full A
  obtain ⟨met, no⟩ := failure hx hT A fail
  obtain ⟨S, iS, o, hS⟩ := external H N U D a b d (weight_22 H N U D hx hT c full A hA fail) no y0 (fun v => ny v v.2)
    (fun p r _ _ h1 h2 h3 _ _ _ => absurd h3 (apart p p.2 r r.2 h1 h2)) fun p r h1 h2 h3 => absurd h3 (apart p p.2 r r.2 h1 h2)
  have h7 : ∑ u ∈ S, free T A u.1 = 7 := hS
  refine ⟨_, (lift iS (times T)).1, (met S iS).1, fun v hv => ?_, by have := (met S iS).2; omega⟩
  obtain ⟨v, h, rfl⟩ := mem_map.1 hv
  exact o v h

end

end EightAtTwentyThree
