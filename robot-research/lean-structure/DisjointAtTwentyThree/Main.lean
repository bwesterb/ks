import EightAtTwentyThree.Main
import OneDoubledRay.Count

/-!
# Eight independent rays among twenty-three with disjoint bases (math-model 107zt): READ THIS
-/

open scoped InnerProductSpace
open Classical
open Finset

namespace DisjointAtTwentyThree

open TriangleRules (E)
open FifteenOff (Indep)
open RotatingSectors (IsB)
open WeightedCircle (nbrs)
open LayersOfWeight (edges)
open OneDoubledRay (common deg_nbrs)
open ThreeMarks (ne_of_orth)
open WeightTwentyThree
open EightAtTwentyThree (UnitRun)

/-- **The system**: 23 rays, every ray in at most one base, no eight independent rays. -/
structure Unit23 {V : Type} [Fintype V] (x : V → E) : Prop where
  rays : BowTies.IsRays x
  order : Fintype.card V = 23
  apart : ∀ v, tau x v ≤ 1
  seven : ∀ S, Indep x S → #S ≤ 7

/-- The right angles between the neighbours of `o` and the rest. -/
noncomputable def across {V : Type} [Fintype V] (x : V → E) (o : V) : ℕ := ∑ u ∈ nbrs x o, #(nbrs x u ∩ rest x o)

/-- **What section 1 proves about the centre `o`.** -/
structure Centre {V : Type} [Fintype V] (x : V → E) (o : V) : Prop extends Unit23 x where
  four : ∀ v, 4 ≤ #(nbrs x v)
  triangle : ∀ a b c, IsB x {a, b, c} → #(nbrs x a) + #(nbrs x b) + #(nbrs x c) ≤ 13
  greatest : ∀ v, #(nbrs x v) ≤ #(nbrs x o)
  prefer : tau x o = 0 → ∀ v, #(nbrs x v) = #(nbrs x o) → tau x v = 0
  /-- The four rows of the table: `d`, covered or not, `b`, `e`. -/
  rows : (#(nbrs x o) = 5 ∧ tau x o = 1 ∧ 13 ≤ across x o ∧ across x o ≤ 16 ∧ 26 ≤ edges x (rest x o) ∧ edges x (rest x o) ≤ 32) ∨
    (#(nbrs x o) = 5 ∧ tau x o = 0 ∧ across x o = 15 ∧ 27 ≤ edges x (rest x o) ∧ edges x (rest x o) ≤ 31) ∨
    (#(nbrs x o) = 4 ∧ tau x o = 1 ∧ across x o = 10 ∧ edges x (rest x o) = 31) ∨
    (#(nbrs x o) = 4 ∧ tau x o = 0 ∧ across x o = 12 ∧ edges x (rest x o) = 30)

/-- **The searches of section 2**: no such centre. -/
def Runs : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (o : V), ¬Centre x o

/-- **104g at 23 rays**: at most 51 right angles. -/
def Pairs23 : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → Fintype.card V = 23 → SeventyTwo.angles x ≤ 51

variable {V : Type} [Fintype V] {x : V → E}

omit [Fintype V] in
theorem sym {a b : V} (h : ⟪x a, x b⟫_ℝ = 0) : ⟪x b, x a⟫_ℝ = 0 := by rwa [real_inner_comm]

theorem base_mem {a b c : V} (F : ∀ v, tau x v ≤ 1) (hx : BowTies.IsRays x) {p p' : V} (B : IsB x {a, b, c}) (h1 : ⟪x a, x p⟫_ℝ = 0) (h2 : ⟪x a, x p'⟫_ℝ = 0) (h3 : ⟪x p, x p'⟫_ℝ = 0) :
    p = a ∨ p = b ∨ p = c := by
  have e : ({a, p, p'} : Finset V) = {a, b, c} := card_le_one.1 (F a) _ (mem_filter.2 ⟨mem_univ _, base3 hx h1 h2 h3, by simp⟩) _ (mem_filter.2 ⟨mem_univ _, B, by simp⟩)
  have : p ∈ ({a, b, c} : Finset V) := by rw [← e]; simp
  simpa using this

theorem no_base (hx : BowTies.IsRays x) {a p p' : V} (t : tau x a = 0) (h1 : ⟪x a, x p⟫_ℝ = 0) (h2 : ⟪x a, x p'⟫_ℝ = 0) (h3 : ⟪x p, x p'⟫_ℝ = 0) : False := by
  have := filter_eq_empty_iff.1 (card_eq_zero.1 t) (mem_univ ({a, p, p'} : Finset V))
  exact this ⟨base3 hx h1 h2 h3, by simp⟩

/-- No square. -/
theorem square (hx : BowTies.IsRays x) {a b p q : V} (ab : ⟪x a, x b⟫_ℝ = 0) (ap : ⟪x a, x p⟫_ℝ = 0) (bq : ⟪x b, x q⟫_ℝ = 0) (pq : ⟪x p, x q⟫_ℝ = 0) : a = q ∨ p = b := by
  by_cases h : a = q
  · exact Or.inl h
  · exact Or.inr (common hx h ap ab (sym pq) (sym bq))

namespace Unit23

theorem triangle (F : Unit23 x) {a b c : V} (B : IsB x {a, b, c}) : #(nbrs x a) + #(nbrs x b) + #(nbrs x c) ≤ 13 := by
  have hx := F.rays
  have n3 : #({a, b, c} : Finset V) = 3 := B.1
  have ab : a ≠ b := by rintro rfl; have : #({a, a, c} : Finset V) ≤ 2 := by simpa using card_le_two (a := a) (b := c)
                        omega
  have ac : a ≠ c := by rintro rfl; have : #({a, b, a} : Finset V) ≤ 2 := by rw [show ({a, b, a} : Finset V) = {a, b} by ext; simp; tauto]; exact card_le_two
                        omega
  have bc : b ≠ c := by rintro rfl; have : #({a, b, b} : Finset V) ≤ 2 := by simpa using card_le_two (a := a) (b := b)
                        omega
  have oab := B.2 a (by simp) b (by simp) ab
  have oac := B.2 a (by simp) c (by simp) ac
  have obc := B.2 b (by simp) c (by simp) bc
  have B2 : IsB x {b, a, c} := base3 hx (sym oab) obc oac
  have B3 : IsB x {c, a, b} := base3 hx (sym oac) (sym obc) oab
  let f : V → Finset V := fun v => (nbrs x v) \ {a, b, c}
  -- outside neighbours of one vertex
  have same : ∀ {a b c p p' : V}, IsB x {a, b, c} → ⟪x a, x p⟫_ℝ = 0 → ⟪x a, x p'⟫_ℝ = 0 → p ≠ b → p ≠ c → ⟪x p, x p'⟫_ℝ ≠ 0 := fun B h1 h2 n1 n2 h3 => by
    rcases base_mem F.apart hx B h1 h2 h3 with h | h | h
    · exact ne_of_orth hx h1 h.symm
    · exact n1 h
    · exact n2 h
  have mem : ∀ {v p}, p ∈ f v → ⟪x v, x p⟫_ℝ = 0 ∧ p ≠ a ∧ p ≠ b ∧ p ≠ c := fun h => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 h
    simp only [mem_insert, mem_singleton, not_or] at h2
    exact ⟨mem_nbrs.1 h1, h2⟩
  have cf : ∀ v, (∃ r s, r ≠ s ∧ ({a, b, c} : Finset V) ∩ nbrs x v = {r, s}) → #(f v) + 2 = #(nbrs x v) := fun v ⟨r, s, rs, e⟩ => by
    have := card_sdiff_add_card_inter (nbrs x v) {a, b, c}
    rw [inter_comm, e, card_pair rs] at this; exact this
  have self : ∀ v, v ∉ nbrs x v := fun v h => ne_of_orth hx (mem_nbrs.1 h) rfl
  have ca := cf a ⟨b, c, bc, by ext v; simp only [mem_inter, mem_insert, mem_singleton]; exact ⟨fun h => by rcases h.1 with rfl | h1 | h1; exacts [absurd h.2 (self _), Or.inl h1, Or.inr h1], fun h => by rcases h with rfl | rfl; exacts [⟨by simp, mem_nbrs.2 oab⟩, ⟨by simp, mem_nbrs.2 oac⟩]⟩⟩
  have cb := cf b ⟨a, c, ac, by ext v; simp only [mem_inter, mem_insert, mem_singleton]; exact ⟨fun h => by rcases h.1 with h1 | rfl | h1; exacts [Or.inl h1, absurd h.2 (self _), Or.inr h1], fun h => by rcases h with rfl | rfl; exacts [⟨by simp, mem_nbrs.2 (sym oab)⟩, ⟨by simp, mem_nbrs.2 obc⟩]⟩⟩
  have cc := cf c ⟨a, b, ab, by ext v; simp only [mem_inter, mem_insert, mem_singleton]; exact ⟨fun h => by rcases h.1 with h1 | h1 | rfl; exacts [Or.inl h1, Or.inr h1, absurd h.2 (self _)], fun h => by rcases h with rfl | rfl; exacts [⟨by simp, mem_nbrs.2 (sym oac)⟩, ⟨by simp, mem_nbrs.2 (sym obc)⟩]⟩⟩
  have d1 : Disjoint (f a) (f b) := disjoint_left.2 fun p h1 h2 => (mem h1).2.2.2 (common hx ab (mem h1).1 oac (mem h2).1 obc)
  have d2 : Disjoint (f a ∪ f b) (f c) := disjoint_left.2 fun p h1 h2 => by
    rcases mem_union.1 h1 with h | h
    · exact (mem h).2.2.1 (common hx ac (mem h).1 oab (mem h2).1 (sym obc))
    · exact (mem h).2.1 (common hx bc (mem h).1 (sym oab) (mem h2).1 (sym oac))
  have cross : ∀ {a b p q : V}, ⟪x a, x b⟫_ℝ = 0 → ⟪x a, x p⟫_ℝ = 0 → ⟪x b, x q⟫_ℝ = 0 → a ≠ q → p ≠ b → ⟪x p, x q⟫_ℝ ≠ 0 := fun h1 h2 h3 n1 n2 h4 => by
    rcases square hx h1 h2 h3 h4 with h | h
    · exact n1 h
    · exact n2 h
  have := F.seven (f a ∪ f b ∪ f c) (by
    intro p hp q hq _
    simp only [mem_union] at hp hq
    rcases hp with (hp | hp) | hp <;> rcases hq with (hq | hq) | hq
    · exact same B (mem hp).1 (mem hq).1 (mem hp).2.2.1 (mem hp).2.2.2
    · exact cross oab (mem hp).1 (mem hq).1 (mem hq).2.1.symm (mem hp).2.2.1
    · exact cross oac (mem hp).1 (mem hq).1 (mem hq).2.1.symm (mem hp).2.2.2
    · exact cross (sym oab) (mem hp).1 (mem hq).1 (mem hq).2.2.1.symm (mem hp).2.1
    · exact same B2 (mem hp).1 (mem hq).1 (mem hp).2.1 (mem hp).2.2.2
    · exact cross obc (mem hp).1 (mem hq).1 (mem hq).2.2.1.symm (mem hp).2.2.2
    · exact cross (sym oac) (mem hp).1 (mem hq).1 (mem hq).2.2.2.symm (mem hp).2.1
    · exact cross (sym obc) (mem hp).1 (mem hq).1 (mem hq).2.2.2.symm (mem hp).2.2.1
    · exact same B3 (mem hp).1 (mem hq).1 (mem hp).2.1 (mem hp).2.2.1)
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1] at this
  omega

/-- Two rays at a right angle outside the bases. -/
theorem uncovered (F : Unit23 x) {a b : V} (ab : ⟪x a, x b⟫_ℝ = 0) (ta : tau x a = 0) (tb : tau x b = 0) : #(nbrs x a) + #(nbrs x b) ≤ 9 := by
  have hx := F.rays
  have no : ∀ {a p p' : V}, tau x a = 0 → ⟪x a, x p⟫_ℝ = 0 → ⟪x a, x p'⟫_ℝ = 0 → ⟪x p, x p'⟫_ℝ ≠ 0 := fun t h1 h2 h3 => no_base hx t h1 h2 h3
  have d : Disjoint ((nbrs x a).erase b) ((nbrs x b).erase a) := disjoint_left.2 fun p h1 h2 =>
    no ta ab (mem_nbrs.1 (mem_erase.1 h1).2) (mem_nbrs.1 (mem_erase.1 h2).2)
  have cross : ∀ {a b p q : V}, ⟪x a, x b⟫_ℝ = 0 → p ∈ (nbrs x a).erase b → q ∈ (nbrs x b).erase a → ⟪x p, x q⟫_ℝ ≠ 0 := fun ab h1 h2 o => by
    rcases square hx ab (mem_nbrs.1 (mem_erase.1 h1).2) (mem_nbrs.1 (mem_erase.1 h2).2) o with h | h
    · exact (mem_erase.1 h2).1 h.symm
    · exact (mem_erase.1 h1).1 h
  have := F.seven ((nbrs x a).erase b ∪ (nbrs x b).erase a) (by
    intro p hp q hq _
    rcases mem_union.1 hp with hp | hp <;> rcases mem_union.1 hq with hq | hq
    · exact no ta (mem_nbrs.1 (mem_erase.1 hp).2) (mem_nbrs.1 (mem_erase.1 hq).2)
    · exact cross ab hp hq
    · exact cross (sym ab) hp hq
    · exact no tb (mem_nbrs.1 (mem_erase.1 hp).2) (mem_nbrs.1 (mem_erase.1 hq).2))
  rw [card_union_of_disjoint d, card_erase_of_mem (mem_nbrs.2 ab), card_erase_of_mem (mem_nbrs.2 (sym ab))] at this
  omega

end Unit23

/-- The degree inside a set. -/
theorem two_edges (hx : BowTies.IsRays x) (P : Finset V) : 2 * edges x P = ∑ v ∈ P, #(nbrs x v ∩ P) := by
  have h := SeventyTwo.sum_deg (x := fun v : P => x v)
  change _ = 2 * edges x P at h
  rw [← h, ← sum_coe_sort P]
  refine sum_congr rfl fun v _ => ?_
  rw [deg_nbrs (x := fun v : P => x v) (fun v => hx.1 v), ← card_map (Function.Embedding.subtype fun v => v ∈ P)]
  congr 1; ext a
  simp only [mem_map, nbrs, mem_filter, mem_univ, true_and, mem_inter, Function.Embedding.subtype_apply, Subtype.exists, exists_and_left, exists_prop, exists_eq_right_right]

theorem exists_centre (M : Pairs23) (F : Unit23 x) (h4 : ∀ v, 4 ≤ #(nbrs x v)) : ∃ o, Centre x o := by
  have hx := F.rays
  haveI : Nonempty V := Fintype.card_pos_iff.1 (by rw [F.order]; norm_num)
  obtain ⟨o, ho⟩ := Finite.exists_max fun v => 2 * #(nbrs x v) + tau x v
  have great : ∀ v, #(nbrs x v) ≤ #(nbrs x o) := fun v => by have := ho v; have := F.apart v; have := F.apart o; omega
  have pref : tau x o = 0 → ∀ v, #(nbrs x v) = #(nbrs x o) → tau x v = 0 := fun t v e => by have := ho v; omega
  refine ⟨o, F, h4, fun a b c B => F.triangle B, great, pref, ?_⟩
  set d := #(nbrs x o) with hd
  have no : o ∉ nbrs x o := fun h => ne_of_orth hx (mem_nbrs.1 h) rfl
  have cr : #(rest x o) + d + 1 = 23 := by
    have := card_sdiff_add_card_inter univ (insert o (nbrs x o))
    rw [univ_inter, card_insert_of_notMem no, card_univ, F.order] at this
    unfold rest; omega
  -- three parts of a neighbourhood
  have parts : ∀ u, #(nbrs x u) = #(nbrs x u ∩ rest x o) + #(nbrs x u ∩ nbrs x o) + (if ⟪x o, x u⟫_ℝ = 0 then 1 else 0) := fun u => by
    have e : nbrs x u = (nbrs x u ∩ rest x o ∪ nbrs x u ∩ nbrs x o) ∪ (nbrs x u ∩ {o}) := by
      ext p; simp only [mem_union, mem_inter, mem_singleton, mem_rest, mem_nbrs]
      by_cases h : p = o
      · rw [h]; simp only [and_true]; tauto
      · by_cases k : ⟪x o, x p⟫_ℝ = 0 <;> simp [h, k]
    have d1 : Disjoint (nbrs x u ∩ rest x o) (nbrs x u ∩ nbrs x o) := disjoint_left.2 fun p h1 h2 => (mem_rest.1 (mem_inter.1 h1).2).2 (mem_nbrs.1 (mem_inter.1 h2).2)
    have d2 : Disjoint (nbrs x u ∩ rest x o ∪ nbrs x u ∩ nbrs x o) (nbrs x u ∩ {o}) := disjoint_left.2 fun p h1 h2 => by
      have e := mem_singleton.1 (mem_inter.1 h2).2
      rcases mem_union.1 h1 with h | h
      · exact (mem_rest.1 (mem_inter.1 h).2).1 e
      · exact no (e ▸ (mem_inter.1 h).2)
    conv_lhs => rw [e]
    rw [card_union_of_disjoint d2, card_union_of_disjoint d1]
    congr 1
    by_cases k : ⟪x o, x u⟫_ℝ = 0
    · rw [ite_eq_left k, inter_eq_right.2 (singleton_subset_iff.2 (mem_nbrs.2 (sym k)))]; simp
    · rw [ite_eq_right k, card_eq_zero, eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨h1, h2⟩ := mem_inter.1 hp
      rw [mem_singleton.1 h2] at h1; exact k (sym (mem_nbrs.1 h1))
  have lab : ∀ u ∈ nbrs x o, #(nbrs x u) = #(nbrs x u ∩ rest x o) + #(nbrs x u ∩ nbrs x o) + 1 := fun u hu => by
    have := parts u; rwa [ite_eq_left (mem_nbrs.1 hu)] at this
  have hr : ∀ h ∈ rest x o, #(nbrs x h) = #(nbrs x h ∩ rest x o) + #(nbrs x h ∩ nbrs x o) := fun h hh => by
    have := parts h; rwa [ite_eq_right (mem_rest.1 hh).2, add_zero] at this
  -- `2 e + b` is the degree sum on the rest
  have dc : ∑ h ∈ rest x o, #(nbrs x h ∩ nbrs x o) = across x o := by
    unfold across
    have e : ∀ (A B : Finset V), ∑ h ∈ A, #(nbrs x h ∩ B) = ∑ h ∈ A, ∑ u ∈ B, if ⟪x h, x u⟫_ℝ = 0 then 1 else 0 := fun A B => sum_congr rfl fun h _ => by
      rw [← card_filter]; congr 1; ext p; simp [mem_nbrs, and_comm]
    rw [e, e, sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun h _ => by rw [real_inner_comm]
  have sumr : ∑ h ∈ rest x o, #(nbrs x h) = 2 * edges x (rest x o) + across x o := by
    rw [two_edges hx, ← dc, ← sum_add_distrib]; exact sum_congr rfl hr
  have low : 4 * #(rest x o) ≤ 2 * edges x (rest x o) + across x o := by
    rw [← sumr, mul_comm, ← smul_eq_mul, ← sum_const]; exact sum_le_sum fun h _ => h4 h
  have high : 2 * edges x (rest x o) + across x o ≤ d * #(rest x o) := by
    rw [← sumr, mul_comm, ← smul_eq_mul, ← sum_const]; exact sum_le_sum fun h _ => great h
  -- the degree sum on the neighbours
  obtain ⟨i, hi⟩ : ∃ i, i = ∑ u ∈ nbrs x o, #(nbrs x u ∩ nbrs x o) := ⟨_, rfl⟩
  have suml : ∑ u ∈ nbrs x o, #(nbrs x u) = across x o + i + d := by
    rw [hi, hd, across, ← sum_add_distrib, card_eq_sum_ones, ← sum_add_distrib]; exact sum_congr rfl lab
  have all : 2 * SeventyTwo.angles x = d + (across x o + i + d) + (2 * edges x (rest x o) + across x o) := by
    rw [← SeventyTwo.sum_deg, sum_congr rfl fun v _ => deg_nbrs hx.1 v, ← suml, ← sumr]
    have := sum_sdiff (f := fun v => #(nbrs x v)) (subset_univ (insert o (nbrs x o)))
    rw [sum_insert no] at this
    unfold rest; rw [← this]; ring
  have m51 := M V x hx F.order
  have lo : 4 * d ≤ across x o + i + d := by rw [← suml, hd, mul_comm, ← smul_eq_mul, ← sum_const]; exact sum_le_sum fun u _ => h4 u
  have up : across x o + i + d ≤ d * d := by
    rw [← suml]; refine (sum_le_sum fun u (_ : u ∈ nbrs x o) => great u).trans ?_
    rw [sum_const, smul_eq_mul]
  have d4 : 4 ≤ d := h4 o
  by_cases t0 : tau x o = 0
  · -- not covered
    have i0 : i = 0 := by
      rw [hi]; refine sum_eq_zero fun u hu => card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun p hp => ?_)
      obtain ⟨h1, h2⟩ := mem_inter.1 hp
      exact no_base hx t0 (mem_nbrs.1 hu) (mem_nbrs.1 h2) (mem_nbrs.1 h1)
    have disj : across x o ≤ #(rest x o) := by
      unfold across
      rw [← card_biUnion fun u hu u' hu' ne => disjoint_left.2 fun p h1 h2 => ?_]
      · exact card_le_card (biUnion_subset.2 fun u _ => inter_subset_right)
      · exact ne (common hx (mem_rest.1 (mem_inter.1 h1).2).1.symm (mem_nbrs.1 hu) (mem_nbrs.1 hu') (sym (mem_nbrs.1 (mem_inter.1 h1).1)) (sym (mem_nbrs.1 (mem_inter.1 h2).1)))
    have d5 : d ≤ 5 := by omega
    rcases (by omega : d = 4 ∨ d = 5) with h | h
    · rw [h] at high up
      refine Or.inr (Or.inr (Or.inr ⟨h, t0, by omega, by omega⟩))
    · have l4 : ∀ u ∈ nbrs x o, #(nbrs x u) ≤ 4 := fun u hu => by
        by_contra k
        have e : #(nbrs x u) = d := by have := great u; omega
        have := F.uncovered (mem_nbrs.1 hu) t0 (pref t0 u e)
        omega
      have up4 : across x o + i + d ≤ 4 * d := by
        rw [← suml]; refine (sum_le_sum l4).trans ?_
        rw [sum_const, smul_eq_mul, mul_comm]
      exact Or.inr (Or.inl ⟨h, t0, by omega, by omega, by omega⟩)
  · have t1 : tau x o = 1 := by have := F.apart o; omega
    obtain ⟨t, ht⟩ := card_pos.1 (Nat.pos_of_ne_zero t0)
    obtain ⟨-, B, ot⟩ := mem_filter.1 ht
    have c2 : #(t.erase o) = 2 := by rw [card_erase_of_mem ot, B.1]
    obtain ⟨a, b, ab, e⟩ := card_eq_two.1 c2
    obtain ⟨a1, a2⟩ := mem_erase.1 (show a ∈ t.erase o by rw [e]; simp)
    obtain ⟨b1, b2⟩ := mem_erase.1 (show b ∈ t.erase o by rw [e]; simp)
    have te : t = {o, a, b} := by rw [← e, insert_erase ot]
    have oa := B.2 o ot a a2 a1.symm
    have ob := B.2 o ot b b2 b1.symm
    have oab := B.2 a a2 b b2 ab
    rw [te] at B
    have tri := F.triangle B
    have i2 : i = 2 := by
      have v : ∀ u ∈ nbrs x o, #(nbrs x u ∩ nbrs x o) = (if u = a then 1 else 0) + if u = b then 1 else 0 := fun u hu => by
        have only : ∀ p, p ∈ nbrs x u ∩ nbrs x o → (u = a ∧ p = b) ∨ (u = b ∧ p = a) := fun p hp => by
          obtain ⟨h1, h2⟩ := mem_inter.1 hp
          have q1 := base_mem F.apart hx B (mem_nbrs.1 hu) (mem_nbrs.1 h2) (mem_nbrs.1 h1)
          have q2 := base_mem F.apart hx B (mem_nbrs.1 h2) (mem_nbrs.1 hu) (sym (mem_nbrs.1 h1))
          have n1 := ne_of_orth hx (mem_nbrs.1 hu)
          have n2 := ne_of_orth hx (mem_nbrs.1 h2)
          have n3 := ne_of_orth hx (mem_nbrs.1 h1)
          rcases q1 with q | q | q <;> rcases q2 with r | r | r
          · exact absurd q.symm n1
          · exact absurd q.symm n1
          · exact absurd q.symm n1
          · exact absurd r.symm n2
          · exact absurd (q.trans r.symm) n3
          · exact Or.inl ⟨q, r⟩
          · exact absurd r.symm n2
          · exact Or.inr ⟨q, r⟩
          · exact absurd (q.trans r.symm) n3
        by_cases ua : u = a
        · rw [ite_eq_left ua, ite_eq_right (by rw [ua]; exact ab)]
          refine card_eq_one.2 ⟨b, ext fun p => ?_⟩
          rw [mem_singleton]
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rcases only p h with k | k
            · exact k.2
            · exact absurd (ua.symm.trans k.1) ab
          · rw [h, ua]; exact mem_inter.2 ⟨mem_nbrs.2 oab, mem_nbrs.2 ob⟩
        · by_cases ub : u = b
          · rw [ite_eq_right ua, ite_eq_left ub]
            refine card_eq_one.2 ⟨a, ext fun p => ?_⟩
            rw [mem_singleton]
            refine ⟨fun h => ?_, fun h => ?_⟩
            · rcases only p h with k | k
              · exact absurd k.1 ua
              · exact k.2
            · rw [h, ub]; exact mem_inter.2 ⟨mem_nbrs.2 (sym oab), mem_nbrs.2 oa⟩
          · rw [ite_eq_right ua, ite_eq_right ub, card_eq_zero, eq_empty_iff_forall_notMem]
            intro p hp
            rcases only p hp with k | k
            · exact ua k.1
            · exact ub k.1
      rw [hi, sum_congr rfl v, sum_add_distrib, sum_ite_eq', sum_ite_eq', ite_eq_left (mem_nbrs.2 oa), ite_eq_left (mem_nbrs.2 ob)]
    have da := h4 a
    have db := h4 b
    have d5 : d ≤ 5 := by omega
    rcases (by omega : d = 4 ∨ d = 5) with h | h
    · rw [h] at high up
      exact Or.inr (Or.inr (Or.inl ⟨h, t1, by omega, by omega⟩))
    · -- the two mates have degree four
      have up3 : across x o + i + d ≤ 23 := by
        rw [← suml, ← add_sum_erase _ _ (mem_nbrs.2 oa), ← add_sum_erase _ _ (mem_erase.2 ⟨ab.symm, mem_nbrs.2 ob⟩)]
        have s := sum_le_sum fun u (_ : u ∈ ((nbrs x o).erase a).erase b) => great u
        rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_erase.2 ⟨ab.symm, mem_nbrs.2 ob⟩), card_erase_of_mem (mem_nbrs.2 oa), ← hd, h] at s
        norm_num at s
        omega
      exact Or.inl ⟨h, t1, by omega, by omega, by omega, by omega⟩

/-- **Weights one at 23** (the hypothesis `UnitRun` of M656). -/
theorem unit_run (H : Nineteen) (M : Pairs23) (R : Runs) : UnitRun := by
  intro V _ x w F h1
  have U : Unit23 x := ⟨F.rays, by have := F.total; rw [sum_congr rfl fun v _ => h1 v] at this; simpa using this, fun v => by have := F.bases v; rwa [h1 v] at this, fun S iS => by
    have := F.seven S iS; rw [sum_congr rfl fun v _ => h1 v] at this; simpa using this⟩
  obtain ⟨o, C⟩ := exists_centre M U fun v => by
    have l := F.local H v
    have e : q x w v = #(nbrs x v) := by unfold q; rw [sum_congr rfl fun u _ => h1 u]; simp
    rw [h1 v] at l; omega
  exact R V x o C

/-- **The theorem**: 23 rays, no two bases with a common ray: eight of them are pairwise not at right angles. -/
theorem disjoint_bases (H : Nineteen) (M : Pairs23) (R : Runs) (hx : BowTies.IsRays x) (hV : Fintype.card V = 23)
    (dis : ∀ s t, IsB x s → IsB x t → ∀ v, v ∈ s → v ∈ t → s = t) : ∃ S, Indep x S ∧ 8 ≤ #S := by
  by_contra no
  push Not at no
  refine unit_run H M R V x (fun _ => 1) ⟨hx, fun _ => le_rfl, fun v => card_le_one.2 fun s hs t ht => ?_, by simp [hV], fun S iS => ?_⟩ fun _ => rfl
  · exact dis s t (mem_filter.1 hs).2.1 (mem_filter.1 ht).2.1 v (mem_filter.1 hs).2.2 (mem_filter.1 ht).2.2
  · have := no S iS; simp; omega

end DisjointAtTwentyThree
