import JoinedStars.Saturate

/-!
# The count, the common saturation lemma, and the end of the proof (math-model 023b)

`mm`, `tt`, `uu`: extra pairs of `v`, `w`, `y` with the loose bases; `dl l l'`: of the four private leaves of a star;
`JJ`: ordered pairs of different loose bases that are joined (30 minus twice the `e` of the text).
`tot`: 10^8 times the bound for the sum of the shares.
-/

open scoped InnerProductSpace

namespace JoinedStars

open Classical TriangleRules
open NoFourfold StarBases

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

lemma loose_comm (v w : V) : loose T w v = loose T v w := by
  unfold loose; exact Finset.filter_congr fun t _ => and_comm

/-- Extra pairs of a ray with the loose bases. -/
noncomputable def ex (x : V → E) (T : Finset (Finset V)) (O : Finset (Finset V)) (a : V) : ℕ := ∑ o ∈ O, ed x T a o

/-- Extra pairs of the four private leaves with the loose bases. -/
noncomputable def dl (x : V → E) (T : Finset (Finset V)) (O : Finset (Finset V)) (l l' : Fin 3 → V) : ℕ :=
  ex x T O (l 1) + ex x T O (l' 1) + (ex x T O (l 2) + ex x T O (l' 2))

noncomputable def JJ (x : V → E) (T : Finset (Finset V)) (O : Finset (Finset V)) : ℕ := ∑ o ∈ O, ∑ o' ∈ O, jo x T o o'

/-- The saturating bases that meet the ray `z`. -/
noncomputable def sat (x : V → E) (T : Finset (Finset V)) (O : Finset (Finset V)) (l l' : Fin 3 → V) (z : V) :
    Finset (Finset V) := O.filter fun o => SatB x T l l' o ∧ 1 ≤ ed x T z o

lemma mem_sat {O : Finset (Finset V)} {l l' : Fin 3 → V} {z : V} {o : Finset V} :
    o ∈ sat x T O l l' z ↔ o ∈ O ∧ SatB x T l l' o ∧ 1 ≤ ed x T z o := Finset.mem_filter

/-- `10^8` times the bound for a centre with `d` extra neighbours: `C(d)` of the text. -/
def Cn : ℕ → ℕ
  | 0 => 2349371
  | 1 => 5157350
  | 2 => 7048111
  | 3 => 8051188
  | 4 => 8782003
  | 5 => 9331433
  | k + 6 => 2349371 + 2807979 * (k + 6)

/-- `10^8 P(n, d)`: the bound for `n` rays in one base with `d` extra pairs together. -/
def Pn (n d : ℕ) : ℕ := min (1555240 * d) (2585680 * n + 262400 * d)

/-- `10^8 Q`, with the bound `L` for the four leaves of `w`. -/
def tot (m t u d d' J L : ℕ) : ℕ :=
  Cn m + Cn t + Pn 1 u + Pn 4 d + L + (18 * 2585680 + 262400 * (m + t + u + d + d' + J))

namespace Conf
variable {v w y : V} {l l' m m' : Fin 3 → V} (h : Conf x T v w y l l' m m')
include h

/-! ### Counts -/

lemma rule0 {o : Finset V} (ho : o ∈ loose T v w) : ed x T v o + (ed x T w o + ed x T y o) ≤ 1 := by
  have := h.rule 0 ho; rwa [h.l0, h.l0'] at this

lemma count1 : ex x T (loose T v w) v + (ex x T (loose T v w) w + ex x T (loose T v w) y) ≤ 6 := by
  unfold ex
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← h.six, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun o ho => h.rule0 ho

omit h in
lemma dl_eq (O : Finset (Finset V)) : dl x T O l l' =
    ∑ o ∈ O, (ed x T (l 1) o + ed x T (l' 1) o + (ed x T (l 2) o + ed x T (l' 2) o)) := by
  unfold dl ex; simp only [Finset.sum_add_distrib]

lemma count2 : dl x T (loose T v w) l l' + 2 * ex x T (loose T v w) v ≤ 12 := by
  rw [dl_eq]; unfold ex
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, show 12 = (loose T v w).card * 2 by rw [h.six]]
  refine Finset.sum_le_card_nsmul _ _ 2 fun o ho => ?_
  have := h.rule 1 ho; have := h.rule 2 ho
  omega

/-- A base that meets `w` or `y` and has two pairs with private leaves saturates the star. -/
lemma satB_of {o : Finset V} (ho : o ∈ loose T v w) (h1 : 1 ≤ ed x T w o + ed x T y o)
    (h2 : 2 ≤ ed x T (l 1) o + ed x T (l' 1) o + (ed x T (l 2) o + ed x T (l' 2) o)) : SatB x T l l' o := by
  have r0 := h.rule 0 ho; have r1 := h.rule 1 ho; have r2 := h.rule 2 ho
  have e0 := h.l0; have e0' := h.l0'
  intro i
  fin_cases i
  · show ed x T (l 0) o + ed x T (l' 0) o = 1
    rw [e0, e0'] at r0 ⊢; omega
  · show ed x T (l 1) o + ed x T (l' 1) o = 1
    omega
  · show ed x T (l 2) o + ed x T (l' 2) o = 1
    omega

lemma count3 : ex x T (loose T v w) y + dl x T (loose T v w) l l' + 2 * ex x T (loose T v w) v ≤
    12 + (sat x T (loose T v w) l l' y).card := by
  rw [dl_eq]; unfold ex sat
  rw [Finset.mul_sum, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    show 12 = ∑ o ∈ loose T v w, 2 by rw [Finset.sum_const, h.six]; norm_num, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun o ho => ?_
  have := h.rule 1 ho; have := h.rule 2 ho; have r0 := h.rule0 ho
  split_ifs with hs
  · omega
  · by_contra hc
    exact hs ⟨h.satB_of ho (by omega) (by omega), by omega⟩

lemma count4 : ex x T (loose T v w) y + ex x T (loose T v w) w + dl x T (loose T v w) l l' +
    2 * ex x T (loose T v w) v ≤
    12 + ((sat x T (loose T v w) l l' y).card + (sat x T (loose T v w) l l' w).card) := by
  rw [dl_eq]; unfold ex sat
  rw [Finset.mul_sum, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    show 12 = ∑ o ∈ loose T v w, 2 by rw [Finset.sum_const, h.six]; norm_num, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun o ho => ?_
  have := h.rule 1 ho; have := h.rule 2 ho; have r0 := h.rule0 ho
  by_cases hc : ed x T y o + ed x T w o + (ed x T (l 1) o + ed x T (l' 1) o + (ed x T (l 2) o + ed x T (l' 2) o)) +
      2 * ed x T v o ≤ 2
  · omega
  · have s := h.satB_of ho (by omega) (by omega)
    simp only [s, true_and]
    split_ifs <;> omega

lemma count5 : ex x T (loose T v w) y + (dl x T (loose T v w) l l' + 2 * ex x T (loose T v w) v) +
    (dl x T (loose T v w) m m' + 2 * ex x T (loose T v w) w) ≤
    24 + (sat x T (loose T v w) l l' y ∩ sat x T (loose T v w) m m' y).card := by
  have e : sat x T (loose T v w) l l' y ∩ sat x T (loose T v w) m m' y =
      (loose T v w).filter fun o => (SatB x T l l' o ∧ 1 ≤ ed x T y o) ∧ SatB x T m m' o ∧ 1 ≤ ed x T y o := by
    ext o; simp only [Finset.mem_inter, mem_sat, Finset.mem_filter]; tauto
  rw [e, dl_eq, dl_eq]; unfold ex
  rw [Finset.mul_sum, Finset.mul_sum, Finset.card_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    show 24 = ∑ o ∈ loose T v w, 4 by rw [Finset.sum_const, h.six]; norm_num, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun o ho => ?_
  have ho' : o ∈ loose T w v := by rw [loose_comm]; exact ho
  have := h.rule 1 ho; have := h.rule 2 ho; have r0 := h.rule0 ho
  have := h.swap.rule 1 ho'; have := h.swap.rule 2 ho'
  split_ifs with hs
  · omega
  · by_contra hc
    exact hs ⟨⟨h.satB_of ho (by omega) (by omega), by omega⟩, h.swap.satB_of ho' (by omega) (by omega), by omega⟩

/-- Pairs of loose bases that are not joined lower `JJ`. -/
lemma missing {S : Finset (Finset V × Finset V)} (hS : S ⊆ (loose T v w).offDiag)
    (h0 : ∀ q ∈ S, ¬1 ≤ jo x T q.1 q.2) : JJ x T (loose T v w) + S.card ≤ 30 := by
  have c : (loose T v w).offDiag.card = 30 := by rw [Finset.offDiag_card, h.six]
  have e1 : JJ x T (loose T v w) = ∑ q ∈ (loose T v w).offDiag, jo x T q.1 q.2 := by
    unfold JJ
    rw [← Finset.sum_product', ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _)]
    rw [Finset.sum_eq_zero, zero_add]
    intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_diag.1 hq
    by_contra hh
    obtain ⟨a, ha, b, hb, hab⟩ := jo_pos.1 (Nat.one_le_iff_ne_zero.2 hh)
    exact hab.2 q.1 (mem_loose.1 h1).1 ha (h2 ▸ hb)
  rw [e1, ← c, ← Finset.sum_sdiff hS, Finset.sum_eq_zero (s := S) (fun q hq => by have := h0 q hq; omega), add_zero,
    ← Finset.card_sdiff_add_card_eq_card hS]
  refine Nat.add_le_add_right ?_ _
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun q hq => ?_
  obtain ⟨h1, h2, -⟩ := Finset.mem_offDiag.1 (Finset.mem_sdiff.1 hq).1
  exact (e_base_le h.ns h.base (mem_loose.1 h1).1 (mem_loose.1 h2).1).trans (by split_ifs <;> norm_num)

lemma missing_one {a b : Finset V} (ha : a ∈ loose T v w) (hb : b ∈ loose T v w) (hne : a ≠ b)
    (h0 : ¬1 ≤ jo x T a b) : JJ x T (loose T v w) + 2 ≤ 30 := by
  have := h.missing (S := {(a, b), (b, a)}) (by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    exacts [Finset.mem_offDiag.2 ⟨ha, hb, hne⟩, Finset.mem_offDiag.2 ⟨hb, ha, hne.symm⟩]) (by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    exacts [h0, by rw [jo_comm]; exact h0])
  rwa [Finset.card_pair (by simp [Prod.ext_iff, hne])] at this

/-- Two different pairs that are not joined. -/
lemma missing_two {a b c d : Finset V} (ha : a ∈ loose T v w) (hb : b ∈ loose T v w) (hne : a ≠ b)
    (hc : c ∈ loose T v w) (hd : d ∈ loose T v w) (hne' : c ≠ d) (k1 : ¬(c = a ∧ d = b)) (k2 : ¬(c = b ∧ d = a))
    (h0 : ¬1 ≤ jo x T a b) (h1 : ¬1 ≤ jo x T c d) : JJ x T (loose T v w) + 4 ≤ 30 := by
  have := h.missing (S := {(a, b), (b, a), (c, d), (d, c)}) (by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    exacts [Finset.mem_offDiag.2 ⟨ha, hb, hne⟩, Finset.mem_offDiag.2 ⟨hb, ha, hne.symm⟩,
      Finset.mem_offDiag.2 ⟨hc, hd, hne'⟩, Finset.mem_offDiag.2 ⟨hd, hc, hne'.symm⟩]) (by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    exacts [h0, by rw [jo_comm]; exact h0, h1, by rw [jo_comm]; exact h1])
  rwa [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair] at this
  · simp [Prod.ext_iff, hne']
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, not_or]; tauto
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, not_or]; tauto

/-- No join at all between two disjoint sets `P`, `Q` of loose bases, and one more missing pair. -/
lemma missing_block {P Q : Finset (Finset V)} (hP : P ⊆ loose T v w) (hQ : Q ⊆ loose T v w) (hd : Disjoint P Q)
    (h0 : ∀ a ∈ P, ∀ b ∈ Q, ¬1 ≤ jo x T a b) {c d : Finset V} (hc : c ∈ P) (hd' : d ∈ loose T v w)
    (hdQ : d ∉ Q) (hcd : c ≠ d) (h1 : ¬1 ≤ jo x T c d) :
    JJ x T (loose T v w) + (2 * (P.card * Q.card) + 2) ≤ 30 := by
  have nPQ : ∀ {a b}, a ∈ P → b ∈ Q → a ≠ b := fun ha hb => Finset.disjoint_iff_ne.1 hd _ ha _ hb
  have cQ : c ∉ Q := Finset.disjoint_left.1 hd hc
  have := h.missing (S := (P ×ˢ Q ∪ Q ×ˢ P) ∪ {(c, d), (d, c)}) (by
    intro q hq
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with (⟨a, b⟩ | ⟨a, b⟩) | rfl | rfl
    exacts [Finset.mem_offDiag.2 ⟨hP a, hQ b, nPQ a b⟩, Finset.mem_offDiag.2 ⟨hQ a, hP b, (nPQ b a).symm⟩,
      Finset.mem_offDiag.2 ⟨hP hc, hd', hcd⟩, Finset.mem_offDiag.2 ⟨hd', hP hc, hcd.symm⟩]) (by
    intro q hq
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with (⟨a, b⟩ | ⟨a, b⟩) | rfl | rfl
    exacts [h0 _ a _ b, by rw [jo_comm]; exact h0 _ b _ a, h1, by rw [jo_comm]; exact h1])
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
    Finset.card_pair (by simp [Prod.ext_iff, hcd])] at this
  · rw [mul_comm Q.card] at this; omega
  · refine Finset.disjoint_left.2 fun q h1 h2 => ?_
    exact Finset.disjoint_left.1 hd (Finset.mem_product.1 h1).1 (Finset.mem_product.1 h2).1
  · refine Finset.disjoint_left.2 fun q h1 h2 => ?_
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h2 with rfl | rfl <;> simp only at h1 <;> tauto

/-! ### The common saturation lemma -/

lemma sat_two {z : V} (hz : z = w ∨ z = y) : (sat x T (loose T v w) l l' z).card ≤ 2 :=
  h.two_same (fun o ho => ⟨(mem_sat.1 ho).1, (mem_sat.1 ho).2.1⟩) fun o ho o' ho' => by
    rcases hz with rfl | rfl
    exacts [Or.inr ⟨(mem_sat.1 ho).2.2, (mem_sat.1 ho').2.2⟩, Or.inl ⟨(mem_sat.1 ho).2.2, (mem_sat.1 ho').2.2⟩]

lemma sat_disj : Disjoint (sat x T (loose T v w) l l' y) (sat x T (loose T v w) l l' w) :=
  Finset.disjoint_left.2 fun o h1 h2 => by
    have := h.rule0 (mem_sat.1 h1).1
    have := (mem_sat.1 h1).2.2; have := (mem_sat.1 h2).2.2
    omega

/-- What an adjacent join at `v` excludes, if `D`, `D'` saturate both stars. -/
lemma no_both {D D' : Finset V} (hD : D ∈ sat x T (loose T v w) l l' y ∩ sat x T (loose T v w) m m' y)
    (hD' : D' ∈ sat x T (loose T v w) l l' y ∩ sat x T (loose T v w) m m' y) (hne : D ≠ D')
    (hj : ∃ a ∈ sat x T (loose T v w) l l' y, ∃ b ∈ sat x T (loose T v w) l l' w, 1 ≤ jo x T a b) :
    ¬1 ≤ jo x T D D' ∧
    ¬∃ a ∈ sat x T (loose T v w) m m' y, ∃ b ∈ sat x T (loose T v w) m m' v, 1 ≤ jo x T a b := by
  obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hD
  obtain ⟨h1', h2'⟩ := Finset.mem_inter.1 hD'
  obtain ⟨lD, s1, y1⟩ := mem_sat.1 h1
  obtain ⟨-, s2, -⟩ := mem_sat.1 h2
  obtain ⟨lD', s1', y1'⟩ := mem_sat.1 h1'
  obtain ⟨-, s2', -⟩ := mem_sat.1 h2'
  obtain ⟨n, hn⟩ := h.num lD s1
  obtain ⟨p, hp⟩ := h.swap.num (by rw [loose_comm]; exact lD) s2
  obtain ⟨q1, q2⟩ := h.common_equal lD lD' hne s1 s2 s1' s2' y1 y1' hn hp
  obtain ⟨-, q3⟩ := h.common_sum lD s1 s2 y1 hn hp
  obtain ⟨a, ha, b, hb, hab⟩ := hj
  obtain ⟨la, sa, ya⟩ := mem_sat.1 ha
  obtain ⟨lb, sb, wb⟩ := mem_sat.1 hb
  obtain ⟨n', hn'⟩ := h.num la sa
  have A := h.adj_join la lb sa sb ya wb hn' hab
  rw [show hgt x v n' = hgt x v n from funext fun i => h.hgt_eq lD la s1 sa hn hn' i] at A
  obtain ⟨q4, q5⟩ := adj_equal (h.hgt_three lD s1 hn) q1 A
  constructor
  · intro hj
    obtain ⟨i, hi⟩ := h.opp_join lD lD' hne s1 s1' (Or.inl ⟨y1, y1'⟩) hn hj
    exact q5 i hi
  · rintro ⟨a, ha, b, hb, hab⟩
    obtain ⟨la, sa, ya⟩ := mem_sat.1 ha
    obtain ⟨lb, sb, wb⟩ := mem_sat.1 hb
    rw [← loose_comm] at la lb lD
    obtain ⟨p', hp'⟩ := h.swap.num la sa
    have A := h.swap.adj_join la lb sa sb ya wb hp' hab
    rw [show hgt x w p' = hgt x w p from funext fun i => h.swap.hgt_eq lD la s2 sa hp hp' i] at A
    have := (adj_equal (h.swap.hgt_three lD s2 hp) q2 A).1
    linarith

/-- **Common saturation lemma**, in numbers. -/
theorem common_sat (h2 : 2 ≤ (sat x T (loose T v w) l l' y ∩ sat x T (loose T v w) m m' y).card)
    (h4 : 1 ≤ (sat x T (loose T v w) m m' v).card) :
    JJ x T (loose T v w) + (4 * min (sat x T (loose T v w) l l' w).card (sat x T (loose T v w) m m' v).card + 2) ≤ 30 := by
  set A := sat x T (loose T v w) l l' y with hA
  set B := sat x T (loose T v w) l l' w with hB
  set A' := sat x T (loose T v w) m m' y with hA'
  set B' := sat x T (loose T v w) m m' v with hB'
  have dA : Disjoint A B := h.sat_disj
  have dA' : Disjoint A' B' := by have := h.swap.sat_disj; rwa [loose_comm] at this
  have cA : 2 ≤ A.card := h2.trans (Finset.card_le_card Finset.inter_subset_left)
  have cA' : 2 ≤ A'.card := h2.trans (Finset.card_le_card Finset.inter_subset_right)
  have sub : ∀ {l l' : Fin 3 → V} {z}, sat x T (loose T v w) l l' z ⊆ loose T v w := fun {_ _ _} => Finset.filter_subset _ _
  obtain ⟨D, hD, D', hD', hne⟩ := Finset.one_lt_card.1 h2
  have DA := (Finset.mem_inter.1 hD).1; have DA' := (Finset.mem_inter.1 hD).2
  have D'A := (Finset.mem_inter.1 hD').1; have D'A' := (Finset.mem_inter.1 hD').2
  have m1 := Nat.mul_le_mul_right B.card cA
  have m2 := Nat.mul_le_mul_right B'.card cA'
  by_cases c1 : ∃ a ∈ A, ∃ b ∈ B, 1 ≤ jo x T a b
  · obtain ⟨k1, k2⟩ := h.no_both hD hD' hne c1
    push Not at k2
    have := h.missing_block (P := A') (Q := B') sub sub dA' (fun a ha b hb => not_le.2 (k2 a ha b hb)) DA'
      (sub D'A') (Finset.disjoint_left.1 dA' D'A') hne k1
    have := min_le_right B.card B'.card
    omega
  · have min1 := min_le_left B.card B'.card
    push Not at c1
    by_cases c2 : ∃ a ∈ A', ∃ b ∈ B', 1 ≤ jo x T a b
    · have k1 : ¬1 ≤ jo x T D D' := by
        have := (h.swap.no_both (D := D) (D' := D') (by rw [loose_comm, Finset.inter_comm]; exact hD)
          (by rw [loose_comm, Finset.inter_comm]; exact hD') hne (by rw [loose_comm]; exact c2)).1
        exact this
      have := h.missing_block (P := A) (Q := B) sub sub dA (fun a ha b hb => not_le.2 (c1 a ha b hb)) DA
        (sub D'A) (Finset.disjoint_left.1 dA D'A) hne k1
      omega
    · push Not at c2
      obtain ⟨b, hb⟩ := Finset.card_pos.1 h4
      have bB : b ∉ B := fun hb' => by
        have := h.rule0 (sub hb)
        have := (mem_sat.1 hb).2.2; have := (mem_sat.1 hb').2.2
        omega
      have := h.missing_block (P := A) (Q := B) sub sub dA (fun a ha b hb => not_le.2 (c1 a ha b hb)) DA
        (sub hb) bB (Finset.disjoint_iff_ne.1 dA' _ DA' _ hb) (not_le.2 (c2 D DA' b hb))
      omega

/-! ### Which heights occur -/

/-- Both kinds of joins at `v`: the heights are `1/2`, `1/3`, `1/6`. -/
lemma triple {a b c d o : Finset V} {z : V} (hz : z = w ∨ z = y) (ha : a ∈ sat x T (loose T v w) l l' z)
    (hb : b ∈ sat x T (loose T v w) l l' z) (hab : a ≠ b) (j1 : 1 ≤ jo x T a b)
    (hc : c ∈ sat x T (loose T v w) l l' y) (hd : d ∈ sat x T (loose T v w) l l' w) (j2 : 1 ≤ jo x T c d)
    (ho : o ∈ loose T v w) (hs : SatB x T l l' o) {n : Fin 3 → V} (hn : Num x T l l' o n) :
    ∃ i j k, (∀ a, a = i ∨ a = j ∨ a = k) ∧ j ≠ k ∧ hgt x v n i = 1 / 2 ∧ hgt x v n j = 1 / 3 ∧
      hgt x v n k = 1 / 6 := by
  obtain ⟨la, sa, ya⟩ := mem_sat.1 ha
  obtain ⟨lb, sb, yb⟩ := mem_sat.1 hb
  obtain ⟨lc, sc, yc⟩ := mem_sat.1 hc
  obtain ⟨ld, sd, yd⟩ := mem_sat.1 hd
  obtain ⟨p, hp⟩ := h.num la sa
  obtain ⟨q, hq⟩ := h.num lc sc
  refine both_joins (h.hgt_three ho hs hn) ?_ ?_
  · obtain ⟨i, hi⟩ := h.opp_join la lb hab sa sb (by rcases hz with rfl | rfl; exacts [Or.inr ⟨ya, yb⟩, Or.inl ⟨ya, yb⟩]) hp j1
    exact ⟨i, by rw [h.hgt_eq la ho sa hs hp hn i]; exact hi⟩
  · have := h.adj_join lc ld sc sd yc yd hq j2
    rwa [show hgt x v n = hgt x v q from funext fun i => h.hgt_eq lc ho sc hs hq hn i]

/-- Three saturating bases contain an opposite and an adjacent pair. -/
lemma three_split (h3 : 3 ≤ (sat x T (loose T v w) l l' y).card + (sat x T (loose T v w) l l' w).card) :
    (∃ z, (z = w ∨ z = y) ∧ ∃ a ∈ sat x T (loose T v w) l l' z, ∃ b ∈ sat x T (loose T v w) l l' z, a ≠ b) ∧
    ∃ c ∈ sat x T (loose T v w) l l' y, ∃ d ∈ sat x T (loose T v w) l l' w, c ≠ d := by
  have c1 := h.sat_two (Or.inl rfl); have c2 := h.sat_two (Or.inr rfl)
  constructor
  · by_cases k : 2 ≤ (sat x T (loose T v w) l l' y).card
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 k
      exact ⟨y, Or.inr rfl, a, ha, b, hb, hab⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < (sat x T (loose T v w) l l' w).card by omega)
      exact ⟨w, Or.inl rfl, a, ha, b, hb, hab⟩
  · obtain ⟨c, hc⟩ := Finset.card_pos.1 (show 0 < (sat x T (loose T v w) l l' y).card by omega)
    obtain ⟨d, hd⟩ := Finset.card_pos.1 (show 0 < (sat x T (loose T v w) l l' w).card by omega)
    exact ⟨c, hc, d, hd, Finset.disjoint_iff_ne.1 h.sat_disj _ hc _ hd⟩

lemma triple_all (h3 : 3 ≤ (sat x T (loose T v w) l l' y).card + (sat x T (loose T v w) l l' w).card)
    (hJ : 29 ≤ JJ x T (loose T v w)) {o : Finset V}
    (ho : o ∈ loose T v w) (hs : SatB x T l l' o) {n : Fin 3 → V} (hn : Num x T l l' o n) :
    ∃ i j k, (∀ a, a = i ∨ a = j ∨ a = k) ∧ j ≠ k ∧ hgt x v n i = 1 / 2 ∧ hgt x v n j = 1 / 3 ∧
      hgt x v n k = 1 / 6 := by
  have join : ∀ a ∈ loose T v w, ∀ b ∈ loose T v w, a ≠ b → 1 ≤ jo x T a b := fun a ha b hb hab => by
    by_contra hh; have := h.missing_one ha hb hab hh; omega
  obtain ⟨⟨z, hz, a, ha, b, hb, hab⟩, c, hc, d, hd, hcd⟩ := h.three_split h3
  exact h.triple hz ha hb hab (join a (mem_sat.1 ha).1 b (mem_sat.1 hb).1 hab) hc hd
    (join c (mem_sat.1 hc).1 d (mem_sat.1 hd).1 hcd) ho hs hn

omit h in
lemma half_max {c : Fin 3 → ℝ} (hc : ∃ i j k, (∀ a, a = i ∨ a = j ∨ a = k) ∧ j ≠ k ∧ c i = 1 / 2 ∧ c j = 1 / 3 ∧
    c k = 1 / 6) (a : Fin 3) : c a ≤ 1 / 2 := by
  obtain ⟨i, j, k, all, -, h1, h2, h3⟩ := hc
  rcases all a with rfl | rfl | rfl <;> linarith

/-- **All pairs joined** (rows 1, 4, 5): a private pair of leaves of `w` has height 1/6. -/
lemma low_sixth (hJ : 29 ≤ JJ x T (loose T v w))
    (h1 : 1 ≤ (sat x T (loose T v w) l l' y ∩ sat x T (loose T v w) m m' y).card)
    (h3 : 3 ≤ (sat x T (loose T v w) l l' y).card + (sat x T (loose T v w) l l' w).card)
    (h3' : 3 ≤ (sat x T (loose T v w) m m' y).card + (sat x T (loose T v w) m m' v).card) :
    ∃ i, i ≠ 0 ∧ ∃ o ∈ loose T v w, SatB x T m m' o ∧ ∃ p, Num x T m m' o p ∧ hgt x w p i ≤ 1 / 6 := by
  obtain ⟨D, hD⟩ := Finset.card_pos.1 h1
  obtain ⟨a, b⟩ := Finset.mem_inter.1 hD
  obtain ⟨lD, s1, y1⟩ := mem_sat.1 a
  obtain ⟨-, s2, -⟩ := mem_sat.1 b
  obtain ⟨n, hn⟩ := h.num lD s1
  obtain ⟨p, hp⟩ := h.swap.num (by rw [loose_comm]; exact lD) s2
  have t1 := h.triple_all h3 hJ lD s1 hn
  have t2 := h.swap.triple_all (by rw [loose_comm]; exact h3') (by rw [loose_comm]; exact hJ)
    (by rw [loose_comm]; exact lD) s2 hp
  have s := (h.common_sum lD s1 s2 y1 hn hp).2
  have u1 := half_max t1 0
  obtain ⟨i, j, k, -, -, -, -, hk⟩ := t2
  refine ⟨k, ?_, D, lD, s2, p, hp, hk.le⟩
  rintro rfl
  linarith

/-- **At most one pair not joined** (rows 2 and 3): a private pair of leaves of `w` has height at most 1/3. -/
lemma low_third (hJ : 28 ≤ JJ x T (loose T v w)) (hu : ex x T (loose T v w) y ≤ 2)
    (h2 : 2 ≤ (sat x T (loose T v w) m m' y).card) (h2' : 1 ≤ (sat x T (loose T v w) m m' v).card)
    (h3 : JJ x T (loose T v w) ≤ 28 → 3 ≤ (sat x T (loose T v w) l l' y).card + (sat x T (loose T v w) l l' w).card) :
    ∃ i, i ≠ 0 ∧ ∃ o ∈ loose T v w, SatB x T m m' o ∧ ∃ p, Num x T m m' o p ∧ hgt x w p i ≤ 1 / 3 := by
  obtain ⟨D, hD, D', hD', hne⟩ := Finset.one_lt_card.1 h2
  obtain ⟨X, hX⟩ := Finset.card_pos.1 h2'
  obtain ⟨lD, s2, y2⟩ := mem_sat.1 hD
  obtain ⟨lD', s2', y2'⟩ := mem_sat.1 hD'
  obtain ⟨lX, sX, vX⟩ := mem_sat.1 hX
  have comm : ∀ {o}, o ∈ loose T v w → o ∈ loose T w v := fun ho => by rw [loose_comm]; exact ho
  have dj := h.swap.sat_disj
  rw [loose_comm] at dj
  have nX : D ≠ X := Finset.disjoint_iff_ne.1 dj _ hD _ hX
  have nX' : D' ≠ X := Finset.disjoint_iff_ne.1 dj _ hD' _ hX
  by_cases j0 : 1 ≤ jo x T D D'
  · obtain ⟨p, hp⟩ := h.swap.num (comm lD) s2
    have t : ∃ c ∈ sat x T (loose T v w) m m' y, 1 ≤ jo x T c X := by
      by_contra hno
      push Not at hno
      have := h.missing_two lD lX nX lD' lX nX' (fun k => hne k.1.symm) (fun k => nX' k.1)
        (not_le.2 (hno D hD)) (not_le.2 (hno D' hD'))
      omega
    obtain ⟨c, hc, j1⟩ := t
    rw [← loose_comm] at hD hD' hc hX
    obtain ⟨i, j, k, -, hjk, h1, h2, h3⟩ := h.swap.triple (Or.inr rfl) hD hD' hne j0 hc hX j1 (comm lD) s2 hp
    by_cases hj : j = 0
    · exact ⟨k, fun hk => hjk (hj.trans hk.symm), D, lD, s2, p, hp, by rw [h3]; norm_num⟩
    · exact ⟨j, hj, D, lD, s2, p, hp, h2.le⟩
  · have hJ' : JJ x T (loose T v w) ≤ 28 := by have := h.missing_one lD lD' hne j0; omega
    have h3 := h3 hJ'
    have join : ∀ a ∈ loose T v w, ∀ b ∈ loose T v w, a ≠ b → ¬(a = D ∧ b = D') → ¬(a = D' ∧ b = D) →
        1 ≤ jo x T a b := fun a ha b hb hab k1 k2 => by
      by_contra hh
      have := h.missing_two lD lD' hne ha hb hab k1 k2 j0 hh
      omega
    -- the bases that meet `y` are `D` and `D'`
    have cU : ((loose T v w).filter fun o => 1 ≤ ed x T y o).card ≤ 2 := by
      refine le_trans ?_ hu
      unfold ex; rw [Finset.card_filter]
      exact Finset.sum_le_sum fun o _ => by split_ifs <;> omega
    have sub1 : sat x T (loose T v w) m m' y ⊆ (loose T v w).filter fun o => 1 ≤ ed x T y o := fun o ho => by
      obtain ⟨a, -, b⟩ := mem_sat.1 ho; exact Finset.mem_filter.2 ⟨a, b⟩
    have eU := Finset.eq_of_subset_of_card_le sub1 (cU.trans h2)
    have subA : sat x T (loose T v w) l l' y ⊆ sat x T (loose T v w) m m' y := fun o ho => by
      obtain ⟨a, -, b⟩ := mem_sat.1 ho
      rw [eU]; exact Finset.mem_filter.2 ⟨a, b⟩
    have iA : sat x T (loose T v w) l l' y ∩ sat x T (loose T v w) m m' y = sat x T (loose T v w) l l' y :=
      Finset.inter_eq_left.2 subA
    have b2 := h.sat_two (Or.inl rfl)
    have a1 : (sat x T (loose T v w) l l' y).card ≤ 1 := by
      by_contra hh
      have hB : 1 ≤ (sat x T (loose T v w) l l' w).card := by
        have : (sat x T (loose T v w) l l' y).card ≤ 2 := h.sat_two (Or.inr rfl)
        omega
      have k := h.common_sat (by rw [iA]; omega) h2'
      have := le_min hB h2'
      omega
    obtain ⟨C, hC⟩ := Finset.card_pos.1 (show 0 < (sat x T (loose T v w) l l' y).card by omega)
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := Finset.one_lt_card.1 (show 1 < (sat x T (loose T v w) l l' w).card by omega)
    obtain ⟨lC, s1, y1⟩ := mem_sat.1 hC
    obtain ⟨-, s1', -⟩ := mem_sat.1 (subA hC)
    have notD : ∀ o ∈ sat x T (loose T v w) l l' w, o ≠ D ∧ o ≠ D' := fun o ho => by
      obtain ⟨a, -, b⟩ := mem_sat.1 ho
      have := h.rule0 a
      constructor
      · rintro rfl; omega
      · rintro rfl; omega
    obtain ⟨n, hn⟩ := h.num lC s1
    obtain ⟨p, hp⟩ := h.swap.num (comm lC) s1'
    have t1 := h.triple (Or.inl rfl) hP hQ hPQ
      (join P (mem_sat.1 hP).1 Q (mem_sat.1 hQ).1 hPQ (fun k => (notD P hP).1 k.1) fun k => (notD P hP).2 k.1)
      hC hP (join C lC P (mem_sat.1 hP).1 (Finset.disjoint_iff_ne.1 h.sat_disj _ hC _ hP)
        (fun k => (notD P hP).2 k.2) fun k => (notD P hP).1 k.2) lC s1 hn
    have u1 := half_max t1 0
    have s := (h.common_sum lC s1 s1' y1 hn hp).2
    have z := (h.swap.hgt_three (comm lC) s1' hp).sum
    by_cases k : hgt x w p 1 ≤ 1 / 3
    · exact ⟨1, by decide, C, lC, s1', p, hp, k⟩
    · exact ⟨2, by decide, C, lC, s1', p, hp, by linarith⟩

end Conf

end JoinedStars
