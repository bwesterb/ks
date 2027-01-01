import PentagonsFromDegrees.Count

/-! # The theorem of 052i

`pairs_of`, `pentAt_eq`: the pentagons through `x`; `identity`: (2); `bound`: (1) for each row; `table_bound`: the table; `some_vertex`, `some_edge`: the averages at the end of the result. -/

open Classical Finset
open Pentagons OddHoles

namespace PentagonsFromDegrees

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-! ### 1. The pentagons through a vertex -/

/-- The ordered pairs of adjacent vertices of the second sphere without a common parent. -/
noncomputable def Across (G : SimpleGraph V) (x : V) : Finset (V × V) := univ.filter fun q => (G.Adj q.1 q.2 ∧ Snd G x q.1 ∧ Snd G x q.2) ∧ ¬Same G x q.1 q.2

/-- In a pentagon through `x` exactly one edge lies in the second sphere. -/
theorem pairs_of (h4 : NoFourCycle G) {x : V} {P : Finset V} (hP : P ∈ pentagons G) (hx : x ∈ P) : ((Across G x).filter fun q => q.1 ∈ P ∧ q.2 ∈ P).card = 2 := by
  obtain ⟨a, b, c, d, h, rfl⟩ := pent_start (mem_pent.1 hP) hx
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := h.ne
  have xc : ¬G.Adj x c := h.rev.rot.chord h4
  have xb : ¬G.Adj x b := h.chord h4
  have sb : Snd G x b := ⟨n2.symm, xb, a, h.ab, h.bc⟩
  have sc : Snd G x c := ⟨n3.symm, xc, d, h.ea.symm, h.de.symm⟩
  have no : ¬Same G x b c := fun ⟨y, y1, y2, y3⟩ => n7 ((h4 x b n2 a y h.ab h.bc.symm y1 y2.symm).trans (h4 x c n3 y d y1 y3.symm h.ea.symm h.de))
  have no' : ¬Same G x c b := fun ⟨y, y1, y2, y3⟩ => no ⟨y, y1, y3, y2⟩
  have e : (Across G x).filter (fun q => q.1 ∈ ({x, a, b, c, d} : Finset V) ∧ q.2 ∈ ({x, a, b, c, d} : Finset V)) = {(b, c), (c, b)} := by
    ext ⟨u, v⟩
    rw [mem_filter, Across, mem_filter, show ((u, v) ∈ ({(b, c), (c, b)} : Finset (V × V)) ↔ (u = b ∧ v = c) ∨ (u = c ∧ v = b)) by simp]
    constructor
    · rintro ⟨⟨-, ⟨uv, su, sv⟩, -⟩, hu, hv⟩
      have key : ∀ w, Snd G x w → w ∈ ({x, a, b, c, d} : Finset V) → w = b ∨ w = c := fun w sw hw => by
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl
        exacts [absurd rfl sw.1, absurd h.ab sw.2.1, Or.inl rfl, Or.inr rfl, absurd h.ea.symm sw.2.1]
      rcases key u su hu with rfl | rfl <;> rcases key v sv hv with rfl | rfl
      exacts [absurd rfl uv.ne, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, absurd rfl uv.ne]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨mem_univ _, ⟨h.cd, sb, sc⟩, no⟩, by simp, by simp⟩
      · exact ⟨⟨mem_univ _, ⟨h.cd.symm, sc, sb⟩, no'⟩, by simp, by simp⟩
  rw [e, card_pair fun k => n8 (Prod.mk.inj k).1]

set_option maxHeartbeats 800000 in
/-- Each such pair lies in exactly one pentagon through `x`. -/
theorem pent_of (h4 : NoFourCycle G) {x : V} {q : V × V} (hq : q ∈ Across G x) : (((pentagons G).filter fun P => x ∈ P).filter fun P => q.1 ∈ P ∧ q.2 ∈ P).card = 1 := by
  obtain ⟨b, c⟩ := q
  obtain ⟨-, ⟨bc, ⟨b1, b2, a, b3, b4⟩, c1, c2, d, c3, c4⟩, no⟩ := mem_filter.1 hq
  simp only at bc b1 b2 b3 b4 c1 c2 c3 c4 no ⊢
  have ad : a ≠ d := by rintro rfl; exact no ⟨a, b3, b4, c4⟩
  have C : Cyc G x a b c d := by
    refine ⟨?_, b3, b4, bc, c4.symm, c3.symm⟩
    have n1 := b3.ne; have n2 := c3.ne; have n3 := b4.ne; have n4 := c4.ne; have n5 := bc.ne
    have n6 : a ≠ c := by rintro rfl; exact c2 b3
    have n7 : b ≠ d := by rintro rfl; exact b2 c3
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨n1, b1.symm, c1.symm, n2⟩, ⟨n3, n6, ad⟩, ⟨n5, n7⟩, n4.symm⟩
  rw [card_eq_one]
  refine ⟨{x, a, b, c, d}, ext fun P => ?_⟩
  rw [mem_filter, mem_filter, mem_singleton]
  constructor
  · rintro ⟨⟨hP, xP⟩, bP, cP⟩
    have two := pairs_of h4 hP xP
    obtain ⟨a', b', c', d', h, rfl⟩ := pent_start (mem_pent.1 hP) xP
    simp only [mem_insert, mem_singleton] at bP cP
    have nb : b = b' ∨ b = c' := by
      rcases bP with k | k | k | k | k
      exacts [absurd k b1, absurd h.ab (k ▸ b2), Or.inl k, Or.inr k, absurd h.ea.symm (k ▸ b2)]
    have nc : c = b' ∨ c = c' := by
      rcases cP with k | k | k | k | k
      exacts [absurd k c1, absurd h.ab (k ▸ c2), Or.inl k, Or.inr k, absurd h.ea.symm (k ▸ c2)]
    have n := h.ne
    rcases nb with rfl | rfl <;> rcases nc with rfl | rfl
    · exact absurd rfl bc.ne
    · rw [h4 x b n.2.1 a' a h.ab h.bc.symm b3 b4.symm, h4 x c n.2.2.1 d' d h.ea.symm h.de c3 c4.symm]
    · rw [h4 x c n.2.1 a' d h.ab h.bc.symm c3 c4.symm, h4 x b n.2.2.1 d' a h.ea.symm h.de b3 b4.symm]
      ext; simp only [mem_insert, mem_singleton]; tauto
    · exact absurd rfl bc.ne
  · rintro rfl
    exact ⟨⟨mem_pent.2 (pent_iff.2 ⟨x, a, b, c, d, C, rfl⟩), by simp⟩, by simp, by simp⟩

theorem across_card (h4 : NoFourCycle G) (x : V) : (Across G x).card = 2 * pentAt G x := by
  have a := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (pentagons G).filter fun P => x ∈ P) (t := Across G x) fun P q => q.1 ∈ P ∧ q.2 ∈ P
  rw [sum_congr rfl fun P hP => show #(bipartiteAbove (fun P q => q.1 ∈ P ∧ q.2 ∈ P) (Across G x) P) = 2 from pairs_of h4 (mem_filter.1 hP).1 (mem_filter.1 hP).2,
    sum_congr rfl fun q hq => show #(bipartiteBelow (fun P (q : V × V) => q.1 ∈ P ∧ q.2 ∈ P) ((pentagons G).filter fun P => x ∈ P) q) = 1 from pent_of h4 hq] at a
  simp only [sum_const, smul_eq_mul, mul_one] at a
  unfold pentAt; omega

/-- **The formula for `C(x)`** (section 1), with `∑` over the neighbours and the remote vertices of `x`. -/
theorem pentAt_eq (h4 : NoFourCycle G) (x : V) : (pentAt G x : ℤ) = G.edgeFinset.card - ∑ y, I (G.Adj x y) * ((G.degree y : ℤ) + rr G y) + 3 * rr G x -
    ∑ z, I (Far G x z) * (G.degree z : ℤ) + (G.edgeFinset.filter fun e => ∀ u ∈ e, Far G x u).card := by
  have c : ((Across G x).card : ℤ) = ∑ b, ∑ c, I (G.Adj b c ∧ Snd G x b ∧ Snd G x c) - ∑ b, ∑ c, I ((G.Adj b c ∧ Snd G x b ∧ Snd G x c) ∧ Same G x b c) := by
    rw [← sum_sub_distrib, Across, card_filter, Fintype.sum_prod_type]
    push_cast
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    unfold I
    by_cases p : G.Adj b c ∧ Snd G x b ∧ Snd G x c <;> by_cases q : Same G x b c <;> simp [p, q]
  rw [across_card h4, inner_eq h4, same_eq h4] at c
  push_cast at c
  have s : ∑ y, I (G.Adj x y) * ((G.degree y : ℤ) + rr G y) = ∑ y, I (G.Adj x y) * (G.degree y : ℤ) + ∑ y, I (G.Adj x y) * (rr G y : ℤ) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun y _ => by ring
  rw [s]; linarith

theorem pentAt_sum (G : SimpleGraph V) : ∑ x, pentAt G x = 5 * (pentagons G).card := by
  unfold pentAt
  simp only [card_filter]
  rw [sum_comm, sum_congr rfl fun P hP => show (∑ x, if x ∈ P then 1 else 0) = 5 from ?_, sum_const, smul_eq_mul, mul_comm]
  rw [← card_filter, filter_mem_eq_inter, univ_inter]
  obtain ⟨a, b, c, d, e, h, rfl⟩ := pent_iff.1 (mem_pent.1 hP)
  have := List.toFinset_card_of_nodup h.nd
  simpa using this

/-- **The identity (2).** -/
theorem identity (h4 : NoFourCycle G) : Identity G := by
  unfold Identity remote
  have s := pentAt_sum G
  have s' : (5 * (pentagons G).card : ℤ) = ∑ x, (pentAt G x : ℤ) := by exact_mod_cast s.symm
  rw [s', sum_congr rfl fun x _ => pentAt_eq h4 x]
  simp only [sum_add_distrib, sum_sub_distrib]
  -- the two double sums, by the symmetry of adjacency and of distance
  have sw : ∀ f : V → ℤ, ∑ x, ∑ y, I (G.Adj x y) * f y = ∑ y, (G.degree y : ℤ) * f y := fun f => by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_mul, ← deg_I y]
    congr 1
    exact sum_congr rfl fun x _ => by rw [SimpleGraph.adj_comm]
  have fs : ∀ x z, Far G x z ↔ Far G z x := fun x z =>
    ⟨fun ⟨a, b, c⟩ => ⟨a.symm, fun k => b k.symm, fun ⟨y, y1, y2⟩ => c ⟨y, y2.symm, y1.symm⟩⟩, fun ⟨a, b, c⟩ => ⟨a.symm, fun k => b k.symm, fun ⟨y, y1, y2⟩ => c ⟨y, y2.symm, y1.symm⟩⟩⟩
  have sf : ∑ x, ∑ z, I (Far G x z) * (G.degree z : ℤ) = ∑ z, (G.degree z : ℤ) * (Fintype.card V - 1 - ∑ y, I (G.Adj z y) * G.degree y + 2 * rr G z) := by
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← sum_mul, ← far_card h4 z, mul_comm]
    congr 1
    exact sum_congr rfl fun x _ => by rw [fs]
  have e1 : ∑ x, ∑ y, I (G.Adj x y) * ((G.degree y : ℤ) + rr G y) = ∑ y, (G.degree y : ℤ) * ((G.degree y : ℤ) + rr G y) := sw _
  have sd : ∑ x, (G.degree x : ℤ) = 2 * G.edgeFinset.card := sum_deg
  have e2 : ∑ z, (G.degree z : ℤ) * (Fintype.card V - 1 - ∑ y, I (G.Adj z y) * G.degree y + 2 * rr G z) =
      (Fintype.card V - 1) * (2 * G.edgeFinset.card) - ∑ z, (G.degree z : ℤ) * ∑ y ∈ G.neighborFinset z, (G.degree y : ℤ) + 2 * ∑ z, (G.degree z : ℤ) * rr G z := by
    rw [← sd, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun z _ => by rw [nb_sum]; ring
  have e3 : ∑ y, (G.degree y : ℤ) * ((G.degree y : ℤ) + rr G y) = ∑ y, (G.degree y : ℤ) ^ 2 + ∑ y, (G.degree y : ℤ) * rr G y := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun y _ => by ring
  have e4 : ∑ x, 3 * (G.degree x : ℤ) * rr G x = 3 * ∑ y, (G.degree y : ℤ) * rr G y := by rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
  rw [sf, e1, e2, e3, e4, ← mul_sum]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  push_cast
  ring

/-! ### 2. The charges -/

/-- The charges of degree 2, 3, 4, 5 in the four rows. -/
def small : ℤ × ℤ × ℤ → ℕ → ℤ
  | (156, _, _), 2 => -29 | (156, _, _), 3 => 0 | (156, _, _), 4 => 15
  | (165, _, _), 2 => -32 | (165, _, _), 3 => -1 | (165, _, _), 4 => 15
  | (225, _, _), 2 => -50 | (225, _, _), 3 => -9 | (225, _, _), 4 => 12
  | (252, _, _), 2 => -59 | (252, _, _), 3 => -13 | (252, _, _), 4 => 11
  | _, _ => 25

/-- **The charge**: for `d ≥ 6` the least of `2jd - f(j)`, `j = 2, 3, 4, 5`. -/
def charge (q : ℤ × ℤ × ℤ) (d : ℕ) : ℤ :=
  if d ≤ 5 then small q d else min (min (4 * d - small q 2) (6 * d - small q 3)) (min (8 * d - small q 4) (10 * d - small q 5))

theorem small_pair : ∀ q ∈ rows, ∀ d ∈ ([2, 3, 4, 5] : List ℕ), ∀ e ∈ ([2, 3, 4, 5] : List ℕ), small q d + small q e ≤ 2 * (d : ℤ) * e := by decide +kernel
theorem small_one : ∀ q ∈ rows, ∀ d ∈ ([2, 3, 4, 5] : List ℕ), ∀ r ∈ ([1, 2] : List ℕ), 2 * r ≤ d →
    -q.1 + q.2.1 * (d : ℤ) - q.2.2 * (r : ℤ) ≤ (d : ℤ) * small q d - (d : ℤ) ^ 2 - 3 * (d : ℤ) * (r : ℤ) + 3 * (r : ℤ) := by decide +kernel

/-- **(3), first part.** -/
theorem charge_pair {q : ℤ × ℤ × ℤ} (hq : q ∈ rows) {d e : ℕ} (hd : 2 ≤ d) (he : 2 ≤ e) : charge q d + charge q e ≤ 2 * (d : ℤ) * e := by
  have mem : ∀ {d : ℕ}, 2 ≤ d → d ≤ 5 → d ∈ [2, 3, 4, 5] := fun {d} a b => by interval_cases d <;> simp
  have five : small q 5 = 25 := by
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> rfl
  have mix : ∀ {d e : ℕ}, 6 ≤ d → 2 ≤ e → e ≤ 5 → charge q d + charge q e ≤ 2 * (d : ℤ) * e := fun {d e} a b c => by
    rw [charge, charge, if_neg (by omega), if_pos c]
    interval_cases e <;> push_cast
    · linarith [min_le_left (min (4 * (d : ℤ) - small q 2) (6 * d - small q 3)) (min (8 * d - small q 4) (10 * d - small q 5)), min_le_left (4 * (d : ℤ) - small q 2) (6 * d - small q 3)]
    · linarith [min_le_left (min (4 * (d : ℤ) - small q 2) (6 * d - small q 3)) (min (8 * d - small q 4) (10 * d - small q 5)), min_le_right (4 * (d : ℤ) - small q 2) (6 * d - small q 3)]
    · linarith [min_le_right (min (4 * (d : ℤ) - small q 2) (6 * d - small q 3)) (min (8 * d - small q 4) (10 * d - small q 5)), min_le_left (8 * (d : ℤ) - small q 4) (10 * d - small q 5)]
    · linarith [min_le_right (min (4 * (d : ℤ) - small q 2) (6 * d - small q 3)) (min (8 * d - small q 4) (10 * d - small q 5)), min_le_right (8 * (d : ℤ) - small q 4) (10 * d - small q 5)]
  by_cases h1 : d ≤ 5 <;> by_cases h2 : e ≤ 5
  · rw [charge, charge, if_pos h1, if_pos h2]; exact small_pair q hq d (mem hd h1) e (mem he h2)
  · have := mix (d := e) (e := d) (by omega) hd h1; linarith
  · exact mix (by omega) he h2
  · have up : ∀ {d : ℕ}, 6 ≤ d → charge q d ≤ 10 * d - 25 := fun {d} a => by
      rw [charge, if_neg (by omega), ← five]; exact (min_le_right _ _).trans (min_le_right _ _)
    have a := up (d := d) (by omega)
    have b := up (d := e) (by omega)
    have d6 : (6 : ℤ) ≤ d := by exact_mod_cast (by omega : 6 ≤ d)
    have e6 : (6 : ℤ) ≤ e := by exact_mod_cast (by omega : 6 ≤ e)
    have c : (0 : ℤ) ≤ ((d : ℤ) - 5) * (e - 5) := mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- **(3), second part.** -/
theorem charge_one {q : ℤ × ℤ × ℤ} (hq : q ∈ rows) {d r : ℕ} (hr : 1 ≤ r) (hd : 2 * r ≤ d) :
    -q.1 + q.2.1 * d - q.2.2 * r ≤ d * charge q d - (d : ℤ) ^ 2 - 3 * d * r + 3 * r := by
  by_cases h : d ≤ 5
  · rw [charge, if_pos h]
    have r2 : r ≤ 2 := by omega
    exact small_one q hq d (by interval_cases d <;> first | omega | simp) r (by interval_cases r <;> simp) hd
  · have d6 : (6 : ℤ) ≤ d := by exact_mod_cast (by omega : 6 ≤ d)
    have r2 : 2 * (r : ℤ) ≤ d := by exact_mod_cast hd
    have d7 : d = 6 ∨ (7 : ℤ) ≤ d := by rcases Nat.lt_or_ge d 7 with k | k; exacts [Or.inl (by omega), Or.inr (by exact_mod_cast k)]
    rw [charge, if_neg h]
    have four : ∀ {m : ℤ}, (∀ k ∈ [4 * (d : ℤ) - small q 2, 6 * d - small q 3, 8 * d - small q 4, 10 * d - small q 5],
        -q.1 + q.2.1 * d - q.2.2 * r ≤ d * k - (d : ℤ) ^ 2 - 3 * d * r + 3 * r) →
        -q.1 + q.2.1 * d - q.2.2 * r ≤ d * min (min (4 * (d : ℤ) - small q 2) (6 * d - small q 3)) (min (8 * d - small q 4) (10 * d - small q 5)) - (d : ℤ) ^ 2 - 3 * d * r + 3 * r := by
      intro _ k
      rcases min_choice (min (4 * (d : ℤ) - small q 2) (6 * d - small q 3)) (min (8 * d - small q 4) (10 * d - small q 5)) with e | e <;> rw [e]
      · rcases min_choice (4 * (d : ℤ) - small q 2) (6 * d - small q 3) with e | e <;> rw [e] <;> exact k _ (by simp)
      · rcases min_choice (8 * (d : ℤ) - small q 4) (10 * d - small q 5) with e | e <;> rw [e] <;> exact k _ (by simp)
    refine four (m := 0) fun k hk => ?_
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hq hk
    rcases hq with rfl | rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl <;> simp only [small] <;> rcases d7 with e | e <;>
      first
        | (subst e; push_cast at *; nlinarith)
        | nlinarith [mul_nonneg (sub_nonneg.2 r2) (by linarith : (0 : ℤ) ≤ d - 6), mul_nonneg (sub_nonneg.2 e) (by linarith : (0 : ℤ) ≤ d - 6)]

/-- **The inequality (1)**: a graph without a four-cycle with every vertex in a triangle. -/
theorem bound (h4 : NoFourCycle G) (cov : ∀ x, 1 ≤ rr G x) {q : ℤ × ℤ × ℤ} (hq : q ∈ rows) : Bound G q := by
  have id := identity h4
  unfold Identity at id
  unfold Bound
  have dr : ∀ x, 2 * rr G x ≤ G.degree x := fun x => by have := degree_eq h4 x; omega
  have d2 : ∀ x, 2 ≤ G.degree x := fun x => by have := dr x; have := cov x; omega
  -- the edges
  have ed : ∑ x, (G.degree x : ℤ) * charge q (G.degree x) ≤ ∑ x, (G.degree x : ℤ) * ∑ y ∈ G.neighborFinset x, (G.degree y : ℤ) := by
    have a : ∑ x, ∑ y, I (G.Adj x y) * charge q (G.degree x) = ∑ x, (G.degree x : ℤ) * charge q (G.degree x) := sum_congr rfl fun x _ => by rw [← sum_mul, deg_I]
    have b : ∑ x, ∑ y, I (G.Adj x y) * charge q (G.degree y) = ∑ x, (G.degree x : ℤ) * charge q (G.degree x) := by
      rw [sum_comm, ← a]; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [SimpleGraph.adj_comm]
    have c : ∑ x, ∑ y, I (G.Adj x y) * (charge q (G.degree x) + charge q (G.degree y)) ≤ ∑ x, ∑ y, I (G.Adj x y) * (2 * (G.degree x : ℤ) * G.degree y) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (charge_pair hq (d2 x) (d2 y)) (by unfold I; split_ifs <;> norm_num)
    have d : ∑ x, ∑ y, I (G.Adj x y) * (2 * (G.degree x : ℤ) * G.degree y) = 2 * ∑ x, (G.degree x : ℤ) * ∑ y ∈ G.neighborFinset x, (G.degree y : ℤ) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [nb_sum, mul_sum, mul_sum]
      exact sum_congr rfl fun y _ => by ring
    simp only [mul_add, sum_add_distrib] at c
    rw [a, b, d] at c
    linarith
  have ve : ∑ x, (-q.1 + q.2.1 * (G.degree x : ℤ) - q.2.2 * rr G x) ≤ ∑ x, ((G.degree x : ℤ) * charge q (G.degree x) - ((G.degree x : ℤ) ^ 2 + 3 * G.degree x * rr G x - 3 * rr G x)) :=
    sum_le_sum fun x _ => by have := charge_one hq (cov x) (dr x); linarith
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_deg, sum_rr] at ve
  simp only [sum_const, card_univ, nsmul_eq_mul] at ve
  nlinarith

/-- **The table.** -/
theorem table_bound (h4 : NoFourCycle G) (cov : ∀ x, 1 ≤ rr G x) : ∀ w ∈ table, Fintype.card V = w.1 → (triangles G).card = w.2.1 → G.edgeFinset.card = w.2.2.1 →
    w.2.2.2 ≤ (pentagons G).card := by
  have key : ∀ w ∈ table, ∃ q ∈ rows, 5 * ((w.2.2.2 : ℤ) - 1) < (2 * q.2.1 + 2 - w.1) * w.2.2.1 - q.1 * w.1 - 3 * q.2.2 * w.2.1 := by decide +kernel
  intro w hw n t m
  obtain ⟨q, hq, k⟩ := key w hw
  have b := bound h4 cov hq
  unfold Bound at b
  rw [n, t, m] at b
  have r : (0 : ℤ) ≤ remote G := Nat.cast_nonneg _
  have : 5 * ((w.2.2.2 : ℤ) - 1) < 5 * (pentagons G).card := by linarith
  omega

/-- Some vertex lies in at least the average number of pentagons. -/
theorem some_vertex (G : SimpleGraph V) {k : ℕ} (h : Fintype.card V * k < 5 * (pentagons G).card) : ∃ x, k < pentAt G x := by
  by_contra n
  push Not at n
  have := sum_le_card_nsmul (univ : Finset V) (pentAt G) k fun x _ => n x
  rw [pentAt_sum, card_univ, smul_eq_mul] at this
  omega

end PentagonsFromDegrees
