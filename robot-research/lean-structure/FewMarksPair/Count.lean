import FewMarksPair.Statement

/-! # Counting neighbours (math-model 107u, section 1 and the mark formula) -/

open Classical Finset
open TwoThreefold (bases mul mem_bases)
open CommonMate (Extra)
open LooseFull (kk Loose Full)

namespace FewMarksPair

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- Indicator. -/
noncomputable abbrev I (P : Prop) : ℤ := if P then 1 else 0

theorem base_of {x y z : V} (a : G.Adj x y) (b : G.Adj x z) (c : G.Adj y z) : ({x, y, z} : Finset V) ∈ bases G := by
  refine mem_bases.2 ⟨fun u hu v hv n => ?_, card_eq_three.2 ⟨x, y, z, a.ne, b.ne, c.ne, rfl⟩⟩
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> first | exact absurd rfl n | assumption | exact a.symm | exact b.symm | exact c.symm

variable (F : Family G)
include F

theorem Family.close {t : Finset V} (ht : t ∈ bases G) {a b v : V} (ha : a ∈ t) (hb : b ∈ t) (n : a ≠ b) (va : G.Adj v a) (vb : G.Adj v b) : v ∈ t := by
  obtain ⟨c1, c2⟩ := mem_bases.1 ht
  have : 0 < #((t.erase a).erase b) := by rw [card_erase_of_mem (mem_erase.2 ⟨n.symm, hb⟩), card_erase_of_mem ha]; omega
  obtain ⟨c, hc⟩ := card_pos.1 this
  simp only [mem_erase] at hc
  rw [F.unique a b v c n va.symm vb.symm (c1 a ha c hc.2.2 (Ne.symm hc.2.1)) (c1 b hb c hc.2.2 (Ne.symm hc.1))]; exact hc.2.2

omit F in
theorem al_in {t : Finset V} (ht : t ∈ bases G) {x : V} (hx : x ∈ t) : #{w ∈ t | G.Adj x w} = 2 := by
  obtain ⟨c1, c2⟩ := mem_bases.1 ht
  have : ({w ∈ t | G.Adj x w} : Finset V) = t.erase x := by
    ext w; simp only [mem_filter, mem_erase]; exact ⟨fun h => ⟨h.2.ne', h.1⟩, fun h => ⟨h.2, c1 x hx w h.2 (Ne.symm h.1)⟩⟩
  rw [this, card_erase_of_mem hx]; omega

theorem Family.al_out {t : Finset V} (ht : t ∈ bases G) {x : V} (hx : x ∉ t) : #{w ∈ t | G.Adj x w} = if ∃ h ∈ t, G.Adj x h then 1 else 0 := by
  have le : #{w ∈ t | G.Adj x w} ≤ 1 := card_le_one.2 fun a ha b hb => by
    simp only [mem_filter] at ha hb
    by_contra n; exact hx (F.close ht ha.1 hb.1 n ha.2 hb.2)
  split_ifs with h
  · obtain ⟨w, h1, h2⟩ := h
    have : 0 < #{w ∈ t | G.Adj x w} := card_pos.2 ⟨w, mem_filter.2 ⟨h1, h2⟩⟩
    omega
  · rw [card_eq_zero, filter_eq_empty_iff]; exact fun w hw k => h ⟨w, hw, k⟩

omit F in
theorem kk_eq (x : V) : kk G x = ∑ t ∈ bases G, if x ∉ t ∧ ∃ h ∈ t, G.Adj x h then 1 else 0 := by unfold kk; rw [card_filter]

/-- The multiplicities of the neighbours of `x` add up to `2 r(x) + k(x)`. -/
theorem Family.nbr_sum (x : V) : ∑ w, (if G.Adj x w then mul G w else 0) = 2 * mul G x + kk G x := by
  have a := LooseFull.sum_mul (G := G) fun w => if G.Adj x w then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at a
  rw [a, kk_eq, LooseFull.mul_eq, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  rw [← card_filter]
  by_cases hx : x ∈ t
  · rw [al_in ht hx]; simp [hx]
  · rw [F.al_out ht hx]; simp [hx]

/-- **The mark formula.** -/
theorem Family.marks_add {x y : V} (n : x ≠ y) (na : ¬G.Adj x y) : marks G x y + ∑ w, (if G.Adj x w ∧ G.Adj y w then mul G w else 0) = kk G x + kk G y := by
  have a := LooseFull.sum_mul (G := G) fun w => if G.Adj x w ∧ G.Adj y w then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at a
  rw [a, kk_eq, kk_eq, marks, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  rw [← card_filter]
  have c1 := (mem_bases.1 ht).1
  by_cases hx : x ∈ t
  · have hy : y ∉ t := fun hy => na (c1 x hx y hy n)
    have : ({w ∈ t | G.Adj x w ∧ G.Adj y w} : Finset V) = {w ∈ t | G.Adj y w} := filter_congr fun w hw =>
      ⟨fun h => h.2, fun h => ⟨c1 x hx w hw fun e => na (e ▸ h).symm, h⟩⟩
    rw [this, F.al_out ht hy]; simp [hx, hy]
  by_cases hy : y ∈ t
  · have : ({w ∈ t | G.Adj x w ∧ G.Adj y w} : Finset V) = {w ∈ t | G.Adj x w} := filter_congr fun w hw =>
      ⟨fun h => h.1, fun h => ⟨h, c1 y hy w hw fun e => na (e ▸ h)⟩⟩
    rw [this, F.al_out ht hx]; simp [hx, hy]
  · have e := card_union_add_card_inter ({w ∈ t | G.Adj x w} : Finset V) {w ∈ t | G.Adj y w}
    rw [← filter_or, ← filter_and, F.al_out ht hx, F.al_out ht hy] at e
    simpa [hx, hy] using e

/-- With a common perpendicular `w`. -/
theorem Family.marks_common {x y w : V} (n : x ≠ y) (na : ¬G.Adj x y) (a : G.Adj x w) (b : G.Adj y w) : marks G x y + mul G w = kk G x + kk G y := by
  rw [← F.marks_add n na]; congr 1
  rw [sum_eq_single w (fun v _ hv => by rw [ite_eq_right]; exact fun h => hv (F.unique x y v w n h.1 h.2 a b)) (fun h => absurd (mem_univ w) h), ite_eq_left ⟨a, b⟩]

theorem Family.marks_free {x y : V} (n : x ≠ y) (na : ¬G.Adj x y) (h : ∀ w, G.Adj x w → ¬G.Adj y w) : marks G x y = kk G x + kk G y := by
  rw [← F.marks_add n na, sum_eq_zero fun w _ => by rw [ite_eq_right]; exact fun k => h w k.1 k.2, add_zero]

theorem Family.ords_le (x : V) : ords G x ≤ kk G x := by
  have a := LooseFull.sum_mul (G := G) fun w => if mul G w = 2 ∧ G.Adj x w then 1 else 0
  -- two occurrences for each ordinary neighbour, at most one of them in a base with `x`
  have b : ords G x ≤ ∑ w with mul G w = 2 ∧ G.Adj x w, #{t ∈ bases G | x ∉ t ∧ w ∈ t} := by
    unfold ords; rw [card_eq_sum_ones]
    refine sum_le_sum fun w hw => ?_
    obtain ⟨h1, h2⟩ := (mem_filter.1 hw).2
    rw [LooseFull.mul_eq] at h1
    by_contra k
    have k0 : #{t ∈ bases G | x ∉ t ∧ w ∈ t} = 0 := by omega
    rw [card_eq_zero, filter_eq_empty_iff] at k0
    obtain ⟨s, t, st, e⟩ := card_eq_two.1 h1
    have hs := mem_filter.1 (e ▸ mem_insert_self s {t} : s ∈ ({t ∈ bases G | w ∈ t} : Finset _))
    have ht := mem_filter.1 (e ▸ mem_insert_of_mem (mem_singleton_self t) : t ∈ ({t ∈ bases G | w ∈ t} : Finset _))
    have xs : x ∈ s := by by_contra q; exact k0 hs.1 ⟨q, hs.2⟩
    have xt : x ∈ t := by by_contra q; exact k0 ht.1 ⟨q, ht.2⟩
    refine st ?_
    have sub : ∀ s ∈ bases G, ∀ t ∈ bases G, x ∈ s → w ∈ s → x ∈ t → w ∈ t → s ⊆ t := fun s hs t ht xs ws xt wt u hu => by
      by_cases e1 : u = x
      · exact e1 ▸ xt
      by_cases e2 : u = w
      · exact e2 ▸ wt
      exact F.close ht xt wt h2.ne ((mem_bases.1 hs).1 u hu x xs e1) ((mem_bases.1 hs).1 u hu w ws e2)
    exact Subset.antisymm (sub s hs.1 t ht.1 xs hs.2 xt ht.2) (sub t ht.1 s hs.1 xt ht.2 xs hs.2)
  refine b.trans ?_
  simp only [card_filter]
  rw [sum_comm, kk_eq]
  refine sum_le_sum fun t ht => ?_
  by_cases hx : x ∈ t
  · simp [hx]
  · have := F.al_out ht hx
    simp only [hx, not_false_eq_true, true_and]
    rw [← this, ← card_filter]
    refine card_le_card fun w hw => ?_
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    exact ⟨hw.2, hw.1.2⟩

/-! ### The sums -/

theorem Family.order_eq : #{v : V | mul G v = 2} + Fintype.card V = 39 := by
  have a := LooseFull.sum_mul (G := G) fun _ => 1
  simp only [mul_one, sum_const, smul_eq_mul] at a
  rw [sum_congr rfl fun t ht => (mem_bases.1 ht).2, sum_const, F.thirteen] at a
  rw [← card_univ, card_eq_sum_ones univ, card_filter, ← sum_add_distrib, show 39 = 13 • 3 from rfl, ← a]
  exact sum_congr rfl fun v _ => by rcases F.once_or_twice v with h | h <;> simp [h]

omit F in
theorem ords_eq (v : V) : (ords G v : ℤ) = ∑ w, I (mul G w = 2) * I (G.Adj v w) := by
  unfold ords; rw [card_filter]; push_cast; exact sum_congr rfl fun w _ => by by_cases a : mul G w = 2 <;> by_cases b : G.Adj v w <;> simp [I, a, b]

theorem Family.sum_one : ∑ v, (mul G v : ℤ) * ords G v = 4 * #{v : V | mul G v = 2} + kSum G := by
  simp only [ords_eq, mul_sum]
  rw [sum_comm, kSum, card_filter, sum_filter]; push_cast; rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have := F.nbr_sum x
  by_cases h : mul G x = 2
  · rw [h] at this
    have q : (∑ w, ((if G.Adj x w then mul G w else 0 : ℕ) : ℤ)) = 2 * 2 + kk G x := by exact_mod_cast this
    simp only [h, I, if_true, one_mul, mul_one]
    rw [show (4 : ℤ) = 2 * 2 from rfl, ← q]
    exact sum_congr rfl fun w _ => by rw [G.adj_comm w x]; split_ifs <;> simp
  · simp [h, I]

omit F in
/-- Ordered pairs of different members. -/
theorem off_diag (s : Finset V) : ∑ x, ∑ y, I (x ∈ s ∧ y ∈ s ∧ x ≠ y) = (#s : ℤ) * #s - #s := by
  have h := s.offDiag_card
  have le : #s ≤ #s * #s := Nat.le_mul_self _
  have : (#s.offDiag : ℤ) = (#s : ℤ) * #s - #s := by rw [h]; push_cast [le]; ring
  rw [← this, ← sum_product', univ_product_univ]
  refine (sum_congr rfl fun z _ => ?_).trans ((sum_boole (fun z => z ∈ s.offDiag) univ).trans ?_)
  · simp only [I, mem_offDiag]; congr
  · congr 2; ext z; simp

theorem Family.sum_two : ∑ v with mul G v = 2, (ords G v : ℤ) = 2 * (2 * #{v : V | mul G v = 2} - 13 + fulls G + looses G) + 2 * extras G := by
  have e1 : (2 * extras G : ℤ) = ∑ x, ∑ y, I ((extraGraph G).Adj x y) := (edges_sum (extraGraph G)).symm
  have e2 : ∀ x y, I (mul G x = 2) * (I (mul G y = 2) * I (G.Adj x y)) = ∑ t ∈ bases G, I (x ∈ ({v ∈ t | mul G v = 2} : Finset V) ∧ y ∈ ({v ∈ t | mul G v = 2} : Finset V) ∧ x ≠ y) + I ((extraGraph G).Adj x y) := fun x y => by
    by_cases h1 : mul G x = 2
    swap; · simp [I, h1, extraGraph]
    by_cases h2 : mul G y = 2
    swap; · simp [I, h2, extraGraph]
    by_cases h3 : G.Adj x y
    swap
    · rw [sum_eq_zero fun t ht => by simp only [I, mem_filter]; rw [ite_eq_right]; exact fun k => h3 ((mem_bases.1 ht).1 x k.1.1 y k.2.1.1 k.2.2)]
      simp [I, h3, extraGraph, Extra]
    by_cases h4 : CommonMate.Extra G x y
    · rw [sum_eq_zero fun t ht => by simp only [I, mem_filter]; rw [ite_eq_right]; exact fun k => h4.2 ⟨t, ht, k.1.1, k.2.1.1⟩]
      simp [I, h1, h2, h3, extraGraph, h4]
    · have : ∃ t ∈ bases G, x ∈ t ∧ y ∈ t := by by_contra k; exact h4 ⟨h3, k⟩
      obtain ⟨t, ht, xt, yt⟩ := this
      rw [sum_eq_single t (fun s hs st => by
        simp only [I, mem_filter]; rw [ite_eq_right]; intro k; refine st ?_
        have sub : ∀ s ∈ bases G, ∀ t ∈ bases G, x ∈ s → y ∈ s → x ∈ t → y ∈ t → s ⊆ t := fun s hs t ht xs ws xt wt u hu => by
          by_cases e1 : u = x
          · exact e1 ▸ xt
          by_cases e2 : u = y
          · exact e2 ▸ wt
          exact F.close ht xt wt h3.ne ((mem_bases.1 hs).1 u hu x xs e1) ((mem_bases.1 hs).1 u hu y ws e2)
        exact Subset.antisymm (sub s hs t ht k.1.1 k.2.1.1 xt yt) (sub t ht s hs xt yt k.1.1 k.2.1.1)) (fun h => absurd ht h)]
      simp [I, h1, h2, h3, extraGraph, h4, xt, yt, h3.ne]
  have e3 : ∑ v with mul G v = 2, (ords G v : ℤ) = ∑ x, ∑ y, I (mul G x = 2) * (I (mul G y = 2) * I (G.Adj x y)) := by
    rw [sum_filter]; refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum, ← ords_eq]; by_cases h : mul G x = 2 <;> simp [I, h]
  rw [e3]; simp only [e2, sum_add_distrib]; rw [← e1]; congr 1
  have e4 : ∑ x, ∑ y, ∑ t ∈ bases G, I (x ∈ ({v ∈ t | mul G v = 2} : Finset V) ∧ y ∈ ({v ∈ t | mul G v = 2} : Finset V) ∧ x ≠ y) =
      ∑ t ∈ bases G, ∑ x, ∑ y, I (x ∈ ({v ∈ t | mul G v = 2} : Finset V) ∧ y ∈ ({v ∈ t | mul G v = 2} : Finset V) ∧ x ≠ y) := by
    rw [sum_comm]; simp only [sum_comm (s := univ) (t := bases G)]; exact sum_congr rfl fun t _ => sum_comm
  rw [e4]; simp only [off_diag]
  have e5 : ∀ t ∈ bases G, (#{v ∈ t | mul G v = 2} : ℤ) * #{v ∈ t | mul G v = 2} - #{v ∈ t | mul G v = 2} = 2 * #{v ∈ t | mul G v = 2} - 2 + 2 * I (Full G t) + 2 * I (Loose G t) := fun t ht => by
    have c := (mem_bases.1 ht).2
    have le : #{v ∈ t | mul G v = 2} ≤ 3 := c ▸ card_filter_le _ _
    have a : Full G t ↔ #{v ∈ t | mul G v = 2} = 3 := by rw [← c, card_filter_eq_iff]; rfl
    have b : Loose G t ↔ #{v ∈ t | mul G v = 2} = 0 := by
      rw [card_filter_eq_zero_iff]; exact forall₂_congr fun v _ => by rcases F.once_or_twice v with h | h <;> simp [h]
    simp only [I, a, b]
    generalize #{v ∈ t | mul G v = 2} = d at le ⊢
    interval_cases d <;> norm_num
  rw [sum_congr rfl e5]
  have e6 : ∑ t ∈ bases G, (#{v ∈ t | mul G v = 2} : ℤ) = 2 * #{v : V | mul G v = 2} := by
    have a := LooseFull.sum_mul (G := G) fun v => if mul G v = 2 then 1 else 0
    simp only [← card_filter] at a
    have b : ∑ v, (mul G v * if mul G v = 2 then 1 else 0) = 2 * #{v : V | mul G v = 2} := by
      rw [card_filter, mul_sum]; exact sum_congr rfl fun v _ => by split_ifs with h <;> simp [h]
    rw [b] at a; exact_mod_cast a.symm
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, e6, sum_const, F.thirteen, I, sum_boole]
  unfold fulls looses; simp; ring

theorem Family.sum_three : ∑ v, ((ords G v : ℤ) * ords G v - ords G v) = (#{v : V | mul G v = 2} : ℤ) * #{v : V | mul G v = 2} - #{v : V | mul G v = 2} - 2 * #(freeGraph G).edgeFinset - 2 * extras G := by
  have e : ∀ v, (ords G v : ℤ) * ords G v - ords G v = ∑ x, ∑ y, I (x ∈ ({w | mul G w = 2 ∧ G.Adj v w} : Finset V) ∧ y ∈ ({w | mul G w = 2 ∧ G.Adj v w} : Finset V) ∧ x ≠ y) := fun v => (off_diag _).symm
  rw [← off_diag, extras, ← edges_sum, ← edges_sum]
  simp only [e]
  have sw : ∀ f : V → V → V → ℤ, ∑ v, ∑ x, ∑ y, f v x y = ∑ x, ∑ y, ∑ v, f v x y := fun f => by rw [sum_comm]; exact sum_congr rfl fun x _ => sum_comm
  rw [sw, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases h1 : mul G x = 2
  swap; · simp [I, h1, extraGraph, freeGraph, Compatible]
  by_cases h2 : mul G y = 2
  swap; · simp [I, h2, extraGraph, freeGraph, Compatible]
  by_cases n : x = y
  · simp [I, n]
  by_cases k : ∃ z, G.Adj x z ∧ G.Adj y z
  · obtain ⟨z, a, b⟩ := k
    have nf : ¬(freeGraph G).Adj x y := fun h => h.2 z a b
    have ne : ¬(extraGraph G).Adj x y := fun h => h.1.2 ⟨_, base_of h.1.1 a b, by simp, by simp⟩
    rw [sum_eq_single z (fun w _ wz => by simp only [I, mem_filter]; rw [ite_eq_right]; exact fun q => wz (F.unique x y w z n q.1.2.2.symm q.2.1.2.2.symm a b)) (fun h => absurd (mem_univ z) h)]
    simp [I, h1, h2, n, nf, ne, a.symm, b.symm]
  · push Not at k
    rw [sum_eq_zero fun w _ => by simp only [I, mem_filter]; rw [ite_eq_right]; exact fun q => k w q.1.2.2.symm q.2.1.2.2.symm]
    by_cases a : G.Adj x y
    · have e : (extraGraph G).Adj x y := by
        refine ⟨⟨a, fun ⟨t, ht, xt, yt⟩ => ?_⟩, h1, h2⟩
        obtain ⟨c1, c2⟩ := mem_bases.1 ht
        have : 0 < #((t.erase x).erase y) := by rw [card_erase_of_mem (mem_erase.2 ⟨a.ne', yt⟩), card_erase_of_mem xt]; omega
        obtain ⟨c, hc⟩ := card_pos.1 this
        simp only [mem_erase] at hc
        exact k c (c1 x xt c hc.2.2 (Ne.symm hc.2.1)) (c1 y yt c hc.2.2 (Ne.symm hc.1))
      have nf : ¬(freeGraph G).Adj x y := fun h => h.1.2.2.2 a
      simp [I, h1, h2, n, nf, e]
    · have ne : ¬(extraGraph G).Adj x y := fun h => a h.1.1
      have f : (freeGraph G).Adj x y := ⟨⟨n, h1, h2, a⟩, k⟩
      simp [I, h1, h2, n, f, ne]

omit F in
theorem two_cost (v : V) : 2 * cost G v = if mul G v = 2 then (ords G v * ords G v - ords G v : ℤ) - 2 * ords G v + 2 else (ords G v * ords G v - ords G v : ℤ) - 4 * ords G v + 6 := by
  have ev : ∀ a : ℤ, Even ((a - 1) * (a - 2)) := fun a => by have := Int.even_mul_succ_self (a - 2); rwa [mul_comm, show a - 2 + 1 = a - 1 by ring] at this
  unfold cost; split_ifs
  · rw [Int.mul_ediv_cancel' (ev _).two_dvd]; ring
  · have := ev ((ords G v : ℤ) - 1)
    rw [show ((ords G v : ℤ) - 1 - 1) * (ords G v - 1 - 2) = (ords G v - 2) * (ords G v - 3) by ring] at this
    rw [Int.mul_ediv_cancel' this.two_dvd]; ring

/-- Identity (1), doubled, with `o`. -/
theorem Family.identity' : 4 * (kSum G : ℤ) + 2 * #(freeGraph G).edgeFinset + 2 * dSum G =
    #{v : V | mul G v = 2} * (#{v : V | mul G v = 2} - 1) + 2 * Fintype.card V + 12 * fulls G + 12 * looses G + 10 * extras G := by
  have s1 := F.sum_one; have s2 := F.sum_two; have s3 := F.sum_three; have o := F.order_eq
  have s4 : 2 * dSum G = ∑ v, ((ords G v : ℤ) * ords G v - ords G v) + 6 * ∑ v with mul G v = 2, (ords G v : ℤ) - 4 * ∑ v, (mul G v : ℤ) * ords G v + 6 * Fintype.card V - 4 * #{v : V | mul G v = 2} := by
    rw [dSum, mul_sum, ← card_univ, card_eq_sum_ones univ, card_filter, sum_filter]; push_cast
    rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [two_cost]; rcases F.once_or_twice v with h | h <;> simp [h] <;> ring
  have o' : (#{v : V | mul G v = 2} : ℤ) + Fintype.card V = 39 := by exact_mod_cast o
  rw [s4, s3, s2, s1]; linear_combination 4 * o'

end FewMarksPair
