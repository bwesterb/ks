import FourMarksNine.Statement

/-! # Four marks, and two choices (math-model 107w): main theorems

READ THIS.  `theorem107w` has 090f as its only hypothesis, `smallZeta` also 094e. -/

open Classical Finset TriangleRules
open scoped InnerProductSpace
open TwoThreefold (bases mul mem_bases)
open LooseFull (Bas bg Full Flat)
open FewMarksPair (Compatible marks Family unique_of_rays)
open FewMarksThirty (times Repair)

namespace FourMarksNine

variable {V : Type} [Fintype V] {G : SimpleGraph V} {B : Finset (Finset V)} {M : Set V}

/-! ### Counting -/

theorem Nine.three (N : Nine G B) {t : Finset V} (ht : t ∈ B) : #t = 3 := (mem_bases.1 (N.sub ht)).2

theorem sum_times (p : V → Prop) : ∑ v with p v, times B v = ∑ t ∈ B, #{v ∈ t | p v} := by
  simp only [times, card_filter]; rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← card_filter, ← card_filter]; congr 1; ext v; simp [and_comm]

theorem Nine.total (N : Nine G B) : ∑ v ∈ av B M, times B v + nm B M = 27 := by
  have a : ∑ v ∈ av B M, times B v = ∑ v with v ∉ M, times B v := by
    refine sum_subset (fun v hv => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2.1⟩) fun v hv nv => ?_
    by_contra k; exact nv (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2, by omega⟩)
  have a' : ∑ v ∈ av B M, times B v = ∑ t ∈ B, #{v ∈ t | v ∉ M} := by rw [a]; convert sum_times (B := B) fun v => v ∉ M
  rw [a', nm, ← sum_add_distrib]
  have e : ∀ t ∈ B, #{v ∈ t | v ∉ M} + #{v ∈ t | v ∈ M} = 3 := fun t ht => by rw [add_comm]; exact (card_filter_add_card_filter_not (s := t) fun v => v ∈ M).trans (N.three ht)
  rw [sum_congr rfl e, sum_const, N.nine]; rfl

/-- The rays in just one list. -/
noncomputable def once (B : Finset (Finset V)) (M : Set V) : Finset V := {v | v ∉ M ∧ times B v = 1}

theorem Nine.once_card (N : Nine G B) : 2 * #(av B M) + nm B M ≤ 27 + #(once B M) := by
  have a := N.total (M := M)
  have b : 2 * #(av B M) ≤ ∑ v ∈ av B M, times B v + #(once B M) := by
    have e : #(once B M) = ∑ v ∈ av B M, if times B v = 1 then 1 else 0 := by
      rw [← card_filter]; congr 1; ext v; simp only [once, av, mem_filter, mem_univ, true_and]; constructor
      · intro h; exact ⟨⟨h.1, by omega⟩, h.2⟩
      · intro h; exact ⟨h.1.1, h.2⟩
    rw [e, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun v hv => ?_
    have := (mem_filter.1 hv).2.2; split_ifs <;> omega
  omega

/-- The list of a ray that occurs once. -/
theorem once_list {v : V} (h : v ∈ once B M) : ∃ t ∈ B, v ∈ t ∧ ∀ s ∈ B, v ∈ s → s = t := by
  obtain ⟨t, ht⟩ := card_eq_one.1 (mem_filter.1 h).2.2
  have m : ∀ s, s ∈ ({t ∈ B | v ∈ t} : Finset _) ↔ s = t := fun s => by rw [ht, mem_singleton]
  exact ⟨t, (mem_filter.1 ((m t).2 rfl)).1, (mem_filter.1 ((m t).2 rfl)).2, fun s hs vs => (m s).1 (mem_filter.2 ⟨hs, vs⟩)⟩

theorem card_self (t : Finset V) (v : V) : #{w ∈ t | w = v} = if v ∈ t then 1 else 0 := by
  split_ifs with h
  · exact card_eq_one.2 ⟨v, by ext w; simp only [mem_filter, mem_singleton]; exact ⟨fun k => k.2, fun k => ⟨k ▸ h, k⟩⟩⟩
  · rw [card_eq_zero, filter_eq_empty_iff]; exact fun w hw e => h (e ▸ hw)

/-- **Marking a ray `v` that occurs once**: one mark more, one available ray less. -/
theorem mark_mk {v : V} (h : v ∈ once B M) : nm B (insert v M) = nm B M + 1 := by
  have hv := (mem_filter.1 h).2
  obtain ⟨M', hM⟩ : ∃ M', M' = insert v M := ⟨_, rfl⟩
  have hM' : ∀ w, w ∈ M' ↔ w = v ∨ w ∈ M := fun w => by rw [hM, Set.mem_insert_iff]
  rw [← hM]
  have e : ∀ t : Finset V, #{w ∈ t | w ∈ M'} = #{w ∈ t | w ∈ M} + if v ∈ t then 1 else 0 := fun t => by
    have : ({w ∈ t | w ∈ M'} : Finset V) = ({w ∈ t | w ∈ M} : Finset V) ∪ ({w ∈ t | w = v} : Finset V) := by
      ext w; simp only [mem_filter, mem_union, hM']; tauto
    rw [this, card_union_of_disjoint (by rw [disjoint_left]; intro w a b; exact hv.1 ((mem_filter.1 b).2 ▸ (mem_filter.1 a).2)), card_self]
  unfold nm; simp only [e]; rw [sum_add_distrib, ← card_filter]; congr 1; exact hv.2

theorem mark_av {v : V} (h : v ∈ once B M) : #(av B (insert v M)) + 1 = #(av B M) := by
  have hv := (mem_filter.1 h).2
  have : av B (insert v M) = (av B M).erase v := by ext w; simp only [av, mem_filter, mem_univ, true_and, mem_erase, Set.mem_insert_iff, not_or]; tauto
  have m : v ∈ av B M := mem_filter.2 ⟨mem_univ _, hv.1, by omega⟩
  rw [this, card_erase_add_one m]

theorem mark_repair {v : V} (h : ¬Repair G B M) : ¬Repair G B (insert v M) := fun ⟨I, a, b, c⟩ => h ⟨I, fun w hw k => a w hw (Or.inr k), b, c⟩

theorem mark_sz {v : V} (h : v ∈ once B M) (t : Finset V) : sz (insert v M) t + (if v ∈ t then 1 else 0) = sz M t := by
  have hv := (mem_filter.1 h).2
  obtain ⟨M', hM⟩ : ∃ M', M' = insert v M := ⟨_, rfl⟩
  have hM' : ∀ w, w ∈ M' ↔ w = v ∨ w ∈ M := fun w => by rw [hM, Set.mem_insert_iff]
  rw [← hM]
  have : ({w ∈ t | w ∉ M'} : Finset V) = ({w ∈ t | w ∉ M} : Finset V).erase v := by ext w; simp only [mem_filter, mem_erase, hM', not_or]; tauto
  unfold sz; rw [this]
  split_ifs with a
  · exact card_erase_add_one (mem_filter.2 ⟨a, hv.1⟩)
  · rw [erase_eq_of_notMem (fun k => a (mem_filter.1 k).1)]; rfl

theorem Nine.cnt_sum (N : Nine G B) : cnt B M 0 + cnt B M 1 + cnt B M 2 + cnt B M 3 = 9 := by
  rw [← N.nine, card_eq_sum_ones]; simp only [cnt, card_filter]; rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have : sz M t ≤ 3 := (card_filter_le _ _).trans (N.three ht).le
  generalize sz M t = d at *
  interval_cases d <;> rfl

theorem mark_cnt {v : V} (h : v ∈ once B M) {t : Finset V} (ht : t ∈ B) (vt : v ∈ t) (j : ℕ) :
    cnt B (insert v M) j + (if j = sz M t then 1 else 0) = cnt B M j + if j + 1 = sz M t then 1 else 0 := by
  obtain ⟨t', -, -, only⟩ := once_list h
  have e : ∀ c : ℕ, c = ∑ s ∈ B, if s = t then c else 0 := fun c => by rw [sum_ite_eq' B t, ite_eq_left ht]
  rw [e (if j = sz M t then 1 else 0), e (if j + 1 = sz M t then 1 else 0)]
  simp only [cnt, card_filter]; rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  have k := mark_sz h s
  by_cases st : s = t
  · rw [st] at k ⊢; rw [ite_eq_left vt] at k; simp only [if_true]; split_ifs <;> omega
  · have : v ∉ s := fun q => st ((only s hs q).trans (only t ht vt).symm)
    rw [ite_eq_right this] at k; rw [ite_eq_right st, ite_eq_right st]
    have k' : sz (insert v M) s = sz M s := by omega
    rw [k']

/-! ### Section 1 -/

theorem uniq {x : V → E} (hx : BowTies.IsRays x) {s t : Finset V} (hs : s ∈ bases (orthGraph x)) (ht : t ∈ bases (orthGraph x)) {a b : V} (ab : a ≠ b) (as : a ∈ s) (bs : b ∈ s) (at' : a ∈ t) (bt : b ∈ t) :
    s = t := by
  by_contra n
  have sub : ∀ s ∈ bases (orthGraph x), ∀ t ∈ bases (orthGraph x), a ∈ s → b ∈ s → a ∈ t → b ∈ t → s ⊆ t := fun s hs t ht xs ws xt wt u hu => by
    obtain ⟨c1, c2⟩ := mem_bases.1 ht
    have : 0 < #((t.erase a).erase b) := by rw [card_erase_of_mem (mem_erase.2 ⟨ab.symm, wt⟩), card_erase_of_mem xt]; omega
    obtain ⟨c, hc⟩ := card_pos.1 this
    simp only [mem_erase] at hc
    by_cases e1 : u = a
    · exact e1 ▸ xt
    by_cases e2 : u = b
    · exact e2 ▸ wt
    have d := (mem_bases.1 hs).1
    rw [unique_of_rays hx.ne_zero hx.not_parallel a b u c ab (d a xs u hu (Ne.symm e1)) (d b ws u hu (Ne.symm e2)) (c1 a xt c hc.2.2 (Ne.symm hc.2.1)) (c1 b wt c hc.2.2 (Ne.symm hc.1))]
    exact hc.2.2
  exact n (Subset.antisymm (sub s hs t ht as bs at' bt) (sub t ht s hs at' bt as bs))

theorem not_third (S : Support B M) {P : Finset V} (PR : P ⊆ rep B M) (hP : ∀ v ∈ P, #{t ∈ B | v ∈ t ∧ sz M t = 3} = 2) {l : Finset V} (hl : l ∈ B) (s2 : sz M l = 2) {c : V} (cl : c ∈ l) : c ∉ P := fun cP => by
  have a := S.twice c (PR cP)
  have b := hP c cP
  have sub : insert l ({t ∈ B | c ∈ t ∧ sz M t = 3} : Finset _) ⊆ ({t ∈ B | c ∈ t} : Finset _) := insert_subset (mem_filter.2 ⟨hl, cl⟩) fun t ht => mem_filter.2 ⟨(mem_filter.1 ht).1, (mem_filter.1 ht).2.1⟩
  have := card_le_card sub
  rw [card_insert_of_notMem (fun k => by have := (mem_filter.1 k).2.2; omega), b] at this
  unfold times at a; omega

/-- **In each of the three supports every list of size two contains a ray that occurs once.** -/
theorem has_once {x : V → E} (hx : BowTies.IsRays x) (N : Nine (orthGraph x) B) (h : Pentagon B M ∨ Stars B M x) {l : Finset V} (hl : l ∈ B) (s2 : sz M l = 2) : ∃ v ∈ l, v ∉ M ∧ times B v = 1 := by
  by_contra k
  push Not at k
  obtain ⟨a, b, ab, e⟩ := card_eq_two.1 (show #{v ∈ l | v ∉ M} = 2 from s2)
  have ha := mem_filter.1 (e ▸ mem_insert_self a {b} : a ∈ ({v ∈ l | v ∉ M} : Finset V))
  have hb := mem_filter.1 (e ▸ mem_insert_of_mem (mem_singleton_self b) : b ∈ ({v ∈ l | v ∉ M} : Finset V))
  have inR : ∀ v ∈ l, v ∉ M → v ∈ rep B M := fun v vl vm => mem_filter.2 ⟨mem_univ _, vm, by
    have := k v vl vm
    have : 0 < times B v := card_pos.2 ⟨l, mem_filter.2 ⟨hl, vl⟩⟩
    omega⟩
  rcases h with h | h
  · obtain ⟨P, PR, P5, hP⟩ := h.five
    have na := not_third h.toSupport PR hP hl s2 ha.1; have nb := not_third h.toSupport PR hP hl s2 hb.1
    have sub : insert a (insert b P) ⊆ rep B M := insert_subset (inR a ha.1 ha.2) (insert_subset (inR b hb.1 hb.2) PR)
    have := card_le_card sub
    rw [card_insert_of_notMem (by simp [ab, na]), card_insert_of_notMem nb, P5, h.six] at this; omega
  · obtain ⟨P, PR, P3, hP, t, ht, t3, hR⟩ := h.three
    have na := not_third h.toSupport PR hP hl s2 ha.1; have nb := not_third h.toSupport PR hP hl s2 hb.1
    have : l = t := uniq hx (N.sub hl) (N.sub ht) ab ha.1 hb.1 (hR a (inR a ha.1 ha.2) na) (hR b (inR b hb.1 hb.2) nb)
    rw [this] at s2; omega

/-- **Section 1.** -/
theorem four_marks (H : Smallest) {x : V → E} (hx : BowTies.IsRays x) (N : Nine (orthGraph x) B) (h : ¬Repair (orthGraph x) B M) (m4 : nm B M ≤ 4) : 18 ≤ #(av B M) := by
  by_contra lt
  obtain ⟨g, eq⟩ := H V x hx B M N (by omega) h
  have a17 : #(av B M) = 17 := by
    by_contra k; have := (eq (by omega)).1; omega
  have o := N.once_card (M := M)
  -- marking any ray that occurs once gives a smallest failure
  have key : ∀ v ∈ once B M, nm B (insert v M) = 5 ∧ (Pentagon B (insert v M) ∨ Stars B (insert v M) x) := fun v hv => by
    have a := mark_mk hv; have b := mark_av hv
    exact (H V x hx B (insert v M) N (by omega) (mark_repair h)).2 (by omega)
  have size : ∀ v ∈ once B M, ∀ t ∈ B, v ∈ t → sz M t = 2 ∧ cnt B M 2 = 4 ∨ sz M t = 3 ∧ cnt B M 2 = 2 := fun v hv t ht vt => by
    have S : Support B (insert v M) := (key v hv).2.elim (fun h => h.toSupport) fun h => h.toSupport
    have c := N.cnt_sum (M := insert v M)
    obtain ⟨c1, c2, c3⟩ := S.sizes
    have d0 := mark_cnt hv ht vt 0; have d2 := mark_cnt hv ht vt 2
    have s1 : 1 ≤ sz M t := card_pos.2 ⟨v, mem_filter.2 ⟨vt, (mem_filter.1 hv).2.1⟩⟩
    have s3 : sz M t ≤ 3 := (card_filter_le _ _).trans (N.three ht).le
    split_ifs at d0 d2 <;> omega
  by_cases ex : ∃ v ∈ once B M, ∃ t ∈ B, v ∈ t ∧ sz M t = 3
  · obtain ⟨v, hv, t, ht, vt, t3⟩ := ex
    have c2 : cnt B M 2 = 2 := by rcases size v hv t ht vt with k | k <;> omega
    obtain ⟨l, hl⟩ := card_pos.1 (show 0 < #{t ∈ B | sz M t = 2} by unfold cnt at c2; omega)
    obtain ⟨lB, l2⟩ := mem_filter.1 hl
    have vl : v ∉ l := fun k => by rcases size v hv l lB k with q | q <;> omega
    have l2' : sz (insert v M) l = 2 := by have := mark_sz hv l; rw [ite_eq_right vl] at this; omega
    obtain ⟨w, wl, wm, w1⟩ := has_once hx N (key v hv).2 lB l2'
    have : w ∈ once B M := mem_filter.2 ⟨mem_univ _, fun k => wm (Or.inr k), w1⟩
    rcases size w this l lB wl with q | q <;> omega
  · push Not at ex
    have m4' : nm B M = 4 := by
      obtain ⟨v, hv⟩ := card_pos.1 (show 0 < #(once B M) by omega)
      have a := mark_mk hv; have b := (key v hv).1; omega
    have c2 : #{t ∈ B | sz M t = 2} ≤ 4 := by
      obtain ⟨v, hv⟩ := card_pos.1 (show 0 < #(once B M) by omega)
      obtain ⟨t, ht, vt, -⟩ := once_list hv
      have := ex v hv t ht vt
      have := size v hv t ht vt; unfold cnt at this; omega
    have sub : once B M ⊆ ({t ∈ B | sz M t = 2} : Finset _).biUnion fun t => ({v ∈ t | v ∉ M} : Finset V) := fun v hv => by
      obtain ⟨t, ht, vt, -⟩ := once_list hv
      have a := ex v hv t ht vt
      have b := size v hv t ht vt
      exact mem_biUnion.2 ⟨t, mem_filter.2 ⟨ht, by omega⟩, mem_filter.2 ⟨vt, (mem_filter.1 hv).2.1⟩⟩
    have := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ 2 fun t ht => (mem_filter.1 ht).2.le)
    omega

/-! ### Section 3 -/

theorem not_stars {x : V → E} (hx : BowTies.IsRays x) (N : Nine (orthGraph x) B) (S : Stars B M x) {u v : V} (out : ∀ t ∈ B, u ∉ t ∧ v ∉ t) (hM : ∀ w, w ∈ M ↔ (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w) : False := by
  obtain ⟨e, he, ⟨s, p, q, sb, pM, qM, r, hs⟩, hn⟩ := S.coords
  obtain ⟨ad, c3⟩ := mem_bases.1 (N.sub sb)
  have sp : s ≠ p := fun k => by rw [k] at c3; simp at c3; have := card_le_two (a := p) (b := q); omega
  have sq : s ≠ q := fun k => by rw [k] at c3; have := card_le_two (a := p) (b := q); rw [insert_eq_of_mem (by simp)] at c3; omega
  have pq : p ≠ q := fun k => by rw [k] at c3; simp at c3; have := card_le_two (a := s) (b := q); omega
  have z : ∀ a b, (orthGraph x).Adj a b → ⟪x a, x b⟫_ℝ = 0 := fun a b h => h.2
  have n0 := hx.ne_zero
  have pos : ∀ w, ‖x w‖ ≠ 0 := fun w => norm_ne_zero_iff.2 (n0 w)
  let f : V → E := fun w => ‖x w‖⁻¹ • x w
  have fz : ∀ a b, ⟪x a, x b⟫_ℝ = 0 → ⟪f a, f b⟫_ℝ = 0 := fun a b h => by simp only [f]; rw [real_inner_smul_left, real_inner_smul_right, h]; ring
  have f1 : ∀ w, ‖f w‖ = 1 := fun w => by simp only [f]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (pos w)]
  have o1 := fz _ _ (z _ _ (ad s (by simp) p (by simp) sp)); have o2 := fz _ _ (z _ _ (ad s (by simp) q (by simp) sq)); have o3 := fz _ _ (z _ _ (ad p (by simp) q (by simp) pq))
  have hf : Orthonormal ℝ ![f s, f p, f q] := by
    refine ⟨fun i => by fin_cases i <;> exact f1 _, fun i j ij => ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | exact o1 | exact o2 | exact o3 | (rw [real_inner_comm]; first | exact o1 | exact o2 | exact o3)
  have r0 : r ≠ 0 := fun k => n0 s (by rw [hs, k, zero_smul])
  have K := marks_of_stars he hf (r := ‖x s‖⁻¹ * r) (mul_ne_zero (inv_ne_zero (pos s)) r0) (by simp only [f]; rw [mul_smul, ← hs])
  have bl : ∀ w, w ∈ M → ⟪x w, x u⟫_ℝ = 0 ∨ ⟪x w, x v⟫_ℝ = 0 := fun w hw => ((hM w).1 hw).imp (fun h => z _ _ h.symm) fun h => z _ _ h.symm
  have scale : ∀ a b, ⟪x a, x b⟫_ℝ = 0 → ⟪f a, x b⟫_ℝ = 0 := fun a b h => by simp only [f]; rw [real_inner_smul_left, h, mul_zero]
  have nb : ∀ i, ⟪x u, cyc e (-1 - 2 * gt) (2 + gt) (1 - gt) i⟫_ℝ = 0 ∨ ⟪x v, cyc e (-1 - 2 * gt) (2 + gt) (1 - gt) i⟫_ℝ = 0 := fun i => by
    obtain ⟨g, b, n, gb, nM, ⟨r1, h1⟩, r2, h2⟩ := hn i
    obtain ⟨ad', c3'⟩ := mem_bases.1 (N.sub gb)
    have gn : g ≠ n := fun k => by rw [k] at c3'; have := card_le_two (a := b) (b := n); rw [insert_eq_of_mem (by simp)] at c3'; omega
    have bn : b ≠ n := fun k => by rw [k] at c3'; simp at c3'; have := card_le_two (a := g) (b := n); omega
    have e1 := z _ _ (ad' g (by simp) n (by simp) gn); have e2 := z _ _ (ad' b (by simp) n (by simp) bn)
    have a1 : r1 ≠ 0 := fun k => n0 g (by rw [h1, k, zero_smul])
    have a2 : r2 ≠ 0 := fun k => n0 b (by rw [h2, k, zero_smul])
    rw [h1, real_inner_smul_left] at e1; rw [h2, real_inner_smul_left] at e2
    have t := third he i ((mul_eq_zero.1 e1).resolve_left a1) ((mul_eq_zero.1 e2).resolve_left a2)
    set l := ⟪e (i + 2), x n⟫_ℝ / (1 - gt)
    have l0 : l ≠ 0 := fun k => n0 n (by rw [t, k, zero_smul])
    refine (bl n nM).imp (fun h => ?_) fun h => ?_ <;> rw [t, real_inner_smul_left] at h <;> rw [real_inner_comm] <;> exact (mul_eq_zero.1 h).resolve_left l0
  obtain ⟨l, h⟩ := K.section_two (n0 u) (n0 v) nb ((bl p pM).imp (scale _ _) (scale _ _)) ((bl q qM).imp (scale _ _) (scale _ _))
  have fin : ∀ w a, w ∉ ({s, p, q} : Finset V) → a ∈ ({s, p, q} : Finset V) → x w = l • f a → False := fun w a hw ha k => by
    refine hx.not_parallel a w (fun e => hw (e ▸ ha)) (l * ‖x a‖⁻¹) ?_
    rw [k]; simp only [f]; rw [mul_smul]
  obtain ⟨ou, ov⟩ := out _ sb
  rcases h with (h | h) | h | h
  exacts [fin u p ou (by simp) h, fin u q ou (by simp) h, fin v p ov (by simp) h, fin v q ov (by simp) h]

/-- **The theorem of 107w.** -/
theorem theorem107w (H : Smallest) : Theorem107w := fun V _ x hx B M N h => ⟨fun m => four_marks H hx N h m, fun m a u v out hM =>
  (((H V x hx B M N m h).2 a).2).resolve_right fun S => not_stars hx N S out hM⟩

/-! ### Section 4 -/

/-- **The pentagons are impossible in a flat family**, by 094e. -/
theorem not_pentagon (T : SlidingBasis.TwoPendants) {x : V → E} (fl : Flat x) (N : Nine (orthGraph x) B) (P : Pentagon B M) : False := by
  have hx : BowTies.IsRays x := ⟨fl.ks.ne_zero, fl.ks.not_parallel⟩
  obtain ⟨t, ht, all, a, ta, b, tb, ab, ⟨s, hs, as, st, d, ds, da, dR⟩, s', hs', bs', st', d', ds', db, dR'⟩ := P.centre
  have two : ∀ v ∈ rep B M, mul (orthGraph x) v = 2 := fun v hv => by
    have : times B v ≤ mul (orthGraph x) v := by rw [LooseFull.mul_eq]; exact card_le_card (filter_subset_filter _ N.sub)
    have := (mem_filter.1 hv).2.2; rcases fl.once_or_twice v with k | k <;> omega
  -- at most two bases contain a ray
  have third : ∀ c ∈ rep B M, ∀ p ∈ bases (orthGraph x), ∀ q ∈ bases (orthGraph x), p ≠ t → q ≠ t → c ∈ t → c ∈ p → c ∈ q → p = q := fun c hc p hp q hq pt qt ct cp cq => by
    by_contra n
    have sub : ({t, p, q} : Finset (Finset V)) ⊆ ({t ∈ bases (orthGraph x) | c ∈ t} : Finset _) := fun r hr => by
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      exacts [mem_filter.2 ⟨N.sub ht, ct⟩, mem_filter.2 ⟨hp, cp⟩, mem_filter.2 ⟨hq, cq⟩]
    have := card_le_card sub
    rw [card_insert_of_notMem (by simp [pt.symm, qt.symm]), card_pair n, ← LooseFull.mul_eq, two c hc] at this; omega
  have big : ∀ s ∈ bases (orthGraph x), ∀ a ∈ s, ∀ d ∈ s, d ≠ a → d ∈ rep B M → a ∈ rep B M → ∀ C : Bas (orthGraph x), C.1 = s → (bg (orthGraph x)).degree C ≠ 1 := fun s hs a as d ds da dR aR C hC k => by
    rw [fl.degree, hC] at k
    have := card_le_one.1 k.le a (mem_filter.2 ⟨as, two a aR⟩) d (mem_filter.2 ⟨ds, two d dR⟩)
    exact da this.symm
  have := T V x fl ⟨t, N.sub ht⟩ fun v hv => two v (all v hv)
  obtain ⟨C, hC, D, hD, CD⟩ := one_lt_card.1 this
  obtain ⟨⟨nC, c, ct, cC⟩, dC⟩ := (mem_filter.1 hC).2
  obtain ⟨⟨nD, c', ct', cD⟩, dD⟩ := (mem_filter.1 hD).2
  have excl : ∀ C : Bas (orthGraph x), (⟨t, N.sub ht⟩ : Bas (orthGraph x)) ≠ C → (bg (orthGraph x)).degree C = 1 → ∀ c ∈ t, c ∈ C.1 → c ≠ a ∧ c ≠ b := fun C nC dC c ct cC => by
    have Ct : C.1 ≠ t := fun k => nC (Subtype.ext k.symm)
    refine ⟨fun k => ?_, fun k => ?_⟩
    · subst k; exact big s (N.sub hs) c as d ds da dR (all c ct) C (third c (all c ct) C.1 C.2 s (N.sub hs) Ct st ct cC as) dC
    · subst k; exact big s' (N.sub hs') c bs' d' ds' db dR' (all c ct) C (third c (all c ct) C.1 C.2 s' (N.sub hs') Ct st' ct cC bs') dC
  have e1 := excl C nC dC c ct cC; have e2 := excl D nD dD c' ct' cD
  have cc : c = c' := by
    by_contra n
    have sub : ({a, b, c, c'} : Finset V) ⊆ t := fun w hw => by simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl | rfl <;> assumption
    have := card_le_card sub
    rw [card_insert_of_notMem (by simp [ab, e1.1.symm, e2.1.symm]), card_insert_of_notMem (by simp [e1.2.symm, e2.2.symm]), card_pair n, N.three ht] at this; omega
  subst cc
  exact CD (Subtype.ext (third c (all c ct) C.1 C.2 D.1 D.2 (fun k => nC (Subtype.ext k.symm)) (fun k => nD (Subtype.ext k.symm)) ct cC cD))

/-- The bases without `u`, `v`. -/
noncomputable def missed (G : SimpleGraph V) (u v : V) : Finset (Finset V) := {t ∈ bases G | u ∉ t ∧ v ∉ t}

theorem nine_missed (F : Family G) {u v : V} (c : Compatible G u v) : Nine G (missed G u v) := by
  have apart : ∀ t ∈ bases G, u ∈ t → v ∉ t := fun t ht a b => c.2.2.2 ((mem_bases.1 ht).1 u a v b c.1)
  refine ⟨filter_subset _ _, ?_, fun t ht h => mem_filter.2 ⟨ht, fun k => ?_, fun k => ?_⟩⟩
  · have h1 := c.2.1; have h2 := c.2.2.1
    rw [LooseFull.mul_eq, card_filter] at h1 h2
    have k : #(missed G u v) + (∑ t ∈ bases G, (if u ∈ t then 1 else 0) + ∑ t ∈ bases G, if v ∈ t then 1 else 0) = #(bases G) := by
      rw [missed, card_filter, card_eq_sum_ones (bases G), ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun t ht => ?_
      have := apart t ht
      by_cases a : u ∈ t <;> by_cases b : v ∈ t <;> simp_all
    rw [h1, h2, F.thirteen] at k; omega
  · obtain ⟨s, hs, us⟩ := h u k; exact (mem_filter.1 hs).2.1 us
  · obtain ⟨s, hs, us⟩ := h v k; exact (mem_filter.1 hs).2.2 us

/-- **A repair of the nine missed bases gives twelve.** -/
theorem extend (F : Family G) {u v : V} (c : Compatible G u v) (hM : ∀ w, w ∈ M ↔ G.Adj u w ∨ G.Adj v w) (h : Repair G (missed G u v) M) :
    ∃ I : Set V, u ∈ I ∧ v ∈ I ∧ (∀ a ∈ I, ∀ b ∈ I, ¬G.Adj a b) ∧ 12 ≤ #{t ∈ bases G | ∃ a ∈ t, a ∈ I} := by
  obtain ⟨I, h1, h2, h3⟩ := h
  refine ⟨insert u (insert v I), Or.inl rfl, Or.inr (Or.inl rfl), ?_, ?_⟩
  · have iu : ∀ w ∈ I, ¬G.Adj u w := fun w hw k => h1 w hw ((hM w).2 (Or.inl k))
    have iv : ∀ w ∈ I, ¬G.Adj v w := fun w hw k => h1 w hw ((hM w).2 (Or.inr k))
    rintro a (rfl | rfl | ha) b (rfl | rfl | hb) k
    exacts [k.ne rfl, c.2.2.2 k, iu b hb k, c.2.2.2 k.symm, k.ne rfl, iv b hb k, iu a ha k.symm, iv a ha k.symm, h2 a ha b hb k]
  · have a := card_filter_add_card_filter_not (s := bases G) fun t => ∃ a ∈ t, a ∈ insert u (insert v I)
    have b := card_filter_add_card_filter_not (s := missed G u v) fun t => ∃ a ∈ t, a ∈ I
    have sub : ({t ∈ bases G | ¬∃ a ∈ t, a ∈ insert u (insert v I)} : Finset _) ⊆ {t ∈ missed G u v | ¬∃ a ∈ t, a ∈ I} := fun t ht => by
      obtain ⟨tb, k⟩ := mem_filter.1 ht
      refine mem_filter.2 ⟨mem_filter.2 ⟨tb, fun h => k ⟨u, h, Or.inl rfl⟩, fun h => k ⟨v, h, Or.inr (Or.inl rfl)⟩⟩, fun ⟨a, h, h'⟩ => k ⟨a, h, Or.inr (Or.inr h')⟩⟩
    have := card_le_card sub
    have n9 := (nine_missed F c).nine
    rw [F.thirteen] at a
    refine le_trans (b := #{t ∈ bases G | ∃ a ∈ t, a ∈ insert u (insert v I)}) (by omega) (le_of_eq (by congr))

/-- Marks are added to rays that occur once until there are four. -/
theorem pad (N : Nine G B) (h : ¬Repair G B M) (m : nm B M ≤ 4) (big : 14 + (4 - nm B M) ≤ #(av B M)) : ∃ M' : Set V, ¬Repair G B M' ∧ nm B M' = 4 ∧ #(av B M') + 4 = #(av B M) + nm B M := by
  obtain ⟨k, hk⟩ : ∃ k, k = 4 - nm B M := ⟨_, rfl⟩
  induction k generalizing M with
  | zero => exact ⟨M, h, by omega, by omega⟩
  | succ k ih =>
    have o := N.once_card (M := M)
    obtain ⟨v, hv⟩ := card_pos.1 (show 0 < #(once B M) by omega)
    have a := mark_mk hv; have b := mark_av hv
    obtain ⟨M', c, d, e⟩ := ih (M := insert v M) (mark_repair h) (by omega) (by omega) (by omega)
    exact ⟨M', c, d, by omega⟩

/-- **Section 4.** -/
theorem smallZeta (H : Smallest) (T : SlidingBasis.TwoPendants) : SmallZeta := by
  intro V _ x fl u v c m5 z2
  have F := FewMarksFlat.family fl
  have hx : BowTies.IsRays x := ⟨fl.ks.ne_zero, fl.ks.not_parallel⟩
  have N := nine_missed F c
  obtain ⟨M, hM⟩ : ∃ M : Set V, ∀ w, w ∈ M ↔ (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w := ⟨{w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w}, fun _ => Iff.rfl⟩
  have em : nm (missed (orthGraph x) u v) M = marks (orthGraph x) u v := by
    unfold nm marks missed; refine sum_congr rfl fun t _ => ?_; congr 1; exact filter_congr fun w _ => hM w
  have ea : av (missed (orthGraph x) u v) M = FewMarksFlat.avail (orthGraph x) u v := by
    ext w; simp only [av, FewMarksFlat.avail, mem_filter, mem_univ, true_and, hM, not_or, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ?_, fun ⟨t, a, b, d, e⟩ => card_pos.2 ⟨t, mem_filter.2 ⟨mem_filter.2 ⟨a, b, d⟩, e⟩⟩⟩
    obtain ⟨t, ht⟩ := card_pos.1 h
    obtain ⟨p, q⟩ := mem_filter.1 ht; obtain ⟨p1, p2⟩ := mem_filter.1 p
    exact ⟨t, p1, p2.1, p2.2, q⟩
  have n := FewMarksFlat.available_flat fl c
  rw [← ea, ← em] at n
  by_contra no
  have h : ¬Repair (orthGraph x) (missed (orthGraph x) u v) M := fun r => no (extend F c hM r)
  by_cases m4 : nm (missed (orthGraph x) u v) M ≤ 4
  · obtain ⟨M', a, b, d⟩ := pad N h m4 (by omega)
    have := four_marks H hx N a b.le
    omega
  · have g := (H V x hx _ M N (by omega) h).1
    exact not_pentagon T fl N ((theorem107w H V x hx _ M N h).2 (by omega) (by omega) u v (fun t ht => (mem_filter.1 ht).2) hM)

end FourMarksNine
