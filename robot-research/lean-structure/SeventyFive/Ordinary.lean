import SeventyFive.Alloc

/-!
# The count at an ordinary vertex (104d, section 4)
-/

open Finset SeventyTwo
namespace SeventyFive

/-! ### The finite checks -/

/-- 0 or 1. -/
def N (b : Bool) : ℕ := if b then 1 else 0

/-- What a quadrilateral pays at a vertex without triangles: `a`, `b` its marks there, `z`: no mark and no neighbour with two triangles. -/
def gm (a b z : Bool) : ℕ := if a && b then 2 else if a || b || z then 1 else 0

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
/-- Four quadrilaterals around a vertex: at most 4 halves. -/
theorem four_quads : ∀ a1 b1 z1 a2 b2 z2 a3 b3 z3 a4 b4 z4 : Bool,
    !(a1 && a2) → !(a3 && a4) → !(b2 && b3) → !(b1 && b4) →
    (!z1 || ((!a2 || !b4) && !(a2 && b2) && !(a4 && b4))) → (!z2 || ((!a1 || !b3) && !(a1 && b1) && !(a3 && b3))) →
    (!z3 || ((!a4 || !b2) && !(a4 && b4) && !(a2 && b2))) → (!z4 || ((!a3 || !b1) && !(a3 && b3) && !(a1 && b1))) →
    gm a1 b1 z1 + gm a2 b2 z2 + gm a3 b3 z3 + gm a4 b4 z4 ≤ 4 := by
  decide +kernel

/-- The case check of section 4.  `p`, `q`, `r`, `s`: the neighbour across the edge 12, 34, 14, 23 is ordinary; `t`: triangle; `c`: quadrilateral
with one heavy corner. -/
theorem corners : ∀ p q r s t1 t2 t3 t4 c1 c2 c3 c4 : Bool,
    !(p && t1 && t2) → !(q && t3 && t4) → !(r && t1 && t4) → !(s && t2 && t3) →
    (!c1 || (!t1 && (p || r))) → (!c2 || (!t2 && (p || s))) → (!c3 || (!t3 && (q || s))) → (!c4 || (!t4 && (q || r))) →
    2 * (N (!p && (t1 && !p && !r) && (t2 && !p && !s)) + N (!q && (t3 && !q && !s) && (t4 && !q && !r)) +
        N (!r && (t1 && !p && !r) && (t4 && !q && !r)) + N (!s && (t2 && !p && !s) && (t3 && !q && !s))) +
      2 * (N (!p && (t1 && !p && !r) && c2) + N (!p && (t2 && !p && !s) && c1) + N (!q && (t3 && !q && !s) && c4) +
        N (!q && (t4 && !q && !r) && c3) + N (!r && (t1 && !p && !r) && c4) + N (!r && (t4 && !q && !r) && c1) +
        N (!s && (t2 && !p && !s) && c3) + N (!s && (t3 && !q && !s) && c2)) +
      2 * (if t1 || t2 || t3 || t4 then 2 * (N (!t1 && p && r && !t2 && !t4) + N (!t2 && p && s && !t1 && !t3) +
        N (!t3 && q && s && !t2 && !t4) + N (!t4 && q && r && !t1 && !t3)) else 4) +
      4 * (N (t1 && !(t1 && !p && !r)) + N (t2 && !(t2 && !p && !s)) + N (t3 && !(t3 && !q && !s)) + N (t4 && !(t4 && !q && !r))) ≤ 8 := by
  decide +kernel

open scoped Classical

variable {L : Type*} [Fintype L] [DecidableEq L] {A : Arr L}

/-- `2 K(o)` and `L(o)`, counted at the ordinary end. -/
noncomputable def K2' (A : Arr L) (o : Sg L) : ℕ := ((darts A o).filter fun d => ¬Oe A o d ∧ YY A d.1 ∧ YY A (sig d).1).card
noncomputable def L1' (A : Arr L) (o : Sg L) : ℕ := ((darts A o).filter fun d => ¬Oe A o d ∧ YY A d.1 ∧ RQ A (sig d).1).card
/-- What the quadrilaterals with four ordinary corners receive at `o`, in units 1/2. -/
noncomputable def al (A : Arr L) (g : Sg L → Sg L → ℕ) (o : Sg L) : ℕ := ∑ T ∈ A.sec o, if A.Quad T then g T o else 0
/-- The triangles OOO and OOH at `o`. -/
noncomputable def bt (A : Arr L) (o : Sg L) : ℕ := ((A.sec o).filter fun T => Tri A T ∧ ¬YY A T).card

theorem N_if (P : Prop) [Decidable P] : (if P then 1 else 0) = N (decide P) := by unfold N; by_cases h : P <;> simp [h]

/-- An OHH triangle at its ordinary corner, and the other triangles there. -/
theorem yy_iff {o : Sg L} (ho : Arr.Od o) {T : Sg L} (hT : T ∈ A.F) (oT : o ∈ A.cn T) :
    YY A T ↔ Tri A T ∧ ∀ a, o a = 0 → ¬Oe A o (T, a) := by
  have om : o ∈ (A.cn T).filter fun v => Arr.Od v := mem_filter.2 ⟨oT, ho⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro a - ⟨w, w1, w2, w3, w4⟩
    exact w2 (card_le_one.1 h2.le w (mem_filter.2 ⟨w1, w4⟩) o om)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have : ∀ w ∈ (A.cn T).filter fun v => Arr.Od v, w = o := fun w hw => by
      by_contra n
      obtain ⟨w1, w2⟩ := mem_filter.1 hw
      obtain ⟨a, -, a1, a2⟩ := tri_side hT h1 oT w1
      exact h2 a a1 ⟨w, w1, n, a2, w2⟩
    exact card_eq_one.2 ⟨o, eq_singleton_iff_unique_mem.2 ⟨om, this⟩⟩

theorem rq_end {o : Sg L} (oV : o ∈ A.V) {T : Sg L} (hT : T ∈ A.sec o) {a b : L} (hab : a ≠ b) (oa : o a = 0)
    (ob : o b = 0) (ha : a ∈ A.sd T) (hb : b ∈ A.sd T) (h : RQ A T) : Oe A o (T, a) ∨ Oe A o (T, b) := by
  by_contra k
  push Not at k
  obtain ⟨w, w1, w2, w3, w4⟩ := end_of oV (mem_darts_of hT ha oa)
  obtain ⟨u, u1, u2, u3, u4⟩ := end_of oV (mem_darts_of hT hb ob)
  have e : w = u := card_le_one.1 h.2.le w (mem_filter.2 ⟨w1, fun q => k.1 (w4.2 q)⟩) u (mem_filter.2 ⟨u1, fun q => k.2 (u4.2 q)⟩)
  subst e
  exact w2 (Arr.share (Arr.mem_cn.2 ⟨oV, (Arr.mem_sec.1 hT).2⟩) w1 hab oa ob w3 u3)

/-- Two triangles are not on both sides of an edge with two ordinary ends. -/
theorem oo_edge (H : A.Heavy2) {o : Sg L} (oV : o ∈ A.V) (ho : Arr.Od o) {T : Sg L} (hT : T ∈ A.sec o) {a : L} (oa : o a = 0) (ha : a ∈ A.sd T)
    (h : Oe A o (T, a)) : ¬(Tri A T ∧ Tri A (SeventyTwo.flip a T)) := by
  rintro ⟨h1, h2⟩
  have hF := (Arr.mem_sec.1 hT).1
  obtain ⟨w, -, -, -, w4⟩ := Arr.end_of_side hF (Arr.mem_cn.2 ⟨oV, (Arr.mem_sec.1 hT).2⟩) ha oa
  refine Arr.not_two_tri H hF h1 ha (fun v hv va => ?_) h2
  obtain ⟨u, u1, u2, u3, u4⟩ := h
  rcases w4 v hv va with e | e
  · rw [e]; exact ho
  · rw [e, ← (w4 u u1 u3).resolve_left u2]; exact u4

/-- The four sectors at an ordinary vertex. -/
theorem four_sectors {o : Sg L} (oV : o ∈ A.V) (ho : Arr.Od o) : ∃ a b T, a ≠ b ∧ o a = 0 ∧ o b = 0 ∧ (∀ x, o x = 0 → x = a ∨ x = b) ∧
    (∀ S ∈ A.sec o, a ∈ A.sd S ∧ b ∈ A.sd S ∧ SeventyTwo.flip a S ∈ A.sec o ∧ SeventyTwo.flip b S ∈ A.sec o) ∧ T ∈ A.sec o ∧
    ∀ f : Sg L → ℕ, ∑ S ∈ A.sec o, f S = f T + f (SeventyTwo.flip a T) + f (SeventyTwo.flip b (SeventyTwo.flip a T)) + f (SeventyTwo.flip b T) := by
  obtain ⟨a, b, hab, e⟩ := card_eq_two.1 ho
  have oa : o a = 0 := mem_zer.1 (by rw [e]; simp)
  have ob : o b = 0 := mem_zer.1 (by rw [e]; simp)
  have c4 := Arr.card_sec oV
  rw [ho] at c4
  obtain ⟨T, hT⟩ := card_pos.1 (by omega : 0 < (A.sec o).card)
  have sd : ∀ S ∈ A.sec o, a ∈ A.sd S ∧ b ∈ A.sd S ∧ SeventyTwo.flip a S ∈ A.sec o ∧ SeventyTwo.flip b S ∈ A.sec o := fun S hS => by
    obtain ⟨h1, h2⟩ := Arr.mem_sec.1 hS
    have hc := Arr.mem_cn.2 ⟨oV, h2⟩
    have ha := Arr.od_lines h1 hc ho oa
    have hb := Arr.od_lines h1 hc ho ob
    exact ⟨ha, hb, Arr.mem_sec.2 ⟨Arr.mem_sd.1 ha, h2.flip oa⟩, Arr.mem_sec.2 ⟨Arr.mem_sd.1 hb, h2.flip ob⟩⟩
  refine ⟨a, b, T, hab, oa, ob, fun x hx => Arr.od_two ho hab oa ob hx, sd, hT, fun f => ?_⟩
  have h2 := (sd T hT).2.2.1
  have h4 := (sd T hT).2.2.2
  have h3 := (sd _ h2).2.2.2
  have nz := fun S (hS : S ∈ A.sec o) i => neg_ne (A.F_ne S (Arr.mem_sec.1 hS).1 i)
  have n12 : T ≠ SeventyTwo.flip a T := fun k => nz T hT a (by conv_rhs => rw [k, flip_same])
  have n14 : T ≠ SeventyTwo.flip b T := fun k => nz T hT b (by conv_rhs => rw [k, flip_same])
  have n13 : T ≠ SeventyTwo.flip b (SeventyTwo.flip a T) := fun k => nz T hT b (by conv_rhs => rw [k, flip_same, flip_ne hab.symm])
  have n23 : SeventyTwo.flip a T ≠ SeventyTwo.flip b (SeventyTwo.flip a T) := fun k => nz _ h2 b (by conv_rhs => rw [k, flip_same])
  have n24 : SeventyTwo.flip a T ≠ SeventyTwo.flip b T := fun k => nz T hT b (by
    conv_rhs => rw [← flip_ne hab.symm T, k, flip_same])
  have n34 : SeventyTwo.flip b (SeventyTwo.flip a T) ≠ SeventyTwo.flip b T := fun k => nz T hT a (by
    have := congrFun k a
    rw [flip_ne hab, flip_ne hab, flip_same] at this; exact this)
  have c : ({T, SeventyTwo.flip a T, SeventyTwo.flip b (SeventyTwo.flip a T), SeventyTwo.flip b T} : Finset (Sg L)).card = 4 := by
    rw [card_insert_of_notMem (by simp [n12, n13, n14]), card_insert_of_notMem (by simp [n23, n24]), card_pair n34]
  have es : ({T, SeventyTwo.flip a T, SeventyTwo.flip b (SeventyTwo.flip a T), SeventyTwo.flip b T} : Finset (Sg L)) = A.sec o := by
    refine eq_of_subset_of_card_le (fun S hS => ?_) (by omega)
    simp only [mem_insert, mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl <;> assumption
  rw [← es, sum_insert (by simp [n12, n13, n14]), sum_insert (by simp [n23, n24]), sum_pair n34]
  ring

/-- Sums over the pairs (sector, edge) at an ordinary vertex. -/
theorem darts_od {o : Sg L} {a b : L} (hab : a ≠ b) (oa : o a = 0) (ob : o b = 0) (two : ∀ x, o x = 0 → x = a ∨ x = b)
    (sd : ∀ S ∈ A.sec o, a ∈ A.sd S ∧ b ∈ A.sd S) (P : Sg L × L → Prop) [DecidablePred P] :
    ((darts A o).filter P).card = ∑ S ∈ A.sec o, ((if P (S, a) then 1 else 0) + if P (S, b) then 1 else 0) := by
  unfold darts
  rw [filter_filter, card_filter, sum_product]
  refine sum_congr rfl fun S hS => ?_
  rw [← sum_subset (subset_univ ({a, b} : Finset L)), sum_pair hab]
  · simp [(sd S hS).1, (sd S hS).2, oa, ob]
  · intro x _ hx
    refine ite_eq_right fun k => hx ?_
    rcases two x k.1.2 with h | h <;> simp [h]

set_option maxHeartbeats 2000000 in
/-- **The count at an ordinary vertex**: (7), twice. -/
theorem ordinary_vertex (H : A.Heavy2) {g : Sg L → Sg L → ℕ} (hg : ∀ T ∈ A.F, A.Quad T → Pays A T (g T)) {o : Sg L} (oV : o ∈ A.V)
    (ho : Arr.Od o) : K2' A o + 2 * L1' A o + 2 * al A g o + 4 * bt A o ≤ 8 := by
  obtain ⟨a, b, T1, hab, oa, ob, two, sd, h1, sum4⟩ := four_sectors oV ho
  have h2 := (sd T1 h1).2.2.1
  have h4 := (sd T1 h1).2.2.2
  have h3 := (sd _ h2).2.2.2
  have ff : ∀ c (S : Sg L), SeventyTwo.flip c (SeventyTwo.flip c S) = S := SeventyTwo.flip_flip
  have e41 : SeventyTwo.flip a (SeventyTwo.flip b (SeventyTwo.flip a T1)) = SeventyTwo.flip b T1 := by rw [flip_comm a b, ff]
  have e43 : SeventyTwo.flip a (SeventyTwo.flip b T1) = SeventyTwo.flip b (SeventyTwo.flip a T1) := flip_comm a b T1
  set T2 := SeventyTwo.flip a T1 with d2
  set T4 := SeventyTwo.flip b T1 with d4
  set T3 := SeventyTwo.flip b T2 with d3
  have e21 : SeventyTwo.flip a T2 = T1 := ff a T1
  have e32 : SeventyTwo.flip b T3 = T2 := ff b T2
  have e14 : SeventyTwo.flip b T4 = T1 := ff b T1
  have Fm := fun S (hS : S ∈ A.sec o) => (Arr.mem_sec.1 hS).1
  have Cm := fun S (hS : S ∈ A.sec o) => Arr.mem_cn.2 ⟨oV, (Arr.mem_sec.1 hS).2⟩
  have sg1 : ∀ S c, Oe A o (SeventyTwo.flip c S, c) ↔ Oe A o (S, c) := fun S c => oe_sig (S, c)
  have y := fun S (hS : S ∈ A.sec o) => yy_iff ho (Fm S hS) (Cm S hS)
  have y' : ∀ S ∈ A.sec o, (YY A S ↔ (Tri A S ∧ ¬Oe A o (S, a)) ∧ ¬Oe A o (S, b)) := fun S hS => by
    rw [y S hS, and_assoc]
    refine and_congr_right fun _ => ⟨fun h => ⟨h a oa, h b ob⟩, fun h x hx => ?_⟩
    rcases two x hx with rfl | rfl
    exacts [h.1, h.2]
  -- neighbours across the edges
  have q2 : Oe A o (T2, a) ↔ Oe A o (T1, a) := sg1 T1 a
  have q3 : Oe A o (T3, b) ↔ Oe A o (T2, b) := sg1 T2 b
  have q4 : Oe A o (T4, b) ↔ Oe A o (T1, b) := sg1 T1 b
  have q5 : Oe A o (T4, a) ↔ Oe A o (T3, a) := by rw [← e41]; exact sg1 T3 a
  have oo := fun S hS c (oc : o c = 0) hc => oo_edge H oV ho (T := S) hS oc hc
  have o1 := oo T1 h1 a oa (sd _ h1).1
  have o2 := oo T3 h3 a oa (sd _ h3).1
  have o3 := oo T1 h1 b ob (sd _ h1).2.1
  have o4 := oo T2 h2 b ob (sd _ h2).2.1
  rw [← d2] at o1
  rw [e41] at o2
  rw [← d4] at o3
  rw [← d3] at o4
  have rr := fun S hS => rq_end oV (T := S) hS hab oa ob (sd S hS).1 (sd S hS).2.1
  have rt : ∀ S, RQ A S → ¬Tri A S := fun S h k => by have := h.1; unfold Tri at k; omega
  have r1 := rr T1 h1
  have r2 := rr T2 h2
  have r3 := rr T3 h3
  have r4 := rr T4 h4
  -- the quadrilaterals
  have al4 : al A g o = (if A.Quad T1 then g T1 o else 0) + (if A.Quad T2 then g T2 o else 0) + (if A.Quad T3 then g T3 o else 0) +
      if A.Quad T4 then g T4 o else 0 := sum4 _
  have qo : ∀ S ∈ A.sec o, A.Quad S → Oe A o (S, a) ∧ Oe A o (S, b) ∧ ¬Tri A S := fun S hS hQ => by
    refine ⟨?_, ?_, fun k => by have := hQ.1; unfold Tri at k; omega⟩
    · obtain ⟨w, w1, -, -, w4⟩ := end_of oV (mem_darts_of hS (sd S hS).1 oa); exact w4.2 (hQ.2 w w1)
    · obtain ⟨w, w1, -, -, w4⟩ := end_of oV (mem_darts_of hS (sd S hS).2.1 ob); exact w4.2 (hQ.2 w w1)
  have gle : ∀ S ∈ A.sec o, (if A.Quad S then g S o else 0) ≤ 2 * N (decide (((((¬Tri A S) ∧ Oe A o (S, a)) ∧ Oe A o (S, b)) ∧
      ¬Tri A (SeventyTwo.flip a S)) ∧ ¬Tri A (SeventyTwo.flip b S))) := fun S hS => by
    by_cases hQ : A.Quad S
    · rw [ite_eq_left hQ]
      have P := hg S (Fm S hS) hQ
      obtain ⟨k1, k2, k3⟩ := qo S hS hQ
      rcases Nat.eq_zero_or_pos (g S o) with k | k
      · omega
      · have e := P.elig o (Cm S hS) k
        have : N (decide (((((¬Tri A S) ∧ Oe A o (S, a)) ∧ Oe A o (S, b)) ∧ ¬Tri A (SeventyTwo.flip a S)) ∧ ¬Tri A (SeventyTwo.flip b S))) = 1 := by
          unfold N; rw [decide_eq_true ⟨⟨⟨⟨k3, k1⟩, k2⟩, e a oa⟩, e b ob⟩]; rfl
        rw [this]; exact P.le o
    · rw [ite_eq_right hQ]; exact Nat.zero_le _
  have alA : al A g o ≤ if (decide (Tri A T1) || decide (Tri A T2) || decide (Tri A T3) || decide (Tri A T4)) then
      2 * (N (!decide (Tri A T1) && decide (Oe A o (T1, a)) && decide (Oe A o (T1, b)) && !decide (Tri A T2) && !decide (Tri A T4)) +
        N (!decide (Tri A T2) && decide (Oe A o (T1, a)) && decide (Oe A o (T2, b)) && !decide (Tri A T1) && !decide (Tri A T3)) +
        N (!decide (Tri A T3) && decide (Oe A o (T3, a)) && decide (Oe A o (T2, b)) && !decide (Tri A T2) && !decide (Tri A T4)) +
        N (!decide (Tri A T4) && decide (Oe A o (T3, a)) && decide (Oe A o (T1, b)) && !decide (Tri A T1) && !decide (Tri A T3))) else 4 := by
    split_ifs with hh
    · have g1 := gle T1 h1
      have g2 := gle T2 h2
      have g3 := gle T3 h3
      have g4 := gle T4 h4
      rw [← d2, ← d4] at g1
      rw [e21, ← d3, q2] at g2
      rw [e41, e32, q3] at g3
      rw [e43, e14, q4, q5] at g4
      simp only [Bool.decide_and, decide_not] at g1 g2 g3 g4
      have c3 : ∀ u v w x y : Bool, (u && v && w && x && y) = (u && v && w && y && x) := by decide
      rw [c3] at g3 g4
      rw [al4]
      omega
    · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hh
      obtain ⟨⟨⟨t1, t2⟩, t3⟩, t4⟩ := hh
      let z : Sg L → Prop := fun S => (¬Mk A (SeventyTwo.flip a S) a ∨ ¬Mk A (SeventyTwo.flip b S) b) ∧ ¬TN2 A (SeventyTwo.flip a S) ∧
        ¬TN2 A (SeventyTwo.flip b S)
      have gm1 : ∀ S ∈ A.sec o, ¬Tri A (SeventyTwo.flip a (SeventyTwo.flip b S)) → (if A.Quad S then g S o else 0) ≤
          gm (decide (Mk A S a)) (decide (Mk A S b)) (decide (z S)) := fun S hS no => by
        by_cases hQ : A.Quad S
        swap
        · rw [ite_eq_right hQ]; exact Nat.zero_le _
        rw [ite_eq_left hQ]
        have P := hg S (Fm S hS) hQ
        have le := P.le o
        have : g S o = 0 ∨ g S o = 1 ∨ g S o = 2 := by omega
        rcases this with k | k | k <;> rw [k]
        · exact Nat.zero_le _
        · have key : Mk A S a ∨ Mk A S b ∨ z S := by
            rcases P.one o (Cm S hS) k with ⟨x, hx, m⟩ | ⟨⟨x, hx, m⟩, tn⟩
            · rcases two x hx with rfl | rfl
              exacts [Or.inl m, Or.inr (Or.inl m)]
            · refine Or.inr (Or.inr ⟨?_, tn a (sd S hS).1, tn b (sd S hS).2.1⟩)
              rcases two x hx with rfl | rfl
              exacts [Or.inl m, Or.inr m]
          unfold gm
          by_cases m1 : Mk A S a <;> by_cases m2 : Mk A S b <;> by_cases m3 : z S <;> simp_all
        · have key : Mk A S a ∧ Mk A S b := by
            rcases P.two o (Cm S hS) k with m | ⟨x, y, xy, hx, hy, t⟩
            · exact ⟨m a oa, m b ob⟩
            · exfalso
              rcases two x hx with rfl | rfl <;> rcases two y hy with rfl | rfl
              · exact xy rfl
              · exact no t
              · rw [flip_comm] at t; exact no t
              · exact xy rfl
          unfold gm; simp [key.1, key.2]
      have g1 := gm1 T1 h1 (by rw [← d4, e43]; exact t3)
      have g2 := gm1 T2 h2 (by rw [← d3, e41]; exact t4)
      have g3 := gm1 T3 h3 (by rw [e32, e21]; exact t1)
      have g4 := gm1 T4 h4 (by rw [e14]; exact t2)
      have u1 := mark_two H (Fm T1 h1) (c := a)
      have u2 := mark_two H (Fm T3 h3) (c := a)
      have u3 := mark_two H (Fm T2 h2) (c := b)
      have u4 := mark_two H (Fm T1 h1) (c := b)
      rw [e41] at u2
      have mb := fun S hS => mk_both (A := A) (Fm S hS) hab
      have fq := four_quads (decide (Mk A T1 a)) (decide (Mk A T1 b)) (decide (z T1)) (decide (Mk A T2 a)) (decide (Mk A T2 b)) (decide (z T2))
        (decide (Mk A T3 a)) (decide (Mk A T3 b)) (decide (z T3)) (decide (Mk A T4 a)) (decide (Mk A T4 b)) (decide (z T4))
      have b1 := mb T1 h1
      have b2 := mb T2 h2
      have b3 := mb T3 h3
      have b4 := mb T4 h4
      have z1 : z T1 → (¬Mk A T2 a ∨ ¬Mk A T4 b) ∧ ¬TN2 A T2 ∧ ¬TN2 A T4 := id
      have z2 : z T2 → (¬Mk A T1 a ∨ ¬Mk A T3 b) ∧ ¬TN2 A T1 ∧ ¬TN2 A T3 := fun h => by
        have h : _ ∧ _ ∧ _ := h; rwa [e21] at h
      have z3 : z T3 → (¬Mk A T4 a ∨ ¬Mk A T2 b) ∧ ¬TN2 A T4 ∧ ¬TN2 A T2 := fun h => by
        have h : _ ∧ _ ∧ _ := h; rwa [e41, e32] at h
      have z4 : z T4 → (¬Mk A T3 a ∨ ¬Mk A T1 b) ∧ ¬TN2 A T3 ∧ ¬TN2 A T1 := fun h => by
        have h : _ ∧ _ ∧ _ := h; rwa [e43, e14] at h
      rw [al4]
      refine le_trans (add_le_add (add_le_add (add_le_add g1 g2) g3) g4) (fq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      all_goals simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_false_iff_not]
      · exact not_and_or.1 fun h => u1 h.1 h.2
      · exact not_and_or.1 fun h => u2 h.1 h.2
      · exact not_and_or.1 fun h => u3 h.1 h.2
      · exact not_and_or.1 fun h => u4 h.1 h.2
      · by_cases h : z T1
        · exact Or.inr ⟨⟨(z1 h).1, not_and_or.1 fun k => (z1 h).2.1 (b2 k.1 k.2)⟩, not_and_or.1 fun k => (z1 h).2.2 (b4 k.1 k.2)⟩
        · exact Or.inl h
      · by_cases h : z T2
        · exact Or.inr ⟨⟨(z2 h).1, not_and_or.1 fun k => (z2 h).2.1 (b1 k.1 k.2)⟩, not_and_or.1 fun k => (z2 h).2.2 (b3 k.1 k.2)⟩
        · exact Or.inl h
      · by_cases h : z T3
        · exact Or.inr ⟨⟨(z3 h).1, not_and_or.1 fun k => (z3 h).2.1 (b4 k.1 k.2)⟩, not_and_or.1 fun k => (z3 h).2.2 (b2 k.1 k.2)⟩
        · exact Or.inl h
      · by_cases h : z T4
        · exact Or.inr ⟨⟨(z4 h).1, not_and_or.1 fun k => (z4 h).2.1 (b3 k.1 k.2)⟩, not_and_or.1 fun k => (z4 h).2.2 (b1 k.1 k.2)⟩
        · exact Or.inl h
  -- the sums
  have K4 := darts_od hab oa ob two (fun S hS => ⟨(sd S hS).1, (sd S hS).2.1⟩) fun d => ¬Oe A o d ∧ YY A d.1 ∧ YY A (sig d).1
  have L4 := darts_od hab oa ob two (fun S hS => ⟨(sd S hS).1, (sd S hS).2.1⟩) fun d => ¬Oe A o d ∧ YY A d.1 ∧ RQ A (sig d).1
  have B4 := card_filter (fun T => Tri A T ∧ ¬YY A T) (A.sec o)
  rw [sum4] at K4 L4 B4
  simp only [sig, ← d2, ← d4, e21, ← d3, e32, e41, e43, e14, q2, q3, q4, q5, y' T1 h1, y' T2 h2, y' T3 h3, y' T4 h4, N_if, Bool.decide_and,
    decide_not] at K4 L4 B4
  have fin := corners (decide (Oe A o (T1, a))) (decide (Oe A o (T3, a))) (decide (Oe A o (T1, b))) (decide (Oe A o (T2, b)))
    (decide (Tri A T1)) (decide (Tri A T2)) (decide (Tri A T3)) (decide (Tri A T4))
    (decide (RQ A T1)) (decide (RQ A T2)) (decide (RQ A T3)) (decide (RQ A T4))
  have t1 := rt T1
  have t2 := rt T2
  have t3 := rt T3
  have t4 := rt T4
  rw [q2] at r2
  rw [q3] at r3
  rw [q4, q5] at r4
  have fin := fin ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have K5 : K2' A o = _ := K4
    have L5 : L1' A o = _ := L4
    have B5 : bt A o = _ := B4
    rw [K5, L5, B5]
    refine le_trans (add_le_add (add_le_add (add_le_add (le_of_eq ?_) (le_of_eq ?_)) (Nat.mul_le_mul_left 2 alA)) (le_of_eq ?_)) fin
    · generalize decide (Oe A o (T1, a)) = p
      generalize decide (Oe A o (T3, a)) = q
      generalize decide (Oe A o (T1, b)) = r
      generalize decide (Oe A o (T2, b)) = s
      generalize decide (Tri A T1) = t1
      generalize decide (Tri A T2) = t2
      generalize decide (Tri A T3) = t3
      generalize decide (Tri A T4) = t4
      clear * -
      revert p q r s t1 t2 t3 t4; decide +kernel
    · generalize decide (Oe A o (T1, a)) = p
      generalize decide (Oe A o (T3, a)) = q
      generalize decide (Oe A o (T1, b)) = r
      generalize decide (Oe A o (T2, b)) = s
      generalize decide (Tri A T1) = t1
      generalize decide (Tri A T2) = t2
      generalize decide (Tri A T3) = t3
      generalize decide (Tri A T4) = t4
      generalize decide (RQ A T1) = c1
      generalize decide (RQ A T2) = c2
      generalize decide (RQ A T3) = c3
      generalize decide (RQ A T4) = c4
      clear * -
      revert p q r s t1 t2 t3 t4 c1 c2 c3 c4; decide +kernel
    · rfl
  all_goals simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_false_iff_not, decide_eq_true_eq]
  · clear * - o1; tauto
  · clear * - o2; tauto
  · clear * - o3; tauto
  · clear * - o4; tauto
  · clear * - r1 t1; tauto
  · clear * - r2 t2; tauto
  · clear * - r3 t3; tauto
  · clear * - r4 t4; tauto

end SeventyFive
