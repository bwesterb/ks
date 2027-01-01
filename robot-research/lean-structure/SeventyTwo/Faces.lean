import SeventyTwo.Walk

/-!
# Counting the faces (104b (3), 104c (3))
-/

open Finset
namespace SeventyTwo
namespace Arr
variable {L : Type*} [Fintype L] [DecidableEq L] {A : Arr L}

/-- Number of corners on at least three lines. -/
def hv (A : Arr L) (T : Sg L) : ℕ := ((A.cn T).filter fun v => ¬Od v).card
/-- Number of ordinary corners. -/
def oc (A : Arr L) (T : Sg L) : ℕ := ((A.cn T).filter fun v => Od v).card
/-- Number of sides with ordinary ends. -/
def oe (A : Arr L) (T : Sg L) : ℕ := ((A.sd T).filter fun a => A.OdSide T a).card
/-- Those with a triangle behind. -/
def tt (A : Arr L) (T : Sg L) : ℕ :=
  ((A.sd T).filter fun a => A.OdSide T a ∧ (A.sd (flip a T)).card = 3).card
/-- Those with another face behind. -/
def ss (A : Arr L) (T : Sg L) : ℕ :=
  ((A.sd T).filter fun a => A.OdSide T a ∧ (A.sd (flip a T)).card ≠ 3).card
/-- No ordinary corner. -/
def AllHv (A : Arr L) (T : Sg L) : Prop := ∀ v ∈ A.cn T, ¬Od v
instance (T : Sg L) : Decidable (A.AllHv T) := by unfold AllHv; infer_instance
/-- A pentagon with ordinary corners only and a triangle behind every side. -/
def Pent (A : Arr L) (T : Sg L) : Prop :=
  (A.sd T).card = 5 ∧ A.AllOd T ∧ ∀ a ∈ A.sd T, (A.sd (flip a T)).card = 3
instance (T : Sg L) : Decidable (A.Pent T) := by unfold Pent; infer_instance

theorem oc_add_hv {T : Sg L} (hT : T ∈ A.F) : oc A T + hv A T = (A.sd T).card := by
  rw [oc, hv, card_filter_add_card_filter_not, card_cn hT]

theorem tt_add_ss (T : Sg L) : tt A T + ss A T = oe A T := by
  rw [tt, ss, oe, ← card_filter_add_card_filter_not (s := (A.sd T).filter fun a => A.OdSide T a)
    (fun a => (A.sd (flip a T)).card = 3), filter_filter, filter_filter]

theorem card_lines_at {T v : Sg L} (hT : T ∈ A.F) (hv : v ∈ A.cn T) :
    ((A.sd T).filter fun a => v a = 0).card = 2 := by
  rw [← A.sides_at T hT v (mem_cn.1 hv).1 (mem_cn.1 hv).2, sd, filter_filter]

theorem card_ends_of {T : Sg L} {a : L} (hT : T ∈ A.F) (ha : a ∈ A.sd T) :
    ((A.cn T).filter fun v => v a = 0).card = 2 := by
  rw [← A.ends_of T hT a (mem_sd.1 ha), cn, filter_filter]

theorem oe_le_oc {T : Sg L} (hT : T ∈ A.F) : oe A T ≤ oc A T := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (A.sd T).filter fun a => A.OdSide T a) (t := (A.cn T).filter fun v => Od v)
    (fun a v => v a = 0)
  have h1 : ∀ a ∈ (A.sd T).filter (fun a => A.OdSide T a), (bipartiteAbove (fun a v => v a = 0)
      ((A.cn T).filter fun v => Od v) a).card = 2 := by
    intro a ha
    rw [mem_filter] at ha
    rw [← card_ends_of hT ha.1, bipartiteAbove, filter_filter]
    congr 1; ext v; simp only [mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ha.2 v h.1 h.2, h.2⟩⟩
  have h2 : ∀ v ∈ (A.cn T).filter (fun v => Od v), (bipartiteBelow (fun a v => v a = 0)
      ((A.sd T).filter fun a => A.OdSide T a) v).card ≤ 2 := by
    intro v hv
    rw [mem_filter] at hv
    rw [← card_lines_at hT hv.1, bipartiteBelow, filter_filter]
    apply card_le_card; intro a; simp only [mem_filter]; tauto
  have h3 := sum_le_sum h2
  rw [← h, sum_congr rfl h1] at h3
  simp only [sum_const, smul_eq_mul] at h3
  rw [oe, oc]; omega

theorem oe_le_sub {T : Sg L} (hT : T ∈ A.F) (h : 0 < hv A T) : oe A T + 2 ≤ (A.sd T).card := by
  obtain ⟨v, hv⟩ := card_pos.1 h
  rw [mem_filter] at hv
  rw [oe, ← card_lines_at hT hv.1, ← card_union_of_disjoint]
  · exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  · rw [disjoint_filter]; intro a _ h1 h2; exact hv.2 (h1 v hv.1 h2)

theorem hv_zero {T : Sg L} : hv A T = 0 ↔ A.AllOd T := by
  simp [hv, AllOd, card_eq_zero, filter_eq_empty_iff]

theorem oe_all {T : Sg L} (h : A.AllOd T) : oe A T = (A.sd T).card := by
  rw [oe, filter_true_of_mem]; intro a _ v hv _; exact h v hv

/-- The corners and sides of a triangle. -/
theorem tri_struct {T : Sg L} (hT : T ∈ A.F) (h3 : (A.sd T).card = 3) {a : L} (ha : a ∈ A.sd T) :
    ∃ v w u b c, v ≠ w ∧ v ≠ u ∧ w ≠ u ∧ b ≠ a ∧ c ≠ a ∧ b ≠ c ∧ A.cn T = {v, w, u} ∧
      A.sd T = {a, b, c} ∧ v a = 0 ∧ v b = 0 ∧ v c ≠ 0 ∧ w a = 0 ∧ w c = 0 ∧ w b ≠ 0 ∧
      u b = 0 ∧ u c = 0 ∧ u a ≠ 0 := by
  obtain ⟨v, hv, w, hw, b, hb, c, hc, hvw, hba, hca, hbc, va, vb, wa, wc, h1, h2, h3'⟩ :=
    side_data hT ha
  obtain ⟨-, u, hu, ub, uc⟩ := tri_adj hT h3 hb hc hbc
  have vc : v c ≠ 0 := fun h => (h2 c hc h).elim hca fun e => hbc e.symm
  have wb : w b ≠ 0 := fun h => (h3' b hb h).elim hba hbc
  have hvu : v ≠ u := by rintro rfl; exact vc uc
  have hwu : w ≠ u := by rintro rfl; exact wb ub
  have ua : u a ≠ 0 := fun h => (h1 u hu h).elim (fun e => hvu e.symm) fun e => hwu e.symm
  refine ⟨v, w, u, b, c, hvw, hvu, hwu, hba, hca, hbc, ?_, ?_, va, vb, vc, wa, wc, wb, ub, uc, ua⟩
  · refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro x; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl) <;> assumption
    · rw [card_cn hT, h3, card_eq_three.2 ⟨v, w, u, hvw, hvu, hwu, rfl⟩]
  · refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro x; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl) <;> assumption
    · rw [h3, card_eq_three.2 ⟨a, b, c, hba.symm, hca.symm, hbc, rfl⟩]

/-- A triangle has one more ordinary corner than ordinary sides, except when all corners are of
the same kind: then as many. -/
theorem tri_count {T : Sg L} (hT : T ∈ A.F) (h3 : (A.sd T).card = 3) :
    oc A T + (if A.AllOd T then 1 else 0) + (if A.AllHv T then 1 else 0) = 1 + oe A T := by
  obtain ⟨a, ha⟩ := A.F_side T hT
  obtain ⟨v, w, u, b, c, hvw, hvu, hwu, hba, hca, hbc, hcn, hsd, va, vb, vc, wa, wc, wb, ub, uc, ua⟩
    := tri_struct hT h3 (mem_sd.2 ha)
  have ea : A.OdSide T a ↔ Od v ∧ Od w := by simp [OdSide, hcn, va, wa, ua]
  have eb : A.OdSide T b ↔ Od v ∧ Od u := by simp [OdSide, hcn, vb, wb, ub]
  have ec : A.OdSide T c ↔ Od w ∧ Od u := by simp [OdSide, hcn, vc, wc, uc]
  have f1 : A.AllOd T ↔ Od v ∧ Od w ∧ Od u := by simp [AllOd, hcn]
  have f2 : A.AllHv T ↔ ¬Od v ∧ ¬Od w ∧ ¬Od u := by simp [AllHv, hcn]
  rw [oc, oe, hcn, hsd]
  simp only [f1, f2, filter_insert, filter_singleton, ea, eb, ec]
  by_cases h1 : Od v <;> by_cases h2 : Od w <;> by_cases h3 : Od u <;>
    simp [h1, h2, h3, hvw, hvu, hwu, hba.symm, hca.symm, hbc]

/-! ### Sums over all faces -/

theorem sum_pairs {α β : Type*} [Fintype β] (F : Finset α) (P : α → Prop) [DecidablePred P]
    (R : α → β → Prop) [∀ a, DecidablePred (R a)]
    [DecidablePred fun p : α × β => P p.1 ∧ R p.1 p.2] :
    ((F ×ˢ univ).filter fun p : α × β => P p.1 ∧ R p.1 p.2).card =
      ∑ T ∈ F, if P T then (univ.filter (R T)).card else 0 := by
  rw [card_filter, sum_product]
  refine sum_congr rfl fun T _ => ?_
  by_cases h : P T
  · rw [ite_eq_left h, card_filter]
    exact sum_congr rfl fun x _ => by simp [h]
  · rw [ite_eq_right h]; exact sum_eq_zero fun x _ => ite_eq_right fun k => h k.1

/-- Every ordinary side of a triangle is one of a face that is no triangle. -/
theorem sum_oe_le (H : A.Heavy2) :
    ∑ T ∈ A.F, (if (A.sd T).card = 3 then oe A T else 0) ≤
      ∑ T ∈ A.F, if (A.sd T).card ≠ 3 then tt A T else 0 := by
  have e1 : ∀ T, oe A T = (univ.filter fun a => a ∈ A.sd T ∧ A.OdSide T a).card := by
    intro T; rw [oe]; congr 1; ext a; simp
  have e2 : ∀ T, tt A T = (univ.filter fun a => a ∈ A.sd T ∧ A.OdSide T a ∧
      (A.sd (flip a T)).card = 3).card := by
    intro T; rw [tt]; congr 1; ext a; simp
  simp only [e1, e2]
  rw [← sum_pairs A.F (fun T => (A.sd T).card = 3) (fun T a => a ∈ A.sd T ∧ A.OdSide T a),
    ← sum_pairs A.F (fun T => (A.sd T).card ≠ 3) (fun T a => a ∈ A.sd T ∧ A.OdSide T a ∧
      (A.sd (flip a T)).card = 3)]
  apply card_le_card_of_injOn fun p => (flip p.2 p.1, p.2)
  · rintro ⟨T, a⟩ hp
    simp only [coe_filter, mem_product, mem_univ, and_true, Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hp
    refine ⟨mem_sd.1 h3, not_two_tri H h1 h2 h3 h4, mem_sd_flip h1 a, ?_, by rwa [flip_flip]⟩
    intro v hv va
    refine h4 v (mem_cn.2 ⟨(mem_cn.1 hv).1, ?_⟩) va
    have := (mem_cn.1 hv).2.flip va; rwa [flip_flip] at this
  · rintro ⟨T, a⟩ - ⟨T', a'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have := congrArg (flip a) h1
    rw [flip_flip, flip_flip] at this; rw [this]

theorem sum_strips (H : A.Heavy2) :
    ∑ T ∈ A.F, (if A.Quad T then tt A T else 0) ≤
      ∑ T ∈ A.F, if (A.sd T).card ≠ 3 ∧ ¬A.Quad T then ss A T else 0 := by
  have e1 : ∀ T, (if A.Quad T then tt A T else 0) = if A.Quad T then
      (univ.filter fun a => a ∈ A.sd T ∧ (A.sd (flip a T)).card = 3).card else 0 := by
    intro T
    by_cases h : A.Quad T
    · simp only [h, ite_true]; rw [tt]; congr 1; ext a; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun k => ⟨k.1, k.2.2⟩, fun k => ⟨k.1, fun v hv _ => h.2 v hv, k.2⟩⟩
    · simp [h]
  have e2 : ∀ T, ss A T = (univ.filter fun a => a ∈ A.sd T ∧ A.OdSide T a ∧
      (A.sd (flip a T)).card ≠ 3).card := by
    intro T; rw [ss]; congr 1; ext a; simp
  simp only [e1, e2]
  rw [← sum_pairs A.F (fun T => A.Quad T) (fun T a => a ∈ A.sd T ∧ (A.sd (flip a T)).card = 3),
    ← sum_pairs A.F (fun T => (A.sd T).card ≠ 3 ∧ ¬A.Quad T) (fun T a => a ∈ A.sd T ∧
      A.OdSide T a ∧ (A.sd (flip a T)).card ≠ 3)]
  simpa only [and_assoc] using strips H

/-- The contribution of one face to 104c (3). -/
theorem local_bound (H : A.Heavy2) {T : Sg L} (hT : T ∈ A.F) :
    (0 : ℤ) ≤ (5 + 21 * ((A.sd T).card - 3) - 5 * oc A T)
      + 5 * (if (A.sd T).card = 3 then oe A T else 0 : ℕ)
      - 5 * (if (A.sd T).card ≠ 3 then tt A T else 0 : ℕ)
      + 2 * (if A.Quad T then tt A T else 0 : ℕ)
      - 2 * (if (A.sd T).card ≠ 3 ∧ ¬A.Quad T then ss A T else 0 : ℕ)
      + 3 * (if A.Pent T then 1 else 0 : ℕ)
      - 5 * (if (A.sd T).card = 3 ∧ A.AllOd T then 1 else 0 : ℕ)
      - 5 * (if (A.sd T).card = 3 ∧ A.AllHv T then 1 else 0 : ℕ)
      - (if (A.sd T).card ≠ 3 then hv A T else 0 : ℕ) := by
  have h3 := three_le hT
  have e1 := oc_add_hv hT
  have e2 := tt_add_ss (A := A) T
  have e3 := oe_le_oc hT
  by_cases c3 : (A.sd T).card = 3
  · have e := tri_count hT c3
    have hQ : ¬A.Quad T := fun h => by have := h.1; omega
    have hP : ¬A.Pent T := fun h => by have := h.1; omega
    simp only [c3, hQ, hP, ite_true, ite_false, true_and, ne_eq, not_true, false_and]
    split_ifs at e ⊢ <;> push_cast <;> omega
  simp only [c3, ite_false, false_and, ne_eq, not_false_eq_true, ite_true, true_and]
  by_cases hQ : A.Quad T
  · have hP : ¬A.Pent T := fun h => by have := h.1; have := hQ.1; omega
    have h0 := hv_zero.2 hQ.2
    have h4 := hQ.1
    have t2 : tt A T ≤ 2 := by
      refine le_trans (card_le_card ?_) (quad_le_two H hT hQ)
      intro a; simp only [mem_filter]; tauto
    simp only [hQ, hP, ite_true, ite_false, not_true]
    push_cast; omega
  simp only [hQ, ite_false, not_false_eq_true, ite_true]
  by_cases h0 : hv A T = 0
  · have hall := hv_zero.1 h0
    have e4 := oe_all hall
    have h4 : (A.sd T).card ≠ 4 := fun h => hQ ⟨h, hall⟩
    by_cases hP : A.Pent T
    · have := hP.1
      simp only [hP, ite_true]; push_cast; omega
    · simp only [hP, ite_false]
      by_cases h5 : (A.sd T).card = 5
      · have : ss A T ≠ 0 := by
          intro hs
          apply hP; refine ⟨h5, hall, fun a ha => ?_⟩
          by_contra hne
          rw [ss, card_eq_zero, filter_eq_empty_iff] at hs
          exact hs ha ⟨fun v hv _ => hall v hv, hne⟩
        push_cast; omega
      · push_cast; omega
  · have e4 := oe_le_sub hT (Nat.pos_of_ne_zero h0)
    have hP : ¬A.Pent T := fun h => h0 (hv_zero.2 h.2.1)
    simp only [hP, ite_false]
    push_cast; omega

/-- Number of pentagons with a triangle behind every side. -/
def nq (A : Arr L) : ℕ := ∑ T ∈ A.F, if A.Pent T then 1 else 0
/-- Number of triangles with three ordinary corners. -/
def m0 (A : Arr L) : ℕ := ∑ T ∈ A.F, if (A.sd T).card = 3 ∧ A.AllOd T then 1 else 0
/-- Number of triangles without ordinary corner. -/
def m3 (A : Arr L) : ℕ := ∑ T ∈ A.F, if (A.sd T).card = 3 ∧ A.AllHv T then 1 else 0
/-- Number of corners on at least three lines, in faces that are no triangles. -/
def sh (A : Arr L) : ℕ := ∑ T ∈ A.F, if (A.sd T).card ≠ 3 then hv A T else 0

/-- **104c (3)**, before the corners are counted at the vertices. -/
theorem faces_bound (H : A.Heavy2) :
    (5 * m0 A + 5 * m3 A + sh A : ℤ) ≤ 5 * A.F.card
      + 21 * ((∑ T ∈ A.F, (A.sd T).card : ℕ) - 3 * A.F.card) - 5 * (∑ T ∈ A.F, oc A T : ℕ)
      + 3 * nq A := by
  have h := sum_nonneg fun T hT => local_bound H (A := A) (T := T) hT
  have a := sum_oe_le H
  have b := sum_strips H
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    ← Nat.cast_sum] at h
  rw [m0, m3, sh, nq]
  push_cast at h a b ⊢
  have a' : (_ : ℤ) ≤ _ := Int.ofNat_le.2 a
  have b' : (_ : ℤ) ≤ _ := Int.ofNat_le.2 b
  push_cast at a' b'
  linarith

/-- `2q ≤ P`. -/
theorem nq_le : (2 * nq A : ℤ) ≤ (∑ T ∈ A.F, (A.sd T).card : ℕ) - 3 * A.F.card := by
  have : ∑ T ∈ A.F, (2 * (if A.Pent T then 1 else 0) + 3) ≤ ∑ T ∈ A.F, (A.sd T).card := by
    refine sum_le_sum fun T hT => ?_
    have := three_le hT
    split_ifs with h
    · rw [h.1]
    · omega
  rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at this
  rw [nq]; zify at this; push_cast; linarith

/-! ### Counting at the vertices -/

/-- The faces at a vertex. -/
def sec (A : Arr L) (v : Sg L) : Finset (Sg L) := A.F.filter fun T => Le v T

theorem mem_sec {v T : Sg L} : T ∈ A.sec v ↔ T ∈ A.F ∧ Le v T := by simp [sec]

/-- Around a vertex on `m` lines there are `2m` faces. -/
theorem card_sec {v : Sg L} (hv : v ∈ A.V) : (A.sec v).card = 2 * (zer v).card := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A.sec v) (t := zer v)
    (fun T a => flip a T ∈ A.F)
  have h1 : ∀ T ∈ A.sec v, (bipartiteAbove (fun T a => flip a T ∈ A.F) (zer v) T).card = 2 := by
    intro T hT
    rw [mem_sec] at hT
    rw [← A.sides_at T hT.1 v hv hT.2]
    congr 1; ext a; simp [bipartiteAbove, zer, and_comm]
  have h2 : ∀ a ∈ zer v, (bipartiteBelow (fun T a => flip a T ∈ A.F) (A.sec v) a).card = 4 := by
    intro a ha
    rw [← A.along v hv a (mem_zer.1 ha)]
    congr 1; ext T; simp [bipartiteBelow, sec, and_assoc]
  rw [sum_congr rfl h1, sum_congr rfl h2] at h
  simp at h; omega

theorem sum_corners (P : Sg L → Prop) [DecidablePred P] :
    ∑ T ∈ A.F, ((A.cn T).filter P).card = ∑ v ∈ A.V.filter P, (A.sec v).card := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A.F) (t := A.V.filter P)
    (fun T v => Le v T)
  refine Eq.trans (sum_congr rfl fun T _ => ?_) (h.trans (sum_congr rfl fun v _ => rfl))
  congr 1; ext v; simp [bipartiteAbove, cn]; tauto

/-- Number of ordinary vertices. -/
def nt (A : Arr L) : ℕ := (A.V.filter fun v => Od v).card

theorem sum_oc : ∑ T ∈ A.F, oc A T = 4 * nt A := by
  rw [show (∑ T ∈ A.F, oc A T) = _ from sum_corners _, sum_congr rfl fun v hv => ?_]
  · rw [sum_const, smul_eq_mul, mul_comm, nt]
  · rw [mem_filter] at hv; rw [card_sec hv.1, hv.2]

theorem sum_hv : ∑ T ∈ A.F, hv A T = ∑ v ∈ A.V.filter (fun v => ¬Od v), 2 * (zer v).card := by
  rw [show (∑ T ∈ A.F, hv A T) = _ from sum_corners _, sum_congr rfl fun v hv => ?_]
  rw [mem_filter] at hv; rw [card_sec hv.1]

theorem sum_sd : ∑ T ∈ A.F, (A.sd T).card =
    4 * nt A + ∑ v ∈ A.V.filter (fun v => ¬Od v), 2 * (zer v).card := by
  rw [← sum_oc, ← sum_hv, ← sum_add_distrib]
  exact sum_congr rfl fun T hT => (oc_add_hv hT).symm

end Arr
end SeventyTwo
