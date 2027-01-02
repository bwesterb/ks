import FrameTree.Main
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Field.Subfield.Basic

/-!
# Reduction to the field with two elements at a frame point (sections 1 and 2)
-/

open Finset FrameTree
namespace DyadicBranches
variable {K : Type*} [Field K] {v : K → ℝ}

/-- Positive value (or zero): the element reduces to zero. -/
def Small (v : K → ℝ) (x : K) : Prop := x = 0 ∨ 0 < v x
/-- The element reduces to one. -/
def One (v : K → ℝ) (x : K) : Prop := Small v (x - 1)

/-- **The residue field of `L` is the field with two elements.** -/
def Two (v : K → ℝ) (L : Subfield K) : Prop := ∀ x ∈ L, Ge v 0 x → Small v x ∨ One v x

section
variable (hv : IsVal v)
include hv

theorem Small.ge {x : K} (h : Small v x) : ∃ k, 0 < k ∧ Ge v k x := by
  rcases h with h | h
  · exact ⟨1, one_pos, Or.inl h⟩
  · exact ⟨v x, h, ge_self x⟩
omit hv in
theorem small_of_ge {k : ℝ} (k0 : 0 < k) {x : K} (h : Ge v k x) : Small v x := h.imp id k0.trans_le
theorem Small.add {x y : K} (h : Small v x) (h' : Small v y) : Small v (x + y) := by
  obtain ⟨k, k0, a⟩ := h.ge hv; obtain ⟨l, l0, b⟩ := h'.ge hv
  exact small_of_ge (lt_min k0 l0) ((a.mono (min_le_left k l)).add hv (b.mono (min_le_right k l)))
theorem Small.neg {x : K} (h : Small v x) : Small v (-x) := by obtain ⟨k, k0, a⟩ := h.ge hv; exact small_of_ge k0 (a.neg hv)
theorem Small.sub {x y : K} (h : Small v x) (h' : Small v y) : Small v (x - y) := by rw [sub_eq_add_neg]; exact h.add hv (h'.neg hv)
theorem Small.mul {x y : K} (h : Small v x) (h' : Ge v 0 y) : Small v (x * y) := by obtain ⟨k, k0, a⟩ := h.ge hv; exact small_of_ge k0 ((a.mul hv h').mono (by linarith))
theorem not_small_one : ¬ Small v 1 := by rintro (h | h); exacts [one_ne_zero h, by rw [hv.one] at h; exact lt_irrefl _ h]
theorem ge_one : Ge v 0 (1 : K) := Or.inr hv.one.ge
theorem Small.of_sq {x : K} (h : Small v (x ^ 2)) : Small v x := by
  by_cases z : x = 0
  · exact Or.inl z
  · right; have := h.resolve_left (pow_ne_zero 2 z); rw [hv.sq z] at this; linarith
theorem One.ge {x : K} (h : One v x) : Ge v 0 x := by
  obtain ⟨k, k0, a⟩ := Small.ge hv h
  have := (a.mono k0.le).add hv (ge_one hv); rwa [sub_add_cancel] at this
theorem ge_of_sq {x : K} (h : Ge v 0 (x ^ 2)) : Ge v 0 x := by
  by_cases z : x = 0
  · exact Or.inl z
  · right; have := h.resolve_left (pow_ne_zero 2 z); rw [hv.sq z] at this; linarith
theorem not_both {x : K} (h : Small v x) (h' : One v x) : False := not_small_one hv (by have := h.sub hv h'; rwa [sub_sub_cancel] at this)

variable {L : Subfield K} (res : Two v L)
include res

theorem small_two : Small v (2 : K) := by
  have g : Ge v 0 (2 : K) := by have := (ge_one hv).add hv (ge_one hv); rwa [one_add_one_eq_two] at this
  refine (res 2 (by rw [← one_add_one_eq_two]; exact L.add_mem L.one_mem L.one_mem) g).resolve_right fun h => not_small_one hv ?_
  have : (2 : K) - 1 = 1 := by ring
  unfold One at h; rwa [this] at h

/-- If the square reduces to one, so does the element. -/
theorem One.of_sq {x : K} (h : One v (x ^ 2)) : One v x := by
  have g : Ge v 0 x := ge_of_sq hv (h.ge hv)
  refine Small.of_sq hv ?_
  have : (x - 1) ^ 2 = (x ^ 2 - 1) - 2 * (x - 1) := by ring
  rw [this]; exact Small.sub hv h ((small_two hv res).mul hv (g.sub hv (ge_one hv)))

/-- Three integral squares with sum one: one of them reduces to one, or all three. -/
theorem three {a b c : K} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (ga : Ge v 0 a) (gb : Ge v 0 b) (gc : Ge v 0 c) (s : a + b + c = 1) :
    (One v a ∧ Small v b ∧ Small v c) ∨ (Small v a ∧ One v b ∧ Small v c) ∨ (Small v a ∧ Small v b ∧ One v c) ∨ (One v a ∧ One v b ∧ One v c) := by
  have t := small_two hv res
  have n := not_small_one hv
  rcases res a ha ga with A | A <;> rcases res b hb gb with B | B <;> rcases res c hc gc with C | C
  · exact absurd (by have := (A.add hv B).add hv C; rwa [s] at this) n
  · exact Or.inr (Or.inr (Or.inl ⟨A, B, C⟩))
  · exact Or.inr (Or.inl ⟨A, B, C⟩)
  · refine absurd ?_ n
    have := ((A.add hv B).add hv C).add hv t; rwa [show a + (b - 1) + (c - 1) + 2 = 1 by linear_combination s] at this
  · exact Or.inl ⟨A, B, C⟩
  · refine absurd ?_ n
    have := ((Small.add hv A B).add hv C).add hv t; rwa [show a - 1 + b + (c - 1) + 2 = 1 by linear_combination s] at this
  · refine absurd ?_ n
    have := ((Small.add hv A B).add hv C).add hv t; rwa [show a - 1 + (b - 1) + c + 2 = 1 by linear_combination s] at this
  · exact Or.inr (Or.inr (Or.inr ⟨A, B, C⟩))
end

/-- Coordinates in a frame. -/
theorem parseval {F : Fin 3 → Fin 3 → K} (hF : IsFrame F) (x y : Fin 3 → K) : ip x y = ∑ i, ip x (F i) * ip y (F i) := by
  let M : Matrix (Fin 3) (Fin 3) K := F
  have h : M * M.transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    by_cases e : i = j
    · subst e; rw [Matrix.one_apply_eq]; exact hF.1 i
    · rw [Matrix.one_apply_ne e]; exact hF.2 i j e
  have h' : M.transpose * M = 1 := mul_eq_one_comm.1 h
  have e : ∀ i j, ∑ k, F k i * F k j = if i = j then 1 else 0 := fun i j => by
    have := congrFun (congrFun h' i) j; rw [Matrix.mul_apply, Matrix.one_apply] at this; exact this
  have e00 := e 0 0; have e01 := e 0 1; have e02 := e 0 2; have e11 := e 1 1; have e12 := e 1 2; have e22 := e 2 2
  rw [Fin.sum_univ_three] at *
  simp at e00 e01 e02 e11 e12 e22
  unfold ip
  linear_combination (-(x 0 * y 0)) * e00 - (x 0 * y 1 + x 1 * y 0) * e01 - (x 0 * y 2 + x 2 * y 0) * e02 - x 1 * y 1 * e11 - (x 1 * y 2 + x 2 * y 1) * e12 - x 2 * y 2 * e22

section
variable (hv : IsVal v) {L : Subfield K} (res : Two v L)
include hv res

/-- The label of a ray with integral coordinates: one direction, or all three. -/
theorem label {F : Fin 3 → Fin 3 → K} (hF : IsFrame F) {x : Fin 3 → K} (hx : ip x x = 1) (hL : ∀ i, ip x (F i) ^ 2 ∈ L) (g : ∀ i, Ge v 0 (ip x (F i))) :
    (∃ i, One v (ip x (F i) ^ 2) ∧ ∀ j, j ≠ i → Small v (ip x (F j) ^ 2)) ∨ ∀ i, One v (ip x (F i) ^ 2) := by
  have s := parseval hF x x
  rw [hx, Fin.sum_univ_three] at s
  have g' : ∀ i, Ge v 0 (ip x (F i) ^ 2) := fun i => by rw [pow_two]; exact ((g i).mul hv (g i)).mono (by norm_num)
  rcases three hv res (hL 0) (hL 1) (hL 2) (g' 0) (g' 1) (g' 2) (by rw [s]; ring) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · left; refine ⟨0, a, fun j hj => ?_⟩; fin_cases j; exacts [absurd rfl hj, b, c]
  · left; refine ⟨1, b, fun j hj => ?_⟩; fin_cases j; exacts [a, absurd rfl hj, c]
  · left; refine ⟨2, c, fun j hj => ?_⟩; fin_cases j; exacts [a, b, absurd rfl hj]
  · right; intro i; fin_cases i; exacts [a, b, c]

/-- Two perpendicular rays with integral coordinates: both have a single label, and the labels differ. -/
theorem labels_perp {F : Fin 3 → Fin 3 → K} (hF : IsFrame F) {x y : Fin 3 → K} (hx : ip x x = 1) (hy : ip y y = 1) (o : ip x y = 0) (hL : ∀ i, ip x (F i) ^ 2 ∈ L) (hL' : ∀ i, ip y (F i) ^ 2 ∈ L)
    (g : ∀ i, Ge v 0 (ip x (F i))) (g' : ∀ i, Ge v 0 (ip y (F i))) : ¬ (∀ i, One v (ip x (F i) ^ 2)) ∧ ∀ i, One v (ip x (F i) ^ 2) → One v (ip y (F i) ^ 2) → False := by
  have s := parseval hF x y
  rw [o] at s
  -- `a b` reduces to one if both do, to zero if one does
  have p1 : ∀ i, One v (ip x (F i) ^ 2) → One v (ip y (F i) ^ 2) → One v (ip x (F i) * ip y (F i)) := fun i a b => by
    have a := One.of_sq hv res a; have b := One.of_sq hv res b
    unfold One; rw [show ip x (F i) * ip y (F i) - 1 = (ip x (F i) - 1) * ip y (F i) + (ip y (F i) - 1) by ring]
    exact (Small.mul hv a (g' i)).add hv b
  have p2 : ∀ i, Small v (ip y (F i) ^ 2) → Small v (ip x (F i) * ip y (F i)) := fun i b => by rw [mul_comm]; exact (Small.of_sq hv b).mul hv (g i)
  have p3 : ∀ i, Small v (ip x (F i) ^ 2) → Small v (ip x (F i) * ip y (F i)) := fun i b => (Small.of_sq hv b).mul hv (g' i)
  have n := not_small_one hv
  have t := small_two hv res
  have odd : ∀ i, One v (ip x (F i) * ip y (F i)) → (∀ j, j ≠ i → Small v (ip x (F j) * ip y (F j))) → False := fun i a b => by
    rw [← add_sum_erase _ _ (mem_univ i)] at s
    have sm : ∀ T : Finset (Fin 3), (∀ j ∈ T, j ≠ i) → Small v (∑ j ∈ T, ip x (F j) * ip y (F j)) := fun T => by
      induction T using Finset.induction_on with
      | empty => intro _; exact Or.inl (by simp)
      | insert j T hj ih => intro h; rw [sum_insert hj]; exact (b j (h j (mem_insert_self _ _))).add hv (ih fun k hk => h k (mem_insert_of_mem hk))
    have := (Small.add hv a (sm (univ.erase i) fun j hj => ne_of_mem_erase hj)).neg hv
    rw [show -(ip x (F i) * ip y (F i) - 1 + ∑ j ∈ univ.erase i, ip x (F j) * ip y (F j)) = 1 by linear_combination s] at this
    exact n this
  have all : (∀ i, One v (ip x (F i) ^ 2)) → False := fun a => by
    rcases label hv res hF hy hL' g' with ⟨i, b, c⟩ | b
    · exact odd i (p1 i (a i) b) fun j hj => p2 j (c j hj)
    · rw [Fin.sum_univ_three] at s
      have := (((Small.add hv (p1 0 (a 0) (b 0)) (p1 1 (a 1) (b 1))).add hv (p1 2 (a 2) (b 2))).add hv t).neg hv
      refine n ?_; rwa [show -(ip x (F 0) * ip y (F 0) - 1 + (ip x (F 1) * ip y (F 1) - 1) + (ip x (F 2) * ip y (F 2) - 1) + 2) = 1 by linear_combination s] at this
  refine ⟨all, fun i a b => ?_⟩
  rcases label hv res hF hx hL g with ⟨k, a', c⟩ | a'
  · have : k = i := by by_contra ne; exact not_both hv (c i (Ne.symm ne)) a
    subst this
    exact odd k (p1 k a b) fun j hj => p3 j (c j hj)
  · exact all a'

variable (two : (2 : K) ≠ 0) {I : K} (hI : I ^ 2 = -1)

omit res in
include two hI in
/-- The point of a frame lies exactly at distance `v 2 / 2` from the path of each of its rays. -/
theorem at_half {F : Fin 3 → Fin 3 → K} (hF : IsFrame F) {t : Pt v} (T : At I F t) (i : Fin 3) {a b : End v} (h : HasEnds I (F i) a b) : dl a b t = v 2 / 2 := by
  obtain ⟨j, ne⟩ := exists_ne i
  obtain ⟨c, e, k⟩ := exists_ends hv two hI (hF.1 j)
  have o := hF.2 i j (Ne.symm ne)
  obtain ⟨⟨ac, ae, bc, be⟩, -, G, -⟩ := two_rays hv two hI h k (by rw [o]; simp)
  have := gapL_le hv (ends_ne two h) ac ae bc be (ends_ne two k) t
  rw [G o] at this
  have h1 := (mem_S hv two hI (hF.1 i) h).1 (T i); have h2 := (mem_S hv two hI (hF.1 j) k).1 (T j)
  linarith

omit res in
/-- Strict convexity of the distance from a path. -/
theorem dl_strict {a b : End v} (h : det a.1 b.1 ≠ 0) {p q w : Pt v} (bt : d p w + d w q = d p q) (pw : 0 < d p w) (wq : 0 < d w q) {η : ℝ} (η0 : 0 < η) (hp : dl a b p ≤ η) (hq : dl a b q ≤ η) : dl a b w < η := by
  have A := four_pppe hv p q w a; have B := four_pppe hv p q w b
  have C := (four_ppee hv p q h).2.1; have D := (four_ppee hv p q h).2.2
  unfold d at bt pw wq; rw [meet_comm hv w q] at bt wq
  unfold dl at *
  rcases min_le_iff.1 A with A | A <;> rcases min_le_iff.1 B with B | B <;> rcases min_le_iff.1 C with C | C <;> rcases min_le_iff.1 D with D | D <;> linarith

include two hI

/-- One ray of a frame is along the path to any other marked point. -/
theorem along_exists {F G : Fin 3 → Fin 3 → K} (hF : IsFrame F) (hG : IsFrame G) (r : ∀ i j, Genuine (F i) (G j)) (hL : ∀ i j, ip (F i) (G j) ^ 2 ∈ L) {t u : Pt v} (T : At I F t) (U : At I G u) (pos : 0 < d t u) :
    ∃ i, Along I (F i) t u := by
  by_contra none
  have none := not_exists.1 none
  obtain ⟨j, hj⟩ : ∃ j, ¬ Along I (G j) u t := by
    by_contra h
    have h := fun j => not_not.1 (not_exists.1 h j)
    exact absurd (along_one hv two hI hG U (h 0) (h 1)) (by decide)
  have far' : ∀ i, d t u ≤ gap v (ip (F i) (G j)) := fun i => by
    by_cases ne : ip (F i) (G j) ^ 2 = 1
    · have e : S v I (G j) = S v I (F i) := by rcases r i j ne with e | e; exacts [by rw [e], by rw [e, S_neg hv]]
      have := far hv two hI (hF.1 i) (hG.1 j) (T i) (U j) (none i) hj (T i) (by rw [e]; exact T i)
      rw [d_self] at this; linarith
    · obtain ⟨⟨p, p1, q, q1, e⟩, -⟩ := dist_rays hv two hI (hF.1 i) (hG.1 j) ne
      rw [← e]; exact far hv two hI (hF.1 i) (hG.1 j) (T i) (U j) (none i) hj p1 q1
  have eq : ∀ i, ip (F i) (G j) ≠ 0 ∧ v (ip (F i) (G j)) = -d t u := fun i => by
    have h := le_antisymm (gap_le hv two hI (hF.1 i) (hG.1 j) (T i) (U j)) (far' i)
    unfold gap at h
    by_cases z : ip (F i) (G j) = 0
    · rw [ite_eq_left z] at h; linarith
    · rw [ite_eq_right z] at h; refine ⟨z, ?_⟩
      rcases max_choice 0 (-v (ip (F i) (G j))) with k | k <;> rw [k] at h <;> linarith
  have s := parseval hF (G j) (G j)
  rw [hG.1 j, Fin.sum_univ_three, ip_comm (G j), ip_comm (G j), ip_comm (G j)] at s
  have z0 := (eq 0).1
  have q : ∀ i, One v ((ip (F i) (G j) / ip (F 0) (G j)) ^ 2) := fun i => by
    have w : v ((ip (F i) (G j) / ip (F 0) (G j)) ^ 2) = 0 := by rw [hv.sq (div_ne_zero (eq i).1 z0), hv.div (eq i).1 z0, (eq i).2, (eq 0).2]; ring
    refine (res _ (by rw [div_pow]; exact L.div_mem (hL i j) (hL 0 j)) (Or.inr w.ge)).resolve_left ?_
    rintro (h | h)
    · exact pow_ne_zero 2 (div_ne_zero (eq i).1 z0) h
    · rw [w] at h; exact lt_irrefl _ h
  have sm : Small v ((ip (F 0) (G j))⁻¹ ^ 2) := by right; rw [hv.sq (inv_ne_zero z0), hv.inv z0, (eq 0).2]; linarith
  have := ((((Small.sub hv sm (q 1))).sub hv (q 2)).sub hv (small_two hv res))
  refine not_small_one hv ?_
  have e : (ip (F 0) (G j))⁻¹ ^ 2 - ((ip (F 1) (G j) / ip (F 0) (G j)) ^ 2 - 1) - ((ip (F 2) (G j) / ip (F 0) (G j)) ^ 2 - 1) - 2 = 1 := by
    field_simp; linear_combination s
  rwa [e] at this

omit res in
/-- If the path from `u` to `w` does not pass `t`, the same ray is along both. -/
theorem along_same {x : Fin 3 → K} (hx : ip x x = 1) {t u w : Pt v} (tx : t ∈ S v I x) (h : Along I x t u) (n : d u t + d t w ≠ d u w) : Along I x t w := by
  obtain ⟨z, z1, z2, z3⟩ := h
  obtain ⟨m, m1, m2, m3⟩ := median hv t u w
  have pos : 0 < d t m := by
    refine lt_of_le_of_ne (d_nonneg _ _) fun e => n ?_
    have := d_comm hv u t; have := d_comm hv u m; linarith
  rcases le_total (d t z) (d t m) with le | le
  · obtain ⟨a, b⟩ := ordered hv z3 m1 le
    refine ⟨z, z1, z2, le_antisymm ?_ (d_tri hv _ _ _)⟩
    have := d_tri hv z m w; linarith
  · obtain ⟨a, b⟩ := ordered hv m1 z3 le
    exact ⟨m, S_convex hv two hI hx tx z1 a, pos, m2⟩

/-- A ray of a frame has only one direction at the point of the frame. -/
theorem along_split {F : Fin 3 → Fin 3 → K} (hF : IsFrame F) {t u w : Pt v} (T : At I F t) {i : Fin 3} (h : Along I (F i) t u) (k : Along I (F i) t w) : d u t + d t w ≠ d u w := by
  intro e
  obtain ⟨z, z1, z2, z3⟩ := h; obtain ⟨z', k1, k2, k3⟩ := k
  obtain ⟨a, b, ends⟩ := exists_ends hv two hI (hF.1 i)
  have ε : 0 < v 2 := (small_two hv res).resolve_left two
  have bt : d z t + d t z' = d z z' := by
    refine le_antisymm ?_ (d_tri hv _ _ _)
    have h1 := d_tri hv u z w; have h2 := d_tri hv z z' w
    have := d_comm hv u t; have := d_comm hv u z; have := d_comm hv z t; linarith
  have := dl_strict hv (ends_ne two ends) bt (by rw [d_comm hv]; exact z2) k2 (half_pos ε) ((mem_S hv two hI (hF.1 i) ends).1 z1) ((mem_S hv two hI (hF.1 i) ends).1 k1)
  rw [at_half hv two hI hF T i ends] at this; exact lt_irrefl _ this

omit res in
/-- A ray present at `t` and at `u` reduces to one on the slot towards `u`. -/
theorem one_along (ε : 0 < v 2) {x y : Fin 3 → K} (hx : ip x x = 1) (hy : ip y y = 1) {t u : Pt v} (tx : t ∈ S v I x) (h : Along I x t u) (ty : t ∈ S v I y) (uy : u ∈ S v I y) : One v (ip y x ^ 2) := by
  by_cases e : ip y x ^ 2 = 1
  · left; rw [e, sub_self]
  obtain ⟨z, z1, z2, z3⟩ := h
  have := overlap_rays hv two hI hy hx e ty tx (S_convex hv two hI hy ty uy z3) z1
  have g : 0 < v (1 - ip y x ^ 2) := lt_of_lt_of_le (lt_min (by linarith) (by linarith)) this
  right; rw [← hv.neg, neg_sub]; exact g
end
end DyadicBranches
