import AtMost37.Blocks
import AtMost37.Linear

/-!
# The local count

From `Layout` and at least 38 extra pairs to the linear inequalities `Counts`.
-/

namespace AtMost37

open Classical TriangleRules
open EndPrices
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

def isL : P → Bool | .l _ _ => true | _ => false

/-- All centres, all wings, all rays of loose bases. -/
def Cs : Finset P := Finset.univ.filter fun v => isC v = true
def Ws : Finset P := Finset.univ.filter fun v => isW v = true
def Ls : Finset P := Finset.univ.filter fun v => isL v = true

theorem mem_Cs {v : P} : v ∈ Cs ↔ isC v = true := by simp [Cs]
theorem mem_Ws {v : P} : v ∈ Ws ↔ isW v = true := by simp [Ws]
theorem mem_Ls {v : P} : v ∈ Ls ↔ isL v = true := by simp [Ls]

theorem sum_Cs {M : Type*} [AddCommMonoid M] (f : P → M) : ∑ v ∈ Cs, f v = ∑ i, f (.c i) := by
  unfold Cs; rw [Finset.sum_filter, sum_P]; simp [sum_Wi, sum_Lo, isC]
theorem sum_Ws {M : Type*} [AddCommMonoid M] (f : P → M) : ∑ v ∈ Ws, f v = ∑ i, ∑ v ∈ Wi i, f v := by
  unfold Ws; rw [Finset.sum_filter, sum_P]; simp [sum_Wi, sum_Lo, isW]
theorem sum_Ls {M : Type*} [AddCommMonoid M] (f : P → M) : ∑ v ∈ Ls, f v = ∑ j, ∑ v ∈ Lo j, f v := by
  unfold Ls; rw [Finset.sum_filter, sum_P]; simp [sum_Wi, sum_Lo, isL]
theorem sum_all {M : Type*} [AddCommMonoid M] (f : P → M) :
    ∑ v, f v = ∑ v ∈ Cs, f v + (∑ v ∈ Ws, f v + ∑ v ∈ Ls, f v) := by
  rw [sum_P, sum_Cs, sum_Ws, sum_Ls]

variable {V : Type} [Fintype V] {G : SimpleGraph V} {e : P ≃ V}

theorem q_eq (v : P) : q G e v = d G e v Cs := (sum_Cs _).symm
theorem m_eq (v : P) : m G e v = q G e v + (d G e v Ws + d G e v Ls) := by
  rw [q_eq]; exact sum_all _
theorem d_Ws (v : P) : d G e v Ws = ∑ i, d G e v (Wi i) := sum_Ws _
theorem d_Ls (v : P) : d G e v Ls = ∑ j, d G e v (Lo j) := sum_Ls _

/-- A low wing: `k ≤ 3`. -/
noncomputable def lowW (G : SimpleGraph V) (e : P ≃ V) : Finset P := Ws.filter fun v => k G e v ≤ 3

/-- Extra pairs of a low wing and a ray in a loose base. -/
noncomputable def XX (G : SimpleGraph V) (e : P ≃ V) : ℕ := D G e (lowW G e) Ls

theorem D_sum_right (S : Finset P) {ι : Type} [Fintype ι] (T : ι → Finset P) (U : Finset P)
    (hU : ∀ v, d G e v U = ∑ i, d G e v (T i)) : D G e S U = ∑ i, D G e S (T i) := by
  unfold D; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ => hU v

theorem k_pos {v u : P} (r : R G e v u) : 1 ≤ m G e v :=
  (n_pos.2 r : 0 < n G e v u).trans_le (Finset.single_le_sum (f := fun u => n G e v u) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ u))

theorem m_pos {v : P} (hv : 0 < m G e v) : ∃ u, R G e v u := by
  obtain ⟨u, -, h⟩ := d_pos (S := Finset.univ) (v := v) (G := G) (e := e) hv
  exact ⟨u, h⟩

section
variable (h : Layout G e)
include h

theorem k_le (v : P) : m G e v = 0 ∨ k G e v ≤ 6 := by
  rcases Nat.eq_zero_or_pos (m G e v) with h0 | h0
  · exact Or.inl h0
  · obtain ⟨u, r⟩ := m_pos h0
    have := r.k_le h
    have := k_pos r.symm
    unfold k at *
    exact Or.inr (by omega)

/-- **Matching**: the ends with `k ≥ j` at `S` that point to `T` have other ends with `k ≤ 7 - j`. -/
theorem matching (S T : Finset P) (j : ℕ) :
    ∑ v ∈ S, (if j ≤ k G e v then d G e v T else 0) ≤ ∑ u ∈ T, if k G e u ≤ 7 - j then d G e u S else 0 := by
  have h1 : ∑ v ∈ S, (if j ≤ k G e v then d G e v T else 0) =
      ∑ v ∈ S, ∑ u ∈ T, if j ≤ k G e v then n G e v u else 0 :=
    Finset.sum_congr rfl fun v _ => by split_ifs <;> simp [d]
  have h2 : ∑ u ∈ T, (if k G e u ≤ 7 - j then d G e u S else 0) =
      ∑ u ∈ T, ∑ v ∈ S, if k G e u ≤ 7 - j then n G e v u else 0 :=
    Finset.sum_congr rfl fun u _ => by split_ifs <;> simp [d, n_symm u]
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  by_cases r : R G e v u
  · have := r.k_le h
    split_ifs <;> omega
  · simp [n_zero r]

/-! ### Sums over blocks -/

theorem own_c (i : Fin 4) : n G e (.c i) (.c i) = 0 ∧ d G e (.c i) (Wi i) = 0 := own_tie h (by simp)

theorem DWW_self (i : Fin 4) : D G e (Wi i) (Wi i) = 0 :=
  Finset.sum_eq_zero fun _ hv => (own_tie h (Finset.mem_insert_of_mem hv)).2

theorem DLL_self (j : Fin 3) : D G e (Lo j) (Lo j) = 0 := Finset.sum_eq_zero fun _ hv => own_lo h hv

/-- Numbers of extra pairs. -/
theorem numbers : ∃ CC WW LL : ℕ,
    ∑ v ∈ Cs, q G e v = 2 * CC ∧ D G e Ws Ws = 2 * WW ∧ D G e Ls Ls = 2 * LL ∧ LL ≤ 3 ∧
    WW + 3 * CC + ∑ v ∈ Ws, q G e v ≤ 18 ∧ D G e Ws Ls + 2 * ∑ v ∈ Ls, q G e v ≤ 24 := by
  have c0 := fun i => (own_c h i).1
  have c1 := fun i => (own_c h i).2
  refine ⟨n G e (.c 0) (.c 1) + n G e (.c 0) (.c 2) + n G e (.c 0) (.c 3) + n G e (.c 1) (.c 2) +
      n G e (.c 1) (.c 3) + n G e (.c 2) (.c 3),
    D G e (Wi 0) (Wi 1) + D G e (Wi 0) (Wi 2) + D G e (Wi 0) (Wi 3) + D G e (Wi 1) (Wi 2) +
      D G e (Wi 1) (Wi 3) + D G e (Wi 2) (Wi 3),
    D G e (Lo 0) (Lo 1) + D G e (Lo 0) (Lo 2) + D G e (Lo 1) (Lo 2), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sum_Cs]
    unfold q
    simp only [Fin.sum_univ_four, c0, n_symm (.c 1) (.c 0), n_symm (.c 2) (.c 0), n_symm (.c 3) (.c 0),
      n_symm (.c 2) (.c 1), n_symm (.c 3) (.c 1), n_symm (.c 3) (.c 2)]
    ring
  · rw [show D G e Ws Ws = ∑ i, D G e (Wi i) Ws from sum_Ws _]
    simp only [D_sum_right _ _ _ d_Ws, Fin.sum_univ_four, DWW_self h, D_symm (Wi 1) (Wi 0), D_symm (Wi 2) (Wi 0),
      D_symm (Wi 3) (Wi 0), D_symm (Wi 2) (Wi 1), D_symm (Wi 3) (Wi 1), D_symm (Wi 3) (Wi 2)]
    ring
  · rw [show D G e Ls Ls = ∑ i, D G e (Lo i) Ls from sum_Ls _]
    simp only [D_sum_right _ _ _ d_Ls, Fin.sum_univ_three, DLL_self h, D_symm (Lo 1) (Lo 0), D_symm (Lo 2) (Lo 0),
      D_symm (Lo 2) (Lo 1)]
    ring
  · have := D_lo_lo h 0 1
    have := D_lo_lo h 0 2
    have := D_lo_lo h 1 2
    omega
  · have e1 : ∑ v ∈ Ws, q G e v = ∑ i, ∑ k, d G e (.c i) (Wi k) := by
      have : ∑ v ∈ Ws, q G e v = D G e Ws Cs := Finset.sum_congr rfl fun v _ => q_eq v
      rw [this, D_symm]
      unfold D; rw [sum_Cs]
      exact Finset.sum_congr rfl fun i _ => d_Ws _
    rw [e1]
    simp only [Fin.sum_univ_four, c1]
    have a01 := (tie_tie h (i := 0) (k := 1) (by decide)).1
    have a02 := (tie_tie h (i := 0) (k := 2) (by decide)).1
    have a03 := (tie_tie h (i := 0) (k := 3) (by decide)).1
    have a12 := (tie_tie h (i := 1) (k := 2) (by decide)).1
    have a13 := (tie_tie h (i := 1) (k := 3) (by decide)).1
    have a23 := (tie_tie h (i := 2) (k := 3) (by decide)).1
    omega
  · have e1 : ∑ v ∈ Ls, q G e v = ∑ i, ∑ j, d G e (.c i) (Lo j) := by
      have : ∑ v ∈ Ls, q G e v = D G e Ls Cs := Finset.sum_congr rfl fun v _ => q_eq v
      rw [this, D_symm]
      unfold D; rw [sum_Cs]
      exact Finset.sum_congr rfl fun i _ => d_Ls _
    have e2 : D G e Ws Ls = ∑ i, ∑ j, D G e (Wi i) (Lo j) := by
      rw [show D G e Ws Ls = ∑ i, D G e (Wi i) Ls from sum_Ws _]
      exact Finset.sum_congr rfl fun i _ => D_sum_right _ _ _ d_Ls
    rw [e1, e2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun i _ => ?_ : _ ≤ ∑ i : Fin 4, 6).trans (by simp)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact (Finset.sum_le_sum fun j _ => D_tie_lo h i j).trans (by simp)

/-! ### Low wings -/

/-- Every extra pair of two wings has a low wing. -/
theorem ww_low : D G e Ws Ws ≤ 2 * D G e (lowW G e) Ws := by
  have h1 : D G e (lowW G e) Ws = ∑ v ∈ Ws, ∑ u ∈ Ws, if k G e v ≤ 3 then n G e v u else 0 := by
    unfold D lowW
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp [d]
  have h2 : D G e (lowW G e) Ws = ∑ v ∈ Ws, ∑ u ∈ Ws, if k G e u ≤ 3 then n G e v u else 0 := by
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by rw [n_symm]
  calc D G e Ws Ws ≤ D G e (lowW G e) Ws + D G e (lowW G e) Ws := by
        conv_rhs => rw [h1]
        rw [← h1]
        conv_rhs => arg 2; rw [h2]
        rw [h1, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun v _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases r : R G e v u
        · have := r.k_le h
          split_ifs <;> omega
        · simp [n_zero r]
    _ = _ := by ring

/-- A ray of a loose base has at most two extra neighbours in loose bases. -/
theorem d_Ls_le {v : P} (hv : v ∈ Ls) : d G e v Ls ≤ 2 := by
  have key : ∀ v ∈ Ls, ∃ j, v ∈ Lo j := by decide +kernel
  obtain ⟨j, hj⟩ := key v hv
  have h0 := own_lo h hj
  have a0 := d_lo h v 0
  have a1 := d_lo h v 1
  have a2 := d_lo h v 2
  rw [d_Ls, Fin.sum_univ_three]
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h0 <;> omega

/-- The wings next to a loose ray with `k ≥ 4` are low. -/
theorem need : ∑ u ∈ Ls, (if 4 ≤ k G e u then m G e u - q G e u - 2 else 0) ≤ XX G e := by
  have h0 : XX G e = ∑ u ∈ Ls, d G e u (lowW G e) := by unfold XX; rw [D_symm]; rfl
  rw [h0]
  refine Finset.sum_le_sum fun u hu => ?_
  split_ifs with hk
  · have h1 : d G e u (lowW G e) = d G e u Ws := by
      unfold d lowW
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases r : R G e u v
      · have := r.k_le h
        rw [if_pos (by omega)]
      · simp [n_zero r]
    have := d_Ls_le h hu
    have := m_eq (G := G) (e := e) u
    omega
  · exact Nat.zero_le _

/-! ### Paths of length two between centres -/

theorem numShared_four : numShared G = 4 := by
  unfold numShared
  rw [Finset.card_filter, ← Equiv.sum_comp e]
  simp only [shared_iff h]
  rw [sum_isC (fun _ => 1)]
  simp

theorem paths : ∑ v, ((((if isW v then 1 else 0) + q G e v : ℕ) : ℤ) * (((if isW v then 1 else 0) + q G e v : ℕ) - 1)
    + if isC v = true then (q G e v : ℤ) else 0) ≤ 12 := by
  have h1 := paths_general h.square (Finset.univ.filter (IsShared G))
  have h4 : (Finset.univ.filter (IsShared G)).card = 4 := numShared_four h
  rw [h4, ← Equiv.sum_comp e] at h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) (h1.trans (by norm_num))
  have e1 : ({u | G.Adj (e v) u ∧ IsShared G u} : Finset V).card = (if isW v then 1 else 0) + q G e v := by
    have := sharedNbrs_eq (G := G) (e v)
    rw [zz_eq h, qq_eq h] at this
    exact this
  have e2 : ({u ∈ partners G (e v) | IsShared G u} : Finset V).card = q G e v := qq_eq h v
  rw [e1, e2]
  simp only [shared_iff h]

end

/-! ### The numbers of rays of each type -/

/-- Number of places in `S` with `m = a` and `q = b`. -/
noncomputable def cnt (G : SimpleGraph V) (e : P ≃ V) (S : Finset P) (a b : ℕ) : ℤ :=
  ((S.filter fun v => (m G e v, q G e v) = (a, b)).card : ℤ)

/-- Possible types with `k ≤ 6`, for `z = 0` and `z = 1`. -/
def ty0 : List (ℕ × ℕ) := [(0,0), (1,0), (1,1), (2,0), (2,1), (2,2), (3,0), (3,1), (3,2), (3,3), (4,0), (4,1), (4,2),
  (5,0), (5,1), (6,0)]
def ty1 : List (ℕ × ℕ) := [(0,0), (1,0), (1,1), (2,0), (2,1), (2,2), (3,0), (3,1), (3,2), (4,0), (4,1), (5,0)]

theorem sum_types {S : Finset P} {ty : List (ℕ × ℕ)} (hd : ty.Nodup) (hS : ∀ v ∈ S, (m G e v, q G e v) ∈ ty)
    (f : ℕ → ℕ → ℤ) :
    ∑ v ∈ S, f (m G e v) (q G e v) = (ty.map fun t => cnt G e S t.1 t.2 * f t.1 t.2).sum := by
  rw [← List.sum_toFinset _ hd, ← Finset.sum_fiberwise_of_maps_to (t := ty.toFinset)
    (g := fun v => (m G e v, q G e v)) (fun v hv => List.mem_toFinset.2 (hS v hv))]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold cnt
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨a, b⟩ := Prod.ext_iff.1 (Finset.mem_filter.1 hv).2
  dsimp only at a b
  rw [a, b]

theorem q_le_m (v : P) : q G e v ≤ m G e v := by rw [m_eq]; omega

theorem mem_ty0 : ∀ a < 7, ∀ b < 7, b ≤ a → a + b ≤ 6 → (a, b) ∈ ty0 := by
  have : ∀ a < 7, ∀ b < 7, b ≤ a → a + b ≤ 6 → ty0.contains (a, b) = true := by decide
  simpa using this
theorem mem_ty1 : ∀ a < 7, ∀ b < 7, b ≤ a → a + b ≤ 5 → (a, b) ∈ ty1 := by
  have : ∀ a < 7, ∀ b < 7, b ≤ a → a + b ≤ 5 → ty1.contains (a, b) = true := by decide
  simpa using this

theorem Wi_sub : ∀ i, Wi i ⊆ Ws := by decide +kernel

/-- Four wings: `m = x + (y + l)`. -/
theorem four_wings {m0 m1 m2 m3 x0 x1 x2 x3 y0 y1 y2 y3 l0 l1 l2 l3 : ℕ}
    (t0 : m0 = x0 + (y0 + l0) ∧ 2 ≤ m0 ∧ x0 + y0 ≤ 1) (t1 : m1 = x1 + (y1 + l1) ∧ 2 ≤ m1 ∧ x1 + y1 ≤ 1)
    (t2 : m2 = x2 + (y2 + l2) ∧ 2 ≤ m2 ∧ x2 + y2 ≤ 1) (t3 : m3 = x3 + (y3 + l3) ∧ 2 ≤ m3 ∧ x3 + y3 ≤ 1)
    (b1 : x0 + (x1 + (x2 + x3)) ≤ 1) (b2 : (x0 + y0) + ((x1 + y1) + ((x2 + y2) + (x3 + y3))) ≤ 3)
    (b3 : l0 + (l1 + (l2 + l3)) ≤ 6) :
    2 ≤ (if m0 + x0 ≤ 2 then l0 else 0) + ((if m1 + x1 ≤ 2 then l1 else 0) + ((if m2 + x2 ≤ 2 then l2 else 0) +
      (if m3 + x3 ≤ 2 then l3 else 0))) := by
  split_ifs <;> omega

theorem isC_not {v : P} (h : v ∈ Cs) : isW v = false := by
  revert v; decide +kernel
theorem isL_not {v : P} (h : v ∈ Ls) : isW v = false := by
  revert v; decide +kernel

/-! ### A centre at a right angle to two others -/

theorem two_centres {v : P} (h2 : 2 ≤ q G e v) : ∃ i j, i ≠ j ∧ R G e v (.c i) ∧ R G e v (.c j) := by
  have : q G e v = (Finset.univ.filter fun i => R G e v (.c i)).card := by
    unfold q n; rw [Finset.card_filter]
  rw [this] at h2
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 h2
  exact ⟨i, j, hij, (Finset.mem_filter.1 hi).2, (Finset.mem_filter.1 hj).2⟩

section
variable (h : Layout G e)
include h

theorem type0 {v : P} (hv : isW v = false) : (m G e v, q G e v) ∈ ty0 := by
  have h1 := k_le h v
  have h2 := q_le_m (G := G) (e := e) v
  unfold k at h1
  simp only [hv, Bool.false_eq_true, if_false] at h1
  exact mem_ty0 _ (by omega) _ (by omega) h2 (by omega)

theorem type1 {v : P} (hv : v ∈ Ws) : (m G e v, q G e v) ∈ ty1 := by
  have h1 := k_le h v
  have h2 := q_le_m (G := G) (e := e) v
  unfold k at h1
  simp only [mem_Ws.1 hv, if_true] at h1
  exact mem_ty1 _ (by omega) _ (by omega) h2 (by omega)

theorem kC {v : P} (hv : v ∈ Cs) : k G e v = m G e v + q G e v := by simp [k, isC_not hv]
theorem kL {v : P} (hv : v ∈ Ls) : k G e v = m G e v + q G e v := by simp [k, isL_not hv]
theorem kW {v : P} (hv : v ∈ Ws) : k G e v = m G e v + q G e v + 1 := by simp [k, mem_Ws.1 hv]; omega

/-- **A centre at a right angle to two others and a wing at a right angle to two centres** do not go together. -/
theorem no_both {i : Fin 4} {v : P} (h1 : 2 ≤ q G e (.c i)) (hv : v ∈ Ws) (h2 : 2 ≤ q G e v) : False := by
  obtain ⟨j, k, hjk, rj, rk⟩ := two_centres h1
  obtain ⟨a, b, hab, ra, rb⟩ := two_centres h2
  obtain ⟨o, ho⟩ : ∃ o, Same v (.c o) := by
    have key : ∀ v ∈ Ws, ∃ o, Same v (.c o) := by decide +kernel
    exact key v hv
  have ij : i ≠ j := fun x => rj.ne (by rw [x])
  have ik : i ≠ k := fun x => rk.ne (by rw [x])
  have oa : o ≠ a := fun x => ra.not_same h (x ▸ ho)
  have ob : o ≠ b := fun x => rb.not_same h (x ▸ ho)
  have key : ∀ i j k o a b : Fin 4, i ≠ j → i ≠ k → j ≠ k → o ≠ a → o ≠ b → a ≠ b → ∃ p r, p ≠ r ∧
      ((p = i ∧ (r = j ∨ r = k)) ∨ (p = j ∧ r = k)) ∧ (p = o ∨ p = a ∨ p = b) ∧ (r = o ∨ r = a ∨ r = b) := by
    decide +kernel
  obtain ⟨p, r, hpr, h3, hp, hr⟩ := key i j k o a b ij ik hjk oa ob hab
  have adj : ∀ p, (p = o ∨ p = a ∨ p = b) → G.Adj (e v) (e (.c p)) := by
    rintro p (rfl | rfl | rfl)
    · exact h.same _ _ ho
    · exact ra.adj
    · exact rb.adj
  have np := adj p hp
  have nr := adj r hr
  rcases h3 with ⟨rfl, h3⟩ | ⟨rfl, rfl⟩
  · have a1 : G.Adj (e (.c p)) (e (.c r)) := by
      rcases h3 with rfl | rfl
      · exact rj.adj
      · exact rk.adj
    exact h.only _ _ _ a1 np.symm nr.symm
  · have hvi : v ≠ .c i := by rintro rfl; simp [mem_Ws, isW] at hv
    exact sq h hvi (fun x => hpr (by injection x)) np nr rj.adj rk.adj

theorem tie_bounds (i l : Fin 4) (hil : i ≠ l) :
    ∑ v ∈ Wi i, n G e v (.c l) ≤ 1 ∧ ∑ v ∈ Wi i, (n G e v (.c l) + d G e v (Wi l)) ≤ 3 := by
  have h1 := tie_tie h hil
  have e1 : ∑ v ∈ Wi i, n G e v (.c l) = d G e (.c l) (Wi i) := Finset.sum_congr rfl fun v _ => n_symm _ _
  rw [Finset.sum_add_distrib, e1]
  change _ ∧ d G e (.c l) (Wi i) + D G e (Wi i) (Wi l) ≤ 3
  omega

theorem lo_bound (i : Fin 4) : ∑ v ∈ Wi i, d G e v Ls ≤ 6 := by
  have : ∑ v ∈ Wi i, d G e v Ls = ∑ j, D G e (Wi i) (Lo j) := D_sum_right _ _ _ d_Ls
  rw [this, Fin.sum_univ_three]
  have := D_tie_lo h i 0
  have := D_tie_lo h i 1
  have := D_tie_lo h i 2
  omega

/-- If the centres `i`, `j` are at a right angle, no ray of one bow-tie is at a right angle to a ray of the
other, except these two. -/
theorem no_tie {i j : Fin 4} (r : R G e (.c i) (.c j)) {v : P} (hv : v ∈ Wi i) :
    n G e v (.c j) = 0 ∧ d G e v (Wi j) = 0 := by
  have hij : i ≠ j := fun x => r.ne (by rw [x])
  have h1 := (tie_tie h hij).1
  rw [n_one r] at h1
  have h2 : n G e v (.c j) ≤ d G e (.c j) (Wi i) := by rw [n_symm]; exact n_le_d hv
  have h3 : d G e v (Wi j) ≤ D G e (Wi i) (Wi j) :=
    Finset.single_le_sum (f := fun v => d G e v (Wi j)) (fun _ _ => Nat.zero_le _) hv
  omega

/-- **The wings of a bow-tie whose centre is at a right angle to two others**: if each has at least two extra
neighbours, the low ones have together at least two in loose bases. -/
theorem two_low {i : Fin 4} (h1 : 2 ≤ q G e (.c i)) (hm : ∀ v ∈ Wi i, 2 ≤ m G e v) : 2 ≤ XX G e := by
  obtain ⟨j, k', hjk, rj, rk⟩ := two_centres h1
  have ij : i ≠ j := fun x => rj.ne (by rw [x])
  have ik : i ≠ k' := fun x => rk.ne (by rw [x])
  have key : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → ∃ l, i ≠ l ∧ ∀ f : Fin 4 → ℕ, f i = 0 → f j = 0 → f k = 0 →
      ∑ x, f x = f l := by
    intro i j k h1 h2 h3
    have : ∃ l, i ≠ l ∧ ∀ x, x ≠ l → x = i ∨ x = j ∨ x = k := by revert i j k; decide +kernel
    obtain ⟨l, h4, h5⟩ := this
    exact ⟨l, h4, fun f a b c => Fintype.sum_eq_single l fun x hx => by
      rcases h5 x hx with rfl | rfl | rfl <;> assumption⟩
  obtain ⟨l, hil, hl⟩ := key i j k' ij ik hjk
  have hq : ∀ v ∈ Wi i, q G e v = n G e v (.c l) := fun v hv =>
    hl (fun x => n G e v (.c x)) (own_tie h (Finset.mem_insert_of_mem hv)).1 (no_tie h rj hv).1 (no_tie h rk hv).1
  have hw : ∀ v ∈ Wi i, d G e v Ws = d G e v (Wi l) := fun v hv => by
    rw [d_Ws]
    exact hl (fun x => d G e v (Wi x)) (own_tie h (Finset.mem_insert_of_mem hv)).2 (no_tie h rj hv).2 (no_tie h rk hv).2
  obtain ⟨b1, b2⟩ := tie_bounds h i l hil
  have b3 := lo_bound h i
  have sub := Wi_sub i
  have low : ∑ v ∈ Wi i, (if m G e v + n G e v (.c l) ≤ 2 then d G e v Ls else 0) ≤ XX G e := by
    unfold XX D lowW
    rw [Finset.sum_filter]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun v hv => ?_)) (Finset.sum_le_sum_of_subset sub)
    have := kW h (sub hv)
    rw [hq v hv] at this
    split_ifs <;> omega
  refine le_trans ?_ low
  have t : ∀ v ∈ Wi i, m G e v = n G e v (.c l) + (d G e v (Wi l) + d G e v Ls) ∧ 2 ≤ m G e v ∧
      n G e v (.c l) + d G e v (Wi l) ≤ 1 := fun v hv => by
    have := m_eq (G := G) (e := e) v
    rw [hq v hv, hw v hv] at this
    exact ⟨this, hm v hv, d_tie h v l⟩
  have t0 := t (.w i 0 0) (mem_Wi.2 ⟨0, 0, rfl⟩)
  have t1 := t (.w i 0 1) (mem_Wi.2 ⟨0, 1, rfl⟩)
  have t2 := t (.w i 1 0) (mem_Wi.2 ⟨1, 0, rfl⟩)
  have t3 := t (.w i 1 1) (mem_Wi.2 ⟨1, 1, rfl⟩)
  rw [sum_Wi] at b1 b2 b3 ⊢
  exact four_wings t0 t1 t2 t3 b1 b2 b3

/-! ### All together -/

omit h in
theorem disj : Disjoint Ws Ls := by decide +kernel
omit h in
theorem d_union (v : P) : d G e v (Ws ∪ Ls) = d G e v Ws + d G e v Ls := Finset.sum_union disj
omit h in
theorem sum_d (S T : Finset P) : ∑ v ∈ S, d G e v T = D G e S T := rfl
omit h in
theorem sum_n (S T : Finset P) : ∑ v ∈ S, ∑ u ∈ T, n G e v u = D G e S T := rfl
omit h in
theorem D_eq_zero {S T : Finset P} (h0 : ∀ v ∈ S, d G e v T = 0) : D G e S T = 0 := Finset.sum_eq_zero h0
omit h in
theorem card_Wi : ∀ i, (Wi i).card = 4 := by decide +kernel
omit h in
theorem sum_q (S : Finset P) : ∑ v ∈ S, q G e v = D G e Cs S := by
  rw [D_symm]; exact Finset.sum_congr rfl fun v _ => q_eq v
omit h in
theorem card_Cs : Cs.card = 4 := by decide +kernel
omit h in
theorem card_Ws : Ws.card = 16 := by decide +kernel
omit h in
theorem card_Ls : Ls.card = 9 := by decide +kernel
omit h in
theorem mq (v : P) : ((m G e v : ℤ) - q G e v) = d G e v Ws + d G e v Ls := by
  have := m_eq (G := G) (e := e) v; push_cast [this]; ring

attribute [local irreducible] m q k d n

omit h in
theorem cnt_pos {S : Finset P} {v : P} (hv : v ∈ S) {a b : ℕ} (h1 : m G e v = a) (h2 : q G e v = b) :
    1 ≤ cnt G e S a b := by
  unfold cnt
  exact_mod_cast Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨hv, by rw [h1, h2]⟩⟩

omit h in
theorem of_cnt_pos {S : Finset P} {a b : ℕ} (hc : 1 ≤ cnt G e S a b) : ∃ v ∈ S, m G e v = a ∧ q G e v = b := by
  unfold cnt at hc
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (by exact_mod_cast hc : 0 < (S.filter fun v => (m G e v, q G e v) = (a, b)).card)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
  rw [Prod.mk.injEq] at h2
  exact ⟨v, h1, h2⟩

theorem mPP (j : ℕ) : (∑ v ∈ Ws, if j ≤ m G e v + q G e v + 1 then ((m G e v : ℤ) - q G e v) else 0) +
    (∑ v ∈ Ls, if j ≤ m G e v + q G e v then ((m G e v : ℤ) - q G e v) else 0) ≤
    (∑ v ∈ Ws, if m G e v + q G e v + 1 ≤ 7 - j then ((m G e v : ℤ) - q G e v) else 0) +
    (∑ v ∈ Ls, if m G e v + q G e v ≤ 7 - j then ((m G e v : ℤ) - q G e v) else 0) := by
  have := matching h (Ws ∪ Ls) (Ws ∪ Ls) j
  rw [Finset.sum_union disj, Finset.sum_union disj] at this
  simp only [d_union] at this
  refine le_trans (le_of_eq ?_) (le_trans (Nat.cast_le (α := ℤ).2 this) (le_of_eq ?_))
  all_goals
    rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun v hv => ?_) (Finset.sum_congr rfl fun v hv => ?_)
    · rw [kW h hv, mq, Nat.cast_ite, Nat.cast_add, Nat.cast_zero]
    · rw [kL h hv, mq, Nat.cast_ite, Nat.cast_add, Nat.cast_zero]

theorem mPC (j : ℕ) : (∑ v ∈ Ws, if j ≤ m G e v + q G e v + 1 then (q G e v : ℤ) else 0) +
    (∑ v ∈ Ls, if j ≤ m G e v + q G e v then (q G e v : ℤ) else 0) ≤
    ∑ v ∈ Cs, if m G e v + q G e v ≤ 7 - j then ((m G e v : ℤ) - q G e v) else 0 := by
  have := matching h (Ws ∪ Ls) Cs j
  rw [Finset.sum_union disj] at this
  simp only [d_union, ← q_eq] at this
  refine le_trans (le_of_eq ?_) (le_trans (Nat.cast_le (α := ℤ).2 this) (le_of_eq ?_))
  · rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun v hv => ?_) (Finset.sum_congr rfl fun v hv => ?_)
    · rw [kW h hv, Nat.cast_ite, Nat.cast_zero]
    · rw [kL h hv, Nat.cast_ite, Nat.cast_zero]
  · rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [kC h hv, mq, Nat.cast_ite, Nat.cast_add, Nat.cast_zero]

theorem mCC (j : ℕ) : (∑ v ∈ Cs, if j ≤ m G e v + q G e v then (q G e v : ℤ) else 0) ≤
    ∑ v ∈ Cs, if m G e v + q G e v ≤ 7 - j then (q G e v : ℤ) else 0 := by
  have := matching h Cs Cs j
  simp only [← q_eq] at this
  refine le_trans (le_of_eq ?_) (le_trans (Nat.cast_le (α := ℤ).2 this) (le_of_eq ?_))
  all_goals
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [kC h hv, Nat.cast_ite, Nat.cast_zero]

end

end AtMost37
