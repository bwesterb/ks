import EqualProducts.TwoEleven
import Exchange.Examples
/-!
# Controls

* `ck_meets`: the hypotheses can be met: the 31 rays of Conway and Kochen satisfy condition (1) in the standard frame.
* `frame_matters`: in another frame the same system does not satisfy (1), and does not contain the 31 rays up to a signed
  permutation of *those* axes.  So the hypothesis (1) cannot be left out of `contains_ck`.
* `bound_32_sharp`: 32 cannot be replaced by 33: the 33 rays of Peres satisfy (1) in the standard frame and do not contain the 31.
-/
open scoped InnerProductSpace
open TriangleRules CosineField Exchange.Examples

namespace EqualProducts

/-- The standard frame. -/
noncomputable def std : OrthonormalBasis (Fin 3) ℝ E := EuclideanSpace.basisFun (Fin 3) ℝ

theorem std_inner (p : E) (i : Fin 3) : ⟪std i, p⟫_ℝ = p i := by
  simp [std, EuclideanSpace.inner_single_left]

/-- Coordinates of the rays of `Exchange.Examples.ck` as a function. -/
def zf (v : Fin 31) : Fin 3 → ℤ := ![(z v).1, (z v).2.1, (z v).2.2]
theorem ck_apply (v : Fin 31) (i : Fin 3) : ck v i = (zf v i : ℝ) := by
  fin_cases i <;> simp [ck, vec, zf]

theorem ck_twoEqual : TwoEqual std ck := by
  intro v w hv hw h0
  have key : ∀ v w, (∀ i, zf v i ≠ 0) → (∀ i, zf w i ≠ 0) → Exchange.Examples.dot (z v) (z w) = 0 →
      |zf v 0 * zf w 0| = |zf v 1 * zf w 1| ∨ |zf v 0 * zf w 0| = |zf v 2 * zf w 2| ∨ |zf v 1 * zf w 1| = |zf v 2 * zf w 2| := by
    decide +kernel
  have nz : ∀ {v}, Interior std (ck v) → ∀ i, zf v i ≠ 0 := fun h i => by
    have := h i; rw [std_inner, ck_apply] at this; exact_mod_cast this
  have := key v w (nz hv) (nz hw) (ck_orth.1 h0)
  unfold absProd; simp only [std_inner, ck_apply]
  exact_mod_cast this

/-- **The hypotheses can be met**, with 31 rays. -/
theorem ck_meets : IsKS ck ∧ TwoEqual std ck ∧ Fintype.card (Fin 31) ≤ 32 ∧ ContainsCK std ck :=
  ⟨ck_isKS, ck_twoEqual, by simp, contains_ck std ck_isKS ck_twoEqual (by simp)⟩

/-- Three orthogonal vectors, none of them a ray of the system. -/
def fr : Fin 3 → ℤ × ℤ × ℤ := ![(2, 3, 6), (3, -6, 2), (6, 2, -3)]

/-- **The hypothesis is needed**: in the frame `(2,3,6)/7, (3,-6,2)/7, (6,2,-3)/7` the same 31 rays do not satisfy (1), and do
not contain the 31 rays in the position asked for. -/
theorem frame_matters : ∃ b : OrthonormalBasis (Fin 3) ℝ E, ¬TwoEqual b ck ∧ ¬ContainsCK b ck := by
  have hax : IsAxes fun i => vec (fr i) := by
    refine ⟨fun i h => ?_, fun i j ne => ?_⟩
    · have : ⟪vec (fr i), vec (fr i)⟫_ℝ = 0 := by rw [h]; simp
      rw [inner_vec] at this
      have k : ∀ i, Exchange.Examples.dot (fr i) (fr i) ≠ 0 := by decide +kernel
      exact k i (by exact_mod_cast this)
    · have k : ∀ i j, i ≠ j → Exchange.Examples.dot (fr i) (fr j) = 0 := by decide +kernel
      rw [inner_vec, k i j ne]; simp
  obtain ⟨b, hb⟩ := hax.basis
  have no : ¬ContainsCK b ck := by
    rintro ⟨σ, ε, -, H⟩
    obtain ⟨v, r, -, e⟩ := H 0
    have zero : ∀ i, σ i ≠ 2 → Exchange.Examples.dot (fr i) (z v) = 0 := by
      intro i hi
      have c : ∀ i : Fin 3, i ≠ 2 → ck31 0 i = 0 := by decide +kernel
      have := e i
      rw [c _ hi, hb, real_inner_smul_left] at this
      have n0 : ‖vec (fr i)‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (hax.ne_zero i))
      have := (mul_eq_zero.1 (this.trans (by simp))).resolve_left n0
      unfold ck at this; rw [inner_vec] at this; exact_mod_cast this
    have k : ∀ v, ∀ i j, i ≠ j → ¬(Exchange.Examples.dot (fr i) (z v) = 0 ∧ Exchange.Examples.dot (fr j) (z v) = 0) := by decide +kernel
    refine k v (σ.symm 0) (σ.symm 1) (fun h => absurd (σ.symm.injective h) (by decide)) ⟨zero _ ?_, zero _ ?_⟩ <;> simp
  exact ⟨b, fun h => no (contains_ck b ck_isKS h (by simp)), no⟩

/-! ### The 33 rays of Peres -/

/-- Their numbers among the 133: the axes, the diagonals, the plane rays `(0, 1, ±√2)` and the interiors `(1, ±1, ±√2)`, with
all permutations. -/
def pn (k : Fin 33) : Nat := if k.val < 21 then k.val else k.val + 40
/-- The 33 rays. -/
noncomputable def peres (k : Fin 33) : E := WithLp.toLp 2 (gvec (pn k))

theorem peres_apply (k : Fin 33) (i : Fin 3) : peres k i = gvec (pn k) i := rfl
/-- In numbers: all coordinates are 0, ±1 or ±√2, never two different nonzero ones equal to `√2`. -/
theorem peres_coordinates : ∀ k i, cab (pn k) i ≤ 2 ∧ ∀ j, i ≠ j → ¬(cab (pn k) i = 2 ∧ cab (pn k) j = 2) := by decide +kernel
theorem pn_lt (k : Fin 33) : pn k < 133 := by unfold pn; split_ifs <;> omega

theorem inner_dot (p q : E) : ⟪p, q⟫_ℝ = EqualProducts.dot (fun i => p i) (fun i => q i) := by
  rw [dot_sum, PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

theorem peres_orth {k l : Fin 33} : ⟪peres k, peres l⟫_ℝ = 0 ↔ od (pn k) (pn l) = true := by
  rw [inner_dot, od_iff]; rfl

def pt : List (Fin 33 × Fin 33 × Fin 33) :=
  [(0, 9, 10), (0, 1, 2), (1, 5, 6), (5, 25, 27), (2, 19, 20), (6, 26, 28), (0, 11, 12), (2, 17, 18), (3, 22, 23), (7, 29, 30), (0, 3, 4),
   (4, 21, 24), (1, 13, 14), (1, 15, 16), (8, 31, 32)]

/-- `od` on the numbers of the 33 rays, numbers evaluated first. -/
def odp (k l : Fin 33) : Bool := frc (pn k) fun n => frc (pn l) fun m => od n m
theorem odp_eq (k l : Fin 33) : odp k l = od (pn k) (pn l) := by unfold odp; rw [frc_eq, frc_eq]

/-- No choice of one ray per listed base, pairwise not orthogonal, extends `one`. -/
def pf : List (Fin 33 × Fin 33 × Fin 33) → List (Fin 33) → Bool
  | [], _ => false
  | (a, b, d) :: ts, one =>
    (one.any (fun i => decide (i ≠ a) && odp i a) || pf ts (a :: one)) &&
    (one.any (fun i => decide (i ≠ b) && odp i b) || pf ts (b :: one)) &&
    (one.any (fun i => decide (i ≠ d) && odp i d) || pf ts (d :: one))

theorem pf_sound {c : Set (Fin 33)} (hc : ∀ v ∈ c, ∀ w ∈ c, v ≠ w → ¬od (pn v) (pn w) = true) (ts : List (Fin 33 × Fin 33 × Fin 33)) :
    ∀ one : List (Fin 33), pf ts one = true → (∀ i ∈ one, i ∈ c) → ∃ t ∈ ts, t.1 ∉ c ∧ t.2.1 ∉ c ∧ t.2.2 ∉ c := by
  induction ts with
  | nil => intro one h; simp [pf] at h
  | cons t ts ih =>
    obtain ⟨a, b, d⟩ := t
    intro one h h1
    have go : ∀ e, (one.any (fun i => decide (i ≠ e) && odp i e) || pf ts (e :: one)) = true → e ∈ c →
        ∃ t ∈ ts, t.1 ∉ c ∧ t.2.1 ∉ c ∧ t.2.2 ∉ c := by
      intro e he hec
      rw [Bool.or_eq_true, List.any_eq_true] at he
      rcases he with ⟨i, hi, hie⟩ | he
      · rw [Bool.and_eq_true, decide_eq_true_eq, odp_eq] at hie
        exact absurd hie.2 (hc i (h1 i hi) e hec hie.1)
      · exact ih _ he fun i hi => by
          rcases List.mem_cons.1 hi with rfl | hi
          · exact hec
          · exact h1 i hi
    simp only [pf, Bool.and_eq_true] at h
    by_cases ha : a ∈ c
    · obtain ⟨t, ht, h⟩ := go a h.1.1 ha; exact ⟨t, List.mem_cons_of_mem _ ht, h⟩
    by_cases hb : b ∈ c
    · obtain ⟨t, ht, h⟩ := go b h.1.2 hb; exact ⟨t, List.mem_cons_of_mem _ ht, h⟩
    by_cases hd : d ∈ c
    · obtain ⟨t, ht, h⟩ := go d h.2 hd; exact ⟨t, List.mem_cons_of_mem _ ht, h⟩
    exact ⟨_, List.mem_cons_self, ha, hb, hd⟩

set_option maxRecDepth 100000 in
theorem pn_inj : ∀ k l, pn k = pn l → k = l := by decide +kernel
set_option maxRecDepth 100000 in
theorem pf_pt : pf pt [] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem pt_good : (pt.all fun t => odp t.1 t.2.1 && odp t.1 t.2.2 && odp t.2.1 t.2.2) = true := by decide +kernel

theorem peres_G {k : Fin 33} {v : R3} {r : ℝ} (hr : r ≠ 0) (h : ∀ i, v i = r * gvec (pn k) i) : G v (pn k) := ⟨pn_lt k, r, hr, h⟩

/-- The rays of Peres are a Kochen-Specker system. -/
theorem peres_isKS : IsKS peres := by
  have ne : ∀ v, peres v ≠ 0 := fun v h => gvec_ne (pn_lt v) (by
    ext i; have := congrArg (fun p : E => p i) h; simpa [peres_apply] using this)
  refine ⟨ne, fun v w hvw r h => ?_, fun c hc => ?_⟩
  · have hr : r ≠ 0 := by rintro rfl; exact ne w (by rw [h]; simp)
    have e : ∀ i, gvec (pn w) i = r * gvec (pn v) i := fun i => by
      have := congrArg (fun p : E => p i) h; simpa [peres_apply] using this
    exact hvw (pn_inj _ _ ((peres_G hr e).unique (peres_G (k := w) one_ne_zero fun i => by rw [one_mul])))
  · obtain ⟨⟨a, b, d⟩, ht, h1, h2, h3⟩ := pf_sound (c := c) (fun v hv w hw hne h => hc v hv w hw hne (peres_orth.2 h)) pt [] pf_pt
      (fun i hi => absurd hi List.not_mem_nil)
    have k := List.all_eq_true.1 pt_good _ ht
    simp only [Bool.and_eq_true] at k
    obtain ⟨⟨k1, k2⟩, k3⟩ := k
    rw [odp_eq] at k1 k2 k3
    have df : ∀ {a b : Fin 33}, od (pn a) (pn b) = true → a ≠ b := by rintro a b h rfl; exact od_self (pn_lt a) h
    exact ⟨a, b, d, df k1, df k2, df k3, peres_orth.2 k1, peres_orth.2 k2, peres_orth.2 k3, h1, h2, h3⟩

theorem gvec_abs {n m : ℕ} {i j : Fin 3} (h1 : cab n i ≠ 0) (h2 : cab m i ≠ 0) (h3 : cab n j ≠ 0) (h4 : cab m j ≠ 0)
    (h : cab n i + cab m i = cab n j + cab m j) : |gvec n i * gvec m i| = |gvec n j * gvec m j| := by
  have a : ∀ {n i}, cab n i ≠ 0 → |gvec n i| = (√2) ^ (cab n i - 1) := by
    intro n i h; unfold gvec; rw [ite_eq_right h, abs_mul, abs_of_pos (pow_pos lam_pos _)]; cases cng n i <;> simp
  rw [abs_mul, abs_mul, a h1, a h2, a h3, a h4, ← pow_add, ← pow_add]; congr 1; omega

/-- Equal products in exponents. -/
def sums (n m : Nat) : Bool :=
  cond (od n m) (Nat.beq (cab n 0) 0 || Nat.beq (cab m 0) 0 || Nat.beq (cab n 1) 0 || Nat.beq (cab m 1) 0 || Nat.beq (cab n 2) 0 || Nat.beq (cab m 2) 0 ||
    Nat.beq (cab n 0 + cab m 0) (cab n 1 + cab m 1) || Nat.beq (cab n 0 + cab m 0) (cab n 2 + cab m 2) || Nat.beq (cab n 1 + cab m 1) (cab n 2 + cab m 2)) true
theorem sums_ok : all 73 (fun n => all 73 fun m => cond (Nat.ble 61 n && Nat.ble 61 m) (sums n m) true) = true := by decide +kernel
theorem low_plane : ∀ n, n < 21 → cab n 0 = 0 ∨ cab n 1 = 0 ∨ cab n 2 = 0 := by decide +kernel
theorem peres_sums (v w : Fin 33) (h0 : cab (pn v) 0 ≠ 0) (g0 : cab (pn w) 0 ≠ 0) (h1 : cab (pn v) 1 ≠ 0) (g1 : cab (pn w) 1 ≠ 0)
    (h2 : cab (pn v) 2 ≠ 0) (g2 : cab (pn w) 2 ≠ 0) (o : od (pn v) (pn w) = true) :
    cab (pn v) 0 + cab (pn w) 0 = cab (pn v) 1 + cab (pn w) 1 ∨ cab (pn v) 0 + cab (pn w) 0 = cab (pn v) 2 + cab (pn w) 2 ∨
      cab (pn v) 1 + cab (pn w) 1 = cab (pn v) 2 + cab (pn w) 2 := by
  have r : ∀ v : Fin 33, pn v < 21 ∨ 61 ≤ pn v ∧ pn v < 73 := fun v => by unfold pn; split_ifs <;> omega
  have hv : 61 ≤ pn v ∧ pn v < 73 := (r v).resolve_left fun h => by have := low_plane _ h; tauto
  have hw : 61 ≤ pn w ∧ pn w < 73 := (r w).resolve_left fun h => by have := low_plane _ h; tauto
  have := all_iff (all_iff sums_ok _ hv.2) _ hw.2
  rw [show (Nat.ble 61 (pn v) && Nat.ble 61 (pn w)) = true by rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact ⟨hv.1, hw.1⟩, Bool.cond_true] at this
  unfold sums at this
  rw [o, Bool.cond_true] at this
  simp only [Bool.or_eq_true, Nat.beq_eq] at this
  tauto

/-- **32 is sharp**: the 33 rays of Peres are a system, satisfy (1) in the standard frame and do not contain the 31 rays of Conway
and Kochen in any of the positions. -/
theorem bound_32_sharp : IsKS peres ∧ TwoEqual std peres ∧ Fintype.card (Fin 33) = 33 ∧ ¬ContainsCK std peres := by
  refine ⟨peres_isKS, fun v w hv hw h0 => ?_, by simp, ?_⟩
  · have nz : ∀ {v}, Interior std (peres v) → ∀ i, cab (pn v) i ≠ 0 := fun h i => by
      have := h i; rw [std_inner, peres_apply] at this; exact gvec_zero.not.1 this
    unfold absProd; simp only [std_inner, peres_apply]
    have a := nz hv; have b := nz hw
    rcases peres_sums v w (a 0) (b 0) (a 1) (b 1) (a 2) (b 2) (peres_orth.1 h0) with h | h | h
    · exact .inl (gvec_abs (a _) (b _) (a _) (b _) h)
    · exact .inr (.inl (gvec_abs (a _) (b _) (a _) (b _) h))
    · exact .inr (.inr (gvec_abs (a _) (b _) (a _) (b _) h))
  · rintro ⟨σ, ε, he, H⟩
    obtain ⟨v, r, hr, e⟩ := H 5
    have e1 := e (σ.symm 1); have e2 := e (σ.symm 2)
    rw [Equiv.apply_symm_apply, std_inner, peres_apply] at e1 e2
    rw [show ck31 5 1 = 1 by decide +kernel] at e1; rw [show ck31 5 2 = 2 by decide +kernel] at e2
    have n1 : gvec (pn v) (σ.symm 1) ≠ 0 := by rw [e1]; simp [hr, act_ne he]
    have n2 : gvec (pn v) (σ.symm 2) ≠ 0 := by rw [e2]; simp [hr, act_ne he]
    have ab : |gvec (pn v) (σ.symm 2)| = 2 * |gvec (pn v) (σ.symm 1)| := by
      have o : ∀ i, |ε i| = 1 := fun i => by rcases he i with h | h <;> rw [h] <;> simp
      rw [e1, e2]; simp only [abs_mul, o]; norm_num; ring
    have x := ex_neg_two n1 n2 ab
    rw [gvec_ex (gvec_zero.not.1 n1) (gvec_zero.not.1 n2)] at x
    have x : ((cab (pn v) (σ.symm 1) : ℤ) - (cab (pn v) (σ.symm 2) : ℤ)) = -2 := by exact_mod_cast x
    have := (peres_coordinates v (σ.symm 2)).1
    have := gvec_zero.not.1 n1
    omega

end EqualProducts
