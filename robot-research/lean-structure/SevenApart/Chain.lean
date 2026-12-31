import SevenApart.Search
import SevenApart.Linked
import Mathlib.Data.List.GetD

/-!
# No blocked triple (027e, section 2)

`Blocked v k d X y C`: `k` rays `X 1, …, X k` have been selected one after the other because the two other rays `y j 0`, `y j 1`
of a triple of `X j` were not available, and all three rays of a last triple `y (k+1) 0, 1, 2` are not available either.  The
*cause* `C j i` is 0 if the height of `y j i` is at most `d`, else the number of an earlier selected ray at a right angle to it.
-/

open Real
open scoped InnerProductSpace
open TriangleRules

namespace SevenApart

/-- Number of unavailable rays recorded in row `j`. -/
def size (k j : ℕ) : ℕ := if j = k + 1 then 3 else 2

structure Blocked (v : E) (k : ℕ) (d : ℝ) (X : ℕ → E) (y : ℕ → ℕ → E) (C : ℕ → ℕ → ℕ) : Prop where
  unit : ‖v‖ = 1
  d_nonneg : 0 ≤ d
  sel : ∀ j, 1 ≤ j → j ≤ k → ‖X j‖ = 1 ∧ ⟪X j, y j 0⟫_ℝ = 0 ∧ ⟪X j, y j 1⟫_ℝ = 0
  two : ∀ j, 1 ≤ j → j ≤ k + 1 → ‖y j 0‖ = 1 ∧ ‖y j 1‖ = 1 ∧ ⟪y j 0, y j 1⟫_ℝ = 0
  third : ‖y (k + 1) 2‖ = 1 ∧ ⟪y (k + 1) 0, y (k + 1) 2⟫_ℝ = 0 ∧ ⟪y (k + 1) 1, y (k + 1) 2⟫_ℝ = 0
  cause : ∀ j i, 1 ≤ j → j ≤ k + 1 → i < size k j →
    C j i = 0 ∧ ⟪v, y j i⟫_ℝ ^ 2 ≤ d ∨ 1 ≤ C j i ∧ C j i < j ∧ ⟪y j i, X (C j i)⟫_ℝ = 0
  sorted : ∀ j i i', 1 ≤ j → j ≤ k + 1 → i < i' → i' < size k j → C j i' = 0 ∨ C j i ≠ 0 ∧ C j i < C j i'

theorem root_sound (x : ℕ) : √(x : ℝ) ≤ root x := by
  have h : x ≤ root x * root x := by
    unfold root
    simp only []
    cases h : Nat.ble x ((newt x 7 (2 ^ (Nat.log2 x / 2 + 1)) + 1) * (newt x 7 (2 ^ (Nat.log2 x / 2 + 1)) + 1))
    · rw [Bool.cond_false]; exact Nat.le_mul_self x
    · rw [Bool.cond_true]; exact Nat.le_of_ble_eq_true h
  rw [sqrt_le_left (by positivity), sq]
  exact_mod_cast h

theorem hh_sound (F K : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : HH (F * δ) (K * δ) ≤ hh F K * δ := by
  have h1 : HH (F * δ) (K * δ) = HH F K * δ := by
    unfold HH
    rw [show (K : ℝ) * δ * (3 * (F * δ) + K * δ) = (K * (3 * F + K)) * δ ^ 2 by ring, sqrt_mul (by positivity), sqrt_sq hδ]; ring
  rw [h1]
  refine mul_le_mul_of_nonneg_right ?_ hδ
  have h2 := root_sound (16 * (K * (3 * F + K)))
  have h3 : √((16 * (K * (3 * F + K)) : ℕ) : ℝ) = 4 * √(K * (3 * F + K)) := by
    push_cast
    rw [sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [h3] at h2
  have h4 : 12 * F + 5 * K + root (16 * (K * (3 * F + K))) ≤ 9 * hh F K := by unfold hh; omega
  have h5 : (12 * F + 5 * K + root (16 * (K * (3 * F + K))) : ℝ) ≤ 9 * hh F K := by exact_mod_cast h4
  unfold HH
  linarith

/-- The meaning of a row. -/
structure RowOK (v : E) (δ : ℝ) (X : ℕ → E) (C : ℕ → ℕ → ℕ) (j : ℕ) (r : Row) : Prop where
  idx : r.idx = j
  p : r.p = C j 0
  q : r.q = C j 1
  f : 1 - ⟪v, X j⟫_ℝ ^ 2 ≤ r.f * δ
  sp : C j 0 ≠ 0 → ∀ u w : E, ‖u‖ = 1 → ‖w‖ = 1 → ⟪u, X (C j 0)⟫_ℝ = 0 → ⟪w, X j⟫_ℝ = 0 → ⟪u, w⟫_ℝ = 0 →
    ⟪v, u⟫_ℝ ^ 2 + ⟪v, w⟫_ℝ ^ 2 ≤ r.sp * δ
  sq : C j 1 ≠ 0 → ∀ u w : E, ‖u‖ = 1 → ‖w‖ = 1 → ⟪u, X (C j 1)⟫_ℝ = 0 → ⟪w, X j⟫_ℝ = 0 → ⟪u, w⟫_ℝ = 0 →
    ⟪v, u⟫_ℝ ^ 2 + ⟪v, w⟫_ℝ ^ 2 ≤ r.sq * δ

/-- The rows `R j, …, R 1`. -/
def lst (R : ℕ → Row) : ℕ → List Row
  | 0 => []
  | j + 1 => R (j + 1) :: lst R j

theorem lst_length (R : ℕ → Row) (j : ℕ) : (lst R j).length = j := by induction j with
  | zero => rfl
  | succ j ih => rw [lst, List.length_cons, ih]

theorem lst_congr {R R' : ℕ → Row} {j : ℕ} (h : ∀ i ≤ j, R i = R' i) : lst R j = lst R' j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [lst, lst, h _ le_rfl, ih fun i hi => h i (by omega)]

theorem mem_lst (R : ℕ → Row) {i j : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ j) : R i ∈ lst R j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [lst]
    rcases Nat.lt_or_ge j i with h | h
    · rw [show i = j + 1 by omega]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem allP_sound {g : Row → Row → Bool} {R : ℕ → Row} {j : ℕ} (h : allP g (lst R j) = true) {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hb : b ≤ j) : g (R a) (R b) = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [lst, allP, Bool.and_eq_true, List.all_eq_true] at h
    rcases Nat.lt_or_ge j b with h' | h'
    · rw [show b = j + 1 by omega]; exact h.1 _ (mem_lst R ha (by omega))
    · exact ih h.2 h'

theorem allT_sound {g : Row → Row → Row → Bool} {R : ℕ → Row} {j : ℕ} (h : allT g (lst R j) = true) {a b c : ℕ} (ha : 1 ≤ a)
    (hab : a < b) (hbc : b < c) (hc : c ≤ j) : g (R a) (R b) (R c) = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [lst, allT, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge j c with h' | h'
    · rw [show c = j + 1 by omega]; exact allP_sound (g := fun a b => g a b (R (j + 1))) h.1 ha hab (by omega)
    · exact ih h.2 h'

variable {v : E} {k : ℕ} {d δ : ℝ} {X : ℕ → E} {y : ℕ → ℕ → E} {C : ℕ → ℕ → ℕ}

theorem height_le (hv : ‖v‖ = 1) {a : ℕ} {ra : Row} (ha : RowOK v δ X C a ra) (hX : ‖X a‖ = 1) {u : E} (hu : ‖u‖ = 1)
    (h : ⟪u, X a⟫_ℝ = 0) : ⟪v, u⟫_ℝ ^ 2 ≤ ra.f * δ := by
  have := bessel_two (v := v) hu hX h
  rw [hv] at this
  linarith [ha.f]

theorem pr_sound (B : Blocked v k d X y C) {a b : ℕ} {ra rb : Row} (ha : RowOK v δ X C a ra) (hb : RowOK v δ X C b rb)
    (a1 : 1 ≤ a) (hab : a < b) (hbk : b ≤ k) {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (ua : ⟪u, X a⟫_ℝ = 0) (wb : ⟪w, X b⟫_ℝ = 0)
    (uw : ⟪u, w⟫_ℝ = 0) : ⟪v, u⟫_ℝ ^ 2 + ⟪v, w⟫_ℝ ^ 2 ≤ pr ra rb * δ := by
  have h1 := height_le B.unit ha (B.sel a a1 (by omega)).1 hu ua
  have h2 := height_le B.unit hb (B.sel b (by omega) hbk).1 hw wb
  have h3 : ⟪v, u⟫_ℝ ^ 2 + ⟪v, w⟫_ℝ ^ 2 ≤ ((ra.f + rb.f : ℕ) : ℝ) * δ := by push_cast; linarith
  have mn : ∀ m n : ℕ, ⟪v, u⟫_ℝ ^ 2 + ⟪v, w⟫_ℝ ^ 2 ≤ (m : ℝ) * δ → ⟪v, u⟫_ℝ ^ 2 + ⟪v, w⟫_ℝ ^ 2 ≤ (n : ℝ) * δ →
      ⟪v, u⟫_ℝ ^ 2 + ⟪v, w⟫_ℝ ^ 2 ≤ ((min m n : ℕ) : ℝ) * δ := by
    intro m n hm hn; rcases min_choice m n with h | h <;> rw [h] <;> assumption
  unfold pr
  cases e1 : Nat.beq rb.p ra.idx
  · rw [Bool.cond_false]
    cases e2 : Nat.beq rb.q ra.idx
    · rw [Bool.cond_false]; exact h3
    · rw [Bool.cond_true]
      have e := Eq.mp Nat.beq_eq e2
      rw [hb.q, ha.idx] at e
      exact mn _ _ h3 (hb.sq (by omega) u w hu hw (by rw [e]; exact ua) wb uw)
  · rw [Bool.cond_true]
    have e := Eq.mp Nat.beq_eq e1
    rw [hb.p, ha.idx] at e
    exact mn _ _ h3 (hb.sp (by omega) u w hu hw (by rw [e]; exact ua) wb uw)

/-- Heights in a complete triple. -/
theorem sum_one (hv : ‖v‖ = 1) {a b c : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) (hac : ⟪a, c⟫_ℝ = 0)
    (hbc : ⟪b, c⟫_ℝ = 0) : ⟪v, a⟫_ℝ ^ 2 + ⟪v, b⟫_ℝ ^ 2 + ⟪v, c⟫_ℝ ^ 2 = 1 := by
  have h := expand ha hb hc hab hac hbc v
  have h2 : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  nth_rw 2 [h] at h2
  simp only [inner_add_right, real_inner_smul_right] at h2
  linarith

/-- The new row describes the next selected ray. -/
theorem row_ok (B : Blocked v k d X y C) (hδ : 0 ≤ δ) (hd : d ≤ UNIT * δ) {R : ℕ → Row} {j : ℕ} (hR : ∀ i, 1 ≤ i → i ≤ j → RowOK v δ X C i (R i))
    (hj : j + 1 ≤ k) : ∃ r, RowOK v δ X C (j + 1) r ∧ (r = row0 (j + 1) ∨ (∃ a, 1 ≤ a ∧ a ≤ j ∧ r = row1 (j + 1) (R a)) ∨
      ∃ a b, 1 ≤ a ∧ a < b ∧ b ≤ j ∧ r = row2 (j + 1) (R a) (R b)) := by
  obtain ⟨x1, xy0, xy1⟩ := B.sel (j + 1) (by omega) hj
  obtain ⟨y0, y1, y01⟩ := B.two (j + 1) (by omega) (by omega)
  have s := sum_one B.unit x1 y0 y1 xy0 xy1 y01
  have sz : size k (j + 1) = 2 := ite_eq_right (by omega)
  have c0 := B.cause (j + 1) 0 (by omega) (by omega) (by omega)
  have c1 := B.cause (j + 1) 1 (by omega) (by omega) (by omega)
  have so := B.sorted (j + 1) 0 1 (by omega) (by omega) (by omega) (by omega)
  have hv2 : ‖v‖ ^ 2 = 1 := by rw [B.unit]; norm_num
  rcases c1 with ⟨e1, l1⟩ | ⟨a1, b1, o1⟩
  · rcases c0 with ⟨e0, l0⟩ | ⟨a0, b0, o0⟩
    · refine ⟨row0 (j + 1), ⟨rfl, e0.symm, e1.symm, ?_, fun h => absurd e0 h, fun h => absurd e1 h⟩, Or.inl rfl⟩
      simp only [row0]; push_cast; linarith
    · have ra := hR _ a0 (by omega)
      have hX := (B.sel _ a0 (by omega)).1
      refine ⟨row1 (j + 1) (R (C (j + 1) 0)), ⟨rfl, ra.idx, e1.symm, ?_, fun _ u w hu hw ua wb uw => ?_, fun h => absurd e1 h⟩,
        Or.inr (Or.inl ⟨_, a0, by omega, rfl⟩)⟩
      · have := height_le B.unit ra hX y0 o0
        simp only [row1]; push_cast; linarith
      · exact (linked (F := (R (C (j + 1) 0)).f * δ) hX x1 y0 y1 hu hw xy0 xy1 y01 o0 ua wb uw (by rw [hv2]; exact ra.f)
          (l1.trans hd)).trans (hh_sound _ _ hδ)
  · obtain ⟨n0, hlt⟩ := so.resolve_left (by omega)
    obtain ⟨a0, b0, o0⟩ := c0.resolve_left (fun h => n0 h.1)
    have ra := hR _ a0 (by omega)
    have rb := hR _ a1 (by omega)
    have hXa := (B.sel _ a0 (by omega)).1
    have hXb := (B.sel _ a1 (by omega)).1
    refine ⟨row2 (j + 1) (R (C (j + 1) 0)) (R (C (j + 1) 1)), ⟨rfl, ra.idx, rb.idx, ?_, fun _ u w hu hw ua wb uw => ?_,
      fun _ u w hu hw ua wb uw => ?_⟩, Or.inr (Or.inr ⟨_, _, a0, hlt, by omega, rfl⟩)⟩
    · have := pr_sound B ra rb a0 hlt (by omega) y0 y1 o0 o1 y01
      simp only [row2]; linarith
    · exact (linked (F := (R (C (j + 1) 0)).f * δ) hXa x1 y0 y1 hu hw xy0 xy1 y01 o0 ua wb uw (by rw [hv2]; exact ra.f) (height_le B.unit rb hXb y1 o1)).trans
        (hh_sound _ _ hδ)
    · exact (linked (F := (R (C (j + 1) 1)).f * δ) hXb x1 y1 y0 hu hw xy1 xy0 (by rw [real_inner_comm]; exact y01) o1 ua wb uw (by rw [hv2]; exact rb.f)
        (height_le B.unit ra hXa y0 o0)).trans (hh_sound _ _ hδ)

/-! ### Certificates apply -/

/-- The unavailable occurrences in one list. -/
def flat {α : Type} (k : ℕ) (y : ℕ → ℕ → α) (n : ℕ) : α := if n < 2 * k then y (n / 2 + 1) (n % 2) else y (k + 1) (n - 2 * k)

theorem key_get (R : ℕ → Row) (hR : ∀ i, 1 ≤ i → i ≤ k → (R i).p = C i 0 ∧ (R i).q = C i 1) (j : ℕ) (hj : j ≤ k) (L : List ℕ) (n : ℕ) :
    (key (lst R j) L).getD n 0 = if n < 2 * j then C (n / 2 + 1) (n % 2) else L.getD (n - 2 * j) 0 := by
  induction j generalizing L with
  | zero => simp [lst, key]
  | succ j ih =>
    rw [lst, key, ih (by omega)]
    obtain ⟨h1, h2⟩ := hR (j + 1) (by omega) hj
    by_cases h : n < 2 * j
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h]
      by_cases h' : n < 2 * (j + 1)
      · rw [ite_eq_left h']
        rcases (by omega : n = 2 * j ∨ n = 2 * j + 1) with rfl | rfl
        · rw [Nat.sub_self, show 2 * j / 2 = j by omega, show 2 * j % 2 = 0 by omega, ← h1]; rfl
        · rw [show 2 * j + 1 - 2 * j = 1 by omega, show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega, ← h2]; rfl
      · rw [ite_eq_right h', show n - 2 * j = n - 2 * (j + 1) + 2 by omega]; rfl

theorem vecs (B : Blocked v k d X y C) :
    Vecs (fun n => ⟪v, flat k y n⟫_ℝ • flat k y n) (flat k C) k d := by
  have fl : ∀ j i, 1 ≤ j → j ≤ k → i < 2 → flat k y (2 * (j - 1) + i) = y j i ∧ flat k C (2 * (j - 1) + i) = C j i := by
    intro j i h1 h2 h3
    unfold flat
    rw [ite_eq_left (by omega), ite_eq_left (by omega), show (2 * (j - 1) + i) / 2 + 1 = j by omega, show (2 * (j - 1) + i) % 2 = i by omega]
    exact ⟨rfl, rfl⟩
  have fl' : ∀ i, flat k y (2 * k + i) = y (k + 1) i ∧ flat k C (2 * k + i) = C (k + 1) i := by
    intro i; unfold flat; rw [ite_eq_right (by omega), ite_eq_right (by omega), show 2 * k + i - 2 * k = i by omega]; exact ⟨rfl, rfl⟩
  -- every occurrence is a member of a row
  have pos : ∀ n < 2 * k + 3, ∃ j i, 1 ≤ j ∧ j ≤ k + 1 ∧ i < size k j ∧ flat k y n = y j i ∧ flat k C n = C j i ∧
      n = base k n + i ∧ ∀ i' < i, flat k y (base k n + i') = y j i' := by
    intro n hn
    by_cases h : n < 2 * k
    · have b : base k n = 2 * (n / 2 + 1 - 1) := by unfold base; rw [Eq.mpr Nat.blt_eq h, Bool.cond_true]; omega
      refine ⟨n / 2 + 1, n % 2, by omega, by omega, by unfold size; split_ifs <;> omega, ite_eq_left h, ite_eq_left h, by omega, fun i' hi' => ?_⟩
      rw [b]; exact (fl _ i' (by omega) (by omega) (by omega)).1
    · have b : base k n = 2 * k := by
        unfold base; rw [Bool.eq_false_iff.2 (fun h' => h (Eq.mp Nat.blt_eq h')), Bool.cond_false]
      exact ⟨k + 1, n - 2 * k, by omega, le_rfl, by unfold size; rw [ite_eq_left rfl]; omega, ite_eq_right h, ite_eq_right h, by omega,
        fun i' _ => by rw [b]; exact (fl' i').1⟩
  have nrm : ∀ j i, 1 ≤ j → j ≤ k + 1 → i < size k j → ‖y j i‖ = 1 := by
    intro j i h1 h2 h3
    have h := B.two j h1 h2
    unfold size at h3
    split_ifs at h3 with hj
    · interval_cases i
      · exact h.1
      · exact h.2.1
      · rw [hj]; exact B.third.1
    · interval_cases i
      · exact h.1
      · exact h.2.1
  have ort : ∀ j i i', 1 ≤ j → j ≤ k + 1 → i < size k j → i' < i → ⟪y j i, y j i'⟫_ℝ = 0 := by
    intro j i i' h1 h2 h3 h4
    have h := B.two j h1 h2
    rw [real_inner_comm]
    unfold size at h3
    split_ifs at h3 with hj
    · rcases (by omega : i' = 0 ∧ i = 1 ∨ i' = 0 ∧ i = 2 ∨ i' = 1 ∧ i = 2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h.2.2
      · rw [hj]; exact B.third.2.1
      · rw [hj]; exact B.third.2.2
    · obtain ⟨rfl, rfl⟩ : i' = 0 ∧ i = 1 := by omega
      exact h.2.2
  have nb : ∀ a : E, ‖a‖ = 1 → ‖⟪v, a⟫_ℝ • a‖ ^ 2 = ⟪v, a⟫_ℝ ^ 2 := fun a ha => by
    rw [norm_smul, ha, mul_one, Real.norm_eq_abs, sq_abs]
  -- b · A = v·b - ..., for a vector `a` at a right angle to `x`
  have proj : ∀ a x p q : E, ‖x‖ = 1 → ‖p‖ = 1 → ‖q‖ = 1 → ⟪x, p⟫_ℝ = 0 → ⟪x, q⟫_ℝ = 0 → ⟪p, q⟫_ℝ = 0 → ⟪a, x⟫_ℝ = 0 →
      ⟪v, a⟫_ℝ ^ 2 = ⟪⟪v, a⟫_ℝ • a, ⟪v, p⟫_ℝ • p⟫_ℝ + ⟪⟪v, a⟫_ℝ • a, ⟪v, q⟫_ℝ • q⟫_ℝ := by
    intro a x p q hx hp hq h1 h2 h3 h4
    have e : ⟪a, v⟫_ℝ = ⟪v, p⟫_ℝ * ⟪a, p⟫_ℝ + ⟪v, q⟫_ℝ * ⟪a, q⟫_ℝ := by
      conv_lhs => rw [expand hx hp hq h1 h2 h3 v]
      simp only [inner_add_right, real_inner_smul_right, h4]; ring
    simp only [real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm] at e
    rw [sq]; nth_rw 2 [e]; ring
  have y3 := B.two (k + 1) (by omega) le_rfl
  refine ⟨fun n hn h0 => ?_, fun n hn h0 => ?_, fun n hn m h1 h2 => ?_, fun n hn => ?_, ?_⟩
  · obtain ⟨j, i, h1, h2, h3, h4, h5, -, -⟩ := pos n hn
    simp only [h4]
    rw [nb _ (nrm j i h1 h2 h3)]
    rcases B.cause j i h1 h2 h3 with h | h
    · exact h.2
    · rw [← h5, h0] at h; omega
  · obtain ⟨j, i, h1, h2, h3, h4, h5, -, -⟩ := pos n hn
    rcases B.cause j i h1 h2 h3 with h | ⟨c1, c2, c3⟩
    · exact absurd (h5.trans h.1) h0
    · have g0 := (fl (C j i) 0 c1 (by omega) (by omega)).1
      have g1 := (fl (C j i) 1 c1 (by omega) (by omega)).1
      simp only [h4, h5]
      rw [show 2 * C j i - 2 = 2 * (C j i - 1) + 0 by omega, show 2 * C j i - 1 = 2 * (C j i - 1) + 1 by omega, g0, g1, nb _ (nrm j i h1 h2 h3)]
      obtain ⟨s1, s2, s3⟩ := B.sel (C j i) c1 (by omega)
      obtain ⟨t1, t2, t3⟩ := B.two (C j i) c1 (by omega)
      exact proj _ _ _ _ s1 t1 t2 s2 s3 t3 c3
  · obtain ⟨j, i, h3, h4, h5, h6, -, h8, h9⟩ := pos n hn
    have := h9 (m - base k n) (by omega)
    rw [show base k n + (m - base k n) = m by omega] at this
    simp only [h6, this, real_inner_smul_left, real_inner_smul_right, ort j i _ h3 h4 h5 (show m - base k n < i by omega), mul_zero]
  · obtain ⟨j, i, h1, h2, h3, h4, -, -, -⟩ := pos n (by omega)
    have f0 := (fl' 0).1
    rw [add_zero] at f0
    simp only [h4, f0, (fl' 1).1, (fl' 2).1]
    rw [nb _ (nrm j i h1 h2 h3)]
    have e : ⟪y j i, v⟫_ℝ = ⟪v, y (k + 1) 0⟫_ℝ * ⟪y j i, y (k + 1) 0⟫_ℝ + ⟪v, y (k + 1) 1⟫_ℝ * ⟪y j i, y (k + 1) 1⟫_ℝ +
        ⟪v, y (k + 1) 2⟫_ℝ * ⟪y j i, y (k + 1) 2⟫_ℝ := by
      conv_lhs => rw [expand y3.1 y3.2.1 B.third.1 y3.2.2 B.third.2.1 B.third.2.2 v]
      simp only [inner_add_right, real_inner_smul_right]
    simp only [real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm] at e
    rw [sq]; nth_rw 2 [e]; ring
  · have f0 := (fl' 0).1
    rw [add_zero] at f0
    simp only [f0, (fl' 1).1, (fl' 2).1]
    rw [nb _ y3.1, nb _ y3.2.1, nb _ B.third.1]
    exact sum_one B.unit y3.1 y3.2.1 B.third.1 y3.2.2 B.third.2.1 B.third.2.2


/-- The last triple with causes `c₀ c₁ c₂` and cost `val`. -/
theorem leaf_sound {P : Par} (B : Blocked v P.k d X y C) (hδ : d = UNIT * δ) (hden : 0 < P.den) (hd : d ≤ (P.num : ℝ) / P.den)
    {R : ℕ → Row} (hR : ∀ i, 1 ≤ i → i ≤ P.k → RowOK v δ X C i (R i)) {c₀ c₁ c₂ val : ℕ} (h : leaf P (lst R P.k) c₀ c₁ c₂ val = true)
    (e₀ : c₀ = C (P.k + 1) 0) (e₁ : c₁ = C (P.k + 1) 1) (e₂ : c₂ = C (P.k + 1) 2)
    (hval : ⟪v, y (P.k + 1) 0⟫_ℝ ^ 2 + ⟪v, y (P.k + 1) 1⟫_ℝ ^ 2 + ⟪v, y (P.k + 1) 2⟫_ℝ ^ 2 ≤ val * δ) : False := by
  have hden' : (0 : ℝ) < P.den := by exact_mod_cast hden
  have U0 : (0 : ℝ) < UNIT := by unfold UNIT; norm_num
  unfold leaf at h
  rw [Bool.or_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨l, hl, h⟩
  · have h1 : val * P.num < UNIT * P.den := Eq.mp Nat.blt_eq h
    have h2 : (val : ℝ) * P.num < UNIT * P.den := by exact_mod_cast h1
    have y3 := B.two (P.k + 1) (by omega) le_rfl
    rw [sum_one B.unit y3.1 y3.2.1 B.third.1 y3.2.2 B.third.2.1 B.third.2.2] at hval
    have h3 : d * P.den ≤ P.num := by rwa [le_div_iff₀ hden'] at hd
    have h4 : (val : ℝ) * (d * P.den) ≤ val * P.num := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    have h5 : UNIT * P.den ≤ (val * δ) * (UNIT * P.den) := le_mul_of_one_le_left (by positivity) hval
    rw [hδ] at h4
    linarith
  · rw [Bool.and_eq_true, beq_iff_eq] at h
    refine certOK_sound h.2 hden hd (cc := flat P.k C) (fun j hj => ?_) (vecs B)
    have e : (l.map Rec.c).getD j 0 = l[j].c := by
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
    rw [← e, h.1, key_get R (fun i h1 h2 => ⟨(hR i h1 h2).p, (hR i h1 h2).q⟩) P.k le_rfl]
    unfold flat
    split_ifs with h'
    · rfl
    · have hlen : l.length = 2 * P.k + 3 := by
        have := h.2
        simp only [certOK, Bool.and_eq_true] at this
        exact Eq.mp Nat.beq_eq this.1.1.1
      rcases (by omega : j - 2 * P.k = 0 ∨ j - 2 * P.k = 1 ∨ j - 2 * P.k = 2) with h | h | h <;> rw [h]
      · exact e₀
      · exact e₁
      · exact e₂

theorem leaves_sound {P : Par} (B : Blocked v P.k d X y C) (hδ : d = UNIT * δ) (hden : 0 < P.den) (hd : d ≤ (P.num : ℝ) / P.den)
    {R : ℕ → Row} (hR : ∀ i, 1 ≤ i → i ≤ P.k → RowOK v δ X C i (R i)) : leaves P (lst R P.k) ≠ true := by
  intro h
  have U0 : (0 : ℝ) < UNIT := by unfold UNIT; norm_num
  have δ0 : 0 ≤ δ := by
    have := B.d_nonneg; rw [hδ] at this; exact nonneg_of_mul_nonneg_right this U0
  simp only [leaves, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨g0, g1⟩, g2⟩, g3⟩ := h
  have y3 := B.two (P.k + 1) (by omega) le_rfl
  have z3 := B.third
  have sz : size P.k (P.k + 1) = 3 := ite_eq_left rfl
  have c0 := B.cause (P.k + 1) 0 (by omega) le_rfl (by omega)
  have c1 := B.cause (P.k + 1) 1 (by omega) le_rfl (by omega)
  have c2 := B.cause (P.k + 1) 2 (by omega) le_rfl (by omega)
  have s01 := B.sorted (P.k + 1) 0 1 (by omega) le_rfl (by omega) (by omega)
  have s12 := B.sorted (P.k + 1) 1 2 (by omega) le_rfl (by omega) (by omega)
  have ht : ∀ i, 1 ≤ C (P.k + 1) i → C (P.k + 1) i < P.k + 1 → ‖y (P.k + 1) i‖ = 1 → ⟪y (P.k + 1) i, X (C (P.k + 1) i)⟫_ℝ = 0 →
      ⟪v, y (P.k + 1) i⟫_ℝ ^ 2 ≤ (R (C (P.k + 1) i)).f * δ := fun i h1 h2 h3 h4 =>
    height_le B.unit (hR _ h1 (by omega)) (B.sel _ h1 (by omega)).1 h3 h4
  have prs := fun {i i'} (a1 : 1 ≤ C (P.k + 1) i) (hlt : C (P.k + 1) i < C (P.k + 1) i') (hb : C (P.k + 1) i' < P.k + 1)
      (u1 : ‖y (P.k + 1) i‖ = 1) (u2 : ‖y (P.k + 1) i'‖ = 1) (o1 : ⟪y (P.k + 1) i, X (C (P.k + 1) i)⟫_ℝ = 0)
      (o2 : ⟪y (P.k + 1) i', X (C (P.k + 1) i')⟫_ℝ = 0) (o : ⟪y (P.k + 1) i, y (P.k + 1) i'⟫_ℝ = 0) =>
    pr_sound B (hR _ a1 (by omega)) (hR _ (by omega) (by omega)) a1 hlt (by omega) u1 u2 o1 o2 o
  rcases c0 with ⟨e0, l0⟩ | ⟨a0, b0, o0⟩
  · have e1 : C (P.k + 1) 1 = 0 := by rcases s01 with h | h; exacts [h, absurd e0 h.1]
    have e2 : C (P.k + 1) 2 = 0 := by rcases s12 with h | h; exacts [h, absurd e1 h.1]
    have l1 := c1.resolve_right (by omega)
    have l2 := c2.resolve_right (by omega)
    refine leaf_sound B hδ hden hd hR g0 e0.symm e1.symm e2.symm ?_
    push_cast; linarith [l1.2, l2.2]
  have h0 := ht 0 a0 b0 y3.1 o0
  rcases c1 with ⟨e1, l1⟩ | ⟨a1, b1, o1⟩
  · have e2 : C (P.k + 1) 2 = 0 := by rcases s12 with h | h; exacts [h, absurd e1 h.1]
    have l2 := c2.resolve_right (by omega)
    refine leaf_sound B hδ hden hd hR (g1 _ (mem_lst R a0 (by omega))) (hR _ a0 (by omega)).idx e1.symm e2.symm ?_
    push_cast; linarith [l2.2]
  have lt01 := (s01.resolve_left (by omega)).2
  have h1 := ht 1 a1 b1 y3.2.1 o1
  have p01 := prs a0 lt01 b1 y3.1 y3.2.1 o0 o1 y3.2.2
  rcases c2 with ⟨e2, l2⟩ | ⟨a2, b2, o2⟩
  · refine leaf_sound B hδ hden hd hR (allP_sound g2 a0 lt01 (by omega)) (hR _ a0 (by omega)).idx (hR _ a1 (by omega)).idx e2.symm ?_
    push_cast; linarith
  have lt12 := (s12.resolve_left (by omega)).2
  have h2 := ht 2 a2 b2 z3.1 o2
  have p02 := prs a0 (lt01.trans lt12) b2 y3.1 z3.1 o0 o2 z3.2.1
  have p12 := prs a1 lt12 b2 y3.2.1 z3.1 o1 o2 z3.2.2
  refine leaf_sound B hδ hden hd hR (allT_sound g3 a0 lt01 lt12 (by omega)) (hR _ a0 (by omega)).idx (hR _ a1 (by omega)).idx
    (hR _ a2 (by omega)).idx ?_
  rcases min_choice (pr (R (C (P.k + 1) 0)) (R (C (P.k + 1) 1)) + (R (C (P.k + 1) 2)).f)
      (min (pr (R (C (P.k + 1) 0)) (R (C (P.k + 1) 2)) + (R (C (P.k + 1) 1)).f)
        (pr (R (C (P.k + 1) 1)) (R (C (P.k + 1) 2)) + (R (C (P.k + 1) 0)).f)) with e | e <;> rw [e]
  · push_cast; linarith
  · rcases min_choice (pr (R (C (P.k + 1) 0)) (R (C (P.k + 1) 2)) + (R (C (P.k + 1) 1)).f)
        (pr (R (C (P.k + 1) 1)) (R (C (P.k + 1) 2)) + (R (C (P.k + 1) 0)).f) with e | e <;> rw [e] <;> push_cast <;> linarith

theorem go_sound {P : Par} (B : Blocked v P.k d X y C) (hδ : d = UNIT * δ) (hden : 0 < P.den) (hd : d ≤ (P.num : ℝ) / P.den)
    (n j : ℕ) (hj : j + n = P.k) {R : ℕ → Row} (hR : ∀ i, 1 ≤ i → i ≤ j → RowOK v δ X C i (R i)) : go P n (lst R j) ≠ true := by
  have U0 : (0 : ℝ) < UNIT := by unfold UNIT; norm_num
  have δ0 : 0 ≤ δ := by
    have := B.d_nonneg; rw [hδ] at this; exact nonneg_of_mul_nonneg_right this U0
  induction n generalizing j R with
  | zero =>
    obtain rfl : j = P.k := by omega
    exact leaves_sound B hδ hden hd hR
  | succ n ih =>
    intro h
    simp only [go, Bool.and_eq_true, List.all_eq_true, lst_length] at h
    obtain ⟨⟨g0, g1⟩, g2⟩ := h
    obtain ⟨r, hr, hc⟩ := row_ok B δ0 hδ.le hR (by omega)
    have h1 : go P n (r :: lst R j) = true := by
      rcases hc with rfl | ⟨a, a1, a2, rfl⟩ | ⟨a, b, a1, a2, a3, rfl⟩
      · exact g0
      · exact g1 _ (mem_lst R a1 a2)
      · exact allP_sound g2 a1 a2 a3
    let R' := Function.update R (j + 1) r
    have e : lst R' (j + 1) = r :: lst R j := by
      rw [lst, show R' (j + 1) = r from Function.update_self ..,
        lst_congr (R := R') (R' := R) fun i hi => Function.update_of_ne (by omega) ..]
    refine ih (j + 1) (by omega) (R := R') (fun i h1 h2 => ?_) (e ▸ h1)
    by_cases h : i = j + 1
    · subst h; rw [show R' (j + 1) = r from Function.update_self ..]; exact hr
    · rw [show R' i = R i from Function.update_of_ne h ..]; exact hR i h1 (by omega)

/-- **No triple is blocked** if the threshold is that of `k + 1` bases and the search succeeds. -/
theorem not_blocked {P : Par} (hgo : go P P.k [] = true) (hden : 0 < P.den) (hd : d ≤ (P.num : ℝ) / P.den) : ¬Blocked v P.k d X y C := by
  intro B
  have U0 : (0 : ℝ) < UNIT := by unfold UNIT; norm_num
  exact go_sound B (δ := d / UNIT) (by field_simp) hden hd P.k 0 (by omega) (R := fun _ => row0 0) (fun i h1 h2 => by omega) hgo

end SevenApart
