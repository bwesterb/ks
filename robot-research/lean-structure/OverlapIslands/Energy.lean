import OverlapIslands.Legendre
import OverlapIslands.Moments

/-!
# The certificate and the lower bound for the energy

A certificate is a list of terms `(m, a, b)`: the Legendre polynomial of degree `2m` with the weight
`a/10¹¹` in `Q` and the multiplier `b/1000`.  Lists of whole numbers are polynomials in `w = c²`.
-/

open scoped InnerProductSpace
open Classical TriangleRules OneMistake Islands

namespace OverlapIslands

open StarBases (sh c45 un norm_un)

/-- `2²ᵐ` times the Legendre polynomial of degree `2m`, as a polynomial in the square. -/
def leg (m : ℕ) : List ℤ :=
  (List.range (m + 1)).map fun i => (-1) ^ (m - i) * ((2 * m).choose (m - i) * (2 * m + 2 * i).choose (2 * m) : ℕ)

/-- A term: half the degree, weight, multiplier. -/
structure Term where
  m : ℕ
  a : ℤ
  b : ℤ

/-- `2³⁰ ∑ f(t) P_{2m}`. -/
def cmb (f : Term → ℤ) : List Term → List ℤ
  | [] => []
  | t :: L => add (sm (f t * 2 ^ (30 - 2 * t.m)) (leg t.m)) (cmb f L)

lemma cmb_pe (f : Term → ℤ) (L : List Term) (w : ℝ) :
    pe (cmb f L) w = (L.map fun t => (f t : ℝ) * (2 ^ (30 - 2 * t.m) * pe (leg t.m) w)).sum := by
  induction L with
  | nil => simp [cmb]
  | cons t L ih => simp only [cmb, add_pe, sm_pe, ih, List.map_cons, List.sum_cons]; push_cast; ring

lemma pe_sum (c : List ℤ) (w : ℝ) : pe c w = ∑ i ∈ Finset.range c.length, (c.getD i 0 : ℝ) * w ^ i := by
  induction c with
  | nil => simp
  | cons c cs ih =>
    rw [pe_cons, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    rw [add_comm]; congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

lemma leg_rec : ∀ m ≤ 15, (∀ i < m, (leg m).getD (i + 1) 0 * ((2 * i + 2) * (2 * i + 1)) +
    (leg m).getD i 0 * (2 * (m - i) * (2 * m + 2 * i + 1)) = 0) ∧ 0 < (leg m).getD m 0 := by decide +kernel

/-- The quadratic form of one Legendre polynomial is `≥ 0`. -/
lemma leg_psd {m : ℕ} (hm : m ≤ 15) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (y : ι → E) (hy : ∀ i ∈ s, ‖y i‖ = 1) :
    0 ≤ ∑ a ∈ s, ∑ b ∈ s, c a * c b * pe (leg m) (⟪y a, y b⟫_ℝ ^ 2) := by
  obtain ⟨h1, h2⟩ := leg_rec m hm
  have := legendre_psd (m := m) (q := fun i => ((leg m).getD i 0 : ℝ)) (fun i hi => by
    have := h1 i hi; beta_reduce; exact_mod_cast this)
    (by exact_mod_cast h2) s c y hy
  have l : (leg m).length = m + 1 := by simp [leg]
  simp only [pe_sum, l, ← pow_mul]; exact this

/-- **Completing the square**, for one polynomial.  `y` the rays, `p` test directions with weights `w`. -/
lemma leg_square {m : ℕ} (hm : m ≤ 15) {ι κ : Type*} (s : Finset ι) (r : Finset κ) (y : ι → E) (p : κ → E) (w : κ → ℝ)
    (hy : ∀ i ∈ s, ‖y i‖ = 1) (hp : ∀ k ∈ r, ‖p k‖ = 1) (t : ℝ) :
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, pe (leg m) (⟪y i, y j⟫_ℝ ^ 2)) - 2 * t * (∑ k ∈ r, w k * ∑ i ∈ s, pe (leg m) (⟪p k, y i⟫_ℝ ^ 2))
      + t ^ 2 * ∑ k ∈ r, ∑ l ∈ r, w k * w l * pe (leg m) (⟪p k, p l⟫_ℝ ^ 2) := by
  have h := leg_psd hm (s.disjSum r) (Sum.elim (fun _ => 1) fun k => -t * w k) (Sum.elim y p) (by
    intro i hi
    rcases i with i | k
    · exact hy i (Finset.inl_mem_disjSum.1 hi)
    · exact hp k (Finset.inr_mem_disjSum.1 hi))
  simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, one_mul, mul_one, Finset.sum_add_distrib] at h
  have e1 : ∑ i ∈ s, ∑ k ∈ r, -t * w k * pe (leg m) (⟪y i, p k⟫_ℝ ^ 2) =
      -t * ∑ k ∈ r, w k * ∑ i ∈ s, pe (leg m) (⟪p k, y i⟫_ℝ ^ 2) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]; ring
  have e2 : ∑ k ∈ r, ∑ i ∈ s, -t * w k * pe (leg m) (⟪p k, y i⟫_ℝ ^ 2) =
      -t * ∑ k ∈ r, w k * ∑ i ∈ s, pe (leg m) (⟪p k, y i⟫_ℝ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e3 : ∑ k ∈ r, ∑ l ∈ r, -t * w k * (-t * w l) * pe (leg m) (⟪p k, p l⟫_ℝ ^ 2) =
      t ^ 2 * ∑ k ∈ r, ∑ l ∈ r, w k * w l * pe (leg m) (⟪p k, p l⟫_ℝ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, e3] at h
  linarith

/-- The same for all terms together: energy, test sum and test energy. -/
lemma square (L : List Term) (hL : ∀ t ∈ L, t.m ≤ 15 ∧ 0 ≤ t.a) {ι κ : Type*} (s : Finset ι) (r : Finset κ) (y : ι → E)
    (p : κ → E) (w : κ → ℝ) (hy : ∀ i ∈ s, ‖y i‖ = 1) (hp : ∀ k ∈ r, ‖p k‖ = 1) (t : ℝ) :
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, pe (cmb (fun t => t.a) L) (⟪y i, y j⟫_ℝ ^ 2))
      - 2 * t * (∑ k ∈ r, w k * ∑ i ∈ s, pe (cmb (fun t => t.a * t.b) L) (⟪p k, y i⟫_ℝ ^ 2))
      + t ^ 2 * ∑ k ∈ r, ∑ l ∈ r, w k * w l * pe (cmb (fun t => t.a * t.b ^ 2) L) (⟪p k, p l⟫_ℝ ^ 2) := by
  induction L with
  | nil => simp [cmb]
  | cons u L ih =>
    have h1 := ih fun t ht => hL t (List.mem_cons_of_mem _ ht)
    obtain ⟨hm, ha⟩ := hL u List.mem_cons_self
    have h2 := leg_square hm s r y p w hy hp (t * u.b)
    have ha' : (0:ℝ) ≤ u.a * 2 ^ (30 - 2 * u.m) := mul_nonneg (by exact_mod_cast ha) (by positivity)
    have h3 := mul_nonneg ha' h2
    simp only [cmb, add_pe, sm_pe, Finset.sum_add_distrib, mul_add, ← Finset.mul_sum] at h1 ⊢
    have c1 : ∀ (k : κ) (z : ℝ), w k * (((u.a * u.b * 2 ^ (30 - 2 * u.m) : ℤ) : ℝ) * z) = ((u.a * u.b * 2 ^ (30 - 2 * u.m) : ℤ) : ℝ) * (w k * z) :=
      fun _ _ => by ring
    have c2 : ∀ (k l : κ) (z : ℝ), w k * w l * (((u.a * u.b ^ 2 * 2 ^ (30 - 2 * u.m) : ℤ) : ℝ) * z) =
      ((u.a * u.b ^ 2 * 2 ^ (30 - 2 * u.m) : ℤ) : ℝ) * (w k * w l * z) := fun _ _ _ => by ring
    simp only [c1, c2, ← Finset.mul_sum]
    push_cast
    linarith

/-- A certificate: terms, `U`, `V` (over `10¹¹`), the lines `μ + λ x`, `μ' + λ x` (over `10⁸`). -/
structure Cert where
  L : List Term
  U : ℤ
  V : ℤ
  μ : ℤ
  μ' : ℤ
  lam : ℤ

namespace Cert
variable (c : Cert)

/-- `10¹¹ 2³⁰ (U + V c² + ∑ a P(c))` in `c²`. -/
def Q : List ℤ := add [c.U * 2 ^ 30, c.V * 2 ^ 30] (cmb (fun t => t.a) c.L)
/-- `10¹⁴ 2³⁰ ∑ a b P(√x)` in `x`. -/
def S : List ℤ := cmb (fun t => t.a * t.b) c.L
/-- `10¹⁷ 2³⁰ ∑ a b² P(z)` in `z²`. -/
def K : List ℤ := cmb (fun t => t.a * t.b ^ 2) c.L

/-- What the kernel checks. -/
def ok : Bool :=
  c.L.all (fun t => decide (t.m ≤ 15) && decide (0 ≤ t.a)) &&
  pos 24 5 7 (add (0 :: 0 :: 0 :: dbl (sm (10 ^ 11 * 2 ^ 30) Rx)) (sm (-10 ^ 12) (dbl (dbl c.Q)))) &&
  pos 24 5 7 (add (add [292893218813 * (10 ^ 11 * 2 ^ 30)] (sm (-(10 ^ 11 * 2 ^ 30)) (0 :: dbl Ry)))
    (sm (-10 ^ 12) (dbl (flip (dbl c.Q))))) &&
  pos 24 1 2 (add (sm (10 ^ 8) c.S) [-(10 ^ 14 * 2 ^ 30) * c.μ, -(10 ^ 14 * 2 ^ 30) * c.lam]) &&
  pos 24 1 2 (flip (add (sm (10 ^ 8) c.S) [-(10 ^ 14 * 2 ^ 30) * c.μ', -(10 ^ 14 * 2 ^ 30) * c.lam])) &&
  decide (c.μ' ≤ c.μ)

end Cert

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- **Energy from below by the Legendre sums.** -/
lemma energy (hU : Uncolourable x T) {c : Cert} (hc : c.ok = true) :
    9 * (T.card : ℝ) ^ 2 * (c.U / 10 ^ 11) + 3 * (T.card : ℝ) ^ 2 * (c.V / 10 ^ 11)
      + (∑ i ∈ inc T, ∑ j ∈ inc T, pe (cmb (fun t => t.a) c.L) (⟪ry x i, ry x j⟫_ℝ ^ 2)) / (10 ^ 11 * 2 ^ 30)
      + (same T).card * (1 - c45 - pe c.Q 1 / (10 ^ 11 * 2 ^ 30)) ≤
      ∑ i ∈ inc T, ∑ j ∈ inc T, sh (StarBases.cap (ry x i) ∩ StarBases.cap (ry x j)) := by
  simp only [Cert.ok, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨-, h1⟩, h2⟩, -⟩, -⟩, -⟩ := hc
  have g : ∀ i j, pe c.Q (⟪ry x i, ry x j⟫_ℝ ^ 2) / (10 ^ 11 * 2 ^ 30) ≤ sh (StarBases.cap (ry x i) ∩ StarBases.cap (ry x j)) :=
    fun i j => by
      have := caps_ge (N := 10 ^ 11 * 2 ^ 30) (by norm_num) h1 h2 (ry_norm hU i) (ry_norm hU j)
      refine le_trans (le_of_eq ?_) this; congr 1; norm_num
  have g' : ∀ i j, pe c.Q (⟪ry x i, ry x j⟫_ℝ ^ 2) / (10 ^ 11 * 2 ^ 30) +
      (if i.2 = j.2 then 1 - c45 - pe c.Q 1 / (10 ^ 11 * 2 ^ 30) else 0) ≤
      sh (StarBases.cap (ry x i) ∩ StarBases.cap (ry x j)) := by
    intro i j
    by_cases h : i.2 = j.2
    · have e : ry x i = ry x j := by unfold ry; rw [h]
      have n0 : ry x j ≠ 0 := by intro h; have := ry_norm hU j; rw [h] at this; simp at this
      rw [ite_eq_left h, e, Set.inter_self, StarBases.sh_cap n0, real_inner_self_eq_norm_sq, ry_norm hU j]; norm_num
    · rw [ite_eq_right h, add_zero]; exact g i j
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => g' i j)
  have e1 : ((same T).card : ℝ) * (1 - c45 - pe c.Q 1 / (10 ^ 11 * 2 ^ 30)) =
      ∑ i ∈ inc T, ∑ j ∈ inc T, if i.2 = j.2 then 1 - c45 - pe c.Q 1 / (10 ^ 11 * 2 ^ 30) else 0 := by
    rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
  rw [e1]
  simp only [Finset.sum_add_distrib]
  congr 1
  simp only [Cert.Q, add_pe, pe_cons, pe_nil, add_div, Finset.sum_add_distrib, Finset.sum_div]
  have e2 := sum_sq2 hU
  have e3 : ∀ z : ℝ, z * (((c.V * 2 ^ 30 : ℤ) : ℝ) + z * 0) / (10 ^ 11 * 2 ^ 30) = z * (c.V / 10 ^ 11) := fun z => by
    push_cast; field_simp; ring
  simp only [e3, ← Finset.sum_mul, e2, Finset.sum_const, inc_card hU, nsmul_eq_mul]
  push_cast; field_simp; ring

/-- **The test sum** at a direction where `m` bases fail. -/
lemma test_sum (hU : Uncolourable x T) {c : Cert} (hc : c.ok = true) {p : E} (hp : ‖p‖ = 1) :
    (3 * c.μ + c.lam) / 10 ^ 8 * T.card - (T.card - num x T p) * ((c.μ - c.μ') / 10 ^ 8) ≤
      (∑ i ∈ inc T, pe c.S (⟪p, ry x i⟫_ℝ ^ 2)) / (10 ^ 14 * 2 ^ 30) := by
  simp only [Cert.ok, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨-, h1⟩, h2⟩, h3⟩ := hc
  have h3' : (c.μ' : ℝ) ≤ c.μ := by exact_mod_cast h3
  have key : ∀ i, (c.μ / 10 ^ 8 - (if (1 / 2 : ℝ) * ‖p‖ ^ 2 < ⟪p, ry x i⟫_ℝ ^ 2 then (1:ℝ) else 0) * ((c.μ - c.μ') / 10 ^ 8)
      + c.lam / 10 ^ 8 * ⟪p, ry x i⟫_ℝ ^ 2 : ℝ) ≤ pe c.S (⟪p, ry x i⟫_ℝ ^ 2) / (10 ^ 14 * 2 ^ 30) := by
    intro i
    have n := abs_real_inner_le_norm p (ry x i)
    rw [hp, ry_norm hU i, mul_one] at n
    have w0 : 0 ≤ ⟪p, ry x i⟫_ℝ ^ 2 := sq_nonneg _
    have w1 : ⟪p, ry x i⟫_ℝ ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) n
    set w := ⟪p, ry x i⟫_ℝ ^ 2
    rw [hp, le_div_iff₀ (by positivity)]
    by_cases h : (1 / 2 : ℝ) * 1 ^ 2 < w
    · have := pos_pe h2 (by norm_num) (by norm_num) (x := 1 - w) (by linarith) (by push_cast; linarith)
      rw [flip_pe, sub_sub_cancel, add_pe, sm_pe] at this
      simp only [pe_cons, pe_nil] at this
      push_cast at this
      rw [ite_eq_left h]; linarith
    · have := pos_pe h1 (by norm_num) (by norm_num) (x := w) w0 (by push_cast; linarith)
      rw [add_pe, sm_pe] at this
      simp only [pe_cons, pe_nil] at this
      push_cast at this
      rw [ite_eq_right h]; linarith
  rw [Finset.sum_div]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => key i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hits hU, ← Finset.mul_sum, sum_sq hU hp,
    Finset.sum_const, inc_card hU, nsmul_eq_mul]
  push_cast; ring

/-- **The energy, given test directions** `p k` with weights `w k` at each of which at least `M` bases fail. -/
theorem energy_test (hU : Uncolourable x T) {c : Cert} (hc : c.ok = true) {κ : Type*} (r : Finset κ) (p : κ → E) (w : κ → ℝ)
    (hp : ∀ k ∈ r, ‖p k‖ = 1) (w0 : ∀ k ∈ r, 0 ≤ w k) (w1 : ∑ k ∈ r, w k = 1) {M : ℝ} (hM : ∀ k ∈ r, M ≤ num x T (p k))
    {R : ℝ} (hR : ∑ k ∈ r, ∑ l ∈ r, w k * w l * pe c.K (⟪p k, p l⟫_ℝ ^ 2) ≤ R * (10 ^ 17 * 2 ^ 30)) {t : ℝ} (ht : 0 ≤ t) :
    2 * t * ((3 * c.μ + c.lam) / 10 ^ 8 * T.card - (T.card - M) * ((c.μ - c.μ') / 10 ^ 8)) - t ^ 2 * R ≤
      (∑ i ∈ inc T, ∑ j ∈ inc T, pe (cmb (fun t => t.a) c.L) (⟪ry x i, ry x j⟫_ℝ ^ 2)) / (10 ^ 11 * 2 ^ 30) := by
  have hc' := hc
  simp only [Cert.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc'
  obtain ⟨⟨⟨⟨⟨h0, -⟩, -⟩, -⟩, -⟩, h3⟩ := hc'
  have h3' : (c.μ' : ℝ) ≤ c.μ := by exact_mod_cast h3
  have sq := square c.L h0 (inc T) r (ry x) p w (fun i _ => ry_norm hU i) hp (t / 1000)
  have b : (3 * c.μ + c.lam) / 10 ^ 8 * T.card - (T.card - M) * ((c.μ - c.μ') / 10 ^ 8) ≤
      (∑ k ∈ r, w k * ∑ i ∈ inc T, pe c.S (⟪p k, ry x i⟫_ℝ ^ 2)) / (10 ^ 14 * 2 ^ 30) := by
    rw [Finset.sum_div]
    set q := (3 * c.μ + c.lam) / 10 ^ 8 * (T.card:ℝ) - (T.card - M) * ((c.μ - c.μ') / 10 ^ 8)
    calc q = ∑ k ∈ r, w k * q := by rw [← Finset.sum_mul, w1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun k hk => by
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (test_sum hU hc (hp k hk))) (w0 k hk)
        have : 0 ≤ ((c.μ:ℝ) - c.μ') / 10 ^ 8 := div_nonneg (by linarith) (by norm_num)
        have := mul_le_mul_of_nonneg_right (hM k hk) this
        simp only [q]; linarith
  have b' := mul_le_mul_of_nonneg_left b (mul_nonneg zero_le_two ht)
  have r' := mul_le_mul_of_nonneg_left hR (sq_nonneg t)
  rw [le_div_iff₀ (by positivity)]
  change 0 ≤ _ - 2 * (t / 1000) * (∑ k ∈ r, w k * ∑ i ∈ inc T, pe c.S (⟪p k, ry x i⟫_ℝ ^ 2)) + (t / 1000) ^ 2 *
    (∑ k ∈ r, ∑ l ∈ r, w k * w l * pe c.K (⟪p k, p l⟫_ℝ ^ 2)) at sq
  set A := ∑ k ∈ r, w k * ∑ i ∈ inc T, pe c.S (⟪p k, ry x i⟫_ℝ ^ 2)
  set B := ∑ k ∈ r, ∑ l ∈ r, w k * w l * pe c.K (⟪p k, p l⟫_ℝ ^ 2)
  set q := (3 * c.μ + c.lam) / 10 ^ 8 * (T.card:ℝ) - (T.card - M) * ((c.μ - c.μ') / 10 ^ 8)
  have e1 : 2 * t * (A / (10 ^ 14 * 2 ^ 30)) = 2 * (t / 1000) * A / (10 ^ 11 * 2 ^ 30) := by field_simp; norm_num
  rw [e1, le_div_iff₀ (by positivity)] at b'
  linarith

end OverlapIslands
