import IslandAreas.Moments

/-!
# The area with one failure, from a certificate and a plan

First section: `one_point`, `big_set`, `spread_bound` of `OverlapIslands` (`Area.lean`) for `NoCap`.
Second section: `Data` (a certificate with its constants), `Plan` (for each possible largest number `M` of failing bases the
multiplier `t`, and, where one direction is not enough, the numbers of the spread argument), and a checker `runs` in rational
numbers.  `area_of`: what the checker accepts is true.  `chord_of`: the same for all `b` between two values at once.
Third section: `level`, a bound for all numbers of bases and rays, for "at most `k` bases fail".
-/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical TriangleRules OneMistake Islands EveryDirection

namespace IslandAreas

open StarBases (sh c45 un norm_un)
open OverlapIslands

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- General form: test directions and a set `S`. -/
lemma area_test (hU : NoCap x T) {c : Cert} (hc : c.ok = true) {n : ℕ} (p : Fin n → E) (w : Fin n → ℝ)
    (hp : ∀ k, ‖p k‖ = 1) (w0 : ∀ k, 0 ≤ w k) (w1 : ∑ k, w k = 1) {M : ℝ} (hM : ∀ k, M ≤ num x T (p k))
    {R : ℝ} (hR : ∑ k, ∑ l, w k * w l * pe c.K (⟪p k, p l⟫_ℝ ^ 2) ≤ R * (10 ^ 17 * 2 ^ 30)) {t : ℝ} (ht : 0 ≤ t)
    {S : Set E} (mS : MeasurableSet S) (α : ℝ)
    (h : ∀ p : E, p ≠ 0 → α * (2 - num x T p) + ((num x T p : ℝ) - 1) * (num x T p - 2) ≤
      α * (single x T).indicator 1 p + α * S.indicator 1 p) :
    α * (2 - T.card + 3 * T.card * (1 - c45)) + c.del T.card (same T).card + 2 * t * c.q T.card M - t ^ 2 * R ≤
      α * (sh (single x T) + sh S) := by
  have h1 := moment hU Finset.univ ![single x T, S] ![α, α] (by
    intro i _; fin_cases i; exacts [measurable_num hU 1, mS]) (2 * α + 2) (-(α + 3)) (by
    intro p hp; have := h p hp
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  have h2 := energy hU hc
  have h3 := energy_test hU hc Finset.univ p w (fun k _ => hp k) (fun k _ => w0 k) w1 (fun k _ => hM k) hR ht
  unfold Cert.del Cert.q
  linarith

/-- **One test direction**, at which `M` bases fail; nowhere more than `α + 1` fail. -/
theorem one_point (hU : NoCap x T) {c : Cert} (hc : c.ok = true) {M : ℕ} (hM : ∃ p : E, ‖p‖ = 1 ∧ num x T p = M)
    {α : ℕ} (hα : ∀ p : E, p ≠ 0 → num x T p ≤ α + 1) {R : ℝ} (hR : pe c.K 1 ≤ R * (10 ^ 17 * 2 ^ 30)) {t : ℝ} (ht : 0 ≤ t) :
    α * (2 - T.card + 3 * T.card * (1 - c45)) + c.del T.card (same T).card + 2 * t * c.q T.card M - t ^ 2 * R ≤
      α * sh (single x T) := by
  obtain ⟨p, np, hp⟩ := hM
  have := area_test hU hc (n := 1) (fun _ => p) (fun _ => 1) (fun _ => np) (fun _ => zero_le_one) (by simp)
    (M := M) (fun _ => by rw [hp]) (R := R) (by simpa [np] using hR) ht MeasurableSet.empty α ?_
  · have e : sh (∅ : Set E) = 0 := by simp [StarBases.sh]
    rwa [e, add_zero] at this
  · intro p hp
    have h1 := num_pos hU p
    have h2 := hα p hp
    simp only [Set.indicator_empty, mul_zero, add_zero]
    by_cases h : num x T p = 1
    · rw [Set.indicator_of_mem (show p ∈ single x T from h), h]; simp; linarith
    · rw [Set.indicator_of_notMem (show p ∉ single x T from h)]
      have a : (2:ℝ) ≤ num x T p := by exact_mod_cast (show 2 ≤ num x T p by omega)
      have b : (num x T p : ℝ) ≤ α + 1 := by exact_mod_cast h2
      nlinarith

/-- **The set where the most bases fail**: `M = α + 2`. -/
theorem big_set (hU : NoCap x T) {c : Cert} (hc : c.ok = true) {M : ℕ} (hM : ∃ p : E, ‖p‖ = 1 ∧ num x T p = M)
    {α : ℕ} (hMα : M = α + 2) (hα : ∀ p : E, p ≠ 0 → num x T p ≤ M) {R : ℝ} (hR : pe c.K 1 ≤ R * (10 ^ 17 * 2 ^ 30))
    {t : ℝ} (ht : 0 ≤ t) :
    α * (2 - T.card + 3 * T.card * (1 - c45)) + c.del T.card (same T).card + 2 * t * c.q T.card M - t ^ 2 * R ≤
      α * (sh (single x T) + sh {p | num x T p = M}) := by
  obtain ⟨p, np, hp⟩ := hM
  refine area_test hU hc (n := 1) (fun _ => p) (fun _ => 1) (fun _ => np) (fun _ => zero_le_one) (by simp)
    (M := M) (fun _ => by rw [hp]) (R := R) (by simpa [np] using hR) ht (measurable_num hU M) α ?_
  intro p hp
  have h1 := num_pos hU p
  have h2 := hα p hp
  have s0 : (0:ℝ) ≤ ({p | num x T p = M} : Set E).indicator 1 p := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have α0 : (0:ℝ) ≤ α := α.cast_nonneg
  by_cases h : num x T p = 1
  · rw [Set.indicator_of_mem (show p ∈ single x T from h), h]
    have := mul_nonneg α0 s0
    simp only [Pi.one_apply]; push_cast; linarith
  · rw [Set.indicator_of_notMem (show p ∉ single x T from h)]
    have a : (2:ℝ) ≤ num x T p := by exact_mod_cast (show 2 ≤ num x T p by omega)
    by_cases h' : num x T p = M
    · rw [Set.indicator_of_mem (show p ∈ {p | num x T p = M} from h'), h', hMα]
      simp only [Pi.one_apply]; push_cast; nlinarith
    · have b : (num x T p : ℝ) ≤ α + 1 := by exact_mod_cast (show num x T p ≤ α + 1 by omega)
      have := mul_nonneg α0 s0
      nlinarith

/-- **The improved bound** if that set has a share above `σ`. -/
theorem spread_bound (hU : NoCap x T) {c : Cert} (hc : c.ok = true) {K1 A κ ω : ℤ} (hs : c.sok K1 A κ ω = true)
    (hκ : 0 ≤ κ) {M α : ℕ} (hMα : M = α + 1) (hα : ∀ p : E, p ≠ 0 → num x T p ≤ M)
    {σ : ℝ} (s0 : 0 < σ) (s1 : σ < 1) (h : σ < sh {p | num x T p = M})
    {z0 : ℝ} (z1 : 4 / 5 ≤ z0) (z2 : z0 ^ 2 ≤ ω / 1000) {n : ℕ} {e D : ℝ}
    (hr : ∀ S' : Set E, (∃ p ∈ S', ‖p‖ = 1) → (∀ c : E, ∃ p ∈ S', ‖p‖ = 1 ∧ ⟪p, c⟫_ℝ ≤ ‖c‖ * (1 - σ)) → Reach S' n e)
    (hA : D ≤ A / 2) (hE : D ≤ κ * (1 + z0) * (1 - e ^ 2)) {R : ℝ} (hR : K1 - D ≤ R * (10 ^ 17 * 2 ^ 30)) {t : ℝ} (ht : 0 ≤ t) :
    α * (2 - T.card + 3 * T.card * (1 - c45)) + c.del T.card (same T).card + 2 * t * c.q T.card M - t ^ 2 * R ≤
      α * sh (single x T) := by
  obtain ⟨n, w, p, w0, w1, hp, hK⟩ := spread hs hκ (S := {p | num x T p = M})
    (fun r p hr hp => (num_smul p hr).trans hp) s0 s1 h z1 z2 hr hA hE
  have := area_test hU hc p w (fun k => (hp k).2) w0 w1 (M := M) (fun k => by rw [(hp k).1]) (hK.trans hR) ht
    MeasurableSet.empty α ?_
  · have e : sh (∅ : Set E) = 0 := by simp [StarBases.sh]
    rwa [e, add_zero] at this
  · intro p hp
    have h1 := num_pos hU p
    have h2 := hα p hp
    simp only [Set.indicator_empty, mul_zero, add_zero]
    by_cases h : num x T p = 1
    · rw [Set.indicator_of_mem (show p ∈ single x T from h), h]; simp; linarith
    · rw [Set.indicator_of_notMem (show p ∉ single x T from h)]
      have a : (2:ℝ) ≤ num x T p := by exact_mod_cast (show 2 ≤ num x T p by omega)
      have b : (num x T p : ℝ) ≤ α + 1 := by exact_mod_cast hMα ▸ h2
      nlinarith

/-! ### The checker -/

/-- Rational bounds for `1 - 1/√2`. -/
def rl : ℚ := 29289321881345 / 10 ^ 14
def rh : ℚ := 29289321881346 / 10 ^ 14

lemma rl_le : (rl : ℝ) ≤ 1 - c45 := by unfold rl; push_cast; linarith [c45_bounds.2]
lemma le_rh : 1 - c45 ≤ (rh : ℝ) := by unfold rh; push_cast; linarith [c45_bounds.1]

/-- A certificate with its constants: `q1 = Q(1)`, `k1 = K(1)` (scaled), and the numbers of `spread`. -/
structure Data where
  c : Cert
  q1 : ℤ
  k1 : ℤ
  A : ℤ
  κ : ℤ
  ω : ℤ
  z0 : ℚ

/-- `1 - 1/√2 - Q(1)`, from below. -/
def Data.gain (d : Data) : ℚ := rl - d.q1 / (10 ^ 11 * 2 ^ 30)

def Data.ok (d : Data) : Bool :=
  d.c.ok && d.c.sok d.k1 d.A d.κ d.ω && decide (d.c.Q.sum = d.q1) && decide (0 ≤ d.κ) && decide (4 / 5 ≤ d.z0) &&
    decide (d.z0 ^ 2 ≤ (d.ω : ℚ) / 1000) && decide (0 ≤ d.gain)

/-- A shorter centre of gravity, step by step: weight of the new point and the new length. -/
def climbs (σ : ℚ) : ℚ → List (ℚ × ℚ) → ℚ → Bool
  | e, [], f => decide (e = f)
  | e, (u, e') :: l, f => decide (0 ≤ u) && decide (u ≤ 1) && decide (0 ≤ e') &&
      decide ((1 - u) ^ 2 * e ^ 2 + 2 * u * (1 - u) * e * (1 - σ) + u ^ 2 ≤ e' ^ 2) && climbs σ e' l f

/-- The numbers for the spread argument. -/
structure Far where
  σ : ℚ
  l : List (ℚ × ℚ)
  e : ℚ
  D : ℚ
  t : ℚ

structure Plan where
  t : ℚ
  far : Option Far

/-- `2 - |T| g` from below. -/
def base (n : ℚ) : ℚ := 2 - n + 3 * n * rl

/-- The part of `E (m-1)(m-2)` without the test, from below; `D` ordered pairs with the same ray. -/
def Data.del (d : Data) (n D : ℚ) : ℚ :=
  n ^ 2 - 6 * n ^ 2 * rh - 3 * n + 9 * n * rl + 2 + 9 * n ^ 2 * (d.c.U / 10 ^ 11) + 3 * n ^ 2 * (d.c.V / 10 ^ 11) + D * d.gain

def Data.q (d : Data) (n M : ℚ) : ℚ :=
  (3 * d.c.μ + d.c.lam) / 10 ^ 8 * n - (n - M) * ((d.c.μ - d.c.μ') / 10 ^ 8)

/-- The left side of the bounds. -/
def Data.X (d : Data) (n D M α t R : ℚ) : ℚ := α * base n + d.del n D + 2 * t * d.q n M - t ^ 2 * R

/-- `R - E` in the place of `R = K(1)`. -/
def Data.near (d : Data) (n D tg : ℚ) (M : ℕ) (t E : ℚ) : Bool :=
  decide (0 ≤ t) && decide (tg * (M - 1) < d.X n D M (M - 1) t ((d.k1 - E) / (10 ^ 17 * 2 ^ 30)))

def Data.checkM (d : Data) (n D tg : ℚ) (M : ℕ) (p : Plan) : Bool :=
  match p.far with
  | none => d.near n D tg M p.t 0
  | some f => decide (3 ≤ M) && decide (0 ≤ p.t) && decide (0 < f.σ) && decide (f.σ < 1) && climbs f.σ 1 f.l f.e &&
      decide ((tg + f.σ) * (M - 2) < d.X n D M (M - 2) p.t (d.k1 / (10 ^ 17 * 2 ^ 30))) &&
      decide (f.D ≤ d.A / 2) && decide (f.D ≤ d.κ * (1 + d.z0) * (1 - f.e ^ 2)) &&
      d.near n D tg M f.t f.D

/-- The plans for `M`, `M + 1`, …, `n`. -/
def Data.runs (d : Data) (n : ℕ) (D tg : ℚ) : ℕ → List Plan → Bool
  | M, [] => decide (n < M)
  | M, p :: ps => d.checkM n D tg M p && d.runs n D tg (M + 1) ps

/-- `m0`: up to here the bound without test is enough. -/
def Data.good (d : Data) (n : ℕ) (D tg : ℚ) (m0 : ℕ) (ps : List Plan) : Bool :=
  decide (2 ≤ m0) && decide (tg * (m0 - 1) < (m0 - 1) * base n + d.del n D) && d.runs n D tg (m0 + 1) ps

lemma runs_mem {d : Data} {n : ℕ} {D tg : ℚ} : ∀ {ps : List Plan} {M0 M : ℕ}, d.runs n D tg M0 ps = true → M0 ≤ M → M ≤ n →
    ∃ p ∈ ps, d.checkM n D tg M p = true := by
  intro ps
  induction ps with
  | nil => intro M0 M h h1 h2; simp only [Data.runs, decide_eq_true_eq] at h; omega
  | cons p ps ih =>
    intro M0 M h h1 h2
    simp only [Data.runs, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h3
    · exact ⟨p, by simp, h.1⟩
    · obtain ⟨p', hp, h4⟩ := ih h.2 h3 h2; exact ⟨p', by simp [hp], h4⟩

lemma climb {S : Set E} {σ : ℚ} (s1 : σ < 1) (hS : ∀ c : E, ∃ p ∈ S, ‖p‖ = 1 ∧ ⟪p, c⟫_ℝ ≤ ‖c‖ * (1 - (σ : ℝ))) :
    ∀ {l : List (ℚ × ℚ)} {e f : ℚ} {n : ℕ}, climbs σ e l f = true → Reach S n e → Reach S (n + l.length) f := by
  intro l
  induction l with
  | nil => intro e f n h r; simp only [climbs, decide_eq_true_eq] at h; simpa [← h] using r
  | cons a l ih =>
    obtain ⟨u, e'⟩ := a
    intro e f n h r
    simp only [climbs, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have := ih h5 (r.step (by exact_mod_cast s1) hS (u := u) (e' := e') (by exact_mod_cast h1) (by exact_mod_cast h2)
      (by exact_mod_cast h3) (by exact_mod_cast h4))
    rwa [List.length_cons, show n + (l.length + 1) = n + 1 + l.length by ring]

section
variable {d : Data} (hd : d.ok = true)
include hd

lemma ok_c : d.c.ok = true := by
  simp only [Data.ok, Bool.and_eq_true] at hd; exact hd.1.1.1.1.1.1

lemma ok_R : pe d.c.K 1 ≤ ((d.k1 / (10 ^ 17 * 2 ^ 30) : ℚ) : ℝ) * (10 ^ 17 * 2 ^ 30) := by
  simp only [Data.ok, Bool.and_eq_true] at hd
  have := hd.1.1.1.1.1.2
  simp only [Cert.sok, Bool.and_eq_true, decide_eq_true_eq] at this
  rw [pe_one, this.1.1.1.1]; push_cast; field_simp; exact le_rfl

lemma ok_gain : (d.gain : ℝ) ≤ 1 - c45 - pe d.c.Q 1 / (10 ^ 11 * 2 ^ 30) := by
  simp only [Data.ok, Bool.and_eq_true, decide_eq_true_eq] at hd
  rw [pe_one, hd.1.1.1.1.2]; unfold Data.gain; push_cast; linarith [rl_le]

lemma ok_gain0 : (0:ℝ) ≤ d.gain := by
  simp only [Data.ok, Bool.and_eq_true, decide_eq_true_eq] at hd
  exact_mod_cast hd.2

/-- The rational left side is a lower bound, for `D` real pairs. -/
lemma X_le {n : ℕ} {D M α t R : ℚ} {S : ℝ} (a0 : 0 ≤ α) (hD : (D : ℝ) ≤ S) (S0 : 0 ≤ S) :
    (d.X n D M α t R : ℝ) ≤ α * (2 - (n:ℝ) + 3 * n * (1 - c45)) + d.c.del n S + 2 * t * d.c.q n M - t ^ 2 * R := by
  have h1 := mul_le_mul_of_nonneg_left (ok_gain hd) S0
  have h2 := mul_le_mul_of_nonneg_right hD (ok_gain0 hd)
  have n0 : (0:ℝ) ≤ n := n.cast_nonneg
  have a0' : (0:ℝ) ≤ α := by exact_mod_cast a0
  have h3 := mul_le_mul_of_nonneg_left rl_le (mul_nonneg a0' n0)
  have h4 := mul_le_mul_of_nonneg_left rl_le n0
  have h5 := mul_le_mul_of_nonneg_left le_rh (sq_nonneg (n:ℝ))
  unfold Data.X base Data.del Data.q Cert.del Cert.q
  push_cast
  linarith

/-- **What the checker accepts is true.** -/
theorem area_of (h : NoCap x T) {n : ℕ} (hT : T.card = n) {D tg : ℚ} (hD : (D : ℝ) ≤ (same T).card) {m0 : ℕ} {ps : List Plan}
    (hg : d.good n D tg m0 ps = true) : (tg : ℝ) < sh (single x T) := by
  simp only [Data.good, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨m2, h0⟩, hr⟩ := hg
  have hc := ok_c hd
  have hR := ok_R hd
  have S0 : (0:ℝ) ≤ (same T).card := Nat.cast_nonneg _
  obtain ⟨M, hM, hα⟩ := exists_max x T
  have Mn : M ≤ n := by obtain ⟨p, -, e⟩ := hM; rw [← e, ← hT]; exact num_le p
  -- from a product to the bound
  have fin : ∀ {α : ℕ} {t R : ℚ} {P : ℝ}, 1 ≤ α → tg * α < d.X n D M α t R →
      α * (2 - (n:ℝ) + 3 * n * (1 - c45)) + d.c.del n (same T).card + 2 * t * d.c.q n M - t ^ 2 * R ≤ α * P → (tg : ℝ) < P := by
    intro α t R P a1 h1 h2
    have := X_le hd (n := n) (D := D) (M := M) (α := α) (t := t) (R := R) (by positivity) hD S0
    have h1' : (tg : ℝ) * α < (d.X n D M α t R : ℝ) := by exact_mod_cast h1
    have a0 : (0:ℝ) < α := by exact_mod_cast a1
    push_cast at this
    exact lt_of_mul_lt_mul_right (by linarith : (tg:ℝ) * α < P * α) a0.le
  rcases Nat.lt_or_ge m0 M with hm | hm
  swap
  · obtain ⟨α, rfl⟩ : ∃ α, m0 = α + 1 := ⟨m0 - 1, by omega⟩
    have := one_point h hc hM (α := α) (fun p hp => (hα p hp).trans hm) hR (t := 0) le_rfl
    rw [hT] at this
    refine fin (α := α) (t := 0) (R := d.k1 / (10 ^ 17 * 2 ^ 30)) (by omega) ?_ (by push_cast at this ⊢; linarith)
    unfold Data.X; push_cast at h0; simp only [add_sub_cancel_right] at h0; linarith
  · obtain ⟨p, -, hp⟩ := runs_mem hr hm Mn
    obtain ⟨α, rfl⟩ : ∃ α, M = α + 1 := ⟨M - 1, by omega⟩
    unfold Data.checkM at hp
    rcases hf : p.far with _ | f
    · simp only [hf, Data.near, sub_zero, Bool.and_eq_true, decide_eq_true_eq] at hp
      have := one_point h hc hM hα hR (t := p.t) (by exact_mod_cast hp.1)
      rw [hT] at this
      refine fin (α := α) (t := p.t) (by omega) ?_ this
      have := hp.2; push_cast at this ⊢; simpa only [add_sub_cancel_right] using this
    · simp only [hf, Data.near, Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩, g9, g10⟩ := hp
      by_contra hneg
      push Not at hneg
      obtain ⟨β, rfl⟩ : ∃ β, α = β + 1 := ⟨α - 1, by omega⟩
      have β0 : (0:ℝ) < β := by exact_mod_cast (show 0 < β by omega)
      have g6' : ((tg:ℝ) + f.σ) * β < (d.X n D ((β + 1 + 1 : ℕ) : ℚ) β p.t (d.k1 / (10 ^ 17 * 2 ^ 30)) : ℚ) := by
        have : (tg + f.σ) * β < d.X n D ((β + 1 + 1 : ℕ) : ℚ) β p.t (d.k1 / (10 ^ 17 * 2 ^ 30)) := by
          have e : ((β + 1 + 1 : ℕ) : ℚ) - 2 = β := by push_cast; ring
          rwa [e] at g6
        exact_mod_cast this
      have hs : (f.σ : ℝ) < sh {p | num x T p = β + 1 + 1} := by
        have b := big_set h hc hM (α := β) rfl hα hR (t := p.t) (by exact_mod_cast g2)
        rw [hT] at b
        have := X_le hd (n := n) (D := D) (M := ((β + 1 + 1 : ℕ) : ℚ)) (α := β) (t := p.t) (R := d.k1 / (10 ^ 17 * 2 ^ 30))
          (by positivity) hD S0
        have hneg' := mul_le_mul_of_nonneg_left hneg β0.le
        push_cast at this b g6'
        refine lt_of_mul_lt_mul_left (a := (β:ℝ)) ?_ β0.le
        linarith
      have hd' := hd
      simp only [Data.ok, Bool.and_eq_true, decide_eq_true_eq] at hd'
      obtain ⟨⟨⟨⟨⟨⟨-, o1⟩, -⟩, o2⟩, o3⟩, o4⟩, -⟩ := hd'
      have b := spread_bound h hc o1 o2 (α := β + 1) rfl hα (σ := f.σ) (by exact_mod_cast g3) (by exact_mod_cast g4) hs
        (z0 := d.z0) (by have : ((4 / 5 : ℚ) : ℝ) ≤ d.z0 := by exact_mod_cast o3
                         push_cast at this; exact this)
        (by have : ((d.z0 ^ 2 : ℚ) : ℝ) ≤ ((d.ω / 1000 : ℚ) : ℝ) := by exact_mod_cast o4
            push_cast at this; exact this) (n := 1 + f.l.length) (e := f.e) (D := f.D)
        (fun S' h0 hS' => climb g4 hS' g5 (by
          obtain ⟨p, hp, np⟩ := h0
          exact ⟨fun _ => 1, fun _ => p, fun _ => zero_le_one, by simp, fun _ => hp, by simp [np]⟩))
        (by have : (f.D : ℝ) ≤ ((d.A / 2 : ℚ) : ℝ) := by exact_mod_cast g7
            push_cast at this; exact this)
        (by have : (f.D : ℝ) ≤ ((d.κ * (1 + d.z0) * (1 - f.e ^ 2) : ℚ) : ℝ) := by exact_mod_cast g8
            push_cast at this; exact this)
        (R := (((d.k1 - f.D) / (10 ^ 17 * 2 ^ 30) : ℚ) : ℝ)) (by push_cast; field_simp; exact le_rfl) (t := f.t) (by exact_mod_cast g9)
      rw [hT] at b
      refine absurd (fin (α := β + 1) (t := f.t) (by omega) ?_ b) (not_lt.2 hneg)
      have := g10; push_cast at this ⊢; simpa only [add_sub_cancel_right] using this
end

/-! ### A chord: all `b` between two values -/

/-- The left side is affine in `D`. -/
lemma X_affine (d : Data) (n D0 D1 M α t R l : ℚ) :
    d.X n (l * D0 + (1 - l) * D1) M α t R = l * d.X n D0 M α t R + (1 - l) * d.X n D1 M α t R := by
  unfold Data.X Data.del; ring

/-- Plans without spread. -/
def plain (l : List ℚ) : List Plan := l.map fun t => ⟨t, none⟩

lemma runs_mix {d : Data} {n : ℕ} {D0 D1 y0 y1 l : ℚ} (l0 : 0 ≤ l) (l1 : l ≤ 1) : ∀ {ts : List ℚ} {M : ℕ}, 1 ≤ M →
    d.runs n D0 y0 M (plain ts) = true → d.runs n D1 y1 M (plain ts) = true →
    d.runs n (l * D0 + (1 - l) * D1) (l * y0 + (1 - l) * y1) M (plain ts) = true := by
  intro ts
  induction ts with
  | nil => intro M _ h _; exact h
  | cons t ts ih =>
    intro M hM h h'
    simp only [plain, List.map_cons, Data.runs, Data.checkM, Data.near, Bool.and_eq_true, decide_eq_true_eq] at h h' ⊢
    refine ⟨⟨h.1.1, ?_⟩, ih (by omega) h.2 h'.2⟩
    rw [X_affine]
    rcases l0.eq_or_lt with rfl | l2
    · linarith [h'.1.2]
    · have a := mul_lt_mul_of_pos_left h.1.2 l2
      have b := mul_le_mul_of_nonneg_left h'.1.2.le (sub_nonneg.2 l1)
      linarith

/-- **All values between `D1` and `D0` at once**: the bound is at least the chord. -/
theorem chord_of {d : Data} (hd : d.ok = true) (h : NoCap x T) {n : ℕ} (hT : T.card = n) {D0 D1 y0 y1 l : ℚ} (l0 : 0 ≤ l) (l1 : l ≤ 1)
    (hD : ((l * D0 + (1 - l) * D1 : ℚ) : ℝ) ≤ (same T).card) {m0 : ℕ} {ts : List ℚ}
    (h0 : d.good n D0 y0 m0 (plain ts) = true) (h1 : d.good n D1 y1 m0 (plain ts) = true) :
    ((l * y0 + (1 - l) * y1 : ℚ) : ℝ) < sh (single x T) := by
  refine area_of hd h hT hD (m0 := m0) (ps := plain ts) ?_
  simp only [Data.good, Bool.and_eq_true, decide_eq_true_eq] at h0 h1 ⊢
  obtain ⟨⟨m2, a0⟩, r0⟩ := h0
  obtain ⟨⟨-, a1⟩, r1⟩ := h1
  refine ⟨⟨m2, ?_⟩, runs_mix l0 l1 (by omega) r0 r1⟩
  have e : d.del n (l * D0 + (1 - l) * D1) = l * d.del n D0 + (1 - l) * d.del n D1 := by unfold Data.del; ring
  rw [e]
  rcases l0.eq_or_lt with rfl | l2
  · linarith
  · have a := mul_lt_mul_of_pos_left a0 l2
    have b := mul_le_mul_of_nonneg_left a1.le (sub_nonneg.2 l1)
    linarith

/-! ### Any number of bases, at most `k` failures -/

/-- **The bound without test**, for every number of bases and every `k ≥ 1`. -/
theorem level_of {d : Data} (hd : d.ok = true) (h : NoCap x T) (k : ℕ) :
    ((k:ℝ) + 1) * T.card - (T.card + k + 1) * (T.card - 3 * T.card * (1 - c45)) + T.card ^ 2 - 6 * T.card ^ 2 * (1 - c45)
      + 9 * (T.card : ℝ) ^ 2 * (d.c.U / 10 ^ 11) + 3 * (T.card : ℝ) ^ 2 * (d.c.V / 10 ^ 11) + (same T).card * d.gain ≤
      k * (T.card - 1) * sh {p | num x T p ≤ k} := by
  have hc := ok_c hd
  have m1 : MeasurableSet {p | num x T p ≤ k} := by
    have : {p | num x T p ≤ k} = ⋃ j ∈ Finset.range (k + 1), {p | num x T p = j} := by
      ext p; simp
    rw [this]; exact Finset.measurableSet_biUnion _ fun j _ => measurable_num h j
  have mo := moment h Finset.univ (fun _ : Unit => {p | num x T p ≤ k}) (fun _ => (k:ℝ) * (T.card - 1)) (fun _ _ => m1)
    (((k:ℝ) + 1) * T.card) (-(T.card + k + 1)) (by
      intro p _
      have a : (1:ℝ) ≤ num x T p := by exact_mod_cast num_pos h p
      have b : (num x T p : ℝ) ≤ T.card := by exact_mod_cast num_le p
      have k0 : (0:ℝ) ≤ k := k.cast_nonneg
      simp only [Finset.univ_unique, Finset.sum_singleton]
      by_cases c : num x T p ≤ k
      · rw [indicator_of_mem (show p ∈ {p | num x T p ≤ k} from c)]
        have c' : (num x T p : ℝ) ≤ k := by exact_mod_cast c
        simp only [Pi.one_apply]
        nlinarith [mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 b), mul_nonneg k0 (sub_nonneg.2 a)]
      · rw [indicator_of_notMem (show p ∉ {p | num x T p ≤ k} from c)]
        have c' : (k:ℝ) + 1 ≤ num x T p := by exact_mod_cast (not_le.1 c)
        nlinarith)
  simp only [Finset.univ_unique, Finset.sum_singleton] at mo
  have en := energy h hc
  have hc' := hc
  simp only [Cert.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc'
  have sq := square d.c.L hc'.1.1.1.1.1 (inc T) (∅ : Finset Unit) (ry x) (fun _ => 0) (fun _ => 0) (fun i _ => ry_norm h i) (by simp) 0
  simp only [Finset.sum_empty, mul_zero, sub_zero, add_zero] at sq
  have sq' := div_nonneg sq (show (0:ℝ) ≤ 10 ^ 11 * 2 ^ 30 by positivity)
  have ga := mul_le_mul_of_nonneg_left (ok_gain hd) (Nat.cast_nonneg (α := ℝ) (same T).card)
  linarith

end IslandAreas
