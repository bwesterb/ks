import FourBlockers.LowSlice
import FourBlockers.Last

/-!
# 057m, section 2: two winners at small overlap

`far_core`: `u` wins and is not nearer than `v`, from the sums; `LowPair.lean` puts the sums in.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace FourBlockers

open TriangleRules (E)
open StarBases Polygon Mates PatternRule
open Independent (ht an)
open OddCycleMean (pt_eq)
open ThreeForced (sh_box inner_frame frame_flip frame_rot)

attribute [local irreducible] two dz dw zrow wTab

/-! ### Boxes -/

theorem plane_null {a : E} (ha : ‖a‖ = 1) : dir.real {p : E | ⟪p, a⟫_ℝ = 0} = 0 := by
  have a0 : a ≠ 0 := by rintro rfl; simp at ha
  have : dir {p : E | ⟪p, a⟫_ℝ = 0} = 0 := by
    refine TakeOver.dir_ac ?_
    have : {p : E | ⟪p, a⟫_ℝ = 0} = ((ℝ ∙ a)ᗮ : Submodule ℝ E) := by
      ext p; simp [Submodule.mem_orthogonal_singleton_iff_inner_left]
    rw [this]
    refine Measure.addHaar_submodule _ _ fun ht => a0 ?_
    have : a ∈ (ℝ ∙ a)ᗮ := ht ▸ Submodule.mem_top
    simpa using Submodule.mem_orthogonal_singleton_iff_inner_left.1 this
  rw [measureReal_def, this]; rfl

/-- A box in height and azimuth; the heights may have both signs. -/
theorem sbox {a b c : E} (h : Frame a b c) {A : Set E} {s L l W : ℝ} (L0 : 0 ≤ L) (W0 : 0 ≤ W)
    (hA : ∀ p ∈ A, (s ≤ ht a p ∧ ht a p ≤ s + L) ∧ an b c p ∈ Icc l (l + W)) : dir.real A ≤ L * W / (4 * Real.pi) := by
  have hπ := Real.pi_pos
  have h' : Frame (-a) b c := by simpa using frame_flip h (r := -1) (s := 1) (t := 1) (by norm_num) (by norm_num) (by norm_num)
  have np : ∀ {p : E}, ⟪p, a⟫_ℝ ≠ 0 → 0 < ‖p‖ := fun {p} hp => norm_pos_iff.2 (by rintro rfl; simp at hp)
  have hneg : ∀ p : E, ht (-a) p = -ht a p := fun p => by unfold Independent.ht; rw [inner_neg_right, neg_div]
  have key : ∀ L₁ L₂ : ℝ, 0 ≤ L₁ → 0 ≤ L₂ → L₁ + L₂ ≤ L → (∃ s₁, ∀ p ∈ A, 0 < ⟪p, a⟫_ℝ → ht a p ∈ Icc s₁ (s₁ + L₁)) →
      (∃ s₂, ∀ p ∈ A, ⟪p, a⟫_ℝ < 0 → ht (-a) p ∈ Icc s₂ (s₂ + L₂)) → dir.real A ≤ L * W / (4 * Real.pi) := by
    rintro L₁ L₂ h1 h2 h12 ⟨s₁, H1⟩ ⟨s₂, H2⟩
    have b1 := sh_box h (A := {p | p ∈ A ∧ 0 < ⟪p, a⟫_ℝ}) (s := s₁) (l := l) (u := l + W) h1 W0 (by linarith) fun p hp => ⟨hp.2, H1 p hp.1 hp.2, (hA p hp.1).2⟩
    have b2 := sh_box h' (A := {p | p ∈ A ∧ ⟪p, a⟫_ℝ < 0}) (s := s₂) (l := l) (u := l + W) h2 W0 (by linarith)
      fun p hp => ⟨by rw [inner_neg_right]; linarith [hp.2], H2 p hp.1 hp.2, (hA p hp.1).2⟩
    rw [← dir_real] at b1 b2
    have cov : A ⊆ ({p | p ∈ A ∧ 0 < ⟪p, a⟫_ℝ} ∪ {p | p ∈ A ∧ ⟪p, a⟫_ℝ < 0}) ∪ {p | ⟪p, a⟫_ℝ = 0} := by
      intro p hp
      rcases lt_trichotomy ⟪p, a⟫_ℝ 0 with h | h | h
      · exact Or.inl (Or.inr ⟨hp, h⟩)
      · exact Or.inr h
      · exact Or.inl (Or.inl ⟨hp, h⟩)
    have e1 := measureReal_mono (μ := dir) cov (measure_ne_top _ _)
    have e2 := measureReal_union_le (μ := dir) ({p | p ∈ A ∧ 0 < ⟪p, a⟫_ℝ} ∪ {p | p ∈ A ∧ ⟪p, a⟫_ℝ < 0}) {p | ⟪p, a⟫_ℝ = 0}
    have e3 := measureReal_union_le (μ := dir) {p | p ∈ A ∧ 0 < ⟪p, a⟫_ℝ} {p | p ∈ A ∧ ⟪p, a⟫_ℝ < 0}
    have e4 : dir.real {p : E | ⟪p, a⟫_ℝ = 0} = 0 := by
      exact plane_null h.na
    have e5 : L₁ * W / (4 * Real.pi) + L₂ * W / (4 * Real.pi) ≤ L * W / (4 * Real.pi) := by
      rw [← add_div, ← add_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h12 W0) (by positivity)
    linarith
  have pos : ∀ p : E, 0 < ⟪p, a⟫_ℝ → 0 < ht a p := fun p hp => div_pos hp (np hp.ne')
  have neg : ∀ p : E, ⟪p, a⟫_ℝ < 0 → ht a p < 0 := fun p hp => div_neg_of_neg_of_pos hp (np hp.ne)
  rcases le_total 0 s with h0 | h0
  · exact key L 0 L0 le_rfl (by linarith) ⟨s, fun p hp _ => (hA p hp).1⟩ ⟨0, fun p hp hn => by have := neg p hn; have := (hA p hp).1.1; linarith⟩
  rcases le_total (s + L) 0 with h1 | h1
  · refine key 0 L le_rfl L0 (by linarith) ⟨0, fun p hp hn => by have := pos p hn; have := (hA p hp).1.2; linarith⟩ ⟨-(s + L), fun p hp _ => ?_⟩
    obtain ⟨h2, h3⟩ := (hA p hp).1
    rw [hneg]; constructor <;> linarith
  · refine key (s + L) (-s) h1 (by linarith) (by linarith) ⟨0, fun p hp hn => ⟨(pos p hn).le, by linarith [(hA p hp).1.2]⟩⟩ ⟨0, fun p hp hn => ?_⟩
    rw [hneg]
    exact ⟨by linarith [neg p hn], by linarith [(hA p hp).1.1]⟩

/-- Two height intervals over the same azimuths. -/
theorem ubox {a b c : E} (h : Frame a b c) {A : Set E} {l W : ℝ} (W0 : 0 ≤ W) {m n m' n' : ℕ} (h1 : m ≤ n) (h2 : m' ≤ n')
    (hA : ∀ p ∈ A, (((m : ℝ) ≤ 10000000 * ht a p + 10000000 ∧ 10000000 * ht a p + 10000000 ≤ n) ∨
      ((m' : ℝ) ≤ 10000000 * ht a p + 10000000 ∧ 10000000 * ht a p + 10000000 ≤ n')) ∧ an b c p ∈ Icc l (l + W)) :
    dir.real A ≤ lenU m n m' n' * W / (4 * Real.pi * 10000000) := by
  have hπ := Real.pi_pos
  have one : ∀ {A : Set E} {m n : ℕ}, m ≤ n → (∀ p ∈ A, ((m : ℝ) ≤ 10000000 * ht a p + 10000000 ∧ 10000000 * ht a p + 10000000 ≤ n) ∧ an b c p ∈ Icc l (l + W)) →
      dir.real A ≤ (n - m : ℕ) * W / (4 * Real.pi * 10000000) := by
    intro A m n hmn hA
    have c0 : (m : ℝ) ≤ n := by exact_mod_cast hmn
    refine (sbox h (A := A) (l := l) (s := ((m : ℝ) - 10000000) / 10000000) (L := ((n : ℝ) - m) / 10000000) (by apply div_nonneg <;> linarith) W0 fun p hp => ?_).trans (le_of_eq ?_)
    · obtain ⟨⟨a1, a2⟩, a3⟩ := hA p hp
      exact ⟨⟨by linarith, by linarith⟩, a3⟩
    · rw [Nat.cast_sub hmn]; field_simp
  by_cases hO : max m m' ≤ min n n'
  · have e : lenU m n m' n' = max n n' - min m m' := by unfold lenU; omega
    rw [e]
    refine one (by omega) fun p hp => ⟨?_, (hA p hp).2⟩
    rw [Nat.cast_min, Nat.cast_max]
    rcases (hA p hp).1 with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact ⟨(min_le_left _ _).trans a1, a2.trans (le_max_left _ _)⟩
    · exact ⟨(min_le_right _ _).trans a1, a2.trans (le_max_right _ _)⟩
  · have e : lenU m n m' n' = (n - m) + (n' - m') := by unfold lenU; omega
    have b1 := one (A := {p | p ∈ A ∧ ((m : ℝ) ≤ 10000000 * ht a p + 10000000 ∧ 10000000 * ht a p + 10000000 ≤ n)}) h1 fun p hp => ⟨hp.2, (hA p hp.1).2⟩
    have b2 := one (A := {p | p ∈ A ∧ ((m' : ℝ) ≤ 10000000 * ht a p + 10000000 ∧ 10000000 * ht a p + 10000000 ≤ n')}) h2 fun p hp => ⟨hp.2, (hA p hp.1).2⟩
    have cov : A ⊆ {p | p ∈ A ∧ ((m : ℝ) ≤ 10000000 * ht a p + 10000000 ∧ 10000000 * ht a p + 10000000 ≤ n)} ∪
        {p | p ∈ A ∧ ((m' : ℝ) ≤ 10000000 * ht a p + 10000000 ∧ 10000000 * ht a p + 10000000 ≤ n')} := fun p hp => by
      rcases (hA p hp).1 with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    refine (measureReal_mono (μ := dir) cov (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_)))
    rw [e, Nat.cast_add]; ring

/-! ### The two mates -/

/-- The winning region of `u` against the mates at angle `arctan q`, up to the factor `√(1+q²)`. -/
def Sl (a u w : E) (q : ℝ) (p : E) : Prop :=
  (⟪p, w⟫_ℝ + q * ⟪p, a⟫_ℝ) ^ 2 ≤ (1 + q ^ 2) * ⟪p, u⟫_ℝ ^ 2 ∧ (⟪p, a⟫_ℝ - q * ⟪p, w⟫_ℝ) ^ 2 ≤ (1 + q ^ 2) * ⟪p, u⟫_ℝ ^ 2

theorem Sl.flip {a u w p : E} {q r s : ℝ} (hr : r ^ 2 = 1) (hs : s ^ 2 = 1) (h : Sl a u w q p) : Sl (r • a) (s • u) (r • w) q p := by
  unfold Sl at *
  simp only [inner_smul_right]
  obtain ⟨h1, h2⟩ := h
  constructor
  · calc _ = r ^ 2 * (⟪p, w⟫_ℝ + q * ⟪p, a⟫_ℝ) ^ 2 := by ring
      _ ≤ (1 + q ^ 2) * ⟪p, u⟫_ℝ ^ 2 := by rw [hr, one_mul]; exact h1
      _ = (1 + q ^ 2) * (s ^ 2 * ⟪p, u⟫_ℝ ^ 2) := by rw [hs, one_mul]
      _ = _ := by ring
  · calc _ = r ^ 2 * (⟪p, a⟫_ℝ - q * ⟪p, w⟫_ℝ) ^ 2 := by ring
      _ ≤ (1 + q ^ 2) * ⟪p, u⟫_ℝ ^ 2 := by rw [hr, one_mul]; exact h2
      _ = (1 + q ^ 2) * (s ^ 2 * ⟪p, u⟫_ℝ ^ 2) := by rw [hs, one_mul]
      _ = _ := by ring

/-- From the first mate `(A1, B1)` with `|B1| ≤ |A1|` to the tangent. -/
theorem to_q {a u w : E} {A1 B1 : ℝ} (hle : |B1| ≤ |A1|) (hsq : A1 ^ 2 + B1 ^ 2 = 1) : ∃ q, (0 ≤ q ∧ q ≤ 1) ∧ ∃ s : Bool, ∀ p : E,
    (A1 * ⟪p, a⟫_ℝ + B1 * ⟪p, w⟫_ℝ) ^ 2 ≤ ⟪p, u⟫_ℝ ^ 2 → (-B1 * ⟪p, a⟫_ℝ + A1 * ⟪p, w⟫_ℝ) ^ 2 ≤ ⟪p, u⟫_ℝ ^ 2 → Sl (cond s (-a) a) u w q p := by
  have A0 : A1 ≠ 0 := by
    rintro rfl
    rw [abs_zero] at hle
    have : B1 = 0 := abs_eq_zero.1 (le_antisymm hle (abs_nonneg _))
    rw [this] at hsq; norm_num at hsq
  obtain ⟨e, he⟩ : ∃ e, e = B1 / A1 := ⟨_, rfl⟩
  have eB : B1 = e * A1 := by rw [he]; field_simp
  have e1 : |e| ≤ 1 := by rw [he, abs_div]; exact (div_le_one (abs_pos.2 A0)).2 hle
  obtain ⟨e2, e3⟩ := abs_le.1 e1
  have eA : A1 ^ 2 * (1 + e ^ 2) = 1 := by rw [eB] at hsq; linarith
  have R : 0 < 1 + e ^ 2 := by positivity
  have m1 : ∀ p : E, (A1 * ⟪p, a⟫_ℝ + B1 * ⟪p, w⟫_ℝ) ^ 2 ≤ ⟪p, u⟫_ℝ ^ 2 → (⟪p, a⟫_ℝ + e * ⟪p, w⟫_ℝ) ^ 2 ≤ (1 + e ^ 2) * ⟪p, u⟫_ℝ ^ 2 := fun p h => by
    calc _ = (A1 ^ 2 * (1 + e ^ 2)) * (⟪p, a⟫_ℝ + e * ⟪p, w⟫_ℝ) ^ 2 := by rw [eA, one_mul]
      _ = (1 + e ^ 2) * (A1 * ⟪p, a⟫_ℝ + B1 * ⟪p, w⟫_ℝ) ^ 2 := by rw [eB]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h R.le
  have m2 : ∀ p : E, (-B1 * ⟪p, a⟫_ℝ + A1 * ⟪p, w⟫_ℝ) ^ 2 ≤ ⟪p, u⟫_ℝ ^ 2 → (⟪p, w⟫_ℝ - e * ⟪p, a⟫_ℝ) ^ 2 ≤ (1 + e ^ 2) * ⟪p, u⟫_ℝ ^ 2 := fun p h => by
    calc _ = (A1 ^ 2 * (1 + e ^ 2)) * (⟪p, w⟫_ℝ - e * ⟪p, a⟫_ℝ) ^ 2 := by rw [eA, one_mul]
      _ = (1 + e ^ 2) * (-B1 * ⟪p, a⟫_ℝ + A1 * ⟪p, w⟫_ℝ) ^ 2 := by rw [eB]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h R.le
  rcases le_total 0 e with h0 | h0
  · refine ⟨e, ⟨h0, e3⟩, true, fun p h1 h2 => ⟨?_, ?_⟩⟩
    · refine le_trans (le_of_eq ?_) (m2 p h2)
      show (_ + _ * ⟪p, -a⟫_ℝ) ^ 2 = _
      rw [inner_neg_right]; ring
    · refine le_trans (le_of_eq ?_) (m1 p h1)
      show (⟪p, -a⟫_ℝ - _) ^ 2 = _
      rw [inner_neg_right]; ring
  · refine ⟨-e, ⟨by linarith, by linarith⟩, false, fun p h1 h2 => ⟨?_, ?_⟩⟩
    · refine le_trans (le_of_eq ?_) ((m2 p h2).trans (le_of_eq ?_))
      · show (_ + _ * ⟪p, a⟫_ℝ) ^ 2 = _
        ring
      · ring
    · refine le_trans (le_of_eq ?_) ((m1 p h1).trans (le_of_eq ?_))
      · show (⟪p, a⟫_ℝ - _) ^ 2 = _
        ring
      · ring

theorem mates_q {a u w m n : E} (F : Frame a u w) (hm : Frame u m n) : ∃ q, (0 ≤ q ∧ q ≤ 1) ∧ ∃ s : Bool, ∀ p : E,
    ⟪p, m⟫_ℝ ^ 2 ≤ ⟪p, u⟫_ℝ ^ 2 → ⟪p, n⟫_ℝ ^ 2 ≤ ⟪p, u⟫_ℝ ^ 2 → Sl (cond s (-a) a) u w q p := by
  have my : ⟪m, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact hm.ab
  have ny : ⟪n, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact hm.ac
  have m1 := F.norm_sq m
  have n1 := F.norm_sq n
  have mn := inner_frame F m n
  rw [hm.nb, my] at m1
  rw [hm.nc, ny] at n1
  rw [hm.bc, my, ny] at mn
  have pm := fun p => inner_frame F p m
  have pn := fun p => inner_frame F p n
  simp only [my] at pm
  simp only [ny] at pn
  set A1 := ⟪m, a⟫_ℝ
  set B1 := ⟪m, w⟫_ℝ
  set A2 := ⟪n, a⟫_ℝ
  set B2 := ⟪n, w⟫_ℝ
  obtain ⟨g, hg⟩ : ∃ g, g = A1 * B2 - B1 * A2 := ⟨_, rfl⟩
  have g2 : g ^ 2 = 1 := by
    have : g ^ 2 = (A1 ^ 2 + B1 ^ 2) * (A2 ^ 2 + B2 ^ 2) - (A1 * A2 + B1 * B2) ^ 2 := by rw [hg]; ring
    rw [this]; nlinarith
  have ea : A2 = -B1 * g := by
    have : A2 * (A1 ^ 2 + B1 ^ 2) = A1 * (A1 * A2 + B1 * B2) - B1 * g := by rw [hg]; ring
    rw [show A1 ^ 2 + B1 ^ 2 = 1 by linarith, show A1 * A2 + B1 * B2 = 0 by linarith] at this; linarith
  have eb : B2 = A1 * g := by
    have : B2 * (A1 ^ 2 + B1 ^ 2) = B1 * (A1 * A2 + B1 * B2) + A1 * g := by rw [hg]; ring
    rw [show A1 ^ 2 + B1 ^ 2 = 1 by linarith, show A1 * A2 + B1 * B2 = 0 by linarith] at this; linarith
  have H1 : ∀ p : E, ⟪p, m⟫_ℝ ^ 2 ≤ ⟪p, u⟫_ℝ ^ 2 → (A1 * ⟪p, a⟫_ℝ + B1 * ⟪p, w⟫_ℝ) ^ 2 ≤ ⟪p, u⟫_ℝ ^ 2 := fun p h3 => by
    rw [pm] at h3
    refine le_trans (le_of_eq ?_) h3; ring
  have H2 : ∀ p : E, ⟪p, n⟫_ℝ ^ 2 ≤ ⟪p, u⟫_ℝ ^ 2 → (-B1 * ⟪p, a⟫_ℝ + A1 * ⟪p, w⟫_ℝ) ^ 2 ≤ ⟪p, u⟫_ℝ ^ 2 := fun p h4 => by
    rw [pn, ea, eb] at h4
    refine le_trans (le_of_eq ?_) h4
    calc _ = (-B1 * ⟪p, a⟫_ℝ + A1 * ⟪p, w⟫_ℝ) ^ 2 * g ^ 2 := by rw [g2, mul_one]
      _ = _ := by ring
  rcases le_total |B1| |A1| with hle | hle
  · obtain ⟨q, hq, s, H⟩ := to_q (a := a) (u := u) (w := w) hle (by linarith)
    exact ⟨q, hq, s, fun p h1 h2 => H p (H1 p h1) (H2 p h2)⟩
  · obtain ⟨q, hq, s, H⟩ := to_q (a := a) (u := u) (w := w) (A1 := -B1) (B1 := A1) (by rwa [abs_neg]) (by rw [neg_sq]; linarith)
    exact ⟨q, hq, s, fun p h1 h2 => H p (H2 p h2) (le_trans (le_of_eq (by ring)) (H1 p h1))⟩

/-! ### Azimuths -/

noncomputable def la (j : ℕ) : ℝ := Real.arctan ((tt j : ℝ) / 10000)

theorem la_mono : Monotone la := fun i j h => Real.arctan_strictMono.monotone (by
  have : (tt i : ℝ) ≤ tt j := by unfold tt; push_cast; have : (i : ℝ) ≤ j := by exact_mod_cast h
                                 linarith
  linarith)

theorem la_step {j : ℕ} (hj : j < 191) : (if j < 115 then (1 : ℝ) else 2) * (la (j + 1) - la j) ≤ dw wTab j / 1000000000 := by
  have h := okW j hj
  unfold OkW at h
  have h' : 300000000000000 * (if j < 115 then (1 : ℝ) else 2) ≤ dw wTab j * (100000000 + (8422 + 30 * j) ^ 2) := by exact_mod_cast h
  obtain ⟨t, ht⟩ : ∃ t, t = ((8422 : ℝ) + 30 * j) / 10000 := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; positivity
  have e0 : la j = Real.arctan t := by unfold la tt; push_cast; rw [ht]
  have e1 : la (j + 1) = Real.arctan (t + 3 / 1000) := by unfold la tt; push_cast; rw [ht]; congr 1; ring
  have mv : la (j + 1) - la j ≤ 1 / (1 + t ^ 2) * (3 / 1000) := by
    rw [e0, e1]
    have := Convex.image_sub_le_mul_sub_of_deriv_le (D := Icc t (t + 3 / 1000)) (f := Real.arctan) (C := 1 / (1 + t ^ 2)) (convex_Icc _ _)
      Real.continuous_arctan.continuousOn Real.differentiable_arctan.differentiableOn (fun x hx => by
        rw [interior_Icc] at hx
        rw [Real.deriv_arctan]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have := pow_le_pow_left₀ t0 hx.1.le 2
        linarith) t ⟨le_rfl, by linarith⟩ (t + 3 / 1000) ⟨by linarith, le_rfl⟩ (by linarith)
    linarith
  have m0 : 0 ≤ (if j < 115 then (1 : ℝ) else 2) := by split_ifs <;> norm_num
  refine (mul_le_mul_of_nonneg_left mv m0).trans ?_
  rw [show ((8422 : ℝ) + 30 * j) = 10000 * t by rw [ht]; ring] at h'
  rw [← mul_assoc, mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem la_sum : ∀ k ≤ 191, la k - la 0 + (if k ≤ 115 then 0 else la k - la 115) ≤ ∑ j ∈ Finset.range k, (dw wTab j : ℝ) / 1000000000 := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := la_step (j := k) (by omega)
    rw [Finset.sum_range_succ]
    by_cases h : k < 115
    · rw [if_pos (by omega)] at h1 ⊢; rw [if_pos h] at h2; linarith
    · rw [if_neg h] at h2; rw [if_neg (by omega)]
      by_cases h3 : k = 115
      · subst h3; rw [if_pos le_rfl] at h1; linarith
      · rw [if_neg (by omega)] at h1; linarith

/-- The length in strip `j` of the azimuths from `θ` on. -/
noncomputable def mm (θ : ℝ) (j : ℕ) : ℝ := max 0 (la (j + 1) - θ) - max 0 (la j - θ)

theorem mm_sum {θ θ' : ℝ} (h : θ + θ' = Real.pi / 2) (h0 : la 0 ≤ θ) (h1 : la 0 ≤ θ') {k : ℕ} (hk : k ≤ 191) :
    ∑ j ∈ Finset.range k, (mm θ j + mm θ' j) ≤ ∑ j ∈ Finset.range k, (dw wTab j : ℝ) / 1000000000 := by
  refine le_trans ?_ (la_sum k hk)
  unfold mm
  rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun j => max 0 (la j - θ)), Finset.sum_range_sub (fun j => max 0 (la j - θ')),
    max_eq_left (by linarith : la 0 - θ ≤ 0), max_eq_left (by linarith : la 0 - θ' ≤ 0)]
  have m0 := la_mono (Nat.zero_le k)
  have low : la 0 + la 115 ≤ Real.pi / 2 := by
    have e : Real.pi / 2 - la 0 = Real.arctan ((tt 0 : ℝ) / 10000)⁻¹ := by
      rw [Real.arctan_inv_of_pos (by unfold tt; norm_num)]; rfl
    have : la 115 ≤ Real.arctan ((tt 0 : ℝ) / 10000)⁻¹ := Real.arctan_strictMono.monotone (by unfold tt; norm_num)
    linarith
  have high : k ≤ 115 → la k ≤ Real.pi / 2 - la 0 := fun h => by have := la_mono h; linarith
  split_ifs with hc
  · have := high hc
    rcases max_cases 0 (la k - θ) with ⟨e, h2⟩ | ⟨e, h2⟩ <;> rcases max_cases 0 (la k - θ') with ⟨e', h3⟩ | ⟨e', h3⟩ <;> rw [e, e'] <;> linarith
  · have := la_mono (show 115 ≤ k by omega)
    rcases max_cases 0 (la k - θ) with ⟨e, h2⟩ | ⟨e, h2⟩ <;> rcases max_cases 0 (la k - θ') with ⟨e', h3⟩ | ⟨e', h3⟩ <;> rw [e, e'] <;> linarith

/-- Summation by parts. -/
theorem parts {g m w : ℕ → ℝ} {n : ℕ} (g0 : ∀ j < n, 0 ≤ g j) (g1 : ∀ i j, i ≤ j → j < n → g j ≤ g i)
    (h : ∀ k ≤ n, ∑ j ∈ Finset.range k, m j ≤ ∑ j ∈ Finset.range k, w j) : ∑ j ∈ Finset.range n, g j * m j ≤ ∑ j ∈ Finset.range n, g j * w j := by
  have key : ∀ k < n, g k * (∑ j ∈ Finset.range (k + 1), w j - ∑ j ∈ Finset.range (k + 1), m j) ≤
      ∑ j ∈ Finset.range (k + 1), g j * w j - ∑ j ∈ Finset.range (k + 1), g j * m j := by
    intro k
    induction k with
    | zero => intro _; simp; linarith
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := mul_le_mul_of_nonneg_right (g1 k (k + 1) (by omega) hk) (sub_nonneg.2 (h (k + 1) (by omega)))
      rw [Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ _ (k + 1)]
      linarith
  rcases n with _ | n
  · simp
  · have := key n (by omega)
    have := mul_nonneg (g0 n (by omega)) (sub_nonneg.2 (h (n + 1) le_rfl))
    linarith

/-! ### One side -/

theorem az {u w p : E} (h : 0 < ⟪p, u⟫_ℝ) : an u w p = Real.arctan (⟪p, w⟫_ℝ / ⟪p, u⟫_ℝ) := by
  have h1 : |Complex.arg ⟨⟪p, u⟫_ℝ, ⟪p, w⟫_ℝ⟩| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h)
  obtain ⟨h2, h3⟩ := abs_lt.1 h1
  have := Real.arctan_tan h2 h3
  rw [Complex.tan_arg] at this
  exact this.symm

theorem height {a u w p : E} (F : Frame a u w) (h : 0 < ⟪p, u⟫_ℝ) :
    ht a p = (⟪p, a⟫_ℝ / ⟪p, u⟫_ℝ) / √(1 + (⟪p, w⟫_ℝ / ⟪p, u⟫_ℝ) ^ 2 + (⟪p, a⟫_ℝ / ⟪p, u⟫_ℝ) ^ 2) := by
  have n := F.norm_sq p
  have e : 1 + (⟪p, w⟫_ℝ / ⟪p, u⟫_ℝ) ^ 2 + (⟪p, a⟫_ℝ / ⟪p, u⟫_ℝ) ^ 2 = (‖p‖ / ⟪p, u⟫_ℝ) ^ 2 := by
    rw [div_pow, div_pow, div_pow, n]; field_simp; ring
  rw [e, Real.sqrt_sq (div_nonneg (norm_nonneg _) h.le)]
  unfold Independent.ht
  rw [div_div_div_cancel_right₀ h.ne']

/-- The slice at `p`. -/
theorem slice_at {a u w p : E} (F : Frame a u w) (h : 0 < ⟪p, u⟫_ℝ) {q : ℝ} (hS : Sl a u w q p) {i j : ℕ} (hi : i < 96) (hj : j < 191) (q0 : (i : ℝ) ≤ 96 * q)
    (q1 : 96 * q ≤ i + 1) (t0 : (tt j : ℝ) ≤ 10000 * (⟪p, w⟫_ℝ / ⟪p, u⟫_ℝ)) (t1 : 10000 * (⟪p, w⟫_ℝ / ⟪p, u⟫_ℝ) ≤ (tt (j + 1) : ℝ)) :
    (zlo i j : ℝ) ≤ 10000000 * ht a p + 10000000 ∧ 10000000 * ht a p + 10000000 ≤ (zhi i j : ℝ) := by
  have cs : √(1 + q ^ 2) ^ 2 = 1 + q ^ 2 := Real.sq_sqrt (by positivity)
  have c0 := Real.sqrt_nonneg (1 + q ^ 2)
  rw [height F h]
  have dv : ∀ {A : ℝ}, A ^ 2 ≤ (1 + q ^ 2) * ⟪p, u⟫_ℝ ^ 2 → |A / ⟪p, u⟫_ℝ| ≤ √(1 + q ^ 2) := fun {A} hA => by
    rw [abs_div, abs_of_pos h, div_le_iff₀ h]
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg c0 h.le)
    rwa [mul_pow, cs]
  refine slice hi (okZ hi hj) q0 q1 t0 t1 c0 cs ?_ ?_
  · refine le_trans (le_of_eq ?_) (dv hS.1); congr 1; ring
  · refine le_trans (le_of_eq ?_) (dv hS.2); congr 1; ring

theorem side {a u w : E} (F : Frame a u w) {i k : ℕ} (hi : i < 96) (hk : k < 96) (s : Bool) {q₁ q₂ : ℝ} (qi : (i : ℝ) ≤ 96 * q₁ ∧ 96 * q₁ ≤ i + 1)
    (qk : (k : ℝ) ≤ 96 * q₂ ∧ 96 * q₂ ≤ k + 1) {τ : ℝ} (hτ : 8422 / 10000 ≤ τ) {A : Set E}
    (hA : ∀ p ∈ A, 0 < ⟪p, u⟫_ℝ ∧ τ * ⟪p, u⟫_ℝ ≤ ⟪p, w⟫_ℝ ∧ (Sl a u w q₁ p ∨ Sl (cond s (-a) a) u w q₂ p)) {g : ℕ → ℕ}
    (hg : ∀ j < 191, lenJ s (dz (zrow i) j) (dz (zrow k) j) ≤ g j) :
    dir.real A ≤ ∑ j ∈ Finset.range 191, (g j : ℝ) * mm (Real.arctan τ) j / (4 * Real.pi * 10000000) := by
  have hπ := Real.pi_pos
  have F' : Frame (-a) u w := by simpa using frame_flip F (r := -1) (s := 1) (t := 1) (by norm_num) (by norm_num) (by norm_num)
  have T : ∀ p ∈ A, τ ≤ ⟪p, w⟫_ℝ / ⟪p, u⟫_ℝ := fun p hp => (le_div_iff₀ (hA p hp).1).2 (hA p hp).2.1
  have T2 : ∀ p ∈ A, ⟪p, w⟫_ℝ / ⟪p, u⟫_ℝ ≤ 14152 / 10000 := fun p hp => by
    obtain ⟨h0, -, h1⟩ := hA p hp
    have key : ∀ {a : E} {q : ℝ}, Sl a u w q p → ⟪p, w⟫_ℝ ^ 2 ≤ 2 * ⟪p, u⟫_ℝ ^ 2 := fun {a q} h => by
      obtain ⟨h1, h2⟩ := h
      have : (1 + q ^ 2) * ⟪p, w⟫_ℝ ^ 2 ≤ (1 + q ^ 2) * (2 * ⟪p, u⟫_ℝ ^ 2) := by nlinarith [mul_nonneg (by positivity : 0 ≤ 1 + q ^ 2) (sq_nonneg ⟪p, a⟫_ℝ)]
      exact le_of_mul_le_mul_left this (by positivity)
    have h2 : ⟪p, w⟫_ℝ ^ 2 ≤ 2 * ⟪p, u⟫_ℝ ^ 2 := h1.elim key key
    rw [div_le_iff₀ h0]
    refine le_of_sq_le_sq (h2.trans ?_) (by positivity)
    nlinarith [sq_nonneg ⟪p, u⟫_ℝ]
  have cov : A ⊆ ⋃ j ∈ Finset.range 191, {p | p ∈ A ∧ (tt j : ℝ) ≤ 10000 * (⟪p, w⟫_ℝ / ⟪p, u⟫_ℝ) ∧ 10000 * (⟪p, w⟫_ℝ / ⟪p, u⟫_ℝ) ≤ (tt (j + 1) : ℝ)} := by
    intro p hp
    have h1 := T p hp
    have h2 := T2 p hp
    set t := ⟪p, w⟫_ℝ / ⟪p, u⟫_ℝ
    simp only [mem_iUnion, Finset.mem_range]
    have x0 : 0 ≤ (10000 * t - 8422) / 30 := by apply div_nonneg <;> linarith
    have f1 := Nat.floor_le x0
    have f2 := Nat.lt_floor_add_one ((10000 * t - 8422) / 30)
    rcases Nat.lt_or_ge ⌊(10000 * t - 8422) / 30⌋₊ 191 with h | h
    · refine ⟨_, h, hp, ?_, ?_⟩ <;> unfold tt <;> push_cast <;> linarith
    · have : (191 : ℝ) ≤ ⌊(10000 * t - 8422) / 30⌋₊ := by exact_mod_cast h
      refine ⟨190, by norm_num, hp, ?_, ?_⟩ <;> unfold tt <;> push_cast <;> linarith
  refine (measureReal_mono (μ := dir) cov (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j hj => ?_))
  have hj := Finset.mem_range.1 hj
  set θ := Real.arctan τ with hθ
  have mj := la_mono (Nat.le_succ j)
  have azp : ∀ p ∈ {p | p ∈ A ∧ (tt j : ℝ) ≤ 10000 * (⟪p, w⟫_ℝ / ⟪p, u⟫_ℝ) ∧ 10000 * (⟪p, w⟫_ℝ / ⟪p, u⟫_ℝ) ≤ (tt (j + 1) : ℝ)},
      (la j ≤ an u w p ∧ θ ≤ an u w p) ∧ an u w p ≤ la (j + 1) := by
    rintro p ⟨hp, h1, h2⟩
    rw [az (hA p hp).1]
    exact ⟨⟨Real.arctan_strictMono.monotone (by linarith), Real.arctan_strictMono.monotone (T p hp)⟩, Real.arctan_strictMono.monotone (by linarith)⟩
  have M0 : 0 ≤ mm θ j := by unfold mm; exact sub_nonneg.2 (max_le_max le_rfl (by linarith))
  rcases lt_or_ge (la (j + 1)) θ with hlt | hge
  · rw [eq_empty_of_forall_notMem (s := {p | p ∈ A ∧ _}) fun p hp => by have := azp p hp; linarith, measureReal_empty]
    positivity
  have eM : mm θ j = la (j + 1) - max (la j) θ := by
    unfold mm
    rw [max_eq_right (by linarith)]
    rcases le_total (la j) θ with h | h
    · rw [max_eq_left (by linarith), max_eq_right h]; ring
    · rw [max_eq_right (by linarith), max_eq_left h]; ring
  obtain ⟨-, -, -, -, a1, a2⟩ := okZ hi hj
  obtain ⟨-, -, -, -, b1, b2⟩ := okZ hk hj
  have fin : ∀ {m' n' : ℕ}, m' ≤ n' → lenU (zlo i j) (zhi i j) m' n' ≤ g j → (∀ p ∈ A, 0 < ⟪p, u⟫_ℝ → Sl (cond s (-a) a) u w q₂ p →
      (tt j : ℝ) ≤ 10000 * (⟪p, w⟫_ℝ / ⟪p, u⟫_ℝ) → 10000 * (⟪p, w⟫_ℝ / ⟪p, u⟫_ℝ) ≤ (tt (j + 1) : ℝ) →
      (m' : ℝ) ≤ 10000000 * ht a p + 10000000 ∧ 10000000 * ht a p + 10000000 ≤ n') →
      dir.real {p | p ∈ A ∧ (tt j : ℝ) ≤ 10000 * (⟪p, w⟫_ℝ / ⟪p, u⟫_ℝ) ∧ 10000 * (⟪p, w⟫_ℝ / ⟪p, u⟫_ℝ) ≤ (tt (j + 1) : ℝ)} ≤
        (g j : ℝ) * mm θ j / (4 * Real.pi * 10000000) := by
    intro m' n' hmn hl H
    refine (ubox F (l := max (la j) θ) (W := mm θ j) M0 a1 hmn fun p hp => ⟨?_, ?_⟩).trans ?_
    · obtain ⟨hp', h1, h2⟩ := hp
      obtain ⟨h3, -, h4 | h4⟩ := hA p hp'
      · exact Or.inl (slice_at F h3 h4 hi hj qi.1 qi.2 h1 h2)
      · exact Or.inr (H p hp' h3 h4 h1 h2)
    · obtain ⟨⟨h1, h2⟩, h3⟩ := azp p hp
      exact ⟨max_le h1 h2, by rw [eM]; linarith⟩
    · refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) M0) (by positivity)
  cases s
  · exact fin b1 (hg j hj) fun p _ h3 h4 h1 h2 => slice_at F h3 h4 hk hj qk.1 qk.2 h1 h2
  · refine fin (m' := 20000000 - zhi k j) (n' := 20000000 - zlo k j) (by omega) (hg j hj) fun p _ h3 h4 h1 h2 => ?_
    have := slice_at F' h3 h4 hk hj qk.1 qk.2 h1 h2
    have e : ht (-a) p = -ht a p := by unfold Independent.ht; rw [inner_neg_right, neg_div]
    rw [e] at this
    rw [Nat.cast_sub b2, Nat.cast_sub (b1.trans b2)]
    push_cast
    constructor <;> linarith

/-! ### The farther ray -/

theorem far_core {a u w : E} (F : Frame a u w) {i k : ℕ} (hi : i < 96) (hk : k < 96) (s : Bool) {q₁ q₂ : ℝ} (qi : (i : ℝ) ≤ 96 * q₁ ∧ 96 * q₁ ≤ i + 1)
    (qk : (k : ℝ) ≤ 96 * q₂ ∧ 96 * q₂ ≤ k + 1) {c σ : ℝ} (σ0 : 0 < σ) (n : c ^ 2 + σ ^ 2 = 1) (hc : |c| ≤ 17 / 100) {A : Set E}
    (hA : ∀ p ∈ A, ⟪p, u⟫_ℝ ≠ 0 ∧ ⟪p, u⟫_ℝ ^ 2 ≤ (c * ⟪p, u⟫_ℝ + σ * ⟪p, w⟫_ℝ) ^ 2 ∧ (Sl a u w q₁ p ∨ Sl (cond s (-a) a) u w q₂ p)) {K : ℝ}
    (hT : (two s (zrow i) (zrow k) wTab 191 0 0 : ℝ) ≤ K * 3141590000) : 10 ^ 7 * dir.real A ≤ K / 2 := by
  have hπ := Real.pi_pos
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  obtain ⟨g, G1, -, G3, G4⟩ := two_spec s (zrow i) (zrow k) wTab 191 0 0
  -- the two bounds for the tangent
  have tb : ∀ e : ℝ, e ^ 2 = c ^ 2 → e ≤ 17 / 100 → -(17 / 100) ≤ e → 8422 / 10000 ≤ (1 - e) / σ := fun e h1 h2 h3 => by
    rw [le_div_iff₀ σ0]
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [mul_pow, show σ ^ 2 = (1 - e) * (1 + e) by linarith]
    have k1 : 0 ≤ 1 - e := by linarith only [h2]
    have k2 : 0 ≤ (1 - e) - (8422 / 10000) ^ 2 * (1 + e) := by norm_num; linarith only [h2]
    linarith only [mul_nonneg k1 k2]
  have t1 := tb c rfl c2 c1
  have t2 := tb (-c) (neg_sq c) (by linarith) (by linarith)
  set τ : Fin 2 → ℝ := ![(1 - c) / σ, (1 - -c) / σ] with hτ
  have θs : Real.arctan (τ 0) + Real.arctan (τ 1) = Real.pi / 2 := by
    have : τ 1 = (τ 0)⁻¹ := by
      show (1 - -c) / σ = ((1 - c) / σ)⁻¹
      rw [inv_div, div_eq_div_iff σ0.ne' (by linarith)]; linarith
    rw [this, Real.arctan_inv_of_pos (by show 0 < (1 - c) / σ; linarith)]; ring
  have la0 : la 0 = Real.arctan (8422 / 10000) := by unfold la tt; norm_num
  have l1 : la 0 ≤ Real.arctan (τ 0) := by rw [la0]; exact Real.arctan_strictMono.monotone t1
  have l2 : la 0 ≤ Real.arctan (τ 1) := by rw [la0]; exact Real.arctan_strictMono.monotone t2
  set sg : Fin 2 → ℝ := ![1, -1] with hsg
  have sq : ∀ i, sg i ^ 2 = 1 := fun i => by fin_cases i <;> norm_num [hsg]
  have cov : A ⊆ ⋃ o ∈ (Finset.univ : Finset (Fin 2 × Fin 2)), {p | p ∈ A ∧ 0 < ⟪p, sg o.1 • u⟫_ℝ ∧ τ o.2 * ⟪p, sg o.1 • u⟫_ℝ ≤ ⟪p, (sg o.1 * sg o.2) • w⟫_ℝ} := by
    intro p hp
    obtain ⟨h0, h1, -⟩ := hA p hp
    simp only [mem_iUnion, inner_smul_right]
    obtain ⟨o, ho⟩ : ∃ o, 0 < sg o * ⟪p, u⟫_ℝ := by
      rcases h0.lt_or_gt with h | h
      · exact ⟨1, by show 0 < (-1 : ℝ) * _; linarith⟩
      · exact ⟨0, by show 0 < (1 : ℝ) * _; linarith⟩
    obtain ⟨x, hx⟩ : ∃ x, x = sg o * ⟪p, u⟫_ℝ := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = sg o * ⟪p, w⟫_ℝ := ⟨_, rfl⟩
    have h2 : x ^ 2 ≤ (c * x + σ * y) ^ 2 := by
      calc x ^ 2 = sg o ^ 2 * ⟪p, u⟫_ℝ ^ 2 := by rw [hx]; ring
        _ ≤ sg o ^ 2 * (c * ⟪p, u⟫_ℝ + σ * ⟪p, w⟫_ℝ) ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = _ := by rw [hx, hy]; ring
    rw [← hx] at ho
    have h3 := sq_le_sq.1 h2
    rw [abs_of_pos ho] at h3
    rcases le_total 0 (c * x + σ * y) with h | h
    · rw [abs_of_nonneg h] at h3
      refine ⟨(o, 0), Finset.mem_univ _, hp, by simpa only [← hx] using ho, ?_⟩
      show (1 - c) / σ * (sg o * _) ≤ sg o * 1 * _
      rw [mul_one, ← hx, ← hy, div_mul_eq_mul_div, div_le_iff₀ σ0]; linarith
    · rw [abs_of_nonpos h] at h3
      refine ⟨(o, 1), Finset.mem_univ _, hp, by simpa only [← hx] using ho, ?_⟩
      show (1 - -c) / σ * (sg o * _) ≤ sg o * -1 * _
      rw [← hx, show sg o * -1 * ⟪p, w⟫_ℝ = -y by rw [hy]; ring, div_mul_eq_mul_div, div_le_iff₀ σ0]; linarith
  have pc : ∀ o : Fin 2 × Fin 2, dir.real {p | p ∈ A ∧ 0 < ⟪p, sg o.1 • u⟫_ℝ ∧ τ o.2 * ⟪p, sg o.1 • u⟫_ℝ ≤ ⟪p, (sg o.1 * sg o.2) • w⟫_ℝ} ≤
      ∑ j ∈ Finset.range 191, (g j : ℝ) * mm (Real.arctan (τ o.2)) j / (4 * Real.pi * 10000000) := fun o => by
    have r2 : (sg o.1 * sg o.2) ^ 2 = 1 := by rw [mul_pow, sq, sq, one_mul]
    refine side (frame_flip F r2 (sq o.1) r2) hi hk s qi qk (by obtain ⟨-, o⟩ := o; fin_cases o; exacts [t1, t2]) (fun p hp => ⟨hp.2.1, hp.2.2, ?_⟩) G1
    rcases (hA p hp.1).2.2 with h | h
    · exact Or.inl (h.flip r2 (sq o.1))
    · refine Or.inr ?_
      have := h.flip r2 (sq o.1)
      cases s
      · exact this
      · show Sl (-((sg o.1 * sg o.2) • a)) _ _ _ _
        rw [← smul_neg]; exact this
  have B1 := (measureReal_mono (μ := dir) cov (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun o _ => pc o))
  rw [Fintype.sum_prod_type] at B1
  simp only [Fin.sum_univ_two] at B1
  have B2 := parts (n := 191) (g := fun j => (g j : ℝ)) (m := fun j => mm (Real.arctan (τ 0)) j + mm (Real.arctan (τ 1)) j) (w := fun j => (dw wTab j : ℝ) / 1000000000)
    (fun _ _ => Nat.cast_nonneg _) (fun i j h1 h2 => by exact_mod_cast G3 i j h1 h2) fun k hk => mm_sum θs l1 l2 hk
  have e1 : (two s (zrow i) (zrow k) wTab 191 0 0 : ℝ) = 1000000000 * ∑ j ∈ Finset.range 191, (g j : ℝ) * ((dw wTab j : ℝ) / 1000000000) := by
    rw [G4, Finset.mul_sum]; push_cast; rw [zero_add]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1] at hT
  have e2 : ∑ j ∈ Finset.range 191, (g j : ℝ) * mm (Real.arctan (τ 0)) j / (4 * Real.pi * 10000000) +
      ∑ j ∈ Finset.range 191, (g j : ℝ) * mm (Real.arctan (τ 1)) j / (4 * Real.pi * 10000000) =
      (∑ j ∈ Finset.range 191, (g j : ℝ) * (mm (Real.arctan (τ 0)) j + mm (Real.arctan (τ 1)) j)) / (4 * Real.pi * 10000000) := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e2] at B1
  have T0 : 0 ≤ ∑ j ∈ Finset.range 191, (g j : ℝ) * ((dw wTab j : ℝ) / 1000000000) := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (by norm_num))
  have K0 : 0 ≤ K := by linarith only [hT, T0]
  have pi1 := Real.pi_gt_d6
  set S := ∑ j ∈ Finset.range 191, (g j : ℝ) * (mm (Real.arctan (τ 0)) j + mm (Real.arctan (τ 1)) j)
  have B3 : S ≤ K * Real.pi := by
    have k1 : S ≤ ∑ j ∈ Finset.range 191, (g j : ℝ) * ((dw wTab j : ℝ) / 1000000000) := B2
    have k2 : K * (314159 / 100000) ≤ K * Real.pi := mul_le_mul_of_nonneg_left (by linarith only [pi1]) K0
    linarith only [k1, k2, hT]
  have B4 : S / (4 * Real.pi * 10000000) ≤ K / 40000000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

end FourBlockers
