import SignedWinners.Statement
import ThreeForced.Three
import FlatBudget.Pair

/-!
# 057l, sections 1 and 2: the estimates on the sphere

`signed`: a contact with a given relative sign costs half of the two one-sided costs, by reflection.  `signRule`: the relative signs at three winners.
`threeWinners`: inequality (3).  (`half_of_sign` and the idea of its use are as in `FourBlockers/First.lean`, 057m.)
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace SignedWinners

open TriangleRules (E)
open StarBases Polygon Mates PatternRule
open TakeOver FlatBudget
open SharedWinner hiding ht Wins
open ThreeForced (Up cross_ge coord_pos frame_flip frame_rot inner_frame exists_sign)

theorem share_unit {p a : E} (ha : ‖a‖ = 1) : share p a = ⟪p, a⟫_ℝ ^ 2 := by unfold share; rw [ha]; simp

theorem ne_zero_of_unit {v : E} (hv : ‖v‖ = 1) : v ≠ 0 := by rintro rfl; simp at hv

/-- **The reflection**: a set that is symmetric in the plane `e^⊥` contains each relative sign of `e` and `v ⟂ e` on at most half of its measure. -/
theorem half_of_sign {e v : E} (hev : ⟪e, v⟫_ℝ = 0) {A : Set E} (hA : ∀ p, refl e p ∈ A ↔ p ∈ A) (σ : ℝ) :
    2 * dir.real {p | p ∈ A ∧ 0 < σ * (⟪p, e⟫_ℝ * ⟪p, v⟫_ℝ)} ≤ dir.real A := by
  set S : Set E := {p | 0 < σ * (⟪p, e⟫_ℝ * ⟪p, v⟫_ℝ)} with hS
  have mS : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  have h1 : refl e ⁻¹' (A ∩ S) ⊆ A \ S := by
    rintro p ⟨h1, h2⟩
    refine ⟨(hA p).1 h1, fun h3 => ?_⟩
    have h2 : 0 < σ * (⟪refl e p, e⟫_ℝ * ⟪refl e p, v⟫_ℝ) := h2
    have h3 : 0 < σ * (⟪p, e⟫_ℝ * ⟪p, v⟫_ℝ) := h3
    rw [inner_refl_self, inner_refl_orth hev] at h2
    linarith
  have h2 : dir.real (refl e ⁻¹' (A ∩ S)) = dir.real (A ∩ S) := by rw [dir_real, dir_real, sh_refl]
  have h3 := measureReal_mono (μ := dir) h1 (measure_ne_top _ _)
  have h4 := measureReal_inter_add_sdiff (μ := dir) (s := A) mS (measure_ne_top _ _)
  have h5 : {p | p ∈ A ∧ 0 < σ * (⟪p, e⟫_ℝ * ⟪p, v⟫_ℝ)} = A ∩ S := rfl
  rw [h5]; linarith

theorem tie_null {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) : dir.real {p : E | ⟪p, a⟫_ℝ ^ 2 = ⟪p, b⟫_ℝ ^ 2} = 0 := by
  have : {p : E | ⟪p, a⟫_ℝ ^ 2 = ⟪p, b⟫_ℝ ^ 2} = {p | share p a = share p b} := by
    ext p; simp only [mem_ofPred_eq, share_unit ha, share_unit hb]
  rw [this, measureReal_def, dir_ac (ties_null (ne_zero_of_unit ha) (ne_zero_of_unit hb) hab)]; rfl

section contact
variable {ι : Type} [Fintype ι] {x e b c : E} {B : ι → E × E}

/-- `x` wins one of its bases and is weaker than `e`. -/
def Loses (x : E) (B : ι → E × E) (e : E) : Set E := {p | p ∈ Wins x B ∧ ⟪p, x⟫_ℝ ^ 2 < ⟪p, e⟫_ℝ ^ 2}

/-- The one-blocker bounds of 036 and 046f. -/
theorem loses_le (hx : ‖x‖ = 1) (he : ‖e‖ = 1) (xe : ⟪x, e⟫_ℝ = 0) (hB : Bases x B) :
    (Fintype.card ι = 1 → 10 ^ 7 * dir.real (Loses x B e) ≤ 155524) ∧ (Fintype.card ι = 2 → 10 ^ 7 * dir.real (Loses x B e) ≤ 234944) := by
  have A : Around (ι := ι) (κ := Unit) x B (fun _ => e) :=
    ⟨ne_zero_of_unit hx, fun k => ne_zero_of_unit (hB k).nb, fun k => ne_zero_of_unit (hB k).nc, fun k => (hB k).ab, fun k => (hB k).ac, fun k => (hB k).bc,
      fun _ => ne_zero_of_unit he, fun _ => xe⟩
  have e1 : Loses x B e ⊆ LS x B (fun _ : Unit => e) := by
    rintro p ⟨⟨k, h1, h2⟩, h3⟩
    refine ⟨⟨k, ?_, ?_⟩, (), ?_⟩
    · rw [share_unit hx, share_unit (hB k).nb]; exact h1
    · rw [share_unit hx, share_unit (hB k).nc]; exact h2
    · rw [share_unit hx, share_unit he]; exact h3
  have h := measureReal_mono (μ := dir) e1 (measure_ne_top _ _)
  constructor
  · intro hc
    have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    have := one_one A hc; linarith
  · intro hc
    have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    have := two_one A hc; linarith

omit [Fintype ι] in
/-- The loser's event does not see the sign of the loser. -/
theorem loses_refl (xe : ⟪x, e⟫_ℝ = 0) (hB : Bases x B) (p : E) : refl x p ∈ Loses x B e ↔ p ∈ Loses x B e := by
  have e2 : ∀ k, ⟪refl x p, (B k).1⟫_ℝ = ⟪p, (B k).1⟫_ℝ ∧ ⟪refl x p, (B k).2⟫_ℝ = ⟪p, (B k).2⟫_ℝ := fun k =>
    ⟨inner_refl_orth (hB k).ab p, inner_refl_orth (hB k).ac p⟩
  simp only [Loses, Wins, mem_ofPred_eq, inner_refl_self, inner_refl_orth xe, fun k => (e2 k).1, fun k => (e2 k).2, neg_sq]

/-- **Section 1**, for either relative sign. -/
theorem signed (h : Frame e b c) (hx : ‖x‖ = 1) (hB : Bases x B) (xe : ⟪x, e⟫_ℝ = 0) (σ : ℝ) {C : ℝ} (hC : 10 ^ 7 * dir.real (Loses x B e) ≤ C) :
    10 ^ 7 * dir.real {p | p ∈ Wins x B ∧ p ∈ Wins e (fun _ : Unit => (b, c)) ∧ 0 < σ * (⟪p, x⟫_ℝ * ⟪p, e⟫_ℝ)} ≤ (C + 155524) / 2 := by
  have ex : ⟪e, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact xe
  have hE : Bases e (fun _ : Unit => (b, c)) := fun _ => h
  have l2 := (loses_le h.na hx ex hE).1 rfl
  have r1 := half_of_sign xe (loses_refl xe hB) σ
  have r2 := half_of_sign ex (loses_refl ex hE) σ
  have hs : {p | p ∈ Wins x B ∧ p ∈ Wins e (fun _ : Unit => (b, c)) ∧ 0 < σ * (⟪p, x⟫_ℝ * ⟪p, e⟫_ℝ)} ⊆
      ({p | p ∈ Loses x B e ∧ 0 < σ * (⟪p, x⟫_ℝ * ⟪p, e⟫_ℝ)} ∪ {p | p ∈ Loses e (fun _ : Unit => (b, c)) x ∧ 0 < σ * (⟪p, e⟫_ℝ * ⟪p, x⟫_ℝ)}) ∪
        {p | ⟪p, x⟫_ℝ ^ 2 = ⟪p, e⟫_ℝ ^ 2} := by
    rintro p ⟨w1, w2, w3⟩
    rcases lt_trichotomy (⟪p, x⟫_ℝ ^ 2) (⟪p, e⟫_ℝ ^ 2) with g | g | g
    · exact Or.inl (Or.inl ⟨⟨w1, g⟩, w3⟩)
    · exact Or.inr g
    · exact Or.inl (Or.inr ⟨⟨w2, g⟩, by rwa [mul_comm ⟪p, e⟫_ℝ]⟩)
  have m1 := (measureReal_mono (μ := dir) hs (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have m2 := measureReal_union_le (μ := dir) {p | p ∈ Loses x B e ∧ 0 < σ * (⟪p, x⟫_ℝ * ⟪p, e⟫_ℝ)}
    {p | p ∈ Loses e (fun _ : Unit => (b, c)) x ∧ 0 < σ * (⟪p, e⟫_ℝ * ⟪p, x⟫_ℝ)}
  rw [tie_null hx h.na xe] at m1
  linarith

end contact

/-- **(1) and (2) of 057l.** -/
theorem signedContact : SignedContact := by
  intro ι _ x e b c B h hx hB xe
  have k := loses_le hx h.na xe hB
  have s := fun C hC => signed h hx hB xe 1 (C := C) hC
  simp only [one_mul] at s
  exact ⟨fun h1 => (s _ (k.1 h1)).trans (by norm_num), fun h2 => (s _ (k.2 h2)).trans (by norm_num)⟩

/-! ### The sign rule -/

/-- All signs normalised: every coordinate of `p` is positive. -/
theorem all_pos {e₁ e₂ e₃ y₁ y₂ y₃ p : E} (h : Frame e₁ e₂ e₃) (n₁ : ‖y₁‖ = 1) (n₂ : ‖y₂‖ = 1) (n₃ : ‖y₃‖ = 1)
    (z₁ : ⟪y₁, e₁⟫_ℝ = 0) (z₂ : ⟪y₂, e₂⟫_ℝ = 0) (z₃ : ⟪y₃, e₃⟫_ℝ = 0)
    (p12 : 0 < ⟪y₁, e₂⟫_ℝ) (p13 : 0 < ⟪y₁, e₃⟫_ℝ) (p21 : 0 < ⟪y₂, e₁⟫_ℝ) (p23 : 0 < ⟪y₂, e₃⟫_ℝ) (p31 : 0 < ⟪y₃, e₁⟫_ℝ) (p32 : 0 < ⟪y₃, e₂⟫_ℝ)
    (g12 : 1 / 3 < ⟪y₁, y₂⟫_ℝ) (g13 : 1 / 3 < ⟪y₁, y₃⟫_ℝ) (g23 : 1 / 3 < ⟪y₂, y₃⟫_ℝ) (u₁ : Up y₁ p) (u₂ : Up y₂ p) (u₃ : Up y₃ p) :
    0 < ⟪p, e₁⟫_ℝ ∧ 0 < ⟪p, e₂⟫_ℝ ∧ 0 < ⟪p, e₃⟫_ℝ :=
  ⟨coord_pos h n₂ n₃ z₂ z₃ p21 p23 p31 p32 g23 u₂ u₃,
    coord_pos (frame_rot h) n₃ n₁ z₃ z₁ p32 p31 p12 p13 (by rwa [real_inner_comm]) u₃ u₁,
    coord_pos (frame_rot (frame_rot h)) n₁ n₂ z₁ z₂ p13 p12 p23 p21 g12 u₁ u₂⟩

/-- **The sign rule.** -/
theorem signRule : SignRule := by
  intro e x h n o g
  by_cases hne : ∃ p : E, p ≠ 0 ∧ ∀ i, ‖p‖ ^ 2 ≤ 3 * ⟪p, x i⟫_ℝ ^ 2
  swap
  · exact ⟨fun _ => 1, fun _ => Or.inl rfl, fun p h0 hp => absurd ⟨p, h0, hp⟩ hne⟩
  obtain ⟨p₀, h₀, t₀⟩ := hne
  have nz : ∀ {p : E}, p ≠ 0 → ∀ i, ‖p‖ ^ 2 ≤ 3 * ⟪p, x i⟫_ℝ ^ 2 → ⟪p, x i⟫_ℝ ≠ 0 := fun {p} h0 i hp h => by
    rw [h] at hp
    have := norm_pos_iff.2 h0
    nlinarith
  choose s s2 sp using fun i => exists_sign (nz h₀ i (t₀ i))
  -- the winners, turned to `p₀`
  set y : Fin 3 → E := fun i => s i • x i with hy
  have ny : ∀ i, ‖y i‖ = 1 := fun i => by
    show ‖s i • x i‖ = 1
    rw [norm_smul, n i, mul_one, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, s2 i, Real.sqrt_one]
  have oy : ∀ i, ⟪y i, e i⟫_ℝ = 0 := fun i => by show ⟪s i • x i, e i⟫_ℝ = 0; rw [real_inner_smul_left, o i, mul_zero]
  have iy : ∀ (p : E) i, ⟪p, y i⟫_ℝ = s i * ⟪p, x i⟫_ℝ := fun p i => by show ⟪p, s i • x i⟫_ℝ = _; rw [real_inner_smul_right]
  have up : ∀ {p : E} i, ‖p‖ ^ 2 ≤ 3 * ⟪p, x i⟫_ℝ ^ 2 → 0 < ⟪p, y i⟫_ℝ → Up (y i) p := fun {p} i hp h0 =>
    ⟨h0, by rw [iy, mul_pow, s2 i, one_mul]; exact hp⟩
  have u₀ : ∀ i, Up (y i) p₀ := fun i => up i (t₀ i) (by rw [iy]; exact sp i)
  have big : ∀ i j, i ≠ j → 1 / 3 < ⟪y i, y j⟫_ℝ := fun i j hij => by
    have h1 := cross_ge (ny i) (ny j) (u₀ i) (u₀ j)
    have ab : ∀ i, |s i| = 1 := fun i => by rw [← Real.sqrt_sq_eq_abs, s2 i, Real.sqrt_one]
    have h2 : 1 / 3 < |⟪y i, y j⟫_ℝ| := by
      show 1 / 3 < |⟪s i • x i, s j • x j⟫_ℝ|
      rw [real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul, ab, ab, one_mul, one_mul]; exact g i j hij
    rcases lt_abs.1 h2 with h3 | h3
    · exact h3
    · linarith
  -- the axes: each pair of winners has one common coordinate
  have axis : ∀ {u v e : E}, 1 / 3 < ⟪u, e⟫_ℝ * ⟪v, e⟫_ℝ → ∃ k : ℝ, k ^ 2 = 1 ∧ 0 < ⟪u, k • e⟫_ℝ ∧ 0 < ⟪v, k • e⟫_ℝ := by
    intro u v e huv
    have h0 : ⟪u, e⟫_ℝ ≠ 0 := fun h => by rw [h] at huv; norm_num at huv
    obtain ⟨k, hk, hk0⟩ := exists_sign h0
    refine ⟨k, hk, by rwa [real_inner_smul_right], ?_⟩
    rw [real_inner_smul_right]
    have h1 : 0 < (k * ⟪u, e⟫_ℝ) * (k * ⟪v, e⟫_ℝ) := by
      rw [show k * ⟪u, e⟫_ℝ * (k * ⟪v, e⟫_ℝ) = k ^ 2 * (⟪u, e⟫_ℝ * ⟪v, e⟫_ℝ) by ring, hk]; linarith
    exact (mul_pos_iff_of_pos_left hk0).1 h1
  obtain ⟨k₂, r₂, a₁, a₂⟩ := axis (u := y 0) (v := y 1) (e := e 2) (by
    have := inner_frame h (y 0) (y 1); rw [oy 0, oy 1] at this; linarith [big 0 1 (by decide)])
  obtain ⟨k₁, r₁, a₃, a₄⟩ := axis (u := y 0) (v := y 2) (e := e 1) (by
    have := inner_frame h (y 0) (y 2); rw [oy 0, oy 2] at this; linarith [big 0 2 (by decide)])
  obtain ⟨k₀, r₀, a₅, a₆⟩ := axis (u := y 1) (v := y 2) (e := e 0) (by
    have := inner_frame h (y 1) (y 2); rw [oy 1, oy 2] at this; linarith [big 1 2 (by decide)])
  let k : Fin 3 → ℝ := ![k₀, k₁, k₂]
  have k2 : ∀ i, k i ^ 2 = 1 := fun i => by fin_cases i <;> assumption
  -- on the side of `p₀`
  have side : ∀ q : E, (∀ i, Up (y i) q) → ∀ i, 0 < k i * ⟪q, e i⟫_ℝ := by
    intro q hq
    obtain ⟨c0, c1, c2⟩ := all_pos (frame_flip h r₀ r₁ r₂) (ny 0) (ny 1) (ny 2) (by rw [real_inner_smul_right, oy 0, mul_zero])
      (by rw [real_inner_smul_right, oy 1, mul_zero]) (by rw [real_inner_smul_right, oy 2, mul_zero]) a₃ a₁ a₅ a₂ a₆ a₄
      (big 0 1 (by decide)) (big 0 2 (by decide)) (big 1 2 (by decide)) (hq 0) (hq 1) (hq 2)
    rw [real_inner_smul_right] at c0 c1 c2
    intro i; fin_cases i <;> assumption
  -- two winners on different sides
  have mix : ∀ {i j : Fin 3} {q : E}, Up (y i) q → Up (y j) (-q) → False := by
    intro i j q uq vq
    have h1 : Up (-(y j)) q := by have := Up.neg_iff (y := y j) (p := -q) |>.2 vq; rwa [neg_neg] at this
    by_cases hij : i = j
    · subst hij; have := h1.pos; rw [inner_neg_right] at this; linarith [uq.pos]
    · have := cross_ge (ny i) (by rw [norm_neg]; exact ny j) uq h1
      rw [inner_neg_right] at this; linarith [big i j hij]
  refine ⟨fun i => s i * k i, fun i => sq_eq_one_iff.1 (by rw [mul_pow, s2 i, k2 i, one_mul]), fun p h0 hp i => ?_⟩
  have two : ∀ i, Up (y i) p ∨ Up (y i) (-p) := fun i => by
    have hz : ⟪p, y i⟫_ℝ ≠ 0 := by
      rw [iy]; exact mul_ne_zero (fun h => by have := s2 i; rw [h] at this; norm_num at this) (nz h0 i (hp i))
    rcases hz.lt_or_gt with h1 | h1
    · exact Or.inr (up i (by rw [norm_neg, inner_neg_left, neg_sq]; exact hp i) (by rw [inner_neg_left]; linarith))
    · exact Or.inl (up i (hp i) h1)
  have e1 : ∀ q : E, s i * k i * (⟪q, x i⟫_ℝ * ⟪q, e i⟫_ℝ) = ⟪q, y i⟫_ℝ * (k i * ⟪q, e i⟫_ℝ) := fun q => by rw [iy]; ring
  rcases two 0 with u | u
  · have all : ∀ j, Up (y j) p := fun j => (two j).resolve_right fun w => mix u w
    show 0 < s i * k i * (⟪p, x i⟫_ℝ * ⟪p, e i⟫_ℝ)
    rw [e1]; exact mul_pos (all i).pos (side p all i)
  · have all : ∀ j, Up (y j) (-p) := fun j => (two j).resolve_left fun w => mix w u
    have := mul_pos (all i).pos (side (-p) all i)
    rw [← e1, inner_neg_left, inner_neg_left] at this
    show 0 < s i * k i * (⟪p, x i⟫_ℝ * ⟪p, e i⟫_ℝ)
    linarith

/-! ### Three winners -/

/-- A winner has a projection of at least `1/√3`. -/
theorem wins_third {ι : Type} {x : E} {B : ι → E × E} (hB : Bases x B) {p : E} (hp : p ∈ Wins x B) : p ≠ 0 ∧ ‖p‖ ^ 2 ≤ 3 * ⟪p, x⟫_ℝ ^ 2 := by
  obtain ⟨k, h1, h2⟩ := hp
  refine ⟨?_, by rw [(hB k).norm_sq p]; linarith⟩
  rintro rfl; simp at h1

/-- **(3) of 057l.** -/
theorem threeWinners : ThreeWinners := by
  intro e x ι _ B h n o g hB hc
  obtain ⟨σ, -, hσ⟩ := signRule e x h n o g
  -- the mates of `e i`
  let m : Fin 3 → E × E := ![(e 1, e 2), (e 2, e 0), (e 0, e 1)]
  have fr : ∀ i, Frame (e i) (m i).1 (m i).2 := fun i => by
    fin_cases i
    exacts [h, frame_rot h, frame_rot (frame_rot h)]
  let J : Fin 3 → Set E := fun i => {p | p ∈ Wins (x i) (B i) ∧ p ∈ Wins (e i) (fun _ : Unit => ((m i).1, (m i).2)) ∧ 0 < σ i * (⟪p, x i⟫_ℝ * ⟪p, e i⟫_ℝ)}
  let T : Fin 3 → Fin 3 → Set E := fun i j => {p | ⟪p, e i⟫_ℝ ^ 2 = ⟪p, e j⟫_ℝ ^ 2}
  have t0 : ∀ i j, i ≠ j → dir.real (T i j) = 0 := by
    have k : ∀ i, ‖e i‖ = 1 := fun i => (fr i).na
    intro i j hij
    refine tie_null (k i) (k j) ?_
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, h.ab, h.ac, by rw [real_inner_comm]; exact h.ab, absurd rfl hij, h.bc, by rw [real_inner_comm]; exact h.ac,
      by rw [real_inner_comm]; exact h.bc, absurd rfl hij]
  have cover : {p | ∀ i, p ∈ Wins (x i) (B i)} ⊆ (J 0 ∪ J 1 ∪ J 2) ∪ (T 0 1 ∪ T 0 2 ∪ T 1 2) := by
    intro p hp
    have q := fun i => wins_third (hB i) (hp i)
    have s := hσ p (q 0).1 fun i => (q i).2
    rcases lt_trichotomy (⟪p, e 0⟫_ℝ ^ 2) (⟪p, e 1⟫_ℝ ^ 2) with h1 | h1 | h1
    · rcases lt_trichotomy (⟪p, e 1⟫_ℝ ^ 2) (⟪p, e 2⟫_ℝ ^ 2) with h2 | h2 | h2
      · exact Or.inl (Or.inr ⟨hp 2, ⟨(), h1.trans h2, h2⟩, s 2⟩)
      · exact Or.inr (Or.inr h2)
      · exact Or.inl (Or.inl (Or.inr ⟨hp 1, ⟨(), h2, h1⟩, s 1⟩))
    · exact Or.inr (Or.inl (Or.inl h1))
    · rcases lt_trichotomy (⟪p, e 0⟫_ℝ ^ 2) (⟪p, e 2⟫_ℝ ^ 2) with h2 | h2 | h2
      · exact Or.inl (Or.inr ⟨hp 2, ⟨(), h2, h1.trans h2⟩, s 2⟩)
      · exact Or.inr (Or.inl (Or.inr h2))
      · exact Or.inl (Or.inl (Or.inl ⟨hp 0, ⟨(), h1, h2⟩, s 0⟩))
  have b : ∀ i, 10 ^ 7 * dir.real (J i) ≤ 155524 + 39710 * (if Fintype.card (ι i) = 2 then 1 else 0) := by
    intro i
    have k := loses_le (n i) (fr i).na (o i) (hB i)
    rcases hc i with h1 | h2
    · refine (signed (fr i) (n i) (hB i) (o i) (σ i) (k.1 h1)).trans ?_
      rw [h1]; norm_num
    · refine (signed (fr i) (n i) (hB i) (o i) (σ i) (k.2 h2)).trans ?_
      rw [h2]; norm_num
  have m1 := (measureReal_mono (μ := dir) cover (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have m2 := measureReal_union_le (μ := dir) (J 0 ∪ J 1) (J 2)
  have m3 := measureReal_union_le (μ := dir) (J 0) (J 1)
  have m4 := measureReal_union_le (μ := dir) (T 0 1 ∪ T 0 2) (T 1 2)
  have m5 := measureReal_union_le (μ := dir) (T 0 1) (T 0 2)
  rw [t0 0 1 (by decide), t0 0 2 (by decide)] at m5
  rw [t0 1 2 (by decide)] at m4
  have b0 := b 0
  have b1 := b 1
  have b2 := b 2
  rw [Finset.card_filter]; push_cast
  rw [Fin.sum_univ_three]
  linarith

end SignedWinners
