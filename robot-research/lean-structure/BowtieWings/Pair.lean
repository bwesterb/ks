import BowtieWings.Nums
import BowtieWings.Select
import SharedWinner.Main

/-!
# The joint bound for a shared ray and its four private rays

`angle_exists`: two bases with a common ray differ by a turn by an angle `0 ≤ s ≤ π/4`, up to the names.
`wing`: a private ray, from the bound for a quarter.  `jointBound`.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace BowtieWings

open Classical TriangleRules
open NoFourfold (Extra Shared through leaves e mem_through mem_leaves mem_union_iff shared_iff)
open TakeOver (share)
open StarBases Polygon Mates PatternRule
open SharedWinner (azimuth azimuth_two)

/-! ### Both quarters -/

/-- A quarter bound that saves `w` for the angle `s`. -/
def Saves (s w : ℝ) : Prop :=
  ∀ {a z d : E}, Frame a z d → ∀ {ε : ℝ}, ε = 1 ∨ ε = -1 → ∀ {J : Finset ℝ},
    (∀ θ ∈ J, 0 < θ ∧ θ < Real.pi / 2) →
    sh {p | p ∈ Stay s ε a z d J ∧ 0 < ⟪p, z⟫_ℝ * ⟪p, d⟫_ℝ} ≤ pA + ((J.card : ℝ) - 1) * pB - w

/-- In a quarter only the lines of this quarter beat a winner. -/
lemma stay_quarter {s ε : ℝ} {a z d p : E} {J : Finset ℝ} (hJ : ∀ θ ∈ J, 0 ≤ θ ∧ θ ≤ Real.pi)
    (hp : p ∈ Stay s ε a z d J) (q : 0 < ⟪p, z⟫_ℝ * ⟪p, d⟫_ℝ) :
    p ∈ Stay s ε a z d (J.filter fun θ => 0 < θ ∧ θ < Real.pi / 2) := by
  have hπ := Real.pi_pos
  obtain ⟨⟨w1, w2⟩, ⟨θ, hθ, hb⟩, hu⟩ := hp
  refine ⟨⟨w1, w2⟩, ⟨θ, Finset.mem_filter.2 ⟨hθ, ?_⟩, hb⟩, hu⟩
  have a0 : ⟪p, at' z d 0⟫_ℝ = ⟪p, z⟫_ℝ := by rw [inner_at]; simp
  have a1 : ⟪p, at' z d (Real.pi / 2)⟫_ℝ = ⟪p, d⟫_ℝ := by rw [inner_at]; simp
  have bt : p ∈ Between z d 0 (Real.pi / 2) := by
    rw [mem_Between]; simp only [side]; simpa [mul_comm] using q
  constructor
  · refine lt_of_le_of_ne (hJ θ hθ).1 fun h => ?_
    rw [← h, a0] at hb; exact lt_asymm hb w1
  · by_contra hc
    exact lt_asymm hb (far_line (by linarith) (by linarith) (not_lt.1 hc) (by linarith [(hJ θ hθ).2]) bt
      (by rw [a0]; exact w1) (by rw [a1]; exact w2))

/-- **A private ray**, all four quarters. -/
theorem stay_le {s w : ℝ} (hW : Saves s w) {a z d : E} (h : Frame a z d) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {J : Finset ℝ} (hJ : ∀ θ ∈ J, 0 ≤ θ ∧ θ ≤ Real.pi) :
    sh (Stay s ε a z d J) ≤ 2 * pA + ((J.card : ℝ) - 2) * pB - 2 * w := by
  have hπ := Real.pi_pos
  have h' : Frame a z (-d) := ⟨h.na, h.nb, by rw [norm_neg]; exact h.nc, h.ab, by rw [inner_neg_right, h.ac, neg_zero],
    by rw [inner_neg_right, h.bc, neg_zero]⟩
  set J1 := J.filter fun θ => 0 < θ ∧ θ < Real.pi / 2 with hJ1
  set J' := J.image fun θ => Real.pi - θ with hJ'
  set J2 := J'.filter fun θ => 0 < θ ∧ θ < Real.pi / 2 with hJ2
  have hm : ∀ θ ∈ J', 0 ≤ θ ∧ θ ≤ Real.pi := by
    intro θ hθ
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hθ
    constructor <;> linarith [(hJ t ht).1, (hJ t ht).2]
  have turn : ∀ (p : E) (θ : ℝ), ⟪p, at' z (-d) (Real.pi - θ)⟫_ℝ ^ 2 = ⟪p, at' z d θ⟫_ℝ ^ 2 := by
    intro p θ; rw [inner_at, inner_at, Real.cos_pi_sub, Real.sin_pi_sub, inner_neg_right]; ring
  have flip : ∀ p, p ∈ Stay s ε a z d J → p ∈ Stay s (-ε) a z (-d) J' := by
    rintro p ⟨⟨w1, w2⟩, ⟨θ, hθ, hb⟩, hu⟩
    refine ⟨⟨w1, by rw [inner_neg_right, neg_sq]; exact w2⟩,
      ⟨Real.pi - θ, Finset.mem_image_of_mem _ hθ, by rw [turn]; exact hb⟩, fun hh => hu ?_⟩
    unfold Up at hh ⊢
    rw [inner_neg_right] at hh
    rw [show Real.cos s * ⟪p, a⟫_ℝ - ε * Real.sin s * ⟪p, d⟫_ℝ =
      Real.cos s * ⟪p, a⟫_ℝ - -ε * Real.sin s * -⟪p, d⟫_ℝ by ring,
      show Real.sin s * ⟪p, a⟫_ℝ + ε * Real.cos s * ⟪p, d⟫_ℝ =
      Real.sin s * ⟪p, a⟫_ℝ + -ε * Real.cos s * -⟪p, d⟫_ℝ by ring]
    exact hh
  have b1 := hW h hε (J := J1) fun θ hθ => (Finset.mem_filter.1 hθ).2
  have b2 := hW h' (show -ε = 1 ∨ -ε = -1 by rcases hε with rfl | rfl <;> norm_num) (J := J2)
    fun θ hθ => (Finset.mem_filter.1 hθ).2
  have cov : Stay s ε a z d J ⊆ {p | p ∈ Stay s ε a z d J1 ∧ 0 < ⟪p, z⟫_ℝ * ⟪p, d⟫_ℝ} ∪
      {p | p ∈ Stay s (-ε) a z (-d) J2 ∧ 0 < ⟪p, z⟫_ℝ * ⟪p, -d⟫_ℝ} ∪ ({p | ⟪p, z⟫_ℝ = 0} ∪ {p | ⟪p, d⟫_ℝ = 0}) := by
    intro p hp
    rcases lt_trichotomy (⟪p, z⟫_ℝ * ⟪p, d⟫_ℝ) 0 with q | q | q
    · have q : 0 < ⟪p, z⟫_ℝ * ⟪p, -d⟫_ℝ := by rw [inner_neg_right]; linarith
      exact Or.inl (Or.inr ⟨stay_quarter hm (flip p hp) q, q⟩)
    · exact Or.inr (mul_eq_zero.1 q)
    · exact Or.inl (Or.inl ⟨stay_quarter hJ hp q, q⟩)
  have c1 := (sh_mono cov).trans (sh_union_le _ _)
  have c2 := sh_union_le {p | p ∈ Stay s ε a z d J1 ∧ 0 < ⟪p, z⟫_ℝ * ⟪p, d⟫_ℝ}
      {p | p ∈ Stay s (-ε) a z (-d) J2 ∧ 0 < ⟪p, z⟫_ℝ * ⟪p, -d⟫_ℝ}
  have c3 := sh_union_le {p : E | ⟪p, z⟫_ℝ = 0} {p | ⟪p, d⟫_ℝ = 0}
  rw [sh_plane (ne_zero_of_one h.nb), sh_plane (ne_zero_of_one h.nc)] at c3
  have cc : J1.card + J2.card ≤ J.card := by
    have e : J2.card ≤ (J.filter fun θ => ¬(0 < θ ∧ θ < Real.pi / 2)).card := by
      refine (Finset.card_le_card fun θ hθ => ?_).trans (Finset.card_image_le (f := fun θ => Real.pi - θ))
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hθ
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h1
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨ht, fun hh => by linarith [hh.2]⟩)
    have : J1.card + (J.filter fun θ => ¬(0 < θ ∧ θ < Real.pi / 2)).card = J.card :=
      Finset.card_filter_add_card_filter_not _
    omega
  have cc' : (J1.card : ℝ) + J2.card ≤ J.card := by exact_mod_cast cc
  have : ((J1.card : ℝ) + J2.card) * pB ≤ J.card * pB :=
    mul_le_mul_of_nonneg_right cc' (by unfold pB; norm_num)
  linarith

/-! ### The angle between two bases with a common ray -/

/-- The squares of the coordinates along `b, b'` are those of `a, a'` turned by `s`. -/
def Turned (s ε : ℝ) (a a' : E) (q q' : E → ℝ) : Prop :=
  ∀ p, q p = (Real.cos s * ⟪p, a⟫_ℝ - ε * Real.sin s * ⟪p, a'⟫_ℝ) ^ 2 ∧
    q' p = (Real.sin s * ⟪p, a⟫_ℝ + ε * Real.cos s * ⟪p, a'⟫_ℝ) ^ 2

lemma angle_exists {a a' : E} {q q' : E → ℝ} {φ : ℝ} (h1 : ∀ p, q p = ⟪p, at' a a' φ⟫_ℝ ^ 2)
    (h2 : ∀ p, q' p = ⟪p, at' a a' (φ + Real.pi / 2)⟫_ℝ ^ 2) :
    ∃ s ε : ℝ, 0 ≤ s ∧ s ≤ Real.pi / 4 ∧ (ε = 1 ∨ ε = -1) ∧ (Turned s ε a a' q q' ∨ Turned s ε a a' q' q) := by
  have hπ := Real.pi_pos
  -- squares have period `π`
  have per : ∀ (n : ℤ) (t : ℝ) (p : E), ⟪p, at' a a' (t + n * Real.pi)⟫_ℝ ^ 2 = ⟪p, at' a a' t⟫_ℝ ^ 2 := by
    intro n t p
    rw [inner_at, inner_at, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi,
      show (-1:ℝ) ^ n * Real.cos t * ⟪p, a⟫_ℝ + (-1) ^ n * Real.sin t * ⟪p, a'⟫_ℝ =
        (-1) ^ n * (Real.cos t * ⟪p, a⟫_ℝ + Real.sin t * ⟪p, a'⟫_ℝ) by ring, mul_pow]
    have : ((-1:ℝ) ^ n) ^ 2 = 1 := by
      rcases Int.even_or_odd n with h | h
      · rw [h.neg_one_zpow]; norm_num
      · rw [h.neg_one_zpow]; norm_num
    rw [this, one_mul]
  set n := round (φ / (Real.pi / 2)) with hn
  have hr := abs_sub_round (φ / (Real.pi / 2))
  rw [← hn, abs_le] at hr
  set r := φ - n * (Real.pi / 2) with hrd
  have e : φ = φ / (Real.pi / 2) * (Real.pi / 2) := by field_simp
  have r0 : -(Real.pi / 4) ≤ r := by rw [hrd]; nlinarith [hr.1]
  have r1 : r ≤ Real.pi / 4 := by rw [hrd]; nlinarith [hr.2]
  -- the turn by `r`
  have small : ∃ s ε : ℝ, 0 ≤ s ∧ s ≤ Real.pi / 4 ∧ (ε = 1 ∨ ε = -1) ∧
      Turned s ε a a' (fun p => ⟪p, at' a a' r⟫_ℝ ^ 2) (fun p => ⟪p, at' a a' (r + Real.pi / 2)⟫_ℝ ^ 2) := by
    rcases le_total 0 r with h | h
    · refine ⟨r, -1, h, r1, Or.inr rfl, fun p => ⟨?_, ?_⟩⟩
      · beta_reduce; rw [inner_at]; ring
      · beta_reduce; rw [inner_at, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; ring
    · refine ⟨-r, 1, by linarith, by linarith, Or.inl rfl, fun p => ⟨?_, ?_⟩⟩
      · beta_reduce; rw [inner_at, Real.cos_neg, Real.sin_neg]; ring
      · beta_reduce; rw [inner_at, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_neg, Real.sin_neg]; ring
  obtain ⟨s, ε, s0, s1, hε, ht⟩ := small
  refine ⟨s, ε, s0, s1, hε, ?_⟩
  rcases Int.even_or_odd' n with ⟨m, hm | hm⟩
  · left
    have k : φ = r + m * Real.pi := by rw [hrd, hm]; push_cast; ring
    intro p
    rw [h1, h2, k, per, show r + m * Real.pi + Real.pi / 2 = (r + Real.pi / 2) + m * Real.pi by ring, per]
    exact ht p
  · right
    have k : φ = r + Real.pi / 2 + m * Real.pi := by rw [hrd, hm]; push_cast; ring
    intro p
    rw [h1, h2, k, per, show r + Real.pi / 2 + m * Real.pi + Real.pi / 2 = r + (m + 1 : ℤ) * Real.pi by
      push_cast; ring, per]
    exact ht p

/-! ### The rays -/

section Rays
variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)}

/-- The covered extra neighbours. -/
noncomputable def nb (x : V → E) (T : Finset (Finset V)) (v : V) : Finset V :=
  (T.biUnion id).filter (Extra (orthGraph x) T v)

omit [Fintype V] in
lemma card_nb (v : V) : (nb x T v).card = deg x T v := by
  unfold nb deg e; rw [Finset.sum_singleton, Finset.card_filter]

omit [Fintype V] in
/-- An azimuth in `[0, π)`. -/
lemma azimuth_mem {a b c : E} (h : Frame a b c) {w : E} (h0 : w ≠ 0) (hw : ⟪a, w⟫_ℝ = 0) :
    ∃ θ : ℝ, (0 ≤ θ ∧ θ ≤ Real.pi) ∧ ∀ p, share p w = ⟪p, at' b c θ⟫_ℝ ^ 2 := by
  have hπ := Real.pi_pos
  obtain ⟨φ, hφ⟩ := azimuth h h0 hw
  obtain ⟨n, ⟨h1, h2⟩, -⟩ := existsUnique_sub_zsmul_mem_Ico hπ φ 0
  rw [zsmul_eq_mul] at h1 h2
  refine ⟨φ - n * Real.pi, ⟨h1, by linarith⟩, fun p => ?_⟩
  rw [hφ, inner_at, inner_at, Real.cos_sub_int_mul_pi, Real.sin_sub_int_mul_pi,
    show (-1:ℝ) ^ n * Real.cos φ * ⟪p, b⟫_ℝ + (-1) ^ n * Real.sin φ * ⟪p, c⟫_ℝ =
      (-1) ^ n * (Real.cos φ * ⟪p, b⟫_ℝ + Real.sin φ * ⟪p, c⟫_ℝ) by ring, mul_pow]
  have : ((-1:ℝ) ^ n) ^ 2 = 1 := by
    rcases Int.even_or_odd n with h | h
    · rw [h.neg_one_zpow]; norm_num
    · rw [h.neg_one_zpow]; norm_num
  rw [this, one_mul]

omit [Fintype V] in
/-- **A private ray `v` with mates `c`, `v'`**; `A, Z, D` unit vectors on their lines; `c` the shared ray of its
base, which wins the other base `t` where `Up` holds. -/
theorem wing (hx : TakeOver.Position (orthGraph x) x) {v c v' : V} {s t : Finset V} (hs : s ∈ T)
    (es : s = {v, c, v'}) (vc : c ≠ v) (vv : v' ≠ v) (hv : ¬Shared T v) (ht : t ∈ T) {A Z D : E} (h : Frame A Z D)
    (hA : ∀ p, share p (x v) = ⟪p, A⟫_ℝ ^ 2) (hZ : ∀ p, share p (x c) = ⟪p, Z⟫_ℝ ^ 2)
    (hD : ∀ p, share p (x v') = ⟪p, D⟫_ℝ ^ 2) {σ ε w : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hU : ∀ p, Up σ ε A Z D p → WinsIn x p t c) (hW : Saves σ w) :
    dir.real (Kept x T v) ≤ priv (deg x T v) - 2 * w := by
  have az : ∀ u : V, ∃ θ : ℝ, u ∈ nb x T v → (0 ≤ θ ∧ θ ≤ Real.pi) ∧ ∀ p, share p (x u) = ⟪p, at' Z D θ⟫_ℝ ^ 2 := by
    intro u
    by_cases hu : u ∈ nb x T v
    · have hvu := (Finset.mem_filter.1 hu).2.1
      have o : ⟪A, x u⟫_ℝ = 0 := by
        have h1 := hA (x u)
        rw [share, real_inner_comm, hx.orth _ _ hvu] at h1
        have : ⟪x u, A⟫_ℝ ^ 2 = 0 := by rw [← h1]; simp
        rw [real_inner_comm]; exact pow_eq_zero_iff two_ne_zero |>.1 this
      obtain ⟨θ, h1, h2⟩ := azimuth_mem h (hx.ne_zero u) o
      exact ⟨θ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose θ hθ using az
  set J := (nb x T v).image θ with hJd
  have hJ : ∀ t ∈ J, 0 ≤ t ∧ t ≤ Real.pi := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ht
    exact (hθ u hu).1
  have sub : Kept x T v ⊆ Stay σ ε A Z D J := by
    rintro p ⟨⟨r, hr, hw, hc⟩, u, hu, hvu, hlt⟩
    obtain rfl : r = s := NoFourfold.not_shared hv hr hs hw.1 (by rw [es]; simp)
    have cr : c ∈ r := by rw [es]; simp
    have vr : v' ∈ r := by rw [es]; simp
    have hun : u ∈ nb x T v := Finset.mem_filter.2 ⟨hu, hvu⟩
    refine ⟨⟨?_, ?_⟩, ⟨θ u, Finset.mem_image_of_mem _ hun, ?_⟩, fun hup => hc c cr vc t ht (hU p hup)⟩
    · rw [← hZ, ← hA]; exact hw.2 c cr vc
    · rw [← hD, ← hA]; exact hw.2 v' vr vv
    · rw [← (hθ u hun).2, ← hA]; exact hlt
  rw [dir_real]
  refine (sh_mono sub).trans ((stay_le hW h hε hJ).trans ?_)
  have c1 : (J.card : ℝ) ≤ deg x T v := by
    rw [← card_nb]; exact_mod_cast Finset.card_image_le
  have := mul_le_mul_of_nonneg_right c1 (show 0 ≤ pB by unfold pB; norm_num)
  unfold priv pA pB at *
  linarith

end Rays

/-! ### The joint bound -/

/-- **By the angle**: the centre saves `c`, each quarter of a private ray `w`, and `c + 8 w ≥ 0.00065`. -/
lemma split {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ Real.pi / 4) : ∃ k w : ℝ, 0.00065 ≤ k + 8 * w ∧ Saves s w ∧
    ∀ {a b c : E} {κ : Type} [Fintype κ] {φ : ℝ} {Φ : Fin 2 → ℝ} {Θ : κ → ℝ}, Frame a b c →
      (∀ η z, (∃ i, z ∈ SharedWinner.Won η (Φ i)) → z ∈ SharedWinner.Two η φ s) → Fintype.card κ ≤ 2 →
      dir.real (SharedWinner.Loss a b c Φ Θ) ≤ 0.0469875 - k := by
  rcases le_total s (2 * Real.arctan (26 / 125)) with h0 | h0
  · exact ⟨0.00065, 0, by norm_num, fun h _ _ _ hJ => wing_none h hJ, fun h hΦ hκ => near h s0 s1 hΦ hκ h0⟩
  rcases le_total s (2 * Real.arctan (301 / 1000)) with h1 | h1
  · exact ⟨0, 0.000082, by norm_num, fun h _ hε _ hJ => wing_0 h hε h0 h1 hJ,
      fun h _ hκ => (plain h hκ).trans (by norm_num)⟩
  rcases le_total s (2 * Real.arctan (63 / 200)) with h2 | h2
  · exact ⟨0.000183, 0.0000585, by norm_num, fun h _ hε _ hJ => wing_1 h hε h1 h2 hJ,
      fun h hΦ hκ => far_1 h s0 s1 hΦ hκ h1⟩
  rcases le_total s (2 * Real.arctan (331 / 1000)) with h3 | h3
  · exact ⟨0.000375, 0.0000345, by norm_num, fun h _ hε _ hJ => wing_2 h hε h2 h3 hJ,
      fun h hΦ hκ => far_2 h s0 s1 hΦ hκ h2⟩
  · exact ⟨0.00065, 0, by norm_num, fun h _ _ _ hJ => wing_none h hJ, fun h hΦ hκ => far_3 h s0 s1 hΦ hκ h3⟩

section Joint
variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)}

omit [Fintype V] in
/-- The joint bound with names: bases `{c, a, a'}` and `{c, b, b'}`, the second turned by `σ`. -/
lemma joint_named (hx : TakeOver.Position (orthGraph x) x) (hF : Flat T) {c a a' b b' : V} {s t : Finset V}
    (hs : s ∈ T) (ht : t ∈ T) (st : s ≠ t) (es : s = {c, a, a'}) (et : t = {c, b, b'})
    (fs : Frame (un (x c)) (un (x a)) (un (x a'))) (ft : Frame (un (x c)) (un (x b)) (un (x b')))
    (ns : a ≠ c ∧ a' ≠ c ∧ a ≠ a') (nt : b ≠ c ∧ b' ≠ c ∧ b ≠ b') (hd : deg x T c ≤ 2)
    (only : ∀ r ∈ T, c ∈ r → r = s ∨ r = t) {σ ε : ℝ} (s0 : 0 ≤ σ) (s1 : σ ≤ Real.pi / 4) (hε : ε = 1 ∨ ε = -1)
    (tu : Turned σ ε (un (x a)) (un (x a')) (fun p => share p (x b)) (fun p => share p (x b'))) :
    dir.real (Kept x T c) + (dir.real (Kept x T a) + dir.real (Kept x T a') + dir.real (Kept x T b) +
      dir.real (Kept x T b')) ≤
      0.0469875 - 0.00065 + (priv (deg x T a) + priv (deg x T a') + priv (deg x T b) + priv (deg x T b')) := by
  have hπ := Real.pi_pos
  have n := hx.ne_zero
  have su : ∀ v p, share p (x v) = ⟪p, un (x v)⟫_ℝ ^ 2 := fun v p => SharedWinner.share_un p (n v)
  have ee : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have cs := Real.sin_sq_add_cos_sq σ
  have tb : ∀ p, share p (x b) = (Real.cos σ * ⟪p, un (x a)⟫_ℝ - ε * Real.sin σ * ⟪p, un (x a')⟫_ℝ) ^ 2 :=
    fun p => (tu p).1
  have tb' : ∀ p, share p (x b') = (Real.sin σ * ⟪p, un (x a)⟫_ℝ + ε * Real.cos σ * ⟪p, un (x a')⟫_ℝ) ^ 2 :=
    fun p => (tu p).2
  have ms : c ∈ s ∧ a ∈ s ∧ a' ∈ s := by rw [es]; simp
  have mt : c ∈ t ∧ b ∈ t ∧ b' ∈ t := by rw [et]; simp
  have shc : Shared T c := ⟨s, hs, t, ht, st, ms.1, mt.1⟩
  have pr : ∀ {r v}, r ∈ T → c ∈ r → v ∈ r → v ≠ c → ¬Shared T v := fun hr cr vr hv hh =>
    hv (hF.one _ hr _ vr _ cr hh shc)
  obtain ⟨k, w, hkw, hW, hC⟩ := split s0 s1
  -- the centre wins a base
  have wt : ∀ p, share p (x b) < share p (x c) → share p (x b') < share p (x c) → WinsIn x p t c := by
    intro p h1 h2
    refine ⟨mt.1, fun u hu huc => ?_⟩
    rw [et] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    exacts [absurd rfl huc, h1, h2]
  have ws : ∀ p, share p (x a) < share p (x c) → share p (x a') < share p (x c) → WinsIn x p s c := by
    intro p h1 h2
    refine ⟨ms.1, fun u hu huc => ?_⟩
    rw [es] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    exacts [absurd rfl huc, h1, h2]
  have fs1 : Frame (un (x a)) (un (x c)) (un (x a')) :=
    ⟨fs.nb, fs.na, fs.nc, by rw [real_inner_comm]; exact fs.ab, fs.bc, fs.ac⟩
  have fs2 : Frame (un (x a')) (un (x c)) (un (x a)) :=
    ⟨fs.nc, fs.na, fs.nb, by rw [real_inner_comm]; exact fs.ac, by rw [real_inner_comm]; exact fs.bc, fs.ab⟩
  have A1 : dir.real (Kept x T a) ≤ priv (deg x T a) - 2 * w := by
    refine wing hx hs (by rw [es]; exact Finset.insert_comm _ _ _) ns.1.symm ns.2.2.symm (pr hs ms.1 ms.2.1 ns.1) ht fs1
      (su a) (su c) (su a') hε (fun p hp => wt p ?_ ?_) hW
    · rw [tb p, su c]; exact hp.1
    · rw [tb' p, su c]; exact hp.2
  have A2 : dir.real (Kept x T a') ≤ priv (deg x T a') - 2 * w := by
    refine wing hx hs (v := a') (c := c) (v' := a) ?_ ns.2.1.symm ns.2.2 (pr hs ms.1 ms.2.2 ns.2.1) ht fs2
      (su a') (su c) (su a) (ε := -ε) (by rcases hε with rfl | rfl <;> norm_num) (fun p hp => wt p ?_ ?_) hW
    · rw [es]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · rw [tb p, su c]
      refine lt_of_eq_of_lt ?_ hp.2
      linear_combination (Real.sin σ ^ 2 * ⟪p, un (x a')⟫_ℝ ^ 2 - Real.cos σ ^ 2 * ⟪p, un (x a)⟫_ℝ ^ 2) * ee
    · rw [tb' p, su c]
      refine lt_of_eq_of_lt ?_ hp.1
      linear_combination (Real.cos σ ^ 2 * ⟪p, un (x a')⟫_ℝ ^ 2 - Real.sin σ ^ 2 * ⟪p, un (x a)⟫_ℝ ^ 2) * ee
  -- the turned base as a frame
  set B : E := Real.cos σ • un (x a) - (ε * Real.sin σ) • un (x a') with hB
  set B' : E := Real.sin σ • un (x a) + (ε * Real.cos σ) • un (x a') with hB'
  have aa := inner_self_one fs.nb
  have dd := inner_self_one fs.nc
  have ad := fs.bc
  have da : ⟪un (x a'), un (x a)⟫_ℝ = 0 := by rw [real_inner_comm]; exact ad
  have iB : ∀ p, ⟪p, B⟫_ℝ = Real.cos σ * ⟪p, un (x a)⟫_ℝ - ε * Real.sin σ * ⟪p, un (x a')⟫_ℝ := fun p => by
    rw [hB, inner_sub_right, inner_smul_right, inner_smul_right]
  have iB' : ∀ p, ⟪p, B'⟫_ℝ = Real.sin σ * ⟪p, un (x a)⟫_ℝ + ε * Real.cos σ * ⟪p, un (x a')⟫_ℝ := fun p => by
    rw [hB', inner_add_right, inner_smul_right, inner_smul_right]
  have one : ∀ {v : E}, ⟪v, v⟫_ℝ = 1 → ‖v‖ = 1 := fun hv => by
    rw [real_inner_self_eq_norm_sq] at hv
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hv
  have nB : ‖B‖ = 1 := one (by
    rw [iB, real_inner_comm _ B, real_inner_comm _ B, iB, iB, aa, dd, ad, da]
    linear_combination cs + Real.sin σ ^ 2 * ee)
  have nB' : ‖B'‖ = 1 := one (by
    rw [iB', real_inner_comm _ B', real_inner_comm _ B', iB', iB', aa, dd, ad, da]
    linear_combination cs + Real.cos σ ^ 2 * ee)
  have BB : ⟪B, B'⟫_ℝ = 0 := by
    rw [iB', real_inner_comm _ B, real_inner_comm _ B, iB, iB, aa, dd, ad, da]
    linear_combination -(Real.sin σ * Real.cos σ) * ee
  have cB : ⟪un (x c), B⟫_ℝ = 0 := by rw [iB, fs.ab, fs.ac]; ring
  have cB' : ⟪un (x c), B'⟫_ℝ = 0 := by rw [iB', fs.ab, fs.ac]; ring
  have ft1 : Frame B (un (x c)) B' := ⟨nB, fs.na, nB', by rw [real_inner_comm]; exact cB, BB, cB'⟩
  have ft2 : Frame B' (un (x c)) B := ⟨nB', fs.na, nB, by rw [real_inner_comm]; exact cB',
    by rw [real_inner_comm]; exact BB, cB⟩
  have sb : ∀ p, share p (x b) = ⟪p, B⟫_ℝ ^ 2 := fun p => by rw [iB]; exact tb p
  have sb' : ∀ p, share p (x b') = ⟪p, B'⟫_ℝ ^ 2 := fun p => by rw [iB']; exact tb' p
  have ra : ∀ p, ⟪p, un (x a)⟫_ℝ = Real.cos σ * ⟪p, B⟫_ℝ + Real.sin σ * ⟪p, B'⟫_ℝ := fun p => by
    rw [iB, iB']; linear_combination -⟪p, un (x a)⟫_ℝ * cs
  have ra' : ∀ p, ⟪p, un (x a')⟫_ℝ = ε * (Real.cos σ * ⟪p, B'⟫_ℝ - Real.sin σ * ⟪p, B⟫_ℝ) := fun p => by
    rw [iB, iB']; linear_combination -⟪p, un (x a')⟫_ℝ * (ee * (Real.sin σ ^ 2 + Real.cos σ ^ 2) + cs)
  have B1 : dir.real (Kept x T b) ≤ priv (deg x T b) - 2 * w := by
    refine wing hx ht (v := b) (c := c) (v' := b') (by rw [et]; exact Finset.insert_comm _ _ _) nt.1.symm nt.2.2.symm
      (pr ht mt.1 mt.2.1 nt.1) hs ft1 sb (su c) sb' (ε := -1) (Or.inr rfl) (fun p hp => ws p ?_ ?_) hW
    · rw [su a, su c, ra]
      refine lt_of_eq_of_lt ?_ hp.1; ring
    · rw [su a', su c, ra', mul_pow, sq ε, ee]
      refine lt_of_eq_of_lt ?_ hp.2; ring
  have B2 : dir.real (Kept x T b') ≤ priv (deg x T b') - 2 * w := by
    refine wing hx ht (v := b') (c := c) (v' := b) ?_ nt.2.1.symm nt.2.2
      (pr ht mt.1 mt.2.2 nt.2.1) hs ft2 sb' (su c) sb (ε := 1) (Or.inl rfl) (fun p hp => ws p ?_ ?_) hW
    · rw [et]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · rw [su a, su c, ra]
      refine lt_of_eq_of_lt ?_ hp.2; ring
    · rw [su a', su c, ra', mul_pow, sq ε, ee]
      refine lt_of_eq_of_lt ?_ hp.1; ring
  -- the centre
  have C : dir.real (Kept x T c) ≤ 0.0469875 - k := by
    have az : ∀ u : {u // u ∈ nb x T c}, ∃ θ : ℝ, ∀ p, share p (x u.1) = ⟪p, at' (un (x a)) (un (x a')) θ⟫_ℝ ^ 2 :=
      fun u => azimuth fs (n _) (by
        rw [un, real_inner_smul_left, hx.orth _ _ (Finset.mem_filter.1 u.2).2.1, mul_zero])
    choose Θ hΘ using az
    have key : ∀ (Φ : Fin 2 → ℝ) (φ : ℝ), (∀ η z, (∃ i, z ∈ SharedWinner.Won η (Φ i)) → z ∈ SharedWinner.Two η φ σ) →
        (∃ i, ∀ p, ⟪p, at' (un (x a)) (un (x a')) (Φ i)⟫_ℝ ^ 2 = share p (x a) ∧
          ⟪p, at' (un (x a)) (un (x a')) (Φ i + Real.pi / 2)⟫_ℝ ^ 2 = share p (x a')) →
        (∃ i, ∀ p, ⟪p, at' (un (x a)) (un (x a')) (Φ i)⟫_ℝ ^ 2 = share p (x b) ∧
          ⟪p, at' (un (x a)) (un (x a')) (Φ i + Real.pi / 2)⟫_ℝ ^ 2 = share p (x b')) →
        dir.real (Kept x T c) ≤ 0.0469875 - k := by
      intro Φ φ hΦ h1 h2
      refine (measureReal_mono ?_).trans (hC (Θ := Θ) fs hΦ (by rw [Fintype.card_coe, card_nb]; exact hd))
      rintro p ⟨⟨r, hr, hw, -⟩, u, hu, hcu, hlt⟩
      refine ⟨?_, ⟨u, Finset.mem_filter.2 ⟨hu, hcu⟩⟩, by rw [← hΘ, ← su c]; exact hlt⟩
      rcases only r hr hw.1 with rfl | rfl
      · obtain ⟨i, hi⟩ := h1
        exact ⟨i, by rw [(hi p).1, ← su c]; exact hw.2 a ms.2.1 ns.1, by rw [(hi p).2, ← su c]; exact hw.2 a' ms.2.2 ns.2.1⟩
      · obtain ⟨i, hi⟩ := h2
        exact ⟨i, by rw [(hi p).1, ← su c]; exact hw.2 b mt.2.1 nt.1, by rw [(hi p).2, ← su c]; exact hw.2 b' mt.2.2 nt.2.1⟩
    have h0 : ∀ p, ⟪p, at' (un (x a)) (un (x a')) 0⟫_ℝ ^ 2 = share p (x a) ∧
          ⟪p, at' (un (x a)) (un (x a')) (0 + Real.pi / 2)⟫_ℝ ^ 2 = share p (x a') := fun p => by
      rw [su, su, inner_at, inner_at]; simp
    rcases hε with rfl | rfl
    · refine key ![-σ, 0] (-σ) ?_ ⟨1, h0⟩ ⟨0, fun p => ?_⟩
      · rintro η z ⟨i, hi⟩
        fin_cases i
        · exact Or.inl hi
        · right; rw [neg_add_cancel]; exact hi
      · rw [tb p, tb' p, inner_at, inner_at]
        simp only [Matrix.cons_val_zero, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_neg, Real.sin_neg]
        constructor <;> ring
    · refine key ![0, σ] 0 ?_ ⟨0, h0⟩ ⟨1, fun p => ?_⟩
      · rintro η z ⟨i, hi⟩
        fin_cases i
        · exact Or.inl hi
        · right; rw [zero_add]; exact hi
      · rw [tb p, tb' p, inner_at, inner_at]
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
        constructor <;> ring
  linarith

/-- **Joint bound (math-model 017).** -/
theorem jointBound : JointBound := by
  intro V _ x T hx hT hF c hc hd
  have hx := rays_position hx
  have n := hx.ne_zero
  obtain ⟨s, t, st, est⟩ := Finset.card_eq_two.1 hc
  have hs := mem_through.1 (est ▸ Finset.mem_insert_self s {t} : s ∈ through T c)
  have ht := mem_through.1 (est ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t) : t ∈ through T c)
  have only : ∀ r ∈ T, c ∈ r → r = s ∨ r = t := fun r hr cr => by
    have := est ▸ mem_through.2 ⟨hr, cr⟩
    simpa using this
  obtain ⟨a, a', h1, h2, h3, es⟩ := TakeOver.others (hT s hs.1) hs.2
  obtain ⟨b, b', g1, g2, g3, et⟩ := TakeOver.others (hT t ht.1) ht.2
  have fs : Frame (un (x c)) (un (x a)) (un (x a')) := ⟨norm_un (n _), norm_un (n _), norm_un (n _),
    inner_un (hx.orth _ _ h1), inner_un (hx.orth _ _ h2), inner_un (hx.orth _ _ h3)⟩
  have ft : Frame (un (x c)) (un (x b)) (un (x b')) := ⟨norm_un (n _), norm_un (n _), norm_un (n _),
    inner_un (hx.orth _ _ g1), inner_un (hx.orth _ _ g2), inner_un (hx.orth _ _ g3)⟩
  have shc : Shared T c := ⟨s, hs.1, t, ht.1, st, hs.2, ht.2⟩
  have dis : ∀ u ∈ s, u ∈ t → u = c := fun u us ut => hF.one s hs.1 u us c hs.2 ⟨s, hs.1, t, ht.1, st, us, ut⟩ shc
  have ms : a ∈ s ∧ a' ∈ s := by rw [es]; simp
  have mt : b ∈ t ∧ b' ∈ t := by rw [et]; simp
  have lv : leaves T c = {a, a', b, b'} := by
    ext u
    rw [mem_leaves]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨huc, r, hr, cr, ur⟩
      rcases only r hr cr with rfl | rfl
      · rw [es] at ur; simp only [Finset.mem_insert, Finset.mem_singleton] at ur; tauto
      · rw [et] at ur; simp only [Finset.mem_insert, Finset.mem_singleton] at ur; tauto
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨h1.ne', s, hs.1, hs.2, ms.1⟩, ⟨h2.ne', s, hs.1, hs.2, ms.2⟩, ⟨g1.ne', t, ht.1, ht.2, mt.1⟩,
        ⟨g2.ne', t, ht.1, ht.2, mt.2⟩]
  have four : ∀ g : V → ℝ, ∑ u ∈ leaves T c, g u = g a + g a' + g b + g b' := by
    intro g
    have n1 : a ∉ ({a', b, b'} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h)
      exacts [h3.ne h, h1.ne' (dis a ms.1 (h ▸ mt.1)), h1.ne' (dis a ms.1 (h ▸ mt.2))]
    have n2 : a' ∉ ({b, b'} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      exacts [h2.ne' (dis a' ms.2 (h ▸ mt.1)), h2.ne' (dis a' ms.2 (h ▸ mt.2))]
    rw [lv, Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_pair g3.ne]; ring
  rw [four, four]
  have ob : ∀ {u}, (orthGraph x).Adj c u → ⟪un (x c), x u⟫_ℝ = 0 := fun hu => by
    rw [un, real_inner_smul_left, hx.orth _ _ hu, mul_zero]
  obtain ⟨φ, k1, k2⟩ := azimuth_two fs (n b) (n b') (ob g1) (ob g2) (hx.orth _ _ g3)
  obtain ⟨σ, ε, s0, s1, hε, tu | tu⟩ := angle_exists (a := un (x a)) (a' := un (x a')) (q := fun p => share p (x b))
    (q' := fun p => share p (x b')) k1 k2
  · exact joint_named hx hF hs.1 ht.1 st es et fs ft ⟨h1.ne', h2.ne', h3.ne⟩ ⟨g1.ne', g2.ne', g3.ne⟩ hd only s0 s1 hε tu
  · have ft' : Frame (un (x c)) (un (x b')) (un (x b)) := ⟨ft.na, ft.nc, ft.nb, ft.ac, ft.ab,
      by rw [real_inner_comm]; exact ft.bc⟩
    have := joint_named hx hF hs.1 ht.1 st es (b := b') (b' := b) (by rw [et, Finset.pair_comm]) fs ft'
      ⟨h1.ne', h2.ne', h3.ne⟩ ⟨g2.ne', g1.ne', g3.ne'⟩ hd only s0 s1 hε tu
    linarith

end Joint

end BowtieWings
