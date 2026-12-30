import StrictOrder.Order
import Cutting.Main

/-!
# Touched bases

A base `{a, y, z}` with `a ⟂ v` that misses `v`: the overlaps of `y` and `z` with `v` add up to 1.  Taking
in every touched base the ray with the larger overlap never gives a right angle.
-/

open scoped InnerProductSpace
open TriangleRules Cutting Exchange

namespace StrictOrder

variable {V : Type} {x : V → E}

theorem ov_nonneg (p v : E) : 0 ≤ overlap ℝ p v := overlap_nonneg p v

/-- The other two rays of a touched base. -/
structure Pair (x : V → E) (v : V) (t : Finset V) (y z : V) : Prop where
  memy : y ∈ t
  memz : z ∈ t
  ne : y ≠ z
  orth : ⟪x y, x z⟫_ℝ = 0
  plane : ∃ α β : ℝ, x v = α • x y + β • x z
  third : ∀ b ∈ t, b ≠ y → b ≠ z → ⟪x b, x v⟫_ℝ = 0

theorem Pair.symm {v : V} {t : Finset V} {y z : V} (h : Pair x v t y z) : Pair x v t z y := by
  obtain ⟨α, β, e⟩ := h.plane
  exact ⟨h.memz, h.memy, h.ne.symm, by rw [real_inner_comm]; exact h.orth, ⟨β, α, by rw [e, add_comm]⟩,
    fun b hb h1 h2 => h.third b hb h2 h1⟩

theorem base_set {t : Finset V} [DecidableEq V] (ht : IsBase x t) {a y z : V} (ha : a ∈ t) (hy : y ∈ t)
    (hz : z ∈ t) (ay : a ≠ y) (az : a ≠ z) (yz : y ≠ z) : t = {a, y, z} := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> assumption
  · rw [ht.card_eq, Finset.card_eq_three.2 ⟨a, y, z, ay, az, yz, rfl⟩]

theorem pair_of (hx : IsRays x) {v a y z : V} {t : Finset V} (ht : IsBase x t) (ha : a ∈ t) (hy : y ∈ t)
    (hz : z ∈ t) (ay : a ≠ y) (az : a ≠ z) (yz : y ≠ z) (hav : ⟪x a, x v⟫_ℝ = 0) : Pair x v t y z := by
  classical
  refine ⟨hy, hz, yz, base_orth ht hy hz yz, ?_, ?_⟩
  · refine in_plane (𝕜 := ℝ) (b := ![x a, x y, x z]) (i := 1) (j := 2) (by simp) ?_ ?_ (by decide) ?_
    · intro i; fin_cases i <;> simp [hx.ne_zero]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
      · exact base_orth ht ha hy ay
      · exact base_orth ht ha hz az
      · exact base_orth ht hy ha ay.symm
      · exact base_orth ht hy hz yz
      · exact base_orth ht hz ha az.symm
      · exact base_orth ht hz hy yz.symm
    · intro k h1 h2
      fin_cases k
      · exact hav
      · exact absurd rfl h1
      · exact absurd rfl h2
  · intro b hb h1 h2
    rw [base_set ht ha hy hz ay az yz] at hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · exact hav
    · exact absurd rfl h1
    · exact absurd rfl h2

theorem exists_pair (hx : IsRays x) {v a : V} {t : Finset V} (ht : IsBase x t) (ha : a ∈ t)
    (hav : ⟪x a, x v⟫_ℝ = 0) : ∃ y z, Pair x v t y z := by
  obtain ⟨y, hy, z, hz, ya, za, yz⟩ := exists_mates ht ha
  exact ⟨y, z, pair_of hx ht ha hy hz ya.symm za.symm yz hav⟩

theorem Pair.sum (hx : IsRays x) {v : V} {t : Finset V} {y z : V} (h : Pair x v t y z) :
    overlap ℝ (x y) (x v) + overlap ℝ (x z) (x v) = 1 := by
  obtain ⟨α, β, e⟩ := h.plane
  exact overlap_add (hx.ne_zero _) (hx.ne_zero _) (hx.ne_zero _) h.orth e

/-- `u ⟂ y`, not the mate `z`: `u` has less overlap than `z`. -/
theorem Pair.lt (hx : IsRays x) {v : V} {t : Finset V} {y z : V} (h : Pair x v t y z) (hv : v ∉ t) {u : V}
    (hu : ⟪x u, x y⟫_ℝ = 0) (hne : u ≠ z) : overlap ℝ (x u) (x v) < overlap ℝ (x z) (x v) := by
  obtain ⟨α, β, e⟩ := h.plane
  exact step_up (𝕜 := ℝ) (hx.ne_zero _) (hx.ne_zero _) h.orth e hu
    (hx.not_parallel _ _ fun e => hv (e ▸ h.memy)) (hx.not_parallel _ _ hne)

theorem forcingUp : ForcingUp := by
  intro V _ x v p a y q c hx hc hv hp ht ay aq yq hvt hav hpy hpn hpq hb
  have hq : q ∈ c := by
    obtain ⟨b, hb, hbc⟩ := hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · exact absurd hav (hc _ hbc _ hv fun e => hvt (by simp [← e]))
    · exact absurd hpy (hc _ hp _ hbc hpn)
    · exact hbc
  refine ⟨hq, ?_⟩
  exact (pair_of hx ht (by simp) (by simp) (by simp) ay aq yq hav).lt hx hvt hpy hpq

theorem touchedNeverForce : TouchedNeverForce := by
  classical
  intro V x v F hx hF hforce
  -- in every base the ray with the larger overlap
  have ch : ∀ t : Finset V, ∃ z, t ∈ F → ∃ y, Pair x v t y z ∧ 1 / 2 ≤ overlap ℝ (x z) (x v) := by
    intro t
    by_cases ht : t ∈ F
    · obtain ⟨hb, hv, a, ha, hav⟩ := hF t ht
      obtain ⟨y, z, hP⟩ := exists_pair hx hb ha hav
      have hs := hP.sum hx
      rcases le_total (overlap ℝ (x y) (x v)) (overlap ℝ (x z) (x v)) with h | h
      · exact ⟨z, fun _ => ⟨y, hP, by linarith⟩⟩
      · exact ⟨y, fun _ => ⟨z, hP.symm, by linarith⟩⟩
    · exact ⟨v, fun h => absurd h ht⟩
  choose z hz using ch
  have good : NoRightAngle x ({v} ∪ z '' F) := by
    -- the chosen rays are not orthogonal to `v`
    have h1 : ∀ t ∈ F, ⟪x (z t), x v⟫_ℝ ≠ 0 := by
      intro t ht h0
      obtain ⟨y, -, h⟩ := hz t ht
      unfold overlap at h
      rw [h0] at h; norm_num at h
    rintro p (rfl | ⟨t, ht, rfl⟩) q (rfl | ⟨s, hs, rfl⟩) hne
    · exact absurd rfl hne
    · rw [real_inner_comm]; exact h1 s hs
    · exact h1 t ht
    · intro o
      obtain ⟨y, hP, h⟩ := hz t ht
      obtain ⟨y', hP', h'⟩ := hz s hs
      -- `y'` is the mate of `z s`; `z t ⟂ z s`
      by_cases e : z t = y'
      · by_cases e' : z s = y
        · have hts : t = s := base_eq hx (hF s hs).1 (hF t ht).1 hne (e ▸ hP'.memy) hP'.memz hP.memz
            (e' ▸ hP.memy)
          exact hne (by rw [hts])
        · have := hP.symm.lt hx (hF t ht).2.1 (by rw [real_inner_comm]; exact o) e'
          have := hP.sum hx
          linarith
      · have := hP'.symm.lt hx (hF s hs).2.1 o e
        have := hP'.sum hx
        linarith
  obtain ⟨t, ht, hn⟩ := hforce _ good (Or.inl rfl)
  obtain ⟨y, hP, -⟩ := hz t ht
  exact hn (z t) hP.memz (Or.inr ⟨t, ht, rfl⟩)

end StrictOrder
