import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-!
# Points on a circle of length π: the gap before each point, and the arcs of starts
-/

open MeasureTheory Finset
namespace HoleLimits

instance pi_fact : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
/-- The circle of directions (up to sign) in a plane: angles modulo π. -/
abbrev Cir := AddCircle Real.pi

/-- The representative in `(0, π]`. -/
noncomputable def rep (z : Cir) : ℝ := (AddCircle.equivIoc Real.pi 0 z : ℝ)
/-- The representative in `[0, π)`. -/
noncomputable def rep0 (z : Cir) : ℝ := (AddCircle.equivIco Real.pi 0 z : ℝ)

theorem rep_mem (z : Cir) : 0 < rep z ∧ rep z ≤ Real.pi := by
  have := Set.mem_Ioc.1 (AddCircle.equivIoc Real.pi 0 z).2
  exact ⟨this.1, this.2.trans (zero_add _).le⟩
theorem rep0_mem (z : Cir) : 0 ≤ rep0 z ∧ rep0 z < Real.pi := by
  have := Set.mem_Ico.1 (AddCircle.equivIco Real.pi 0 z).2
  exact ⟨this.1, this.2.trans_le (zero_add _).le⟩
theorem coe_rep (z : Cir) : ((rep z : ℝ) : Cir) = z := (AddCircle.equivIoc Real.pi 0).symm_apply_apply z
theorem coe_rep0 (z : Cir) : ((rep0 z : ℝ) : Cir) = z := (AddCircle.equivIco Real.pi 0).symm_apply_apply z

theorem eq_of_coe {a b : ℝ} (h : (a : Cir) = b) (h1 : |a - b| < Real.pi) : a = b := by
  have h2 : ((a - b : ℝ) : Cir) = 0 := by rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff Real.pi).1 h2
  have hp := Real.pi_pos
  rw [← hk, zsmul_eq_mul, abs_mul, abs_of_pos hp] at h1
  have h3 : |(k : ℝ)| < 1 := by
    by_contra h'; push Not at h'; nlinarith
  have h4 : k = 0 := by
    have : |k| < 1 := by exact_mod_cast h3
    exact Int.abs_lt_one_iff.1 this
  rw [h4, zero_smul] at hk; linarith

/-- The gap before each point of `Φ`. -/
theorem exists_gaps (Φ : Finset Cir) : ∃ g : Cir → ℝ, ∀ φ ∈ Φ, 0 < g φ ∧ g φ ≤ Real.pi ∧
    (∀ ψ ∈ Φ, g φ ≤ rep (φ - ψ)) ∧ ∃ ψ ∈ Φ, g φ = rep (φ - ψ) := by
  have : ∀ φ ∈ Φ, ∃ r : ℝ, 0 < r ∧ r ≤ Real.pi ∧ (∀ ψ ∈ Φ, r ≤ rep (φ - ψ)) ∧
      ∃ ψ ∈ Φ, r = rep (φ - ψ) := by
    intro φ hφ
    obtain ⟨ψ, hψ, h⟩ := Φ.exists_min_image (fun ψ => rep (φ - ψ)) ⟨φ, hφ⟩
    exact ⟨_, (rep_mem _).1, (rep_mem _).2, h, ψ, hψ, rfl⟩
  choose! g hg using this
  exact ⟨g, hg⟩

/-- A start from which an arc of length `l` reaches some point is at most `min l (gap)` before
the first point that it reaches. -/
theorem first {Φ : Finset Cir} {g : Cir → ℝ} (hg : ∀ φ ∈ Φ, ∃ ψ ∈ Φ, g φ = rep (φ - ψ))
    {t α : Cir} {l s : ℝ} {φ : Cir} (hφ : φ ∈ Φ) (hs : 0 ≤ s) (hsl : s ≤ l)
    (ht : t = φ - α - s) : ∃ φ ∈ Φ, ∃ s : ℝ, 0 ≤ s ∧ s ≤ min l (g φ) ∧ t = φ - α - s := by
  obtain ⟨φ₀, h0, hmin⟩ := Φ.exists_min_image (fun φ => rep0 (φ - α - t)) ⟨φ, hφ⟩
  have key : ∀ r : ℝ, 0 ≤ r → ∀ z : Cir, (r : Cir) = z → rep0 z ≤ r := by
    intro r hr z hz
    rcases lt_or_ge r Real.pi with h | h
    · exact (eq_of_coe (by rw [coe_rep0, hz]) (by
        have := rep0_mem z; rw [abs_lt]; constructor <;> linarith)).le
    · exact ((rep0_mem z).2.trans_le h).le
  refine ⟨φ₀, h0, rep0 (φ₀ - α - t), (rep0_mem _).1, le_min ?_ ?_, ?_⟩
  · refine (hmin φ hφ).trans ((key s hs _ ?_).trans hsl)
    rw [ht]; abel
  · obtain ⟨ψ, hψ, he⟩ := hg φ₀ h0
    rw [he]
    by_contra hlt; push Not at hlt
    have h1 := rep_mem (φ₀ - ψ)
    have := key (rep0 (φ₀ - α - t) - rep (φ₀ - ψ)) (by linarith) (ψ - α - t) (by
      rw [AddCircle.coe_sub, coe_rep0, coe_rep]; abel)
    have := hmin ψ hψ
    linarith
  · rw [coe_rep0]; abel

/-- Arcs have at most their length. -/
theorem arc_volume (c : Cir) (m : ℝ) :
    volume {t : Cir | ∃ s : ℝ, 0 ≤ s ∧ s ≤ m ∧ t = c - s} ≤ ENNReal.ofReal m := by
  have h : {t : Cir | ∃ s : ℝ, 0 ≤ s ∧ s ≤ m ∧ t = c - s} ⊆
      Metric.closedBall (c - ((m / 2 : ℝ) : Cir)) (m / 2) := by
    rintro t ⟨s, h0, h1, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have : c - (s : Cir) - (c - ((m / 2 : ℝ) : Cir)) = ((m / 2 - s : ℝ) : Cir) := by
      rw [AddCircle.coe_sub]; abel
    rw [this]
    refine (QuotientAddGroup.norm_mk_le_norm).trans ?_
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  refine (measure_mono h).trans ?_
  rw [AddCircle.volume_closedBall]
  exact ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (by linarith))

/-- Consecutive differences sum to at most the whole length. -/
theorem sum_steps (a : ℝ) (R : Finset ℝ) (h : ℝ → ℝ) (ha : ∀ r ∈ R, a < r ∧ h r ≤ r - a)
    (hh : ∀ r ∈ R, ∀ r' ∈ R, r' < r → h r ≤ r - r') (b : ℝ) (hab : a ≤ b) (hb : ∀ r ∈ R, r ≤ b) :
    ∑ r ∈ R, h r ≤ b - a := by
  induction R using Finset.induction_on_max generalizing b with
  | empty => simpa using hab
  | insert m R hm ih =>
    have hmR : m ∉ R := fun h => lt_irrefl _ (hm m h)
    rw [sum_insert hmR]
    have hmb := hb m (mem_insert_self _ _)
    rcases R.eq_empty_or_nonempty with rfl | hne
    · rw [sum_empty]; linarith [(ha m (mem_insert_self _ _)).2]
    · obtain ⟨m', hm', hmax⟩ := R.exists_max_image id hne
      have := ih (fun r hr => ha r (mem_insert_of_mem hr))
        (fun r hr r' hr' => hh r (mem_insert_of_mem hr) r' (mem_insert_of_mem hr')) m'
        (ha m' (mem_insert_of_mem hm')).1.le (fun r hr => hmax r hr)
      have := hh m (mem_insert_self _ _) m' (mem_insert_of_mem hm') (hm m' hm')
      linarith

/-- The gaps of the points in the half-open arc of length `b - a` that ends at `b`, seen from
`z`, sum to at most `b - a`, if the arc starts at a point of `Φ`. -/
theorem sum_arc {Φ Ψ : Finset Cir} {g : Cir → ℝ} (hg : ∀ φ ∈ Φ, ∀ ψ ∈ Φ, g φ ≤ rep (φ - ψ))
    (hΨ : Ψ ⊆ Φ) {z w : Cir} (hw : w ∈ Φ) {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b)
    (haz : (a : Cir) = w - z) (hr : ∀ φ ∈ Ψ, a < rep (φ - z) ∧ rep (φ - z) ≤ b) :
    ∑ φ ∈ Ψ, g φ ≤ b - a := by
  have inj : Set.InjOn (fun φ => rep (φ - z)) Ψ := fun φ _ ψ _ h => by
    have := congrArg (fun r : ℝ => (r : Cir)) h
    simp only [coe_rep] at this; exact sub_left_injective this
  have hz : ∀ φ, ((rep (φ - z) : ℝ) : Cir) + z = φ := fun φ => by rw [coe_rep]; abel
  have : ∑ φ ∈ Ψ, g φ = ∑ r ∈ Ψ.image fun φ => rep (φ - z), g ((r : Cir) + z) := by
    rw [sum_image inj]; exact sum_congr rfl fun φ _ => by rw [hz]
  rw [this]
  have step : ∀ φ : Cir, ∀ d : ℝ, 0 < d → d ≤ Real.pi → ∀ ψ, (d : Cir) = φ - ψ → rep (φ - ψ) = d := by
    intro φ d h1 h2 ψ h
    have := rep_mem (φ - ψ)
    exact eq_of_coe (by rw [coe_rep, h]) (by rw [abs_lt]; constructor <;> linarith)
  refine sum_steps a _ _ ?_ ?_ b hab ?_
  · intro r hr'
    obtain ⟨φ, hφ, rfl⟩ := mem_image.1 hr'
    have h1 := hr φ hφ
    have h2 := rep_mem (φ - z)
    refine ⟨h1.1, ?_⟩
    simp only [hz]
    refine (hg φ (hΨ hφ) w hw).trans (step φ _ (by linarith) (by linarith) w ?_).le
    rw [AddCircle.coe_sub, coe_rep, haz]; abel
  · intro r hr' r' hr'' hlt
    obtain ⟨φ, hφ, rfl⟩ := mem_image.1 hr'
    obtain ⟨ψ, hψ, rfl⟩ := mem_image.1 hr''
    have h1 := rep_mem (φ - z)
    have h2 := rep_mem (ψ - z)
    simp only [hz]
    refine (hg φ (hΨ hφ) ψ (hΨ hψ)).trans (step φ _ (by linarith) (by linarith) ψ ?_).le
    rw [AddCircle.coe_sub, coe_rep, coe_rep]; abel
  · intro r hr'
    obtain ⟨φ, hφ, rfl⟩ := mem_image.1 hr'
    exact (hr φ hφ).2

end HoleLimits
