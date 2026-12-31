import LowOverlap.Price

/-!
# The charge of a terminal in two bases (057d, section 2, and the table in section 6 of 057e)

`m` extra neighbours.  Always at most `613180 + 78720 m`; for `m ≥ 3` at most `589010 + 78720 m`.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace ForcedTwentyEight

open TriangleRules (E)
open StarBases Polygon Mates VirtualContact LowOverlap
open HighMultiplicity (mass_iso mass_union_eq)
open ReflectedRepairs (mass mass_mono mass_union mass_nonneg)
open NoFourfold (Win)

variable {a b c y : E}

/-- Two wins below the height `208/297`: below `306/451` by the two thirds, above it by the zone. -/
lemma below_y1 {b' c' : E} (h : Frame a b c) (h' : Frame a b' c') : mass ((Win a b c ∪ Win a b' c') \ Cc a y1) ≤ 647900 := by
  have z0 : (0:ℝ) < 306 / 451 := by norm_num
  have y0 : 0 < y1 := by norm_num [y1]
  have b1 := below h
  have b2 := below h'
  have m0 := mass_mono (show (Cap a (306 / 451) \ Cc a y1) ∪ Cap a y1 ⊆ Cap a (306 / 451) by
    rintro p (hp | hp)
    · exact hp.1
    · unfold Cap at hp ⊢; rw [mem_ofPred_eq] at hp ⊢; unfold y1 at hp; nlinarith [sq_nonneg ‖p‖])
  have dis : Disjoint (Cap a (306 / 451) \ Cc a y1) (Cap a y1) := disjoint_left.2 fun p h1 h2 => h1.2 (cap_Cc h2)
  rw [mass_union_eq dis (measurable_Cap _ _), mass_Cap h.na y0 (by norm_num [y1]), mass_Cap h.na z0 (by norm_num)] at m0
  have s : (Win a b c ∪ Win a b' c') \ Cc a y1 ⊆ (Cap a (306 / 451) \ Cc a y1) ∪
      (Win a b c \ Cap a (306 / 451) ∪ Win a b' c' \ Cap a (306 / 451)) := by
    rintro p ⟨hp, hn⟩
    by_cases k : p ∈ Cap a (306 / 451)
    · exact Or.inl ⟨k, hn⟩
    · exact Or.inr (hp.imp (fun h => ⟨h, k⟩) fun h => ⟨h, k⟩)
  have m := (mass_mono s).trans ((mass_union _ _).trans (add_le_add_right (mass_union _ _) _))
  norm_num [y1] at m0 b1 b2 m ⊢
  linarith

lemma below_y2 {b' c' : E} (h : Frame a b c) (h' : Frame a b' c') : mass ((Win a b c ∪ Win a b' c') \ Cc a y2) ≤ 486400 := by
  rw [union_sdiff_distrib]
  have := mass_union (Win a b c \ Cc a y2) (Win a b' c' \ Cc a y2)
  have := win_below K2 (by norm_num [y2]) (by norm_num [y2]) h
  have := win_below K2 (by norm_num [y2]) (by norm_num [y2]) h'
  norm_num [y2] at *
  linarith

/-- **The charge of a terminal in two bases with `m` extra neighbours.** -/
theorem charge_shared {b' c' : E} (h : Frame a b c) (h' : Frame a b' c') {L : Set E} (H : Ev a (Win a b c ∪ Win a b' c') L) {m : ℕ} (θ : Fin m → ℝ)
    (hL : ∀ p ∈ L, ∃ k, ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c (θ k)⟫_ℝ ^ 2) (h3 : m ≤ 4 → mass L ≤ cap3 m) (hy : ‖y‖ = 1) (hc : |⟪a, y⟫_ℝ| ≤ 1 / 3) :
    mass L + mass (Rest a y (Win a b c ∪ Win a b' c') L) ≤ 613180 + 78720 * m ∧
      (3 ≤ m → mass L + mass (Rest a y (Win a b c ∪ Win a b' c') L) ≤ 589010 + 78720 * m) := by
  have l2 := low_two h h'
  have R := ranges H hy h.na hc
  have l0 := mass_nonneg L
  have w1 := below_y1 h h'
  have w2 := below_y2 h h'
  have u1 := lose_above K1 h θ hL
  have u2 := lose_above K2 h θ hL
  have lw : mass L ≤ 715500 := (mass_mono (show _ ⊆ Low _ _ from fun p hp => ⟨H.sub hp, H.low p hp⟩)).trans l2
  by_cases hm : m ≤ 4
  · have h3 := h3 hm
    interval_cases m <;> norm_num [cap3] at h3 u1 u2 ⊢ <;> rcases R with ⟨r, r', r''⟩ | ⟨r, r'⟩ | ⟨r, r'⟩ <;> first | linarith | (constructor <;> linarith)
  · have m5 : (5:ℝ) ≤ m := by exact_mod_cast (by omega : 5 ≤ m)
    rcases R with ⟨r, r', r''⟩ | ⟨r, r'⟩ | ⟨r, r'⟩ <;> exact ⟨by linarith, fun _ => by linarith⟩

end ForcedTwentyEight
