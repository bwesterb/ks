import ReflectedRepairs.Tables
import ReflectedRepairs.CheckC

/-!
# The two centre bounds (math-model 046, section 5)

All positions on the grid of mesh `π/240` are checked: `240` distances of the two bases, `240` places of the free blocker.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace ReflectedRepairs

open Finset WeightedWinners
open TriangleRules (E)
open StarBases (un norm_un inner_un)
open PatternRule Polygon Mates SharedWinner TakeOver FlatBudget

theorem TL_eq : TL = vals 480 (tab 240 upT) := by decide +kernel
theorem LL_eq : LL = vals 480 (tab 120 lowT) := by decide +kernel
theorem TP_eq : pk TL = TP := by decide +kernel
theorem MP_eq : pk ((vals 240 fun _ => 2 ^ 39)) = MP := by decide +kernel
theorem TL_small : ∀ x ∈ TL, x < 2 ^ 30 := by decide +kernel
theorem LL_small : ∀ x ∈ LL, x < 2 ^ 30 := by decide +kernel

lemma vals_drop {n d N : ℕ} (f : ℤ → ℕ) (h : d + n ≤ N) : ((vals N f).drop d).take n = vals n fun j => f (j + d) := by
  unfold vals
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
    congr 1; push_cast; ring

lemma vals_zip (n : ℕ) (g : ℕ → ℕ → ℕ) (f f' : ℤ → ℕ) :
    List.zipWith g (vals n f) (vals n f') = vals n fun j => g (f j) (f' j) := by
  unfold vals; rw [List.zipWith_map, List.zipWith_self]

lemma vals_len (n : ℕ) (f : ℤ → ℕ) : (vals n f).length = n := by simp [vals]

lemma vals_sum (n : ℕ) (f : ℤ → ℕ) : (vals n f).sum = ∑ j ∈ range n, f j := by
  unfold vals; rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

lemma vals_map (n : ℕ) (f g : ℤ → ℕ) (c : ℕ) (h : ∀ j, g j = c) : (vals n f).map (fun _ => c) = vals n g := by
  unfold vals; rw [List.map_map]; exact List.map_congr_left fun j _ => (h _).symm

/-- The rotated table, unpacked. -/
lemma TP_rot {e : ℕ} (he : e ≤ 240) : (TP >>> (40 * e)) % 2 ^ 9600 = pk (vals 240 fun j => tab 240 upT (j + e)) := by
  rw [← TP_eq, ← pk_drop _ _ TL_small, show 9600 = 40 * 240 by norm_num, ← pk_take _ _ fun x hx =>
    TL_small x (List.mem_of_mem_drop hx), TL_eq, vals_drop _ (by omega)]

lemma small_vals {n : ℕ} {f : ℤ → ℕ} (h : ∀ j, f j < 2 ^ 30) : ∀ x ∈ vals n f, x < 2 ^ 30 := by
  intro x hx; obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; exact h _

lemma tab_small {H : List ℕ} (hH : ∀ x ∈ H, x < 2 ^ 30) (m : ℕ) (k : ℤ) : tab m H k < 2 ^ 30 := by
  unfold tab
  rw [List.getD_eq_getElem?_getD]
  rcases h : H[WeightedWinners.fold m k]? with _ | y
  · simp
  · exact hH y (List.mem_of_getElem? h)

lemma T_small (k : ℤ) : tab 240 upT k < 2 ^ 30 := tab_small (by decide +kernel) _ _
lemma L_small (k : ℤ) : tab 120 lowT k < 2 ^ 30 := tab_small (by decide +kernel) _ _

lemma ps_vals {f g : ℤ → ℕ} (hf : ∀ j, f j < 2 ^ 30) (hg : ∀ j, g j < 2 ^ 30) :
    ps MP (pk (vals 240 f)) (pk (vals 240 g)) = ∑ j ∈ range 240, (f j - g j) := by
  have := ps_eq (xs := vals 240 f) (ws := vals 240 g) (by simp [vals_len]) (by simp [vals_len]) (small_vals hf) (small_vals hg)
  rw [vals_map 240 f (fun _ => 2 ^ 39) (2 ^ 39) (fun _ => rfl), MP_eq, sum_zip] at this
  exact this

theorem rowC_sound {X : List ℕ} {T' : ℤ → ℕ} (hX : X = vals 480 T') (sT : ∀ j, T' j < 2 ^ 30) {R d : ℕ} (hd : d ≤ 240)
    (h : rowC X R d = true) {e : ℕ} (he : e < 240) :
    ∑ j ∈ range 240, ent (tab 240 upT) T' (tab 120 lowT) 0 d e j ≤ R := by
  unfold rowC at h
  simp only [frc_eq] at h
  have a1 : TL.take 240 = vals 240 (tab 240 upT) := by
    have := vals_drop (n := 240) (d := 0) (N := 480) (tab 240 upT) (by norm_num)
    rw [TL_eq]; simpa using this
  have a2 : LL.take 240 = vals 240 (tab 120 lowT) := by
    have := vals_drop (n := 240) (d := 0) (N := 480) (tab 120 lowT) (by norm_num)
    rw [LL_eq]; simpa using this
  rw [a1, a2, LL_eq, vals_drop _ (by omega), hX, vals_drop _ (by omega), vals_zip, vals_zip, vals_zip, sum_zip] at h
  have := rot_sound h e he
  rw [TP_rot he.le, ps_vals (fun _ => T_small _) (fun _ => max_lt (max_lt (T_small _) (sT _)) ((min_le_left _ _).trans_lt (L_small _))),
    ← sum_add_distrib] at this
  refine le_trans (sum_le_sum fun j _ => ?_) this
  unfold ent; rw [add_zero]; omega

lemma per_mul {n : ℕ} {f : ℤ → ℕ} (per : ∀ j, f (j + n) = f j) (q : ℤ) (j : ℤ) : f (j + q * n) = f j := by
  induction q using Int.induction_on generalizing j with
  | zero => simp
  | succ i ih => rw [← ih j, ← per (j + (i:ℤ) * n)]; ring_nf
  | pred i ih => rw [← ih j, ← per (j + (-(i:ℤ) - 1) * n)]; ring_nf

/-- From the checked positions to all positions on the grid. -/
theorem all_grid {T' : ℤ → ℕ} (pT' : ∀ k, T' (k + (240 : ℕ)) = T' k) {K : ℕ}
    (h : ∀ d : ℕ, d < 240 → ∀ e : ℕ, e < 240 → ∑ j ∈ range 240, ent (tab 240 upT) T' (tab 120 lowT) 0 d e j ≤ 240 * K) (a b c : ℤ) :
    ∑ j ∈ range 240, ent (tab 240 upT) T' (tab 120 lowT) a b c j ≤ 240 * K := by
  set T := tab 240 upT
  set L := tab 120 lowT
  have pT : ∀ k, T (k + (240 : ℕ)) = T k := tab_per 240 upT
  have pL : ∀ k, L (k + (240 : ℕ)) = L k := low240.per
  let g : ℤ → ℕ := fun j => max (max (T j) (T' (j + (b - a)))) (T (j + (c - a))) - min (L j) (L (j + (b - a)))
  have e1 : ∑ j ∈ range 240, ent T T' L a b c j = ∑ j ∈ range 240, g j := by
    rw [← sum_per (n := 240) (f := g) (fun j => by
      simp only [g]
      rw [pT, pL, show j + (240 : ℕ) + (b - a) = j + (b - a) + (240 : ℕ) by ring,
        show j + (240 : ℕ) + (c - a) = j + (c - a) + (240 : ℕ) by ring, pT, pT', pL]) a]
    refine sum_congr rfl fun j _ => ?_
    simp only [g, ent]
    rw [show (j:ℤ) + a + (b - a) = j + b by ring, show (j:ℤ) + a + (c - a) = j + c by ring]
  rw [e1]
  have r : ∀ y : ℤ, ∃ d : ℕ, d < 240 ∧ ∃ q : ℤ, y = d + q * (240 : ℕ) := fun y =>
    ⟨(y % 240).toNat, by omega, y / 240, by omega⟩
  obtain ⟨d, hd, q, e2⟩ := r (b - a)
  obtain ⟨e, he, q', e3⟩ := r (c - a)
  refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) (h d hd e he)
  simp only [g, ent]
  rw [e2, e3, ← add_assoc, ← add_assoc, per_mul pT, per_mul pT', per_mul pL, add_zero]

/-! ### From rays to the grid -/

lemma m_lt' (u w : E) : Measurable fun p : E => share p u < share p w :=
  measurableSet_setOfPred.1 (measurableSet_lt (by unfold share; fun_prop) (by unfold share; fun_prop))

section Geometry
variable {a b c : E}

/-- A point `p` of height `z` at the azimuth `u`. -/
lemma at_eq (h : Frame a b c) {p : E} (hp : p ≠ 0) {r u : ℝ} (h1 : ⟪p, b⟫_ℝ = r * Real.cos u) (h2 : ⟪p, c⟫_ℝ = r * Real.sin u) :
    (∀ t, (⟪p, at' b c t⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ↔ |wave 1 (u - t)| < ht a p) ∧
      (⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c t⟫_ℝ ^ 2 ↔ ht a p < |wave 1 (u - t)|)) := by
  have n := norm_pos_iff.2 hp
  set z := ht a p with hz
  obtain ⟨z0, z1⟩ := ht_mem h.na p
  rw [← hz] at z0 z1
  have hz2 : ⟪p, a⟫_ℝ ^ 2 = z ^ 2 * ‖p‖ ^ 2 := by rw [hz, ht, div_pow, sq_abs]; field_simp
  have sq := norm_sq' h p
  have r2 : r ^ 2 = (1 - z ^ 2) * ‖p‖ ^ 2 := by
    have := Real.sin_sq_add_cos_sq u
    rw [h1, h2] at sq; linear_combination -sq - hz2 - r ^ 2 * this
  have n2 : 0 < ‖p‖ ^ 2 := by positivity
  intro t
  have i1 : ⟪p, at' b c t⟫_ℝ ^ 2 = ‖p‖ ^ 2 * ((1 - z ^ 2) * Real.cos (u - t) ^ 2) := by
    rw [inner_at, h1, h2, Real.cos_sub]
    linear_combination (Real.cos t * Real.cos u + Real.sin t * Real.sin u) ^ 2 * r2
  have l1 := lt_height (y := 1 * Real.cos (u - t)) z0 z1
  have l2 := height_lt (y := 1 * Real.cos (u - t)) z0 z1
  rw [← wave] at l1 l2
  rw [one_mul] at l1 l2
  rw [i1, hz2, mul_comm (z ^ 2), mul_lt_mul_iff_right₀ n2, mul_lt_mul_iff_right₀ n2]
  exact ⟨l1, l2⟩

lemma win_low (h : Frame a b c) {p : E} (hp : p ≠ 0) {r u : ℝ} (h1 : ⟪p, b⟫_ℝ = r * Real.cos u)
    (h2 : ⟪p, c⟫_ℝ = r * Real.sin u) {t : ℝ} (w1 : ⟪p, at' b c t⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2)
    (w2 : ⟪p, at' b c (t + Real.pi / 2)⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) : low (u - t) < ht a p := by
  have w1 := ((at_eq h hp h1 h2 t).1).1 w1
  have w2 := ((at_eq h hp h1 h2 _).1).1 w2
  refine max_lt w1 ?_
  have : wave 1 (u - t + Real.pi / 2) = - wave 1 (u - (t + Real.pi / 2)) := by
    rw [show u - t + Real.pi / 2 = u - (t + Real.pi / 2) + Real.pi by ring, wave, wave, Real.cos_add_pi]; ring_nf
  rwa [this, abs_neg]

lemma cont_wave : Continuous (wave 1) := continuous_iff_continuousAt.2 fun x => (hasDerivAt_wave 1 x).continuousAt
lemma cont_low : Continuous low := by
  unfold low; have := cont_wave; fun_prop
lemma wave_per (s : ℝ) : |wave 1 (s + Real.pi)| = |wave 1 s| := by
  apply wave_congr; rw [Real.cos_add_pi, abs_neg]
lemma low_pi (s : ℝ) : low (s + Real.pi) = low s := by
  rw [show s + Real.pi = s + Real.pi / 2 + Real.pi / 2 by ring, low_per, low_per]

/-- **Two bases** at `φ₁`, `φ₂`; blockers at `φ₁`, at `θ`, and (if `T'` is the table) at `φ₂`. -/
theorem centre_le (h : Frame a b c) {T' : ℤ → ℕ} {w' : ℝ → ℝ} (c' : Continuous w') (p' : ∀ s, w' (s + Real.pi) = w' s)
    (U' : Upper 240 w' T') {K : ℕ} (hK : ∀ d e f : ℤ, ∑ j ∈ range 240, ent (tab 240 upT) T' (tab 120 lowT) d e f j ≤ 240 * K)
    (φ₁ φ₂ θ : ℝ) {S : Set E} (mS : MeasurableSet S)
    (hS : ∀ p ∈ S, ((⟪p, at' b c φ₁⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, at' b c (φ₁ + Real.pi / 2)⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) ∨
        (⟪p, at' b c φ₂⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, at' b c (φ₂ + Real.pi / 2)⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2)) ∧
      (⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c φ₁⟫_ℝ ^ 2 ∨ ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c θ⟫_ℝ ^ 2 ∨
        ((∀ s, w' s = |wave 1 s|) ∧ ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c φ₂⟫_ℝ ^ 2))) :
    dir.real S ≤ K / 10 ^ 7 := by
  have cw := cont_wave
  have cl := cont_low
  refine azimuth_le h mS (B := fun u => max (max |wave 1 (u - φ₁)| (w' (u - φ₂))) |wave 1 (u - θ)|)
    (M := fun u => min (low (u - φ₁)) (low (u - φ₂))) (Continuous.measurable (by fun_prop)) (Continuous.measurable (by fun_prop))
    (fun u => ?_) (fun u => ?_) (fun p hp p0 r u h1 h2 => ?_) (n := 240) (by norm_num) (by positivity) fun u => ?_
  · simp only [show ∀ φ, u + Real.pi - φ = u - φ + Real.pi from fun φ => by ring, wave_per, p']
  · simp only [show ∀ φ, u + Real.pi - φ = u - φ + Real.pi from fun φ => by ring, low_pi]
  · obtain ⟨g1, g2⟩ := hS p hp
    constructor
    · rcases g1 with ⟨x1, x2⟩ | ⟨x1, x2⟩
      · exact (min_le_left _ _).trans (win_low h p0 h1 h2 x1 x2).le
      · exact (min_le_right _ _).trans (win_low h p0 h1 h2 x1 x2).le
    · rcases g2 with x | x | ⟨x0, x⟩
      · exact (((at_eq h p0 h1 h2 _).2).1 x).le.trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact (((at_eq h p0 h1 h2 _).2).1 x).le.trans (le_max_right _ _)
      · refine (((at_eq h p0 h1 h2 _).2).1 x).le.trans ((le_trans ?_ (le_max_right _ _)).trans (le_max_left _ _))
        rw [x0]
  · have g := grid_three (n := 240) hK ((u - φ₁) / hh 240) ((u - φ₂) / hh 240) ((u - θ) / hh 240)
      (B := fun j => 10 ^ 7 * max (max |wave 1 (u + j * (Real.pi / (240:ℕ)) - φ₁)| (w' (u + j * (Real.pi / (240:ℕ)) - φ₂)))
        |wave 1 (u + j * (Real.pi / (240:ℕ)) - θ)|)
      (M := fun j => 10 ^ 7 * min (low (u + j * (Real.pi / (240:ℕ)) - φ₁)) (low (u + j * (Real.pi / (240:ℕ)) - φ₂)))
      (fun j => by
        rw [mul_max_of_nonneg _ _ (by norm_num), mul_max_of_nonneg _ _ (by norm_num)]
        exact max_le_max (max_le_max (up240.le (by norm_num) u φ₁ j) (U'.le (by norm_num) u φ₂ j)) (up240.le (by norm_num) u θ j))
      (fun j => by
        rw [mul_min_of_nonneg _ _ (by norm_num)]
        exact min_le_min (low240.le (by norm_num) u φ₁ j) (low240.le (by norm_num) u φ₂ j))
    simp only [← mul_sub] at g
    have e : ∀ y : ℝ, max (10 ^ 7 * y) 0 = 10 ^ 7 * max y 0 := fun y => by
      rw [mul_max_of_nonneg _ _ (by norm_num), mul_zero]
    simp only [e, ← mul_sum] at g
    rw [← mul_div_assoc, le_div_iff₀ (by norm_num), mul_comm]; exact g

end Geometry

lemma ZL_eq : ZL = vals 480 fun _ => 0 := by decide +kernel

/-- **The centre bounds.** -/
theorem centre_bounds : CentreBounds := by
  have fr : ∀ {κ : Type} {a : E} {B : Fin 2 → E × E} {U : κ → E}, Around a B U → ∀ i, Frame (un a) (un (B i).1) (un (B i).2) :=
    fun h i => ⟨norm_un h.ne, norm_un (h.ne1 i), norm_un (h.ne2 i), inner_un (h.a1 i), inner_un (h.a2 i), inner_un (h.orth i)⟩
  have mLS : ∀ {κ : Type} [Finite κ] (a : E) (B : Fin 2 → E × E) (U : κ → E), MeasurableSet (LS a B U) := fun a B U => by
    unfold LS
    simp only [Set.ofPred_and, Set.ofPred_exists]
    exact (MeasurableSet.iUnion fun i => (measurableSet_setOfPred.2 (m_lt' _ _)).inter (measurableSet_setOfPred.2 (m_lt' _ _))).inter
      (MeasurableSet.iUnion fun k => measurableSet_setOfPred.2 (m_lt' _ _))
  -- a win of the second base in terms of its first ray only
  have second : ∀ {a b c b' c' : E} {φ : ℝ} (_ : Frame a b c) (_ : Frame a b' c')
      (_ : ∀ p : E, ⟪p, b'⟫_ℝ = ⟪p, at' b c φ⟫_ℝ) (p : E),
      ⟪p, c'⟫_ℝ ^ 2 = ⟪p, at' b c (φ + Real.pi / 2)⟫_ℝ ^ 2 := by
    intro a b c b' c' φ h h' e p
    have s1 := h'.norm_sq p
    have s2 := (h.turn φ).norm_sq p
    rw [← e] at s2; linarith
  constructor
  · intro a B U h hm
    obtain ⟨φ, hφ⟩ := exists_angle (fr h 0) (norm_un (h.ne1 1)) (inner_un (h.a1 1))
    obtain ⟨θ, hθ⟩ := exists_angle (fr h 0) (norm_un (h.neU 1)) (inner_un (h.aU 1))
    have e0 : at' (un (B 0).1) (un (B 0).2) 0 = un (B 0).1 := by simp [at']
    have e1 : at' (un (B 0).1) (un (B 0).2) (0 + Real.pi / 2) = un (B 0).2 := by simp [at']
    have := centre_le (fr h 0) (T' := fun _ => 0) (w' := fun _ => 0) continuous_const (fun _ => rfl)
      ⟨fun _ => rfl, fun k w _ _ => by simp⟩ (K := 382500)
      (all_grid (fun _ => rfl) fun d hd e he => rowC_sound ZL_eq (fun _ => by norm_num) hd.le (ten_checked d hd) he)
      0 φ θ (mLS a B U) (by
        rintro p ⟨⟨i, h1, h2⟩, k, h3⟩
        rw [share_un, share_un (v := a)] at h1 h2
        rw [share_un, share_un (v := U k)] at h3
        constructor
        · fin_cases i
          · left; rw [e0, e1]; exact ⟨h1, h2⟩
          · right; rw [← hφ, ← second (fr h 0) (fr h 1) hφ]; exact ⟨h1, h2⟩
        · fin_cases k
          · left; rw [e0]; have h3 : _ < ⟪p, un (U 0)⟫_ℝ ^ 2 := h3; rwa [hm] at h3
          · right; left; rw [← hθ]; exact h3)
    exact_mod_cast this
  · intro a B U h hm hm'
    obtain ⟨φ, hφ⟩ := exists_angle (fr h 0) (norm_un (h.ne1 1)) (inner_un (h.a1 1))
    obtain ⟨θ, hθ⟩ := exists_angle (fr h 0) (norm_un (h.neU 2)) (inner_un (h.aU 2))
    have e0 : at' (un (B 0).1) (un (B 0).2) 0 = un (B 0).1 := by simp [at']
    have e1 : at' (un (B 0).1) (un (B 0).2) (0 + Real.pi / 2) = un (B 0).2 := by simp [at']
    have cw := cont_wave
    have := centre_le (fr h 0) (T' := tab 240 upT) (w' := fun s => |wave 1 s|) (by fun_prop) wave_per up240 (K := 535000)
      (all_grid (tab_per 240 upT) fun d hd e he =>
        rowC_sound TL_eq T_small hd.le (eleven_checked d hd) he) 0 φ θ (mLS a B U) (by
        rintro p ⟨⟨i, h1, h2⟩, k, h3⟩
        rw [share_un, share_un (v := a)] at h1 h2
        rw [share_un, share_un (v := U k)] at h3
        constructor
        · fin_cases i
          · left; rw [e0, e1]; exact ⟨h1, h2⟩
          · right; rw [← hφ, ← second (fr h 0) (fr h 1) hφ]; exact ⟨h1, h2⟩
        · fin_cases k
          · left; rw [e0]; have h3 : _ < ⟪p, un (U 0)⟫_ℝ ^ 2 := h3; rwa [hm] at h3
          · right; right; refine ⟨fun _ => rfl, ?_⟩
            rw [← hφ]; have h3 : _ < ⟪p, un (U 1)⟫_ℝ ^ 2 := h3; rwa [hm'] at h3
          · right; left; rw [← hθ]; exact h3)
    exact_mod_cast this

end ReflectedRepairs
