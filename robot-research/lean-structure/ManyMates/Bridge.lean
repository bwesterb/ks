import ManyMates.Prog
import TangentTurns.Local

/-!
# From positions to sorted positions on the grid

Adapted from `TangentTurns.Bridge` (M43) and `TurnsHarmonic.Round` (M38).
-/

namespace ManyMates

open MeasureTheory
open scoped InnerProductSpace
open TurnsHarmonic
open TriangleRules (E)
open TangentTurns (PEmv sum_sgn pe384 pe192 pe384_tab pe_double okO tP tK tU tW)
open WeightedWinners
open Finset hiding fold

section
open StarBases PatternRule Polygon Mates
variable {κ : Type} [Fintype κ] [Nonempty κ]

/-- **The lattice theorem.**  `10⁷ P + p ≤ C` for a position, if `mass + n · P̂ ≤ n C` at all grid points next to it.
Copy of `TurnsHarmonic.lattice`, with the remark that a blocker at the azimuth `α` is rounded like the second base. -/
theorem lattice_same {n : ℕ} (hn : 0 < n) {r : κ → ℝ} {T : κ → ℤ → ℕ} {L : ℤ → ℕ} (pT : ∀ k, PE n (T k)) (pL : PE n L)
    (hT : ∀ k, Up (fun x => 10 ^ 7 * |wave (r k) (x * hh n)|) (T k)) (hL : Dn (fun x => 10 ^ 7 * low (x * hh n)) L)
    {ι : Type} [Finite ι] {f g h : E} (hF : Frame f g h) (Φ : ι → ℝ) {α : ℝ} (hΦ : ∀ i, Φ i = 0 ∨ Φ i = α) (θ : κ → ℝ)
    {p C : ℝ} {P : ℤ → (κ → ℤ) → ℝ} (hP : PenOK (α / hh n) (fun k => θ k / hh n) p P)
    (hC : ∀ (d : ℤ) (e : κ → ℤ), |(d : ℝ) - α / hh n| < 1 → (∀ k, |(e k : ℝ) - θ k / hh n| < 1) → (∀ k, θ k = α → e k = d) →
      (mass n T L d e : ℝ) + n * P d e ≤ n * C) :
    10 ^ 7 * dir.real (WLoss f g h Φ θ r) + p ≤ C := by
  have h0 := hh_pos hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have cT := continuous_top r θ
  have cl := continuous_low
  have h1 := wloss_le hF Φ θ r (B := top r θ) (M := fun u => min (low u) (low (u - α))) cT (by fun_prop) (top_per r θ)
    (fun u => by
      show min (low (u + Real.pi)) (low (u + Real.pi - α)) = min (low u) (low (u - α))
      rw [low_per', show u + Real.pi - α = u - α + Real.pi by ring, low_per'])
    (fun u i => by
      rcases hΦ i with h | h <;> rw [h]
      · rw [sub_zero]; exact min_le_left _ _
      · exact min_le_right _ _)
    (fun u k => Finset.le_sup' (fun k => |wave (r k) (u - θ k)|) (mem_univ k))
  have h2 := mean_le (f := fun u => max (top r θ u - min (low u) (low (u - α))) 0) (by fun_prop)
    (fun u => by
      simp only [top_per]; rw [low_per', show u + Real.pi - α = u - α + Real.pi by ring, low_per']) hn
    (K := (C - p) / 10 ^ 7) (fun u => ?_)
  · have := le_of_mul_le_mul_left (h1.trans h2) Real.pi_pos
    rw [le_div_iff₀ (by norm_num)] at this
    linarith
  -- one shift `u` of the grid
  set s : ℝ := -(u / hh n) with hs
  rw [mul_div_assoc', le_div_iff₀ (by norm_num), sum_mul]
  let D : ℝ → ℤ := rd (α / hh n) s
  let e : ℝ → κ → ℤ := fun U k => rd (θ k / hh n) s U
  let Z : ℕ → ℝ → ℝ := fun j U =>
    (((univ.sup fun k => T k (⌊θ k / hh n + s + U⌋ - j)) - min (L (⌊s + U⌋ - j)) (L (⌊α / hh n + s + U⌋ - j)) : ℕ) : ℝ)
  have iZ : ∀ j, IntervalIntegrable (Z j) volume 0 1 := fun j =>
    step_integrable (I := Option (Option κ)) (fun i => match i with
      | none => s
      | some none => α / hh n + s
      | some (some k) => θ k / hh n + s)
      fun v => (((univ.sup fun k => T k (v (some (some k)) - j)) - min (L (v none - j)) (L (v (some none) - j)) : ℕ) : ℝ)
  have step : ∀ j ∈ range n, max (top r θ (u + j * (Real.pi / n)) -
      min (low (u + j * (Real.pi / n))) (low (u + j * (Real.pi / n) - α))) 0 * 10 ^ 7 ≤ ∫ U in (0 : ℝ)..1, Z j U := by
    intro j _
    have hh' : Real.pi / n = hh n := rfl
    rw [hh', max_mul_of_nonneg _ _ (by norm_num), zero_mul]
    refine max_le ?_ (intervalIntegral.integral_nonneg zero_le_one fun U _ => Nat.cast_nonneg _)
    obtain ⟨k, hk⟩ := top_att r θ (u + j * hh n)
    -- the three estimates
    have i1 : IntervalIntegrable (fun U : ℝ => (T k (⌊θ k / hh n + s + U⌋ - j) : ℝ)) volume 0 1 :=
      step_integrable (fun _ : Unit => θ k / hh n + s) fun v => (T k (v () - j) : ℝ)
    have i2 : IntervalIntegrable (fun U : ℝ => (L (⌊s + U⌋ - j) : ℝ)) volume 0 1 :=
      step_integrable (fun _ : Unit => s) fun v => (L (v () - j) : ℝ)
    have i3 : IntervalIntegrable (fun U : ℝ => (L (⌊α / hh n + s + U⌋ - j) : ℝ)) volume 0 1 :=
      step_integrable (fun _ : Unit => α / hh n + s) fun v => (L (v () - j) : ℝ)
    have sh : ∀ (R : ℤ → ℝ) (y : ℝ), ∫ U in (0 : ℝ)..1, R (⌊y + U⌋ - j) = lin R (y - j) := by
      intro R y
      rw [← mean_floor]
      refine intervalIntegral.integral_congr fun U _ => ?_
      show R (⌊y + U⌋ - j) = R ⌊y - j + U⌋
      rw [show y - (j : ℝ) + U = y + U - (j : ℕ) by ring, Int.floor_sub_natCast]
    have e1 : 10 ^ 7 * |wave (r k) (u + j * hh n - θ k)| ≤ ∫ U in (0 : ℝ)..1, (T k (⌊θ k / hh n + s + U⌋ - j) : ℝ) := by
      have := hT k (θ k / hh n + s - j)
      rw [← sh] at this
      refine le_trans (le_of_eq ?_) this
      simp only
      rw [← wave_even]
      congr 3; rw [hs]; field_simp; ring
    have e2 : ∫ U in (0 : ℝ)..1, (L (⌊s + U⌋ - j) : ℝ) ≤ 10 ^ 7 * low (u + j * hh n) := by
      have := hL (s - j)
      rw [← sh] at this
      refine this.trans (le_of_eq ?_)
      simp only
      rw [← low_even]
      congr 2; rw [hs]; field_simp; ring
    have e3 : ∫ U in (0 : ℝ)..1, (L (⌊α / hh n + s + U⌋ - j) : ℝ) ≤ 10 ^ 7 * low (u + j * hh n - α) := by
      have := hL (α / hh n + s - j)
      rw [← sh] at this
      refine this.trans (le_of_eq ?_)
      simp only
      rw [← low_even]
      congr 2; rw [hs]; field_simp; ring
    have pt : ∀ (R : ℝ → ℝ), IntervalIntegrable R volume 0 1 →
        (∀ U, (T k (⌊θ k / hh n + s + U⌋ - j) : ℝ) - R U ≤ Z j U) →
        (∫ U in (0 : ℝ)..1, (T k (⌊θ k / hh n + s + U⌋ - j) : ℝ)) - ∫ U in (0 : ℝ)..1, R U ≤ ∫ U in (0 : ℝ)..1, Z j U := by
      intro R iR hR
      rw [← intervalIntegral.integral_sub i1 iR]
      exact intervalIntegral.integral_mono_on zero_le_one (i1.sub iR) (iZ j) fun U _ => hR U
    have nat : ∀ {x y z w : ℕ}, x ≤ y → w ≤ z → (x : ℝ) - z ≤ ((y - w : ℕ) : ℝ) := by
      intro x y z w hxy hwz
      have : x ≤ (y - w) + z := by omega
      rw [sub_le_iff_le_add]; exact_mod_cast this
    have ks : ∀ U : ℝ, T k (⌊θ k / hh n + s + U⌋ - j) ≤ univ.sup fun k => T k (⌊θ k / hh n + s + U⌋ - j) :=
      fun U => Finset.le_sup (f := fun k => T k (⌊θ k / hh n + s + U⌋ - j)) (mem_univ k)
    have p1 := pt _ i2 fun U => nat (ks U) (min_le_left _ _)
    have p2 := pt _ i3 fun U => nat (ks U) (min_le_right _ _)
    rcases min_choice (low (u + j * hh n)) (low (u + j * hh n - α)) with h | h <;> rw [h] <;> linarith
  refine (sum_le_sum step).trans ?_
  rw [← intervalIntegral.integral_finsetSum fun j _ => iZ j]
  have eq : ∀ U, ∑ j ∈ range n, Z j U = (mass n T L (D U) (e U) : ℝ) := by
    intro U
    simp only [Z]
    rw [← Nat.cast_sum]
    congr 1
    have := sum_shift (n := n) (f := fun j : ℤ => (univ.sup fun k => T k (e U k - j)) - min (L j) (L (D U - j)))
      (fun j => ?_) (-⌊s + U⌋)
    · unfold mass
      rw [← this]
      refine sum_congr rfl fun j _ => ?_
      congr 1
      · congr 1; funext k; congr 1; simp only [e, rd]; ring
      · congr 1
        · rw [← pL.even]; congr 1; ring
        · congr 1; simp only [D, rd]; ring
    · congr 1
      · congr 1; funext k
        rw [← (pT k).per (e U k - (j + n))]; congr 1; ring
      · rw [pL.per, ← pL.per (D U - (j + n))]; congr 2; ring
  have iM : IntervalIntegrable (fun U => (mass n T L (D U) (e U) : ℝ)) volume 0 1 :=
    pen_integrable (α / hh n) (fun k => θ k / hh n) s fun d e => (mass n T L d e : ℝ)
  have iP := pen_integrable (α / hh n) (fun k => θ k / hh n) s P
  have m1 : ∫ U in (0 : ℝ)..1, ∑ j ∈ range n, Z j U ≤ ∫ U in (0 : ℝ)..1, ((n : ℝ) * C - n * P (D U) (e U)) := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ (intervalIntegrable_const.sub (iP.const_mul _)) fun U _ => ?_
    · simp only [eq]; exact iM
    · rw [eq]
      have := hC (D U) (e U) (rd_near _ _ _) (fun k => rd_near _ _ _) fun k hk => by
        show rd _ _ _ = rd _ _ _; rw [hk]
      linarith
  refine m1.trans ?_
  rw [intervalIntegral.integral_sub intervalIntegrable_const (iP.const_mul _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul]
  have := mul_le_mul_of_nonneg_left (hP s) n0.le
  simp only [sub_zero, one_smul]
  nlinarith


end

/-! ### The sums of the checker -/

/-- The table of the point number `i`. -/
def Sem.at' (S : Sem) (N : ℕ) (cs : List ℕ) (i : ℕ) : ℤ → ℕ := if i < N then S.T0 else S.T (cs.getD (i - N) 0)

theorem mxl_ge (S : Sem) : ∀ (cs : List ℕ) (e : ℕ → ℤ) (j : ℤ), ∀ i < cs.length, S.T (cs.getD i 0) (j - e i) ≤ S.mxl cs e j
  | [], _, _, i, hi => by simp at hi
  | c :: cs, e, j, i, hi => by
      rw [Sem.mxl]
      cases i with
      | zero => exact le_max_left _ _
      | succ i => exact (mxl_ge S cs (fun i => e (i + 1)) j i (by simpa using hi)).trans (le_max_right _ _)

theorem fxl_ge (S : Sem) (j : ℤ) : ∀ (F : List ℕ), ∀ i < F.length, S.T0 (j - (F.getD i 0 : ℕ)) ≤ S.fxl F j
  | [], i, hi => by simp at hi
  | p :: F, i, hi => by
      show _ ≤ max (S.T0 (j - p)) (S.fxl F j)
      cases i with
      | zero => exact le_max_left _ _
      | succ i => exact (fxl_ge S j F i (by simpa using hi)).trans (le_max_right _ _)

theorem at_le (S : Sem) (F cs : List ℕ) (e : ℕ → ℤ) (j : ℤ) {i : ℕ} (hi : i < F.length + cs.length) :
    S.at' F.length cs i (j - Sem.pe F e i) ≤ max (S.fxl F j) (S.mxl cs e j) := by
  unfold Sem.at' Sem.pe
  by_cases h : i < F.length
  · rw [ite_eq_left h, ite_eq_left h]; exact (fxl_ge S j F i h).trans (le_max_left _ _)
  · rw [ite_eq_right h, ite_eq_right h]; exact (mxl_ge S cs e j _ (by omega)).trans (le_max_right _ _)

theorem gains_eq (D : Dat) (S : Sem) : ∀ (cs : List ℕ) (bt : ℕ), ∃ br : ℕ → ℕ, ∀ (e : ℕ → ℤ) (d : ℕ),
    Sem.Gsum D S cs bt e d = ∑ i ∈ range cs.length, S.G D (cs.getD i 0) d (br i) (e i)
  | [], _ => ⟨fun _ => 0, fun _ _ => by simp [Sem.Gsum]⟩
  | c :: cs, bt => by
      obtain ⟨br, h⟩ := gains_eq D S cs (bt / 4)
      refine ⟨fun i => match i with | 0 => bt % 4 | i + 1 => br i, fun e d => ?_⟩
      rw [Sem.Gsum, h, List.length_cons, sum_range_succ', add_comm]
      simp

theorem xs_eq (S : Sem) (F : List ℕ) (e : ℕ → ℤ) : ∀ o : List (ℕ × ℕ),
    S.Xs F e o = (o.map fun p => S.X (Sem.pe F e p.1 - Sem.pe F e p.2)).sum
  | [] => rfl
  | (i, j) :: o => by rw [Sem.Xs, xs_eq S F e o]; simp

/-! ### Mass -/

section
variable {κ : Type} [Fintype κ] {t : Task} {N : ℕ} {pt : ℕ → κ} {T : κ → ℤ → ℕ} {e : κ → ℤ} {e1 : ℕ → ℤ} {ε : ℤ}

theorem mass_le_L (hε : ε = 1 ∨ ε = -1) (hN : N = nf t.a t.sd + t.cs.length)
    (hpt : ∀ k, ∃ i < N, pt i = k) (hT : ∀ i < N, T (pt i) = t.sem.at' (nf t.a t.sd) t.cs i) (pT : ∀ k, PE 384 (T k))
    {d : ℤ} {d1 : ℕ} (he : ∀ i < N, ∃ w : ℤ, Sem.pe (fpt t.a t.sd d1) e1 i = ε * e (pt i) + 384 * w) {q : ℤ}
    (hd : (d1 : ℤ) = ε * d + 192 * q) :
    mass 384 T (tab 192 tL) d e ≤ t.sem.massL t.dat t.cs d1 e1 := by
  have pL := pe192 tL
  have pL' := pe_double pL
  have εε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  unfold mass Sem.massL
  rw [← sum_sgn (n := 384) (f := fun j : ℤ => (univ.sup fun k => T k (e k - j)) - min (tab 192 tL j) (tab 192 tL (d - j)))
    (fun j => ?_) hε]
  · refine sum_le_sum fun j _ => ?_
    refine tsub_le_tsub (Finset.sup_le fun k _ => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := hpt k
      obtain ⟨w, hw⟩ := he i hi
      refine le_trans (le_of_eq ?_) (at_le t.sem (fpt t.a t.sd d1) t.cs e1 j (i := i) (by rw [fpt_length]; exact hN ▸ hi))
      rw [fpt_length, ← hT i hi, hw, ← PEmv (pT (pt i)) (ε := -ε) (by rcases hε with rfl | rfl <;> simp) _ (-w)]
      congr 1; push_cast; linear_combination (j : ℤ) * εε
    · have e1' : tab 192 tL (ε * j) = tab 192 tL j := by
        have := PEmv pL hε j 0; rwa [mul_zero, add_zero] at this
      have e2 : tab 192 tL (d - ε * j) = tab 192 tL (j - d1) := by
        rw [hd, ← PEmv pL (ε := -ε) (by rcases hε with rfl | rfl <;> simp) (d - ε * j) (-q)]
        congr 1; push_cast; linear_combination (j : ℤ) * εε
      rw [e1', e2]
      exact le_rfl
  · congr 1
    · congr 1; funext k
      rw [← (pT k).per (e k - (j + (384 : ℕ)))]; congr 1; ring
    · rw [pL'.per, ← pL'.per (d - (j + (384 : ℕ)))]; congr 2; ring

end

end ManyMates
