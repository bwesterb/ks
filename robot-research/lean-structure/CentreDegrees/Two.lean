import WeightedWinners.Local

/-!
# Two bases and any number of blockers, from lists

The argument of `WeightedWinners.share_centre` for blockers with different strength factors.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace CentreDegrees

open TriangleRules (E)
open WeightedWinners
open StarBases PatternRule Polygon Mates SharedWinner

/-- One line for the factors `1000/1037`, `1000/1037`, `1`. -/
def mixOK (d : ℕ) (r : ℕ × ℕ × List ℕ) : Bool :=
  Nat.beq r.2.2.length 192 && mok fullL (fullL.drop (96 - d)) r.2.2 && tails r.1 r.2.2 192 fullA &&
    tails r.2.1 r.2.2 192 fullB &&
    Nat.ble (r.2.2.sum + (2 * r.1 + r.2.1)) (192 * 481736 + msum fullL (fullL.drop (96 - d)) r.2.2)

/-- The least heights for two bases at the distance `d`. -/
def lows (d : ℕ) : List ℕ := (List.zipWith min fullL (fullL.drop (96 - d))).take 192

/-- One line for one blocker with the table `D`. -/
def oneOK (D : List ℕ) (K d : ℕ) : Bool :=
  Nat.beq (lows d).length 192 && mok fullL (fullL.drop (96 - d)) (lows d) && tails (192 * K) (lows d) 192 D &&
    Nat.ble (lows d).sum (msum fullL (fullL.drop (96 - d)) (lows d))

/-- A certificate at one distance. -/
def Line {κ : Type} [Fintype κ] (D : κ → List ℕ) (K d : ℕ) : Prop :=
  ∃ (R : κ → ℕ) (W : List ℕ), W.length = 192 ∧ mok fullL (fullL.drop (96 - d)) W = true ∧
    (∀ k, tails (R k) W 192 (D k) = true) ∧ W.sum + ∑ k, R k ≤ 192 * K + msum fullL (fullL.drop (96 - d)) W

lemma line_mix {d : ℕ} {r : ℕ × ℕ × List ℕ} (h : mixOK d r = true) : Line ![fullA, fullA, fullB] 481736 d := by
  simp only [mixOK, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨![r.1, r.1, r.2.1], r.2.2, h1, h2, fun k => by fin_cases k; exacts [h3, h3, h4], ?_⟩
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  omega

lemma line_one {D : List ℕ} {K d : ℕ} (h : oneOK D K d = true) : Line (fun _ : Fin 1 => D) K d := by
  simp only [oneOK, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨fun _ => 192 * K, lows d, h1, h2, fun _ => h3, by simp only [Finset.univ_unique, Finset.sum_singleton]; omega⟩

section
variable {κ : Type} [Fintype κ] {D T : κ → List ℕ} {K : ℕ}

lemma cert_dist (hD : ∀ k, Lists (D k) (tab 192 (T k))) (hl : ∀ k, (D k).length = 576) {d : ℕ} (hd : d ≤ 48)
    (hr : Line D K d) : Cert 192 (fun k => tab 192 (T k)) (fun _ => univ)
      (fun j => min (tab (2 * 48) lowH j) (tab (2 * 48) lowH (j - d))) K := by
  obtain ⟨R, W, h1, h2, h3, h4⟩ := hr
  have p1 : ∀ j, tab (2 * 48) lowH (j + (192:ℕ)) = tab (2 * 48) lowH j := fun j => by
    have a := tab_per (2 * 48) lowH j
    have b := tab_per (2 * 48) lowH (j + (2 * 48 : ℕ))
    rw [← a, ← b]; congr 1; push_cast; ring
  have L2 : Lists (fullL.drop (96 - d)) fun j => tab (2 * 48) lowH (j - d) := by
    intro i hi
    rw [full_L.drop (96 - d) i hi]
    show tab (2 * 48) lowH (i + (96 - d : ℕ)) = tab (2 * 48) lowH (i - d)
    rw [← tab_per (2 * 48) lowH (i - d)]
    congr 1; push_cast [Nat.cast_sub (show d ≤ 96 by omega)]; ring
  refine cert_of_lists (n := 192) (D := D) (s0 := fun _ => 0) (c := fun _ => 192) (R := R)
    (by norm_num) (fun k => tab_per 192 (T k)) hD p1
    (fun j => by rw [show j + (192:ℕ) - (d:ℤ) = j - d + (192:ℕ) by ring]; exact p1 _) full_L L2 h1 h2
    (fun k => by simpa using h3 k) h4 fun k a _ => ?_
  refine ⟨((-a) % 192).toNat, by omega, by omega, by rw [hl]; omega, ?_⟩
  have := Int.emod_nonneg (-a) (show (192:ℤ) ≠ 0 by norm_num)
  rw [Int.toNat_of_nonneg this]; push_cast; omega

lemma cert_all (hD : ∀ k, Lists (D k) (tab 192 (T k))) (hl : ∀ k, (D k).length = 576)
    (hr : ∀ d ≤ 48, Line D K d) (b₁ b₂ : ℤ) : Cert 192 (fun k => tab 192 (T k)) (fun _ => univ)
      (fun j => min (tab (2 * 48) lowH (j - b₁)) (tab (2 * 48) lowH (j - b₂))) K := by
  have pz : ∀ (q j : ℤ), tab (2 * 48) lowH (j + q * 96) = tab (2 * 48) lowH j := by
    intro q
    induction q using Int.induction_on with
    | zero => simp
    | succ i ih => intro j; rw [← ih j, ← tab_per (2 * 48) lowH (j + (i:ℤ) * 96)]; push_cast; ring_nf
    | pred i ih => intro j; rw [← ih j, ← tab_per (2 * 48) lowH (j + (-(i:ℤ) - 1) * 96)]; push_cast; ring_nf
  have main : ∀ b₁ b₂ : ℤ, (b₂ - b₁) % 96 ≤ 48 → Cert 192 (fun k => tab 192 (T k)) (fun _ => univ)
      (fun j => min (tab (2 * 48) lowH (j - b₁)) (tab (2 * 48) lowH (j - b₂))) K := by
    intro b₁ b₂ h
    have h0 := Int.emod_nonneg (b₂ - b₁) (show (96:ℤ) ≠ 0 by norm_num)
    have hd : ((b₂ - b₁) % 96).toNat ≤ 48 := by omega
    have c := (cert_dist hD hl hd (hr _ hd)).shift (fun k => tab_per 192 (T k)) (fun j => ?_) b₁
    · have e : (fun j => min (tab (2 * 48) lowH (j - b₁)) (tab (2 * 48) lowH (j - b₁ - (((b₂ - b₁) % 96).toNat : ℤ)))) =
          fun j => min (tab (2 * 48) lowH (j - b₁)) (tab (2 * 48) lowH (j - b₂)) := by
        funext j
        congr 1
        rw [Int.toNat_of_nonneg h0, ← pz ((b₂ - b₁) / 96) (j - b₂)]
        congr 1
        have := Int.emod_add_mul_ediv (b₂ - b₁) 96
        linarith
      rw [e] at c
      simpa using c
    · have p : ∀ j, tab (2 * 48) lowH (j + (192:ℕ)) = tab (2 * 48) lowH j := fun j => by
        rw [← pz 2 j]; congr 1
      rw [p, show j + (192:ℕ) - (((b₂ - b₁) % 96).toNat : ℤ) = j - (((b₂ - b₁) % 96).toNat : ℤ) + (192:ℕ) by ring, p]
  by_cases h : (b₂ - b₁) % 96 ≤ 48
  · exact main b₁ b₂ h
  · have := main b₂ b₁ (by omega)
    simpa only [min_comm] using this

/-- **Two bases, blockers with the factors `r k`**: the share is at most `K` if the lines are correct. -/
theorem share_two [Nonempty κ] (hD : ∀ k, Lists (D k) (tab 192 (T k))) (hl : ∀ k, (D k).length = 576)
    (hr : ∀ d ≤ 48, Line D K d) {r : κ → ℝ} (r0 : ∀ k, 0 ≤ r k) (r1 : ∀ k, r k ≤ 1.04)
    (hu : ∀ k, UpTable 192 (r k) (tab 192 (T k))) {a b c : E} (h : Frame a b c) (Φ : Fin 2 → ℝ) (Θ : κ → ℝ) :
    dir.real (WLoss a b c Φ Θ r) ≤ K / 10 ^ 7 := by
  have cl := continuous_low
  refine share_of_grid r Θ h Φ
    (M := fun u => min (low (u - Φ 0)) (low (u - Φ 1))) (by fun_prop)
    (fun u => by
      rw [show u + Real.pi - Φ 0 = u - Φ 0 + Real.pi by ring, low_per',
        show u + Real.pi - Φ 1 = u - Φ 1 + Real.pi by ring, low_per'])
    (fun u i => by fin_cases i; exacts [min_le_left _ _, min_le_right _ _]) (n := 192) (K := K)
    (by norm_num) (fun u => ?_)
  have := grid_two (n := 192) (m := 48) (by norm_num) (by norm_num) r0 r1 hu
      low_L (cert_all hD hl hr) (fun k => Θ k - u) (Φ 0 - u) (Φ 1 - u)
      (B := top r fun k => Θ k - u) (fun v => Or.inr (top_att _ _ v))
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) this
  rw [top_shift, show u + j * hh 192 - Φ 0 = j * hh 192 - (Φ 0 - u) by ring,
    show u + j * hh 192 - Φ 1 = j * hh 192 - (Φ 1 - u) by ring]

end

end CentreDegrees
