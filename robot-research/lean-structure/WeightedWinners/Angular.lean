import WeightedWinners.Rows

/-!
# The three angular bounds of math-model 026 and 026d

`share_centre`: two bases, three blockers with the factor `1000/1037`: at most `0.0437737`.
`share_pair_*`: one base, two blockers in the same quarter between the two mates.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace WeightedWinners

open TriangleRules (E)
open StarBases PatternRule Polygon Mates SharedWinner

lemma continuous_wave (r : ℝ) : Continuous (wave r) := by
  unfold wave
  exact Continuous.div (by fun_prop) (by fun_prop) fun s => (root_pos _).ne'

lemma continuous_low : Continuous low := by
  unfold low
  have := continuous_wave 1
  fun_prop

lemma wave_per (r u : ℝ) : |wave r (u + Real.pi)| = |wave r u| := by
  refine wave_congr r ?_
  rw [Real.cos_add_pi, abs_neg]

lemma low_per' (u : ℝ) : low (u + Real.pi) = low u := by
  rw [show u + Real.pi = u + Real.pi / 2 + Real.pi / 2 by ring, low_per, low_per]

/-- The strongest blocker. -/
noncomputable def top {κ : Type} [Fintype κ] [Nonempty κ] (r θ : κ → ℝ) (u : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k => |wave (r k) (u - θ k)|

section
variable {κ : Type} [Fintype κ] [Nonempty κ] (r θ : κ → ℝ)

lemma continuous_top : Continuous (top r θ) := by
  unfold top
  refine Continuous.finset_sup'_apply _ fun k _ => ?_
  exact ((continuous_wave (r k)).comp (by fun_prop)).abs

lemma top_per (u : ℝ) : top r θ (u + Real.pi) = top r θ u := by
  unfold top
  congr 1; ext k
  rw [show u + Real.pi - θ k = u - θ k + Real.pi by ring, wave_per]

lemma top_shift (u v : ℝ) : top r θ (u + v) = top r (fun k => θ k - u) v := by
  unfold top
  congr 1; ext k
  rw [show u + v - θ k = v - (θ k - u) by ring]

lemma top_att (u : ℝ) : ∃ k, top r θ u ≤ |wave (r k) (u - θ k)| := by
  obtain ⟨k, -, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun k => |wave (r k) (u - θ k)|
  exact ⟨k, h.le⟩

/-- From the grid to the share. -/
lemma share_of_grid {ι : Type} [Finite ι] {a b c : E} (h : Frame a b c) (Φ : ι → ℝ) {M : ℝ → ℝ} (cM : Continuous M)
    (pM : ∀ u, M (u + Real.pi) = M u) (hM : ∀ u i, M u ≤ low (u - Φ i)) {n K : ℕ} (hn : 0 < n)
    (H : ∀ u, ∑ j ∈ Finset.range n, (10:ℝ) ^ 7 * max (top r θ (u + j * hh n) - M (u + j * hh n)) 0 ≤ (n:ℝ) * K) :
    dir.real (WLoss a b c Φ θ r) ≤ (K:ℝ) / 10 ^ 7 := by
  have cT := continuous_top r θ
  have h1 := wloss_le h Φ θ r cT cM (top_per r θ) pM hM
    (fun u k => Finset.le_sup' (fun k => |wave (r k) (u - θ k)|) (Finset.mem_univ k))
  have h2 := mean_le (f := fun u => max (top r θ u - M u) 0) (by fun_prop)
    (fun u => by simp only [top_per, pM]) hn (K := (K:ℝ) / 10 ^ 7) (fun u => by
      have := H u
      rw [← Finset.mul_sum] at this
      unfold hh at this
      rw [mul_div_assoc', le_div_iff₀ (by norm_num), mul_comm]; exact this)
  exact le_of_mul_le_mul_left (h1.trans h2) Real.pi_pos

end

/-! ### Two bases -/

lemma cert_dist {d : ℕ} (hd : d ≤ 48) : Cert 192 (fun _ : Fin 3 => tab 192 upA) (fun _ => univ)
    (fun j => min (tab (2 * 48) lowH j) (tab (2 * 48) lowH (j - d))) 437737 := by
  obtain ⟨r, hr⟩ := rows_checked d hd
  simp only [rowOK, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hr
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hr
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
  refine cert_of_lists (n := 192) (D := fun _ => fullA) (s0 := fun _ => 0) (c := fun _ => 192) (R := fun _ => r.1)
    (by norm_num) (fun _ => tab_per 192 upA) (fun _ => full_A) p1
    (fun j => by rw [show j + (192:ℕ) - (d:ℤ) = j - d + (192:ℕ) by ring]; exact p1 _) full_L L2 h1 h2
    (fun _ => by simpa using h3) (by simpa using h4) fun _ a _ => ?_
  refine ⟨((-a) % 192).toNat, by omega, by omega, ?_, ?_⟩
  · have : fullA.length = 576 := by decide +kernel
    show _ ≤ fullA.length
    rw [this]; omega
  · have := Int.emod_nonneg (-a) (show (192:ℤ) ≠ 0 by norm_num)
    rw [Int.toNat_of_nonneg this]; push_cast; omega

lemma cert_all (b₁ b₂ : ℤ) : Cert 192 (fun _ : Fin 3 => tab 192 upA) (fun _ => univ)
    (fun j => min (tab (2 * 48) lowH (j - b₁)) (tab (2 * 48) lowH (j - b₂))) 437737 := by
  have pz : ∀ (q j : ℤ), tab (2 * 48) lowH (j + q * 96) = tab (2 * 48) lowH j := by
    intro q
    induction q using Int.induction_on with
    | zero => simp
    | succ i ih => intro j; rw [← ih j, ← tab_per (2 * 48) lowH (j + (i:ℤ) * 96)]; push_cast; ring_nf
    | pred i ih => intro j; rw [← ih j, ← tab_per (2 * 48) lowH (j + (-(i:ℤ) - 1) * 96)]; push_cast; ring_nf
  have main : ∀ b₁ b₂ : ℤ, (b₂ - b₁) % 96 ≤ 48 → Cert 192 (fun _ : Fin 3 => tab 192 upA) (fun _ => univ)
      (fun j => min (tab (2 * 48) lowH (j - b₁)) (tab (2 * 48) lowH (j - b₂))) 437737 := by
    intro b₁ b₂ h
    have h0 := Int.emod_nonneg (b₂ - b₁) (show (96:ℤ) ≠ 0 by norm_num)
    have c := (cert_dist (d := ((b₂ - b₁) % 96).toNat) (by omega)).shift (fun _ => tab_per 192 upA)
      (fun j => ?_) b₁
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

/-- **Bound 1 of 026**: a winner of one of two bases, three blockers with the factor `1000/1037`. -/
theorem share_centre {a b c : E} (h : Frame a b c) (Φ : Fin 2 → ℝ) (Θ : Fin 3 → ℝ) :
    dir.real (WLoss a b c Φ Θ fun _ => (1000 : ℝ) / 1037) ≤ 437737 / 10 ^ 7 := by
  have cl := continuous_low
  have := share_of_grid (fun _ => (1000 : ℝ) / 1037) Θ h Φ
    (M := fun u => min (low (u - Φ 0)) (low (u - Φ 1))) (by fun_prop)
    (fun u => by
      rw [show u + Real.pi - Φ 0 = u - Φ 0 + Real.pi by ring, low_per',
        show u + Real.pi - Φ 1 = u - Φ 1 + Real.pi by ring, low_per'])
    (fun u i => by fin_cases i; exacts [min_le_left _ _, min_le_right _ _]) (n := 192) (K := 437737)
    (by norm_num) (fun u => ?_)
  · exact_mod_cast this
  · have := grid_two (n := 192) (m := 48) (by norm_num) (by norm_num) (r := fun _ : Fin 3 => (1000:ℝ) / 1037)
      (fun _ => by norm_num) (fun _ => by norm_num) (T := fun _ => tab 192 upA) (fun _ => by exact_mod_cast up_A)
      low_L cert_all (fun k => Θ k - u) (Φ 0 - u) (Φ 1 - u)
      (B := top (fun _ => (1000 : ℝ) / 1037) fun k => Θ k - u) (fun v => Or.inr (top_att _ _ v))
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) this
    rw [top_shift, show u + j * hh 192 - Φ 0 = j * hh 192 - (Φ 0 - u) by ring,
      show u + j * hh 192 - Φ 1 = j * hh 192 - (Φ 1 - u) by ring]

/-! ### One base, two blockers in a quarter -/

/-- The check for one base and the blockers with the tables `D₁`, `D₂`, at the grid points from `lo` to `hi`
(counted from the mate, `lo` may be `-1`). -/
def quarterOK (D₁ D₂ : List ℕ) (hi c K : ℕ) (r : ℕ × ℕ × List ℕ) : Bool :=
  Nat.beq r.2.2.length 192 && mok fullL fullL r.2.2 && tails r.1 r.2.2 c (D₁.drop (192 - hi)) &&
    tails r.2.1 r.2.2 c (D₂.drop (192 - hi)) && Nat.ble D₁.length D₂.length && Nat.ble 576 D₁.length &&
    Nat.ble (192 - hi + c + 191) 576 && Nat.ble hi 192 &&
    Nat.ble (r.2.2.sum + (r.1 + r.2.1)) (192 * K + msum fullL fullL r.2.2)

lemma cert_quarter {D₁ D₂ : List ℕ} {hi c K : ℕ} {r : ℕ × ℕ × List ℕ} (hr : quarterOK D₁ D₂ hi c K r = true)
    {T₁ T₂ : List ℕ} (h1 : Lists D₁ (tab 192 T₁)) (h2 : Lists D₂ (tab 192 T₂)) (b : ℤ) :
    Cert 192 ![tab 192 T₁, tab 192 T₂] (fun _ => {a : ℤ | a - b ≤ hi ∧ (hi:ℤ) < a - b + c})
      (fun j => tab (2 * 48) lowH (j - b)) K := by
  simp only [quarterOK, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩ := hr
  have p1 : ∀ j, tab (2 * 48) lowH (j + (192:ℕ)) = tab (2 * 48) lowH j := fun j => by
    have a := tab_per (2 * 48) lowH j
    have b := tab_per (2 * 48) lowH (j + (2 * 48 : ℕ))
    rw [← a, ← b]; congr 1; push_cast; ring
  have pT : ∀ (k : Fin 2) (j : ℤ), (![tab 192 T₁, tab 192 T₂] : Fin 2 → ℤ → ℕ) k (j + (192:ℕ)) =
      (![tab 192 T₁, tab 192 T₂] : Fin 2 → ℤ → ℕ) k j := by
    intro k j; fin_cases k; exacts [tab_per 192 T₁ j, tab_per 192 T₂ j]
  have c0 := cert_of_lists (n := 192) (K := K) (T := ![tab 192 T₁, tab 192 T₂]) (D := ![D₁, D₂])
    (A := fun _ => {a : ℤ | a ≤ hi ∧ (hi:ℤ) < a + c})
    (s0 := fun _ => 192 - hi) (c := fun _ => c) (R := ![r.1, r.2.1]) (by norm_num) pT
    (fun k => by fin_cases k; exacts [h1, h2]) p1 p1 full_L full_L a1 a2
    (fun k => by fin_cases k; exacts [a3, a4]) (by simpa using a9) (fun k a ha => ?_)
  · have := c0.shift pT (fun j => by rw [p1]) b
    simp only [min_self] at this
    exact this
  · obtain ⟨g1, g2⟩ := ha
    refine ⟨(192 - a).toNat, by omega, by omega, ?_, by push_cast; omega⟩
    fin_cases k
    · show _ ≤ D₁.length; omega
    · show _ ≤ D₂.length; omega

/-- Two blockers in the closed quarter after the first mate. -/
theorem share_quarter {D₁ D₂ : List ℕ} {K : ℕ} {rr : ℕ × ℕ × List ℕ} (hr : quarterOK D₁ D₂ 96 97 K rr = true)
    {T₁ T₂ : List ℕ} (h1 : Lists D₁ (tab 192 T₁)) (h2 : Lists D₂ (tab 192 T₂)) {r : Fin 2 → ℝ}
    (r0 : ∀ k, 0 ≤ r k) (r1 : ∀ k, r k ≤ 1.04) (u1 : UpTable 192 (r 0) (tab 192 T₁))
    (u2 : UpTable 192 (r 1) (tab 192 T₂)) {a b c' : E} (h : Frame a b c') (φ : ℝ) (Θ : Fin 2 → ℝ)
    (hl : ∀ k, 0 ≤ Θ k - φ) (hu : ∀ k, Θ k - φ ≤ Real.pi / 2) :
    dir.real (WLoss a b c' (fun _ : Fin 1 => φ) Θ r) ≤ (K:ℝ) / 10 ^ 7 := by
  have cl := continuous_low
  have h0 := hh_pos (n := 192) (by norm_num)
  have hq : (96:ℝ) * hh 192 = Real.pi / 2 := by rw [hh192]; ring
  refine share_of_grid r Θ h (fun _ => φ) (M := fun u => low (u - φ)) (by fun_prop)
    (fun u => by rw [show u + Real.pi - φ = u - φ + Real.pi by ring, low_per'])
    (fun u i => le_rfl) (n := 192) (K := K) (by norm_num) (fun u => ?_)
  have := grid_one (n := 192) (m := 48) (by norm_num) (by norm_num) r0 r1
    (T := ![tab 192 T₁, tab 192 T₂]) (fun k => by fin_cases k; exacts [u1, u2]) low_L
    (D := fun _ => {i : ℤ | i ≤ (96:ℕ) ∧ ((96:ℕ):ℤ) < i + (97:ℕ)}) (K := K) (fun k => Θ k - u) (φ - u)
    (fun b => cert_quarter hr h1 h2 b) (fun k i i1 i2 => ?_) (B := top r fun k => Θ k - u)
    (fun v => Or.inr (top_att _ _ v))
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) this
    rw [top_shift, show u + j * hh 192 - φ = j * hh 192 - (φ - u) by ring]
  · rw [sub_sub_sub_cancel_right] at i1 i2
    have g1 : 0 ≤ (Θ k - φ) / hh 192 := div_nonneg (hl k) h0.le
    have g2 : (Θ k - φ) / hh 192 ≤ 96 := by rw [div_le_iff₀ h0, hq]; exact hu k
    have j1 : (-1:ℤ) < i := by
      have : ((-1:ℤ):ℝ) < i := by push_cast; linarith
      exact_mod_cast this
    have j2 : i < (97:ℤ) := by
      have : (i:ℝ) < ((97:ℤ):ℝ) := by push_cast; linarith
      exact_mod_cast this
    simp only [mem_ofPred_eq]
    constructor <;> push_cast <;> omega

theorem okT : quarterOK fullC fullC 96 97 213907 rowT = true := by decide +kernel
theorem okP : quarterOK fullB fullB 96 97 182032 rowP = true := by decide +kernel
theorem okW : quarterOK fullD fullB 96 97 210757 rowW = true := by decide +kernel

/-- Two unweighted blockers in a closed quarter. -/
theorem share_pair_one {a b c : E} (h : Frame a b c) (φ : ℝ) (Θ : Fin 2 → ℝ) (hl : ∀ k, 0 ≤ Θ k - φ)
    (hu : ∀ k, Θ k - φ ≤ Real.pi / 2) :
    dir.real (WLoss a b c (fun _ : Fin 1 => φ) Θ ![1, 1]) ≤ 182032 / 10 ^ 7 := by
  have := share_quarter okP full_B full_B (r := ![1, 1]) (fun k => by fin_cases k <;> simp)
    (fun k => by fin_cases k <;> norm_num) (by simpa using up_B) (by simpa using up_B) h φ Θ hl hu
  exact_mod_cast this

/-- A blocker with the factor `1.037` and an ordinary one in a closed quarter: bound 3 of 026. -/
theorem share_pair_mixed {a b c : E} (h : Frame a b c) (φ : ℝ) (Θ : Fin 2 → ℝ) (hl : ∀ k, 0 ≤ Θ k - φ)
    (hu : ∀ k, Θ k - φ ≤ Real.pi / 2) :
    dir.real (WLoss a b c (fun _ : Fin 1 => φ) Θ ![1037 / 1000, 1]) ≤ 210757 / 10 ^ 7 := by
  have := share_quarter okW full_D full_B (r := ![1037 / 1000, 1]) (fun k => by fin_cases k <;> norm_num)
    (fun k => by fin_cases k <;> norm_num) (by simpa using up_D) (by simpa using up_B) h φ Θ hl hu
  exact_mod_cast this

/-- Two blockers with the factor `40/39 = 1/0.975` in a closed quarter: the pair bound of 026d. -/
theorem share_pair_strong {a b c : E} (h : Frame a b c) (φ : ℝ) (Θ : Fin 2 → ℝ) (hl : ∀ k, 0 ≤ Θ k - φ)
    (hu : ∀ k, Θ k - φ ≤ Real.pi / 2) :
    dir.real (WLoss a b c (fun _ : Fin 1 => φ) Θ ![40 / 39, 40 / 39]) ≤ 213907 / 10 ^ 7 := by
  have := share_quarter okT full_C full_C (r := ![40 / 39, 40 / 39]) (fun k => by fin_cases k <;> norm_num)
    (fun k => by fin_cases k <;> norm_num) (by simpa using up_C) (by simpa using up_C) h φ Θ hl hu
  exact_mod_cast this

end WeightedWinners
