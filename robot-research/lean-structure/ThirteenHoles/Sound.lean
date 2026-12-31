import ThirteenHoles.Check
import TwoHoles.Sound

/-! # The integer check of 052f: the propagation is right -/

set_option linter.deprecated false

namespace ThirteenHoles.Check
open TwoHoles.Check

/-- What geometry gives for a pentagon that meets every odd hole.  `p i = rᵢ₊₁ - eᵢ`, `q i = rᵢ₋₁ - eᵢ₋₁`; `K i = K(xᵢ, xᵢ₋₁)`, `K' i = K(xᵢ, xᵢ₊₁)`;
`u i`: number of bases through `xᵢ` with both other rays in `Fᵢ`. -/
structure SysF (r p q a f u : Fin 5 → ℕ) (t K K' : Fin 5 → ℝ) : Prop where
  t0 : ∀ i, 0 ≤ t i
  t1 : ∀ i, t i ≤ 1
  /-- (4) of 052d -/
  four : ∀ i, t i = (1 - t (i + 3)) * (1 - t (i + 2))
  big : ∀ i, 1 < K i ∧ 1 < K' i
  /-- (2) -/
  dir : ∀ i, K i ≤ ((f i - u i : ℕ) : ℝ) + a (i + 4) + a i * t i + p i * (1 - t i)
  dir' : ∀ i, K' i ≤ ((f i - u i : ℕ) : ℝ) + a i + a (i + 4) * t i + q i * (1 - t i)
  /-- (3) of 052d -/
  three : ∀ i, t i ≤ (1 - 1 / K (i + 1)) * (1 - 1 / K' (i + 4))
  /-- (1) -/
  one : ∀ i, r (i + 3) = 1 → r (i + 2) * t (i + 3) < r (i + 2) - 1 ∧
    K i ≤ ((p i + q i + a i + a (i + 4) + f i : ℕ) : ℝ) - (r (i + 2) - 1) / (r (i + 2) - 1 - r (i + 2) * t (i + 3))
  one' : ∀ i, r (i + 2) = 1 → r (i + 3) * t (i + 2) < r (i + 3) - 1 ∧
    K' i ≤ ((p i + q i + a i + a (i + 4) + f i : ℕ) : ℝ) - (r (i + 3) - 1) / (r (i + 3) - 1 - r (i + 3) * t (i + 2))
  /-- (3) -/
  both : ∀ i, K i + K' i ≤ ((p i + q i + a i + a (i + 4) + f i : ℕ) : ℝ) + (((a i + a (i + 4) : ℕ) : ℝ) - ((p i + q i : ℕ) : ℝ)) * t i +
    ((f i - 2 * u i : ℕ) : ℝ) * √(t i)

variable {r p q a f u : Fin 5 → ℕ} {t K K' : Fin 5 → ℝ}

/-- The conditions of 052d hold for every larger `f`. -/
lemma SysF.sys (h : SysF r p q a f u t K K') {g : Fin 5 → ℕ} (hg : ∀ i, f i ≤ g i) : Sys p q a g t := by
  refine ⟨h.t0, h.t1, h.four, K, K', fun i => ?_, h.three⟩
  have : ((f i - u i : ℕ) : ℝ) ≤ g i := by exact_mod_cast (Nat.sub_le _ _).trans (hg i)
  have h1 := h.dir i
  have h2 := h.dir' i
  exact ⟨(h.big i).1, (h.big i).2, by linarith, by linarith⟩

/-- (2) and (3) also hold with fewer pairs. -/
lemma SysF.weaken (h : SysF r p q a f u t K K') {v : Fin 5 → ℕ} (hv : ∀ i, v i ≤ u i) : SysF r p q a f v t K K' := by
  have e1 : ∀ i, ((f i - u i : ℕ) : ℝ) ≤ ((f i - v i : ℕ) : ℝ) := fun i => by exact_mod_cast Nat.sub_le_sub_left (hv i) _
  have e2 : ∀ i, ((f i - 2 * u i : ℕ) : ℝ) ≤ ((f i - 2 * v i : ℕ) : ℝ) := fun i => by exact_mod_cast Nat.sub_le_sub_left (Nat.mul_le_mul_left 2 (hv i)) _
  exact ⟨h.t0, h.t1, h.four, h.big, fun i => by have := h.dir i; have := e1 i; linarith, fun i => by have := h.dir' i; have := e1 i; linarith, h.three, h.one, h.one',
    fun i => by have := h.both i; have := mul_le_mul_of_nonneg_right (e2 i) (Real.sqrt_nonneg (t i)); linarith⟩

lemma SysF.le (h : SysF r p q a f u t K K') (i : Fin 5) : K i ≤ ((p i + q i + a i + a (i + 4) + f i : ℕ) : ℝ) ∧
    K' i ≤ ((p i + q i + a i + a (i + 4) + f i : ℕ) : ℝ) := by
  have : ((f i - u i : ℕ) : ℝ) ≤ f i := by exact_mod_cast Nat.sub_le _ _
  have h1 := h.dir i
  have h2 := h.dir' i
  have t0 := h.t0 i
  have t1 := h.t1 i
  have a0 : (0 : ℝ) ≤ a i := Nat.cast_nonneg _
  have a1 : (0 : ℝ) ≤ a (i + 4) := Nat.cast_nonneg _
  have p0 : (0 : ℝ) ≤ p i := Nat.cast_nonneg _
  have q0 : (0 : ℝ) ≤ q i := Nat.cast_nonneg _
  push_cast
  constructor <;> nlinarith

lemma one_le {rj rz κ L : ℕ} {K t : ℝ} (hk : K ≤ κ) (hL : (L : ℝ) ≤ 1000 * t)
    (h : rj = 1 → rz * t < rz - 1 ∧ K ≤ κ - (rz - 1) / (rz - 1 - rz * t)) : 1000 * K ≤ one rj rz κ L := by
  unfold one
  split_ifs with hj
  · obtain ⟨h1, h2⟩ := h hj
    have z0 : (0 : ℝ) ≤ rz := Nat.cast_nonneg _
    have z1 : (1 : ℝ) < rz := by nlinarith
    have z1' : 1 ≤ rz := by have : 1 < rz := by exact_mod_cast z1
                            omega
    have zL : (rz : ℝ) * L ≤ rz * (1000 * t) := mul_le_mul_of_nonneg_left hL z0
    have hle : rz * L ≤ S * (rz - 1) := by
      have : ((rz * L : ℕ) : ℝ) ≤ ((S * (rz - 1) : ℕ) : ℝ) := by push_cast [z1']; rw [cS]; linarith
      exact_mod_cast this
    have ed : ((S * (rz - 1) - rz * L : ℕ) : ℝ) = 1000 * (rz - 1) - rz * L := by push_cast [hle, z1']; rw [cS]
    rw [seq_eq]
    set d := S * (rz - 1) - rz * L with hd
    have d0 : (0 : ℝ) < d := by rw [ed]; linarith
    rw [if_neg (by rintro h0; rw [h0] at d0; simp at d0)]
    refine le_trans ?_ (sub_ge _ _)
    have q := Nat.cast_div_le (α := ℝ) (m := S * S * (rz - 1)) (n := d)
    have : ((S * S * (rz - 1) : ℕ) : ℝ) / d ≤ 1000 * ((rz - 1) / (rz - 1 - rz * t)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ d0 (by linarith)]
      push_cast [z1']; rw [cS, ed]
      have := mul_le_mul_of_nonneg_left (show 1000 * ((rz : ℝ) - 1 - rz * t) ≤ 1000 * (rz - 1) - rz * L by linarith) (show (0:ℝ) ≤ 1000 * (rz - 1) by linarith)
      linarith
    push_cast at q ⊢
    push_cast at this
    rw [cS] at *
    linarith
  · push_cast; rw [cS]; linarith

lemma low_le {Y L : ℕ} {K K' t : ℝ} (hK : 1 < K) (hK' : 1 < K') (hY : 1000 * K' ≤ Y) (hL : (L : ℝ) ≤ 1000 * t) (ht : t ≤ (1 - 1 / K) * (1 - 1 / K')) :
    (low Y L : ℝ) ≤ 1000 * K := by
  have y0 : (1000 : ℝ) < Y := by linarith
  have yS : S ≤ Y := by have : (S : ℝ) ≤ Y := by rw [cS]; linarith
                        exact_mod_cast this
  have q2 : 1000 / (Y : ℝ) ≤ 1 / K' := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have l1 : 1 / K < 1 := by rw [div_lt_one (by linarith)]; exact hK
  have l0 : 0 < 1 / K := by positivity
  have m1 : (L : ℝ) / 1000 ≤ (1 - 1 / K) * (1 - 1000 / Y) := by
    have := mul_le_mul_of_nonneg_left (show 1 - 1 / K' ≤ 1 - 1000 / (Y : ℝ) by linarith) (show 0 ≤ 1 - 1 / K by linarith)
    linarith
  have m2 : (L : ℝ) * Y ≤ (1 - 1 / K) * (1000 * (Y - 1000)) := by
    have := mul_le_mul_of_nonneg_right m1 (show (0 : ℝ) ≤ 1000 * Y by linarith)
    have e1 : (L : ℝ) / 1000 * (1000 * Y) = L * Y := by ring
    have e2 : (1 - 1 / K) * (1 - 1000 / (Y : ℝ)) * (1000 * Y) = (1 - 1 / K) * (1000 * (Y - 1000)) := by
      have : (Y : ℝ) ≠ 0 := by linarith
      field_simp
    rwa [e1, e2] at this
  have m3 : (1000 * ((Y : ℝ) - 1000)) ≤ K * (1000 * (Y - 1000) - L * Y) := by
    have := mul_le_mul_of_nonneg_left m2 (show 0 ≤ K by linarith)
    have e : K * ((1 - 1 / K) * (1000 * ((Y : ℝ) - 1000))) = (K - 1) * (1000 * (Y - 1000)) := by
      have : K ≠ 0 := by linarith
      field_simp
    rw [e] at this
    linarith
  have d1 : (0 : ℝ) < 1000 * (Y - 1000) - L * Y := by
    by_contra hn; push Not at hn
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ K by linarith) hn
    linarith
  have hle : L * Y ≤ S * (Y - S) := by
    have : ((L * Y : ℕ) : ℝ) ≤ ((S * (Y - S) : ℕ) : ℝ) := by push_cast [yS]; rw [cS]; linarith
    exact_mod_cast this
  have ed : ((S * (Y - S) - L * Y : ℕ) : ℝ) = 1000 * (Y - 1000) - L * Y := by push_cast [hle, yS]; rw [cS]
  unfold low
  rw [seq_eq]
  set d := S * (Y - S) - L * Y with hd
  have d0 : (0 : ℝ) < d := by rw [ed]; exact d1
  rw [if_neg (by rintro h0; rw [h0] at d0; simp at d0)]
  refine Nat.cast_div_le.trans ?_
  rw [div_le_iff₀ d0, ed]
  push_cast [yS]; rw [cS]; linarith

lemma sqrt_tangent {t : ℝ} (t0 : 0 ≤ t) : √t ≤ 3 / 10 + 5 / 6 * t := by
  have h := Real.sq_sqrt t0
  nlinarith [sq_nonneg (√t - 3 / 5)]

lemma up30 (x : ℕ) : (x : ℝ) ≤ 30 * ((x + 29) / 30 : ℕ) := by
  have : x ≤ 30 * ((x + 29) / 30) := by omega
  exact_mod_cast this

lemma tot_le {κ s b m L H : ℕ} {t Z : ℝ} (t0 : 0 ≤ t) (hL : (L : ℝ) ≤ 1000 * t) (hH : 1000 * t ≤ H)
    (h : Z ≤ κ + ((s : ℝ) - b) * t + m * √t) : 1000 * Z ≤ tot κ s b m L H := by
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left (sqrt_tangent t0) m0
  have key : 30 * (1000 * Z) ≤ 1000 * (30 * κ + 9 * m) + (30 * s + 25 * m - 30 * b) * (1000 * t) := by linarith
  unfold tot
  split_ifs with hs
  · refine le_of_mul_le_mul_left (le_trans ?_ (up30 _)) (by norm_num : (0:ℝ) < 30)
    push_cast [hs]; rw [cS]
    have hs' : (30 * b : ℝ) ≤ 30 * s + 25 * m := by exact_mod_cast hs
    have := mul_le_mul_of_nonneg_left hH (sub_nonneg.2 hs')
    linarith
  · refine le_of_mul_le_mul_left (le_trans ?_ (up30 _)) (by norm_num : (0:ℝ) < 30)
    refine le_trans ?_ (sub_ge _ _)
    have hs := (not_le.1 hs).le
    push_cast [hs]; rw [cS]
    have hs' : (30 * s + 25 * m : ℝ) ≤ 30 * b := by exact_mod_cast hs
    have := mul_le_mul_of_nonneg_left hL (sub_nonneg.2 hs')
    linarith

lemma ix (i : Fin 5) : i + 1 + 1 = i + 2 ∧ i + 1 + 4 = i ∧ i + 4 + 1 = i ∧ i + 4 + 4 = i + 3 := by revert i; decide

lemma imp {b c : Bool} (h : (!b || c) = true) (hb : b = true) : c = true := by subst hb; simpa using h

lemma force_elim {g : Fin 5 → ℕ} {k : (Fin 5 → ℕ) → Bool} (h : force g k = true) : ∃ g', g = g' ∧ k g' = true := ⟨g, rfl, by rwa [force_eq] at h⟩

theorem deadF_sound (h : SysF r p q a f u t K K') : ∀ n (U W L H : Fin 5 → ℕ), (∀ i, 1000 * K i ≤ U i) → (∀ i, 1000 * K' i ≤ W i) →
    (∀ i, (L i : ℝ) ≤ 1000 * t i) → (∀ i, 1000 * t i ≤ H i) → (∀ i, H i ≤ S) → deadF r p q a f u n U W L H = true → False
  | 0, _, _, _, _, _, _, _, _, _, hd => by simp [deadF] at hd
  | n + 1, U, W, L, H, hU, hW, hL, hH, hS, hd => by
    have big : ∀ X Y : Fin 5 → ℕ, (∀ i, 1000 * K i ≤ X i) → (∀ i, 1000 * K' i ≤ Y i) → (all5 fun i => S.blt (X i) && S.blt (Y i)) = true := by
      intro X Y hX hY
      rw [all5_iff]; intro i
      have k := h.big i
      have x := hX i
      have y := hY i
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq]
      constructor
      · have : (S : ℝ) < X i := by rw [cS]; linarith
        exact_mod_cast this
      · have : (S : ℝ) < Y i := by rw [cS]; linarith
        exact_mod_cast this
    rw [deadF] at hd
    obtain ⟨A, eA, hd⟩ := force_elim hd
    obtain ⟨B, eB, hd⟩ := force_elim hd
    have hA : ∀ i, 1000 * K i ≤ A i := fun i => by
      rw [← eA]; beta_reduce
      rw [Nat.cast_min, Nat.cast_min]
      refine le_min (le_min (hU i) ?_) (one_le (h.le i).1 (hL _) (h.one i))
      have := aff_le (m := p i) (a := a i) (hL i) (hH i) (hS i)
      have := h.dir i
      push_cast; rw [cS]; linarith
    have hB : ∀ i, 1000 * K' i ≤ B i := fun i => by
      rw [← eB]; beta_reduce
      rw [Nat.cast_min, Nat.cast_min]
      refine le_min (le_min (hW i) ?_) (one_le (h.le i).2 (hL _) (h.one' i))
      have := aff_le (m := q i) (a := a (i + 4)) (hL i) (hH i) (hS i)
      have := h.dir' i
      push_cast; rw [cS]; linarith
    replace hd := imp hd (big A B hA hB)
    obtain ⟨H1, eH1, hd⟩ := force_elim hd
    have h1 : ∀ i, 1000 * t i ≤ H1 i := fun i => by
      rw [← eH1]; beta_reduce
      rw [Nat.cast_min]
      exact le_min (hH i) (stepH (h.big (i + 1)).1 (h.big (i + 4)).2 (hA _) (hB _) (h.three i))
    have s1 : ∀ i, H1 i ≤ S := fun i => by rw [← eH1]; exact (min_le_left _ _).trans (hS i)
    obtain ⟨L1, eL1, hd⟩ := force_elim hd
    have h2 : ∀ i, (L1 i : ℝ) ≤ 1000 * t i := fun i => by
      rw [← eL1]; beta_reduce
      rw [Nat.cast_max]
      exact max_le (hL i) (stepL (h.four i) (h1 _) (h1 _) (s1 _) (s1 _))
    obtain ⟨H2, eH2, hd⟩ := force_elim hd
    have h3 : ∀ i, 1000 * t i ≤ H2 i := fun i => by
      rw [← eH2]; beta_reduce
      rw [Nat.cast_min]
      exact le_min (h1 i) (stepH' (h.four i) (h2 _) (h2 _) (h.t1 _) (h.t1 _))
    have s2 : ∀ i, H2 i ≤ S := fun i => by rw [← eH2]; exact (min_le_left _ _).trans (s1 i)
    have mid : (all5 fun i => (L1 i).ble (H2 i)) = true := by
      rw [all5_iff]; intro i; rw [Nat.ble_eq]
      have := (h2 i).trans (h3 i)
      exact_mod_cast this
    replace hd := imp hd mid
    obtain ⟨N, eN, hd⟩ := force_elim hd
    have hN : ∀ i, 1000 * (K i + K' i) ≤ N i := fun i => by
      rw [← eN]; exact tot_le (h.t0 i) (h2 i) (h3 i) (h.both i)
    obtain ⟨A1, eA1, hd⟩ := force_elim hd
    have hA1 : ∀ i, 1000 * K i ≤ A1 i := fun i => by
      rw [← eA1]; beta_reduce
      rw [Nat.cast_min]
      refine le_min (hA i) (le_trans ?_ (sub_ge _ _))
      have T := h.three (i + 1)
      rw [(ix i).1, (ix i).2.1, mul_comm] at T
      have := low_le (h.big i).2 (h.big (i + 2)).1 (hA (i + 2)) (h2 (i + 1)) T
      have := hN i
      linarith
    obtain ⟨B1, eB1, hd⟩ := force_elim hd
    have hB1 : ∀ i, 1000 * K' i ≤ B1 i := fun i => by
      rw [← eB1]; beta_reduce
      rw [Nat.cast_min]
      refine le_min (hB i) (le_trans ?_ (sub_ge _ _))
      have T := h.three (i + 4)
      rw [(ix i).2.2.1, (ix i).2.2.2] at T
      have := low_le (h.big i).1 (h.big (i + 3)).2 (hB (i + 3)) (h2 (i + 4)) T
      have := hN i
      linarith
    replace hd := imp hd (big A1 B1 hA1 hB1)
    exact deadF_sound h n _ _ _ _ hA1 hB1 h2 h3 s2 hd

theorem deadS_sound (h : SysF r p q a f u t K K') (hd : deadS r p q a f u = true) : False := by
  unfold deadS at hd
  rw [force_eq] at hd
  refine deadF_sound h 14 _ _ _ _ (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun _ => le_refl _) hd
  · have := (h.le i).1; rw [Nat.cast_mul, cS]; linarith
  · have := (h.le i).2; rw [Nat.cast_mul, cS]; linarith
  · have := h.t0 i; simp; linarith
  · have := h.t1 i; rw [cS]; linarith

/-- `dead` of 052d refutes a row with larger `f`. -/
theorem dead_sound' (h : SysF r p q a f u t K K') {g : Fin 5 → ℕ} (hg : ∀ i, f i ≤ g i) {n : ℕ}
    (hd : dead p q a g n (fun _ => 0) (fun _ => S) = true) : False :=
  dead_sound (h.sys hg) n _ _ (fun i => by have := h.t0 i; simp; linarith) (fun i => by have := h.t1 i; rw [cS]; linarith) (fun _ => le_refl _) hd

end ThirteenHoles.Check
