import PromotedCentres.Row

/-!
# From checked lists to the share of a ray

`one_share`: one base; `one_const`: with a certificate `W`, `R`; `one_single`: one blocker, a bound for each distance;
`two_share`: two bases.
-/

open MeasureTheory

namespace PromotedCentres

open Finset WeightedWinners PatternRule Polygon
open TriangleRules (E)

section
variable {κ : Type} [Fintype κ] [Nonempty κ] {a b c : E} {ρ σ : ℝ} {n : ℕ}

/-- **One base with the mates at 0 and 90 degrees**, the blockers at the distances `δ k` in steps. -/
theorem one_share (fr : Frame a b c) (hn : 0 < n) {s : κ → ℝ} {T : κ → ℤ → ℕ} {L v : ℤ → ℕ}
    (hT : ∀ k, UpT n (fun u => |wave (s k) u|) (T k)) (hL : LowT n (glow ρ σ) L) (pv : ∀ j, v (j + n) = v j) (θ δ : κ → ℝ)
    (hθ : ∀ k, θ k = δ k * hh n) {R : κ → ℤ → ℝ}
    (h1 : ∀ k, ((∑ j ∈ range n, (T k (j - ⌊δ k⌋) - (L j + v j)) : ℕ) : ℝ) ≤ R k ⌊δ k⌋)
    (h2 : ∀ k, δ k ≠ ⌊δ k⌋ → ((∑ j ∈ range n, (T k (j - (⌊δ k⌋ + 1)) - (L j + v j)) : ℕ) : ℝ) ≤ R k (⌊δ k⌋ + 1))
    {K : ℝ} (hK : ((∑ j ∈ range n, v j : ℕ) : ℝ) +
        ∑ k, ((1 - (δ k - ⌊δ k⌋)) * R k ⌊δ k⌋ + (δ k - ⌊δ k⌋) * R k (⌊δ k⌋ + 1)) ≤ n * K) :
    dir.real (Loss a b c ρ σ (fun _ : Fin 1 => 0) θ s) ≤ K / 10 ^ 8 := by
  refine share_grid (M := glow ρ σ) fr (fun _ : Fin 1 => 0) (continuous_glow ρ σ) (glow_per ρ σ) (fun u i => by rw [sub_zero]) hn
    fun u => ?_
  refine first_cell (f := fun u => (10:ℝ) ^ 8 * max (top s θ u - glow ρ σ u) 0) hn (fun u => by rw [top_per, glow_per]) (fun x x0 x1 => ?_) u
  refine (net_one hT hL pv (glow_nonneg ρ σ) δ h1 h2 (B := top s θ) (fun u => Or.inr ?_) x0 x1).trans hK
  obtain ⟨k, hk⟩ := top_att s θ u
  exact ⟨k, by rw [← hθ]; exact hk⟩

/-- The integers next to a distance. -/
lemma near {δ : ℝ} {lo hi : ℤ} (h1 : (lo:ℝ) ≤ δ) (h2 : δ ≤ hi) :
    (lo ≤ ⌊δ⌋ ∧ ⌊δ⌋ ≤ hi) ∧ (δ ≠ ⌊δ⌋ → lo ≤ ⌊δ⌋ + 1 ∧ ⌊δ⌋ + 1 ≤ hi) := by
  have f1 := Int.floor_le δ
  have f2 := Int.lt_floor_add_one δ
  have a1 : lo ≤ ⌊δ⌋ := Int.le_floor.2 h1
  have a2 : ⌊δ⌋ ≤ hi := by exact_mod_cast f1.trans h2
  refine ⟨⟨a1, a2⟩, fun hne => ⟨by omega, ?_⟩⟩
  have : ((⌊δ⌋ : ℤ) : ℝ) < hi := (f1.lt_of_ne (Ne.symm hne)).trans_le h2
  have : ⌊δ⌋ < hi := by exact_mod_cast this
  omega

/-- **A certificate for one base**: the blocker `k` between `lo k` and `lo k + m` steps from the first mate. -/
theorem one_const (fr : Frame a b c) {m K : ℕ} (hn : 0 < n) {s : κ → ℝ} {T : κ → ℤ → ℕ} {L : ℤ → ℕ}
    (hT : ∀ k, UpT n (fun u => |wave (s k) u|) (T k)) (hL : LowT n (glow ρ σ) L) {D : κ → List ℕ} {X W : List ℕ}
    (hD : ∀ k, Lists (D k) (T k)) (hX : Lists X L) (hW : W.length = n) (hm : mok X X W = true) {R lo s0 : κ → ℕ}
    (hs : ∀ k, s0 k + lo k + m = n) (len : ∀ k, 2 * n ≤ (D k).length)
    (ht : ∀ k, tails (R k) W (m + 1) ((D k).drop (s0 k)) = true) (htot : W.sum + ∑ k, R k ≤ n * K + msum X X W)
    {θ : κ → ℝ} (h1 : ∀ k, lo k * hh n ≤ θ k) (h2 : ∀ k, θ k ≤ (lo k + m : ℕ) * hh n) :
    dir.real (Loss a b c ρ σ (fun _ : Fin 1 => 0) θ s) ≤ K / 10 ^ 8 := by
  have h0 := hh_pos hn
  obtain ⟨m1, m2⟩ := mok_sound W X X L L hX hX hm
  rw [hW] at m1 m2
  simp only [min_self] at m1 m2
  have md : ∀ j : ℕ, j < n → ((j:ℤ) % n).toNat = j := fun j hj => by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp
  have pos : ∀ k (i : ℤ), (lo k : ℤ) ≤ i → i ≤ (lo k + m : ℕ) →
      ∑ j ∈ range n, (T k (j - i) - (L j + (W.getD ((j:ℤ) % n).toNat 0 - L j))) ≤ R k := fun k i i1 i2 => by
    have := hs k
    have ln := len k
    refine le_trans (le_of_eq (sum_congr rfl fun j hj => ?_)) (one_pos (hD k) (hT k).per hW (ht k) (by omega) (a := i) (by omega) (by omega))
    have hj := mem_range.1 hj
    have := m1 j hj
    rw [md j hj]; congr 1; omega
  have bd := fun k => near (δ := θ k / hh n) (lo := lo k) (hi := (lo k + m : ℕ))
    (by rw [le_div_iff₀ h0]; exact_mod_cast h1 k) (by rw [div_le_iff₀ h0]; exact_mod_cast h2 k)
  refine one_share fr hn (v := fun j => W.getD (j % n).toNat 0 - L j) hT hL (fun j => by simp only [Int.add_emod_right, hL.per]) θ
    (fun k => θ k / hh n) (fun k => by field_simp) (R := fun k _ => (R k : ℝ))
    (fun k => by exact_mod_cast pos k _ (bd k).1.1 (bd k).1.2)
    (fun k hk => by exact_mod_cast pos k _ ((bd k).2 hk).1 ((bd k).2 hk).2) ?_
  have s1 : W.sum = ∑ j ∈ range n, W.getD j 0 := by
    rw [← hW]
    clear * -
    induction W with
    | nil => simp
    | cons w W ih => rw [List.sum_cons, ih, List.length_cons, sum_range_succ', add_comm]; simp
  have s2 : ∑ j ∈ range n, (W.getD ((j:ℤ) % n).toNat 0 - L j) + msum X X W = W.sum := by
    rw [m2, s1, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    have := m1 j hj
    rw [md j hj]; omega
  have e : ∀ k, (1 - (θ k / hh n - ⌊θ k / hh n⌋)) * (R k : ℝ) + (θ k / hh n - ⌊θ k / hh n⌋) * R k = R k := fun k => by ring
  simp only [e]
  exact_mod_cast (by omega : ∑ j ∈ range n, (W.getD ((j:ℤ) % n).toNat 0 - L j) + ∑ k, R k ≤ n * K)

/-- **One blocker**: a bound that depends on the distance.  `qs i` is the part of `K` left over at `i` steps. -/
theorem one_single (fr : Frame a b c) {m K : ℕ} (hm : 0 < m) (hn : n = 2 * m) {d : ℝ} {T : ℤ → ℕ} {L : ℤ → ℕ}
    (hT : UpT n (fun u => |wave d u|) T) (hL : LowT n (glow ρ σ) L) {D X qs : List ℕ}
    (hD : Lists D T) (hX : Lists X L) (hW : X.length = n) (len : 2 * n ≤ D.length) (lq : qs.length = m + 1)
    (h : singles n K X (D.drop m) qs.reverse = true) {θ : ℝ} (h1 : 0 ≤ θ) (h2 : θ ≤ Real.pi / 2) :
    ∃ (i : ℕ) (w : ℝ), i ≤ m ∧ 0 ≤ w ∧ w ≤ 1 ∧ θ = (i + w) * hh n ∧ (w ≠ 0 → i + 1 ≤ m) ∧
      dir.real (Loss a b c ρ σ (fun _ : Fin 1 => 0) (fun _ : Fin 1 => θ) fun _ => d) ≤
        (K - ((1 - w) * qs.getD i 0 + w * qs.getD (i + 1) 0)) / 10 ^ 8 := by
  have n0 : 0 < n := by omega
  have h0 := hh_pos n0
  have hmh : (m:ℝ) * hh n = Real.pi / 2 := by
    have := n_hh n0
    have e : (n:ℝ) = 2 * m := by exact_mod_cast hn
    rw [e] at this; linarith
  have bd := near (δ := θ / hh n) (lo := 0) (hi := m) (by push_cast; positivity)
    (by rw [div_le_iff₀ h0]; push_cast; rw [hmh]; exact h2)
  have pos : ∀ i : ℤ, 0 ≤ i → i ≤ m → ∑ j ∈ range n, (T (j - i) - (L j + 0)) + n * qs.getD i.toNat 0 ≤ n * K := fun i i1 i2 => by
    obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le i1
    have hp : p ≤ m := by exact_mod_cast i2
    have := singles_sound _ _ h (m - p) (by rw [List.length_reverse]; omega)
    rw [List.getElem_reverse, List.drop_drop, ssum_eq X _ _ (hD.drop (m + (m - p))) (by rw [List.length_drop]; omega), hW] at this
    have e2 : qs.getD (Int.toNat (p:ℤ)) 0 = qs[qs.length - 1 - (m - p)] := by
      rw [Int.toNat_natCast, List.getD_eq_getElem _ _ (by omega)]; congr 1; omega
    rw [e2]
    refine le_trans (le_of_eq ?_) this
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    rw [List.getD_eq_getElem _ _ (by omega), hX j (by omega), ← hT.per (j - (p:ℤ)), add_zero]
    congr 2; push_cast [Nat.cast_sub hp]; rw [hn]; push_cast; ring
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le bd.1.1
  have f1 := Int.floor_le (θ / hh n)
  have f2 := Int.lt_floor_add_one (θ / hh n)
  have p1 := pos _ bd.1.1 bd.1.2
  have pR : ∀ i : ℤ, ∑ j ∈ range n, (T (j - i) - (L j + 0)) + n * qs.getD i.toNat 0 ≤ n * K →
      ((∑ j ∈ range n, (T (j - i) - (L j + 0)) : ℕ) : ℝ) ≤ n * (K - qs.getD i.toNat 0) := fun i hi => by
    have : ((∑ j ∈ range n, (T (j - i) - (L j + 0)) : ℕ) : ℝ) + n * qs.getD i.toNat 0 ≤ n * K := by exact_mod_cast hi
    linarith
  refine ⟨p, θ / hh n - p, by have := bd.1.2; omega, ?_, ?_, ?_, fun hw => ?_, ?_⟩
  · rw [hp] at f1; exact sub_nonneg.2 (by exact_mod_cast f1)
  · rw [hp] at f2; push_cast at f2; linarith
  · field_simp; ring
  · have := (bd.2 (by rw [hp]; intro e; exact hw (by rw [e]; simp))).2; omega
  · refine one_share fr n0 (T := fun _ => T) (v := fun _ => 0) (fun _ => hT) hL (fun _ => rfl) _ (fun _ => θ / hh n) (fun k => by field_simp)
      (R := fun _ i => (n:ℝ) * (K - qs.getD i.toNat 0)) (fun k => pR _ p1) (fun k hk => pR _ (pos _ (bd.2 hk).1 (bd.2 hk).2)) ?_
    rw [hp]
    have e1 : (Int.toNat (p:ℤ)) = p := rfl
    have e2 : (Int.toNat ((p:ℤ) + 1)) = p + 1 := by omega
    rw [Fin.sum_univ_one, e1, e2]
    simp only [sum_const_zero, Int.cast_natCast]
    push_cast; apply le_of_eq; ring

/-- **Two bases.** -/
theorem two_share (fr : Frame a b c) (hn : 0 < n) {s : κ → ℝ} {T : κ → ℤ → ℕ} {L : ℤ → ℕ} {K : ℕ}
    (hT : ∀ k, UpT n (fun u => |wave (s k) u|) (T k)) (hL : LowT n (glow ρ σ) L)
    (hc : ∀ b₁ b₂ : ℤ, Cert n T (fun _ => Set.univ) (fun j => min (L (j - b₁)) (L (j - b₂))) K)
    (Φ : Fin 2 → ℝ) (θ : κ → ℝ) : dir.real (Loss a b c ρ σ Φ θ s) ≤ K / 10 ^ 8 := by
  have cg := continuous_glow ρ σ
  refine share_grid (M := fun u => min (glow ρ σ (u - Φ 0)) (glow ρ σ (u - Φ 1))) fr Φ (by fun_prop)
    (fun u => by
      rw [show u + Real.pi - Φ 0 = u - Φ 0 + Real.pi by ring, glow_per,
        show u + Real.pi - Φ 1 = u - Φ 1 + Real.pi by ring, glow_per])
    (fun u i => by fin_cases i; exacts [min_le_left _ _, min_le_right _ _]) hn fun u => ?_
  have := net_two hn hT hL hc (fun k => θ k - u) (Φ 0 - u) (Φ 1 - u) (B := top s fun k => θ k - u) (fun v => Or.inr (top_att _ _ v))
  refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) this
  rw [top_shift, show u + j * hh n - Φ 0 = j * hh n - (Φ 0 - u) by ring, show u + j * hh n - Φ 1 = j * hh n - (Φ 1 - u) by ring]

end

end PromotedCentres
