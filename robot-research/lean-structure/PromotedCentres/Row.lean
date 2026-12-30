import PromotedCentres.Check

/-!
# Lines of a certificate

`row1`, `row2`: numbers `W ≥ min (X, Y)` and the largest sums `R` over all positions of a blocker.
-/

namespace PromotedCentres

open Finset WeightedWinners

/-- `m` blockers with the same table `D`. -/
def row1 (n K m : ℕ) (X Y D : List ℕ) (r : ℕ × List ℕ) : Bool :=
  Nat.beq r.2.length n && mok X Y r.2 && tails r.1 r.2 n D && Nat.ble (r.2.sum + m * r.1) (n * K + msum X Y r.2)

/-- `m` blockers with the table `D`, one with the table `D'`. -/
def row2 (n K m : ℕ) (X Y D D' : List ℕ) (r : ℕ × ℕ × List ℕ) : Bool :=
  Nat.beq r.2.2.length n && mok X Y r.2.2 && tails r.1 r.2.2 n D && tails r.2.1 r.2.2 n D' &&
    Nat.ble (r.2.2.sum + (m * r.1 + r.2.1)) (n * K + msum X Y r.2.2)

variable {n K m : ℕ} {X Y D D' : List ℕ} {f g t t' : ℤ → ℕ}

lemma shift_of (hn : 0 < n) (a : ℤ) : ∃ s : ℕ, 0 ≤ s ∧ s < 0 + n ∧ (n:ℤ) ∣ a + s := by
  have n0 : (0:ℤ) < n := by exact_mod_cast hn
  have h1 := Int.emod_nonneg (-a) n0.ne'
  have h2 := Int.emod_lt_of_pos (-a) n0
  refine ⟨((-a) % n).toNat, by omega, by omega, ?_⟩
  rw [Int.toNat_of_nonneg h1]
  have := Int.emod_add_mul_ediv (-a) n
  exact ⟨-(-a / n), by linarith⟩

lemma cert1 (hn : 0 < n) (hD : Lists D t) (hX : Lists X f) (hY : Lists Y g) (pt : ∀ j, t (j + n) = t j)
    (pf : ∀ j, f (j + n) = f j) (pg : ∀ j, g (j + n) = g j) (len : 2 * n ≤ D.length) {r : ℕ × List ℕ}
    (h : row1 n K m X Y D r = true) : Cert n (fun _ : Fin m => t) (fun _ => Set.univ) (fun j => min (f j) (g j)) K := by
  simp only [row1, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine cert_of_lists hn (D := fun _ => D) (s0 := fun _ => 0) (c := fun _ => n) (R := fun _ => r.1) (fun _ => pt) (fun _ => hD)
    pf pg hX hY h1 h2 (fun _ => by simpa using h3) (by simpa using h4) fun _ a _ => ?_
  obtain ⟨s, s1, s2, s3⟩ := shift_of hn a
  exact ⟨s, s1, s2, by show s + n ≤ D.length; omega, s3⟩

lemma cert2 (hn : 0 < n) (hD : Lists D t) (hD' : Lists D' t') (hX : Lists X f) (hY : Lists Y g) (pt : ∀ j, t (j + n) = t j)
    (pt' : ∀ j, t' (j + n) = t' j)
    (pf : ∀ j, f (j + n) = f j) (pg : ∀ j, g (j + n) = g j) (len : 2 * n ≤ D.length) (len' : 2 * n ≤ D'.length)
    {κ : Type} [Fintype κ] (sel : κ → Bool) (hs : ∀ a b : ℕ, ∑ k, (bif sel k then b else a) = m * a + b) {r : ℕ × ℕ × List ℕ}
    (h : row2 n K m X Y D D' r = true) :
    Cert n (fun k => bif sel k then t' else t) (fun _ => Set.univ) (fun j => min (f j) (g j)) K := by
  simp only [row2, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h3'⟩, h4⟩ := h
  refine cert_of_lists hn (D := fun k => bif sel k then D' else D) (s0 := fun _ => 0) (c := fun _ => n)
    (R := fun k => bif sel k then r.2.1 else r.1) (fun k => ?_) (fun k => ?_)
    pf pg hX hY h1 h2 (fun k => ?_) (by rw [hs]; exact h4) fun k a _ => ?_
  · cases sel k; exacts [pt, pt']
  · show Lists (bif sel k then D' else D) (bif sel k then t' else t)
    cases sel k; exacts [hD, hD']
  · show tails (bif sel k then r.2.1 else r.1) _ _ (List.drop 0 (bif sel k then D' else D)) = true
    cases sel k; exacts [h3, h3']
  · obtain ⟨s, s1, s2, s3⟩ := shift_of hn a
    refine ⟨s, s1, s2, ?_, s3⟩
    show s + n ≤ (bif sel k then D' else D).length
    cases sel k
    · show s + n ≤ D.length; omega
    · show s + n ≤ D'.length; omega

/-! ### All distances of two bases -/

/-- A table with the period `n / 2`. -/
lemma tab_half {H : List ℕ} (hf : ∀ k, WeightedWinners.fold n (k + m) = m - WeightedWinners.fold n k)
    (hf' : ∀ k, WeightedWinners.fold n k ≤ m) (hl : H.length = m + 1) (hr : H.reverse = H) (k : ℤ) :
    tab n H (k + m) = tab n H k := by
  unfold tab
  rw [hf]
  have h := hf' k
  generalize WeightedWinners.fold n k = i at *
  conv_lhs => rw [← hr]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse]; omega), List.getD_eq_getElem _ _ (by omega), List.getElem_reverse]
  congr 1; omega

/-- From the distances up to `n / 4` to all. -/
theorem all_bases {κ : Type} [Fintype κ] {T : κ → ℤ → ℕ} {L : ℤ → ℕ} {q : ℕ} (hq : 0 < q) (hn : n = 4 * q)
    (hT : ∀ k j, T k (j + n) = T k j) (hL : ∀ j, L (j + (2 * q : ℕ)) = L j)
    (hc : ∀ d ≤ q, Cert n T (fun _ => Set.univ) (fun j => min (L j) (L (j - (d : ℕ)))) K) (b₁ b₂ : ℤ) :
    Cert n T (fun _ => Set.univ) (fun j => min (L (j - b₁)) (L (j - b₂))) K := by
  have q0 : (0:ℤ) < (2 * q : ℕ) := by omega
  have pz : ∀ (z j : ℤ), L (j + z * (2 * q : ℕ)) = L j := by
    intro z
    induction z using Int.induction_on with
    | zero => simp
    | succ i ih => intro j; rw [← ih j, ← hL (j + (i:ℤ) * (2 * q : ℕ))]; push_cast; ring_nf
    | pred i ih => intro j; rw [← ih j, ← hL (j + (-(i:ℤ) - 1) * (2 * q : ℕ))]; push_cast; ring_nf
  have main : ∀ b₁ b₂ : ℤ, (b₂ - b₁) % (2 * q : ℕ) ≤ q → Cert n T (fun _ => Set.univ)
      (fun j => min (L (j - b₁)) (L (j - b₂))) K := by
    intro b₁ b₂ h
    have h0 := Int.emod_nonneg (b₂ - b₁) q0.ne'
    have p : ∀ j, L (j + n) = L j := fun j => by
      rw [← pz 2 j]; congr 1; rw [hn]; push_cast; ring
    have c := (hc ((b₂ - b₁) % (2 * q : ℕ)).toNat (by omega)).shift hT (fun j => by
      rw [p, show j + n - (((b₂ - b₁) % (2 * q : ℕ)).toNat : ℤ) = j - (((b₂ - b₁) % (2 * q : ℕ)).toNat : ℤ) + n by ring, p]) b₁
    have e : (fun j => min (L (j - b₁)) (L (j - b₁ - (((b₂ - b₁) % (2 * q : ℕ)).toNat : ℤ)))) =
        fun j => min (L (j - b₁)) (L (j - b₂)) := by
      funext j
      congr 1
      rw [Int.toNat_of_nonneg h0, ← pz ((b₂ - b₁) / (2 * q : ℕ)) (j - b₂)]
      congr 1
      have := Int.emod_add_mul_ediv (b₂ - b₁) (2 * q : ℕ)
      linarith
    rw [e] at c
    simpa using c
  by_cases h : (b₂ - b₁) % (2 * q : ℕ) ≤ q
  · exact main b₁ b₂ h
  · have h1 := Int.emod_lt_of_pos (b₂ - b₁) q0
    have h2 := Int.emod_nonneg (b₂ - b₁) q0.ne'
    have e : (b₁ - b₂) % (2 * q : ℕ) = (2 * q : ℕ) - (b₂ - b₁) % (2 * q : ℕ) := by
      have := Int.emod_add_mul_ediv (b₂ - b₁) (2 * q : ℕ)
      have e2 : b₁ - b₂ = ((2 * q : ℕ) - (b₂ - b₁) % (2 * q : ℕ)) + (2 * q : ℕ) * (-((b₂ - b₁) / (2 * q : ℕ)) - 1) := by linarith
      rw [e2, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have := main b₂ b₁ (by rw [e]; push_cast at *; omega)
    simpa only [min_comm] using this

/-! ### One base -/

/-- The shifts of `D` from `s0` on, `c` of them, contain the positions `a` with `n - a = s`. -/
lemma one_pos {s0 c R : ℕ} {W : List ℕ} (hD : Lists D t) (pt : ∀ j, t (j + n) = t j) (hW : W.length = n)
    (h : tails R W c (D.drop s0) = true) (len : s0 + c + n ≤ D.length + 1) {a : ℤ} (h1 : (s0:ℤ) ≤ n - a) (h2 : (n:ℤ) - a < s0 + c) :
    ∑ j ∈ range n, (t (j - a) - W.getD j 0) ≤ R := by
  have := part_sound hD hW h (s := (n - a).toNat) (by omega) (by omega) (by omega)
  refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) this
  rw [Int.toNat_of_nonneg (by omega), ← pt (j - a)]
  congr 2; ring

end PromotedCentres
