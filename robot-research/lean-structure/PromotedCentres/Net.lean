import PromotedCentres.Arch

/-!
# From all positions to a grid

`n` equally spaced azimuths, mesh `h = π / n`, unit `10⁻⁸`.  `UpT n G T`: the polygon through the values `T i` at `i h`
lies above `G`; `LowT n g L`: the one through `L i` lies below `g`.  `net_one`: one base and blockers at any distances;
the positions are coupled, so only the two integers next to each distance occur.  `net_two`: two bases, any distances.
-/

namespace PromotedCentres

open Finset WeightedWinners

structure UpT (n : ℕ) (G : ℝ → ℝ) (T : ℤ → ℕ) : Prop where
  per : ∀ k, T (k + n) = T k
  up : ∀ (i : ℤ) (t : ℝ), 0 ≤ t → t ≤ 1 → 10 ^ 8 * G ((i + t) * hh n) ≤ (1 - t) * T i + t * T (i + 1)

structure LowT (n : ℕ) (g : ℝ → ℝ) (L : ℤ → ℕ) : Prop where
  per : ∀ k, L (k + n) = L k
  low : ∀ (i : ℤ) (t : ℝ), 0 ≤ t → t ≤ 1 → (1 - t) * L i + t * L (i + 1) ≤ 10 ^ 8 * g ((i + t) * hh n)

variable {n : ℕ}

/-- A sum over a period does not depend on the start. -/
lemma sum_turn {f : ℤ → ℝ} (per : ∀ j, f (j + n) = f j) (b : ℤ) :
    ∑ j ∈ range n, f (j + b) = ∑ j ∈ range n, f j := by
  have one : ∀ b : ℤ, ∑ j ∈ range n, f (j + (b + 1)) = ∑ j ∈ range n, f (j + b) := by
    intro b
    have h1 := sum_range_succ (fun j : ℕ => f (j + b)) n
    have h2 := sum_range_succ' (fun j : ℕ => f (j + b)) n
    rw [h1] at h2
    have e : f ((n:ℤ) + b) = f (((0:ℕ):ℤ) + b) := by rw [add_comm, per]; simp
    rw [e] at h2
    have := add_right_cancel h2
    rw [this]
    refine sum_congr rfl fun j _ => by push_cast; ring_nf
  induction b using Int.induction_on with
  | zero => simp
  | succ k ih => rw [one, ih]
  | pred k ih => rw [← ih, ← one, sub_add_cancel]

/-- It is enough to start in the first cell. -/
lemma first_cell (hn : 0 < n) {f : ℝ → ℝ} (pf : ∀ u, f (u + Real.pi) = f u) {K : ℝ}
    (H : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∑ j ∈ range n, f ((j + x) * hh n) ≤ K) (u : ℝ) : ∑ j ∈ range n, f (u + j * hh n) ≤ K := by
  have h0 := hh_pos hn
  have hnh : (n:ℝ) * hh n = Real.pi := by unfold hh; have : (n:ℝ) ≠ 0 := by positivity
                                          field_simp
  set b := ⌊u / hh n⌋
  have f1 : (b : ℝ) ≤ u / hh n := Int.floor_le _
  have f2 : u / hh n < b + 1 := Int.lt_floor_add_one _
  have eu : u = (b + (u / hh n - b)) * hh n := by field_simp; ring
  have s := sum_turn (n := n) (f := fun j => f ((j + (u / hh n - b)) * hh n)) (fun j => by
    have : (((j + n : ℤ) : ℝ) + (u / hh n - b)) * hh n = (j + (u / hh n - b)) * hh n + Real.pi := by rw [← hnh]; push_cast; ring
    show f _ = f _
    rw [this, pf]) b
  simp only [Int.cast_natCast] at s
  refine le_trans (le_of_eq ?_) (H (u / hh n - b) (by linarith) (by linarith))
  rw [← s]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  conv_lhs => rw [eu]
  push_cast; ring

/-- **One base, blockers at the distances `δ k` (in steps).** -/
theorem net_one {κ : Type} [Fintype κ] {G : κ → ℝ → ℝ} {g : ℝ → ℝ} {T : κ → ℤ → ℕ} {L v : ℤ → ℕ}
    (hT : ∀ k, UpT n (G k) (T k)) (hL : LowT n g L) (pv : ∀ j, v (j + n) = v j) (g0 : ∀ s, 0 ≤ g s) (δ : κ → ℝ)
    {R : κ → ℤ → ℝ}
    (h1 : ∀ k, ((∑ j ∈ range n, (T k (j - ⌊δ k⌋) - (L j + v j)) : ℕ) : ℝ) ≤ R k ⌊δ k⌋)
    (h2 : ∀ k, δ k ≠ ⌊δ k⌋ → ((∑ j ∈ range n, (T k (j - (⌊δ k⌋ + 1)) - (L j + v j)) : ℕ) : ℝ) ≤ R k (⌊δ k⌋ + 1))
    {B : ℝ → ℝ} (hB : ∀ u, B u ≤ 0 ∨ ∃ k, B u ≤ G k (u - δ k * hh n)) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    ∑ j ∈ range n, (10:ℝ) ^ 8 * max (B ((j + x) * hh n) - g ((j + x) * hh n)) 0 ≤
      ((∑ j ∈ range n, v j : ℕ) : ℝ) +
        ∑ k, ((1 - (δ k - ⌊δ k⌋)) * R k ⌊δ k⌋ + (δ k - ⌊δ k⌋) * R k (⌊δ k⌋ + 1)) := by
  have x2 : 0 ≤ 1 - x := by linarith
  have low := fun j : ℕ => hL.low j x x0 x1
  have one : ∀ k : κ, ∃ Z : ℕ → ℝ, (∀ j, 0 ≤ Z j) ∧
      (∀ j : ℕ, 10 ^ 8 * G k ((j + x) * hh n - δ k * hh n) - 10 ^ 8 * g ((j + x) * hh n) ≤
        (1 - x) * v j + x * v (j + 1) + Z j) ∧
      ∑ j ∈ range n, Z j ≤ (1 - (δ k - ⌊δ k⌋)) * R k ⌊δ k⌋ + (δ k - ⌊δ k⌋) * R k (⌊δ k⌋ + 1) := by
    intro k
    have h1 := h1 k
    have h2 := h2 k
    have f1 : ((⌊δ k⌋ : ℤ) : ℝ) ≤ δ k := Int.floor_le _
    have f2 : δ k < ⌊δ k⌋ + 1 := Int.lt_floor_add_one _
    set i := ⌊δ k⌋
    set w := δ k - i with hw
    have w0 : 0 ≤ w := by linarith
    have w1 : 0 ≤ 1 - w := by linarith
    let z : ℤ → ℤ → ℝ := fun a j => ((T k (j - a) - (L j + v j) : ℕ) : ℝ)
    have z0 : ∀ a j, 0 ≤ z a j := fun a j => Nat.cast_nonneg _
    have cz : ∀ a j, (T k (j - a) : ℝ) - L j - v j ≤ z a j := fun a j => by
      have : T k (j - a) ≤ (T k (j - a) - (L j + v j)) + (L j + v j) := by omega
      have : (T k (j - a) : ℝ) ≤ ((T k (j - a) - (L j + v j) : ℕ) : ℝ) + (L j + v j) := by exact_mod_cast this
      simp only [z]; linarith
    have sz : ∀ a, ∑ j ∈ range n, z a (j + 1) = ∑ j ∈ range n, z a j := fun a =>
      sum_turn (f := z a) (fun j => by
        simp only [z]; rw [show j + n - a = j - a + n by ring, (hT k).per, hL.per, pv]) 1
    have s1 : ∑ j ∈ range n, z i j ≤ R k i := by simp only [z]; exact_mod_cast h1
    have s2 : w * ∑ j ∈ range n, z (i + 1) j ≤ w * R k (i + 1) := by
      rcases w0.eq_or_lt with h | h
      · rw [← h, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ w0
        simp only [z]; exact_mod_cast h2 (by intro e; linarith)
    have s1' := mul_le_mul_of_nonneg_left s1 w1
    rcases le_or_gt w x with hwx | hwx
    · refine ⟨fun j => (1 - x) * z i j + (x - w) * z i (j + 1) + w * z (i + 1) (j + 1), fun j => ?_, fun j => ?_, ?_⟩
      · have := mul_nonneg x2 (z0 i j); have := mul_nonneg (sub_nonneg.2 hwx) (z0 i (j + 1))
        have := mul_nonneg w0 (z0 (i + 1) (j + 1)); linarith
      · have u := (hT k).up (j - i) (x - w) (by linarith) (by linarith)
        rw [show (((j - i : ℤ) : ℝ) + (x - w)) * hh n = (j + x) * hh n - δ k * hh n by push_cast; rw [hw]; ring] at u
        have l := low j
        push_cast at l
        have c1 := mul_le_mul_of_nonneg_left (cz i j) x2
        have c2 := mul_le_mul_of_nonneg_left (cz i (j + 1)) (sub_nonneg.2 hwx)
        have c3 := mul_le_mul_of_nonneg_left (cz (i + 1) (j + 1)) w0
        rw [show (j:ℤ) + 1 - i = j - i + 1 by ring] at c2
        rw [show (j:ℤ) + 1 - (i + 1) = j - i by ring] at c3
        linarith
      · simp only [sum_add_distrib, ← mul_sum, sz]
        linarith
    · have w3 : 0 ≤ w - x := by linarith
      refine ⟨fun j => (w - x) * z (i + 1) j + (1 - w) * z i j + x * z (i + 1) (j + 1), fun j => ?_, fun j => ?_, ?_⟩
      · have := mul_nonneg w1 (z0 i j); have := mul_nonneg w3 (z0 (i + 1) j)
        have := mul_nonneg x0 (z0 (i + 1) (j + 1)); linarith
      · have u := (hT k).up (j - (i + 1)) (1 + x - w) (by linarith) (by linarith)
        rw [show (((j - (i + 1) : ℤ) : ℝ) + (1 + x - w)) * hh n = (j + x) * hh n - δ k * hh n by push_cast; rw [hw]; ring] at u
        have l := low j
        push_cast at l
        have c1 := mul_le_mul_of_nonneg_left (cz i j) w1
        have c2 := mul_le_mul_of_nonneg_left (cz (i + 1) j) w3
        have c3 := mul_le_mul_of_nonneg_left (cz (i + 1) (j + 1)) x0
        rw [show (j:ℤ) - (i + 1) + 1 = j - i by ring] at u
        rw [show (j:ℤ) + 1 - (i + 1) = j - i by ring] at c3
        linarith
      · simp only [sum_add_distrib, ← mul_sum, sz]
        linarith
  choose Z Z0 Z1 Z2 using one
  have q : ∀ j ∈ range n, 10 ^ 8 * max (B ((j + x) * hh n) - g ((j + x) * hh n)) 0 ≤
      (1 - x) * v j + x * v (j + 1) + ∑ k, Z k j := by
    intro j _
    have nn : ∀ k ∈ (univ : Finset κ), 0 ≤ Z k j := fun k _ => Z0 k j
    have s0 := sum_nonneg nn
    have v0 : 0 ≤ (1 - x) * (v j : ℝ) + x * v (j + 1) := by positivity
    rw [mul_max_of_nonneg _ _ (by norm_num), mul_zero]
    refine max_le ?_ (by linarith)
    rcases hB ((j + x) * hh n) with h | ⟨k, h⟩
    · have := g0 ((j + x) * hh n); linarith
    · have := single_le_sum nn (mem_univ k)
      have := Z1 k j
      linarith
  refine (sum_le_sum q).trans ?_
  have sv := sum_turn (n := n) (f := fun j => (v j : ℝ)) (fun j => by rw [pv]) 1
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm, sv]
  have s1 := sum_le_sum fun k (_ : k ∈ (univ : Finset κ)) => Z2 k
  push_cast
  linarith

/-! ### Two bases -/

lemma UpT.at {G : ℝ → ℝ} {T : ℤ → ℕ} (hT : UpT n G T) (hn : 0 < n) (θ : ℝ) :
    ∃ (w : ℝ) (a b : ℤ), 0 ≤ w ∧ w ≤ 1 ∧ ∀ j : ℕ, 10 ^ 8 * G (j * hh n - θ) ≤ w * T (j - a) + (1 - w) * T (j - b) := by
  have h0 := hh_pos hn
  have f1 : ((⌊θ / hh n⌋ : ℤ) : ℝ) ≤ θ / hh n := Int.floor_le _
  have f2 : θ / hh n < ⌊θ / hh n⌋ + 1 := Int.lt_floor_add_one _
  set a := ⌊θ / hh n⌋
  refine ⟨θ / hh n - a, a + 1, a, by linarith, by linarith, fun j => ?_⟩
  have := hT.up (j - (a + 1)) (1 - (θ / hh n - a)) (by linarith) (by linarith)
  rw [show (((j - (a + 1) : ℤ) : ℝ) + (1 - (θ / hh n - a))) * hh n = j * hh n - θ by push_cast; field_simp; ring,
    show (j:ℤ) - (a + 1) + 1 = j - a by ring] at this
  linarith

lemma LowT.at {g : ℝ → ℝ} {L : ℤ → ℕ} (hL : LowT n g L) (hn : 0 < n) (θ : ℝ) :
    ∃ (w : ℝ) (a b : ℤ), 0 ≤ w ∧ w ≤ 1 ∧ ∀ j : ℕ, w * L (j - a) + (1 - w) * L (j - b) ≤ 10 ^ 8 * g (j * hh n - θ) := by
  have h0 := hh_pos hn
  have f1 : ((⌊θ / hh n⌋ : ℤ) : ℝ) ≤ θ / hh n := Int.floor_le _
  have f2 : θ / hh n < ⌊θ / hh n⌋ + 1 := Int.lt_floor_add_one _
  set a := ⌊θ / hh n⌋
  refine ⟨θ / hh n - a, a + 1, a, by linarith, by linarith, fun j => ?_⟩
  have := hL.low (j - (a + 1)) (1 - (θ / hh n - a)) (by linarith) (by linarith)
  rw [show (((j - (a + 1) : ℤ) : ℝ) + (1 - (θ / hh n - a))) * hh n = j * hh n - θ by push_cast; field_simp; ring,
    show (j:ℤ) - (a + 1) + 1 = j - a by ring] at this
  linarith

/-- Weak duality at fixed grid points of the bases. -/
lemma net_dual {κ : Type} [Fintype κ] (hn : 0 < n) {G : κ → ℝ → ℝ} {T : κ → ℤ → ℕ} (hT : ∀ k, UpT n (G k) (T k))
    {M : ℤ → ℕ} {K : ℕ} (hc : Cert n T (fun _ => Set.univ) M K) (θ : κ → ℝ)
    {B : ℝ → ℝ} (hB : ∀ u, B u ≤ 0 ∨ ∃ k, B u ≤ G k (u - θ k)) :
    ∑ j ∈ range n, max ((10:ℝ) ^ 8 * B (j * hh n) - M j) 0 ≤ (n : ℝ) * K := by
  obtain ⟨v, R, -, h1, h2⟩ := hc
  have one : ∀ k : κ, ∑ j ∈ range n, max ((10:ℝ) ^ 8 * G k (j * hh n - θ k) - ((M j + v j : ℕ) : ℝ)) 0 ≤ (R k : ℝ) := by
    intro k
    obtain ⟨w, a, b, w0, w1, hw⟩ := (hT k).at hn (θ k)
    refine (sum_le_sum fun (j : ℕ) _ => pos_mix (W := M j + v j) w0 w1 (hw j)).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have a1 : (∑ j ∈ range n, ((T k (j - a) - (M j + v j) : ℕ) : ℝ)) ≤ R k := by exact_mod_cast h1 k _ trivial
    have a2 : (∑ j ∈ range n, ((T k (j - b) - (M j + v j) : ℕ) : ℝ)) ≤ R k := by exact_mod_cast h1 k _ trivial
    have := mul_le_mul_of_nonneg_left a1 w0
    have := mul_le_mul_of_nonneg_left a2 (sub_nonneg.2 w1)
    linarith
  have h2' : (∑ j ∈ range n, (v j : ℝ)) + ∑ k, (R k : ℝ) ≤ (n : ℝ) * K := by exact_mod_cast h2
  refine le_trans ?_ h2'
  refine le_trans ?_ (add_le_add le_rfl (sum_le_sum fun k _ => one k))
  rw [sum_comm, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have nn : ∀ k ∈ (univ : Finset κ), 0 ≤ max (10 ^ 8 * G k (j * hh n - θ k) - ((M j + v j : ℕ) : ℝ)) 0 :=
    fun k _ => le_max_right _ _
  have s0 := sum_nonneg nn
  refine max_le ?_ (by positivity)
  rcases hB (j * hh n) with h | ⟨k, h⟩
  · have : (0:ℝ) ≤ M j := by positivity
    have : (0:ℝ) ≤ v j := by positivity
    linarith
  · have := single_le_sum nn (mem_univ k)
    have := le_max_left (10 ^ 8 * G k (j * hh n - θ k) - ((M j + v j : ℕ) : ℝ)) 0
    push_cast at *
    linarith

/-- **Two bases.** -/
theorem net_two {κ : Type} [Fintype κ] (hn : 0 < n) {G : κ → ℝ → ℝ} {g : ℝ → ℝ} {T : κ → ℤ → ℕ} {L : ℤ → ℕ}
    (hT : ∀ k, UpT n (G k) (T k)) (hL : LowT n g L)
    {K : ℕ} (hc : ∀ b₁ b₂ : ℤ, Cert n T (fun _ => Set.univ) (fun j => min (L (j - b₁)) (L (j - b₂))) K)
    (θ : κ → ℝ) (φ₁ φ₂ : ℝ) {B : ℝ → ℝ} (hB : ∀ u, B u ≤ 0 ∨ ∃ k, B u ≤ G k (u - θ k)) :
    ∑ j ∈ range n, (10:ℝ) ^ 8 * max (B (j * hh n) - min (g (j * hh n - φ₁)) (g (j * hh n - φ₂))) 0 ≤ (n : ℝ) * K := by
  obtain ⟨w, a, a', w0, w1, hw⟩ := hL.at hn φ₁
  obtain ⟨z, b, b', z0, z1, hz⟩ := hL.at hn φ₂
  have w2 : 0 ≤ 1 - w := by linarith
  have z2 : 0 ≤ 1 - z := by linarith
  have d := fun b₁ b₂ => net_dual hn hT (hc b₁ b₂) θ hB
  set Q : ℤ → ℤ → ℕ → ℝ := fun b₁ b₂ j =>
    max (10 ^ 8 * B (j * hh n) - ((min (L (j - b₁)) (L (j - b₂)) : ℕ) : ℝ)) 0 with hQ
  have : ∀ j ∈ range n, 10 ^ 8 * max (B (j * hh n) - min (g (j * hh n - φ₁)) (g (j * hh n - φ₂))) 0 ≤
      w * z * Q a b j + w * (1 - z) * Q a b' j + (1 - w) * z * Q a' b j + (1 - w) * (1 - z) * Q a' b' j := by
    intro j _
    have h := hw j
    have h' := hz j
    have q0 : ∀ b₁ b₂, 0 ≤ Q b₁ b₂ j := fun _ _ => le_max_right _ _
    rw [mul_max_of_nonneg _ _ (by norm_num), mul_zero]
    refine max_le ?_ (by have := q0 a b; have := q0 a b'; have := q0 a' b; have := q0 a' b'; positivity)
    have g1 : ∀ b₁ b₂, 10 ^ 8 * B (j * hh n) - L (j - b₁) ≤ Q b₁ b₂ j := fun b₁ b₂ => by
      refine le_trans ?_ (le_max_left _ _)
      have : ((min (L (j - b₁)) (L (j - b₂)) : ℕ) : ℝ) ≤ L (j - b₁) := by exact_mod_cast min_le_left _ _
      linarith
    have g2 : ∀ b₁ b₂, 10 ^ 8 * B (j * hh n) - L (j - b₂) ≤ Q b₁ b₂ j := fun b₁ b₂ => by
      refine le_trans ?_ (le_max_left _ _)
      have : ((min (L (j - b₁)) (L (j - b₂)) : ℕ) : ℝ) ≤ L (j - b₂) := by exact_mod_cast min_le_right _ _
      linarith
    have c1 := mul_nonneg w0 z0
    have c2 := mul_nonneg w0 z2
    have c3 := mul_nonneg w2 z0
    have c4 := mul_nonneg w2 z2
    rcases min_choice (g (j * hh n - φ₁)) (g (j * hh n - φ₂)) with e | e <;> rw [e]
    · have x1 := mul_le_mul_of_nonneg_left (g1 a b) c1
      have x2 := mul_le_mul_of_nonneg_left (g1 a b') c2
      have x3 := mul_le_mul_of_nonneg_left (g1 a' b) c3
      have x4 := mul_le_mul_of_nonneg_left (g1 a' b') c4
      linarith
    · have x1 := mul_le_mul_of_nonneg_left (g2 a b) c1
      have x2 := mul_le_mul_of_nonneg_left (g2 a b') c2
      have x3 := mul_le_mul_of_nonneg_left (g2 a' b) c3
      have x4 := mul_le_mul_of_nonneg_left (g2 a' b') c4
      linarith
  refine (sum_le_sum this).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  have x1 := mul_le_mul_of_nonneg_left (d a b) (mul_nonneg w0 z0)
  have x2 := mul_le_mul_of_nonneg_left (d a b') (mul_nonneg w0 z2)
  have x3 := mul_le_mul_of_nonneg_left (d a' b) (mul_nonneg w2 z0)
  have x4 := mul_le_mul_of_nonneg_left (d a' b') (mul_nonneg w2 z2)
  simp only [hQ]
  linarith

end PromotedCentres
