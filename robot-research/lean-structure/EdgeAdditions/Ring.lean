import WeightedCircle.Equal
import Mates.Area

/-!
# The neighbours of a ray of weight one, in cyclic order

`Ring x v b c ψ σ n`: the `n` neighbours of `v`, each once, at the angles `ψ 0 < ψ 1 < …` of the plane of `b, c`, continued with period `n` and turn `π`.
-/

open scoped InnerProductSpace
open Classical

namespace EdgeAdditions

open TriangleRules (E)
open Independent Polygon WeightedCircle Mates

variable {V : Type} {x : V → E} {v : V} {b c : E} {ψ : ℕ → ℝ} {σ : ℕ → V} {n : ℕ}

structure Ring (x : V → E) (v : V) (b c : E) (ψ : ℕ → ℝ) (σ : ℕ → V) (n : ℕ) : Prop where
  frame : Frame (‖x v‖⁻¹ • x v) b c
  strict : StrictMono ψ
  turn : ∀ j, ψ (j + n) = ψ j + Real.pi
  per : ∀ j, σ (j + n) = σ j
  place : ∀ j, ∃ s : ℝ, s ≠ 0 ∧ x (σ j) = s • at' b c (ψ j)
  all : ∀ u, ⟪x v, x u⟫_ℝ = 0 → ∃ j < n, σ j = u
  inj : ∀ i < n, ∀ j < n, σ i = σ j → i = j

theorem at_pi (b c : E) (t : ℝ) : at' b c (t + Real.pi) = -at' b c t := by
  unfold at'; rw [Real.cos_add_pi, Real.sin_add_pi]; module

theorem at_nat (b c : E) (t : ℝ) (k : ℕ) : ∃ s : ℝ, s ≠ 0 ∧ at' b c (t + k * Real.pi) = s • at' b c t := by
  induction k with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ k ih =>
    obtain ⟨s, s0, h⟩ := ih
    refine ⟨-s, neg_ne_zero.2 s0, ?_⟩
    rw [show t + ((k + 1 : ℕ) : ℝ) * Real.pi = t + k * Real.pi + Real.pi by push_cast; ring, at_pi, h, neg_smul]

theorem Ring.pos (R : Ring x v b c ψ σ n) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; have := R.turn 0; simp only [add_zero] at this; linarith [Real.pi_pos]
  · exact h

/-- Any entry may be the first one. -/
theorem Ring.shift (R : Ring x v b c ψ σ n) (k : ℕ) : Ring x v b c (fun j => ψ (k + j)) (fun j => σ (k + j)) n := by
  have np := R.pos
  have pm : ∀ j, σ j = σ (j % n) := fun j => (Function.Periodic.map_mod_nat (f := σ) R.per j).symm
  refine ⟨R.frame, fun i j h => R.strict (by omega), fun j => by rw [← add_assoc]; exact R.turn (k + j), fun j => by rw [← add_assoc]; exact R.per (k + j), fun j => R.place _, fun u o => ?_, fun i hi j hj h => ?_⟩
  · obtain ⟨j, hj, e⟩ := R.all u o
    refine ⟨(j + n - k % n) % n, Nat.mod_lt _ np, ?_⟩
    rw [pm, ← e]; congr 1
    have h1 := Nat.mod_lt k np
    rw [Nat.add_mod_mod, Nat.add_mod, ← Nat.add_mod_mod, Nat.mod_mod]
    rw [show k % n + (j + n - k % n) % n = k % n + (j + n - k % n) % n from rfl, Nat.add_mod_mod, show k % n + (j + n - k % n) = j + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · rw [pm (k + i), pm (k + j)] at h
    have h := R.inj _ (Nat.mod_lt _ np) _ (Nat.mod_lt _ np) h
    have h : i ≡ j [MOD n] := Nat.ModEq.add_left_cancel' k h
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h

/-- **The list of 077f at a ray of weight one is such a ring.** -/
theorem ring_of_list [Fintype V] (hx : BowTies.IsRays x) {w : V → ℕ} (w1 : w v = 1) (wp : ∀ u, 1 ≤ w u) (C : CircleList x w v b c ψ σ) (n0 : len x w v ≠ 0) :
    Ring x v b c ψ (fun j => σ (j % len x w v)) (len x w v) := by
  have hπ := Real.pi_pos
  have T := C.turn n0
  set n := len x w v with hn
  have np := Nat.pos_of_ne_zero n0
  have t1 : ∀ y ∈ nbrs x v, ((Finset.range n).filter fun j => σ j = y).card = 1 := fun y hy => by rw [C.times y hy, w1, min_eq_left (wp y)]
  have F := C.frame
  have nv : ‖x v‖ ≠ 0 := norm_ne_zero_iff.2 (hx.1 v)
  have nb : ∀ j < n, σ j ∈ nbrs x v := by
    intro j hj
    obtain ⟨s, s0, e⟩ := C.place j hj
    have ab := F.ab; have ac := F.ac
    rw [real_inner_smul_left] at ab ac
    have ab := (mul_eq_zero.1 ab).resolve_left (inv_ne_zero nv)
    have ac := (mul_eq_zero.1 ac).resolve_left (inv_ne_zero nv)
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [e, real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, ab, ac]; simp
  have inj : ∀ i < n, ∀ j < n, σ i = σ j → i = j := fun i hi j hj h =>
    Finset.card_le_one.1 (t1 _ (nb j hj)).le i (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, h⟩) j (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, rfl⟩)
  have tk : ∀ j k : ℕ, ψ (j + n * k) = ψ j + k * Real.pi := by
    intro j k
    induction k with
    | zero => simp
    | succ k ih => rw [show j + n * (k + 1) = j + n * k + n by ring, T.turn, ih]; push_cast; ring
  have pl : ∀ j, ∃ s : ℝ, s ≠ 0 ∧ x (σ (j % n)) = s • at' b c (ψ j) := by
    intro j
    obtain ⟨s, s0, e⟩ := C.place (j % n) (Nat.mod_lt _ np)
    obtain ⟨r, r0, h⟩ := at_nat b c (ψ (j % n)) (j / n)
    rw [← tk, Nat.mod_add_div] at h
    refine ⟨s * r⁻¹, mul_ne_zero s0 (inv_ne_zero r0), ?_⟩
    rw [h, smul_smul, mul_assoc, inv_mul_cancel₀ r0, mul_one]; exact e
  have par : ∀ i j, ψ i = ψ j → σ (i % n) = σ (j % n) := by
    intro i j h
    by_contra ne
    obtain ⟨s, s0, e⟩ := pl i
    obtain ⟨r, r0, e'⟩ := pl j
    refine hx.2 _ _ ne (r * s⁻¹) ?_
    rw [e, e', h, smul_smul, mul_assoc, inv_mul_cancel₀ s0, mul_one]
  refine ⟨F, strictMono_nat_of_lt_succ fun j => lt_of_le_of_ne (T.mono (Nat.le_succ j)) fun h => ?_, T.turn, fun j => by simp, pl, fun u o => ?_, fun i hi j hj h => ?_⟩
  · have p := par _ _ h
    have q := inj _ (Nat.mod_lt _ np) _ (Nat.mod_lt _ np) p
    have n1 : n = 1 := by
      have h1 := Nat.div_add_mod j n
      have h2 := Nat.div_add_mod (j + 1) n
      have h3 : n * ((j + 1) / n) = n * (j / n) + 1 := by omega
      have h4 : n ∣ 1 := (Nat.dvd_add_right (Dvd.intro _ rfl)).1 (Dvd.intro _ h3)
      exact Nat.dvd_one.1 h4
    have := T.turn j
    rw [n1] at this; linarith
  · obtain ⟨j, hj⟩ := Finset.card_pos.1 (by rw [t1 u (Finset.mem_filter.2 ⟨Finset.mem_univ _, o⟩)]; norm_num)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
    have h1 := Finset.mem_range.1 h1
    exact ⟨j, h1, by rw [Nat.mod_eq_of_lt h1]; exact h2⟩
  · simp only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
    exact inj i hi j hj h

/-- The pole `p` is in the gap `i` of the ring. -/
def In (b c : E) (ψ : ℕ → ℝ) (i : ℕ) (p : E) : Prop :=
  ∃ r θ : ℝ, r ≠ 0 ∧ ψ i < θ ∧ θ < ψ (i + 1) ∧ ⟪p, b⟫_ℝ = r * Real.cos θ ∧ ⟪p, c⟫_ℝ = r * Real.sin θ

/-- A pole is in at most one gap. -/
theorem Ring.unique (R : Ring x v b c ψ σ n) {i j : ℕ} (hi : i < n) (hj : j < n) {p : E} (h1 : In b c ψ i p) (h2 : In b c ψ j p) : i = j := by
  have hπ := Real.pi_pos
  by_contra ne
  wlog lt : i < j generalizing i j
  · exact this hj hi h2 h1 (Ne.symm ne) (by omega)
  obtain ⟨r, θ, r0, a1, a2, e1, e2⟩ := h1
  obtain ⟨s, η, s0, b1, b2, f1, f2⟩ := h2
  have m1 : ψ (i + 1) ≤ ψ j := R.strict.monotone (by omega)
  have m2 : ψ (j + 1) ≤ ψ (i + n) := R.strict.monotone (by omega)
  rw [R.turn] at m2
  have z : r * s * Real.sin (η - θ) = 0 := by
    rw [Real.sin_sub]
    have h1 := e1.symm.trans f1
    have h2 := e2.symm.trans f2
    linear_combination r * Real.sin θ * h1 - r * Real.cos θ * h2
  have : 0 < Real.sin (η - θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  exact (mul_ne_zero (mul_ne_zero r0 s0) this.ne') z

end EdgeAdditions
