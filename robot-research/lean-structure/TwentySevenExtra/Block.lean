import TwentySevenExtra.Inside

/-!
# When `x₂, x₄, f₀` block a whole loose base (condition (1), section 3)

`gram`: three unit vectors, each orthogonal to a different member of a base: `X² + Y² + Z² + 2 |XYZ| ≤ 1` for their inner products.  `condition_one`: condition (1).
-/

open scoped InnerProductSpace

namespace TwentySevenExtra

open Classical TriangleRules
open FlatBudget (extraGraph)
open Turns (nx nx_norm nx_zero)
open Polygon (Frame)

/-- The three inner products, by the determinant test (`α`, `β`, `γ` squares of coordinates). -/
lemma gram_num {a b c d e g : ℝ} (h1 : a ^ 2 + b ^ 2 = 1) (h2 : c ^ 2 + d ^ 2 = 1) (h3 : e ^ 2 + g ^ 2 = 1) :
    (b * d) ^ 2 + (a * e) ^ 2 + (c * g) ^ 2 + 2 * |(b * d) * (a * e) * (c * g)| ≤ 1 := by
  have e1 : |(b * d) * (a * e) * (c * g)| = |b * c * e| * |a * d * g| := by rw [← abs_mul]; congr 1; ring
  have i : (b * d) ^ 2 + (a * e) ^ 2 + (c * g) ^ 2 + (b * c * e) ^ 2 + (a * d * g) ^ 2 = 1 := by
    have ha : a ^ 2 = 1 - b ^ 2 := by linarith
    have hd : d ^ 2 = 1 - c ^ 2 := by linarith
    have hg : g ^ 2 = 1 - e ^ 2 := by linarith
    simp only [mul_pow, ha, hd, hg]; ring
  have k := two_mul_le_add_sq |b * c * e| |a * d * g|
  rw [sq_abs, sq_abs] at k
  rw [e1]; linarith

/-- Unit vectors `p ⊥ a`, `q ⊥ b`, `r ⊥ c` for a base `a, b, c`. -/
lemma gram {a b c p q r : E} (h : Frame a b c) (np : ‖p‖ = 1) (nq : ‖q‖ = 1) (nr : ‖r‖ = 1) (pa : ⟪p, a⟫_ℝ = 0) (qb : ⟪q, b⟫_ℝ = 0) (rc : ⟪r, c⟫_ℝ = 0) :
    ⟪p, q⟫_ℝ ^ 2 + ⟪p, r⟫_ℝ ^ 2 + ⟪q, r⟫_ℝ ^ 2 + 2 * |⟪p, q⟫_ℝ * ⟪p, r⟫_ℝ * ⟪q, r⟫_ℝ| ≤ 1 := by
  have h1 := SharedWinner.norm_sq' h p
  have h2 := SharedWinner.norm_sq' h q
  have h3 := SharedWinner.norm_sq' h r
  rw [np, pa] at h1; rw [nq, qb] at h2; rw [nr, rc] at h3
  rw [inner_frame h p q, inner_frame h p r, inner_frame h q r, pa, qb, rc]
  have := gram_num (a := ⟪p, b⟫_ℝ) (b := ⟪p, c⟫_ℝ) (c := ⟪q, a⟫_ℝ) (d := ⟪q, c⟫_ℝ) (e := ⟪r, b⟫_ℝ) (g := ⟪r, a⟫_ℝ) (by linarith) (by linarith) (by linarith)
  simpa only [zero_mul, mul_zero, zero_add, add_zero] using this

/-- The same for the three rays in any order. -/
lemma gram_any {b0 b1 b2 : E} (h : Frame b0 b1 b2) {p : Fin 3 → E} (np : ∀ i, ‖p i‖ = 1) (σ : Fin 3 → Fin 3) (hσ : Function.Injective σ) (o : ∀ i, ⟪p i, ![b0, b1, b2] (σ i)⟫_ℝ = 0) :
    ⟪p 0, p 1⟫_ℝ ^ 2 + ⟪p 0, p 2⟫_ℝ ^ 2 + ⟪p 1, p 2⟫_ℝ ^ 2 + 2 * |⟪p 0, p 1⟫_ℝ * ⟪p 0, p 2⟫_ℝ * ⟪p 1, p 2⟫_ℝ| ≤ 1 := by
  have r1 := BlockedCandidates.frame_rot h
  have r2 := BlockedCandidates.frame_swap h
  have r3 := BlockedCandidates.frame_swap r1
  have r4 := BlockedCandidates.frame_rot r2
  have r5 := BlockedCandidates.frame_swap r4
  have o0 := o 0
  have o1 := o 1
  have o2 := o 2
  have i01 : σ 0 ≠ σ 1 := fun e => absurd (hσ e) (by decide)
  have i02 : σ 0 ≠ σ 2 := fun e => absurd (hσ e) (by decide)
  have i12 : σ 1 ≠ σ 2 := fun e => absurd (hσ e) (by decide)
  generalize σ 0 = s0 at *
  generalize σ 1 = s1 at *
  generalize σ 2 = s2 at *
  have key : ∀ {a b c : E}, Frame a b c → ⟪p 0, a⟫_ℝ = 0 → ⟪p 1, b⟫_ℝ = 0 → ⟪p 2, c⟫_ℝ = 0 → _ := fun h a b c => gram h (np 0) (np 1) (np 2) a b c
  have cases3 : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2 := by decide
  rcases cases3 s0 with rfl | rfl | rfl <;> rcases cases3 s1 with rfl | rfl | rfl <;> rcases cases3 s2 with rfl | rfl | rfl <;>
    first
    | exact absurd rfl i01
    | exact absurd rfl i02
    | exact absurd rfl i12
    | exact key h o0 o1 o2
    | exact key r1 o0 o1 o2
    | exact key r2 o0 o1 o2
    | exact key r3 o0 o1 o2
    | exact key r4 o0 o1 o2
    | exact key r5 o0 o1 o2

variable {V : Type} [Fintype V] {x : V → E} {G : SimpleGraph V} {T : Finset (Finset V)} {y f : Fin 5 → V} {u w : V} {L : Fin 6 → Finset V}

omit [Fintype V] in
lemma csq_nx (hx : IsEmbedding G x) (a b : V) : csq x a b = ⟪nx x a, nx x b⟫_ℝ ^ 2 := by
  have h1 := norm_ne_zero_iff.2 (hx.ne_zero a)
  have h2 := norm_ne_zero_iff.2 (hx.ne_zero b)
  unfold csq Turns.nx
  rw [real_inner_smul_left, real_inner_smul_right]
  field_simp

omit [Fintype V] in
/-- **Condition (1)**: if `x₂, x₄, f₀` block all three rays of one base outside the core. -/
theorem condition_one (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (C : Core T y f u w L) {j : Fin 6}
    (h : ∀ v ∈ L j, G.Adj (y 2) v ∨ G.Adj (y 4) v ∨ G.Adj (f 0) v) :
    csq x (f 0) (y 4) + csq x (f 0) (y 2) + 3 * (csq x (f 0) (y 4) * csq x (f 0) (y 2)) ≤ 1 := by
  have adj : ∀ i j, cad i j → G.Adj (ray y f u w i) (ray y f u w j) := fun i j h => cad_adj hT C h
  have hP := FlatBudget.pos_of hx
  -- `x₂ · x₄` is the product of the two others
  have fr : Frame (nx x (y 0)) (nx x (y 1)) (nx x (f 0)) := ReflectedRepairs.frame_of hP (adj 0 1 (by decide)) (adj 0 5 (by decide)) (adj 1 5 (by decide))
  have z1 : ⟪nx x (y 2), nx x (y 1)⟫_ℝ = 0 := nx_zero (hx.orth _ _ (adj 2 1 (by decide)))
  have z2 : ⟪nx x (y 4), nx x (y 0)⟫_ℝ = 0 := nx_zero (hx.orth _ _ (adj 4 0 (by decide)))
  have pr := inner_frame fr (nx x (y 2)) (nx x (y 4))
  rw [z1, z2, mul_zero, zero_mul, zero_add, zero_add] at pr
  -- the loose base and its blockers
  let s : Fin 3 → V := ![y 2, y 4, f 0]
  obtain ⟨b0, b1, b2, n01, n02, n12, e⟩ := Finset.card_eq_three.1 (hT _ (C.loose j)).card_eq
  have cl := (hT _ (C.loose j)).isClique
  let b : Fin 3 → V := ![b0, b1, b2]
  have bm : ∀ i, b i ∈ L j := fun i => by rw [e]; fin_cases i <;> simp [b]
  have bi : Function.Injective b := by
    intro i k h
    fin_cases i <;> fin_cases k <;> simp [b, n01, n02, n12, n01.symm, n02.symm, n12.symm] at h ⊢
  have sr : ∀ i, s i = ray y f u w (![2, 4, 5] i) := fun i => by fin_cases i <;> rfl
  have ex : ∀ i, ∃ k, G.Adj (s k) (b i) := fun i => by
    rcases h _ (bm i) with h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  choose τ hτ using ex
  -- one blocker each: two would make a square
  have ti : Function.Injective τ := fun i k ik => by
    by_contra n
    obtain ⟨l, li, lk⟩ : ∃ l : Fin 3, l ≠ i ∧ l ≠ k := (by decide : ∀ i k : Fin 3, ∃ l : Fin 3, l ≠ i ∧ l ≠ k) i k
    have h1 := hτ i
    have h2 := hτ k
    rw [← ik] at h2
    refine square hx h1 (cl (bm i) (bm l) fun e => li (bi e).symm) (cl (bm l) (bm k) fun e => lk (bi e)) h2.symm (fun e => ?_) fun e => n (bi e)
    refine C.apart j (![2, 4, 5] (τ i)) ?_
    rw [← sr, e]; exact bm l
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin 3 → Fin 3, ∀ i, τ (σ i) = i := ⟨fun i => ((Finite.injective_iff_surjective.1 ti) i).choose, fun i => ((Finite.injective_iff_surjective.1 ti) i).choose_spec⟩
  have fb : Frame (nx x b0) (nx x b1) (nx x b2) := ReflectedRepairs.frame_of hP (cl (bm 0) (bm 1) n01) (cl (bm 0) (bm 2) n02) (cl (bm 1) (bm 2) n12)
  have g := gram_any fb (p := fun i => nx x (s i)) (fun i => nx_norm hx.ne_zero _) σ (fun i k h => by rw [← hσ i, h, hσ k]) fun i => by
    have a := hτ (σ i)
    rw [hσ] at a
    have : ![nx x b0, nx x b1, nx x b2] (σ i) = nx x (b (σ i)) := by generalize σ i = m; fin_cases m <;> rfl
    rw [this]
    exact nx_zero (hx.orth _ _ a)
  change ⟪nx x (y 2), nx x (y 4)⟫_ℝ ^ 2 + ⟪nx x (y 2), nx x (f 0)⟫_ℝ ^ 2 + ⟪nx x (y 4), nx x (f 0)⟫_ℝ ^ 2 +
    2 * |⟪nx x (y 2), nx x (y 4)⟫_ℝ * ⟪nx x (y 2), nx x (f 0)⟫_ℝ * ⟪nx x (y 4), nx x (f 0)⟫_ℝ| ≤ 1 at g
  rw [pr] at g
  rw [csq_nx hx, csq_nx hx, real_inner_comm (nx x (y 4)), real_inner_comm (nx x (y 2))]
  generalize ⟪nx x (y 2), nx x (f 0)⟫_ℝ = P at *
  generalize ⟪nx x (y 4), nx x (f 0)⟫_ℝ = Q at *
  have : |P * Q * P * Q| = P ^ 2 * Q ^ 2 := by rw [show P * Q * P * Q = P ^ 2 * Q ^ 2 by ring]; exact abs_of_nonneg (by positivity)
  rw [this] at g
  nlinarith

end TwentySevenExtra
