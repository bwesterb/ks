import CrossedStars.Nine
import Mathlib.NumberTheory.Zsqrtd.ToReal

/-!
# Controls for 056bp47

READ THIS.  `ck_crossed`, `ck_K`: the rays of Conway and Kochen contain the configuration with `K = 16` (kernel, integers); `ck_nine`: nine of its bases have exactly 24 pairs in contact, so the bound 24 is
sharp; `y15_crossed`, `y15_K`: 25 rays over `ℤ[√2]` with `K = 15`, so the second case occurs.
-/

open scoped InnerProductSpace
open TriangleRules SevenAndThree StrongLinks Finset
open Exchange.Examples (ck z dot)

namespace CrossedStars

/-- The twelve bases in Conway and Kochen's rays. -/
def e16 : Fin 12 → Fin 3 → Fin 31 := ![![0, 15, 3], ![0, 20, 10], ![15, 7, 1], ![15, 4, 2], ![15, 5, 6], ![3, 29, 17], ![3, 14, 16], ![3, 13, 30], ![20, 9, 12], ![20, 8, 11], ![10, 19, 22], ![10, 18, 21]]

/-- A family with a test for right angles, `D i j = true` exactly at the right angles. -/
theorem crossed_of {V : Type} [DecidableEq V] {x : V → E} {D : V → V → Bool} (hx : RealRays x) (o : ∀ i j, ⟪x i, x j⟫_ℝ = 0 ↔ D i j = true) {e : Fin 12 → Fin 3 → V} (inj : ∀ i, Function.Injective (e i))
    (base : ∀ i a b, a ≠ b → D (e i a) (e i b) = true) (dif : ∀ i j, i ≠ j → ∃ a, ∀ b, e i a ≠ e j b) (hub : e 1 0 = e 0 0) (mid : ∀ i, e (wing i) 0 = centre e (star i)) : Crossed x e where
  bases := {
    rays := hx
    inj := inj
    base := fun i a b ab => (o _ _).2 (base i a b ab)
    different := fun i j ij => by
      by_contra ne
      obtain ⟨a, h⟩ := dif i j ne
      have := (Finset.ext_iff.1 ij (e i a)).1 (by simp only [StrongLinks.setOf, mem_image, mem_univ, true_and]; exact ⟨a, rfl⟩)
      simp only [StrongLinks.setOf, mem_image, mem_univ, true_and] at this
      obtain ⟨b, hb⟩ := this
      exact h b hb.symm }
  hub := hub
  mid := mid

/-- `K` by a finite check. -/
theorem K_of {V : Type} {x : V → E} {D : V → V → Bool} (o : ∀ i j, ⟪x i, x j⟫_ℝ = 0 ↔ D i j = true) (e : Fin 12 → Fin 3 → V) :
    K x e = (univ.filter fun p : Fin 10 × Fin 10 => (star p.1 < 2 ∧ 2 ≤ star p.2) ∧ ∃ a b, D (leaf e p.1 a) (leaf e p.2 b) = true).card := by
  unfold K; congr 1; ext p; simp only [mem_filter, mem_univ, true_and, Touch, o]

theorem ck_o (i j : Fin 31) : ⟪ck i, ck j⟫_ℝ = 0 ↔ decide (dot (z i) (z j) = 0) = true := (Exchange.Examples.ck_orth (i := i) (j := j)).trans decide_eq_true_iff.symm

/-- **Conway and Kochen's rays contain the four stars.** -/
theorem ck_crossed : Crossed ck e16 :=
  crossed_of ⟨Exchange.Examples.ck_isKS.ne_zero, Exchange.Examples.ck_isKS.not_parallel⟩ ck_o (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)

/-- **with `K = 16`.** -/
theorem ck_K : K ck e16 = 16 := by rw [K_of ck_o]; decide +kernel

/-- **The bound 24 on nine bases is attained**: all wings but one at `Y`. -/
theorem ck_nine : ((touching ck e16).filter fun p => p.1 ∈ ({2, 3, 4, 5, 6, 8, 9, 10, 11} : Finset (Fin 12)) ∧ p.2 ∈ ({2, 3, 4, 5, 6, 8, 9, 10, 11} : Finset (Fin 12))).card = 24 := by
  have t : (touching ck e16).filter (fun p => p.1 ∈ ({2, 3, 4, 5, 6, 8, 9, 10, 11} : Finset (Fin 12)) ∧ p.2 ∈ ({2, 3, 4, 5, 6, 8, 9, 10, 11} : Finset (Fin 12))) =
      univ.filter fun p : Fin 12 × Fin 12 => (p.1 < p.2 ∧ ¬((∃ a b, e16 p.1 a = e16 p.2 b) ∨ ∀ a b, ¬decide (dot (z (e16 p.1 a)) (z (e16 p.2 b)) = 0) = true)) ∧
        p.1 ∈ ({2, 3, 4, 5, 6, 8, 9, 10, 11} : Finset (Fin 12)) ∧ p.2 ∈ ({2, 3, 4, 5, 6, 8, 9, 10, 11} : Finset (Fin 12)) := by
    ext p; simp only [touching, Marked, Share, mem_filter, mem_univ, true_and, ne_eq, ck_o]
  rw [t]; decide +kernel

/-! ### Fifteen contacts, over `ℤ[√2]` -/

noncomputable def f2 : ℤ√2 →+* ℝ := Zsqrtd.toReal (by norm_num)
theorem f2_zero {a : ℤ√2} : f2 a = 0 ↔ a = 0 := map_eq_zero_iff f2 (Zsqrtd.toReal_injective (by norm_num) (fun n => by
  intro h
  have : n.natAbs * n.natAbs = 2 := by have := congrArg Int.natAbs h; rw [Int.natAbs_mul] at this; exact this.symm
  have b : n.natAbs ≤ 1 := by nlinarith
  interval_cases n.natAbs <;> omega))

/-- The coordinates of the 25 rays: `H X Y C D`, then the leaves. -/
def y : Fin 25 → Fin 3 → ℤ√2 := ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![-1, 1, 0],
  ![0, ⟨0, 1⟩, 1], ![0, ⟨0, 1⟩, -2], ![0, 1, ⟨0, 1⟩], ![0, ⟨0, 1⟩, -1], ![0, 1, ⟨0, 2⟩], ![0, 4, ⟨0, -1⟩],
  ![⟨0, -1⟩, 0, 1], ![⟨0, -1⟩, 0, -2], ![-1, 0, ⟨0, 1⟩], ![⟨0, -1⟩, 0, -1], ![-1, 0, ⟨0, 2⟩], ![-4, 0, ⟨0, -1⟩],
  ![-1, 1, ⟨0, 1⟩], ![-1, 1, ⟨0, -1⟩], ![-1, 1, ⟨0, 2⟩], ![-2, 2, ⟨0, -1⟩],
  ![-1, -1, ⟨0, 1⟩], ![-1, -1, ⟨0, -1⟩], ![-1, -1, ⟨0, 2⟩], ![-2, -2, ⟨0, -1⟩]]
noncomputable def y15 (i : Fin 25) : E := !₂[f2 (y i 0), f2 (y i 1), f2 (y i 2)]
def dot2 (i j : Fin 25) : ℤ√2 := y i 0 * y j 0 + y i 1 * y j 1 + y i 2 * y j 2
def e15 : Fin 12 → Fin 3 → Fin 25 := ![![0, 1, 2], ![0, 3, 4], ![1, 5, 6], ![1, 7, 8], ![1, 9, 10], ![2, 11, 12], ![2, 13, 14], ![2, 15, 16], ![3, 17, 18], ![3, 19, 20], ![4, 21, 22], ![4, 23, 24]]

theorem y15_o (i j : Fin 25) : ⟪y15 i, y15 j⟫_ℝ = 0 ↔ decide (dot2 i j = 0) = true := by
  rw [decide_eq_true_iff, ← f2_zero, inner3]; simp [y15, dot2]

theorem y15_rays : RealRays y15 := by
  have n : ∀ i, ∃ k, y i k ≠ 0 := by decide +kernel
  have p : ∀ i j, i ≠ j → y i 0 * y j 1 - y i 1 * y j 0 ≠ 0 ∨ y i 0 * y j 2 - y i 2 * y j 0 ≠ 0 ∨ y i 1 * y j 2 - y i 2 * y j 1 ≠ 0 := by decide +kernel
  have co : ∀ i k, y15 i k = f2 (y i k) := fun i k => by fin_cases k <;> rfl
  refine ⟨fun i h => ?_, fun i j ij r h => ?_⟩
  · obtain ⟨k, hk⟩ := n i
    exact hk (f2_zero.1 (by rw [← co, h]; rfl))
  · have c : ∀ k, f2 (y j k) = r * f2 (y i k) := fun k => by rw [← co, ← co, h]; rfl
    have m : ∀ k l, y i k * y j l - y i l * y j k = 0 := fun k l => f2_zero.1 (by rw [map_sub, map_mul, map_mul, c, c]; ring)
    rcases p i j ij with q | q | q <;> exact q (m _ _)

/-- **The four stars with 15 contacts exist.** -/
theorem y15_crossed : Crossed y15 e15 := crossed_of y15_rays y15_o (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
theorem y15_K : K y15 e15 = 15 := by rw [K_of y15_o]; decide +kernel

end CrossedStars
