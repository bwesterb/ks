import FiveLoose.Main
import OneException.Examples

/-!
# Controls

* `not_pick_fifth`: `Pick 3 (1/5)` is false (two rays and three bases of the 31 rays of Conway and Kochen); `Pick 3 (1/4)` is `pick_three`.
* `not_pick_zero`: without a bound on the angle even no base is too many.
* `five_blocked`: two choices per base do not suffice for five bases (`two_choices` is for four): seven right angles, at most one between
  two bases, no ring, every choice hits one.
* `model_exists`: the notion `Refuted` is not empty talk: for a list without conditions the empty graph is not refuted.
* `list_met`: the conclusion of `twoExtra30` holds for the 31 rays of Conway and Kochen (from `OneException.Examples.met`).
No instance of `Setup` with at most 30 rays is known.
-/

open Classical
open TriangleRules Exchange Cutting Exchange.Examples SharedDegree OneException FiveLoose.Search

namespace FiveLoose.Examples

theorem cosSq_30_0 : cosSq ck 30 0 = 1 / 5 := by
  unfold cosSq ck
  rw [norm_vec, norm_vec, inner_vec, show dot (z 30) (z 0) = 1 by decide +kernel, show dot (z 30) (z 30) = 5 by decide +kernel,
    show dot (z 0) (z 0) = 1 by decide +kernel]
  norm_num

/-- Every choice from the three bases is blocked. -/
theorem blocked_tab : ∀ a ∈ [2, 4, 15], ∀ b ∈ [8, 11, 20], ∀ c ∈ [10, 18, 21], ∃ u ∈ [30, 0, a, b, c], ∃ v ∈ [30, 0, a, b, c],
    u ≠ v ∧ dot (z u) (z v) = 0 := by decide +kernel

theorem not_pick_fifth : ¬Pick 3 (1 / 5) := fun H => by
  have b1 : IsBase ck {2, 4, 15} := Cutting.Examples.ck_base (by decide +kernel)
  have b2 : IsBase ck {8, 11, 20} := Cutting.Examples.ck_base (by decide +kernel)
  have b3 : IsBase ck {10, 18, 21} := Cutting.Examples.ck_base (by decide +kernel)
  obtain ⟨c, h1, h2, h3, h4⟩ := H ck {{2, 4, 15}, {8, 11, 20}, {10, 18, 21}} 30 0 ⟨ck_isKS.ne_zero, ck_isKS.not_parallel⟩ (fun A hA => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl
      exacts [⟨b1, by decide, by decide⟩, ⟨b2, by decide, by decide⟩, ⟨b3, by decide, by decide⟩])
    (fun A hA B hB n => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;> first | exact absurd rfl n | (rw [Finset.disjoint_left]; decide))
    Finset.card_le_three (by decide) cosSq_30_0.ge
  obtain ⟨p, hp, hpc⟩ := h4 {2, 4, 15} (by simp)
  obtain ⟨q, hq, hqc⟩ := h4 {8, 11, 20} (by simp)
  obtain ⟨r, hr, hrc⟩ := h4 {10, 18, 21} (by simp)
  obtain ⟨u, hu, v, hv, n, e⟩ := blocked_tab p (by simpa using hp) q (by simpa using hq) r (by simpa using hr)
  have mem : ∀ w ∈ [30, 0, p, q, r], w ∈ c := fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
  exact h1 u (mem u hu) v (mem v hv) n (ck_orth.2 e)

theorem not_pick_zero : ¬Pick 0 0 := fun H => by
  obtain ⟨c, h1, h2, h3, -⟩ := H ck ∅ 0 3 ⟨ck_isKS.ne_zero, ck_isKS.not_parallel⟩ (by simp) (by simp) (by simp) (by decide) (cosSq_nonneg _)
  exact h1 0 h2 3 h3 (by decide) (ck_orth.2 (by decide +kernel))

/-- Contacts between slots `3 i`, `3 i + 1` of five bases. -/
def con : List (ℕ × ℕ) := [(0, 9), (1, 12), (3, 6), (4, 13), (7, 13), (10, 12)]

theorem five_blocked : (∀ m < 32, ∃ e ∈ con, e.1 % 3 = m / 2 ^ (e.1 / 3) % 2 ∧ e.2 % 3 = m / 2 ^ (e.2 / 3) % 2) ∧
    (con.map fun e => (e.1 / 3, e.2 / 3)).Nodup := by decide +kernel

theorem model_exists : ∃ P : Par, ¬Refuted P 0 0 := by
  refine ⟨⟨0, 30, [], [], []⟩, fun H => H (fun _ _ => False) ⟨by simp, by simp, by simp, fun _ _ h => h, fun _ h => h, fun _ _ _ _ h => h.elim, by simp, by simp, by simp⟩ ?_ no_ban⟩
  intro a b _ _ h
  rw [tb_eq, Nat.zero_testBit] at h; exact absurd h (by simp)

theorem list_met : SevenCaps.Uncolourable ck (bases ck) ∧ ∃ v w, v ≠ w ∧ IsExtra ck (bases ck) v ∧ IsExtra ck (bases ck) w :=
  ⟨OneException.Examples.met.2.1, 15, 0, by decide, OneException.Examples.met.2.2.2.1, OneException.Examples.met.2.2.2.2⟩

end FiveLoose.Examples
