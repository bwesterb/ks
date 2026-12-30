import OverlapIslands.Main
import Islands.Examples

/-!
# Controls

* `ck_ok`: the 31 rays of Conway and Kochen with all their orthogonal triples meet `Uncolourable` and `Distinct`; so do the
  lemmas for any number of bases (`energy`, `one_point`, `blocker2`, `apart_sum`).  Whether a system with eleven
  bases exists is not known, so the hypotheses of the main theorems cannot be met by an example.
* `copies_none`: without "no colouring" everything is false: eleven orthogonal triples on nine rays (three rays on every
  axis) with no direction at all where exactly one base fails.
* `cert_bad`: the checker refuses the certificate with the constant `U` larger by 0.001.
-/

open Set
open scoped InnerProductSpace
open Classical TriangleRules OneMistake Islands

namespace OverlapIslands.Examples

open StarBases (sh)

theorem ck_ok : Uncolourable Exchange.Examples.ck (bases Exchange.Examples.ck) ∧
    Distinct Exchange.Examples.ck (bases Exchange.Examples.ck) :=
  ⟨uncolourable_of_ks Exchange.Examples.ck_isKS, fun _ _ _ _ v _ w _ h r => Exchange.Examples.ck_isKS.not_parallel v w h r⟩

/-- Three rays on each axis. -/
noncomputable def nine : Fin 3 × Fin 3 → E := fun i => EuclideanSpace.single i.2 1

/-- A triple: one of the three rays on each axis. -/
def tripl (f : Fin 3 → Fin 3) : Finset (Fin 3 × Fin 3) := {(f 0, 0), (f 1, 1), (f 2, 2)}

/-- Eleven of the 27 triples. -/
def eleven : Finset (Finset (Fin 3 × Fin 3)) :=
  (Finset.univ : Finset (Fin 11)).image fun i => tripl ![⟨i.val % 3, by omega⟩, ⟨i.val / 3 % 3, by omega⟩, ⟨i.val / 9 % 3, by omega⟩]

theorem copies_none : (∀ v, nine v ≠ 0) ∧ (∀ t ∈ eleven, (orthGraph nine).IsNClique 3 t) ∧ eleven.card = 11 ∧
    (rays eleven).card ≤ 29 ∧ single nine eleven = ∅ ∧ sh (single nine eleven) = 0 ∧ islands nine eleven = ∅ := by
  have c11 : eleven.card = 11 := by decide +kernel
  have e : single nine eleven = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    have h1 : (failing eleven (cap nine p)).card = 1 := hp
    by_cases h : ∀ j : Fin 3, ¬Exchange.Near p (EuclideanSpace.single j 1)
    · have : failing eleven (cap nine p) = eleven := by
        ext t; rw [mem_failing]
        exact ⟨fun k => k.1, fun k => ⟨k, fun v _ => h v.2⟩⟩
      rw [this, c11] at h1; omega
    · push Not at h
      obtain ⟨j, hj⟩ := h
      obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < (failing eleven (cap nine p)).card)
      obtain ⟨h2, h3⟩ := mem_failing.1 ht
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h2
      have : ∀ (f : Fin 3 → Fin 3) (j : Fin 3), (f j, j) ∈ tripl f := by
        intro f j; fin_cases j <;> simp [tripl]
      exact h3 _ (this _ j) hj
  refine ⟨fun v => by simp [nine], ?_, c11, ?_, e, by rw [e]; simp [StarBases.sh], ?_⟩
  · intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    have o : ∀ a b c d : Fin 3, b ≠ d → (orthGraph nine).Adj (a, b) (c, d) := by
      intro a b c d h
      exact ⟨fun k => h (congrArg Prod.snd k), by simp [nine, EuclideanSpace.inner_single_left, h]⟩
    exact SimpleGraph.is3Clique_iff.2 ⟨_, _, _, o _ _ _ _ (by decide), o _ _ _ _ (by decide), o _ _ _ _ (by decide), rfl⟩
  · exact (Finset.card_le_univ _).trans (by simp)
  · refine eq_empty_of_forall_notMem ?_
    rintro P ⟨p, hp, -⟩; rw [e] at hp; exact hp

/-- The certificate with a larger constant. -/
def bad : Cert := { cert11 with U := cert11.U + 100000000 }

theorem cert_bad : cert11.ok = true ∧ bad.ok = false := ⟨cert11_ok, by decide +kernel⟩

end OverlapIslands.Examples
