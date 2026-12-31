import ArcCharges.CertCK
import ArcCharges.CertCubic

/-!
# The three certificates together (math-model 060k, section 5)

The theorems are `peres_load`, `peres_bound`, `peres_idle` (`CertPeres.lean`), `ck_load`, `ck_bound` (`CertCK.lean`), `cubic_load`,
`cubic_bound` (`CertCubic.lean`).  They are about EVERY system `x` of rays with the right angles of these systems (and, for the last two, the
signs of section 4 at those right angles).
-/

open scoped InnerProductSpace
open TriangleRules FrameRings MeasureTheory Real

namespace ArcCharges

/-! ### The table of section 5 -/

/-- The number of charges, and the multiplicities of A5, A7, B5, H5, H7. -/
def summary {n : ℕ} (C : Book (Fin n)) : ℕ × List ℕ :=
  (C.length, [(Kind.A, 5), (Kind.A, 7), (Kind.B, 5), (Kind.H, 5), (Kind.H, 7)].map fun k =>
    ((C.filter fun p => decide (p.2.kind = k.1) && decide (p.2.len = k.2)).map Prod.fst).sum)

/-- The multiplicities in the table; no other letters or lengths occur (the totals agree). -/
theorem table : summary peresBook = (45, [34, 0, 0, 32, 0]) ∧ summary ckBook = (98, [924, 792, 368, 3320, 1120]) ∧
    summary cubicBook = (126, [8742, 1578, 12912, 24945, 9831]) := by decide +kernel

theorem totals : 5190 = 115 * 34 + 40 * 32 ∧ 403588 = 115 * 924 + 114 * 792 + 80 * 368 + 40 * (3320 + 1120) ∧
    3609222 = 115 * 8742 + 114 * 1578 + 80 * 12912 + 40 * (24945 + 9831) := by decide

/-- The rows are different charges. -/
theorem rows_nodup : (peresRows.map Prod.snd).Nodup ∧ (ckRows.map Prod.snd).Nodup ∧ (cubicRows.map Prod.snd).Nodup := by decide +kernel

/-! ### Every gap is used exactly `D` times -/

/-- **Conway-Kochen: every gap is used exactly 336 times**, in every system with these right angles and signs. -/
theorem ck_exact {x : Fin 31 → E} (hx : Rays x) (h : SameSigns ck x) (v : Fin 31) {f g : E} (hg : Generic x ckBook v f g) :
    load ckBook v (fun a => bit f g (x a)) = 336 :=
  exact_load (R := ckR) (s := ckS) (by decide +kernel) ((by decide +kernel : ∀ v, exactB (ckS v) 336 (arcsAt ckBook v) (ends (arcsAt ckBook v)) = true) v) hx
    (fun a b r => h.orth a b ((ckR_iff a b).1 r)) (signs_of ckR_iff (fun v a b _ _ => ckS_eq v a b) h v) hg

/-- **The cubic system: every gap is used exactly 2397 times.** -/
theorem cubic_exact {x : Fin 39 → E} (hx : Rays x) (h : SameSigns cubic x) (v : Fin 39) {f g : E} (hg : Generic x cubicBook v f g) :
    load cubicBook v (fun a => bit f g (x a)) = 2397 :=
  exact_load (R := cubicR) (s := cubicS) (by decide +kernel)
    ((by decide +kernel : ∀ v, exactB (cubicS v) 2397 (arcsAt cubicBook v) (ends (arcsAt cubicBook v)) = true) v) hx
    (fun a b r => h.orth a b ((cubicR_iff a b).1 r))
    (signs_of cubicR_iff (fun v a b ha hb => by rw [side3_eq, sign3_eq (side3_table v a ha b hb).1]; exact (side3_table v a ha b hb).2) h v) hg

/-- The signs of Peres' rays (only used for the next theorem). -/
def peresS (v a b : Fin 33) : SignType :=
  sign2 (HalfTurn.mul2 (det2 (HalfTurn.peres v) (HalfTurn.peres a) (HalfTurn.peres b)) (HalfTurn.dot2 (HalfTurn.peres a) (HalfTurn.peres b)))

/-- **Peres: with the signs of Peres' own rays every gap is used exactly 4 times.**  Without the signs: at most 4 (`peres_load`). -/
theorem peres_exact {x : Fin 33 → E} (hx : Rays x) (h : SameSigns peres x) (v : Fin 33) {f g : E} (hg : Generic x peresBook v f g) :
    load peresBook v (fun a => bit f g (x a)) = 4 :=
  exact_load (R := peresR) (s := peresS) (by decide +kernel)
    ((by decide +kernel : ∀ v, exactB (peresS v) 4 (arcsAt peresBook v) (ends (arcsAt peresBook v)) = true) v) hx
    (fun a b r => h.orth a b ((peresR_iff a b).1 r))
    (signs_of peresR_iff (fun v a b _ _ => by unfold side peres peresS; rw [det_toE, HalfTurn.inner_toE, ← HalfTurn.toR_mul, sign2_eq]) h v) hg

/-! ### The systems themselves satisfy the hypotheses -/

theorem sameSigns_self {V : Type*} (y : V → E) : SameSigns y y := ⟨fun _ _ h => h, fun _ => ⟨1, by decide, fun _ _ _ _ => (one_mul _).symm⟩⟩

theorem ck_rays : Rays ck := by
  obtain ⟨a, -, -, -, b⟩ := HalfTurn.tables (R := HalfTurn.ck) (p := HalfTurn.ckPerp) (l := HalfTurn.ckLess) (m := HalfTurn.ckMost) (by decide +kernel)
    (by decide +kernel)
  exact ⟨a, b⟩

theorem peres_rays : Rays peres := by
  obtain ⟨a, -, -, -, b⟩ := HalfTurn.tables (R := HalfTurn.peres) (p := HalfTurn.peresPerp) (l := HalfTurn.peresLess) (m := HalfTurn.peresMost)
    (by decide +kernel) (by decide +kernel)
  exact ⟨a, b⟩

theorem cubic_rays : Rays cubic := by
  refine ⟨fun i => CubicSystem.ne_zero _, fun i j hij ⟨r, hr⟩ => CubicSystem.not_parallel (name i) (name j) (fun e => hij ?_) r hr⟩
  exact (by decide +kernel : ∀ i j : Fin 39, name i = name j → i = j) i j e

/-- **The certificates applied to the systems themselves**: 31, 33 and 38 follow from the sums alone. -/
theorem at_least : 31 ≤ Fintype.card (Fin 31) ∧ 33 ≤ Fintype.card (Fin 33) ∧ 38 ≤ Fintype.card (Fin 39) := by
  have a := ck_bound (X := ck) (i := id) ck_rays (sameSigns_self ck)
  have b := peres_bound (X := peres) (i := id) peres_rays fun _ _ h => h
  have c := cubic_bound (X := cubic) (i := id) cubic_rays (sameSigns_self cubic)
  refine ⟨?_, ?_, ?_⟩
  · have : ((30 : ℕ) : ℝ) < Fintype.card (Fin 31) := by push_cast; linarith
    exact Nat.succ_le_of_lt (by exact_mod_cast this)
  · have : ((32 : ℕ) : ℝ) < Fintype.card (Fin 33) := by push_cast; linarith
    exact Nat.succ_le_of_lt (by exact_mod_cast this)
  · have : ((37 : ℕ) : ℝ) < Fintype.card (Fin 39) := by push_cast; linarith
    exact Nat.succ_le_of_lt (by exact_mod_cast this)

end ArcCharges
