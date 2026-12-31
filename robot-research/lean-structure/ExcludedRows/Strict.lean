import ExcludedRows.FirstRowsB

/-!
# The same check with evaluated coordinates

`runS` is `run`; the kernel evaluates the coordinates of a square before it goes on, which saves memory.
-/

namespace ExcludedRows

/-- `f n`, with `n` evaluated first. -/
def st {α : Type} (n : ℕ) (f : ℕ → α) : α := match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

lemma st_eq {α : Type} (n : ℕ) (f : ℕ → α) : st n f = f n := by cases n <;> rfl

/-- `cnt` for `a ≤ c * Sc`, with an accumulator. -/
def cntA (a : ℤ) : List ℤ → ℕ → ℕ
  | [], n => n
  | c :: l, n => bif decide (a ≤ c * Sc) then st (n + 1) fun n => cntA a l n else n
def cntB (a : ℤ) : List ℤ → ℕ → ℕ
  | [], n => n
  | c :: l, n => bif decide (a < c * Sc) then st (n + 1) fun n => cntB a l n else n
def cntC (a : ℤ) : List ℤ → ℕ → ℕ
  | [], n => n
  | c :: l, n => bif decide (c ^ 2 * Sc < a) then st (n + 1) fun n => cntC a l n else n

lemma cntA_eq (a : ℤ) : ∀ l n, cntA a l n = n + cnt (fun c => decide (a ≤ c * Sc)) l
  | [], n => rfl
  | c :: l, n => by
    rw [cntA, cnt, st_eq, cntA_eq a l]; by_cases h : a ≤ c * Sc <;> simp [h]; omega
lemma cntB_eq (a : ℤ) : ∀ l n, cntB a l n = n + cnt (fun c => decide (a < c * Sc)) l
  | [], n => rfl
  | c :: l, n => by
    rw [cntB, cnt, st_eq, cntB_eq a l]; by_cases h : a < c * Sc <;> simp [h]; omega
lemma cntC_eq (a : ℤ) : ∀ l n, cntC a l n = n + cnt (fun c => decide (c ^ 2 * Sc < a)) l
  | [], n => rfl
  | c :: l, n => by
    rw [cntC, cnt, st_eq, cntC_eq a l]; by_cases h : c ^ 2 * Sc < a <;> simp [h]; omega

/-- `tk` with evaluated ends. -/
def tkS (g0 g1 i q q' : ℕ) : ℕ :=
  st (max (480 - i) (g1 + 1 + i)) fun A => st (min (480 + i) (479 + g0 - i)) fun Z =>
    bif Nat.ble Z A then 0 else tkU A Z q q'
where
  tkU (A Z q q' : ℕ) : ℕ := (Z - A - (min Z (480 + q) - max A (480 - q))) + bif Nat.beq q' 0 then 0 else min Z (480 + q') - max A (480 - q')

lemma tkS_eq (g0 g1 i q q' : ℕ) : tkS g0 g1 i q q' = tk g0 g1 i q q' := by
  unfold tkS tk; rw [st_eq, st_eq]
  generalize max (480 - i) (g1 + 1 + i) = A; generalize min (480 + i) (479 + g0 - i) = Z
  dsimp only
  rcases h : Nat.ble Z A with _ | _
  · rfl
  · rw [Nat.ble_eq] at h
    rw [cond_true, Nat.sub_eq_zero_of_le h, Nat.zero_sub, Nat.sub_eq_zero_of_le ((min_le_left _ _).trans (h.trans (le_max_left _ _)))]
    cases Nat.beq q' 0 <;> rfl

def goS (g0 g1 : ℕ) : ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ
  | i, s, w :: ws, r :: rs => st (s + w * tkS g0 g1 i r.1 r.2) fun s => st (i + 1) fun i => goS g0 g1 i s ws rs
  | _, s, _, _ => s

lemma goS_eq (g0 g1 : ℕ) : ∀ (ws : List ℕ) (rs : List (ℕ × ℕ)) (i s : ℕ), goS g0 g1 i s ws rs = s + goN g0 g1 i ws rs
  | [], rs, i, s => by cases rs <;> rfl
  | w :: ws, [], i, s => rfl
  | w :: ws, r :: rs, i, s => by rw [goS, goN, st_eq, st_eq, goS_eq g0 g1 ws rs, tkS_eq]; ring

def chainS (y t : ℕ × ℕ) : ℕ :=
  st (mhi y) fun a => st (mlo y) fun b => st t.2 fun c =>
  st (cntA ((a : ℤ) * 10 ^ 15) CL 0 - 1) fun g0 => st (cntB ((b : ℤ) * 10 ^ 15) CU 0) fun g1 => st (cntC ((c : ℤ) * 10 ^ 30) SB 0) fun j =>
  bif (Nat.beq g0 0 || (Nat.ble g0 240 && decide ((a : ℤ) * 10 ^ 15 ≤ CL.getD g0 0 * Sc))) &&
    (Nat.ble 240 g1 || decide (CU.getD g1 0 * Sc ≤ (b : ℤ) * 10 ^ 15)) && Nat.blt j 147 && decide ((c : ℤ) * 10 ^ 30 ≤ SB.getD j 0 ^ 2 * Sc)
  then st (min g1 240) fun g1 => goS g0 g1 0 0 Wd (Rows.getD j []) * 12028 / 10 ^ 12 else 0

lemma chainS_eq (y t : ℕ × ℕ) : chainS y t = chainLow y t := by
  unfold chainS chainLow; simp only [st_eq, cntA_eq, cntB_eq, cntC_eq, goS_eq, Nat.zero_add]

/-- `fails` with evaluated sides; the second test only if the first does not decide. -/
def failsS (ch : List (ℕ × ℕ)) (r : Rw) (d u v : ℕ) : Bool :=
  let b := bounds d u v
  st (winL r b) fun w => Nat.blt r.R1 w || Nat.blt r.R2 (17 * w + (ch.map fun c => chainS (b.getD c.1 (0, 0)) (b.getD c.2 (0, 0))).sum + bif r.lf then 2 * leafLow (b.getD 0 (0, 0)) else 0)

lemma failsS_eq (ch : List (ℕ × ℕ)) (r : Rw) (d u v : ℕ) : failsS ch r d u v = fails ch r d u v := by
  unfold failsS fails; simp only [st_eq, chainS_eq]

def runS (ch : List (ℕ × ℕ)) (r : Rw) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, d, u, v => failsS ch r d u v
  | f + 1, d, u, v => failsS ch r d u v || st (d + 1) fun d' => st (2 * u) fun u0 => st (2 * v) fun v0 =>
      runS ch r f d' u0 v0 && (st (v0 + 1) fun v1 => runS ch r f d' u0 v1) && (st (u0 + 1) fun u1 => runS ch r f d' u1 v0) &&
        (st (u0 + 1) fun u1 => st (v0 + 1) fun v1 => runS ch r f d' u1 v1)

theorem runS_eq (ch : List (ℕ × ℕ)) (r : Rw) : ∀ f d u v, runS ch r f d u v = run ch r f d u v
  | 0, d, u, v => failsS_eq ch r d u v
  | f + 1, d, u, v => by simp only [runS, run, st_eq, failsS_eq, runS_eq ch r f]

/-- The row `i` of `rs1`. -/
def rw1 (i : ℕ) : Rw := rs1.getD i ⟨0, 0, [], false⟩

end ExcludedRows
