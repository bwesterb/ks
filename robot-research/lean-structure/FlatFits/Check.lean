import FlatFits.Statement
import FlatFits.Lines
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum.Prime

/-!
# A checker for explicit placements, proved correct

A placement is a list of vectors with entries in a number type `R` (whole numbers, or pairs
`(a, b)` for `a + b√11`), one per ray, and a list of triples of ray numbers.  `check` compares every
pair of rays: different lines, and dot product 0 exactly if some triple contains both.
-/

open scoped InnerProductSpace
open TriangleRules

namespace FlatFits

/-- The operations the checker uses. -/
structure Ops (R : Type) where
  add : R → R → R
  sub : R → R → R
  mul : R → R → R
  isZero : R → Bool

/-- Whole numbers. -/
def intOps : Ops ℤ := ⟨Int.add, Int.sub, Int.mul, fun a => Nat.beq a.natAbs 0⟩

/-- `(a, b)` stands for `a + b√11`. -/
def rootOps : Ops (ℤ × ℤ) where
  add x y := (x.1 + y.1, x.2 + y.2)
  sub x y := (x.1 - y.1, x.2 - y.2)
  mul x y := (x.1 * y.1 + 11 * (x.2 * y.2), x.1 * y.2 + x.2 * y.1)
  isZero x := x.1 == 0 && x.2 == 0

/-- `φ` reads the numbers of `R` as real numbers. -/
structure Reads {R : Type} (o : Ops R) (φ : R → ℝ) : Prop where
  add : ∀ a b, φ (o.add a b) = φ a + φ b
  sub : ∀ a b, φ (o.sub a b) = φ a - φ b
  mul : ∀ a b, φ (o.mul a b) = φ a * φ b
  zero : ∀ a, o.isZero a = true ↔ φ a = 0

variable {R : Type}

/-- Dot product zero. -/
def Ops.orth (o : Ops R) (u v : R × R × R) : Bool :=
  o.isZero (o.add (o.add (o.mul u.1 v.1) (o.mul u.2.1 v.2.1)) (o.mul u.2.2 v.2.2))

/-- Cross product zero. -/
def Ops.par (o : Ops R) (u v : R × R × R) : Bool :=
  o.isZero (o.sub (o.mul u.1 v.2.1) (o.mul u.2.1 v.1)) &&
  (o.isZero (o.sub (o.mul u.1 v.2.2) (o.mul u.2.2 v.1)) &&
   o.isZero (o.sub (o.mul u.2.1 v.2.2) (o.mul u.2.2 v.2.1)))

/-- Some triple contains both numbers. -/
def joined (ts : List (ℕ × ℕ × ℕ)) (i j : ℕ) : Bool :=
  ts.any fun t => (t.1 == i || t.2.1 == i || t.2.2 == i) && (t.1 == j || t.2.1 == j || t.2.2 == j)

/-- Ray `i` against the rays with numbers `j, j+1, …`. -/
def checkRow (o : Ops R) (ts : List (ℕ × ℕ × ℕ)) (i : ℕ) (u : R × R × R) :
    ℕ → List (R × R × R) → Bool
  | _, [] => true
  | j, v :: vs => !o.par u v && ((o.orth u v == joined ts i j) && checkRow o ts i u (j + 1) vs)

/-- All pairs of rays with numbers `i, i+1, …`. -/
def checkRays (o : Ops R) (ts : List (ℕ × ℕ × ℕ)) : ℕ → List (R × R × R) → Bool
  | _, [] => true
  | i, u :: vs => checkRow o ts i u (i + 1) vs && checkRays o ts (i + 1) vs

/-- Each triple consists of three different numbers below `n`. -/
def checkTriples (n : ℕ) (ts : List (ℕ × ℕ × ℕ)) : Bool :=
  ts.all fun t => t.1.blt n && t.2.1.blt n && t.2.2.blt n && t.1 != t.2.1 && t.1 != t.2.2 &&
    t.2.1 != t.2.2

/-- Every number below `n` lies in at most two of the triples. -/
def checkFlat (n : ℕ) (ts : List (ℕ × ℕ × ℕ)) : Bool :=
  (List.range n).all fun i =>
    ((ts.filter fun t => t.1 == i || t.2.1 == i || t.2.2 == i).length).ble 2

/-- The complete check of a placement. -/
def check (o : Ops R) (ts : List (ℕ × ℕ × ℕ)) (vs : List (R × R × R)) : Bool :=
  (1).blt vs.length && checkTriples vs.length ts && checkRays o ts 0 vs

/-- The vectors of a list. -/
noncomputable def vec (φ : R → ℝ) (vs : List (R × R × R)) (i : Fin vs.length) : E :=
  !₂[φ vs[i].1, φ vs[i].2.1, φ vs[i].2.2]

theorem orth_iff {o : Ops R} {φ : R → ℝ} (h : Reads o φ) (u v : R × R × R) :
    o.orth u v = true ↔
      ⟪(!₂[φ u.1, φ u.2.1, φ u.2.2] : E), !₂[φ v.1, φ v.2.1, φ v.2.2]⟫_ℝ = 0 := by
  rw [Ops.orth, h.zero, h.add, h.add, h.mul, h.mul, h.mul, inner_eq]; simp

theorem par_of {o : Ops R} {φ : R → ℝ} (h : Reads o φ) {u v : R × R × R} {t : ℝ}
    (e : (!₂[φ v.1, φ v.2.1, φ v.2.2] : E) = t • !₂[φ u.1, φ u.2.1, φ u.2.2]) :
    o.par u v = true := by
  have h0 := congrArg (fun z : E => z 0) e
  have h1 := congrArg (fun z : E => z 1) e
  have h2 := congrArg (fun z : E => z 2) e
  simp at h0 h1 h2
  simp only [Ops.par, Bool.and_eq_true, h.zero, h.sub, h.mul, h0, h1, h2]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem par_comm {o : Ops R} {φ : R → ℝ} (h : Reads o φ) (u v : R × R × R) :
    o.par u v = true → o.par v u = true := by
  simp only [Ops.par, Bool.and_eq_true, h.zero, h.sub, h.mul]
  rintro ⟨a, b, c⟩
  exact ⟨by linear_combination -a, by linear_combination -b, by linear_combination -c⟩

theorem checkRow_spec {o : Ops R} {ts : List (ℕ × ℕ × ℕ)} {i : ℕ} {u : R × R × R} :
    ∀ (vs : List (R × R × R)) (j : ℕ), checkRow o ts i u j vs = true →
      ∀ k (hk : k < vs.length), o.par u vs[k] = false ∧ (o.orth u vs[k] = joined ts i (j + k)) := by
  intro vs
  induction vs with
  | nil => intro j _ k hk; exact absurd hk (by simp)
  | cons v vs ih =>
    intro j h k hk
    simp only [checkRow, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    cases k with
    | zero => exact ⟨h.1, h.2.1⟩
    | succ k =>
      have := ih (j + 1) h.2.2 k (by simpa using hk)
      rwa [show j + 1 + k = j + (k + 1) by ring] at this

theorem checkRays_spec {o : Ops R} {ts : List (ℕ × ℕ × ℕ)} :
    ∀ (vs : List (R × R × R)) (i : ℕ), checkRays o ts i vs = true →
      ∀ a b (hab : a < b) (hb : b < vs.length), o.par vs[a] vs[b] = false ∧
        (o.orth vs[a] vs[b] = joined ts (i + a) (i + b)) := by
  intro vs
  induction vs with
  | nil => intro i _ a b _ hb; exact absurd hb (by simp)
  | cons v vs ih =>
    intro i h a b hab hb
    simp only [checkRays, Bool.and_eq_true] at h
    obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    cases a with
    | zero =>
      have := checkRow_spec vs (i + 1) h.1 b (by simpa using hb)
      rwa [show i + 1 + b = i + (b + 1) by ring] at this
    | succ a =>
      have := ih (i + 1) h.2 a b (by omega) (by simpa using hb)
      rwa [show i + 1 + a = i + (a + 1) by ring, show i + 1 + b = i + (b + 1) by ring] at this

/-- The ray numbers of a list as a triple of rays. -/
def tri (n : ℕ) [NeZero n] (t : ℕ × ℕ × ℕ) : Finset (Fin n) :=
  {Fin.ofNat n t.1, Fin.ofNat n t.2.1, Fin.ofNat n t.2.2}

theorem mem_triples {n : ℕ} [NeZero n] {L : List (ℕ × ℕ × ℕ)} {s : Finset (Fin n)} :
    s ∈ triples n L ↔ ∃ t ∈ L, tri n t = s := by simp [triples, tri]

theorem mem_tri {n : ℕ} [NeZero n] {t : ℕ × ℕ × ℕ} (h1 : t.1 < n) (h2 : t.2.1 < n) (h3 : t.2.2 < n)
    (i : Fin n) : i ∈ tri n t ↔ t.1 = i.val ∨ t.2.1 = i.val ∨ t.2.2 = i.val := by
  simp only [tri, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_ofNat,
    Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]
  constructor <;> rintro (h | h | h) <;> simp [h]

theorem checkTriples_spec {n : ℕ} {ts : List (ℕ × ℕ × ℕ)} (h : checkTriples n ts = true) :
    ∀ t ∈ ts, (t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n) ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  intro t ht
  have := List.all_eq_true.1 h t ht
  simp only [Bool.and_eq_true, Nat.blt_eq, bne_iff_ne] at this
  tauto

theorem joined_iff {n : ℕ} [NeZero n] {ts : List (ℕ × ℕ × ℕ)} (h : checkTriples n ts = true)
    (i j : Fin n) : joined ts i j = true ↔ ∃ t ∈ triples n ts, i ∈ t ∧ j ∈ t := by
  simp only [joined, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, or_assoc]
  constructor
  · rintro ⟨t, ht, a, b⟩
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := checkTriples_spec h t ht
    exact ⟨tri n t, mem_triples.2 ⟨t, ht, rfl⟩, (mem_tri h1 h2 h3 i).2 a, (mem_tri h1 h2 h3 j).2 b⟩
  · rintro ⟨s, hs, a, b⟩
    obtain ⟨t, ht, rfl⟩ := mem_triples.1 hs
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := checkTriples_spec h t ht
    exact ⟨t, ht, (mem_tri h1 h2 h3 i).1 a, (mem_tri h1 h2 h3 j).1 b⟩

/-- **The checker is correct.**  If it accepts, the listed vectors are a faithful placement of the
listed triples: nonzero, on different lines, each triple a base, no further right angle. -/
theorem check_sound {o : Ops R} {φ : R → ℝ} (hφ : Reads o φ) {ts : List (ℕ × ℕ × ℕ)}
    {vs : List (R × R × R)} [NeZero vs.length] (h : check o ts vs = true) :
    Faithful (vec φ vs) (triples vs.length ts) := by
  simp only [check, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨h1, ht⟩, hr⟩ := h
  have key := checkRays_spec vs 0 hr
  simp only [zero_add] at key
  have npar : ∀ i j : Fin vs.length, i ≠ j → o.par vs[i] vs[j] = false := by
    intro i j hij
    rcases lt_or_gt_of_ne (fun e => hij (Fin.ext e) : i.val ≠ j.val) with l | l
    · exact (key i j l j.2).1
    · have := (key j i l i.2).1
      by_contra hc
      rw [Bool.not_eq_false] at hc
      have hc := par_comm hφ _ _ hc
      exact absurd (hc.symm.trans this) (by simp)
  have horth : ∀ i j : Fin vs.length, i ≠ j →
      (⟪vec φ vs i, vec φ vs j⟫_ℝ = 0 ↔ ∃ t ∈ triples vs.length ts, i ∈ t ∧ j ∈ t) := by
    intro i j hij
    rcases lt_or_gt_of_ne (fun e => hij (Fin.ext e) : i.val ≠ j.val) with l | l
    · rw [← joined_iff ht, ← (key i j l j.2).2]
      exact (orth_iff hφ _ _).symm
    · rw [real_inner_comm, show (∃ t ∈ triples vs.length ts, i ∈ t ∧ j ∈ t) ↔
        ∃ t ∈ triples vs.length ts, j ∈ t ∧ i ∈ t by simp only [and_comm], ← joined_iff ht,
        ← (key j i l i.2).2]
      exact (orth_iff hφ _ _).symm
  have np : ∀ i j : Fin vs.length, i ≠ j → ∀ r : ℝ, vec φ vs j ≠ r • vec φ vs i := by
    intro i j hij r e
    have := par_of hφ (u := vs[i]) (v := vs[j]) (t := r) e
    rw [npar i j hij] at this
    exact absurd this (by simp)
  have ne0 : ∀ i, vec φ vs i ≠ 0 := by
    intro i e
    obtain ⟨j, hj⟩ : ∃ j : Fin vs.length, j ≠ i :=
      Fintype.exists_ne_of_one_lt_card (by simpa using h1) i
    exact np j i hj 0 (by rw [e]; simp)
  refine ⟨⟨ne0, np, ?_⟩, fun i j hij e => (horth i j hij).1 e⟩
  intro s hs
  refine ⟨?_, fun i _ => ne0 i, fun i hi j hj hij => (horth i j hij).2 ⟨s, hs, hi, hj⟩⟩
  obtain ⟨t, htt, rfl⟩ := mem_triples.1 hs
  obtain ⟨⟨a1, a2, a3⟩, n1, n2, n3⟩ := checkTriples_spec ht t htt
  refine Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;>
    simpa [Fin.ext_iff, Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt a2, Nat.mod_eq_of_lt a3]

/-- The flatness check is correct. -/
theorem checkFlat_sound {n : ℕ} [NeZero n] {ts : List (ℕ × ℕ × ℕ)} (ht : checkTriples n ts = true)
    (h : checkFlat n ts = true) : Flat (triples n ts) := by
  classical
  intro v s hs t hu u hw h1 h2 h3
  have hv := List.all_eq_true.1 h v.val (List.mem_range.2 v.2)
  rw [Nat.ble_eq] at hv
  by_contra hc
  simp only [not_or] at hc
  let F := ts.filter fun t => t.1 == v.val || t.2.1 == v.val || t.2.2 == v.val
  have hF : ∀ s ∈ triples n ts, v ∈ s → s ∈ (F.map (tri n)).toFinset := by
    intro s hs hvs
    obtain ⟨t, htt, rfl⟩ := mem_triples.1 hs
    obtain ⟨⟨a1, a2, a3⟩, -⟩ := checkTriples_spec ht t htt
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨t, List.mem_filter.2 ⟨htt, ?_⟩, rfl⟩
    simpa [or_assoc] using (mem_tri a1 a2 a3 v).1 hvs
  have h3 : ({s, t, u} : Finset (Finset (Fin n))).card ≤ (F.map (tri n)).toFinset.card := by
    refine Finset.card_le_card fun y hy => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    exacts [hF _ hs h1, hF _ hu h2, hF _ hw h3]
  rw [Finset.card_eq_three.2 ⟨s, t, u, hc.1, hc.2.1, hc.2.2, rfl⟩] at h3
  have := h3.trans (List.toFinset_card_le _)
  rw [List.length_map] at this
  exact absurd (this.trans hv) (by norm_num)

theorem intReads : Reads intOps fun a => (a : ℝ) where
  add a b := Int.cast_add a b
  sub a b := Int.cast_sub a b
  mul a b := Int.cast_mul a b
  zero a := by simp only [intOps, Nat.beq_eq, Int.natAbs_eq_zero, Int.cast_eq_zero]

/-- `(a, b)` as the real number `a + b√11`. -/
noncomputable def rootVal (x : ℤ × ℤ) : ℝ := x.1 + x.2 * Real.sqrt 11

theorem rootReads : Reads rootOps rootVal where
  add a b := by simp [rootOps, rootVal]; ring
  sub a b := by simp [rootOps, rootVal]; ring
  mul a b := by
    have : Real.sqrt 11 * Real.sqrt 11 = 11 := Real.mul_self_sqrt (by norm_num)
    simp only [rootOps, rootVal]; push_cast
    linear_combination (-(a.2 : ℝ) * b.2) * this
  zero a := by
    have irr : Irrational (Real.sqrt 11) := by
      exact_mod_cast (show Nat.Prime 11 by norm_num).irrational_sqrt
    simp only [rootOps, rootVal, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨h1, h2⟩; simp [h1, h2]
    · intro h
      have h2 : a.2 = 0 := by
        by_contra h2
        refine irr ⟨-(a.1 : ℚ) / a.2, ?_⟩
        have : (a.2 : ℝ) ≠ 0 := by exact_mod_cast h2
        push_cast
        rw [div_eq_iff this]; linear_combination -h
      rw [h2] at h
      exact ⟨by simpa using h, h2⟩

end FlatFits
