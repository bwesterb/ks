import SeventeenActive.Tables

/-! # The finite facts of 030b, checked in the kernel -/

open scoped InnerProductSpace
open TriangleRules FifteenActive

namespace SeventeenActive

/-- The union of the members of `l` that contain `i`. -/
def unionWith (l : List ℕ) (i : ℕ) : ℕ :=
  l.foldr (fun m a => bif m.testBit i then Nat.lor m a else a) 0

/-- The union of the members of `l` that are disjoint from `n`. -/
def unionOff (l : List ℕ) (n : ℕ) : ℕ :=
  l.foldr (fun m a => bif Nat.beq (Nat.land m n) 0 then Nat.lor m a else a) 0

theorem unionWith_spec {l : List ℕ} {i j : ℕ} (h : (unionWith l i).testBit j = true) :
    ∃ m ∈ l, m.testBit i = true ∧ m.testBit j = true := by
  induction l with
  | nil => simp [unionWith] at h
  | cons m l ih =>
    simp only [unionWith, List.foldr_cons] at h ih
    cases hm : m.testBit i <;> rw [hm] at h
    · obtain ⟨k, hk, g⟩ := ih h; exact ⟨k, List.mem_cons_of_mem _ hk, g⟩
    · change (m ||| _).testBit j = true at h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ⟨m, List.mem_cons_self, hm, h⟩
      · obtain ⟨k, hk, g⟩ := ih h; exact ⟨k, List.mem_cons_of_mem _ hk, g⟩

theorem unionOff_spec {l : List ℕ} {n j : ℕ} (h : (unionOff l n).testBit j = true) :
    ∃ m ∈ l, m &&& n = 0 ∧ m.testBit j = true := by
  induction l with
  | nil => simp [unionOff] at h
  | cons m l ih =>
    simp only [unionOff, List.foldr_cons] at h ih
    cases hm : Nat.beq (Nat.land m n) 0 <;> rw [hm] at h
    · obtain ⟨k, hk, g⟩ := ih h; exact ⟨k, List.mem_cons_of_mem _ hk, g⟩
    · change (m ||| _).testBit j = true at h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ⟨m, List.mem_cons_self, Nat.eq_of_beq_eq_true hm, h⟩
      · obtain ⟨k, hk, g⟩ := ih h; exact ⟨k, List.mem_cons_of_mem _ hk, g⟩

/-- All labels of the closure but the state 19. -/
def full : ℕ := 2 ^ 53 - 1 - 2 ^ 19

/-- The labels of a colouring, active and horizontal. -/
def famS (s : ℕ) : Finset ℕ := actC.filter fun i => s.testBit i = true
def famK (s : ℕ) : Finset ℕ := horC.filter fun i => s.testBit i = true

/-- Every member of `fam` is a colouring of the closure with the state at 0. -/
theorem fam_good : ∀ s ∈ fam, Good (bit rowsC) 53 19 actC horC (famS s) (famK s) := by
  have h : ∀ s ∈ fam, (∀ i ∈ famS s, ∀ j ∈ famS s, i ≠ j → bit rowsC i j = false) ∧
      (∀ i ∈ famS s, ∀ k ∈ famK s, bit rowsC k i = false) ∧
      (∀ k ∈ famK s, ∀ m ∈ famK s, k ≠ m → bit rowsC k m = false) ∧
      (∀ i ∈ famS s, ∀ j ∈ famS s, ∀ h ∈ horC, bit rowsC h i = true → ∀ k ∈ horC,
        bit rowsC k j = true → bit rowsC h k = false) ∧
      (∀ i ∈ actC, ∀ j ∈ actC, bit rowsC i j = true → i ∈ famS s ∨ j ∈ famS s ∨
        ∃ k ∈ famS s ∪ famK s, bit rowsC k i = true ∧ bit rowsC k j = true) := by decide +kernel
  have h1 : ∀ i ∈ actC, ∃ u ∈ Finset.range 53, bit rowsC i u ≠ bit rowsC 19 u := by decide +kernel
  have h2 : ∀ i ∈ actC, ∃ h ∈ horC, bit rowsC h i = true := by decide +kernel
  intro s hs
  obtain ⟨a1, a2, a3, a4, a5⟩ := h s hs
  exact ⟨goodC.lt, ⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩, goodC.active, goodC.horiz, a1,
    a2, a3, fun i hi => h1 i (Finset.mem_filter.1 hi).1, fun i hi => h2 i (Finset.mem_filter.1 hi).1,
    a4, a5⟩

/-- A colouring has the partner of the horizontal direction that a chosen active ray forbids. -/
theorem fam_mate : ∀ s ∈ fam, ∀ i ∈ famS s, ∀ h ∈ horC, bit rowsC h i = true → ∀ m ∈ horC,
    bit rowsC h m = true → m ∈ famK s := by decide +kernel

theorem hor_mate : ∀ h ∈ horC, ∃ m ∈ horC, bit rowsC h m = true := by decide +kernel

/-- Labels are 1 in some member of `fam` and 0 in another. -/
theorem fam_one : ∀ i ∈ actC ∪ horC, (∃ s ∈ fam, s.testBit i = true) ∧ ∃ s ∈ fam, s.testBit i = false := by
  decide +kernel

theorem apartC_check : (List.range 53).all (fun i =>
    Nat.beq (Nat.lor (apartC.getD i 0) (unionWith fam i)) full || Nat.beq i 19) = true := by
  decide +kernel

/-! ### Right angles modulo `T⁴ + 2 T² - 1`, `T = 1000`: a fast test that two rays are not at a right angle -/

def modulus : ℕ := 1000 ^ 4 + 2 * 1000 ^ 2 - 1

/-- The value at `t = 1000`. -/
def Zev (x : Z4) : ℤ := x.a + x.b * 1000 + x.c * 1000 ^ 2 + x.d * 1000 ^ 3

theorem Zev_dot (u v : Fin 3 → Z4) :
    ((modulus : ℕ) : ℤ) ∣ Zev (dotZ u v) - (Zev (u 0) * Zev (v 0) + Zev (u 1) * Zev (v 1) + Zev (u 2) * Zev (v 2)) := by
  have hm : ∀ x y : Z4, ∃ k, Zev (x.mul y) = Zev x * Zev y + modulus * k := fun x y =>
    ⟨-(x.b * y.d + x.c * y.c + x.d * y.b) - 1000 * (x.c * y.d + x.d * y.c) - x.d * y.d * (1000 ^ 2 - 2), by
      simp only [Zev, Z4.mul, modulus]; push_cast; ring⟩
  have ha : ∀ x y : Z4, Zev (x.add y) = Zev x + Zev y := fun x y => by
    simp only [Zev, Z4.add]; ring
  obtain ⟨a, h0⟩ := hm (u 0) (v 0)
  obtain ⟨b, h1⟩ := hm (u 1) (v 1)
  obtain ⟨c, h2⟩ := hm (u 2) (v 2)
  exact ⟨a + b + c, by rw [dotZ, ha, ha, h0, h1, h2]; ring⟩

/-- `r` are the residues of `u`. -/
def isRes (u : Fin 3 → Z4) (r0 r1 r2 : ℕ) : Bool :=
  decide ((Zev (u 0) - r0) % modulus = 0 ∧ (Zev (u 1) - r1) % modulus = 0 ∧
    (Zev (u 2) - r2) % modulus = 0)

/-- True if the residues say "not at a right angle". -/
def off (r0 r1 r2 q0 q1 q2 : ℕ) : Bool :=
  !Nat.beq (Nat.mod (Nat.add (Nat.add (Nat.mul r0 q0) (Nat.mul r1 q1)) (Nat.mul r2 q2)) 1000001999999) 0

theorem off_spec {u v : Fin 3 → Z4} {r0 r1 r2 q0 q1 q2 : ℕ} (hu : isRes u r0 r1 r2 = true)
    (hv : isRes v q0 q1 q2 = true) (h : off r0 r1 r2 q0 q1 q2 = true) : dotZ u v ≠ ⟨0, 0, 0, 0⟩ := by
  intro h0
  obtain ⟨a0, a1, a2⟩ := of_decide_eq_true hu
  obtain ⟨b0, b1, b2⟩ := of_decide_eq_true hv
  obtain ⟨c0, a0⟩ := Int.dvd_of_emod_eq_zero a0
  obtain ⟨c1, a1⟩ := Int.dvd_of_emod_eq_zero a1
  obtain ⟨c2, a2⟩ := Int.dvd_of_emod_eq_zero a2
  obtain ⟨d0, b0⟩ := Int.dvd_of_emod_eq_zero b0
  obtain ⟨d1, b1⟩ := Int.dvd_of_emod_eq_zero b1
  obtain ⟨d2, b2⟩ := Int.dvd_of_emod_eq_zero b2
  obtain ⟨k, hk⟩ := Zev_dot u v
  rw [h0] at hk
  have hz : Zev ⟨0, 0, 0, 0⟩ = 0 := by simp [Zev]
  rw [hz] at hk
  have h1 : ((modulus : ℕ) : ℤ) ∣ ((r0 * q0 + r1 * q1 + r2 * q2 : ℕ) : ℤ) := by
    refine ⟨-k - (c0 * Zev (v 0) + r0 * d0) - (c1 * Zev (v 1) + r1 * d1) - (c2 * Zev (v 2) + r2 * d2), ?_⟩
    push_cast
    linear_combination -hk - Zev (v 0) * a0 - r0 * b0 - Zev (v 1) * a1 - r1 * b1 - Zev (v 2) * a2 - r2 * b2
  have h2 : (r0 * q0 + r1 * q1 + r2 * q2) % 1000001999999 = 0 :=
    Nat.mod_eq_zero_of_dvd (by exact_mod_cast h1)
  simp only [off, Bool.not_eq_true'] at h
  exact Nat.ne_of_beq_eq_false h h2

/-- The residues of label `i` of the closure. -/
def clRes (i : ℕ) : ℕ × ℕ × ℕ := clR.getD i (0, 0, 0)

theorem clR_check : ∀ i ∈ Finset.range 53, isRes (clZ i) (clRes i).1 (clRes i).2.1 (clRes i).2.2 = true := by
  decide +kernel

/-- `b.nb` are exactly the neighbours of `b.z` in the closure. -/
def nbTest (b : Out) (i : ℕ) (r : ℕ × ℕ × ℕ) : Bool :=
  bif b.nb.testBit i then decide (dotZ (clZ i) b.z = ⟨0, 0, 0, 0⟩)
  else off r.1 r.2.1 r.2.2 b.r0 b.r1 b.r2

def nbLoop (b : Out) : List (ℕ × ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | r :: l, i => nbTest b i r && nbLoop b l (Nat.succ i)

theorem nb_0 : out0.all (fun b => nbLoop b clR 0) = true := by decide +kernel
theorem nb_1 : out1.all (fun b => nbLoop b clR 0) = true := by decide +kernel
theorem nb_2 : out2.all (fun b => nbLoop b clR 0) = true := by decide +kernel
theorem nb_3 : out3.all (fun b => nbLoop b clR 0) = true := by decide +kernel
theorem nb_4 : out4.all (fun b => nbLoop b clR 0) = true := by decide +kernel
theorem nb_5 : out5.all (fun b => nbLoop b clR 0) = true := by decide +kernel
theorem nb_6 : out6.all (fun b => nbLoop b clR 0) = true := by decide +kernel
theorem res_0 : out0.all (fun b => isRes b.z b.r0 b.r1 b.r2) = true := by decide +kernel
theorem res_1 : out1.all (fun b => isRes b.z b.r0 b.r1 b.r2) = true := by decide +kernel
theorem res_2 : out2.all (fun b => isRes b.z b.r0 b.r1 b.r2) = true := by decide +kernel
theorem res_3 : out3.all (fun b => isRes b.z b.r0 b.r1 b.r2) = true := by decide +kernel
theorem res_4 : out4.all (fun b => isRes b.z b.r0 b.r1 b.r2) = true := by decide +kernel
theorem res_5 : out5.all (fun b => isRes b.z b.r0 b.r1 b.r2) = true := by decide +kernel
theorem res_6 : out6.all (fun b => isRes b.z b.r0 b.r1 b.r2) = true := by decide +kernel

theorem outs_ne : outs.all (fun b => decide (b.z ≠ fun _ => ⟨0, 0, 0, 0⟩)) = true := by decide +kernel

theorem outs_some : outs.all (fun b => fam.any fun s => Nat.beq (Nat.land s b.nb) 0) = true := by
  decide +kernel

theorem outs_bad : outs.all (fun b =>
    Nat.beq (Nat.lor (Nat.lor b.bad b.nb) (unionOff fam b.nb)) full) = true := by decide +kernel

/-- Two labels are neighbours of a ray of the closure (the state included) or of a listed ray. -/
theorem outs_all : (List.range 53).all (fun i => Nat.beq i 19 ||
    Nat.beq (Nat.lor (2 ^ 19) (unionWith (rowsC ++ outs.map Out.nb) i)) (2 ^ 53 - 1)) = true := by
  decide +kernel

/-- `b`, `b'` have a common neighbour `i`, and there is a label `j` apart from `i` that no colouring
allows together with `b` or with `b'`. -/
def clash4 (b b' : Out) : Bool :=
  !Nat.beq (Nat.land b.nb b'.nb) 0 &&
    (!Nat.beq (Nat.land b.nb b'.nb) (2 ^ Nat.log2 (Nat.land b.nb b'.nb)) ||
      !Nat.beq (Nat.land (Nat.land (Nat.lor b.bad b.nb) (Nat.lor b'.bad b'.nb))
        (apartC.getD (Nat.log2 (Nat.land b.nb b'.nb)) 0)) 0)

/-- A neighbour of each is bad for the other. -/
def clash3 (b b' : Out) : Bool :=
  !Nat.beq (Nat.land b.bad b'.nb) 0 && !Nat.beq (Nat.land b'.bad b.nb) 0

/-- Clashing rays are not at a right angle. -/
def fine (b b' : Out) : Bool :=
  !(clash3 b b' || clash4 b b') || off b.r0 b.r1 b.r2 b'.r0 b'.r1 b'.r2

/-- All pairs, the first ray in `l`, the second in `l'`. -/
def allPairs (l l' : List Out) : Bool := l.all fun b => l'.all (fine b)

theorem pairs_00 : allPairs out0 out0 = true := by decide +kernel
theorem pairs_01 : allPairs out0 out1 = true := by decide +kernel
theorem pairs_02 : allPairs out0 out2 = true := by decide +kernel
theorem pairs_03 : allPairs out0 out3 = true := by decide +kernel
theorem pairs_04 : allPairs out0 out4 = true := by decide +kernel
theorem pairs_05 : allPairs out0 out5 = true := by decide +kernel
theorem pairs_06 : allPairs out0 out6 = true := by decide +kernel
theorem pairs_11 : allPairs out1 out1 = true := by decide +kernel
theorem pairs_12 : allPairs out1 out2 = true := by decide +kernel
theorem pairs_13 : allPairs out1 out3 = true := by decide +kernel
theorem pairs_14 : allPairs out1 out4 = true := by decide +kernel
theorem pairs_15 : allPairs out1 out5 = true := by decide +kernel
theorem pairs_16 : allPairs out1 out6 = true := by decide +kernel
theorem pairs_22 : allPairs out2 out2 = true := by decide +kernel
theorem pairs_23 : allPairs out2 out3 = true := by decide +kernel
theorem pairs_24 : allPairs out2 out4 = true := by decide +kernel
theorem pairs_25 : allPairs out2 out5 = true := by decide +kernel
theorem pairs_26 : allPairs out2 out6 = true := by decide +kernel
theorem pairs_33 : allPairs out3 out3 = true := by decide +kernel
theorem pairs_34 : allPairs out3 out4 = true := by decide +kernel
theorem pairs_35 : allPairs out3 out5 = true := by decide +kernel
theorem pairs_36 : allPairs out3 out6 = true := by decide +kernel
theorem pairs_44 : allPairs out4 out4 = true := by decide +kernel
theorem pairs_45 : allPairs out4 out5 = true := by decide +kernel
theorem pairs_46 : allPairs out4 out6 = true := by decide +kernel
theorem pairs_55 : allPairs out5 out5 = true := by decide +kernel
theorem pairs_56 : allPairs out5 out6 = true := by decide +kernel
theorem pairs_66 : allPairs out6 out6 = true := by decide +kernel

end SeventeenActive
