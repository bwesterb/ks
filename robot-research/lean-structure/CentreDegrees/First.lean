import CentreDegrees.Count
import WeightedWinners.Final

/-!
# The first count: the table before the second step
-/

open Classical TriangleRules

namespace CentreDegrees

open EndPrices WeightedWinners
open ThreeLoose (numExtra)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E}

/-- The nine classes and the numbers of the statement. -/
lemma cen_eq (S : Sys G x) (k : ℕ) : cen G k = (if k = 0 then cl G 0 0 else 0) + (if k = 1 then cl G 1 0 + cl G 1 1 else 0) +
    (if k = 2 then cl G 2 0 + cl G 2 1 + cl G 2 2 else 0) + (if k = 3 then cl G 3 0 + cl G 3 1 else 0) +
    (if k = 4 then cl G 4 0 else 0) := by
  have := Bows.classes S (R := ℕ) (fun m _ => if m = k then 1 else 0)
  unfold cen
  rw [← Finset.filter_filter, Finset.card_filter, this]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k) with rfl | rfl | rfl | rfl | rfl | h
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp [show ¬0 = k by omega, show ¬1 = k by omega, show ¬2 = k by omega, show ¬3 = k by omega,
      show ¬4 = k by omega, show ¬k = 0 by omega, show ¬k = 1 by omega, show ¬k = 2 by omega, show ¬k = 3 by omega,
      show ¬k = 4 by omega]

set_option linter.deprecated false

/-- All counts of the first step, in integers. -/
lemma counts (S : Sys G x) :
    cl G 0 0 + cl G 1 0 + cl G 1 1 + cl G 2 0 + cl G 2 1 + cl G 2 2 + cl G 3 0 + cl G 3 1 + cl G 4 0 = 4 ∧
    twoCC G = cl G 1 1 + cl G 2 1 + 2 * cl G 2 2 + cl G 3 1 ∧
    ∑ v with IsShared G v, mm G v = cl G 1 0 + cl G 1 1 + 2 * (cl G 2 0 + cl G 2 1 + cl G 2 2) +
      3 * (cl G 3 0 + cl G 3 1) + 4 * cl G 4 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have := Bows.classes S (R := ℕ) (fun _ _ => 1)
    have c := WeightedWinners.Bows.card_shared S
    rw [Finset.sum_const, smul_eq_mul, c] at this; simp only [Nat.cast_id] at this; omega
  · have := Bows.classes S (R := ℕ) (fun _ q => q)
    unfold twoCC; simp at this ⊢; rw [this]; ring
  · have := Bows.classes S (R := ℕ) (fun m _ => m)
    simp at this ⊢; rw [this]; ring

/-- The inequality of the first step without gains, times two. -/
lemma first_ineq (S : Sys G x) : (2 * 10 ^ 7 : ℤ) ≤ 25 * (2 * 311049 - 4 * 26240) +
      52480 * (2 * numExtra G - (cl G 1 0 + cl G 1 1 + 2 * (cl G 2 0 + cl G 2 1 + cl G 2 2) +
      3 * (cl G 3 0 + cl G 3 1) + 4 * cl G 4 0)) - 258569 * lack G
      + 68151 * (3 * cl G 3 0 + 2 * cl G 3 1) - 16333 * (2 * cl G 2 0 + cl G 2 1) + 16333 * heavy G
      + 2 * (234944 * (cl G 1 0 + cl G 1 1) + 469888 * (cl G 2 0 + cl G 2 1 + cl G 2 2) + 437737 * cl G 3 0 +
        481736 * cl G 3 1 + 622096 * cl G 4 0) := by
  have hT : IsTreat G x (fun _ _ => False) := fun _ _ h => h.elim
  have h := Bows.total S hT (g := fun _ => 0) fun v hv => by rw [sub_zero]; exact Bows.cost_private S hT hv
  have c0 : ∑ v with ¬IsShared G v, chosenBy G (fun _ _ => False) v = 0 :=
    Finset.sum_eq_zero fun v _ => by simp [chosenBy]
  have t0 : (({v | ¬IsShared G v ∧ Treated (fun _ _ => False) v} : Finset V).card : ℝ) = 0 := by
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨-, -, w, hw⟩ := Finset.mem_filter.1 hv
    exact hw
  rw [c0, t0, (counts S).2.2, Finset.sum_const_zero] at h
  have h : ((2 * 10 ^ 7 : ℤ) : ℝ) ≤ ((25 * (2 * 311049 - 4 * 26240) +
      52480 * (2 * numExtra G - (cl G 1 0 + cl G 1 1 + 2 * (cl G 2 0 + cl G 2 1 + cl G 2 2) +
      3 * (cl G 3 0 + cl G 3 1) + 4 * cl G 4 0)) - 258569 * lack G
      + 68151 * (3 * cl G 3 0 + 2 * cl G 3 1) - 16333 * (2 * cl G 2 0 + cl G 2 1) + 16333 * heavy G
      + 2 * (234944 * (cl G 1 0 + cl G 1 1) + 469888 * (cl G 2 0 + cl G 2 1 + cl G 2 2) + 437737 * cl G 3 0 +
        481736 * cl G 3 1 + 622096 * cl G 4 0) : ℤ) : ℝ) := by
    push_cast at h ⊢; linarith
  exact_mod_cast h

/-! ### The finite check of the table -/

/-- The hypotheses: parity, the matching of the CC, the deficient rays, the first inequality (with the largest possible
number `min (D - a40) (2 * a20 + a21)` of heavy neighbours). -/
def hyp (e D a10 a11 a20 a21 a22 a30 a31 a40 : ℕ) : Bool :=
  Nat.beq ((a11 + a21 + 2 * a22 + a31) % 2) 0 && (Nat.ble (a31 + 2 * a22) (a11 + a21) && (Nat.ble a40 D &&
  Nat.ble (2 * 10 ^ 7 + 52480 * (a10 + a11 + 2 * (a20 + a21 + a22) + 3 * (a30 + a31) + 4 * a40) + 258569 * D +
      16333 * (2 * a20 + a21) + 25 * (4 * 26240))
    (25 * (2 * 311049) + 104960 * e + 68151 * (3 * a30 + 2 * a31) +
      16333 * (bif Nat.ble (D - a40) (2 * a20 + a21) then D - a40 else 2 * a20 + a21) +
      2 * (234944 * (a10 + a11) + 469888 * (a20 + a21 + a22) + 437737 * a30 + 481736 * a31 + 622096 * a40))))

/-- The rows of `Table` and `SecondRow` and the ordinary allowance, for the numbers `n₁ … n₄` of centres of degree
1 to 4, twice the number `q` of CC, and the deficiency `D`. -/
def con (e D q n1 n2 n3 n4 : ℕ) : Bool :=
  if e = 34 then decide (D = 0 ∧ (n2 = 1 ∧ n3 = 3 ∧ n4 = 0 ∧ q ≤ 2 ∨ n2 = 0 ∧ n3 = 4 ∧ n4 = 0 ∧ q = 0 ∨
      n2 = 2 ∧ n3 = 2 ∧ n4 = 0 ∧ q = 4) ∨ n2 = 0 ∧ n3 = 3 ∧ n4 = 1 ∧ q = 0 ∧ D = 1)
  else if e = 35 then decide (D = 0 ∧ (n2 = 2 ∧ n3 = 2 ∧ n4 = 0 ∧ q ≤ 4 ∨ n2 = 1 ∧ n3 = 3 ∧ n4 = 0 ∧ q ≤ 2) ∨
      D ≤ 1 ∧ q = 0 ∧ (n2 = 0 ∧ n3 = 4 ∧ n4 = 0 ∨ n2 = 0 ∧ n3 = 3 ∧ n4 = 1) ∨ n2 = 1 ∧ n3 = 2 ∧ n4 = 1 ∧ q ≤ 2 ∧ D = 1)
  else if e = 36 then decide (D = 0 ∧ q ≤ 4 ∧ (n2 = 3 ∧ n3 = 1 ∧ n4 = 0 ∨ n2 = 2 ∧ n3 = 2 ∧ n4 = 0) ∨
      D ≤ 1 ∧ q ≤ 2 ∧ (n2 = 1 ∧ n3 = 3 ∧ n4 = 0 ∨ n2 = 1 ∧ n3 = 2 ∧ n4 = 1) ∨
      D ≤ 1 ∧ q = 0 ∧ (n2 = 0 ∧ n3 = 4 ∧ n4 = 0 ∨ n2 = 0 ∧ n3 = 3 ∧ n4 = 1) ∨ D ≤ 2 ∧ q = 0 ∧ n2 = 0 ∧ n3 = 2 ∧ n4 = 2 ∨
      n2 = 2 ∧ n3 = 1 ∧ n4 = 1 ∧ q ≤ 2 ∧ D = 1 ∨ n2 = 1 ∧ n3 = 1 ∧ n4 = 2 ∧ q = 2 ∧ D = 2)
  else Nat.ble (10 ^ 7 + 26240 * (n1 + 2 * n2 + 3 * n3 + 4 * n4))
    (234938 * n1 + 469875 * n2 + 562925 * n3 + 622096 * n4 + 50 * 155524 + 24 * 26240)

def rows (e D : ℕ) : Bool :=
  (List.range 5).all fun a10 => (List.range (5 - a10)).all fun a11 => (List.range (5 - a10 - a11)).all fun a20 =>
  (List.range (5 - a10 - a11 - a20)).all fun a21 => (List.range (5 - a10 - a11 - a20 - a21)).all fun a22 =>
  (List.range (5 - a10 - a11 - a20 - a21 - a22)).all fun a30 =>
  (List.range (5 - a10 - a11 - a20 - a21 - a22 - a30)).all fun a31 =>
    !hyp e D a10 a11 a20 a21 a22 a30 a31 (4 - a10 - a11 - a20 - a21 - a22 - a30 - a31) ||
      con e D (a11 + a21 + 2 * a22 + a31) (a10 + a11) (a20 + a21 + a22) (a30 + a31)
        (4 - a10 - a11 - a20 - a21 - a22 - a30 - a31)

theorem allRows_ok : ∀ i < 4, ∀ D < 9, rows (34 + i) D = true := by decide +kernel

lemma rows_spec {e D : ℕ} (h : rows e D = true) {a10 a11 a20 a21 a22 a30 a31 a40 : ℕ}
    (s : a10 + a11 + a20 + a21 + a22 + a30 + a31 + a40 = 4) (hh : hyp e D a10 a11 a20 a21 a22 a30 a31 a40 = true) :
    con e D (a11 + a21 + 2 * a22 + a31) (a10 + a11) (a20 + a21 + a22) (a30 + a31) a40 = true := by
  simp only [rows, List.all_eq_true, List.mem_range] at h
  have a := h a10 (by omega) a11 (by omega) a20 (by omega) a21 (by omega) a22 (by omega) a30 (by omega) a31 (by omega)
  rw [show 4 - a10 - a11 - a20 - a21 - a22 - a30 - a31 = a40 by omega, hh] at a
  simpa using a

set_option maxHeartbeats 1000000 in
/-- **The first count of 026e.** -/
theorem firstCount : FirstCount := by
  intro V _ G x S
  have h := first_ineq S
  obtain ⟨c1, c2, -⟩ := counts S
  have c3 := Bows.cc_match S
  have c4 := Bows.lack_ge S rfl
  have c5 : heavy G ≤ 2 * cl G 2 0 + cl G 2 1 := by have := Bows.sum_lt S; omega
  obtain ⟨b, hb⟩ := Bows.twoCC_even (G := G)
  have n1 := cen_eq S 1
  have n2 := cen_eq S 2
  have n3 := cen_eq S 3
  have n4 := cen_eq S 4
  norm_num at n1 n2 n3 n4
  have h34 := WeightedWinners.Sys.thirtyFour S
  have main : numExtra G ≤ 37 → con (numExtra G) (lack G) (twoCC G) (cen G 1) (cen G 2) (cen G 3) (cen G 4) = true := by
    intro h37
    have hD : lack G ≤ 8 := by
      by_contra hn
      have hn : 9 ≤ lack G := Nat.lt_of_not_le hn
      zify at hn h37 c1 c5
      have p1 := Int.natCast_nonneg (cl G 0 0); have p2 := Int.natCast_nonneg (cl G 1 0)
      have p3 := Int.natCast_nonneg (cl G 1 1); have p4 := Int.natCast_nonneg (cl G 2 0)
      have p5 := Int.natCast_nonneg (cl G 2 1); have p6 := Int.natCast_nonneg (cl G 2 2)
      have p7 := Int.natCast_nonneg (cl G 3 0); have p8 := Int.natCast_nonneg (cl G 3 1)
      have p9 := Int.natCast_nonneg (cl G 4 0)
      linarith
    have c0 : cl G 0 0 = 0 := by
      by_contra hn
      have hn : 1 ≤ cl G 0 0 := Nat.pos_of_ne_zero hn
      zify at hn h37 c1 c5
      have p2 := Int.natCast_nonneg (cl G 1 0)
      have p3 := Int.natCast_nonneg (cl G 1 1); have p4 := Int.natCast_nonneg (cl G 2 0)
      have p5 := Int.natCast_nonneg (cl G 2 1); have p6 := Int.natCast_nonneg (cl G 2 2)
      have p7 := Int.natCast_nonneg (cl G 3 0); have p8 := Int.natCast_nonneg (cl G 3 1)
      have p9 := Int.natCast_nonneg (cl G 4 0); have p10 := Int.natCast_nonneg (lack G)
      linarith
    have a := allRows_ok (numExtra G - 34) (by clear * - h37 h34; omega) (lack G) (by clear * - hD; omega)
    rw [show 34 + (numExtra G - 34) = numExtra G by clear * - h34; omega] at a
    rw [n1, n2, n3, n4, c2]
    refine rows_spec a (by clear * - c1 c0; omega) ?_
    simp only [hyp, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨by clear * - hb c2; omega, c3, by clear * - c4; omega, ?_⟩
    have key : ∀ t, heavy G ≤ t → 2 * 10 ^ 7 + 52480 * (cl G 1 0 + cl G 1 1 + 2 * (cl G 2 0 + cl G 2 1 + cl G 2 2) +
          3 * (cl G 3 0 + cl G 3 1) + 4 * cl G 4 0) + 258569 * lack G + 16333 * (2 * cl G 2 0 + cl G 2 1) +
          25 * (4 * 26240) ≤ 25 * (2 * 311049) + 104960 * numExtra G + 68151 * (3 * cl G 3 0 + 2 * cl G 3 1) + 16333 * t +
          2 * (234944 * (cl G 1 0 + cl G 1 1) + 469888 * (cl G 2 0 + cl G 2 1 + cl G 2 2) + 437737 * cl G 3 0 +
            481736 * cl G 3 1 + 622096 * cl G 4 0) := fun t ht => by
      zify at ht ⊢; linarith
    refine key _ ?_
    cases hb : Nat.ble (lack G - cl G 4 0) (2 * cl G 2 0 + cl G 2 1)
    · exact c5
    · rw [cond_true]; clear * - c4; omega
  clear h c1 c2 c3 c4 c5 n1 n2 n3 n4 hb
  refine ⟨h34, fun h36 => ?_, fun h37 => ?_⟩
  · have m := main (by clear * - h36; omega)
    unfold con at m
    rcases (by omega : numExtra G = 34 ∨ numExtra G = 35 ∨ numExtra G = 36) with e | e | e
    · rw [if_pos e] at m
      have m := of_decide_eq_true m
      by_cases hs : SecondRow G
      · exact Or.inr hs
      · refine Or.inl ⟨fun _ => ?_, fun e' => by omega, fun e' => by omega⟩
        simp only [SecondRow, Deg, e] at hs ⊢
        generalize cen G 2 = a at *; generalize cen G 3 = b at *; generalize cen G 4 = c at *
        generalize twoCC G = q at *; generalize lack G = D at *
        clear * - m hs
        rcases m with ⟨rfl, ⟨rfl, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> simp at hs ⊢ <;> omega
    · rw [if_neg (by omega), if_pos e] at m
      have m := of_decide_eq_true m
      by_cases hs : SecondRow G
      · exact Or.inr hs
      · refine Or.inl ⟨fun e' => by omega, fun _ => ?_, fun e' => by omega⟩
        simp only [SecondRow, Deg, e] at hs ⊢
        generalize cen G 2 = a at *; generalize cen G 3 = b at *; generalize cen G 4 = c at *
        generalize twoCC G = q at *; generalize lack G = D at *
        clear * - m hs
        rcases m with ⟨rfl, ⟨rfl, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, h⟩⟩ | ⟨h, rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ | ⟨rfl, rfl, rfl, h, rfl⟩ <;> simp at hs ⊢ <;> omega
    · rw [if_neg (by omega), if_neg (by omega), if_pos e] at m
      have m := of_decide_eq_true m
      by_cases hs : SecondRow G
      · exact Or.inr hs
      · refine Or.inl ⟨fun e' => by omega, fun e' => by omega, fun _ => ?_⟩
        simp only [SecondRow, Deg, e] at hs ⊢
        generalize cen G 2 = a at *; generalize cen G 3 = b at *; generalize cen G 4 = c at *
        generalize twoCC G = q at *; generalize lack G = D at *
        clear * - m hs
        rcases m with ⟨rfl, h, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ | ⟨h, h', ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ |
          ⟨h, rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ | ⟨h, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, h, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> simp at hs ⊢ <;> omega
  · have m := main (by omega)
    unfold con at m
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.ble_eq] at m
    exact m

end CentreDegrees
