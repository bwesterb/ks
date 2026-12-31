import TwoSidedRepairs.Widths
import TwoSidedRepairs.Repair

/-!
# Tables 3 and 5 of 027b with the extra conditions, checked by the kernel

`sideOK d Ω J Γ` is what `slot_arcs.py` checks, in whole numbers.  Table 3 passes with `Γ = 0` as it stands (only its first row is not
monotone), so the change of section 2 of 056ae (prefix maxima) is not needed; it is checked separately in `Mono.lean`.
-/

open Real Set NineRequired

namespace TwoSidedRepairs

/-- One row: `e` the threshold index, `w` the widths at the knots, `p` the weight. -/
def rowOK (e p O J G : ℕ) (w : ℕ → ℕ) : Bool :=
  Nat.beq p 0 || (Nat.ble (4 * O) p && Nat.ble (10000 * (J * O)) (3364 * (p * p)) && (List.range 49).all fun i =>
    Nat.blt i e || (List.range (49 - i)).all fun s => Nat.blt (48 - e) (i + s) ||
      (Nat.ble (w i) (w (i + s) + O) && Nat.ble (48 * w i) (48 * w (i + s) + J * s) &&
        Nat.ble (w i + w (48 - (i + s))) (w (48 - i) + w (i + s) + G)))

/-- All rows. -/
def sideOK (d : Data) (O J G : List ℕ) : Bool :=
  (List.range d.m).all fun t => rowOK (d.e t) (d.p t) (O.getD t 0) (J.getD t 0) (G.getD t 0) (d.w t)

/-- The corrections `Γ` of the rows. -/
def corr (G : List ℕ) (n : ℕ) (t : Fin n) : ℝ := (G.getD t 0 : ℕ)

theorem isSided {d : Data} {L B C D : ℕ} {O J G : List ℕ} (h : d.OK L B C) (hr : ActivePairs.IsRepair (fun t : Fin d.m => (d.p t : ℝ))
    (ActivePairs.width d) (ActivePairs.thr d) C D) (hs : sideOK d O J G = true) :
    IsSided (fun t : Fin d.m => (d.p t : ℝ)) (ActivePairs.width d) (ActivePairs.thr d) (corr G d.m) := by
  have gr := ActivePairs.isGrid h
  have T := ActivePairs.isTable h
  refine ⟨fun t hp => ?_, hr.zero, fun t => Nat.cast_nonneg _⟩
  unfold sideOK at hs
  rw [List.all_eq_true] at hs
  have hs := hs t (List.mem_range.2 t.2)
  unfold rowOK at hs
  rw [Bool.or_eq_true, Nat.beq_eq] at hs
  have hs := hs.resolve_left fun h => by rw [h] at hp; simp at hp
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, List.all_eq_true] at hs
  obtain ⟨⟨o1, o2⟩, hs⟩ := hs
  set Om := O.getD t 0
  set Jm := J.getD t 0
  set Gm := G.getD t 0
  have half := hr.half t
  have e2 : 2 * d.e t < 48 := by
    unfold ActivePairs.thr at half
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)] at half
    push_cast at half
    have : ((d.e t * 2 : ℕ) : ℝ) < ((1 * 48 : ℕ) : ℝ) := by push_cast; linarith
    have : d.e t * 2 < 1 * 48 := by exact_mod_cast this
    omega
  have kn : ∀ i j, d.e t ≤ i → i ≤ j → j ≤ 48 - d.e t → d.w t i ≤ d.w t j + Om ∧ 48 * d.w t i ≤ 48 * d.w t j + Jm * (j - i) ∧
      d.w t i + d.w t (48 - j) ≤ d.w t (48 - i) + d.w t j + Gm := by
    intro i j h1 h2 h3
    have := hs i (List.mem_range.2 (by omega))
    rw [Bool.or_eq_true, Nat.blt_eq, List.all_eq_true] at this
    have := (this.resolve_left (by omega)) (j - i) (List.mem_range.2 (by omega))
    rw [show i + (j - i) = j by omega, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.ble_eq] at this
    have := this.resolve_left (by omega)
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hN : 0 < 48 := by norm_num
  have thr : ActivePairs.thr d t = (d.e t : ℝ) / (48 : ℕ) := rfl
  have up : ∀ z, z < 1 - ActivePairs.thr d t → z ≤ ((48 - d.e t : ℕ) : ℝ) / (48 : ℕ) := by
    intro z hz
    rw [Nat.cast_sub (by omega), sub_div, div_self (by norm_num), ← thr]; exact hz.le
  have pos0 := hr.nonneg t
  refine ⟨hp, T.w_nonneg t, T.w_le t, hr.nonneg t, half, fun c h1 h2 h3 => hr.pos t c hp h1 h2 h3, fun c e hc he hs => ?_, fun c e hc he hs => ?_, Nat.cast_nonneg _⟩
  · have a1 : ActivePairs.width d t e - ActivePairs.width d t (1 - c) ≤ Om := by
      refine wid_drop (t := t) (W := fun (t : Fin d.m) k => (d.w t k : ℝ)) hN (lo := d.e t) (hi := 48 - d.e t) (by omega) (fun i j h1 h2 h3 => ?_) (by linarith) (by rw [← thr]; exact he.le)
        (by linarith) (up _ (by linarith))
      have : ((d.w t i : ℕ) : ℝ) ≤ ((d.w t j + Om : ℕ) : ℝ) := by exact_mod_cast (kn i j h1 h2 h3).1
      push_cast at this; linarith
    have a2 : ActivePairs.width d t e - ActivePairs.width d t (1 - c) ≤ Jm * (1 - c - e) := by
      have := wid_drop (t := t) (W := fun (t : Fin d.m) k => (d.w t k : ℝ) + (Jm : ℝ) * ((k : ℝ) / (48 : ℕ))) hN (Ω := 0) (lo := d.e t) (hi := 48 - d.e t) (by omega)
        (fun i j h1 h2 h3 => ?_) (y := e) (z := 1 - c) (by linarith) (by rw [← thr]; exact he.le) (by linarith) (up _ (by linarith))
      · rw [wid_add hN (t := t) (W := fun (t : Fin d.m) k => (d.w t k : ℝ)) (W' := fun (t : Fin d.m) k => (d.w t k : ℝ) + (Jm : ℝ) * ((k : ℝ) / (48 : ℕ))) (J := Jm) (fun k => rfl) (by linarith) (by linarith),
          wid_add hN (t := t) (W := fun (t : Fin d.m) k => (d.w t k : ℝ)) (W' := fun (t : Fin d.m) k => (d.w t k : ℝ) + (Jm : ℝ) * ((k : ℝ) / (48 : ℕ))) (J := Jm) (fun k => rfl) (by linarith) (by linarith)] at this
        unfold ActivePairs.width
        linarith
      · have : ((48 * d.w t i : ℕ) : ℝ) ≤ ((48 * d.w t j + Jm * (j - i) : ℕ) : ℝ) := by exact_mod_cast (kn i j h1 h2 h3).2.1
        push_cast [Nat.cast_sub h2] at this
        have e : (Jm : ℝ) * ((i : ℝ) / (48 : ℕ)) - (Jm : ℝ) * ((j : ℝ) / (48 : ℕ)) = -(Jm * ((j : ℝ) - i)) / 48 := by push_cast; ring
        push_cast at e ⊢
        linarith
    have b1 : 4 * (Om : ℝ) ≤ d.p t := by exact_mod_cast o1
    have b2 : ((10000 * (Jm * Om) : ℕ) : ℝ) ≤ ((3364 * (d.p t * d.p t) : ℕ) : ℝ) := by exact_mod_cast o2
    push_cast at b2
    exact cross_of hp (by linarith) (by linarith) hs a1 a2 b1 (by norm_num; linarith)
  · have := wid_drop (t := t) (W := fun (t : Fin d.m) k => (d.w t k : ℝ) - (d.w t (48 - k) : ℝ)) hN (Ω := Gm) (lo := d.e t) (hi := 48 - d.e t) (by omega)
        (fun i j h1 h2 h3 => ?_) (y := c) (z := 1 - e) (by linarith) (by rw [← thr]; exact hc.le) (by linarith) (up _ (by linarith))
    · rw [wid_refl hN (t := t) (W := fun (t : Fin d.m) k => (d.w t k : ℝ)) (W' := fun (t : Fin d.m) k => (d.w t k : ℝ) - (d.w t (48 - k) : ℝ)) (fun k => rfl) (by linarith) (by linarith),
        wid_refl hN (t := t) (W := fun (t : Fin d.m) k => (d.w t k : ℝ)) (W' := fun (t : Fin d.m) k => (d.w t k : ℝ) - (d.w t (48 - k) : ℝ)) (fun k => rfl) (by linarith) (by linarith), show 1 - (1 - e) = e by ring] at this
      change _ ≤ ((Gm : ℕ) : ℝ)
      unfold ActivePairs.width
      linarith
    · have : ((d.w t i + d.w t (48 - j) : ℕ) : ℝ) ≤ ((d.w t (48 - i) + d.w t j + Gm : ℕ) : ℝ) := by exact_mod_cast (kn i j h1 h2 h3).2.2
      push_cast at this
      linarith

/-! ### The two tables -/

def O3 : List ℕ := [1123009564]
def J3 : List ℕ := [53904459072]
def O5 : List ℕ := [184499028, 1945282273, 0, 0, 0, 0, 0, 0, 0, 50744668, 47466586]
def J5 : List ℕ := [4831906224, 93373549104, 0, 0, 0, 0, 0, 0, 0, 2435744064, 2278396128]
def G5 : List ℕ := [172409193, 43214369]

set_option maxRecDepth 100000 in
theorem side3 : sideOK table3 O3 J3 [] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem side5 : sideOK table5 O5 J5 G5 = true := by decide +kernel

theorem corr_sum (G : List ℕ) (n : ℕ) (h : G.length ≤ n) : ∑ t, corr G n t = (G.sum : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.sum_univ_add]
  have : ∀ i : Fin k, corr G (G.length + k) (Fin.natAdd G.length i) = 0 := fun i => by
    unfold corr; rw [List.getD_eq_default _ _ (by simp)]; simp
  simp only [this, Finset.sum_const_zero, add_zero]
  exact Data.sum_getD G _ rfl

/-- The sum of the corrections: 0 for table 3, `E = 215623562` for table 5. -/
theorem corr3 : ∑ t, corr [] table3.m t = 0 := by simp [corr]
theorem corr5 : ∑ t, corr G5 table5.m t = 215623562 := by
  rw [corr_sum _ _ (by decide)]; norm_num [G5]

theorem sided3 : IsSided (fun t : Fin table3.m => (table3.p t : ℝ)) (ActivePairs.width table3) (ActivePairs.thr table3) (corr [] table3.m) :=
  isSided table3_ok (ActivePairs.isRepair table3_ok ActivePairs.rep3 ActivePairs.pos3) side3
theorem sided5 : IsSided (fun t : Fin table5.m => (table5.p t : ℝ)) (ActivePairs.width table5) (ActivePairs.thr table5) (corr G5 table5.m) :=
  isSided table5_ok (ActivePairs.isRepair table5_ok ActivePairs.rep5 ActivePairs.pos5) side5

end TwoSidedRepairs
