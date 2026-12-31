import ArcCharges.CertPeres

/-! # The certificate of the 31 rays of Conway and Kochen (math-model 060k, sections 4 and 5), checked by the kernel -/

open scoped InnerProductSpace
open TriangleRules FrameRings MeasureTheory Real

namespace ArcCharges

/-! ### Conway-Kochen, 31 rays: right angles and signs -/

/-- The rays of Conway and Kochen, whole numbers. -/
noncomputable def ck (i : Fin 31) : E := HalfTurn.toE (HalfTurn.ck i)

def ckR (i j : Fin 31) : Bool := HalfTurn.bit HalfTurn.ckPerp i j
def ckBook : Book (Fin 31) := book ckRows

theorem ckR_iff (i j : Fin 31) : ckR i j = true ↔ ⟪ck i, ck j⟫_ℝ = 0 := by
  have h : ∀ i j, ckR i j = decide (HalfTurn.dot2 (HalfTurn.ck i) (HalfTurn.ck j) = (0, 0)) := by decide +kernel
  rw [h, decide_eq_true_eq, ck, ck, HalfTurn.inner_toE, HalfTurn.toR_zero]

/-- The determinant in `ℤ[√2]`. -/
def det2 (u v w : HalfTurn.Vec) : HalfTurn.Z2 :=
  let m (a b c d : HalfTurn.Z2) : HalfTurn.Z2 := HalfTurn.mul2 a b - HalfTurn.mul2 c d
  HalfTurn.mul2 u.1 (m v.2.1 w.2.2 v.2.2 w.2.1) - HalfTurn.mul2 u.2.1 (m v.1 w.2.2 v.2.2 w.1) + HalfTurn.mul2 u.2.2 (m v.1 w.2.1 v.2.1 w.1)

def sign2 (z : HalfTurn.Z2) : SignType := if z = (0, 0) then 0 else if HalfTurn.pos2 z then 1 else -1

theorem toR_add (a b : HalfTurn.Z2) : HalfTurn.toR (a + b) = HalfTurn.toR a + HalfTurn.toR b := by
  simp only [HalfTurn.toR, Prod.fst_add, Prod.snd_add]; push_cast; ring

theorem toR_sub (a b : HalfTurn.Z2) : HalfTurn.toR (a - b) = HalfTurn.toR a - HalfTurn.toR b := by
  simp only [HalfTurn.toR, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

theorem sign2_eq (z : HalfTurn.Z2) : SignType.sign (HalfTurn.toR z) = sign2 z := by
  unfold sign2
  split_ifs with h1 h2
  · rw [HalfTurn.toR_zero.2 h1, _root_.sign_zero]
  · exact sign_pos (HalfTurn.toR_pos.2 h2)
  · refine sign_neg (lt_of_le_of_ne (not_lt.1 fun h => h2 (HalfTurn.toR_pos.1 h)) fun h => h1 (HalfTurn.toR_zero.1 h))

theorem det_toE (u v w : HalfTurn.Vec) : det3 (HalfTurn.toE u) (HalfTurn.toE v) (HalfTurn.toE w) = HalfTurn.toR (det2 u v w) := by
  simp only [det2, toR_add, toR_sub, HalfTurn.toR_mul]
  simp [det3, HalfTurn.toE]

def ckS (v a b : Fin 31) : SignType :=
  sign2 (HalfTurn.mul2 (det2 (HalfTurn.ck v) (HalfTurn.ck a) (HalfTurn.ck b)) (HalfTurn.dot2 (HalfTurn.ck a) (HalfTurn.ck b)))

theorem ckS_eq (v a b : Fin 31) : SignType.sign (side (ck v) (ck a) (ck b)) = ckS v a b := by
  unfold side ck ckS
  rw [det_toE, HalfTurn.inner_toE, ← HalfTurn.toR_mul, sign2_eq]

theorem ck_check : signCheck ckR ckS ckBook (List.finRange 31) 336 = true := by decide +kernel

theorem ck_total : total ckBook = 403588 := by decide +kernel

/-- **Conway-Kochen: in every system with these right angles and signs, no gap is used more than 336 times.** -/
theorem ck_load {x : Fin 31 → E} (hx : Rays x) (h : SameSigns ck x) : (∀ p ∈ ckBook, p.2.Valid x) ∧ (∀ p ∈ ckBook, 0 < p.1) ∧
    PivotsIn ckBook Finset.univ ∧ ∀ v ∈ Finset.univ, ∀ f g, Generic x ckBook v f g → load ckBook v (fun a => bit f g (x a)) ≤ 336 := by
  have := signCheck_load ck_check hx (fun a b r => h.orth a b ((ckR_iff a b).1 r)) (signs_of ckR_iff (fun v a b _ _ => ckS_eq v a b) h)
  rwa [List.toFinset_finRange] at this

theorem ck_ne (h : ∀ p ∈ ckBook, 0 < p.1) : ∃ p ∈ ckBook, 0 < p.1 := exists_pos (by decide +kernel) h

/-- **Conway-Kochen: the certificate** `100897/3360 = 30.02886...`.  Any finite system `X` of different directions that contains 31 rays with the
right angles and the signs of Conway-Kochen has more than `100897/3360` directions. -/
theorem ck_bound {L : Type*} [Fintype L] {X : L → E} {i : Fin 31 → L} (hx : Rays (X ∘ i)) (h : SameSigns ck (X ∘ i)) :
    (100897 : ℝ) / 3360 < Fintype.card L := by
  obtain ⟨h1, h2, h3, h4⟩ := ck_load hx h
  have c := counting_text h1 (ck_ne h2) h3 h4
  rw [ck_total, Finset.card_univ] at c
  exact bound_of_count hx (by norm_num) c (by norm_num)

end ArcCharges
