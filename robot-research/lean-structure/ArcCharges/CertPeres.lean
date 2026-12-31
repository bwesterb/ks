import ArcCharges.Checker
import HalfTurn.Counts

/-! # The certificate of Peres' 33 rays (math-model 060k, sections 3 and 5), checked by the kernel -/

open scoped InnerProductSpace
open TriangleRules FrameRings MeasureTheory Real

namespace ArcCharges

/-- `x` has the right angles of `y`. -/
def SameRightAngles {V : Type*} (y x : V → E) : Prop := ∀ i j, ⟪y i, y j⟫_ℝ = 0 → ⟪x i, x j⟫_ℝ = 0

theorem exists_pos {V : Type*} {C : Book V} (h : 0 < C.length) (h2 : ∀ p ∈ C, 0 < p.1) : ∃ p ∈ C, 0 < p.1 := by
  obtain ⟨p, hp⟩ := List.exists_mem_of_length_pos h
  exact ⟨p, hp, h2 p hp⟩

/-- From (1) for the `n` names to the number of directions: different names are different directions. -/
theorem bound_of_count {n D t : ℕ} {L : Type*} [Fintype L] {X : L → E} {i : Fin n → L} (hx : Rays (X ∘ i)) (hD : 0 < D)
    (c : t < 40 * D * Fintype.card (Fin n)) {q : ℝ} (hq : q * (40 * D) = t) : q < Fintype.card L := by
  have inj : Function.Injective i := fun a b e => by
    by_contra h
    exact hx.apart a b h ⟨1, by rw [one_smul]; simp [e]⟩
  have l : Fintype.card (Fin n) ≤ Fintype.card L := Fintype.card_le_of_injective i inj
  have d : (0 : ℝ) < D := by exact_mod_cast hD
  have c' : (t : ℝ) < 40 * D * Fintype.card (Fin n) := by exact_mod_cast c
  have l' : (Fintype.card (Fin n) : ℝ) ≤ Fintype.card L := by exact_mod_cast l
  rw [← hq] at c'
  have : q < Fintype.card (Fin n) := by
    by_contra h
    have := mul_le_mul_of_nonneg_right (not_lt.1 h) (by positivity : (0 : ℝ) ≤ 40 * D)
    linarith
  linarith

/-- The signs in the form that the program needs. -/
theorem signs_of {n : ℕ} {y x : Fin n → E} {R : Fin n → Fin n → Bool} (hR : ∀ i j, R i j = true ↔ ⟪y i, y j⟫_ℝ = 0) {s : Fin n → Fin n → Fin n → SignType}
    (hs : ∀ v a b, R v a = true → R v b = true → SignType.sign (side (y v) (y a) (y b)) = s v a b) (h : SameSigns y x) (v : Fin n) :
    ∃ e : SignType, e ≠ 0 ∧ ∀ a b, (R v a = true ∨ R a v = true) → (R v b = true ∨ R b v = true) →
      SignType.sign (side (x v) (x a) (x b)) = e * s v a b := by
  obtain ⟨e, he, k⟩ := h.signs v
  have sw : ∀ a, (R v a = true ∨ R a v = true) → R v a = true := fun a h => h.elim id fun h => by
    rw [hR, real_inner_comm]; exact (hR _ _).1 h
  exact ⟨e, he, fun a b ha hb => by rw [k a b ((hR _ _).1 (sw a ha)) ((hR _ _).1 (sw b hb)), hs v a b (sw a ha) (sw b hb)]⟩

/-! ### Peres, 33 rays: right angles only -/

/-- The rays of Peres, exact numbers in `ℤ[√2]`. -/
noncomputable def peres (i : Fin 33) : E := HalfTurn.toE (HalfTurn.peres i)

def peresR (i j : Fin 33) : Bool := HalfTurn.bit HalfTurn.peresPerp i j
def peresBook : Book (Fin 33) := book peresRows

theorem peresR_iff (i j : Fin 33) : peresR i j = true ↔ ⟪peres i, peres j⟫_ℝ = 0 := by
  have h : ∀ i j, peresR i j = decide (HalfTurn.dot2 (HalfTurn.peres i) (HalfTurn.peres j) = (0, 0)) := by decide +kernel
  rw [h, decide_eq_true_eq, peres, peres, HalfTurn.inner_toE, HalfTurn.toR_zero]

theorem peres_check : bitCheck peresR peresBook (List.finRange 33) 4 = true := by decide +kernel

theorem peres_total : total peresBook = 5190 := by decide +kernel

/-- **Peres: in every system with these right angles, no gap is used more than 4 times**, whatever the order on the loops. -/
theorem peres_load {x : Fin 33 → E} (hx : Rays x) (h : SameRightAngles peres x) : (∀ p ∈ peresBook, p.2.Valid x) ∧ (∀ p ∈ peresBook, 0 < p.1) ∧
    PivotsIn peresBook Finset.univ ∧ ∀ v ∈ Finset.univ, ∀ f g, Generic x peresBook v f g → load peresBook v (fun a => bit f g (x a)) ≤ 4 := by
  have := bitCheck_load peres_check hx fun a b r => h a b ((peresR_iff a b).1 r)
  rwa [List.toFinset_finRange] at this

theorem peres_ne (h : ∀ p ∈ peresBook, 0 < p.1) : ∃ p ∈ peresBook, 0 < p.1 := exists_pos (by decide +kernel) h

/-- **Peres: the certificate** `519/16 = 32.4375`.  Any finite system `X` of different directions that contains 33 rays with the right angles of
Peres has more than `519/16` directions. -/
theorem peres_bound {L : Type*} [Fintype L] {X : L → E} {i : Fin 33 → L} (hx : Rays (X ∘ i)) (h : SameRightAngles peres (X ∘ i)) :
    (519 : ℝ) / 16 < Fintype.card L := by
  obtain ⟨h1, h2, h3, h4⟩ := peres_load hx h
  have c := counting_text h1 (peres_ne h2) h3 h4
  rw [peres_total, Finset.card_univ] at c
  exact bound_of_count hx (by norm_num) c (by norm_num)

/-- **Peres: the frames without an arc** have total length less than 9/16 of a quarter-turn (section 5), in every system with these right
angles. -/
theorem peres_idle {x : Fin 33 → E} (hx : Rays x) (h : SameRightAngles peres x) {e : Fin 33 → E × E} (he : ∀ v, IsFrame (x v) (e v).1 (e v).2) :
    ∑ v, volume.real {θ | θ ∈ Set.Ioc 0 (π / 2) ∧ load peresBook v (bits x (e v) θ) = 0} < 9 / 16 * (π / 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := peres_load hx h
  have := idle h1 (peres_ne h2) h3 (by norm_num) h4 he
  rw [peres_total, Finset.card_univ, Fintype.card_fin] at this
  norm_num at this ⊢; exact this

/-- The bit assignments at `v` that split the right angles between ALL its neighbours (as sets of neighbours). -/
def cuts (R : Fin 33 → Fin 33 → Bool) (v : Fin 33) : List (List (Fin 33)) :=
  let N := (List.finRange 33).filter (R v)
  N.sublists.filter fun S => !(N.any fun a => N.any fun a' => R a a' && decide (a ∈ S) == decide (a' ∈ S))

/-- **The numbers of section 3**, without fixing one bit, so twice those of the text (132, 114, 2, 16): 264 assignments, 228 of load 4,
4 of load 2, 32 of load 0. -/
theorem peres_cuts : let l := (List.finRange 33).flatMap fun v => (cuts peresR v).map fun S => sumAt (arcsAt peresBook v) fun a => decide (a ∈ S)
    l.length = 264 ∧ l.count 4 = 228 ∧ l.count 2 = 4 ∧ l.count 0 = 32 := by decide +kernel

end ArcCharges
