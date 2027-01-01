import BasisGraph.Recover

/-! # Restoring deleted bases in general position, over the rational numbers (section 2) -/

open Finset
open scoped Classical

namespace BasisGraph

/-- Vectors with rational coordinates. -/
abbrev Q3 := Fin 3 → ℚ

theorem dot3 (u v : Q3) : u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by simp [dotProduct, Fin.sum_univ_three]
theorem cr0 (u v : Q3) : crossProduct u v 0 = u 1 * v 2 - u 2 * v 1 := by simp [cross_apply]
theorem cr1 (u v : Q3) : crossProduct u v 1 = u 2 * v 0 - u 0 * v 2 := by simp [cross_apply]
theorem cr2 (u v : Q3) : crossProduct u v 2 = u 0 * v 1 - u 1 * v 0 := by simp [cross_apply]

theorem self_pos {u : Q3} (h : u ≠ 0) : 0 < u ⬝ᵥ u := by
  rw [dot3]
  by_contra k
  have h0 := mul_self_nonneg (u 0); have h1 := mul_self_nonneg (u 1); have h2 := mul_self_nonneg (u 2)
  have k0 : u 0 * u 0 = 0 := by linarith
  have k1 : u 1 * u 1 = 0 := by linarith
  have k2 : u 2 * u 2 = 0 := by linarith
  refine h (funext fun i => ?_)
  fin_cases i
  · exact mul_self_eq_zero.1 k0
  · exact mul_self_eq_zero.1 k1
  · exact mul_self_eq_zero.1 k2

theorem lagrange (u v : Q3) : crossProduct u v ⬝ᵥ crossProduct u v = (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2 := by
  simp only [dot3, cr0, cr1, cr2]; ring

theorem cross_ne {u v : Q3} (hu : u ≠ 0) (hv : v ≠ 0) (h : u ⬝ᵥ v = 0) : crossProduct u v ≠ 0 := fun k => by
  have := lagrange u v; rw [k, h, zero_dotProduct] at this; have := mul_pos (self_pos hu) (self_pos hv); linarith

theorem cross_symm {u v : Q3} (h : crossProduct u v ≠ 0) : crossProduct v u ≠ 0 := by rw [← cross_anticomm]; exact neg_ne_zero.2 h

theorem ne_of_dot {u v : Q3} (h : u ⬝ᵥ v ≠ 0) : u ≠ 0 := fun k => h (by rw [k, zero_dotProduct])

/-- Some coordinate axis is not parallel to a given vector. -/
theorem ex_cross {u : Q3} (h : u ≠ 0) : ∃ e : Q3, crossProduct u e ≠ 0 := by
  by_contra k; push Not at k
  refine h (funext fun i => ?_)
  have a := congrFun (k ![1, 0, 0]); have b := congrFun (k ![0, 1, 0])
  have a1 := a 1; have a2 := a 2; have b2 := b 2
  rw [cr1] at a1; rw [cr2] at a2 b2
  simp at a1 a2 b2
  fin_cases i
  · exact b2
  · exact a2
  · exact a1

/-! ### Generic choices -/

/-- The condition holds outside the zero set of a nonzero polynomial. -/
def Gen (C : Q3 → Prop) : Prop := ∃ P : MvPolynomial (Fin 3) ℚ, P ≠ 0 ∧ ∀ w, MvPolynomial.eval w P ≠ 0 → C w

theorem Gen.ex {C : Q3 → Prop} (h : Gen C) : ∃ w, C w := by
  obtain ⟨P, h0, hP⟩ := h
  by_contra k; push Not at k
  exact h0 (MvPolynomial.funext fun w => by rw [map_zero]; by_contra n; exact k w (hP w n))

theorem Gen.and {C D : Q3 → Prop} (h : Gen C) (h' : Gen D) : Gen fun w => C w ∧ D w := by
  obtain ⟨P, h0, hP⟩ := h; obtain ⟨Q, k0, hQ⟩ := h'
  refine ⟨P * Q, mul_ne_zero h0 k0, fun w hw => ?_⟩
  rw [map_mul] at hw
  exact ⟨hP w (left_ne_zero_of_mul hw), hQ w (right_ne_zero_of_mul hw)⟩

theorem Gen.all {ι : Type*} (s : Finset ι) {C : ι → Q3 → Prop} (h : ∀ i ∈ s, Gen (C i)) : Gen fun w => ∀ i ∈ s, C i w := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun _ _ _ hi => absurd hi (notMem_empty _)⟩
  | insert a s _ ih =>
    obtain ⟨P, h0, hP⟩ := (h a (mem_insert_self _ _)).and (ih fun i hi => h i (mem_insert_of_mem hi))
    refine ⟨P, h0, fun w hw i hi => ?_⟩
    rcases mem_insert.1 hi with rfl | hi
    · exact (hP w hw).1
    · exact (hP w hw).2 i hi

theorem Gen.mono {C D : Q3 → Prop} (h : Gen C) (k : ∀ w, C w → D w) : Gen D := let ⟨P, h0, hP⟩ := h; ⟨P, h0, fun w hw => k w (hP w hw)⟩

/-- The linear form of a vector. -/
noncomputable def lin (u : Q3) : MvPolynomial (Fin 3) ℚ := .C (u 0) * .X 0 + .C (u 1) * .X 1 + .C (u 2) * .X 2
theorem eval_lin (u w : Q3) : MvPolynomial.eval w (lin u) = w ⬝ᵥ u := by simp [lin, dot3]; ring

theorem gen_poly (P : MvPolynomial (Fin 3) ℚ) {f : Q3 → ℚ} (e : ∀ w, MvPolynomial.eval w P = f w) {w : Q3} (h : f w ≠ 0) : Gen fun w => f w ≠ 0 :=
  ⟨P, fun k => h (by rw [← e, k, map_zero]), fun w hw => by rwa [e] at hw⟩

theorem gen_lin {u : Q3} (h : u ≠ 0) : Gen fun w => w ⬝ᵥ u ≠ 0 := gen_poly (lin u) (eval_lin u) (self_pos h).ne'

/-- A vector in general position to finitely many others. -/
theorem free_ray {ι : Type*} (s : Finset ι) (x : ι → Q3) (h : ∀ i ∈ s, x i ≠ 0) :
    ∃ w : Q3, w ≠ 0 ∧ ∀ i ∈ s, x i ⬝ᵥ w ≠ 0 ∧ crossProduct (x i) w ≠ 0 := by
  have g : Gen fun w => w ≠ 0 ∧ ∀ i ∈ s, x i ⬝ᵥ w ≠ 0 ∧ crossProduct (x i) w ≠ 0 := by
    refine Gen.and ((gen_lin (u := ![1, 0, 0]) (fun k => by simpa using congrFun k 0)).mono fun w hw => ne_of_dot hw) (Gen.all s fun i hi => ?_)
    refine Gen.and ((gen_lin (h i hi)).mono fun w hw => by rwa [dotProduct_comm]) ?_
    obtain ⟨e, he⟩ := ex_cross (h i hi)
    refine (gen_lin he).mono fun w hw k => hw ?_
    have : w ⬝ᵥ crossProduct (x i) e = -(crossProduct (x i) w ⬝ᵥ e) := by simp only [dot3, cr0, cr1, cr2]; ring
    rw [this, k, zero_dotProduct, neg_zero]
  exact g.ex

/-- **Turning a base about an old ray**: two further rays of a base at `r` in general position to finitely many rays not parallel to `r`. -/
theorem two_rays {ι : Type*} (s : Finset ι) (x : ι → Q3) {r : Q3} (hr : r ≠ 0) (h : ∀ i ∈ s, crossProduct (x i) r ≠ 0) :
    ∃ a c : Q3, a ≠ 0 ∧ c ≠ 0 ∧ r ⬝ᵥ a = 0 ∧ r ⬝ᵥ c = 0 ∧ a ⬝ᵥ c = 0 ∧
      ∀ i ∈ s, (x i ⬝ᵥ a ≠ 0 ∧ crossProduct (x i) a ≠ 0) ∧ x i ⬝ᵥ c ≠ 0 ∧ crossProduct (x i) c ≠ 0 := by
  have rr := self_pos hr
  obtain ⟨e, he⟩ := ex_cross hr
  have g : Gen fun w => w ⬝ᵥ crossProduct e r ≠ 0 ∧ ∀ i ∈ s, w ⬝ᵥ crossProduct (x i) r ≠ 0 ∧ w ⬝ᵥ ((r ⬝ᵥ x i) • r - (r ⬝ᵥ r) • x i) ≠ 0 := by
    refine (gen_lin (cross_symm he)).and (Gen.all s fun i hi => (gen_lin (h i hi)).and (gen_lin fun k => h i hi ?_))
    have : (r ⬝ᵥ r) • crossProduct (x i) r = -crossProduct ((r ⬝ᵥ x i) • r - (r ⬝ᵥ r) • x i) r := by
      ext j; fin_cases j <;> simp [cross_apply, dot3] <;> ring
    rw [k] at this; simp at this; exact this.resolve_left hr
  obtain ⟨w, w0, hw⟩ := g.ex
  have a0 : crossProduct r w ≠ 0 := by
    refine ne_of_dot (v := e) fun k => w0 ?_
    rw [← k]; simp only [dot3, cr0, cr1, cr2]; ring
  have ra : r ⬝ᵥ crossProduct r w = 0 := by simp only [dot3, cr0, cr1, cr2]; ring
  have c0 := cross_ne hr a0 ra
  refine ⟨crossProduct r w, crossProduct r (crossProduct r w), a0, c0, ra, ?_, ?_, fun i hi => ?_⟩
  · simp only [dot3, cr0, cr1, cr2]; ring
  · simp only [dot3, cr0, cr1, cr2]; ring
  obtain ⟨h1, h2⟩ := hw i hi
  have da : x i ⬝ᵥ crossProduct r w = w ⬝ᵥ crossProduct (x i) r := by simp only [dot3, cr0, cr1, cr2]; ring
  have dc : x i ⬝ᵥ crossProduct r (crossProduct r w) = w ⬝ᵥ ((r ⬝ᵥ x i) • r - (r ⬝ᵥ r) • x i) := by
    simp only [dot3, cr0, cr1, cr2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨⟨by rwa [da], fun k => h2 ?_⟩, by rwa [dc], fun k => h1 ?_⟩
  · have : x i ⬝ᵥ crossProduct r (crossProduct r w) = -(crossProduct (x i) (crossProduct r w) ⬝ᵥ r) := by simp only [dot3, cr0, cr1, cr2]; ring
    rw [← dc, this, k, zero_dotProduct, neg_zero]
  · have : (r ⬝ᵥ r) * (x i ⬝ᵥ crossProduct r w) = crossProduct (x i) (crossProduct r (crossProduct r w)) ⬝ᵥ r := by simp only [dot3, cr0, cr1, cr2]; ring
    rw [k, zero_dotProduct, da] at this; exact (mul_eq_zero.1 this).resolve_left rr.ne'

/-! ### One step -/

variable {B R : Type*} [Fintype B] [Fintype R] {t : B → Finset R}

theorem mem_cov {T : Finset B} {r : R} : r ∈ cov t T ↔ ∃ b ∈ T, r ∈ t b := by simp [cov]

/-- Two rays are in order: not parallel, and at a right angle exactly when they share a base of `T`. -/
def Fine (t : B → Finset R) (T : Finset B) (x : R → Q3) (r s : R) : Prop := crossProduct (x r) (x s) ≠ 0 ∧ (x r ⬝ᵥ x s = 0 ↔ ∃ b ∈ T, r ∈ t b ∧ s ∈ t b)

theorem Fine.symm {T : Finset B} {x : R → Q3} {r s : R} (h : Fine t T x r s) : Fine t T x s r :=
  ⟨cross_symm h.1, by rw [dotProduct_comm, h.2]; exact ⟨fun ⟨b, a, c, d⟩ => ⟨b, a, d, c⟩, fun ⟨b, a, c, d⟩ => ⟨b, a, d, c⟩⟩⟩

theorem placed_of {T : Finset B} {x : R → Q3} (h0 : ∀ r ∈ cov t T, x r ≠ 0) (h : ∀ r ∈ cov t T, ∀ s ∈ cov t T, r ≠ s → Fine t T x r s) : Placed t T x :=
  ⟨h0, fun r hr s hs n => (h r hr s hs n).1, fun r hr s hs n => (h r hr s hs n).2⟩

theorem loose_split (three : ∀ b, #(t b) = 3) {T : Finset B} {b : B} (l : Loose t T b) :
    ∃ r a c, r ≠ a ∧ r ≠ c ∧ a ≠ c ∧ t b = {r, a, c} ∧ a ∉ cov t (T.erase b) ∧ c ∉ cov t (T.erase b) := by
  obtain ⟨a, ha, c, hc, ac⟩ := one_lt_card.1 l.2
  rw [mem_filter] at ha hc
  have : #((t b).erase a |>.erase c) = 1 := by rw [card_erase_of_mem (mem_erase.2 ⟨ac.symm, hc.1⟩), card_erase_of_mem ha.1, three]
  obtain ⟨r, hr⟩ := card_eq_one.1 this
  have rm : r ∈ ((t b).erase a).erase c := by rw [hr]; exact mem_singleton_self r
  rw [mem_erase, mem_erase] at rm
  refine ⟨r, a, c, rm.2.1, rm.1, ac, ?_, ha.2, hc.2⟩
  ext z; rw [mem_insert, mem_insert, mem_singleton]
  constructor
  · intro hz; by_cases za : z = a
    · exact Or.inr (Or.inl za)
    by_cases zc : z = c
    · exact Or.inr (Or.inr zc)
    left; rw [← mem_singleton, ← hr]; exact mem_erase.2 ⟨zc, mem_erase.2 ⟨za, hz⟩⟩
  · rintro (rfl | rfl | rfl)
    · exact rm.2.2
    · exact ha.1
    · exact hc.1

/-- **A deleted base can be restored**, faithfully and with rational coordinates. -/
theorem restore (three : ∀ b, #(t b) = 3) {T : Finset B} {b : B} (l : Loose t T b) {x : R → Q3} (h : Placed t (T.erase b) x) : ∃ y, Placed t T y := by
  obtain ⟨r, a, c, ra, rc, ac, tb, na, nc⟩ := loose_split three l
  have bT := l.1
  let O := cov t (T.erase b)
  -- the ray `r`
  obtain ⟨ρ, ρ0, hρ, ρO⟩ : ∃ ρ : Q3, ρ ≠ 0 ∧ (∀ v ∈ O.erase r, crossProduct (x v) ρ ≠ 0 ∧ (r ∉ O → x v ⬝ᵥ ρ ≠ 0)) ∧ (r ∈ O → ρ = x r) := by
    by_cases hr : r ∈ O
    · exact ⟨x r, h.ne r hr, fun v hv => ⟨h.distinct v (mem_of_mem_erase hv) r hr (ne_of_mem_erase hv), fun k => absurd hr k⟩, fun _ => rfl⟩
    · obtain ⟨w, w0, hw⟩ := free_ray (O.erase r) x fun i hi => h.ne i (mem_of_mem_erase hi)
      exact ⟨w, w0, fun v hv => ⟨(hw v hv).2, fun _ => (hw v hv).1⟩, fun k => absurd k hr⟩
  obtain ⟨A, C, A0, C0, rA, rC, AC, hO⟩ := two_rays (O.erase r) x ρ0 fun v hv => (hρ v hv).1
  let y : R → Q3 := fun s => if s = a then A else if s = c then C else if s = r then ρ else x s
  have ya : y a = A := if_pos rfl
  have yc : y c = C := by simp [y, ac.symm]
  have yr : y r = ρ := by simp [y, ra, rc]
  have yO : ∀ v ∈ O.erase r, y v = x v := fun v hv => by
    have h1 := ne_of_mem_erase hv; have h2 := mem_of_mem_erase hv
    have n1 : v ≠ a := fun e => na (e ▸ h2)
    have n2 : v ≠ c := fun e => nc (e ▸ h2)
    simp [y, n1, n2, h1]
  have mb : ∀ {s}, s ∈ t b ↔ s = r ∨ s = a ∨ s = c := fun {s} => by rw [tb]; simp
  have nb : ∀ v ∈ O.erase r, v ∉ t b := fun v hv k => by
    have h1 := ne_of_mem_erase hv; have h2 := mem_of_mem_erase hv
    rcases mb.1 k with e | e | e
    · exact h1 e
    · exact na (e ▸ h2)
    · exact nc (e ▸ h2)
  have share : ∀ v ∈ O.erase r, ∀ s, (∃ d ∈ T, v ∈ t d ∧ s ∈ t d) ↔ ∃ d ∈ T.erase b, v ∈ t d ∧ s ∈ t d := fun v hv s =>
    ⟨fun ⟨d, hd, h1, h2⟩ => ⟨d, mem_erase.2 ⟨fun e => nb v hv (e ▸ h1), hd⟩, h1, h2⟩, fun ⟨d, hd, k⟩ => ⟨d, mem_of_mem_erase hd, k⟩⟩
  have sb : ∀ {s s'}, s ∈ t b → s' ∈ t b → ∃ d ∈ T, s ∈ t d ∧ s' ∈ t d := fun h1 h2 => ⟨b, bT, h1, h2⟩
  have cl : ∀ s ∈ cov t T, s ∈ O.erase r ∨ s = r ∨ s = a ∨ s = c := fun s hs => by
    obtain ⟨d, hd, k⟩ := mem_cov.1 hs
    by_cases e : d = b
    · exact Or.inr (mb.1 (e ▸ k))
    · by_cases sr : s = r
      · exact Or.inr (Or.inl sr)
      · exact Or.inl (mem_erase.2 ⟨sr, mem_cov.2 ⟨d, mem_erase.2 ⟨e, hd⟩, k⟩⟩)
  have fOO : ∀ v ∈ O.erase r, ∀ s ∈ O.erase r, v ≠ s → Fine t T y v s := fun v hv s hs n => by
    unfold Fine; rw [yO v hv, yO s hs, share v hv]
    exact ⟨h.distinct v (mem_of_mem_erase hv) s (mem_of_mem_erase hs) n, h.right v (mem_of_mem_erase hv) s (mem_of_mem_erase hs) n⟩
  have fOr : ∀ v ∈ O.erase r, Fine t T y v r := fun v hv => by
    unfold Fine; rw [yO v hv, yr, share v hv]
    refine ⟨(hρ v hv).1, ?_⟩
    by_cases hr : r ∈ O
    · rw [ρO hr]; exact h.right v (mem_of_mem_erase hv) r hr (ne_of_mem_erase hv)
    · exact iff_of_false ((hρ v hv).2 hr) fun ⟨d, hd, _, k⟩ => hr (mem_cov.2 ⟨d, hd, k⟩)
  have fOa : ∀ v ∈ O.erase r, Fine t T y v a := fun v hv => by
    unfold Fine; rw [yO v hv, ya, share v hv]
    exact ⟨(hO v hv).1.2, iff_of_false (hO v hv).1.1 fun ⟨d, hd, _, k⟩ => na (mem_cov.2 ⟨d, hd, k⟩)⟩
  have fOc : ∀ v ∈ O.erase r, Fine t T y v c := fun v hv => by
    unfold Fine; rw [yO v hv, yc, share v hv]
    exact ⟨(hO v hv).2.2, iff_of_false (hO v hv).2.1 fun ⟨d, hd, _, k⟩ => nc (mem_cov.2 ⟨d, hd, k⟩)⟩
  have hr : r ∈ t b := mb.2 (Or.inl rfl)
  have ha : a ∈ t b := mb.2 (Or.inr (Or.inl rfl))
  have hc : c ∈ t b := mb.2 (Or.inr (Or.inr rfl))
  have fra : Fine t T y r a := by unfold Fine; rw [yr, ya]; exact ⟨cross_ne ρ0 A0 rA, iff_of_true rA (sb hr ha)⟩
  have frc : Fine t T y r c := by unfold Fine; rw [yr, yc]; exact ⟨cross_ne ρ0 C0 rC, iff_of_true rC (sb hr hc)⟩
  have fac : Fine t T y a c := by unfold Fine; rw [ya, yc]; exact ⟨cross_ne A0 C0 AC, iff_of_true AC (sb ha hc)⟩
  refine ⟨y, placed_of (fun s hs => ?_) fun s hs s' hs' n => ?_⟩
  · rcases cl s hs with k | rfl | rfl | rfl
    · rw [yO s k]; exact h.ne s (mem_of_mem_erase k)
    · rw [yr]; exact ρ0
    · rw [ya]; exact A0
    · rw [yc]; exact C0
  · rcases cl s hs with k | rfl | rfl | rfl <;> rcases cl s' hs' with k' | rfl | rfl | rfl
    · exact fOO s k s' k' n
    · exact fOr s k
    · exact fOa s k
    · exact fOc s k
    · exact (fOr s' k').symm
    · exact absurd rfl n
    · exact fra
    · exact frc
    · exact (fOa s' k').symm
    · exact fra.symm
    · exact absurd rfl n
    · exact fac
    · exact (fOc s' k').symm
    · exact frc.symm
    · exact fac.symm
    · exact absurd rfl n

/-- **Peeling keeps the answer**: a faithful rational placement of what remains extends to everything. -/
theorem peel_placed (three : ∀ b, #(t b) = 3) {T T' : Finset B} (p : Peel t T T') (h : ∃ x, Placed t T' x) : ∃ x, Placed t T x := by
  induction p with
  | refl => exact h
  | step b l _ ih => obtain ⟨x, hx⟩ := ih h; exact restore three l hx

/-- If everything can be deleted there is a faithful rational placement. -/
theorem peel_empty (three : ∀ b, #(t b) = 3) {T : Finset B} (p : Peel t T ∅) : ∃ x, Placed t T x :=
  peel_placed three p ⟨fun _ => 0, ⟨fun _ h => by simp [cov] at h, fun _ h => by simp [cov] at h, fun _ h => by simp [cov] at h⟩⟩

/-! ### Different components -/

/-- A reflection, without denominators. -/
def refl (w v : Q3) : Q3 := (w ⬝ᵥ w) • v - (2 * (w ⬝ᵥ v)) • w

theorem refl_dot (w u v : Q3) : refl w u ⬝ᵥ refl w v = (w ⬝ᵥ w) ^ 2 * (u ⬝ᵥ v) := by
  simp only [refl, dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem refl_gen {u v : Q3} (hu : u ≠ 0) (hv : v ≠ 0) : Gen fun w => v ⬝ᵥ refl w u ≠ 0 := by
  have e : ∀ w, v ⬝ᵥ refl w u = (w ⬝ᵥ w) * (v ⬝ᵥ u) - 2 * ((w ⬝ᵥ u) * (w ⬝ᵥ v)) := fun w => by
    simp only [refl, dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have p : ∀ w, MvPolynomial.eval w ((.X 0 * .X 0 + .X 1 * .X 1 + .X 2 * .X 2) * .C (v ⬝ᵥ u) - .C 2 * (lin u * lin v)) = v ⬝ᵥ refl w u := fun w => by
    rw [e]; simp only [map_sub, map_mul, map_add, eval_lin, MvPolynomial.eval_C, MvPolynomial.eval_X, dot3 w w]
  by_cases k : v ⬝ᵥ u = 0
  · refine gen_poly _ p (w := u + v) ?_
    have h1 : (u + v) ⬝ᵥ u = u ⬝ᵥ u := by rw [add_dotProduct, k, add_zero]
    have h2 : (u + v) ⬝ᵥ v = v ⬝ᵥ v := by rw [add_dotProduct, dotProduct_comm u v, k, zero_add]
    rw [e, k, h1, h2]; have := mul_pos (self_pos hu) (self_pos hv); intro h; linarith
  · obtain ⟨z, hz⟩ := ex_cross hu
    refine gen_poly _ p (w := crossProduct u z) ?_
    have h1 : crossProduct u z ⬝ᵥ u = 0 := by simp only [dot3, cr0, cr1, cr2]; ring
    rw [e, h1]; simp only [zero_mul, mul_zero, sub_zero]; exact mul_ne_zero (self_pos hz).ne' k

/-- **Two placements on disjoint sets of rays can be put in general relative position.** -/
theorem union_placed {T T' : Finset B} (d : Disjoint (cov t T) (cov t T')) {x y : R → Q3} (hx : Placed t T x) (hy : Placed t T' y) : ∃ z, Placed t (T ∪ T') z := by
  have g : Gen fun w => w ⬝ᵥ ![1, 0, 0] ≠ 0 ∧ ∀ r ∈ cov t T, ∀ s ∈ cov t T', x r ⬝ᵥ refl w (y s) ≠ 0 ∧ crossProduct (x r) (refl w (y s)) ≠ 0 := by
    refine (gen_lin (fun k => by simpa using congrFun k 0)).and (Gen.all _ fun r hr => Gen.all _ fun s hs => (refl_gen (hy.ne s hs) (hx.ne r hr)).and ?_)
    obtain ⟨e, he⟩ := ex_cross (hx.ne r hr)
    refine (refl_gen (hy.ne s hs) he).mono fun w hw k => hw ?_
    have : crossProduct (x r) e ⬝ᵥ refl w (y s) = -(crossProduct (x r) (refl w (y s)) ⬝ᵥ e) := by simp only [dot3, cr0, cr1, cr2]; ring
    rw [this, k, zero_dotProduct, neg_zero]
  obtain ⟨w, w0, hw⟩ := g.ex
  have ww := self_pos (ne_of_dot w0)
  have nd : ∀ s ∈ cov t T', s ∉ cov t T := fun s hs k => disjoint_left.1 d k hs
  let z : R → Q3 := fun s => if s ∈ cov t T then x s else refl w (y s)
  have z1 : ∀ s ∈ cov t T, z s = x s := fun s hs => if_pos hs
  have z2 : ∀ s ∈ cov t T', z s = refl w (y s) := fun s hs => if_neg (nd s hs)
  have cu : ∀ s ∈ cov t (T ∪ T'), s ∈ cov t T ∨ s ∈ cov t T' := fun s hs => by
    obtain ⟨b, hb, k⟩ := mem_cov.1 hs
    exact (mem_union.1 hb).imp (fun q => mem_cov.2 ⟨b, q, k⟩) fun q => mem_cov.2 ⟨b, q, k⟩
  have sh : ∀ r s, (∃ b ∈ T ∪ T', r ∈ t b ∧ s ∈ t b) ↔ (∃ b ∈ T, r ∈ t b ∧ s ∈ t b) ∨ ∃ b ∈ T', r ∈ t b ∧ s ∈ t b := fun r s => by
    simp only [mem_union, or_and_right, exists_or]
  have f1 : ∀ r ∈ cov t T, ∀ s ∈ cov t T, r ≠ s → Fine t (T ∪ T') z r s := fun r hr s hs n => by
    unfold Fine; rw [z1 r hr, z1 s hs, sh, or_iff_left fun ⟨b, hb, k, _⟩ => nd r (mem_cov.2 ⟨b, hb, k⟩) hr]
    exact ⟨hx.distinct r hr s hs n, hx.right r hr s hs n⟩
  have f2 : ∀ r ∈ cov t T', ∀ s ∈ cov t T', r ≠ s → Fine t (T ∪ T') z r s := fun r hr s hs n => by
    unfold Fine; rw [z2 r hr, z2 s hs, sh, or_iff_right fun ⟨b, hb, k, _⟩ => nd r hr (mem_cov.2 ⟨b, hb, k⟩)]
    have p2 : (w ⬝ᵥ w) ^ 2 ≠ 0 := (pow_pos ww 2).ne'
    refine ⟨fun k => hy.distinct r hr s hs n ?_, by rw [refl_dot, mul_eq_zero, or_iff_right p2]; exact hy.right r hr s hs n⟩
    have l := lagrange (refl w (y r)) (refl w (y s))
    rw [k, refl_dot, refl_dot, refl_dot, zero_dotProduct] at l
    have l' := lagrange (y r) (y s)
    by_contra c
    have := mul_pos (pow_pos ww 4) (self_pos c)
    rw [l'] at this; linarith
  have f3 : ∀ r ∈ cov t T, ∀ s ∈ cov t T', Fine t (T ∪ T') z r s := fun r hr s hs => by
    unfold Fine; rw [z1 r hr, z2 s hs, sh]
    exact ⟨(hw r hr s hs).2, iff_of_false (hw r hr s hs).1 fun k => k.elim (fun ⟨b, hb, _, k⟩ => nd s hs (mem_cov.2 ⟨b, hb, k⟩)) fun ⟨b, hb, k, _⟩ => nd r (mem_cov.2 ⟨b, hb, k⟩) hr⟩
  refine ⟨z, placed_of (fun s hs => ?_) fun r hr s hs n => ?_⟩
  · rcases cu s hs with k | k
    · rw [z1 s k]; exact hx.ne s k
    · rw [z2 s k]; intro e
      have := refl_dot w (y s) (y s)
      rw [e, zero_dotProduct] at this; have := mul_pos (pow_pos ww 2) (self_pos (hy.ne s k)); linarith
  · rcases cu r hr with k | k <;> rcases cu s hs with k' | k'
    · exact f1 r k s k' n
    · exact f3 r k s k'
    · exact (f3 s k' r k).symm
    · exact f2 r k s k' n

end BasisGraph
