import SeventeenActive.Table
import SeventeenActive.Statement

/-! # The example with fifteen active rays needs two active rays outside its closure (030b, first step) -/

open scoped InnerProductSpace
open TriangleRules FifteenActive

namespace SeventeenActive

theorem clZ_ex {i : ℕ} (hi : i < 20) : clZ i = exZ i := by
  interval_cases i <;> rfl

theorem cl_ex {i : ℕ} (hi : i < 20) : cl i = ex i := by simp only [cl, ex, clZ_ex hi]

theorem cl_apply (i : ℕ) (k : Fin 3) : cl i k = (clZ i k).val := by
  fin_cases k <;> simp [cl]

theorem inner_cl (i j : ℕ) : ⟪cl i, cl j⟫_ℝ = (dotZ (clZ i) (clZ j)).val := by
  rw [inner_eq_dot]; simp only [dot, dotZ, cl_apply, val_add, val_mul]

/-- The table is the table of the coordinates: 53 times 53 dot products in the kernel. -/
theorem rowsC_fact : ∀ i ∈ Finset.range 53, ∀ j ∈ Finset.range 53,
    (dotZ (clZ i) (clZ j) = ⟨0, 0, 0, 0⟩ ↔ bit rowsC i j = true) := by decide +kernel

theorem cl_zero {i j : ℕ} (hi : i < 53) (hj : j < 53) :
    ⟪cl i, cl j⟫_ℝ = 0 ↔ bit rowsC i j = true := by
  rw [inner_cl, val_eq_zero]; exact rowsC_fact i (Finset.mem_range.2 hi) j (Finset.mem_range.2 hj)

theorem clZ_ne : ∀ i ∈ Finset.range 53, clZ i ≠ fun _ => ⟨0, 0, 0, 0⟩ := by decide +kernel

theorem cl_ne {i : ℕ} (hi : i < 53) : cl i ≠ 0 := by
  intro h
  apply clZ_ne i (Finset.mem_range.2 hi)
  funext k
  rw [← val_eq_zero, ← cl_apply, h]; rfl

theorem goodC : Good (bit rowsC) 53 19 actC horC onesC korsC := by
  constructor <;> decide +kernel

/-- The closure contains the third direction of every right angle between two of its active rays ... -/
theorem closed1 : ∀ i ∈ actC, ∀ j ∈ actC, bit rowsC i j = true →
    ∃ k ∈ actC ∪ horC, bit rowsC k i = true ∧ bit rowsC k j = true := by decide +kernel
/-- ... and for each active ray `i` its base with a ray at a right angle to the state. -/
theorem closed2 : ∀ i ∈ actC, ∃ h ∈ horC, bit rowsC h i = true ∧
    ∃ m ∈ actC, bit rowsC m i = true ∧ bit rowsC m h = true := by decide +kernel

variable {V : Type} {x : V → E} {p : E}

/-- The ray `v` is one of the 26 active rays of the closure, placed by `L`. -/
def InClosure (x : V → E) (L : E ≃ₗᵢ[ℝ] E) (v : V) : Prop := ∃ i ∈ actC, Dir (x v) (L (cl i))

/-- A base with an active ray in the closure and a second ray in the closure or at a right angle to
`p` has its third ray `w`, if active, in the closure. -/
theorem third_closure {L : E ≃ₗᵢ[ℝ] E} (h0 : ∀ v, x v ≠ 0) (hp : Dir p (L (ex 19))) {w : V}
    (hw : Active x p w) {b c : V} (hb : Active x p b) (hbc : InClosure x L b)
    (hcc : ⟪x c, p⟫_ℝ = 0 ∨ InClosure x L c) (wb : ⟪x w, x b⟫_ℝ = 0) (wc : ⟪x w, x c⟫_ℝ = 0)
    (bc : ⟪x b, x c⟫_ℝ = 0) : InClosure x L w := by
  have hp0 : p ≠ 0 := by
    obtain ⟨r, hr, e⟩ := hp
    rw [e]; exact smul_ne_zero hr ((map_ne_zero_iff L L.injective).2 (ex_ne_zero (by norm_num)))
  have ltA : ∀ i ∈ actC, i < 53 := goodC.lt.2.1
  have ltH : ∀ i ∈ horC, i < 53 := goodC.lt.2.2
  have orth : ∀ {i j}, i < 53 → j < 53 → bit rowsC i j = true → ⟪L (cl i), L (cl j)⟫_ℝ = 0 := by
    intro i j hi hj h; rw [L.inner_map_map]; exact (cl_zero hi hj).2 h
  have Lne : ∀ {i}, i < 53 → L (cl i) ≠ 0 := fun hi =>
    (map_ne_zero_iff L L.injective).2 (cl_ne hi)
  have horp : ∀ {h}, h ∈ horC → ⟪L (cl h), p⟫_ℝ = 0 := by
    intro h hh
    rw [(Dir.refl _).inner hp, ← cl_ex (by norm_num)]
    exact orth (ltH h hh) (by norm_num) (goodC.horiz h hh)
  obtain ⟨i, hi, di⟩ := hbc
  -- a label at right angles to `b` and `c` is the direction of `w`
  have key : ∀ k < 53, ⟪L (cl k), x b⟫_ℝ = 0 → ⟪L (cl k), x c⟫_ℝ = 0 → Dir (x w) (L (cl k)) :=
    fun k hk k1 k2 => dir_perp (h0 b) (h0 c) bc (h0 w) (Lne hk) wb wc k1 k2
  by_cases hc : ⟪x c, p⟫_ℝ = 0
  · obtain ⟨h, hh, o1, m, hm, o2, o3⟩ := closed2 i hi
    have dc : Dir (x c) (L (cl h)) := dir_perp' hp0 hb.2 (h0 c) (Lne (ltH h hh)) (symm0 bc) hc
      (symm0 ((di.zero_iff _).2 (symm0 (orth (ltH h hh) (ltA i hi) o1)))) (horp hh)
    exact ⟨m, hm, key m (ltA m hm)
      (symm0 ((di.zero_iff _).2 (symm0 (orth (ltA m hm) (ltA i hi) o2))))
      (symm0 ((dc.zero_iff _).2 (symm0 (orth (ltA m hm) (ltH h hh) o3))))⟩
  · obtain ⟨j, hj, dj⟩ := hcc.resolve_left hc
    have oij : bit rowsC i j = true := by
      rw [← cl_zero (ltA i hi) (ltA j hj), ← L.inner_map_map]; exact (di.inner dj).1 bc
    obtain ⟨k, hk, k1, k2⟩ := closed1 i hi j hj oij
    have lk : k < 53 := (Finset.mem_union.1 hk).elim (ltA k) (ltH k)
    have dw := key k lk (symm0 ((di.zero_iff _).2 (symm0 (orth lk (ltA i hi) k1))))
      (symm0 ((dj.zero_iff _).2 (symm0 (orth lk (ltA j hj) k2))))
    rcases Finset.mem_union.1 hk with hk | hk
    · exact ⟨k, hk, dw⟩
    · exact absurd ((dw.zero_iff _).2 (horp hk)) hw.1

/-- An active ray outside the closure is lonely if no second one is. -/
theorem lonely {L : E ≃ₗᵢ[ℝ] E} (h0 : ∀ v, x v ≠ 0) (hp : Dir p (L (ex 19))) {w : V}
    (hw : Active x p w) (hwo : ¬InClosure x L w)
    (h1 : ∀ v, Active x p v → v ≠ w → InClosure x L v) : Lonely x p w := by
  intro b c hb wb wc bc
  have ne : ∀ a a', ⟪x a, x a'⟫_ℝ = 0 → a' ≠ a := by
    rintro a a' h rfl; exact h0 _ (inner_self_eq_zero.1 h)
  refine hwo (third_closure h0 hp hw hb (h1 b hb (ne w b wb)) ?_ wb wc bc)
  by_cases hc : ⟪x c, p⟫_ℝ = 0
  · exact Or.inl hc
  · refine Or.inr (h1 c ⟨hc, fun r e => hb.1 ?_⟩ (ne w c wc))
    have hr : r ≠ 0 := by rintro rfl; exact h0 c (by rw [e, zero_smul])
    rw [e, real_inner_smul_right] at bc
    exact (mul_eq_zero.1 bc).resolve_left hr

/-- If every active ray is in the closure or lonely, there is a colouring (with the state at 0). -/
theorem closure_colouring {L : E ≃ₗᵢ[ℝ] E} (h0 : ∀ v, x v ≠ 0)
    (hn : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) (hp : Dir p (L (ex 19)))
    (ha : ∀ v, Active x p v → InClosure x L v ∨ Lonely x p v) :
    ∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) ∧
      ∀ t ∈ bases x, ∃ a ∈ t, a ∈ c := by
  rw [← cl_ex (by norm_num)] at hp
  have z : Zero (fun i => L (cl i)) p actC onesC korsC := goodC.zero
    (fun i hi => (map_ne_zero_iff L L.injective).2 (cl_ne hi))
    (fun i hi j hj => by rw [L.inner_map_map]; exact cl_zero hi hj) hp
  exact z.colouring h0 hn ha

/-- **Two active rays outside the closure.**  In a Kochen-Specker system that contains the fifteen rays
of the example, for a direction `p` that need not be a ray of the system, at least two further
active rays are outside the closure (26 active directions).  The system may be infinite. -/
theorem two_outside (hx : IsKS x) {l : ℕ → V} (hP : Placement (fun i => x (l i)) p) :
    ∃ L : E ≃ₗᵢ[ℝ] E, (∀ i ∈ actives, Dir (x (l i)) (L (ex i))) ∧ Dir p (L (ex 19)) ∧
      ∃ v w, v ≠ w ∧ Active x p v ∧ Active x p w ∧ ¬InClosure x L v ∧ ¬InClosure x L w := by
  obtain ⟨L, hL, hp⟩ := hP.isExample
  refine ⟨L, hL, hp, ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨c, hc, hm⟩ := closure_colouring (x := x) hx.ne_zero hx.not_parallel hp fun v hv => by
    by_cases hvc : InClosure x L v
    · exact Or.inl hvc
    · exact Or.inr (lonely hx.ne_zero hp hv hvc fun w hw hne => by
        by_contra hwc; exact hwc (hno v w hne.symm hv hw hvc))
  obtain ⟨t, ht, hn⟩ := (ghz_of_isKS hx hP.state).no_choice c hc
  obtain ⟨a, ha, hac⟩ := hm t ht
  exact hn a ha hac

/-- The fifteen rays are in the closure. -/
theorem inClosure_of {L : E ≃ₗᵢ[ℝ] E} {v : V} {i : ℕ} (hi : i ∈ actives)
    (h : Dir (x v) (L (ex i))) : InClosure x L v :=
  ⟨i, Finset.mem_union_left _ hi, by rwa [cl_ex (actives_lt hi)]⟩

end SeventeenActive
