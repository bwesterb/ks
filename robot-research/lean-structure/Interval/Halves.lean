import Interval.HalvesStatement
import Interval.Cos

/-! Soundness of the three-halves checker. -/

open scoped InnerProductSpace

namespace Interval

open TriangleRules

/-- The value of a literal. -/
noncomputable def Lit.val (x : ℕ → E) (l : Lit) : ℝ :=
  if l.pos then csq (x l.v) (x l.a) else 1 - csq (x l.v) (x l.a)

/-- All pairs of the list are right angles. -/
def Holds (x : ℕ → E) (K : List (ℕ × ℕ)) : Prop := ∀ e ∈ K, ⟪x e.1, x e.2⟫_ℝ = 0

section
variable {x : ℕ → E} (h0 : ∀ i, x i ≠ 0) {K : List (ℕ × ℕ)} (hK : Holds x K)
include hK

theorem joined_orth {a b : ℕ} (h : joined K a b = true) : ⟪x a, x b⟫_ℝ = 0 := by
  simp only [joined, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with h | h
  · exact hK _ h
  · rw [real_inner_comm]; exact hK _ h

include h0

theorem next_le {l m : Lit} {a : Arc} (h : a.next K l = some m) : l.val x ≤ m.val x := by
  cases a with
  | edge v a b =>
    simp only [Arc.next, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨rfl, hj⟩, rfl⟩ := h
    have := edge2 (v := x v) (h0 a) (h0 b) (joined_orth hK hj)
    simp only [Lit.val, ite_true, Bool.false_eq_true, ite_false]; linarith
  | row v p y z =>
    simp only [Arc.next, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨rfl, h1, h2, h3, h4⟩, rfl⟩ := h
    have := row3 (h0 v) (h0 p) (h0 y) (h0 z) (joined_orth hK h2) (joined_orth hK h3)
      (joined_orth hK h4)
    rw [csq_orth (joined_orth hK h1)] at this
    simp only [Lit.val, ite_true, Bool.false_eq_true, ite_false]; linarith
  | flip =>
    simp only [Arc.next, Option.some.injEq] at h
    subst h
    simp only [Lit.val, csq_comm (x l.v)]; exact le_rfl

theorem chain_le {m : Lit} {as : List Arc} : ∀ {l : Lit}, chain K as l m = true →
    l.val x ≤ m.val x := by
  induction as with
  | nil => intro l h; simp only [chain, decide_eq_true_eq] at h; rw [h]
  | cons a as ih =>
    intro l h
    simp only [chain] at h
    split at h
    · next l' e => exact (next_le h0 hK e).trans (ih h)
    · exact absurd h (by simp)

theorem half_le {v a : ℕ} {as : List Arc} (h : half K v a as = true) :
    1 / 2 ≤ csq (x v) (x a) := by
  have := chain_le h0 hK h
  simp only [Lit.val, ite_true, Bool.false_eq_true, ite_false] at this
  linarith

theorem base_row {p y z : ℕ} (h : base K p y z = true) (v : ℕ) :
    csq (x v) (x p) + csq (x v) (x y) + csq (x v) (x z) = 1 := by
  simp only [base, Bool.and_eq_true] at h
  exact row3 (h0 v) (h0 p) (h0 y) (h0 z) (joined_orth hK h.1.1) (joined_orth hK h.1.2)
    (joined_orth hK h.2)

theorem why_le {v p y : ℕ} {w : Why} (h : w.ok K v p y = true) :
    1 ≤ csq (x v) (x p) + csq (x v) (x y) := by
  cases w with
  | sum as =>
    have := chain_le h0 hK h
    simp only [Lit.val, ite_true, Bool.false_eq_true, ite_false] at this
    linarith
  | halves as bs =>
    simp only [Why.ok, Bool.and_eq_true] at h
    linarith [half_le h0 hK h.1, half_le h0 hK h.2]

end

theorem cert_sound {n : ℕ} {x : ℕ → E} (h0 : ∀ i, x i ≠ 0)
    (hp : ∀ i < n, ∀ j < n, i ≠ j → ∀ t : ℝ, x j ≠ t • x i) (C : Cert) :
    ∀ K, Holds x K → C.ok n K = true → False := by
  induction C with
  | halves v p y z as bs cs =>
    intro K hK h
    simp only [Cert.ok, Bool.and_eq_true] at h
    linarith [base_row h0 hK h.1.1.1 v, half_le h0 hK h.1.1.2, half_le h0 hK h.1.2,
      half_le h0 hK h.2]
  | square a b c d =>
    intro K hK h
    simp only [Cert.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨ha, hb, hc, hd, hac, hbd⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
    rcases no_square (h0 a) (h0 b) (joined_orth hK h1) (joined_orth hK h2) (joined_orth hK h3)
      (joined_orth hK h4) with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact hp a ha c hc hac r hr
    · exact hp b hb d hd hbd r hr
  | zeroHalf v z as =>
    intro K hK h
    simp only [Cert.ok, Bool.and_eq_true] at h
    have := half_le h0 hK h.2
    rw [csq_orth (joined_orth hK h.1)] at this
    norm_num at this
  | force v p y z w rest ih =>
    intro K hK h
    simp only [Cert.ok, Bool.and_eq_true] at h
    refine ih ((v, z) :: K) ?_ h.2
    have e1 := base_row h0 hK h.1.1 v
    have e2 := why_le h0 hK h.1.2
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact (csq_eq_zero (h0 v) (h0 z)).1 (le_antisymm (by linarith) (csq_nonneg _ _))
    · exact hK e he

theorem halvesSound : HalvesSound := by
  rintro G C h ⟨x, hx⟩
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  let y : ℕ → E := fun i => if i < G.n then !₂[x i 0, x i 1, x i 2] else !₂[1, 0, 0]
  have hy : ∀ i < G.n, ∀ k, y i k = x i k := by
    intro i hi k; simp only [y, ite_eq_left hi]; fin_cases k <;> rfl
  refine cert_sound (n := G.n) (x := y) ?_ ?_ C G.edges ?_ h.2
  · intro i h0
    by_cases hi : i < G.n
    · apply hx.ne_zero i hi
      funext k; rw [← hy i hi k, h0]; rfl
    · have := congrArg (fun v : E => v 0) h0
      simp [y, hi] at this
  · intro i hi j hj hij t ht
    apply hx.not_parallel i hi j hj hij t
    funext k
    rw [← hy j hj k, ht]
    simp [hy i hi k]
  · intro e he
    obtain ⟨h1, h2⟩ := h.1 e he
    have := hx.orth e he
    rw [inner_eq, hy _ h1, hy _ h1, hy _ h1, hy _ h2, hy _ h2, hy _ h2]
    simpa [dotProduct, Fin.sum_univ_three] using this

end Interval
