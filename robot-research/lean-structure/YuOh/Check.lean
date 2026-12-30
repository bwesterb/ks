import YuOh.Further
import Linear.Sound

/-! Soundness of the checker. -/

open scoped InnerProductSpace

namespace YuOh

open TriangleRules Interval

/-- The graph of the listed edges on all of ℕ. -/
def graphOf (G : Ring.Graph) : SimpleGraph ℕ := SimpleGraph.fromRel fun a b => (a, b) ∈ G.edges

theorem adjb_iff {G : Ring.Graph} {a b : ℕ} : adjb G a b = true ↔ (a, b) ∈ G.edges ∨ (b, a) ∈ G.edges := by
  simp [adjb]

section
variable {G : Ring.Graph} {x : ℕ → E} (hx : Orthogonal (graphOf G) x)
  (he : ∀ e ∈ G.edges, ⟪x e.1, x e.2⟫_ℝ = 0)
include hx he

theorem adj_of {a b : ℕ} (h : adjb G a b = true) : (graphOf G).Adj a b := by
  have h' := adjb_iff.1 h
  refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨?_, h'⟩
  rintro rfl
  have : ⟪x a, x a⟫_ℝ = 0 := by rcases h' with h | h <;> exact he _ h
  exact hx.ne_zero a (inner_self_eq_zero.1 this)

theorem zero_of {S : List ℕ} {a : ℕ} (h : zerob G S a = true) : Zero (graphOf G) {v | v ∈ S} a := by
  obtain ⟨o, ho, h⟩ := List.any_eq_true.1 h
  exact ⟨o, ho, adj_of hx he h⟩

theorem refuted_of {M : List (ℕ × ℕ × ℕ)} : ∀ {S : List ℕ}, refuteb G S M = true →
    Refuted (graphOf G) M.length {v | v ∈ S} := by
  induction M with
  | nil =>
    intro S h
    obtain ⟨u, hu, h⟩ := List.any_eq_true.1 h
    obtain ⟨o, ho, h⟩ := zero_of hx he h
    exact .orth hu ho h
  | cons m M ih =>
    obtain ⟨a, b, c⟩ := m
    intro S h
    simp only [refuteb, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨ab, ac⟩, bc⟩, za⟩, zb⟩, h⟩ := h
    refine .move (adj_of hx he ab) (adj_of hx he ac) (adj_of hx he bc) (zero_of hx he za) (zero_of hx he zb) ?_
    convert ih h using 1
    ext v; simp

theorem link_le (v u : ℕ) (M : List (ℕ × ℕ × ℕ)) : 45 * csq (x v) (x u) ≤ link G v u M := by
  have h1 := csq_le_one (x v) (x u)
  unfold link
  split_ifs with h
  · have hr := refuted_of hx he h
    have hs : {w | w ∈ [v, u]} = ({v, u} : Set ℕ) := by ext w; simp
    rw [hs] at hr
    match hM : M.length with
    | 0 =>
      rw [hM] at hr
      have h0 := phi1 _ x hx v u (match hr with | .orth hu hw h => .orth hu hw h)
      rw [csq_orth h0]; simp [bound45]
    | 1 =>
      rw [hM] at hr
      rw [csq_orth (phi1 _ x hx v u hr)]; simp [bound45]
    | 2 =>
      rw [hM] at hr
      have := phi2 _ x hx v u hr
      simp only [bound45]; push_cast; linarith
    | 3 =>
      rw [hM] at hr
      have := phi3 _ x hx v u hr
      simp only [bound45]; push_cast; linarith
    | n + 4 => simp only [bound45]; push_cast; linarith
  · push_cast; linarith

/-- Sum over the later rays of weight times `cos²`. -/
noncomputable def rowSum (x : ℕ → E) (v : ℕ) : Cert → ℝ
  | [] => 0
  | (u, w, _) :: C => w * csq (x v) (x u) + rowSum x v C

/-- Sum over all pairs of the two weights times `cos²`. -/
noncomputable def pairSum (x : ℕ → E) : Cert → ℝ
  | [] => 0
  | (v, w, _) :: C => w * rowSum x v C + pairSum x C

theorem row_le (v : ℕ) : ∀ (C : Cert) (Ms : List (List (ℕ × ℕ × ℕ))),
    45 * rowSum x v C ≤ rowTotal G v C Ms := by
  intro C
  induction C with
  | nil => intro Ms; simp [rowSum, rowTotal]
  | cons e C ih =>
    obtain ⟨u, w, _⟩ := e
    intro Ms
    have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg w
    cases Ms with
    | nil =>
      have h1 := mul_le_mul_of_nonneg_left (csq_le_one (x v) (x u)) hw
      have := ih []
      simp only [rowSum, rowTotal]; push_cast; linarith
    | cons M Ms =>
      have h1 := mul_le_mul_of_nonneg_left (link_le hx he v u M) hw
      have := ih Ms
      simp only [rowSum, rowTotal]; push_cast; linarith

theorem pair_le : ∀ C : Cert, 45 * pairSum x C ≤ pairTotal G C := by
  intro C
  induction C with
  | nil => simp [pairSum, pairTotal]
  | cons e C ih =>
    obtain ⟨v, w, Ms⟩ := e
    have h1 := mul_le_mul_of_nonneg_left (row_le hx he v C Ms) (Nat.cast_nonneg (α := ℝ) w)
    simp only [pairSum, pairTotal]; push_cast; linarith

omit hx he in
theorem sum_cons {α : Type*} (e : α) (C : List α) (g : α → ℝ) :
    ∑ i : Fin (e :: C).length, g ((e :: C).get i) = g e + ∑ i : Fin C.length, g (C.get i) :=
  Fin.sum_univ_succ (n := C.length) fun i => g ((e :: C).get i)

omit hx he in
/-- The moment inequality for a list. -/
theorem moment_list (h0 : ∀ i, x i ≠ 0) (C : Cert) :
    (weight C : ℝ) ^ 2 ≤ 3 * (squares C + 2 * pairSum x C) := by
  have h := moment (F := E) (fun i : Fin C.length => x (C.get i).1) (fun i => ((C.get i).2.1 : ℝ))
    (fun i => h0 _)
  have hr : ∀ (v : ℕ) (C : Cert), rowSum x v C =
      ∑ i : Fin C.length, ((C.get i).2.1 : ℝ) * csq (x v) (x (C.get i).1) := by
    intro v C
    induction C with
    | nil => simp [rowSum]
    | cons e C ih => simp [rowSum, ih, Fin.sum_univ_succ]
  have hw : ∀ C : Cert, (weight C : ℝ) = ∑ i : Fin C.length, ((C.get i).2.1 : ℝ) := by
    intro C
    induction C with
    | nil => simp [weight]
    | cons e C ih => simp [weight, Fin.sum_univ_succ] at ih ⊢; rw [ih]
  have hs : ∀ C : Cert, (squares C + 2 * pairSum x C : ℝ) = ∑ i : Fin C.length, ∑ j : Fin C.length,
      ((C.get i).2.1 : ℝ) * (C.get j).2.1 * csq (x (C.get i).1) (x (C.get j).1) := by
    intro C
    induction C with
    | nil => simp [squares, pairSum]
    | cons e C ih =>
      obtain ⟨v, w, Ms⟩ := e
      have hc : (squares ((v, w, Ms) :: C) : ℝ) = w ^ 2 + squares C := by simp [squares]
      have hrow : ∑ j : Fin C.length, (w : ℝ) * (C.get j).2.1 * csq (x v) (x (C.get j).1) =
          w * rowSum x v C := by
        rw [hr, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      have hcol : ∑ j : Fin C.length, ((C.get j).2.1 : ℝ) * w * csq (x (C.get j).1) (x v) =
          w * rowSum x v C := by
        rw [← hrow]; exact Finset.sum_congr rfl fun j _ => by rw [csq_comm]; ring
      let g : (ℕ × ℕ × List (List (ℕ × ℕ × ℕ))) → (ℕ × ℕ × List (List (ℕ × ℕ × ℕ))) → ℝ :=
        fun a b => (a.2.1 : ℝ) * b.2.1 * csq (x a.1) (x b.1)
      have h1 := sum_cons (v, w, Ms) C fun a => ∑ j : Fin ((v, w, Ms) :: C).length, g a (((v, w, Ms) :: C).get j)
      refine Eq.trans ?_ h1.symm
      simp_rw [sum_cons (v, w, Ms) C (g _)]
      rw [Finset.sum_add_distrib]
      simp only [g]
      rw [hrow, hcol, ← ih, hc, csq_self (h0 v), pairSum]; ring
  rw [← hw, ← hs] at h
  simpa using h

end

theorem sound : Sound := by
  rintro G C h ⟨x, h0, hK⟩
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hn, -⟩, h⟩ := h
  -- outside the graph: any nonzero vector
  let y : ℕ → E := fun i => if i < G.n then x i else toE (1, 0, 0)
  have hy : ∀ i, y i ≠ 0 := by
    intro i
    by_cases hi : i < G.n
    · simp only [y, hi, ite_true]; exact h0 i hi
    · simp only [y, hi, ite_false]
      intro h; have := congrArg (fun v : E => v 0) h; simp [toE] at this
  have he : ∀ e ∈ G.edges, ⟪y e.1, y e.2⟫_ℝ = 0 := by
    intro e h
    simp only [y, (hn e h).1, (hn e h).2, ite_true]; exact hK e h
  have hx : Orthogonal (graphOf G) y := ⟨hy, fun v w hvw => by
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 hvw).2 with h | h
    · exact he _ h
    · rw [real_inner_comm]; exact he _ h⟩
  have h1 := pair_le hx he C
  have h2 := moment_list hy C
  have h3 : (2 * pairTotal G C + 45 * squares C : ℝ) < 15 * (weight C : ℝ) ^ 2 := by exact_mod_cast h
  linarith

theorem soundEmb : SoundEmb := fun G C h hG => sound G C h (Linear.placeable_of_embeddable hG)

end YuOh
