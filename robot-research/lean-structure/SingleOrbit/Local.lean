import SingleOrbit.Core
import ExceptionalProducts.Basic

/-!
# The local test (math-model 061, section 4) and the colouring by the dominant coordinate (section 1)
-/

open scoped InnerProductSpace
open TriangleRules EqualProducts ExceptionalProducts

namespace SingleOrbit

variable {V : Type} {x : V → E} (b : OrthonormalBasis (Fin 3) ℝ E)

/-! ### Squared coordinates -/

theorem sq_eq (p : E) (i : Fin 3) : sq b p i = co b p i ^ 2 / ‖p‖ ^ 2 := by
  unfold sq FrameForest.part co; rw [Real.norm_eq_abs, sq_abs]

theorem sq_mul {p : E} (h : p ≠ 0) (i : Fin 3) : co b p i ^ 2 = sq b p i * ‖p‖ ^ 2 := by
  have : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 h
  rw [sq_eq]; field_simp

theorem sq_nonneg' (p : E) (i : Fin 3) : 0 ≤ sq b p i := by rw [sq_eq]; positivity

theorem sq_zero {p : E} (h : p ≠ 0) (i : Fin 3) : sq b p i = 0 ↔ co b p i = 0 := by
  have : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 h
  rw [sq_eq, div_eq_zero_iff]; simp [this]

theorem sq_pos {p : E} (h : Interior b p) (i : Fin 3) : 0 < sq b p i := FrameForest.part_pos h i

theorem int_ne {p : E} (h : Interior b p) : p ≠ 0 := by rintro rfl; exact h 0 (by simp)

theorem sq_sum {p : E} (h : p ≠ 0) {i j k : Fin 3} (d : D i j k) : sq b p i + sq b p j + sq b p k = 1 := by
  have n : ‖p‖ ^ 2 ≠ 0 := by have := norm_ne_zero_iff.2 h; positivity
  have : dot (co b p) (co b p) = ‖p‖ ^ 2 := by rw [co_dot, real_inner_self_eq_norm_sq]
  rw [d.dot] at this
  rw [sq_eq, sq_eq, sq_eq]; field_simp; linarith

theorem sq_triple {p : E} (h : Interior b p) : Triple (sq b p) :=
  ⟨sq_pos b h, sq_sum b (int_ne b h) (by unfold D; decide)⟩

/-- Three orthogonal rays: the `i`-th squares add up to one. -/
theorem sq_three {u v w : E} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (h1 : ⟪u, v⟫_ℝ = 0) (h2 : ⟪u, w⟫_ℝ = 0)
    (h3 : ⟪v, w⟫_ℝ = 0) (i : Fin 3) : sq b u i + sq b v i + sq b w i = 1 := by
  let f : Fin 3 → E := ![u, v, w]
  have fn : ∀ j, ‖f j‖ ≠ 0 := fun j => norm_ne_zero_iff.2 (by fin_cases j <;> assumption)
  have on : Orthonormal ℝ fun j => ‖f j‖⁻¹ • f j := by
    refine ⟨fun j => ?_, fun j k hjk => ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (fn j)]
    · have : ⟪f j, f k⟫_ℝ = 0 := by
        have h1' := h1; have h2' := h2; have h3' := h3
        rw [real_inner_comm] at h1' h2' h3'
        fin_cases j <;> fin_cases k <;> first | exact absurd rfl hjk | assumption
      show ⟪‖f j‖⁻¹ • f j, ‖f k‖⁻¹ • f k⟫_ℝ = 0
      rw [real_inner_smul_left, real_inner_smul_right, this]; simp
  let B := OrthonormalBasis.mk on (by rw [on.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)])
  have e := B.sum_sq_norm_inner_right (b i)
  have hB : ∀ j, B j = ‖f j‖⁻¹ • f j := fun j => by simp [B]
  have t : ∀ j, ‖⟪B j, b i⟫_ℝ‖ ^ 2 = sq b (f j) i := fun j => by
    rw [hB, real_inner_smul_left, sq_eq, Real.norm_eq_abs, sq_abs, real_inner_comm]; unfold co
    rw [mul_pow, inv_pow]; field_simp
  simp only [t, Fin.sum_univ_three, b.orthonormal.1 i] at e
  simpa [f] using e

include b in
theorem ex_third {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) (h : ⟪u, v⟫_ℝ = 0) :
    ∃ w, w ≠ 0 ∧ ⟪u, w⟫_ℝ = 0 ∧ ⟪v, w⟫_ℝ = 0 := by
  let f := co b u; let g := co b v
  let c : R3 := ![f 1 * g 2 - f 2 * g 1, f 2 * g 0 - f 0 * g 2, f 0 * g 1 - f 1 * g 0]
  have c1 : co b (vec b c) = c := co_vec b c
  have hh := (orth_iff b u v).1 h
  refine ⟨vec b c, ne_of_co b ?_, (orth_iff b _ _).2 ?_, (orth_iff b _ _).2 ?_⟩
  · rw [c1]
    intro e
    have e0 := congrFun e 0; have e1 := congrFun e 1; have e2 := congrFun e 2
    have L : dot f f * dot g g = 0 := by
      have : dot f f * dot g g = dot f g ^ 2 + (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2) := by simp [dot, c]; ring
      rw [this, e0, e1, e2, hh]; simp
    rw [co_dot, co_dot] at L
    rcases mul_eq_zero.1 L with q | q
    · exact hu (inner_self_eq_zero.1 q)
    · exact hv (inner_self_eq_zero.1 q)
  · rw [c1]; simp [dot, c, f]; ring
  · rw [c1]; simp [dot, c, g]; ring

theorem sq_two {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) (h : ⟪u, v⟫_ℝ = 0) (i : Fin 3) : sq b u i + sq b v i ≤ 1 := by
  obtain ⟨w, hw, h1, h2⟩ := ex_third b hu hv h
  have := sq_three b hu hv hw h h1 h2 i
  have := sq_nonneg' b w i; linarith

/-- In a coordinate plane the two other squares of orthogonal rays are exchanged. -/
theorem sq_plane {i : Fin 3} {g h : E} (hg : g ≠ 0) (hh : h ≠ 0) (g0 : ⟪b i, g⟫_ℝ = 0) (h0 : ⟪b i, h⟫_ℝ = 0)
    (e : ⟪g, h⟫_ℝ = 0) {k : Fin 3} (hk : k ≠ i) : sq b g k + sq b h k = 1 := by
  have := sq_three b (b.orthonormal.ne_zero i) hg hh g0 h0 e k
  have z : sq b (b i) k = 0 := by
    rw [sq_zero b (b.orthonormal.ne_zero i)]; exact b.orthonormal.2 hk
  linarith

/-! ### Uncolourable -/

theorem uncolourable_of_ks (h : IsKS x) : Uncolourable x := by
  rintro ⟨c, h1, h2⟩
  obtain ⟨u, v, w, a, a', a'', p, p', p'', n, n', n''⟩ := h.uncolourable c h1
  rcases h2 u v w a a' a'' p p' p'' with q | q | q <;> contradiction

theorem colours_of_col {c : Set V} (h : Col (fun v => co b (x v)) c) : Colours x c := by
  refine ⟨fun v hv w hw _ e => h.1 v hv w hw ((orth_iff b _ _).1 e), fun u v w _ _ _ h1 h2 h3 => ?_⟩
  exact h.2 u v w ((orth_iff b _ _).1 h1) ((orth_iff b _ _).1 h2) ((orth_iff b _ _).1 h3)

/-! ### The local test -/

variable {b}

/-- An open side base without a central ray: the plane ray is `k`-dominant. -/
theorem OpenSide.dom {k i : Fin 3} {u w h : V} (h0 : ∀ v, x v ≠ 0) (o : OpenSide b x k i u w h)
    (cu : ¬Central b (x u)) (cw : ¬Central b (x w)) : i ≠ k ∧ 1 / 2 < sq b (x h) k := by
  have ex : ∀ {v}, Interior b (x v) → ¬Central b (x v) → ∃ j, 1 / 2 < sq b (x v) j := fun iv cv => by
    by_contra n; push Not at n; exact cv ⟨iv, n⟩
  obtain ⟨j, hj⟩ := ex o.iu cu
  obtain ⟨l, hl⟩ := ex o.iw cw
  have jk : j ≠ k := by rintro rfl; exact o.nu hj
  have lk : l ≠ k := by rintro rfl; exact o.nw hl
  have S := sq_three b (h0 u) (h0 w) (h0 h) o.uw o.uh o.wh
  have N := sq_nonneg' b (x h)
  have jl : j ≠ l := by rintro rfl; have := S j; have := N j; linarith
  have d : D k j l := ⟨jk.symm, lk.symm, jl⟩
  have sh := sq_sum b (h0 h) d
  have a := S j; have a' := S l
  have b1 := sq_pos b o.iw j; have b2 := sq_pos b o.iu l
  have c : 0 < sq b (x h) k := by
    have := S k; have := sq_sum b (h0 u) d; have := sq_sum b (h0 w) d; linarith
  have pz : sq b (x h) i = 0 := (sq_zero b (h0 h) i).2 o.plane
  have ik : i ≠ k := by rintro rfl; linarith
  refine ⟨ik, ?_⟩
  rcases d.cov i with e | e | e
  · exact absurd e ik
  · subst e; linarith
  · subst e; linarith

variable (b)

/-- The colouring behind the test: without an obstruction for `k` there is a colouring in which the interior rays
with value 1 are exactly the `k`-dominant ones, and the plane `k` has value 0. -/
theorem colouring_of_no_obstruction (h0 : ∀ v, x v ≠ 0) (k : Fin 3) (hn : ¬Obstruction b x k) :
    ∃ c, Colours x c ∧ (∀ v, Interior b (x v) → (v ∈ c ↔ Dom b k (x v))) ∧
      ∀ h, ⟪b k, x h⟫_ℝ = 0 → h ∉ c := by
  let y : V → R3 := fun v => co b (x v)
  let S : Set V := {v | Interior b (x v) ∧ Dom b k (x v)}
  have y0 : ∀ v, y v ≠ 0 := fun v => co_ne b (h0 v)
  have cv : ∀ {v w}, dot (y v) (y w) = 0 → ⟪x v, x w⟫_ℝ = 0 := fun e => (orth_iff b _ _).2 e
  -- `One` gives an open side base
  have os : ∀ {i h}, Pl i (y h) → One y S (y h) → ∃ u w, OpenSide b x k i u w h := by
    rintro i h p ⟨u, w, iu, iw, h1, h2, h3, n1, n2⟩
    exact ⟨u, w, iu, iw, p.1, cv h1, cv h2, cv h3, fun q => n1 ⟨iu, q⟩, fun q => n2 ⟨iw, q⟩⟩
  -- with a central ray in front
  have fr : ∀ {i u w h}, OpenSide b x k i u w h → (Central b (x u) ∨ Central b (x w)) →
      ∃ u w, Central b (x u) ∧ OpenSide b x k i u w h := by
    rintro i u w h o (c | c)
    · exact ⟨u, w, c, o⟩
    · exact ⟨w, u, c, o.iw, o.iu, o.plane, (real_inner_comm _ _).trans o.uw, o.wh, o.uh, o.nw, o.nu⟩
  suffices ex : ∃ c, Col y c ∧ (∀ v, In (y v) → (v ∈ c ↔ v ∈ S)) ∧ ∀ h, y h k = 0 → h ∉ c by
    obtain ⟨c, hc, h1, h2⟩ := ex
    exact ⟨c, colours_of_col b hc, fun v iv => (h1 v iv).trans ⟨fun q => q.2, fun q => ⟨iv, q⟩⟩, h2⟩
  refine extend y0 k S (fun v h => h.1) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro v ⟨iv, dv⟩ w ⟨iw, dw⟩ e
    have := sq_two b (h0 v) (h0 w) (cv e) k
    unfold Dom at dv dw; linarith
  · intro u v w iu iv iw e1 e2 e3
    by_contra n
    simp only [S, Set.mem_ofPred_eq, not_or, not_and] at n
    have nu := n.1 iu; have nv := n.2.1 iv; have nw := n.2.2 iw
    by_cases cu : Central b (x u)
    · exact hn (.triple u v w cu iv iw (cv e1) (cv e2) (cv e3) nv nw)
    by_cases cv' : Central b (x v)
    · exact hn (.triple v u w cv' iu iw ((real_inner_comm _ _).trans (cv e1)) (cv e3) (cv e2) nu nw)
    by_cases cw : Central b (x w)
    · exact hn (.triple w u v cw iu iv ((real_inner_comm _ _).trans (cv e2)) ((real_inner_comm _ _).trans (cv e3)) (cv e1) nu nv)
    have ex : ∀ {v}, Interior b (x v) → ¬Central b (x v) → ∃ j, 1 / 2 < sq b (x v) j := fun iv cv => by
      by_contra n; push Not at n; exact cv ⟨iv, n⟩
    obtain ⟨j, hj⟩ := ex iu cu
    obtain ⟨l, hl⟩ := ex iv cv'
    obtain ⟨m, hm⟩ := ex iw cw
    have T := sq_three b (h0 u) (h0 v) (h0 w) (cv e1) (cv e2) (cv e3)
    have jk : j ≠ k := by rintro rfl; exact nu hj
    have lk : l ≠ k := by rintro rfl; exact nv hl
    have mk : m ≠ k := by rintro rfl; exact nw hm
    have p1 := sq_pos b iu; have p2 := sq_pos b iv; have p3 := sq_pos b iw
    have jl : j ≠ l := by rintro rfl; have := T j; have := p3 j; linarith
    have jm : j ≠ m := by rintro rfl; have := T j; have := p2 j; linarith
    have lm : l ≠ m := by rintro rfl; have := T l; have := p1 l; linarith
    have d : D j l k := ⟨jl, jk, lk⟩
    rcases d.cov m with e | e | e
    exacts [jm e.symm, lm e.symm, mk e]
  · intro h p o
    obtain ⟨u, w, o⟩ := os p o
    have T := sq_three b (h0 u) (h0 w) (h0 h) o.uw o.uh o.wh k
    have z := (sq_zero b (h0 h) k).2 o.plane
    have a := not_lt.1 o.nu; have a' := not_lt.1 o.nw
    have : Central b (x u) := by
      by_contra cu
      by_cases cw : Central b (x w)
      · refine cu ⟨o.iu, fun i => ?_⟩
        by_cases e : i = k
        · subst e; exact a
        obtain ⟨l, d⟩ := ex_D2 e
        have := sq_sum b (h0 u) d; have := sq_pos b o.iu l; linarith
      · exact (o.dom h0 cu cw).1 rfl
    exact hn (.tie u w h this o (by linarith) (by linarith))
  · rintro i hi h p o ⟨v, ⟨iv, dv⟩, e⟩
    obtain ⟨u, w, o⟩ := os p o
    by_cases c : Central b (x u) ∨ Central b (x w)
    · obtain ⟨u, w, c, o⟩ := fr o c
      exact hn (.contact i u w h v hi c o iv dv (cv e))
    · rw [not_or] at c
      have := (o.dom h0 c.1 c.2).2
      have := sq_two b (h0 v) (h0 h) (cv e) k
      unfold Dom at dv; linarith
  · intro i hi h h' p p' e o o'
    obtain ⟨u, w, o⟩ := os p o
    obtain ⟨u', w', o'⟩ := os p' o'
    by_cases c : Central b (x u) ∨ Central b (x w)
    · obtain ⟨u, w, c, o⟩ := fr o c
      exact hn (.mates i u w h u' w' h' hi c o o' (cv e))
    by_cases c' : Central b (x u') ∨ Central b (x w')
    · obtain ⟨u', w', c', o'⟩ := fr o' c'
      exact hn (.mates i u' w' h' u w h hi c' o' o ((real_inner_comm _ _).trans (cv e)))
    rw [not_or] at c c'
    have := (o.dom h0 c.1 c.2).2; have := (o'.dom h0 c'.1 c'.2).2
    have := sq_two b (h0 h) (h0 h') (cv e) k
    linarith
  · rintro i hi h h' p p' e ⟨v, ⟨iv, dv⟩, z⟩ ⟨v', ⟨iv', dv'⟩, z'⟩
    have := sq_two b (h0 v) (h0 h) (cv z) k
    have := sq_two b (h0 v') (h0 h') (cv z') k
    have := sq_plane b (h0 h) (h0 h') p.1 p'.1 (cv e) hi.symm
    unfold Dom at dv dv'; linarith

/-- **The local test** (math-model 061, section 4): an uncolourable set has, in every orthonormal frame and for
every trial axis `k`, one of the four obstructions. -/
theorem local_test (h0 : ∀ v, x v ≠ 0) (hu : Uncolourable x) (k : Fin 3) : Obstruction b x k := by
  by_contra n
  obtain ⟨c, hc, -⟩ := colouring_of_no_obstruction b h0 k n
  exact hu ⟨c, hc⟩

/-- **The local test is exact** for the choice "interior rays with value 1 = the `k`-dominant ones, value 0 in the
plane `k`": such a colouring exists if and only if there is no obstruction. -/
theorem local_test_exact (h0 : ∀ v, x v ≠ 0) (k : Fin 3) :
    (∃ c, Colours x c ∧ (∀ v, Interior b (x v) → (v ∈ c ↔ Dom b k (x v))) ∧ ∀ h, ⟪b k, x h⟫_ℝ = 0 → h ∉ c) ↔
      ¬Obstruction b x k := by
  refine ⟨?_, colouring_of_no_obstruction b h0 k⟩
  rintro ⟨c, ⟨c1, c2⟩, h1, h2⟩ ob
  have ne : ∀ {v w}, ⟪x v, x w⟫_ℝ = 0 → v ≠ w := by
    rintro v w e rfl; exact h0 v (inner_self_eq_zero.1 e)
  have one : ∀ {i u w h}, OpenSide b x k i u w h → h ∈ c := fun o => by
    rcases c2 _ _ _ (ne o.uw) (ne o.uh) (ne o.wh) o.uw o.uh o.wh with q | q | q
    · exact absurd ((h1 _ o.iu).1 q) o.nu
    · exact absurd ((h1 _ o.iw).1 q) o.nw
    · exact q
  have nc : ∀ {v}, Central b (x v) → ¬Dom b k (x v) := fun c => not_lt.2 (c.2 k)
  cases ob with
  | triple u v w cu iv iw e1 e2 e3 nv nw =>
    rcases c2 u v w (ne e1) (ne e2) (ne e3) e1 e2 e3 with q | q | q
    · exact nc cu ((h1 _ cu.1).1 q)
    · exact nv ((h1 _ iv).1 q)
    · exact nw ((h1 _ iw).1 q)
  | tie u w h _ o _ _ => exact h2 h o.plane (one o)
  | mates i u w h u' w' h' _ _ o o' e => exact c1 h (one o) h' (one o') (ne e) e
  | contact i u w h y _ _ o iy dy e => exact c1 y ((h1 y iy).2 dy) h (one o) (ne e) e

/-- An obstruction involves a central ray. -/
theorem Obstruction.central {k : Fin 3} (h : Obstruction b x k) : ∃ u, Central b (x u) := by
  cases h with
  | triple u _ _ c => exact ⟨u, c⟩
  | tie u _ _ c => exact ⟨u, c⟩
  | mates _ u _ _ _ _ _ _ c => exact ⟨u, c⟩
  | contact _ u _ _ _ _ c => exact ⟨u, c⟩

/-- **The colouring by the dominant coordinate** (section 1): an uncolourable set has, in every frame, a central
interior ray: no coordinate with square more than half. -/
theorem central_exists (h0 : ∀ v, x v ≠ 0) (hu : Uncolourable x) : ∃ u, Central b (x u) :=
  (local_test b h0 hu 0).central

end SingleOrbit
