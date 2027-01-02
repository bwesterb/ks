import MissingSignPaths.Types
import IntegralTurns.Euler

/-! # The graph of the sides is a union of induced paths (math-model 107p, sections 1 and 2) -/

open OneFailure FieldRecovered
open scoped Classical

namespace MissingSignPaths

variable {V : Type} {G : SimpleGraph V} {F : Fin 3 → V} {S : Set V} {a b : V → Fin 3 → ℝ}

/-- `y`, `z` are on a side whose blocker lies in the plane `i`. -/
def Lab (G : SimpleGraph V) (S : Set V) (a : V → Fin 3 → ℝ) (i : Fin 3) (y z : V) : Prop := ∃ s ∈ S, a s i = 0 ∧ Base G s y z

/-- The interiors. -/
abbrev Ints (a : V → Fin 3 → ℝ) : Type := {v : V // Int a v}

theorem Lab.symm {i : Fin 3} {y z : V} (h : Lab G S a i y z) : Lab G S a i z y := by
  obtain ⟨s, hs, s0, hb⟩ := h; exact ⟨s, hs, s0, hb.2.1, hb.1, hb.2.2.symm⟩

theorem Lab.adj {i : Fin 3} {y z : V} (h : Lab G S a i y z) : G.Adj y z := h.elim fun _ h => h.2.2.2.2

/-- **The graph of the text**: interiors, joined if they form a base with a blocker. -/
def H (G : SimpleGraph V) (S : Set V) (a : V → Fin 3 → ℝ) : SimpleGraph (Ints a) where
  Adj y z := ∃ i, Lab G S a i y.1 z.1
  symm := ⟨fun _ _ ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ => h.adj.ne rfl⟩

section
variable (P : Pl G F S a b)
include P

/-- One side of each label at an interior. -/
theorem Pl.lab_unique {i : Fin 3} {y z z' : V} (hy : Int a y) (h : Lab G S a i y z) (h' : Lab G S a i y z') : z = z' := by
  obtain ⟨s, hs, s0, hb⟩ := h; obtain ⟨t, ht, t0, hb'⟩ := h'
  have e : s = t := P.thin (P.int_ne hy i).symm ((P.adjF (P.T.out hs i)).2 s0) ((P.adjF (P.T.out ht i)).2 t0) hb.1.symm hb'.1.symm
  subst e
  exact P.thin (G.ne_of_adj hb.1) hb.2.1 hb'.2.1 hb.2.2 hb'.2.2

theorem Pl.lab_ty {i m : Fin 3} {y z : V} (hy : Int a y) (h : Lab G S a i y z) (t : Ty a b m y) : m ≠ i ∧ Ty a b m z := by
  obtain ⟨s, hs, s0, hb⟩ := h
  exact P.side_ty hb s0 (fun l => (P.T.out hs l).symm) hy t

theorem Pl.lab_two {i j m : Fin 3} (ij : i ≠ j) (im : i ≠ m) (jm : j ≠ m) {y z z' : V} (hy : Int a y) (h : Lab G S a i y z) (h' : Lab G S a j y z') : Ty a b m y := by
  obtain ⟨s, hs, s0, hb⟩ := h; obtain ⟨t, ht, t0, hb'⟩ := h'
  exact P.two_planes ij im jm hy s0 t0 hb.1.symm hb'.1.symm

/-- Two neighbours give a type. -/
theorem Pl.two_nbrs {y z z' : Ints a} (h : (H G S a).Adj y z) (h' : (H G S a).Adj y z') (n : z ≠ z') : ∃ m, Ty a b m y.1 := by
  obtain ⟨i, hi⟩ := h; obtain ⟨j, hj⟩ := h'
  have ij : i ≠ j := fun e => by subst e; exact n (Subtype.ext (P.lab_unique y.2 hi hj))
  obtain ⟨m, im, jm⟩ := third3 i j ij
  exact ⟨m, P.lab_two ij im jm y.2 hi hj⟩

/-- At most two sides at an interior. -/
theorem Pl.degree_le [Fintype V] (y : Ints a) : (H G S a).degree y ≤ 2 := by
  by_contra k
  push Not at k
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at k
  obtain ⟨z1, h1, z2, h2, z3, h3, n12, n13, n23⟩ := Finset.two_lt_card.1 k
  rw [SimpleGraph.mem_neighborFinset] at h1 h2 h3
  obtain ⟨m, t⟩ := P.two_nbrs h1 h2 n12
  obtain ⟨i1, l1⟩ := h1; obtain ⟨i2, l2⟩ := h2; obtain ⟨i3, l3⟩ := h3
  have a1 := (P.lab_ty y.2 l1 t).1; have a2 := (P.lab_ty y.2 l2 t).1; have a3 := (P.lab_ty y.2 l3 t).1
  have u : ∀ {i z z'}, Lab G S a i y.1 z.1 → Lab G S a i y.1 z'.1 → (z : Ints a) = z' := fun h h' => Subtype.ext (P.lab_unique y.2 h h')
  have c : ∀ m i j k : Fin 3, m ≠ i → m ≠ j → m ≠ k → i = j ∨ i = k ∨ j = k := by decide
  rcases c m i1 i2 i3 a1 a2 a3 with rfl | rfl | rfl
  exacts [n12 (u l1 l2), n13 (u l1 l3), n23 (u l2 l3)]

/-- The type is the same along a path. -/
theorem Pl.reach_ty {y z : Ints a} (r : (H G S a).Reachable y z) {m : Fin 3} (t : Ty a b m y.1) : Ty a b m z.1 := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => exact t
  | @cons u _ _ h _ ih => obtain ⟨i, hi⟩ := h; exact ih (P.lab_ty u.2 hi t).2

/-- **The step at a side** in the plane `j`, in the coordinates `X = a_j / a_m`, `Y = a_k / a_m`. -/
theorem Pl.side_alg {j k m : Fin 3} (jk : j ≠ k) (jm : j ≠ m) (km : k ≠ m) {y z : V} (hy : Int a y) (hz : Int a z) (h : Lab G S a j y z) :
    a z k / a z m = a y k / a y m ∧ a y j / a y m * (a z j / a z m) = -(1 + (a y k / a y m) ^ 2) := by
  obtain ⟨s, hs, s0, hb⟩ := h
  have e1 := (P.T.A.adj _ _ hb.1.ne).1 hb.1; have e2 := (P.T.A.adj _ _ hb.2.1.ne).1 hb.2.1; have e3 := (P.T.A.adj _ _ hb.2.2.ne).1 hb.2.2
  rw [dt3 _ _ jk jm km] at e1 e2 e3
  rw [s0, zero_mul, zero_add] at e1 e2
  have sk := P.T.side hs jk s0; have sm := P.T.side hs jm s0
  have y1 := hy m; have z1 := hz m
  have e : a z k / a z m = a y k / a y m := by
    rw [div_eq_div_iff z1 y1]
    exact mul_left_cancel₀ sk (by linear_combination (a y m) * e2 - (a z m) * e1)
  refine ⟨e, ?_⟩
  have e4 : a y k * a z k * a y m = a y k ^ 2 * a z m := by rw [div_eq_div_iff z1 y1] at e; linear_combination (a y k) * e
  field_simp
  linear_combination (a y m) * e3 - e4

/-- **The numbers along a path** of a type: `j` is the label of its first side. -/
theorem Pl.path_alt {j k m : Fin 3} (jk : j ≠ k) (jm : j ≠ m) (km : k ≠ m) {y z : Ints a} (p : (H G S a).Walk y z) (hp : p.IsPath) (t : Ty a b m y.1)
    (first : 0 < p.length → Lab G S a j (p.getVert 0).1 (p.getVert 1).1) :
    Alt (fun i => a (p.getVert i).1 j / a (p.getVert i).1 m) (fun i => a (p.getVert i).1 k / a (p.getVert i).1 m) p.length := by
  have ty : ∀ i, Ty a b m (p.getVert i).1 := fun i => P.reach_ty ⟨p.take i⟩ t
  have lab : ∀ i < p.length, (i % 2 = 0 → Lab G S a j (p.getVert i).1 (p.getVert (i + 1)).1) ∧ (i % 2 = 1 → Lab G S a k (p.getVert i).1 (p.getVert (i + 1)).1) := by
    intro i
    induction i with
    | zero => intro h; exact ⟨fun _ => first h, fun h => absurd h (by omega)⟩
    | succ i ih =>
      intro h
      obtain ⟨h0, h1⟩ := ih (by omega)
      obtain ⟨l, hl⟩ := p.adj_getVert_succ h
      have lm := (P.lab_ty (p.getVert (i + 1)).2 hl (ty _)).1
      have two : ∀ l', Lab G S a l' (p.getVert i).1 (p.getVert (i + 1)).1 → l ≠ l' := fun l' h' e => by
        subst e
        have := hp.getVert_injOn (by simp; omega) (by simp; omega) (Subtype.ext (P.lab_unique (p.getVert (i + 1)).2 h'.symm hl))
        omega
      constructor
      · intro e
        have := two k (h1 (by omega))
        rcases all3 jk jm km l with rfl | rfl | rfl
        exacts [hl, absurd rfl this, absurd rfl lm]
      · intro e
        have := two j (h0 (by omega))
        rcases all3 jk jm km l with rfl | rfl | rfl
        exacts [absurd rfl this, hl, absurd rfl lm]
  have nz : ∀ i l, a (p.getVert i).1 l / a (p.getVert i).1 m ≠ 0 := fun i l => div_ne_zero ((p.getVert i).2 l) ((p.getVert i).2 m)
  exact ⟨fun i _ => nz i j, fun i _ => nz i k, fun i hi e => P.side_alg jk jm km (p.getVert i).2 (p.getVert (i + 1)).2 ((lab i hi).1 e),
    fun i hi e => P.side_alg jk.symm km jm (p.getVert i).2 (p.getVert (i + 1)).2 ((lab i hi).2 e)⟩

/-- The planes for a path with at least one side. -/
theorem Pl.exists_planes {y z : Ints a} {m : Fin 3} (t : Ty a b m y.1) (p : (H G S a).Walk y z) (h : 0 < p.length) : ∃ j k, j ≠ k ∧ j ≠ m ∧ k ≠ m ∧ Lab G S a j (p.getVert 0).1 (p.getVert 1).1 := by
  obtain ⟨j, hj⟩ := p.adj_getVert_succ h
  have t0 : Ty a b m (p.getVert 0).1 := by rw [p.getVert_zero]; exact t
  have jm := (P.lab_ty (p.getVert 0).2 hj t0).1
  obtain ⟨k, jk, mk⟩ := third3 j m jm.symm
  exact ⟨j, k, jk, jm.symm, mk.symm, hj⟩

/-- The right angle in these coordinates. -/
theorem Pl.adj_coord {j k m : Fin 3} (jk : j ≠ k) (jm : j ≠ m) (km : k ≠ m) {y z : V} (hy : Int a y) (hz : Int a z) (h : G.Adj y z) :
    1 + a y j / a y m * (a z j / a z m) + a y k / a y m * (a z k / a z m) = 0 := by
  have e := (P.T.A.adj _ _ h.ne).1 h
  rw [dt3 _ _ jk jm km] at e
  have y1 := hy m; have z1 := hz m
  field_simp
  linear_combination e

/-- **The paths are induced.** -/
theorem Pl.induced {y z : Ints a} (r : (H G S a).Reachable y z) (h : G.Adj y.1 z.1) : (H G S a).Adj y z := by
  obtain ⟨p, hp⟩ := r.exists_isPath
  rcases Nat.lt_or_ge p.length 2 with l | l
  · have : p.length ≠ 0 := fun e => h.ne (congrArg Subtype.val (SimpleGraph.Walk.eq_of_length_eq_zero e))
    exact SimpleGraph.Walk.adj_of_length_eq_one (by omega : p.length = 1)
  · exfalso
    have n : p.getVert 0 ≠ p.getVert 2 := fun e => by have := hp.getVert_injOn (by simp) (by simpa using l) e; omega
    obtain ⟨m, t⟩ := P.two_nbrs (p.adj_getVert_succ (show 0 < p.length by omega)).symm (p.adj_getVert_succ (show 1 < p.length by omega)) n
    have t : Ty a b m y.1 := P.reach_ty (SimpleGraph.Reachable.symm ⟨p.take 1⟩) t
    obtain ⟨j, k, jk, jm, km, first⟩ := P.exists_planes t p (by omega)
    have A := P.path_alt jk jm km p hp t fun _ => first
    have := P.adj_coord jk jm km y.2 z.2 h
    refine A.no_chord (i := 0) (i' := p.length) (by omega) le_rfl ?_
    simpa using this

/-- **There is no cycle of sides**: at a vertex of a cycle where the greatest coordinate occurs one side leads to a greater one. -/
theorem Pl.acyclic : (H G S a).IsAcyclic := by
  intro v C hC
  have adj0 : (H G S a).Adj v C.snd := C.adj_snd hC.not_nil
  have adj1 : (H G S a).Adj v C.penultimate := (C.adj_penultimate hC.not_nil).symm
  obtain ⟨m, t⟩ := P.two_nbrs adj0 adj1 hC.snd_ne_penultimate
  obtain ⟨j, k, mj, mk, jk, -⟩ := SignField.others m
  let f : Ints a → ℝ := fun w => max |a w.1 j / a w.1 m| |a w.1 k / a w.1 m|
  obtain ⟨w, hw, mx⟩ := Finset.exists_max_image C.support.toFinset f ⟨v, by simp⟩
  have hw := List.mem_toFinset.1 hw
  have hD := hC.rotate hw
  have sub : ∀ u ∈ (C.rotate w hw).support, f u ≤ f w := fun u hu => mx u (List.mem_toFinset.2 ((C.mem_support_rotate_iff w hw).1 hu))
  have tw : Ty a b m w.1 := P.reach_ty ⟨C.takeUntil w hw⟩ t
  -- a side in each of the two planes, on the cycle
  have side : ∀ i, i ≠ m → ∃ u, f u ≤ f w ∧ Lab G S a i w.1 u.1 := fun i im => by
    obtain ⟨i1, l1⟩ := (C.rotate w hw).adj_snd hD.not_nil
    obtain ⟨i2, l2⟩ := ((C.rotate w hw).adj_penultimate hD.not_nil).symm
    have n1 := (P.lab_ty w.2 l1 tw).1; have n2 := (P.lab_ty w.2 l2 tw).1
    have n12 : i1 ≠ i2 := fun e => by subst e; exact hD.snd_ne_penultimate (Subtype.ext (P.lab_unique w.2 l1 l2))
    have c : ∀ m i i1 i2 : Fin 3, i ≠ m → m ≠ i1 → m ≠ i2 → i1 ≠ i2 → i = i1 ∨ i = i2 := by decide
    rcases c m i i1 i2 im n1 n2 n12 with rfl | rfl
    · exact ⟨_, sub _ (SimpleGraph.Walk.getVert_mem_support _ 1), l1⟩
    · exact ⟨_, sub _ (SimpleGraph.Walk.getVert_mem_support (C.rotate w hw) ((C.rotate w hw).length - 1)), l2⟩
  -- the smaller coordinate changes to a greater one
  have big : ∀ x y y' : ℝ, |y| ≤ |x| → y ≠ 0 → y * y' = -(1 + x ^ 2) → |x| < |y'| := fun x y y' h y0 e => by
    have e' : |y| * |y'| = 1 + |x| ^ 2 := by rw [← abs_mul, e, abs_neg, abs_of_pos (by positivity), sq_abs]
    by_contra k
    push Not at k
    have := mul_le_mul h k (abs_nonneg _) (abs_nonneg _)
    nlinarith
  rcases le_total |a w.1 k / a w.1 m| |a w.1 j / a w.1 m| with l | l
  · obtain ⟨u, hu, hl⟩ := side k mk.symm
    obtain ⟨-, e⟩ := P.side_alg jk.symm mk.symm mj.symm w.2 u.2 hl
    have := big _ _ _ l (div_ne_zero (w.2 k) (w.2 m)) e
    have h1 : |a u.1 k / a u.1 m| ≤ f u := le_max_right _ _
    have h2 : f w = |a w.1 j / a w.1 m| := max_eq_left l
    linarith
  · obtain ⟨u, hu, hl⟩ := side j mj.symm
    obtain ⟨-, e⟩ := P.side_alg jk mj.symm mk.symm w.2 u.2 hl
    have := big _ _ _ l (div_ne_zero (w.2 j) (w.2 m)) e
    have h1 : |a u.1 j / a u.1 m| ≤ f u := le_max_left _ _
    have h2 : f w = |a w.1 k / a w.1 m| := max_eq_right l
    linarith

/-- The number of paths is the number of interiors less the number of sides. -/
theorem Pl.paths [Fintype V] : Fintype.card (H G S a).ConnectedComponent + (H G S a).edgeFinset.card = Fintype.card (Ints a) := by
  have h := IntegralTurns.degree_sum P.acyclic
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, Nat.card_eq_fintype_card] at h
  omega

end

end MissingSignPaths
