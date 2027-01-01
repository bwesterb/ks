import AcyclicContacts.Capacity

/-!
# The capacities are sharp (056bp46, section 2)

`a = (1,0,0)`, `b = (3,4,0)`, common normal `n = (0,0,1)`, so `|a·b| = 3/5` for unit vectors.  The bases on `a` have the parameters `(3/5)^(2i)`, those on `b` the parameters `(3/5)^(2j+1)`: one path
`P 0, Q 0, P 1, Q 1, ...`.
-/

open scoped Classical InnerProductSpace
open TriangleRules hiding cross
open BowTies BalancedCuts

namespace AcyclicContacts

/-- The rays of the example. -/
inductive Ry | a | b | u | v | n | p (i : ℕ) | p' (i : ℕ) | q (j : ℕ) | q' (j : ℕ)

namespace Ry

/-- The parameters. -/
noncomputable def t (i : ℕ) : ℝ := (3 / 5) ^ (2 * i)
noncomputable def s (j : ℕ) : ℝ := (3 / 5) ^ (2 * j + 1)

theorem t_pos (i : ℕ) : 0 < t i := by unfold t; positivity
theorem s_pos (i : ℕ) : 0 < s i := by unfold s; positivity
theorem pow_inj {i j : ℕ} (h : ((3 : ℝ) / 5) ^ i = (3 / 5) ^ j) : i = j := pow_right_injective₀ (by norm_num) (by norm_num) h
theorem t_inj {i j : ℕ} (h : t i = t j) : i = j := by have := pow_inj h; omega
theorem s_inj {i j : ℕ} (h : s i = s j) : i = j := by have := pow_inj h; omega
theorem same (j : ℕ) : 5 * s j = 3 * t j := by unfold s t; rw [pow_succ]; ring
theorem next (j : ℕ) : 3 * s j = 5 * t (j + 1) := by unfold s t; rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, pow_succ _ (2 * j + 1)]; ring

/-- The vectors. -/
noncomputable def x : Ry → E
  | a => !₂[1, 0, 0] | b => !₂[3, 4, 0] | u => !₂[0, 1, 0] | v => !₂[-4, 3, 0] | n => !₂[0, 0, 1]
  | p i => !₂[0, 1, t i] | p' i => !₂[0, t i, -1] | q j => !₂[-4, 3, 5 * s j] | q' j => !₂[-4 * s j, 3 * s j, -5]

theorem orth_iff {r w : Ry} : Orth x r w ↔ x r 0 * x w 0 + x r 1 * x w 1 + x r 2 * x w 2 = 0 := by rw [Orth, inner_coord]

theorem rays : IsRays x := by
  constructor
  · intro r e
    have e0 := congrArg (fun z : E => z 0) e; have e1 := congrArg (fun z : E => z 1) e; have e2 := congrArg (fun z : E => z 2) e
    cases r <;> simp [x] at e0 e1 e2
  · intro r w n c e
    have e0 := congrArg (fun z : E => z 0) e; have e1 := congrArg (fun z : E => z 1) e; have e2 := congrArg (fun z : E => z 2) e
    -- cross product zero
    have f0 : x w 1 * x r 2 = x w 2 * x r 1 := by simp at e1 e2; rw [e1, e2]; ring
    have f1 : x w 0 * x r 2 = x w 2 * x r 0 := by simp at e0 e2; rw [e0, e2]; ring
    have f2 : x w 0 * x r 1 = x w 1 * x r 0 := by simp at e0 e1; rw [e0, e1]; ring
    clear e e0 e1 e2
    have tp := t_pos; have sp := s_pos
    cases r <;> cases w <;> simp [x] at f0 f1 f2 n
    all_goals first
      | exact absurd rfl n
      | (rename_i i j; exact n (t_inj (by linarith)))
      | (rename_i i j; exact n (s_inj (by linarith)))
      | (rename_i i j; nlinarith [tp i, sp i, tp j, sp j, mul_pos (tp i) (sp j), mul_pos (sp i) (tp j), mul_pos (tp i) (tp j), mul_pos (sp i) (sp j)])
      | (rename_i i; nlinarith [tp i, sp i])
      | nlinarith

/-- The bases. -/
noncomputable def P (i : ℕ) : Finset Ry := {a, p i, p' i}
noncomputable def Q (j : ℕ) : Finset Ry := {b, q j, q' j}
noncomputable def P0 : Finset Ry := {a, u, n}
noncomputable def Q0 : Finset Ry := {b, v, n}

theorem basis {r w z : Ry} (h1 : r ≠ w) (h2 : r ≠ z) (h3 : w ≠ z) (o1 : Orth x r w) (o2 : Orth x r z) (o3 : Orth x w z) : IsBasis x {r, w, z} := by
  refine ⟨Finset.card_eq_three.2 ⟨r, w, z, h1, h2, h3, rfl⟩, fun k hk l hl kl => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk hl
  rcases hk with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl <;> first | exact absurd rfl kl | assumption | (apply orth_symm; assumption)

theorem basis_P (i : ℕ) : IsBasis x (P i) := basis (by simp) (by simp) (by simp) (by rw [orth_iff]; simp [x]) (by rw [orth_iff]; simp [x]) (by rw [orth_iff]; simp [x])
theorem basis_Q (j : ℕ) : IsBasis x (Q j) := basis (by simp) (by simp) (by simp) (by rw [orth_iff]; simp [x]; norm_num) (by rw [orth_iff]; simp [x]; ring) (by rw [orth_iff]; simp [x]; ring)
theorem basis_P0 : IsBasis x P0 := basis (by simp) (by simp) (by simp) (by rw [orth_iff]; simp [x]) (by rw [orth_iff]; simp [x]) (by rw [orth_iff]; simp [x])
theorem basis_Q0 : IsBasis x Q0 := basis (by simp) (by simp) (by simp) (by rw [orth_iff]; simp [x]; norm_num) (by rw [orth_iff]; simp [x]) (by rw [orth_iff]; simp [x])

theorem P_inj : Function.Injective P := fun i j e => by
  have : p i ∈ P j := e ▸ (by simp [P] : p i ∈ P i)
  simpa [P] using this
theorem Q_inj : Function.Injective Q := fun i j e => by
  have : q i ∈ Q j := e ▸ (by simp [Q] : q i ∈ Q i)
  simpa [Q] using this
theorem P_ne (i : ℕ) : P i ≠ P0 := fun e => by have : p i ∈ P0 := e ▸ (by simp [P] : p i ∈ P i); simp [P0] at this
theorem Q_ne (i : ℕ) : Q i ≠ Q0 := fun e => by have : q i ∈ Q0 := e ▸ (by simp [Q] : q i ∈ Q i); simp [Q0] at this

/-- The stars: `A` ordinary bases and `e` exceptional ones. -/
noncomputable def X (A e : ℕ) : Finset (Finset Ry) := (Finset.range A).image P ∪ (Finset.range e).image fun _ => P0
noncomputable def Y (B e : ℕ) : Finset (Finset Ry) := (Finset.range B).image Q ∪ (Finset.range e).image fun _ => Q0

theorem mem_X {A e : ℕ} {R : Finset Ry} : R ∈ X A e ↔ (∃ i < A, P i = R) ∨ 0 < e ∧ P0 = R := by
  simp only [X, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  exact or_congr Iff.rfl ⟨fun ⟨i, h, k⟩ => ⟨by omega, k⟩, fun ⟨h, k⟩ => ⟨0, h, k⟩⟩
theorem mem_Y {A e : ℕ} {R : Finset Ry} : R ∈ Y A e ↔ (∃ i < A, Q i = R) ∨ 0 < e ∧ Q0 = R := by
  simp only [Y, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  exact or_congr Iff.rfl ⟨fun ⟨i, h, k⟩ => ⟨by omega, k⟩, fun ⟨h, k⟩ => ⟨0, h, k⟩⟩

theorem card_const {e : ℕ} (he : e ≤ 1) (R : Finset Ry) : ((Finset.range e).image fun _ => R).card = e := by
  obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
  all_goals simp

theorem exc_X {A e : ℕ} : exceptional x b (X A e) = (Finset.range e).image fun _ => P0 := by
  ext R; rw [mem_exceptional, mem_X]; simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨i, -, rfl⟩ | ⟨h, rfl⟩, r, hr, o⟩
    · have := t_pos i
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> rw [orth_iff] at o <;> simp [x] at o <;> linarith
    · exact ⟨0, h, rfl⟩
  · rintro ⟨i, h, rfl⟩; exact ⟨Or.inr ⟨by omega, rfl⟩, n, by simp [P0], by rw [orth_iff]; simp [x]⟩
theorem exc_Y {A e : ℕ} : exceptional x a (Y A e) = (Finset.range e).image fun _ => Q0 := by
  ext R; rw [mem_exceptional, mem_Y]; simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨i, -, rfl⟩ | ⟨h, rfl⟩, r, hr, o⟩
    · have := s_pos i
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> rw [orth_iff] at o <;> simp [x] at o <;> linarith
    · exact ⟨0, h, rfl⟩
  · rintro ⟨i, h, rfl⟩; exact ⟨Or.inr ⟨by omega, rfl⟩, n, by simp [Q0], by rw [orth_iff]; simp [x]⟩

theorem card_X {A e : ℕ} (he : e ≤ 1) : (X A e).card = A + e := by
  rw [X, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ P_inj, Finset.card_range, card_const he]
  refine Finset.disjoint_left.2 fun R h k => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; obtain ⟨_, -, k⟩ := Finset.mem_image.1 k
  exact P_ne i k.symm
theorem card_Y {A e : ℕ} (he : e ≤ 1) : (Y A e).card = A + e := by
  rw [Y, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Q_inj, Finset.card_range, card_const he]
  refine Finset.disjoint_left.2 fun R h k => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; obtain ⟨_, -, k⟩ := Finset.mem_image.1 k
  exact Q_ne i k.symm

theorem two_stars (A B e e' : ℕ) : TwoStars x a b (X A e) (Y B e') := by
  refine ⟨rays, by simp, by rw [orth_iff]; simp [x], fun R h => ?_, fun R h => ?_⟩
  · rcases mem_X.1 h with ⟨i, -, rfl⟩ | ⟨-, rfl⟩
    exacts [⟨basis_P i, by simp [P]⟩, ⟨basis_P0, by simp [P0]⟩]
  · rcases mem_Y.1 h with ⟨i, -, rfl⟩ | ⟨-, rfl⟩
    exacts [⟨basis_Q i, by simp [Q]⟩, ⟨basis_Q0, by simp [Q0]⟩]

theorem o_same (j : ℕ) : Orth x (p' j) (q j) := by rw [orth_iff]; simp [x]; linarith [same j]
theorem o_next (j : ℕ) : Orth x (p (j + 1)) (q' j) := by rw [orth_iff]; simp [x]; linarith [next j]
theorem o_nb : Orth x n b := by rw [orth_iff]; simp [x]
theorem o_an : Orth x a n := by rw [orth_iff]; simp [x]

theorem disj (i j : ℕ) : Disjoint (P i) (Q j) := by simp [P, Q]
theorem disj1 (j : ℕ) : Disjoint P0 (Q j) := by simp [P0, Q]
theorem disj2 (i : ℕ) : Disjoint (P i) Q0 := by simp [P, Q0]

/-- The contacts and the witnesses of the example. -/
noncomputable def con : ℕ ⊕ ℕ ⊕ ℕ ⊕ ℕ → Finset Ry × Finset Ry
  | .inl j => (P j, Q j) | .inr (.inl j) => (P (j + 1), Q j) | .inr (.inr (.inl j)) => (P0, Q j) | .inr (.inr (.inr i)) => (P i, Q0)
def wit : ℕ ⊕ ℕ ⊕ ℕ ⊕ ℕ → Ry × Ry
  | .inl j => (p' j, q j) | .inr (.inl j) => (p (j + 1), q' j) | .inr (.inr (.inl _)) => (n, b) | .inr (.inr (.inr _)) => (a, n)

theorem con_inj : Function.Injective con := by
  rintro (i | i | i | i) (j | j | j | j) h <;> simp only [con, Prod.mk.injEq, P_inj.eq_iff, Q_inj.eq_iff, P_ne, Q_ne, (P_ne _).symm, (Q_ne _).symm, and_false, false_and, and_true, true_and] at h
  all_goals first | (exact absurd h (by omega)) | (congr 1; done) | (congr 2; omega) | (congr 3; omega) | (congr 4) | (congr 1; omega) | simp_all | omega

end Ry

open Ry

theorem sharp : Sharp := by
  intro A B e e' hB hA he he'
  have t := two_stars A B e e'
  have cX := card_X (A := A) he; have cY := card_Y (A := B) he'
  have eX : (exceptional x b (X A e)).card = e := by rw [exc_X, card_const he]
  have eY : (exceptional x a (Y B e')).card = e' := by rw [exc_Y, card_const he']
  obtain ⟨-, -, c1, c2⟩ := capacities _ x a b _ _ t A B e e' eX.symm eY.symm cX.symm cY.symm
  refine ⟨Ry, x, a, b, X A e, Y B e', t, eX, eY, cX, cY, le_antisymm c1 ?_, ?_⟩
  · let S := (Finset.range B).disjSum ((Finset.range (min B (A - 1))).disjSum ((Finset.range (e * B)).disjSum (Finset.range (e' * A))))
    have : S.card = cap A B + e * B + e' * A := by simp only [S, Finset.card_disjSum, Finset.card_range]; unfold cap; omega
    rw [← this]
    refine Finset.card_le_card_of_injOn con (fun z hz => ?_) con_inj.injOn
    have hz : z ∈ S := hz
    obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
    all_goals obtain rfl | rfl : e' = 0 ∨ e' = 1 := by omega
    all_goals
      rcases z with j | j | j | j <;> simp only [S, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, Finset.mem_range] at hz <;> refine Finset.mem_coe.2 (mem_contacts.2 ?_)
      · exact ⟨mem_X.2 (Or.inl ⟨j, by omega, rfl⟩), mem_Y.2 (Or.inl ⟨j, by omega, rfl⟩), disj _ _, p' j, by simp [con, P], q j, by simp [con, Q], o_same j⟩
      · exact ⟨mem_X.2 (Or.inl ⟨j + 1, by omega, rfl⟩), mem_Y.2 (Or.inl ⟨j, by omega, rfl⟩), disj _ _, p (j + 1), by simp [con, P], q' j, by simp [con, Q], o_next j⟩
      · first | (exfalso; omega) | exact ⟨mem_X.2 (Or.inr ⟨by omega, rfl⟩), mem_Y.2 (Or.inl ⟨j, by omega, rfl⟩), disj1 _, n, by simp [con, P0], b, by simp [con, Q], o_nb⟩
      · first | (exfalso; omega) | exact ⟨mem_X.2 (Or.inl ⟨j, by omega, rfl⟩), mem_Y.2 (Or.inr ⟨by omega, rfl⟩), disj2 _, a, by simp [con, P], n, by simp [con, Q0], o_an⟩
  · refine le_antisymm (c2.trans (by rw [min_eq_left hB, min_eq_left (hB.trans hA)]; omega)) ?_
    let S := (Finset.range B).disjSum ((Finset.range (min B (A - 1))).disjSum ((Finset.range e).disjSum (Finset.range e')))
    have : S.card = cap A B + e + e' := by simp only [S, Finset.card_disjSum, Finset.card_range]; unfold cap; omega
    rw [← this]
    refine Finset.card_le_card_of_injOn wit (fun z hz => ?_) fun z hz w hw h => ?_
    · have hz : z ∈ S := hz
      rcases z with j | j | j | j <;> simp only [S, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, Finset.mem_range] at hz <;> refine Finset.mem_coe.2 (mem_across.2 ?_)
      · exact ⟨P j, mem_X.2 (Or.inl ⟨j, by omega, rfl⟩), Q j, mem_Y.2 (Or.inl ⟨j, by omega, rfl⟩), disj _ _, by simp [P, wit], by simp [Q, wit], o_same j⟩
      · exact ⟨P (j + 1), mem_X.2 (Or.inl ⟨j + 1, by omega, rfl⟩), Q j, mem_Y.2 (Or.inl ⟨j, by omega, rfl⟩), disj _ _, by simp [P, wit], by simp [Q, wit], o_next j⟩
      · exact ⟨P0, mem_X.2 (Or.inr ⟨by omega, rfl⟩), Q 0, mem_Y.2 (Or.inl ⟨0, by omega, rfl⟩), disj1 _, by simp [P0, wit], by simp [Q, wit], o_nb⟩
      · exact ⟨P 0, mem_X.2 (Or.inl ⟨0, by omega, rfl⟩), Q0, mem_Y.2 (Or.inr ⟨by omega, rfl⟩), disj2 _, by simp [P, wit], by simp [Q0, wit], o_an⟩
    · have hz : z ∈ S := hz
      have hw : w ∈ S := hw
      rcases z with i | i | i | i <;> rcases w with j | j | j | j <;> simp only [S, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, Finset.mem_range] at hz hw <;> simp [wit] at h ⊢ <;> omega

end AcyclicContacts
