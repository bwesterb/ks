import ModularRank.Normals

/-!
# Frame identities with at most five terms (057zzaw, sections 2 and 3)

`sparse_unit`: for unit vectors.  The positive and the negative terms are written as multisets `P`, `N`; the trace leaves the sizes 0+0, 1+1, 2+2, 3+0, 4+1.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays NoSquare third)

namespace ModularRank

open EvenBases

variable {V : Type} [DecidableEq V] {x : V → E} {T : Finset (Finset V)}

theorem SignedSum.neg {v : V → ℤ} (h : SignedSum x T v) : SignedSum x T fun w => -v w := by
  obtain ⟨L, l, a, e⟩ := h
  refine ⟨L.map fun p => (-p.1, p.2), by simpa using l, fun p hp => ?_, fun w => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨s, b⟩ := a q hq
    exact ⟨by rcases s with s | s <;> simp [s], b⟩
  · change -v w = _
    rw [e w, List.map_map]
    clear l a e
    induction L with
    | nil => rfl
    | cons p L ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, neg_add, ih]
      congr 1
      simp only [Function.comp_apply]; split_ifs <;> simp

/-- The term of one ray. -/
noncomputable abbrev pr (x : V → E) (w w' : E) (u : V) : ℝ := ⟪w, x u⟫_ℝ * ⟪x u, w'⟫_ℝ

theorem ite_three {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (e : ℤ) (w : V) :
    (if w ∈ ({a, b, c} : Finset V) then e else 0) = e * ((if w = a then 1 else 0) + (if w = b then 1 else 0) + (if w = c then 1 else 0)) := by
  by_cases h1 : w = a
  · subst h1; simp [ab, ac]
  · by_cases h2 : w = b
    · subst h2; simp [bc, h1]
    · by_cases h3 : w = c
      · subst h3; simp [h1, h2]
      · simp [h1, h2, h3]

theorem card_eq_four {s : Multiset V} (h : s.card = 4) : ∃ a b c d, s = {a, b, c, d} := by
  induction s using Quotient.inductionOn with
  | h L => match L, h with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

section
variable (h : Unit x T)
include h

theorem base_of {a b c : V} (ab : (orthGraph x).Adj a b) (ac : (orthGraph x).Adj a c) (bc : (orthGraph x).Adj b c) (ha : a ∈ used T) (hb : b ∈ used T) (hc : c ∈ used T) :
    ({a, b, c} : Finset V) ⊆ used T ∧ (orthGraph x).IsNClique 3 {a, b, c} :=
  ⟨by intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl <;> assumption, SimpleGraph.is3Clique_iff.2 ⟨a, b, c, ab, ac, bc, rfl⟩⟩

/-- If one normal is a ray, so is the other. -/
theorem half (lo : ∀ v ∈ used T, 2 ≤ mult T v) (n31 : (used T).card ≤ 31) {a a' b b' y : V} (sp : Split (x a) (x a') (x b) (x b') (x y))
    (id : ∀ w w', pr x w w' a + pr x w w' a' + pr x w w' b + pr x w w' b' = ⟪w, w'⟫_ℝ + pr x w w' y) (ay : a ≠ y) (a'y : a' ≠ y) (b'y : b' ≠ y) (bY : b ≠ y)
    (ma : 3 ≤ mult T a) (ma' : 3 ≤ mult T a') (my : 3 ≤ mult T y) {z' : V} (hz' : z' ∈ used T) (bz : (orthGraph x).Adj b z') (bz' : (orthGraph x).Adj b' z') :
    ∃ z ∈ used T, (orthGraph x).Adj a z ∧ (orthGraph x).Adj a' z ∧ (orthGraph x).Adj y z ∧ (orthGraph x).Adj z' z ∧ (orthGraph x).Adj y z' := by
  have usd : ∀ {v}, 3 ≤ mult T v → v ∈ used T := fun k => mult_pos.2 (by omega)
  obtain ⟨n, F⟩ := exists_frame (h.one a) (h.one a') sp.ab
  have G : IsFrame (x b) (x b') (x z') := ⟨h.one _, h.one _, h.one _, sp.cd, bz.2, bz'.2⟩
  obtain ⟨-, -, hn, -, an, a'n⟩ := _root_.id F
  have yn : ⟪x y, n⟫_ℝ = 0 := by
    have := frame_sq F (x y) (h.one y); have := sp.yab
    rw [real_inner_comm (x y), real_inner_comm (x y)] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have yz : ⟪x y, x z'⟫_ℝ = 0 := by
    have := frame_sq G (x y) (h.one y); have := sp.ycd
    rw [real_inner_comm (x y), real_inner_comm (x y)] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have nz : ⟪n, x z'⟫_ℝ = 0 := by
    have := id n (x z')
    simp only [pr] at this
    rw [real_inner_comm (x a) n, real_inner_comm (x a') n, an, a'n, bz.2, bz'.2, yz] at this; linarith
  have na0 : ⟪x a, x y⟫_ℝ ≠ 0 := fun k => sq_ne h a'y (by have := sp.yab; rw [k] at this; linarith)
  have na0' : ⟪x a', x y⟫_ℝ ≠ 0 := fun k => sq_ne h ay (by have := sp.yab; rw [k] at this; linarith)
  have yz' := adj_of0 h yz
  have := lo z' hz'
  obtain ⟨z, hz, k⟩ := exists_normal_ray h lo n31 (adj_of0 h sp.ab) yz' ay (fun e => na0 (by rw [e]; exact symm0 yz')) a'y (fun e => na0' (by rw [e]; exact symm0 yz'))
    (fun p hp => by
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact usd ma
      · exact usd ma'
      · exact usd my
      · exact hz') (by omega) hn (fun p hp => by
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · rw [real_inner_comm]; exact an
      · rw [real_inner_comm]; exact a'n
      · rw [real_inner_comm]; exact yn
      · exact nz)
  exact ⟨z, hz, k _ (by simp), k _ (by simp), k _ (by simp), k _ (by simp), yz'⟩

/-- **Five terms**: both normals are rays, and they form a base with `y`. -/
theorem both_normals (lo : ∀ v ∈ used T, 2 ≤ mult T v) (n31 : (used T).card ≤ 31) {a a' b b' y : V} (sp : Split (x a) (x a') (x b) (x b') (x y))
    (id : ∀ w w', pr x w w' a + pr x w w' a' + pr x w w' b + pr x w w' b' = ⟪w, w'⟫_ℝ + pr x w w' y) (ay : a ≠ y) (a'y : a' ≠ y) (bY : b ≠ y) (b'y : b' ≠ y)
    (ab : a ≠ b) (ab' : a ≠ b') (a'b : a' ≠ b) (a'b' : a' ≠ b')
    (ma : 3 ≤ mult T a) (ma' : 3 ≤ mult T a') (mb : 3 ≤ mult T b) (mb' : 3 ≤ mult T b') (my : 3 ≤ mult T y) :
    ∃ z ∈ used T, ∃ z' ∈ used T, (orthGraph x).Adj a z ∧ (orthGraph x).Adj a' z ∧ (orthGraph x).Adj b z' ∧ (orthGraph x).Adj b' z' ∧ (orthGraph x).Adj y z ∧ (orthGraph x).Adj y z' ∧ (orthGraph x).Adj z z' := by
  by_cases H' : ∃ z' ∈ used T, (orthGraph x).Adj b z' ∧ (orthGraph x).Adj b' z'
  · obtain ⟨z', hz', bz, bz'⟩ := H'
    obtain ⟨z, hz, k1, k2, k3, k4, k5⟩ := half h lo n31 sp id ay a'y b'y bY ma ma' my hz' bz bz'
    exact ⟨z, hz, z', hz', k1, k2, bz, bz', k3, k5, k4.symm⟩
  by_cases H : ∃ z ∈ used T, (orthGraph x).Adj a z ∧ (orthGraph x).Adj a' z
  · obtain ⟨z, hz, az, az'⟩ := H
    obtain ⟨z', hz', k1, k2, k3, k4, k5⟩ := half h lo n31 ⟨sp.cd, sp.ab, sp.ycd, sp.yab⟩ (fun w w' => by rw [← id w w']; ring) bY b'y a'y ay mb mb' my hz az az'
    exact ⟨z, hz, z', hz', az, az', k1, k2, k5, k3, k4⟩
  exfalso
  obtain ⟨n, F⟩ := exists_frame (h.one a) (h.one a') sp.ab
  obtain ⟨n', G⟩ := exists_frame (h.one b) (h.one b') sp.cd
  obtain ⟨-, -, hn, -, an, a'n⟩ := _root_.id F
  obtain ⟨-, -, hn', -, bn, b'n⟩ := _root_.id G
  have yn : ⟪x y, n⟫_ℝ = 0 := by
    have := frame_sq F (x y) (h.one y); have := sp.yab
    rw [real_inner_comm (x y), real_inner_comm (x y)] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have yn' : ⟪x y, n'⟫_ℝ = 0 := by
    have := frame_sq G (x y) (h.one y); have := sp.ycd
    rw [real_inner_comm (x y), real_inner_comm (x y)] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have nn : ⟪n, n'⟫_ℝ = 0 := by
    have := id n n'
    simp only [pr] at this
    rw [real_inner_comm (x a) n, real_inner_comm (x a') n, an, a'n, bn, b'n, yn'] at this; linarith
  have K : IsFrame (x y) n n' := ⟨h.one y, hn, hn', yn, yn', nn⟩
  have ze : ∀ {p q : V}, ⟪x p, x y⟫_ℝ ^ 2 + ⟪x q, x y⟫_ℝ ^ 2 = 1 → q ≠ y → ⟪x p, x y⟫_ℝ ≠ 0 := fun e qy k => sq_ne h qy (by rw [k] at e; linarith)
  have flip : ∀ {p : V} {m : E}, ⟪x p, m⟫_ℝ = 0 → ⟪m, x p⟫_ℝ = 0 := fun k => by rw [real_inner_comm]; exact k
  have nor : ∀ {p q r w : V} {m : E}, ‖m‖ = 1 → p ≠ q → ⟪x p, m⟫_ℝ = 0 → ⟪x q, m⟫_ℝ = 0 → ⟪x r, m⟫_ℝ = 0 → (orthGraph x).Adj p w → (orthGraph x).Adj q w → (orthGraph x).Adj r w :=
    fun hm pq k1 k2 k3 a1 a2 => (adj_of0 h (by
      rw [on_normal (h.one _) (h.one _) hm (sq_ne h pq) (flip k1) (flip k2) (symm0 a1) (symm0 a2), real_inner_smul_left, flip k3, mul_zero])).symm
  refine Crossed.false (A := ![a, a']) (B := ![b, b']) (y := y) h ?_ lo n31
  constructor
  · exact adj_of0 h sp.ab
  · exact adj_of0 h sp.cd
  · intro i; fin_cases i
    · exact ze sp.yab a'y
    · exact ze (by rw [add_comm]; exact sp.yab) ay
  · intro i; fin_cases i
    · exact ze sp.ycd b'y
    · exact ze (by rw [add_comm]; exact sp.ycd) bY
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption
  · intro i j; fin_cases i <;> fin_cases j <;> assumption
  · intro i j
    fin_cases i <;> fin_cases j <;> refine (K.inner _ _).trans ?_
    · change _ + ⟪x a, n⟫_ℝ * _ + _ * ⟪x b, n'⟫_ℝ = _; rw [an, bn, zero_mul, mul_zero, add_zero, add_zero]
    · change _ + ⟪x a, n⟫_ℝ * _ + _ * ⟪x b', n'⟫_ℝ = _; rw [an, b'n, zero_mul, mul_zero, add_zero, add_zero]
    · change _ + ⟪x a', n⟫_ℝ * _ + _ * ⟪x b, n'⟫_ℝ = _; rw [a'n, bn, zero_mul, mul_zero, add_zero, add_zero]
    · change _ + ⟪x a', n⟫_ℝ * _ + _ * ⟪x b', n'⟫_ℝ = _; rw [a'n, b'n, zero_mul, mul_zero, add_zero, add_zero]
  · exact fun w hw k => H ⟨w, hw, k⟩
  · exact fun w hw k => H' ⟨w, hw, k⟩
  · intro w hw i k
    fin_cases i
    · exact H ⟨w, hw, k.1, nor hn ay an yn a'n k.1 k.2⟩
    · exact H ⟨w, hw, nor hn a'y a'n yn an k.1 k.2, k.1⟩
  · intro w hw i k
    fin_cases i
    · exact H' ⟨w, hw, k.1, nor hn' bY bn yn' b'n k.1 k.2⟩
    · exact H' ⟨w, hw, nor hn' b'y b'n yn' bn k.1 k.2, k.1⟩
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption
  · exact my

/-- The theorem for the two multisets of terms, the larger one positive. -/
theorem core (lo : ∀ v ∈ used T, 2 ≤ mult T v) (n31 : (used T).card ≤ 31) (P N : Multiset V) (hP : ∀ u ∈ P, 3 ≤ mult T u ∧ u ∉ N) (hN : ∀ u ∈ N, 3 ≤ mult T u) (a : ℤ)
    (tr : (P.card : ℤ) - N.card = 3 * a) (le : N.card ≤ P.card) (five : P.card + N.card ≤ 5)
    (id : ∀ w w' : E, (P.map (pr x w w')).sum - (N.map (pr x w w')).sum = a * ⟪w, w'⟫_ℝ) : SignedSum x T fun w => (P.count w : ℤ) - N.count w := by
  have usd : ∀ {v}, 3 ≤ mult T v → v ∈ used T := fun k => mult_pos.2 (by omega)
  have self : ∀ v, pr x (x v) (x v) v = 1 := fun v => by simp only [pr, self_one (h.one v), one_mul]
  have prsq : ∀ v u, pr x (x v) (x v) u = ⟪x v, x u⟫_ℝ ^ 2 := fun v u => by simp only [pr, real_inner_comm (x v) (x u), pow_two]
  have cases : (P.card = 0 ∧ N.card = 0) ∨ (P.card = 1 ∧ N.card = 1) ∨ (P.card = 2 ∧ N.card = 2) ∨ (P.card = 3 ∧ N.card = 0 ∧ a = 1) ∨ (P.card = 4 ∧ N.card = 1 ∧ a = 1) := by omega
  rcases cases with ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d, a1⟩ | ⟨c, d, a1⟩
  · rw [Multiset.card_eq_zero] at c d; subst c d
    exact ⟨[], by simp, by simp, fun w => by simp⟩
  · obtain ⟨p, rfl⟩ := Multiset.card_eq_one.1 c; obtain ⟨q, rfl⟩ := Multiset.card_eq_one.1 d
    have a0 : a = 0 := by omega
    have e := id (x p) (x p)
    simp only [Multiset.map_singleton, Multiset.sum_singleton, a0, Int.cast_zero, zero_mul, self, prsq p q] at e
    exact absurd (by linarith) (sq_ne h fun k => (hP p (by simp)).2 (by simp [k]))
  · obtain ⟨p, p', rfl⟩ := Multiset.card_eq_two.1 c; obtain ⟨q, q', rfl⟩ := Multiset.card_eq_two.1 d
    have a0 : a = 0 := by omega
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, a0, Int.cast_zero, zero_mul] at id
    have k1 := hP p (by simp); have k2 := hP p' (by simp); have k3 := hN q (by simp); have k4 := hN q' (by simp)
    have pq : p ≠ q := fun k => k1.2 (by simp [k]); have pq' : p ≠ q' := fun k => k1.2 (by simp [k])
    have p'q : p' ≠ q := fun k => k2.2 (by simp [k]); have p'q' : p' ≠ q' := fun k => k2.2 (by simp [k])
    obtain ⟨o, n, hn, n1, n2, n3, n4⟩ := right_of_four (h.one p) (h.one p') (h.one q) (h.one q') (sq_ne h pq) (sq_ne h p'q) fun w w' => by have := id w w'; simp only [pr] at this; linarith
    obtain ⟨o', -⟩ := right_of_four (h.one q) (h.one q') (h.one p) (h.one p') (sq_ne h pq.symm) (sq_ne h pq'.symm) fun w w' => by have := id w w'; simp only [pr] at this; linarith
    obtain ⟨z, hz, k⟩ := exists_normal_ray h lo n31 (adj_of0 h o) (adj_of0 h o') pq pq' p'q p'q' (fun u hu => by
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> apply usd <;> tauto) (by omega) hn fun u hu => by
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    have z1 := k p (by simp); have z2 := k p' (by simp); have z3 := k q (by simp); have z4 := k q' (by simp)
    refine ⟨[(1, {p, p', z}), (-1, {q, q', z})], by simp, ?_, fun w => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨Or.inl trivial, base_of h (adj_of0 h o) z1 z2 (usd k1.1) (usd k2.1) hz⟩, Or.inr trivial, base_of h (adj_of0 h o') z3 z4 (usd k3) (usd k4) hz⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [ite_three (adj_of0 h o).1 z1.1 z2.1, ite_three (adj_of0 h o').1 z3.1 z4.1]
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
      push_cast; ring
  · obtain ⟨p, q, r, rfl⟩ := Multiset.card_eq_three.1 c
    rw [Multiset.card_eq_zero] at d; subst d
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, Multiset.map_zero, Multiset.sum_zero, a1, Int.cast_one, one_mul, sub_zero] at id
    have e1 := id (x p) (x p); have e2 := id (x q) (x q)
    rw [self, prsq, prsq, self_one (h.one p)] at e1
    rw [self, prsq, prsq, self_one (h.one q)] at e2
    have o1 : ⟪x p, x q⟫_ℝ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg ⟪x p, x q⟫_ℝ, sq_nonneg ⟪x p, x r⟫_ℝ])
    have o2 : ⟪x p, x r⟫_ℝ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg ⟪x p, x q⟫_ℝ, sq_nonneg ⟪x p, x r⟫_ℝ])
    have o3 : ⟪x q, x r⟫_ℝ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg ⟪x q, x p⟫_ℝ, sq_nonneg ⟪x q, x r⟫_ℝ])
    have a1 := adj_of0 h o1; have a2 := adj_of0 h o2; have a3 := adj_of0 h o3
    refine ⟨[(1, {p, q, r})], by simp, ?_, fun w => ?_⟩
    · simp only [List.mem_singleton, forall_eq]
      exact ⟨Or.inl trivial, base_of h a1 a2 a3 (usd (hP p (by simp)).1) (usd (hP q (by simp)).1) (usd (hP r (by simp)).1)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [ite_three a1.1 a2.1 a3.1]
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, Multiset.count_zero]
      push_cast; ring
  · obtain ⟨p, q, r, s, rfl⟩ := card_eq_four c; obtain ⟨y, rfl⟩ := Multiset.card_eq_one.1 d
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, a1, Int.cast_one, one_mul] at id
    have k1 := hP p (by simp); have k2 := hP q (by simp); have k3 := hP r (by simp); have k4 := hP s (by simp); have ky := hN y (by simp)
    have y1 : p ≠ y := fun k => k1.2 (by simp [k]); have y2 : q ≠ y := fun k => k2.2 (by simp [k])
    have y3 : r ≠ y := fun k => k3.2 (by simp [k]); have y4 : s ≠ y := fun k => k4.2 (by simp [k])
    have id' : ∀ w w', pr x w w' p + pr x w w' q + pr x w w' r + pr x w w' s = ⟪w, w'⟫_ℝ + pr x w w' y := fun w w' => by have := id w w'; linarith
    -- a repeated term has value at least two
    have rep : ∀ u, u ≠ y → pr x (x u) (x u) p + pr x (x u) (x u) q + pr x (x u) (x u) r + pr x (x u) (x u) s < 2 := fun u uy => by
      rw [id', self_one (h.one u), prsq]
      obtain ⟨n, hn, k⟩ := exists_normal (x u) 0
      obtain ⟨f, G⟩ := exists_frame (h.one u) hn (by rw [real_inner_comm]; exact k.1)
      have := frame_sq G (x y) (h.one y)
      rw [real_inner_comm] at this
      have := lt_of_le_of_ne (by nlinarith [sq_nonneg ⟪x y, n⟫_ℝ, sq_nonneg ⟪x y, f⟫_ℝ] : ⟪x u, x y⟫_ℝ ^ 2 ≤ 1) (sq_ne h uy)
      linarith
    have nn : ∀ u v, 0 ≤ pr x (x u) (x u) v := fun u v => by rw [prsq]; exact sq_nonneg _
    have pq : p ≠ q := fun e => by have := rep p y1; have := self p; have := nn p r; have := nn p s; rw [← e] at *; linarith
    have pR : p ≠ r := fun e => by have := rep p y1; have := self p; have := nn p q; have := nn p s; rw [← e] at *; linarith
    have ps : p ≠ s := fun e => by have := rep p y1; have := self p; have := nn p q; have := nn p r; rw [← e] at *; linarith
    have qr : q ≠ r := fun e => by have := rep q y2; have := self q; have := nn q p; have := nn q s; rw [← e] at *; linarith
    have qs : q ≠ s := fun e => by have := rep q y2; have := self q; have := nn q p; have := nn q r; rw [← e] at *; linarith
    have rs : r ≠ s := fun e => by have := rep r y3; have := self r; have := nn r p; have := nn r q; rw [← e] at *; linarith
    -- the result for one splitting
    have fin : ∀ {a a' b b' : V}, Split (x a) (x a') (x b) (x b') (x y) → (∀ w w', pr x w w' a + pr x w w' a' + pr x w w' b + pr x w w' b' = ⟪w, w'⟫_ℝ + pr x w w' y) →
        a ≠ y → a' ≠ y → b ≠ y → b' ≠ y → a ≠ b → a ≠ b' → a' ≠ b → a' ≠ b' → 3 ≤ mult T a → 3 ≤ mult T a' → 3 ≤ mult T b → 3 ≤ mult T b' →
        (∀ w, (({p, q, r, s} : Multiset V).count w : ℤ) = (if w = a then 1 else 0) + (if w = a' then 1 else 0) + (if w = b then 1 else 0) + (if w = b' then 1 else 0)) →
        SignedSum x T fun w => (({p, q, r, s} : Multiset V).count w : ℤ) - ({y} : Multiset V).count w := by
      intro a a' b b' sp id ay a'y bY b'y ab ab' a'b a'b' ma ma' mb mb' cnt
      obtain ⟨z, hz, z', hz', e1, e2, e3, e4, e5, e6, e7⟩ := both_normals h lo n31 sp id ay a'y bY b'y ab ab' a'b a'b' ma ma' mb mb' ky
      have A := adj_of0 h sp.ab; have B := adj_of0 h sp.cd
      refine ⟨[(1, {a, a', z}), (1, {b, b', z'}), (-1, {y, z, z'})], by simp, ?_, fun w => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨⟨Or.inl trivial, base_of h A e1 e2 (usd ma) (usd ma') hz⟩, ⟨Or.inl trivial, base_of h B e3 e4 (usd mb) (usd mb') hz'⟩, Or.inr trivial, base_of h e5 e6 e7 (usd ky) hz hz'⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        rw [ite_three A.1 e1.1 e2.1, ite_three B.1 e3.1 e4.1, ite_three e5.1 e6.1 e7.1, cnt, Multiset.count_singleton]
        push_cast; ring
    have cnt : ∀ w, (({p, q, r, s} : Multiset V).count w : ℤ) = (if w = p then 1 else 0) + (if w = q then 1 else 0) + (if w = r then 1 else 0) + (if w = s then 1 else 0) := fun w => by
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; push_cast; ring
    rcases split_of_five ![x p, x q, x r, x s] (y := x y) (fun i => by fin_cases i <;> exact h.one _) (h.one y)
      (fun i => by fin_cases i <;> [exact sq_ne h y1; exact sq_ne h y2; exact sq_ne h y3; exact sq_ne h y4]) (fun w w' => by rw [Fin.sum_univ_four]; exact id' w w') with sp | sp | sp
    · exact fin sp id' y1 y2 y3 y4 pR ps qr qs k1.1 k2.1 k3.1 k4.1 cnt
    · exact fin sp (fun w w' => by rw [← id' w w']; ring) y1 y3 y2 y4 pq ps qr.symm rs k1.1 k3.1 k2.1 k4.1 fun w => by rw [cnt]; ring
    · exact fin sp (fun w w' => by rw [← id' w w']; ring) y1 y4 y2 y3 pq pR qs.symm rs.symm k1.1 k4.1 k2.1 k3.1 fun w => by rw [cnt]; ring

/-- The trace: the sum of the coefficients is `3 a`. -/
theorem trace_unit (S : Finset V) (f : V → ℝ) {a : ℝ} (id : ∀ w w' : E, ∑ u ∈ S, f u * pr x w w' u = a * ⟪w, w'⟫_ℝ) : ∑ u ∈ S, f u = 3 * a := by
  obtain ⟨p, hp, -⟩ := exists_normal 0 0
  obtain ⟨q, hq, pq, -⟩ := exists_normal p 0
  obtain ⟨r, F⟩ := exists_frame hp hq (by rw [real_inner_comm]; exact pq)
  have e : ∑ u ∈ S, f u = ∑ u ∈ S, f u * pr x p p u + ∑ u ∈ S, f u * pr x q q u + ∑ u ∈ S, f u * pr x r r u := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    have := frame_sq F (x u) (h.one u)
    simp only [pr]
    rw [real_inner_comm (x u) p, real_inner_comm (x u) q, real_inner_comm (x u) r, ← mul_add, ← mul_add]
    nth_rw 1 [← mul_one (f u)]
    rw [← this]; ring
  rw [e, id, id, id, self_one F.1, self_one F.2.1, self_one F.2.2.1]; ring

/-- **057zzaw, the theorem**, for unit vectors. -/
theorem sparse_unit (lo : ∀ v ∈ used T, 2 ≤ mult T v) (n31 : (used T).card ≤ 31) (v : V → ℤ) (supp : ∀ w, v w ≠ 0 → 3 ≤ mult T w) (a : ℤ)
    (id : ∀ w w' : E, ∑ u ∈ used T, (v u : ℝ) * pr x w w' u = a * ⟪w, w'⟫_ℝ) (small : ∑ u ∈ used T, |v u| ≤ 5) : SignedSum x T v := by
  let P : Multiset V := ∑ u ∈ used T, (v u).toNat • ({u} : Multiset V)
  let N : Multiset V := ∑ u ∈ used T, (-v u).toNat • ({u} : Multiset V)
  have out : ∀ w, w ∉ used T → v w = 0 := fun w hw => by
    by_contra k; exact hw (mult_pos.2 (by have := supp w k; omega))
  have cnt : ∀ (k : V → ℕ) (w : V), (∑ u ∈ used T, k u • ({u} : Multiset V)).count w = if w ∈ used T then k w else 0 := fun k w => by
    rw [Multiset.count_sum']
    simp only [Multiset.count_nsmul, Multiset.count_singleton, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq]
  have cP : ∀ w, P.count w = (v w).toNat := fun w => by
    rw [cnt]; split_ifs with k
    · rfl
    · rw [out w k]; rfl
  have cN : ∀ w, N.count w = (-v w).toNat := fun w => by
    rw [cnt]; split_ifs with k
    · rfl
    · rw [out w k]; rfl
  have ms : ∀ (k : V → ℕ) (g : V → ℝ), ((∑ u ∈ used T, k u • ({u} : Multiset V)).map g).sum = ∑ u ∈ used T, (k u : ℝ) * g u := fun k g => by
    rw [← Multiset.coe_mapAddMonoidHom, map_sum, ← Multiset.coe_sumAddMonoidHom, map_sum]
    refine sum_congr rfl fun u _ => ?_
    simp [Multiset.map_nsmul, Multiset.sum_nsmul]
  have cd : ∀ k : V → ℕ, (∑ u ∈ used T, k u • ({u} : Multiset V)).card = ∑ u ∈ used T, k u := fun k => by
    rw [Multiset.card_sum]; exact sum_congr rfl fun u _ => by simp
  have hc : ∀ w, v w = (P.count w : ℤ) - N.count w := fun w => by rw [cP, cN]; omega
  have tr : ((P.card : ℤ) - N.card) = 3 * a := by
    have e := trace_unit h (used T) (fun u => (v u : ℝ)) id
    have e' : ∑ u ∈ used T, v u = 3 * a := by exact_mod_cast e
    rw [cd, cd, ← e', Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun u _ => by omega
  have tot : ((P.card : ℤ) + N.card) ≤ 5 := by
    refine le_trans (le_of_eq ?_) small
    rw [cd, cd, Nat.cast_sum, Nat.cast_sum, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => by rcases abs_cases (v u) with k | k <;> omega
  have id' : ∀ w w' : E, (P.map (pr x w w')).sum - (N.map (pr x w w')).sum = a * ⟪w, w'⟫_ℝ := fun w w' => by
    rw [← id w w', ms, ms, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    have : (v u : ℝ) = ((v u).toNat : ℝ) - ((-v u).toNat : ℝ) := by
      have : v u = ((v u).toNat : ℤ) - ((-v u).toNat : ℤ) := by omega
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) this
    rw [this]; ring
  have mP : ∀ u ∈ P, 0 < v u := fun u hu => by have := Multiset.count_pos.2 hu; rw [cP] at this; omega
  have mN : ∀ u ∈ N, v u < 0 := fun u hu => by have := Multiset.count_pos.2 hu; rw [cN] at this; omega
  have hP : ∀ u ∈ P, 3 ≤ mult T u ∧ u ∉ N := fun u hu => ⟨supp u (mP u hu).ne', fun k => by have := mP u hu; have := mN u k; omega⟩
  have hN : ∀ u ∈ N, 3 ≤ mult T u ∧ u ∉ P := fun u hu => ⟨supp u (mN u hu).ne, fun k => by have := mP u k; have := mN u hu; omega⟩
  rcases le_total N.card P.card with l | l
  · have := core h lo n31 P N hP (fun u hu => (hN u hu).1) a tr l (by omega) id'
    exact (funext hc : v = _) ▸ this
  · have := (core h lo n31 N P hN (fun u hu => (hP u hu).1) (-a) (by omega) l (by omega) fun w w' => by have := id' w w'; push_cast; linarith).neg
    have e : v = fun w => -((N.count w : ℤ) - P.count w) := funext fun w => by rw [hc w]; ring
    exact e ▸ this

end
end ModularRank
