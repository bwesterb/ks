import UnreachedComponent.Geometry
import UnreachedComponent.Data.C40
import UnreachedComponent.Data.C41
import UnreachedComponent.Data.C51
import UnreachedComponent.Data.C63

/-! # The listed graphs with ten to twelve vertices are impossible in space -/

open scoped InnerProductSpace
open TriangleRules OneFailure
open SevenPairs (reached)

namespace UnreachedComponent

open Hand

variable {V : Type}

/-- The codes of the edges of `p` in base 32, both orders. -/
def codes (p : List ℕ) : List ℕ := p.map (fun e => 32 * (e / 16) + e % 16) ++ p.map (fun e => 32 * (e % 16) + e / 16)
/-- The edges between a vertex with a partner and the blocker of its pair, for the pairs `l` (each given by its smaller member). -/
def ncodes (c : Cfg) (l : List ℕ) : List ℕ :=
  l.flatMap fun i => [32 * i + (c.m + i), 32 * (c.m + i) + i, 32 * c.pt i + (c.m + i), 32 * (c.m + i) + c.pt i]

/-- Certificates of the sign test, found by num/signcert.py.  `certA`, `certB`: right angles in `O` only. -/
theorem certA : Signs.refutes 32 (codes [1, 2, 18, 3, 37, 69, 38, 71, 103, 56, 88, 25, 121, 137, 106, 138, 11, 75, 171]) [(0, 2, 11, 6), (7, 9, 6, 1), (0, 11, 2, 10), (4, 11, 7, 10), (5, 8, 2, 10), (8, 9, 10, 7), (4, 7, 5, 6), (2, 5, 6, 4), (6, 7, 2, 9), (5, 8, 2, 9), (4, 7, 11, 6), (2, 6, 5, 7), (4, 5, 7, 2), (1, 9, 2, 7), (0, 1, 2, 2), (10, 11, 6, 4), (0, 2, 1, 6), (10, 11, 6, 0), (1, 2, 0, 6), (1, 2, 9, 6), (8, 10, 5, 6), (8, 9, 5, 7), (8, 10, 9, 6)] = true := by decide +kernel
theorem certB : Signs.refutes 32 (codes [1, 2, 18, 3, 37, 69, 38, 55, 71, 103, 88, 25, 121, 137, 106, 138, 11, 75, 171]) [(8, 10, 9, 6), (7, 9, 6, 8), (1, 9, 2, 7), (7, 9, 6, 1), (0, 2, 11, 6), (1, 2, 9, 6), (4, 7, 5, 6), (8, 10, 5, 6), (8, 9, 10, 7), (4, 7, 11, 6), (0, 11, 2, 10), (4, 11, 7, 10), (2, 5, 6, 8), (2, 5, 6, 4), (4, 5, 7, 2), (5, 8, 2, 10), (0, 1, 2, 2), (10, 11, 6, 4), (0, 2, 1, 6), (10, 11, 6, 0), (1, 2, 0, 6)] = true := by decide +kernel
/-- With the blockers of the pairs (labels 12 to 22) and their positive products. -/
theorem certD : Signs.refutes 12 (codes [1, 2, 18, 3, 20, 37, 71, 87, 103, 24, 104, 57, 89, 137, 42, 106, 59, 75, 171] ++ ncodes C63.cfg [0, 1, 2, 6, 8, 10]) [(5, 7, 9, 6), (0, 3, 1, 9), (1, 13, 8, 4), (3, 11, 12, 22), (10, 11, 2, 4), (5, 9, 7, 8), (0, 12, 2, 3), (11, 22, 3, 10), (10, 22, 6, 11), (1, 2, 13, 14), (2, 14, 0, 5), (0, 2, 3, 10), (4, 7, 11, 6), (8, 20, 6, 9), (5, 9, 14, 8), (1, 13, 2, 4), (3, 12, 11, 0), (0, 1, 3, 2), (1, 2, 8, 14), (6, 8, 18, 20), (4, 11, 7, 10), (1, 2, 8, 5), (6, 18, 10, 7), (6, 18, 8, 7), (8, 20, 1, 9), (2, 10, 0, 11), (1, 2, 0, 5), (1, 8, 13, 20), (6, 7, 8, 5), (6, 10, 18, 22), (6, 7, 8, 4), (0, 3, 2, 9), (0, 2, 12, 14), (5, 14, 9, 2)] = true := by decide +kernel

/-! ### Consequences of a picture -/

section
variable {c : Cfg} {p : List ℕ} {s : Fin 3 → ℕ} {X N : ℕ → Fin 3 → ℝ} (P : Pic c p s X N)
include P

theorem Pic.e {i j : ℕ} (h : i < c.m ∧ j < c.m ∧ (16 * i + j ∈ p ∨ 16 * j + i ∈ p)) : dt (X i) (X j) = 0 := P.edge i h.1 j h.2.1 h.2.2

/-- The coordinate at the axis `i` of a vector at a right angle to this axis is 0. -/
theorem Pic.zero (hs : ∀ i, s i < c.m) {i : Fin 3} {v : Fin 3 → ℝ} (h : dt v (X (s i)) = 0) : v i = 0 := by
  have n := P.nz (s i) (hs i)
  have f := P.frame i
  have : X (s i) i ≠ 0 := fun e => n (funext fun j => by
    by_cases hij : i = j
    · subst hij; exact e
    · exact f j hij)
  unfold dt at h
  refine (mul_eq_zero.1 (show v i * X (s i) i = 0 from ?_)).resolve_right this
  fin_cases i
  · have := f 1 (by decide); have := f 2 (by decide); simp_all
  · have := f 0 (by decide); have := f 2 (by decide); simp_all
  · have := f 0 (by decide); have := f 1 (by decide); simp_all

/-- A vector that is not on the axis `i` and has the coordinate `j` equal to 0 has the third coordinate not 0. -/
theorem Pic.third (hs : ∀ i, s i < c.m) {i j k : Fin 3} (hij : i ≠ j ∧ i ≠ k ∧ j ≠ k) {a : ℕ} (ha : a < c.m) (n : a ≠ s i) (h : X a j = 0) : X a k ≠ 0 := fun e => by
  have f1 := P.frame i j hij.1; have f2 := P.frame i k hij.2.1
  refine P.np a ha (s i) (hs i) n ?_
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [crs] <;> (apply ext3 <;> simp)

end

section
variable {S : Set V} {F : Fin 3 → V} {x : V → E} (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) (o : Obstacle x S F)
include hx h o

/-- **Twelve vertices, five pairs**: impossible without any condition on `S`. -/
theorem no51 : ¬Found C51.cfg (orthGraph x) (outside x S) (Set.range F) (mu x S) := by
  rintro ⟨φ, L, p, hp, he⟩
  have P := (pic hx h o L he (by decide) (by decide) (fun _ => 1) (fun _ _ => one_ne_zero) (fun i => i) (fun i => i.2) Fin.val_injective (fun _ => 1) fun _ => by norm_num).1
  simp only [C51.cfg, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact P.refute (n := 32) (L := codes [1, 2, 18, 3, 37, 69, 38, 71, 103, 56, 88, 25, 121, 137, 106, 138, 11, 75, 171]) (by decide +kernel) certA (Or.inl le_rfl) (by decide +kernel)
  · exact P.refute (n := 32) (L := codes [1, 2, 18, 3, 37, 69, 38, 55, 71, 103, 88, 25, 121, 137, 106, 138, 11, 75, 171]) (by decide +kernel) certB (Or.inl le_rfl) (by decide +kernel)

variable (hpos : IslandField.Positive x S)
include hpos

theorem orient : ∃ δ : V → ℝ, (∀ v ∈ S, δ v ≠ 0) ∧ ∀ v ∈ S, ∀ w ∈ S, 0 < ⟪δ v • x v, δ w • x w⟫_ℝ := by
  obtain ⟨δ, hd⟩ := hpos
  exact ⟨δ, fun v hv e => by have := hd v hv v hv; rw [e] at this; simp at this, hd⟩

/-- A picture in which all blockers have positive products, and the coordinate `i` of the blocker of `a i` is not negative. -/
theorem picture {c : Cfg} {φ : ℕ → V} (L : Lab c (outside x S) (Set.range F) (mu x S) φ) {p : List ℕ}
    (hp : ∀ e ∈ p, e / 16 < c.m ∧ e % 16 < c.m ∧ (orthGraph x).Adj (φ (e / 16)) (φ (e % 16))) (h3 : 2 < c.m) (h16 : c.m < 17) (s : Fin 3 → ℕ) (hs : ∀ i, s i < 3)
    (si : Function.Injective s) (a : Fin 3 → ℕ) : ∃ X N, Pic c p s X N ∧ (∀ i < c.m, ∀ j < c.m, 0 < dt (N i) (N j)) ∧ ∀ i, 0 ≤ N (a i) i := by
  obtain ⟨δ, d0, dp⟩ := orient hx h o hpos
  let r : Fin 3 → ℝ := fun i => ⟪δ (blk x S (φ (a i))) • x (blk x S (φ (a i))), x (φ (s i))⟫_ℝ / ‖x (φ (s i))‖
  obtain ⟨P, hN⟩ := pic hx h o L hp h3 h16 δ d0 s hs si (fun i => if r i < 0 then -1 else 1) fun i => by split <;> norm_num
  refine ⟨_, _, P, fun i hi j hj => ?_, fun i => ?_⟩
  · rw [hN]; exact dp _ (blk_spec o (L.mem i hi)).1 _ (blk_spec o (L.mem j hj)).1
  · change 0 ≤ (if r i < 0 then -1 else 1) * r i
    split <;> linarith

/-- **Twelve vertices, six pairs.** -/
theorem no63 : ¬Found C63.cfg (orthGraph x) (outside x S) (Set.range F) (mu x S) := by
  rintro ⟨φ, L, p, hp, he⟩
  obtain ⟨X, N, P, pos, -⟩ := picture hx h o hpos L he (by decide) (by decide) ![0, 2, 1] (by decide) (by decide) fun _ => 0
  simp only [C63.cfg, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · have hs : ∀ i, (![0, 2, 1] : Fin 3 → ℕ) i < C63.cfg.m := by decide
    have m1 : N 4 = N 1 := P.mate 1 (by decide)
    have m2 : N 5 = N 2 := P.mate 2 (by decide)
    have m3 : N 11 = N 10 := P.mate 10 (by decide)
    exact twelve (b := X 11) (d := X 4) (e := X 5) (k := X 10) (G := N 0) (Bj := N 2) (Bl := N 1) (K := N 10)
      (P.nz _ (by decide)) (P.nz _ (by decide)) (P.nz _ (by decide)) (P.nz _ (by decide))
      (P.zero hs (i := 0) (P.e (j := 0) (by decide))) (P.zero hs (i := 1) (P.e (j := 2) (by decide))) (P.zero hs (i := 2) (P.e (j := 1) (by decide)))
      (P.zero hs (i := 0) ((Signs.dt_comm _ _).trans (P.bl 0 (by decide)))) (P.zero hs (i := 1) ((Signs.dt_comm _ _).trans (P.bl 2 (by decide))))
      (P.zero hs (i := 2) ((Signs.dt_comm _ _).trans (P.bl 1 (by decide))))
      (P.e (by decide)) (P.e (by decide)) (P.e (by decide)) (m2 ▸ P.bl 5 (by decide)) (m1 ▸ P.bl 4 (by decide)) (m3 ▸ P.bl 11 (by decide)) (P.bl 10 (by decide))
      (pos _ (by decide) _ (by decide)) (pos _ (by decide) _ (by decide)) (pos _ (by decide) _ (by decide)) (pos _ (by decide) _ (by decide)) (pos _ (by decide) _ (by decide))
  · exact P.refute (by decide +kernel) certD (Or.inr ⟨by decide, pos⟩) (by decide +kernel)

/-- **Eleven vertices.** -/
theorem no40 : ¬Found C40.cfg (orthGraph x) (outside x S) (Set.range F) (mu x S) := by
  rintro ⟨φ, L, p, hp, he⟩
  obtain ⟨X, N, P, pos, -⟩ := picture hx h o hpos L he (by decide) (by decide) ![1, 2, 0] (by decide) (by decide) fun _ => 0
  have hs : ∀ i, (![1, 2, 0] : Fin 3 → ℕ) i < C40.cfg.m := by decide
  have m1 : N 4 = N 3 := P.mate 3 (by decide)
  have m2 : N 6 = N 5 := P.mate 5 (by decide)
  have m3 : N 8 = N 7 := P.mate 7 (by decide)
  have m4 : N 10 = N 9 := P.mate 9 (by decide)
  have bl : ∀ i < 11, dt (N i) (X i) = 0 := fun i hi => (Signs.dt_comm _ _).trans (P.bl i hi)
  have nz : ∀ i < 11, X i ≠ 0 := P.nz
  have np : ∀ i < 11, ∀ j < 11, i ≠ j → crs (X i) (X j) ≠ 0 := P.np
  have ps : ∀ i < 11, ∀ j < 11, 0 < dt (N i) (N j) := pos
  simp only [C40.cfg, List.mem_cons, List.not_mem_nil, or_false] at hp
  have key : [1, 2, 18, 36, 52, 21, 54, 86, 71, 8, 104, 120, 89, 121, 58, 154] ⊆ p := by rcases hp with rfl | rfl <;> decide
  have ed : ∀ i j, (i < 11 ∧ j < 11 ∧ (16 * i + j ∈ [1, 2, 18, 36, 52, 21, 54, 86, 71, 8, 104, 120, 89, 121, 58, 154] ∨
      16 * j + i ∈ [1, 2, 18, 36, 52, 21, 54, 86, 71, 8, 104, 120, 89, 121, 58, 154])) → dt (X i) (X j) = 0 := fun i j h =>
    P.e ⟨h.1, h.2.1, h.2.2.imp (fun k => key k) fun k => key k⟩
  have ah : X 8 2 = 0 := P.zero hs (i := 2) (ed 8 0 (by decide))
  have dg : X 4 1 = 0 := P.zero hs (i := 1) (ed 4 2 (by decide))
  have ck : X 5 0 = 0 := P.zero hs (i := 0) (ed 5 1 (by decide))
  exact eleven (A := X 8) (D := X 4) (K := X 5) (I := X 7) (E := X 6) (J := X 3) (B := X 9) (P := X 10) (V₀ := N 9) (V₁ := N 7) (V₂ := N 3) (V₃ := N 5)
    (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) ah dg ck
    (P.third hs (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide) ah) (P.third hs (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide) dg)
    (P.third hs (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) ck)
    (np _ (by decide) _ (by decide) (by decide)) (np _ (by decide) _ (by decide) (by decide)) (np _ (by decide) _ (by decide) (by decide))
    (np _ (by decide) _ (by decide) (by decide)) (np _ (by decide) _ (by decide) (by decide)) (np _ (by decide) _ (by decide) (by decide))
    (np _ (by decide) _ (by decide) (by decide)) (np _ (by decide) _ (by decide) (by decide)) (np _ (by decide) _ (by decide) (by decide))
    (ed _ _ (by decide)) (ed _ _ (by decide)) (ed _ _ (by decide)) (ed _ _ (by decide)) (ed _ _ (by decide)) (ed _ _ (by decide)) (ed _ _ (by decide)) (ed _ _ (by decide))
    (ed _ _ (by decide)) (ed _ _ (by decide))
    ⟨bl 9 (by decide), m4 ▸ bl 10 (by decide)⟩ ⟨m3 ▸ bl 8 (by decide), bl 7 (by decide)⟩ ⟨m1 ▸ bl 4 (by decide), bl 3 (by decide)⟩ ⟨m2 ▸ bl 6 (by decide), bl 5 (by decide)⟩
    (ps _ (by decide) _ (by decide)) (ps _ (by decide) _ (by decide)) (ps _ (by decide) _ (by decide)) (ps _ (by decide) _ (by decide)) (ps _ (by decide) _ (by decide))

/-- **Ten vertices.** -/
theorem no41 : ¬Found C41.cfg (orthGraph x) (outside x S) (Set.range F) (mu x S) := by
  rintro ⟨φ, L, p, hp, he⟩
  obtain ⟨X, N, P, pos, sgn⟩ := picture hx h o hpos L he (by decide) (by decide) ![2, 1, 0] (by decide) (by decide) ![1, 0, 2]
  have hs : ∀ i, (![2, 1, 0] : Fin 3 → ℕ) i < C41.cfg.m := by decide
  have m0 : N 3 = N 0 := P.mate 0 (by decide)
  have m1 : N 5 = N 4 := P.mate 4 (by decide)
  have m2 : N 7 = N 6 := P.mate 6 (by decide)
  have m3 : N 9 = N 8 := P.mate 8 (by decide)
  have bl : ∀ i < 10, dt (N i) (X i) = 0 := fun i hi => (Signs.dt_comm _ _).trans (P.bl i hi)
  have nz : ∀ i < 10, X i ≠ 0 := P.nz
  have np : ∀ i < 10, ∀ j < 10, i ≠ j → crs (X i) (X j) ≠ 0 := P.np
  have ps : ∀ i < 10, ∀ j < 10, 0 < dt (N i) (N j) := pos
  simp only [C41.cfg, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  have ag : X 6 1 = 0 := P.zero hs (i := 1) (P.e (i := 6) (j := 1) (by decide))
  have ci : X 5 0 = 0 := P.zero hs (i := 0) (P.e (i := 5) (j := 2) (by decide))
  have fj : X 3 2 = 0 := P.zero hs (i := 2) (P.e (i := 3) (j := 0) (by decide))
  have dj : X 9 2 = 0 := P.zero hs (i := 2) (P.e (i := 9) (j := 0) (by decide))
  -- the blockers of the axes
  have z1 : N 2 0 = 0 := P.zero hs (i := 0) (bl 2 (by decide))
  have z2 : N 1 1 = 0 := P.zero hs (i := 1) (bl 1 (by decide))
  have z3 : N 0 2 = 0 := P.zero hs (i := 2) (bl 0 (by decide))
  have s0 : 0 ≤ N 1 0 := sgn 0
  have s1 : 0 ≤ N 0 1 := sgn 1
  have s2 : 0 ≤ N 2 2 := sgn 2
  have q12 := ps 2 (by decide) 1 (by decide)
  have q13 := ps 2 (by decide) 0 (by decide)
  have q23 := ps 1 (by decide) 0 (by decide)
  simp only [dt, z1, z2, z3, zero_mul, mul_zero, zero_add, add_zero] at q12 q13 q23
  have t0 := pos_of_mul_pos_right q23 s0
  have t0' := pos_of_mul_pos_left q23 t0.le
  have t1 := pos_of_mul_pos_left q13 s1
  have t1' := pos_of_mul_pos_right q13 t1.le
  have t2 := pos_of_mul_pos_right q12 s2
  have t2' := pos_of_mul_pos_left q12 t2.le
  have nj : crs (X 8) ![0, 0, 1] ≠ 0 := fun e => np 8 (by decide) 0 (by decide) (by decide) (by
    have f1 : X 0 0 = 0 := P.frame 2 0 (by decide)
    have f2 : X 0 1 = 0 := P.frame 2 1 (by decide)
    have e0 := congrFun e 0; have e1 := congrFun e 1
    simp [crs] at e0 e1
    apply ext3 <;> simp [crs, f1, f2, e0, e1])
  exact ten (a := X 6) (b := X 4) (d := X 9) (e := X 7) (f := X 3) (h := X 8) (i := X 5) (P₁ := N 2) (P₂ := N 1) (P₃ := N 0) (G := N 6) (C := N 4) (J := N 8)
    (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) ag ci fj
    (P.third hs (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) ag) (P.third hs (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) ci)
    (P.third hs (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide) fj)
    (np _ (by decide) _ (by decide) (by decide)) (np _ (by decide) _ (by decide) (by decide)) (np _ (by decide) _ (by decide) (by decide))
    (np _ (by decide) _ (by decide) (by decide)) (np _ (by decide) _ (by decide) (by decide)) nj (np _ (by decide) _ (by decide) (by decide))
    (P.e (by decide)) (P.e (by decide)) (P.e (by decide)) (P.e (by decide)) (P.e (by decide)) (P.e (by decide)) (P.e (by decide)) dj
    ⟨z1, t1, t2'⟩ ⟨z2, t0', t2⟩ ⟨z3, t0, t1'⟩ (m0 ▸ bl 3 (by decide))
    ⟨bl 6 (by decide), m2 ▸ bl 7 (by decide)⟩ ⟨bl 4 (by decide), m1 ▸ bl 5 (by decide)⟩ ⟨bl 8 (by decide), m3 ▸ bl 9 (by decide)⟩
    (ps _ (by decide) _ (by decide)) (ps _ (by decide) _ (by decide)) (ps _ (by decide) _ (by decide)) (ps _ (by decide) _ (by decide)) (ps _ (by decide) _ (by decide))
    (ps _ (by decide) _ (by decide)) (ps _ (by decide) _ (by decide)) (ps _ (by decide) _ (by decide))

end

end UnreachedComponent
