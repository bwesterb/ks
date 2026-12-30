import RigidCorner.Table

/-! # The configurations exist: right angles of the fifteen rays `ray h g t s` -/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace RigidCorner

set_option linter.unusedSimpArgs false

/-- The fifteen rays as one system. -/
noncomputable def sys (h g t s : ℝ) : Fin 3 × Fin 5 → E := fun p => ray h g t s p.1 p.2

/-- The right angles: in the bases, the three and three of the assumptions, and `S`. -/
def adj (S : List (Fin 5 × Fin 5)) (p q : Fin 3 × Fin 5) : Bool :=
  let inn := decide (p.2 ≠ q.2 ∧ (p.2 = 0 ∨ q.2 = 0 ∨ q.2 = mate p.2))
  match p.1, q.1 with
  | 0, 0 => inn
  | 1, 1 => inn
  | 2, 2 => inn
  | 0, 1 => decide ((p.2, q.2) ∈ ([(1, 0), (3, 1), (4, 3)] : List _))
  | 1, 0 => decide ((q.2, p.2) ∈ ([(1, 0), (3, 1), (4, 3)] : List _))
  | 0, 2 => decide ((p.2, q.2) ∈ ([(3, 0), (1, 1), (2, 3)] : List _))
  | 2, 0 => decide ((q.2, p.2) ∈ ([(3, 0), (1, 1), (2, 3)] : List _))
  | 1, 2 => decide ((p.2, q.2) ∈ S)
  | 2, 1 => decide ((q.2, p.2) ∈ S)

section
variable {h g t s : ℝ} (h0 : 0 < h) (g0 : 0 < g) (one : h ^ 2 + g ^ 2 = 1) (t0 : 0 < t) (s0 : 0 < s)

def tXX (h g : ℝ) : Fin 5 → Fin 5 → ℝ :=
  ![![1, 0, 0, 0, 0], ![0, 1, 0, h, -g], ![0, 0, 1, g, h], ![0, h, g, 1, 0], ![0, -g, h, 0, 1]]
def tXY (h g t : ℝ) : Fin 5 → Fin 5 → ℝ :=
  ![![t, h, -(g * t), -g, -(h * t)], ![0, g * t, h * (1 + t ^ 2), h * t, -(g * (1 + t ^ 2))],
    ![1, -(h * t), g * t ^ 2, g * t, h * t ^ 2], ![g, 0, t ^ 2 + h ^ 2, t, -(g * h)],
    ![h, -t, -(g * h), 0, t ^ 2 + g ^ 2]]
def tXZ (h g s : ℝ) : Fin 5 → Fin 5 → ℝ :=
  ![![s, h, g * s, g, -(h * s)], ![-g, 0, h ^ 2 + s ^ 2, s, h * g], ![h, -s, g * h, 0, s ^ 2 + g ^ 2],
    ![0, -(g * s), h * (1 + s ^ 2), h * s, g * (1 + s ^ 2)], ![1, -(h * s), -(g * s ^ 2), -(g * s), h * s ^ 2]]
def tYY (h g t : ℝ) : Fin 5 → Fin 5 → ℝ :=
  ![![1 + t ^ 2, 0, 0, 0, 0],
    ![0, t ^ 2 + h ^ 2, 0, -(h * g), -(t * (t ^ 2 + 1))],
    ![0, 0, (1 + t ^ 2) * (t ^ 2 + h ^ 2), t * (t ^ 2 + 1), -(h * g * (1 + t ^ 2))],
    ![0, -(h * g), t * (t ^ 2 + 1), t ^ 2 + g ^ 2, 0],
    ![0, -(t * (t ^ 2 + 1)), -(h * g * (1 + t ^ 2)), 0, (1 + t ^ 2) * (t ^ 2 + g ^ 2)]]
def tZZ (h g s : ℝ) : Fin 5 → Fin 5 → ℝ :=
  ![![1 + s ^ 2, 0, 0, 0, 0],
    ![0, s ^ 2 + h ^ 2, 0, h * g, -(s * (s ^ 2 + 1))],
    ![0, 0, (1 + s ^ 2) * (s ^ 2 + h ^ 2), s * (s ^ 2 + 1), h * g * (1 + s ^ 2)],
    ![0, h * g, s * (s ^ 2 + 1), s ^ 2 + g ^ 2, 0],
    ![0, -(s * (s ^ 2 + 1)), h * g * (1 + s ^ 2), 0, (1 + s ^ 2) * (s ^ 2 + g ^ 2)]]

include one in
lemma g4 : g ^ 2 = 1 - h ^ 2 ∧ g ^ 3 = g * (1 - h ^ 2) ∧ g ^ 4 = (1 - h ^ 2) ^ 2 := by
  have G : g ^ 2 = 1 - h ^ 2 := by linarith
  exact ⟨G, by rw [← G]; ring, by rw [← G]; ring⟩

include one in
lemma eXX (i j) : ⟪ray h g t s 0 i, ray h g t s 0 j⟫_ℝ = tXX h g i j := by
  obtain ⟨G, G3, G4⟩ := g4 one
  rw [inner_coord]
  fin_cases i <;> fin_cases j <;> simp [ray, tXX] <;> ring_nf <;> (try simp only [G, G3, G4]) <;> (try ring)
include one in
lemma eXY (i j) : ⟪ray h g t s 0 i, ray h g t s 1 j⟫_ℝ = tXY h g t i j := by
  obtain ⟨G, G3, G4⟩ := g4 one
  rw [inner_coord]
  fin_cases i <;> fin_cases j <;> simp [ray, tXY] <;> ring_nf <;> (try simp only [G, G3, G4]) <;> (try ring)
include one in
lemma eXZ (i j) : ⟪ray h g t s 0 i, ray h g t s 2 j⟫_ℝ = tXZ h g s i j := by
  obtain ⟨G, G3, G4⟩ := g4 one
  rw [inner_coord]
  fin_cases i <;> fin_cases j <;> simp [ray, tXZ] <;> ring_nf <;> (try simp only [G, G3, G4]) <;> (try ring)
include one in
lemma eYY (i j) : ⟪ray h g t s 1 i, ray h g t s 1 j⟫_ℝ = tYY h g t i j := by
  obtain ⟨G, G3, G4⟩ := g4 one
  rw [inner_coord]
  fin_cases i <;> fin_cases j <;> simp [ray, tYY] <;> ring_nf <;> (try simp only [G, G3, G4]) <;> (try ring)
include one in
lemma eZZ (i j) : ⟪ray h g t s 2 i, ray h g t s 2 j⟫_ℝ = tZZ h g s i j := by
  obtain ⟨G, G3, G4⟩ := g4 one
  rw [inner_coord]
  fin_cases i <;> fin_cases j <;> simp [ray, tZZ] <;> ring_nf <;> (try simp only [G, G3, G4]) <;> (try ring)

include h0 g0 one t0 s0

/-- **The right angles of the fifteen rays**, when `S` lists the zeros of the table. -/
theorem pattern {S : List (Fin 5 × Fin 5)} (hS : ∀ i j, tab h g t s i j = 0 ↔ (i, j) ∈ S)
    (p q : Fin 3 × Fin 5) : Orth (sys h g t s) p q ↔ adj S p q = true := by
  have T : ∀ i j, ⟪ray h g t s 1 i, ray h g t s 2 j⟫_ℝ = tab h g t s i j := table one
  have o1 : (1 + t ^ 2) ≠ 0 := by positivity
  have o2 : (t ^ 2 + h ^ 2) ≠ 0 := by positivity
  have o3 : (t ^ 2 + g ^ 2) ≠ 0 := by positivity
  have o4 : (t ^ 2 + 1) ≠ 0 := by positivity
  have p1 : (1 + s ^ 2) ≠ 0 := by positivity
  have p2 : (s ^ 2 + h ^ 2) ≠ 0 := by positivity
  have p3 : (s ^ 2 + g ^ 2) ≠ 0 := by positivity
  have p4 : (s ^ 2 + 1) ≠ 0 := by positivity
  have p5 : (h ^ 2 + s ^ 2) ≠ 0 := by positivity
  obtain ⟨k, i⟩ := p
  obtain ⟨l, j⟩ := q
  unfold Orth sys
  fin_cases k <;> fin_cases l
  · refine (eq_iff_iff.1 (congrArg (· = 0) (eXX one i j))).trans ?_
    fin_cases i <;> fin_cases j <;> simp [tXX, adj, mate, h0.ne', g0.ne']
  · refine (eq_iff_iff.1 (congrArg (· = 0) (eXY one i j))).trans ?_
    fin_cases i <;> fin_cases j <;> simp [tXY, adj, h0.ne', g0.ne', t0.ne', *]
  · refine (eq_iff_iff.1 (congrArg (· = 0) (eXZ one i j))).trans ?_
    fin_cases i <;> fin_cases j <;> simp [tXZ, adj, h0.ne', g0.ne', s0.ne', *]
  · rw [real_inner_comm]
    refine (eq_iff_iff.1 (congrArg (· = 0) (eXY one j i))).trans ?_
    fin_cases i <;> fin_cases j <;> simp [tXY, adj, h0.ne', g0.ne', t0.ne', *]
  · refine (eq_iff_iff.1 (congrArg (· = 0) (eYY one i j))).trans ?_
    fin_cases i <;> fin_cases j <;> simp [tYY, adj, mate, h0.ne', g0.ne', t0.ne', *]
  · refine (eq_iff_iff.1 (congrArg (· = 0) (T i j))).trans ?_
    simpa [adj] using hS i j
  · rw [real_inner_comm]
    refine (eq_iff_iff.1 (congrArg (· = 0) (eXZ one j i))).trans ?_
    fin_cases i <;> fin_cases j <;> simp [tXZ, adj, h0.ne', g0.ne', s0.ne', *]
  · rw [real_inner_comm]
    refine (eq_iff_iff.1 (congrArg (· = 0) (T j i))).trans ?_
    simpa [adj] using hS j i
  · refine (eq_iff_iff.1 (congrArg (· = 0) (eZZ one i j))).trans ?_
    fin_cases i <;> fin_cases j <;> simp [tZZ, adj, mate, h0.ne', g0.ne', s0.ne', *]

end

/-! ### From the pattern to the configuration -/

section
variable {x : Fin 3 × Fin 5 → E} {S : List (Fin 5 × Fin 5)}
  (hp : ∀ p q, Orth x p q ↔ adj S p q = true)
include hp

lemma rays_of (hx : ∀ p, x p ≠ 0) (hs : ∀ p q, p ≠ q → ∃ u, adj S u p ≠ adj S u q) : IsRays x := by
  refine ⟨hx, fun v w hvw r e => ?_⟩
  obtain ⟨u, hu⟩ := hs v w hvw
  have r0 : r ≠ 0 := by rintro rfl; exact hx w (by simp [e])
  have : Orth x u v ↔ Orth x u w := by
    unfold Orth; rw [e, real_inner_smul_right]; simp [r0]
  rw [hp, hp] at this
  exact hu (Bool.eq_iff_iff.2 this)

lemma extra_iff (p q) : Extra x p q ↔ adj S p q = true ∧ ¬∃ u, adj S u p = true ∧ adj S u q = true := by
  unfold Extra; simp only [hp]

lemma bow_of (k : Fin 3) (hk : ∀ i j : Fin 5, i ≠ j → (i = 0 ∨ j = 0 ∨ j = mate i) →
    adj S (k, i) (k, j) = true) : IsBowTie x (place k) :=
  bowtie_of (fun _ _ e => (Prod.mk.inj e).2) fun i j h h' => (hp _ _).2 (hk i j h h')

end

/-- The finite conditions on `S`. -/
def Fine (S : List (Fin 5 × Fin 5)) : Prop :=
  (∀ p q, p ≠ q → ∃ u, adj S u p ≠ adj S u q) ∧
  (∀ k : Fin 3, ∀ i j : Fin 5, i ≠ j → (i = 0 ∨ j = 0 ∨ j = mate i) → adj S (k, i) (k, j) = true) ∧
  (∀ i j, (adj S (0, i) (1, j) = true ∧ ¬∃ u, adj S u (0, i) = true ∧ adj S u (1, j) = true) ↔
    (i, j) ∈ ([(1, 0), (3, 1), (4, 3)] : List _)) ∧
  (∀ i j, (adj S (0, i) (2, j) = true ∧ ¬∃ u, adj S u (0, i) = true ∧ adj S u (2, j) = true) ↔
    (i, j) ∈ ([(3, 0), (1, 1), (2, 3)] : List _)) ∧
  (∀ i j, (adj S (1, i) (2, j) = true ∧ ¬∃ u, adj S u (1, i) = true ∧ adj S u (2, j) = true) ↔
    (i, j) ∈ S)

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
instance (S) : Decidable (Fine S) := by unfold Fine; infer_instance

theorem corner_of {x : Fin 3 × Fin 5 → E} {S : List (Fin 5 × Fin 5)}
    (hp : ∀ p q, Orth x p q ↔ adj S p q = true) (hx : ∀ p, x p ≠ 0) (hS : Fine S) :
    Corner x (place 0) (place 1) (place 2) ∧ extraPairs x (place 1) (place 2) = S.toFinset := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := hS
  have a : ∀ i j, Extra x (place 0 i) (place 1 j) ↔ (i, j) ∈ ([(1, 0), (3, 1), (4, 3)] : List _) :=
    fun i j => (extra_iff hp _ _).trans (f3 i j)
  have b : ∀ i j, Extra x (place 0 i) (place 2 j) ↔ (i, j) ∈ ([(3, 0), (1, 1), (2, 3)] : List _) :=
    fun i j => (extra_iff hp _ _).trans (f4 i j)
  have c : ∀ i j, Extra x (place 1 i) (place 2 j) ↔ (i, j) ∈ S :=
    fun i j => (extra_iff hp _ _).trans (f5 i j)
  have ap : ∀ k l : Fin 3, k ≠ l → Apart (place k) (place l) := fun _ _ hkl _ _ e =>
    hkl (Prod.mk.inj e).1
  refine ⟨⟨rays_of hp hx f1, bow_of hp 0 (f2 0), bow_of hp 1 (f2 1), bow_of hp 2 (f2 2),
    ap _ _ (by decide), ap _ _ (by decide), ap _ _ (by decide),
    ⟨1, 3, by decide, by decide, by decide, by decide, ((a 1 0).2 (by decide)).symm,
      ((b 3 0).2 (by decide)).symm⟩, ?_, ?_⟩, ?_⟩
  · have : extraPairs x (place 0) (place 1) = {(1, 0), (3, 1), (4, 3)} := by
      ext ⟨i, j⟩; rw [mem_extra, a]; simp
    rw [this]; decide
  · have : extraPairs x (place 0) (place 2) = {(3, 0), (1, 1), (2, 3)} := by
      ext ⟨i, j⟩; rw [mem_extra, b]; simp
    rw [this]; decide
  · ext ⟨i, j⟩; rw [mem_extra, c]; simp

lemma sys_ne_zero {h g t s : ℝ} (h0 : 0 < h) (g0 : 0 < g) (one : h ^ 2 + g ^ 2 = 1) (p) : sys h g t s p ≠ 0 := by
  obtain ⟨k, i⟩ := p
  intro e
  have : ⟪ray h g t s k i, ray h g t s k i⟫_ℝ = 0 := by
    have e : ray h g t s k i = 0 := e
    rw [e]; simp
  have hh : 0 < h ^ 2 := by positivity
  have hg : 0 < g ^ 2 := by positivity
  fin_cases k
  · have := (eXX (t := t) (s := s) one i i).symm.trans this
    fin_cases i <;> simp [tXX] at this
  · have := (eYY (s := s) one i i).symm.trans this
    fin_cases i <;> simp [tYY] at this <;>
      first | nlinarith [sq_nonneg t] | (rcases this with h | h <;> nlinarith [sq_nonneg t])
  · have := (eZZ (t := t) one i i).symm.trans this
    fin_cases i <;> simp [tZZ] at this <;>
      first | nlinarith [sq_nonneg s] | (rcases this with h | h <;> nlinarith [sq_nonneg s])

/-- The zeros of the table with two pairs or more, from the equations alone. -/
theorem zeros {h g t s : ℝ} (P : Params h g t s) (s0 : 0 < s) {S : Finset (Fin 5 × Fin 5)}
    (F : IsForm h g t s S) : ∃ S' ∈ ([[(2, 3), (3, 2)], [(2, 3), (4, 4)], [(3, 2), (4, 4)],
      [(2, 2), (4, 4)], [(2, 3), (3, 2), (4, 4)]] : List (List (Fin 5 × Fin 5))),
      S ⊆ S'.toFinset ∧ ∀ i j, tab h g t s i j = 0 ↔ (i, j) ∈ S' := by
  obtain ⟨h0, g0, one, t0, -, R, yP, zU⟩ := id P
  have r0 : 0 < t * s := by positivity
  have w0 : 0 < h * (t * s) := by positivity
  have hs2 : 0 < s ^ 2 := by positivity
  have ht2 : 0 < t ^ 2 := by positivity
  have hr2 : 0 < (t * s) ^ 2 := by positivity
  have eA : tab h g t s 2 2 = h * (h ^ 2 + t ^ 2 + s ^ 2 + (t * s) ^ 2) - g ^ 2 * (t * s) := by simp [tab]
  have eB : tab h g t s 2 3 = h * s * (1 + t ^ 2) - g ^ 2 * t := by simp [tab]
  have eC : tab h g t s 3 2 = h * t * (1 + s ^ 2) - g ^ 2 * s := by simp [tab]
  have eG : tab h g t s 4 4 = h * ((t * s) ^ 2 + h * (t * s) - g ^ 2) := by simp [tab]
  have AB : tab h g t s 2 2 = 0 → tab h g t s 2 3 = 0 → False := fun a b => by
    rw [eA] at a; rw [eB] at b
    have : h * (t ^ 2 * (h ^ 2 + t ^ 2)) = 0 := by linear_combination t ^ 2 * a - t ^ 2 * s * b
    have : 0 < h * (t ^ 2 * (h ^ 2 + t ^ 2)) := by positivity
    linarith
  have AC : tab h g t s 2 2 = 0 → tab h g t s 3 2 = 0 → False := fun a b => by
    rw [eA] at a; rw [eC] at b
    have : h * (s ^ 2 * (h ^ 2 + s ^ 2)) = 0 := by linear_combination s ^ 2 * a - s ^ 2 * t * b
    have : 0 < h * (s ^ 2 * (h ^ 2 + s ^ 2)) := by positivity
    linarith
  -- which of the four vanish, and `h r < g²`
  have key : (h * (t * s) < g ^ 2) ∧ 2 ≤ S.card ∧ S ⊆ {(2, 2), (2, 3), (3, 2), (4, 4)} ∧
      ∀ i j, (i, j) ∈ S → tab h g t s i j = 0 := by
    have hG : (t * s) ^ 2 + h * (t * s) = g ^ 2 → tab h g t s 4 4 = 0 := fun e => by
      rw [eG, e]; ring
    rcases F with ⟨rfl, rfl, e⟩ | ⟨rfl, e, e1, e2⟩ | ⟨rfl, e, e1, e2⟩ | ⟨rfl, e, e1⟩ | ⟨rfl, rfl, e, e1⟩
    · refine ⟨by nlinarith, by decide, by decide, fun i j hij => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hij
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [eB, ← e]; ring
      · rw [eC, ← e]; ring
    · refine ⟨by linarith, by decide, by decide, fun i j hij => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hij
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [eq_div_iff r0.ne'] at e1
        rw [eB]
        have : t * (h * s * (1 + t ^ 2) - g ^ 2 * t) = 0 := by linear_combination t ^ 2 * e - t * s * e1
        exact (mul_eq_zero.1 this).resolve_left t0.ne'
      · exact hG e
    · refine ⟨by linarith, by decide, by decide, fun i j hij => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hij
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [eq_div_iff r0.ne'] at e1
        rw [eC]
        have : s * (h * t * (1 + s ^ 2) - g ^ 2 * s) = 0 := by linear_combination s ^ 2 * e - t * s * e1
        exact (mul_eq_zero.1 this).resolve_left s0.ne'
      · exact hG e
    · refine ⟨by linarith, by decide, by decide, fun i j hij => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hij
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [eq_sub_iff_add_eq, eq_div_iff h0.ne'] at e1
        rw [eA]; linear_combination e1 + (t * s) * e
      · exact hG e
    · have e2 : (t * t) ^ 2 + h * (t * t) = g ^ 2 := by
        have : (t * t) ^ 2 + (t * t) ^ 2 * (t * t) = 1 - (t * t) ^ 2 * (t * t) ^ 2 := by
          linear_combination (t * t + 1) * e1
        have h2 : h ^ 2 = (t * t) ^ 2 * (t * t) ^ 2 := by rw [e]; ring
        linear_combination this + (t * t) * e - one + h2
      refine ⟨by linarith, by decide, by decide, fun i j hij => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hij
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [eB]; linear_combination t * e2 + t * e
      · rw [eC]; linear_combination t * e2 + t * e
      · exact hG e2
  obtain ⟨wL, c2, S4, hz⟩ := key
  have only : ∀ i j, tab h g t s i j = 0 → (i, j) ∈ ({(2, 2), (2, 3), (3, 2), (4, 4)} : Finset (Fin 5 × Fin 5)) := by
    intro i j e
    rcases zero P e with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e, f⟩ | ⟨rfl, rfl, e, f⟩ |
      ⟨rfl, rfl, e, f⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
    first | decide | (exfalso; linarith)
  classical
  let Z : Finset (Fin 5 × Fin 5) := Finset.univ.filter fun p => tab h g t s p.1 p.2 = 0
  have mZ : ∀ i j, (i, j) ∈ Z ↔ tab h g t s i j = 0 := fun i j => by simp [Z]
  have SZ : S ⊆ Z := fun ⟨i, j⟩ hp => (mZ i j).2 (hz i j hp)
  have ZP : Z ∈ ({(2, 2), (2, 3), (3, 2), (4, 4)} : Finset (Fin 5 × Fin 5)).powerset :=
    Finset.mem_powerset.2 fun ⟨i, j⟩ hp => only i j ((mZ i j).1 hp)
  have fin : ∀ Z ∈ ({(2, 2), (2, 3), (3, 2), (4, 4)} : Finset (Fin 5 × Fin 5)).powerset, 2 ≤ Z.card →
      ¬((2, 2) ∈ Z ∧ (2, 3) ∈ Z) → ¬((2, 2) ∈ Z ∧ (3, 2) ∈ Z) →
      ∃ S' ∈ ([[(2, 3), (3, 2)], [(2, 3), (4, 4)], [(3, 2), (4, 4)],
        [(2, 2), (4, 4)], [(2, 3), (3, 2), (4, 4)]] : List (List (Fin 5 × Fin 5))), Z = S'.toFinset := by
    refine @of_decide_eq_true _ Finset.decidableDforallFinset ?_
    decide +kernel
  obtain ⟨S', h1, h2⟩ := fin Z ZP (c2.trans (Finset.card_le_card SZ))
    (fun e => AB ((mZ _ _).1 e.1) ((mZ _ _).1 e.2)) (fun e => AC ((mZ _ _).1 e.1) ((mZ _ _).1 e.2))
  refine ⟨S', h1, h2 ▸ SZ, fun i j => ?_⟩
  rw [← mZ, h2, List.mem_toFinset]

lemma fine_all : ∀ S ∈ ([[(2, 3), (3, 2)], [(2, 3), (4, 4)], [(3, 2), (4, 4)],
      [(2, 2), (4, 4)], [(2, 3), (3, 2), (4, 4)]] : List (List (Fin 5 × Fin 5))), Fine S := by
  decide +kernel

/-- **Every position of the forms occurs**, except where `s = h t` or `t = h s`. -/
theorem form_corner {h g t s : ℝ} (h0 : 0 < h) (g0 : 0 < g) (one : h ^ 2 + g ^ 2 = 1) (t0 : 0 < t)
    (s0 : 0 < s) (yP : s ≠ h * t) (zU : t ≠ h * s) {S : Finset (Fin 5 × Fin 5)}
    (F : IsForm h g t s S) :
    Corner (sys h g t s) (place 0) (place 1) (place 2) ∧
      S ⊆ extraPairs (sys h g t s) (place 1) (place 2) ∧
      ∀ i j, (i, j) ∈ extraPairs (sys h g t s) (place 1) (place 2) ↔ tab h g t s i j = 0 := by
  have P : Params h g t s := ⟨h0, g0, one, t0, s0.ne', by positivity,
    fun e => yP (by linarith), fun e => zU (by linarith)⟩
  obtain ⟨S', h1, h2, h3⟩ := zeros P s0 F
  obtain ⟨c1, c2⟩ := corner_of (pattern h0 g0 one t0 s0 h3) (sys_ne_zero h0 g0 one) (fine_all S' h1)
  exact ⟨c1, by rw [c2]; exact h2, fun i j => by rw [c2, List.mem_toFinset, h3]⟩

end RigidCorner
