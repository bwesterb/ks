import EqualPairs.Chart
import EqualPairs.Exist
import ParityBlocks.Place

/-!
# Rigidity: how a list of right angles fixes the rays

READ THIS.  `Chart.Good D c`: what the kernel checks of a certificate.  `follow`: five or six rays fix all others.  `rigid`: a good certificate gives `Rigid D`.
-/

open scoped InnerProductSpace
open TriangleRules
open SevenAndThree (RealRays)
open ParityBlocks

namespace EqualPairs

namespace Chart

def sd (c : Chart) (n : ℕ) : Fin 25 := c.seed.getD n 0
def V (c : Chart) (v : Fin 25) : P3 × P3 × P3 := c.rays.getD v ([], [], [])

/-- The product in the form `diag (1, Y, X)`. -/
def dot (p r : P3 × P3 × P3) : P3 := add3 (mul3 p.1 r.1) (add3 (mul3 pY (mul3 p.2.1 r.2.1)) (mul3 pX (mul3 p.2.2 r.2.2)))

/-- The cross product of `u` and `v` in this form is `h` times `t`. -/
def crossOk (t u v : P3 × P3 × P3) (h : P3) : Bool :=
  eq3 (mul3 (mul3 pX pY) (sub3 (mul3 u.2.1 v.2.2) (mul3 u.2.2 v.2.1))) (mul3 h t.1) &&
  eq3 (mul3 pX (sub3 (mul3 u.2.2 v.1) (mul3 u.1 v.2.2))) (mul3 h t.2.1) &&
  eq3 (mul3 pY (sub3 (mul3 u.1 v.2.1) (mul3 u.2.1 v.1))) (mul3 h t.2.2)

def stepsOk (D : Config) (c : Chart) : List (Fin 25) → List (Fin 25 × Fin 25 × Fin 25 × P3) → Bool
  | K, [] => decide (∀ v, v ∈ K)
  | K, (t, u, v, h) :: L => decide (u ∈ K) && decide (v ∈ K) && decide (u ≠ v) && near D.bases t u && near D.bases t v && crossOk (c.V t) (c.V u) (c.V v) h && stepsOk D c (t :: K) L

/-- A whole number of the field, with `θ` a polynomial. -/
def atTheta (th : P3) (l : List ℤ) : P3 := l.foldr (fun a r => add3 (con a) (mul3 th r)) []

/-- The equations that the certificate must reach. -/
def goals (D : Config) (c : Chart) : List P3 :=
  let f := fun l => atTheta c.theta l
  [f (D.q ++ [1]), sub3 (mul3 pY (f (D.form 0))) (f (D.form 1)), sub3 (mul3 pX (f (D.form 0))) (f (D.form 2))] ++
    match c.sixth with
    | none => []
    | some (t, true) => [add3 (f (D.coord t 0)) (mul3 pX (f (D.coord t 2))), sub3 (f (D.coord t 1)) (mul3 pC (f (D.coord t 2)))]
    | some (t, false) => [add3 (f (D.coord t 0)) (mul3 pY (f (D.coord t 1))), sub3 (f (D.coord t 2)) (mul3 pC (f (D.coord t 1)))]

def reach (D : Config) (c : Chart) : Bool :=
  match run (c.edges.map fun e => dot (c.V e.1) (c.V e.2)) c.facts with
  | none => false
  | some F => (goals D c).zipIdx.all fun g => eq3 (comb F (c.last.getD g.2 [])) g.1

def known (c : Chart) : List (Fin 25) := [c.sd 0, c.sd 1, c.sd 2, c.sd 3, c.sd 4] ++ (match c.sixth with | none => [] | some p => [p.1])

structure Good (D : Config) (c : Chart) : Prop where
  orth : near D.bases (c.sd 0) (c.sd 1) = true ∧ near D.bases (c.sd 0) (c.sd 2) = true ∧ near D.bases (c.sd 1) (c.sd 2) = true ∧ near D.bases (c.sd 3) (c.sd 1) = true ∧ near D.bases (c.sd 4) (c.sd 2) = true
  ne : c.sd 3 ≠ c.sd 0 ∧ c.sd 3 ≠ c.sd 2 ∧ c.sd 4 ≠ c.sd 0 ∧ c.sd 4 ≠ c.sd 1
  place : c.V (c.sd 0) = (con 1, [], []) ∧ c.V (c.sd 1) = ([], con 1, []) ∧ c.V (c.sd 2) = ([], [], con 1) ∧ c.V (c.sd 3) = (con 1, [], con 1) ∧ c.V (c.sd 4) = (con 1, con 1, [])
  six : ∀ t b, c.sixth = some (t, b) → near D.bases t (c.sd (if b then 3 else 4)) = true ∧ t ≠ c.sd (if b then 1 else 2) ∧ c.V t = (if b then ([[[0, -1]]], pC, con 1) else ([[[], [-1]]], con 1, pC))
  steps : stepsOk D c c.known c.steps = true
  edges : ∀ e ∈ c.edges, near D.bases e.1 e.2 = true
  reach : reach D c = true
  one : 0 < (D.form 0).headD 0 ∧ (D.form 0).length = 1
  m0 : D.coord (c.sd 0) 1 = [] ∧ D.coord (c.sd 0) 2 = []
  m1 : D.coord (c.sd 1) 0 = [] ∧ D.coord (c.sd 1) 2 = []
  m2 : D.coord (c.sd 2) 0 = [] ∧ D.coord (c.sd 2) 1 = []
  m3 : D.coord (c.sd 3) 1 = [] ∧ D.coord (c.sd 3) 0 = D.coord (c.sd 3) 2
  m4 : D.coord (c.sd 4) 2 = [] ∧ D.coord (c.sd 4) 0 = D.coord (c.sd 4) 1

end Chart

/-- `v` is on the line of `p`, in the coordinates `X = a²`, `Y = b²`. -/
def Lies (a b C : ℝ) (v : E) (p : P3 × P3 × P3) : Prop := On v (e3 ⟨a ^ 2, b ^ 2, C⟩ p.1) (b * e3 ⟨a ^ 2, b ^ 2, C⟩ p.2.1) (a * e3 ⟨a ^ 2, b ^ 2, C⟩ p.2.2)

variable {a b C : ℝ} {D : Config} {c : Chart} {x : Fin 25 → E}

theorem lies_zero (h : Placed D.bases x) {v w : Fin 25} {p r : P3 × P3 × P3} (hv : Lies a b C (x v) p) (hw : Lies a b C (x w) r) (vw : near D.bases v w = true) : e3 ⟨a ^ 2, b ^ 2, C⟩ (Chart.dot p r) = 0 := by
  have := hv.zero hw (h.orth v w vw)
  simp only [Chart.dot, e3_add, e3_mul, e3_X, e3_Y]
  linear_combination this

theorem lies_step (h : Placed D.bases x) (a0 : 0 < a) (b0 : 0 < b) {t u v : Fin 25} {p q r : P3 × P3 × P3} {k : P3} (hu : Lies a b C (x u) q) (hv : Lies a b C (x v) r) (uv : u ≠ v) (tu : near D.bases t u = true)
    (tv : near D.bases t v = true) (ok : Chart.crossOk p q r k = true) : Lies a b C (x t) p := by
  simp only [Chart.crossOk, Bool.and_eq_true] at ok
  obtain ⟨⟨k0, k1⟩, k2⟩ := ok
  have k0 := e3_eq ⟨a ^ 2, b ^ 2, C⟩ k0; have k1 := e3_eq ⟨a ^ 2, b ^ 2, C⟩ k1; have k2 := e3_eq ⟨a ^ 2, b ^ 2, C⟩ k2
  simp only [e3_mul, e3_sub, e3_X, e3_Y] at k0 k1 k2
  have an := a0.ne'; have bn := b0.ne'
  refine (ParityBlocks.step h.rays hu hv uv (h.orth t u tu) (h.orth t v tv) _ _ _ (e3 ⟨a ^ 2, b ^ 2, C⟩ k / (a * b)) ?_ ?_ ?_).1
  · field_simp; linear_combination k0
  · field_simp; linear_combination k1
  · field_simp; linear_combination k2

theorem follow (h : Placed D.bases x) (a0 : 0 < a) (b0 : 0 < b) : ∀ (L : List (Fin 25 × Fin 25 × Fin 25 × P3)) (K : List (Fin 25)), Chart.stepsOk D c K L = true → (∀ v ∈ K, Lies a b C (x v) (c.V v)) → ∀ v, Lies a b C (x v) (c.V v)
  | [], K, ok, k => fun v => k v (of_decide_eq_true ok v)
  | (t, u, v, m) :: L, K, ok, k => by
    simp only [Chart.stepsOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨hu, hv⟩, uv⟩, tu⟩, tv⟩, cr⟩, rest⟩ := ok
    refine follow h a0 b0 L (t :: K) rest fun w hw => ?_
    rcases List.mem_cons.1 hw with rfl | hw
    · exact lies_step h a0 b0 (k u hu) (k v hv) uv tu tv cr
    · exact k w hw

/-- The rays from which the others follow. -/
structure Seeds (c : Chart) (a b C : ℝ) (x : Fin 25 → E) : Prop where
  s0 : On (x (c.sd 0)) 1 0 0
  s1 : On (x (c.sd 1)) 0 1 0
  s2 : On (x (c.sd 2)) 0 0 1
  s3 : On (x (c.sd 3)) 1 0 a
  s4 : On (x (c.sd 4)) 1 b 0
  s5 : ∀ t s, c.sixth = some (t, s) → if s = true then On (x t) (-a ^ 2) (b * C) a else On (x t) (-b ^ 2) b (a * C)

theorem On.scale {v : E} {p q r p' q' r' k : ℝ} (h : On v p q r) (k0 : k ≠ 0) (e1 : p = k * p') (e2 : q = k * q') (e3 : r = k * r') : On v p' q' r' := by
  obtain ⟨m, m0, h0, h1, h2⟩ := h
  exact ⟨m * k, mul_ne_zero m0 k0, by rw [h0, e1]; ring, by rw [h1, e2]; ring, by rw [h2, e3]; ring⟩

theorem seeds_all (G : c.Good D) (h : Placed D.bases x) (a0 : 0 < a) (b0 : 0 < b) (s : Seeds c a b C x) : ∀ v, Lies a b C (x v) (c.V v) := by
  refine follow h a0 b0 c.steps c.known G.steps fun v hv => ?_
  obtain ⟨p0, p1, p2, p3, p4⟩ := G.place
  simp only [Chart.known, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with (rfl | rfl | rfl | rfl | rfl) | hv
  · rw [Lies, p0]; simpa using s.s0
  · rw [Lies, p1]; simp only [e3_con, e3_nil]; exact On.scale s.s1 (inv_ne_zero b0.ne') (by simp) (by simp [b0.ne']) (by simp)
  · rw [Lies, p2]; simp only [e3_con, e3_nil]; exact On.scale s.s2 (inv_ne_zero a0.ne') (by simp) (by simp) (by simp [a0.ne'])
  · rw [Lies, p3]; simpa using s.s3
  · rw [Lies, p4]; simpa using s.s4
  · rcases e : c.sixth with _ | ⟨t, _ | _⟩
    · rw [e] at hv; simp at hv
    · rw [e] at hv; simp only [List.mem_singleton] at hv; subst hv
      have := s.s5 _ _ e
      rw [Lies, (G.six _ _ e).2.2]
      simpa [e3, e2, e1, evG, pC, con] using this
    · rw [e] at hv; simp only [List.mem_singleton] at hv; subst hv
      have := s.s5 _ _ e
      rw [Lies, (G.six _ _ e).2.2]
      simpa [e3, e2, e1, evG, pC, con] using this

theorem ev_atTheta (s : Spot) (th : P3) : ∀ l, e3 s (Chart.atTheta th l) = ev (e3 s th) l
  | [] => rfl
  | k :: l => by
    have := ev_atTheta s th l
    change e3 s (add3 (con k) (mul3 th (Chart.atTheta th l))) = _
    rw [e3_add, e3_mul, e3_con, this, ev_cons]

/-- **What the certificate reaches** holds at the values of `X, Y, C` of a placement. -/
theorem goals_zero (G : c.Good D) (h : Placed D.bases x) (a0 : 0 < a) (b0 : 0 < b) (l : ∀ v, Lies a b C (x v) (c.V v)) : ∀ p ∈ Chart.goals D c, e3 ⟨a ^ 2, b ^ 2, C⟩ p = 0 := by
  have r := G.reach
  rw [Chart.reach] at r
  split at r
  · exact absurd r (by decide)
  · rename_i F hF
    have z := run_zero (s := ⟨a ^ 2, b ^ 2, C⟩) (by positivity) (by positivity) _ _ F hF fun p hp => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
      exact lies_zero h (l _) (l _) (G.edges e he)
    intro p hp
    obtain ⟨n, hn, e⟩ := List.mem_iff_getElem.1 hp
    have := List.all_eq_true.1 r (p, n) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hn, e])
    rw [← e3_eq _ this]; exact comb_zero z _

/-- The number `θ` of a placement solves the equation, and gives `X` and `Y`. -/
theorem root_of (G : c.Good D) (a0 : 0 < a) (b0 : 0 < b) (z : ∀ p ∈ Chart.goals D c, e3 ⟨a ^ 2, b ^ 2, C⟩ p = 0) :
    let θ := e3 ⟨a ^ 2, b ^ 2, C⟩ c.theta
    D.Root θ ∧ ev θ (D.form 1) = b ^ 2 * ev θ (D.form 0) ∧ ev θ (D.form 2) = a ^ 2 * ev θ (D.form 0) := by
  intro θ
  have z0 := z (Chart.atTheta c.theta (D.q ++ [1])) (by simp [Chart.goals])
  have z1 := z (sub3 (mul3 pY (Chart.atTheta c.theta (D.form 0))) (Chart.atTheta c.theta (D.form 1))) (by simp [Chart.goals])
  have z2 := z (sub3 (mul3 pX (Chart.atTheta c.theta (D.form 0))) (Chart.atTheta c.theta (D.form 2))) (by simp [Chart.goals])
  simp only [e3_sub, e3_mul, e3_X, e3_Y, ev_atTheta] at z0 z1 z2
  have pos : 0 < ev θ (D.form 0) := by
    obtain ⟨g, n⟩ := G.one
    obtain ⟨k, hk⟩ := List.length_eq_one_iff.1 n
    rw [hk] at g ⊢; simpa using g
  have e1 : ev θ (D.form 1) = b ^ 2 * ev θ (D.form 0) := by linear_combination -z1
  have e2 : ev θ (D.form 2) = a ^ 2 * ev θ (D.form 0) := by linear_combination -z2
  exact ⟨⟨z0, pos, by rw [e1]; positivity, by rw [e2]; positivity⟩, e1, e2⟩

/-- The configuration itself has the same first rays. -/
theorem model_seeds (G : c.Good D) (a0 : 0 < a) (b0 : 0 < b) (z : ∀ p ∈ Chart.goals D c, e3 ⟨a ^ 2, b ^ 2, C⟩ p = 0) (R : RealRays (D.ray (e3 ⟨a ^ 2, b ^ 2, C⟩ c.theta))) :
    Seeds c a b C (D.ray (e3 ⟨a ^ 2, b ^ 2, C⟩ c.theta)) := by
  obtain ⟨r, e1, e2⟩ := root_of G a0 b0 z
  set θ := e3 ⟨a ^ 2, b ^ 2, C⟩ c.theta with hθ
  set m := √(ev θ (D.form 0)) with hm
  have m0 : m ≠ 0 := (Real.sqrt_pos.2 r.2.1).ne'
  have s1 : √(ev θ (D.form 1)) = b * m := by rw [e1, Real.sqrt_mul (by positivity), Real.sqrt_sq b0.le]
  have s2 : √(ev θ (D.form 2)) = a * m := by rw [e2, Real.sqrt_mul (by positivity), Real.sqrt_sq a0.le]
  have c0 : ∀ v, D.ray θ v 0 = m * ev θ (D.coord v 0) := fun v => by simp [Config.ray, hm]
  have c1 : ∀ v, D.ray θ v 1 = b * m * ev θ (D.coord v 1) := fun v => by simp [Config.ray, s1]
  have c2 : ∀ v, D.ray θ v 2 = a * m * ev θ (D.coord v 2) := fun v => by simp [Config.ray, s2]
  have nz : ∀ v, ev θ (D.coord v 0) = 0 → ev θ (D.coord v 1) = 0 → ev θ (D.coord v 2) = 0 → False := fun v h0 h1 h2 =>
    R.1 v (ext3 (by rw [c0, h0]; simp) (by rw [c1, h1]; simp) (by rw [c2, h2]; simp))
  refine ⟨?_, ?_, ?_, ?_, ?_, fun t s e => ?_⟩
  · refine ⟨m * ev θ (D.coord (c.sd 0) 0), mul_ne_zero m0 fun k => nz _ k (by rw [G.m0.1]; rfl) (by rw [G.m0.2]; rfl), ?_, ?_, ?_⟩
    · rw [c0]; ring
    · rw [c1, G.m0.1]; simp
    · rw [c2, G.m0.2]; simp
  · refine ⟨b * m * ev θ (D.coord (c.sd 1) 1), mul_ne_zero (mul_ne_zero b0.ne' m0) fun k => nz _ (by rw [G.m1.1]; rfl) k (by rw [G.m1.2]; rfl), ?_, ?_, ?_⟩
    · rw [c0, G.m1.1]; simp
    · rw [c1]; ring
    · rw [c2, G.m1.2]; simp
  · refine ⟨a * m * ev θ (D.coord (c.sd 2) 2), mul_ne_zero (mul_ne_zero a0.ne' m0) fun k => nz _ (by rw [G.m2.1]; rfl) (by rw [G.m2.2]; rfl) k, ?_, ?_, ?_⟩
    · rw [c0, G.m2.1]; simp
    · rw [c1, G.m2.2]; simp
    · rw [c2]; ring
  · refine ⟨m * ev θ (D.coord (c.sd 3) 0), mul_ne_zero m0 fun k => nz _ k (by rw [G.m3.1]; rfl) (by rw [← G.m3.2]; exact k), ?_, ?_, ?_⟩
    · rw [c0]; ring
    · rw [c1, G.m3.1]; simp
    · rw [c2, ← G.m3.2]; ring
  · refine ⟨m * ev θ (D.coord (c.sd 4) 0), mul_ne_zero m0 fun k => nz _ k (by rw [← G.m4.2]; exact k) (by rw [G.m4.1]; rfl), ?_, ?_, ?_⟩
    · rw [c0]; ring
    · rw [c1, ← G.m4.2]; ring
    · rw [c2, G.m4.1]; simp
  · cases s
    · have z3 := z (add3 (Chart.atTheta c.theta (D.coord t 0)) (mul3 pY (Chart.atTheta c.theta (D.coord t 1)))) (by simp [Chart.goals, e])
      have z4 := z (sub3 (Chart.atTheta c.theta (D.coord t 2)) (mul3 pC (Chart.atTheta c.theta (D.coord t 1)))) (by simp [Chart.goals, e])
      simp only [e3_add, e3_sub, e3_mul, e3_Y, e3_C, ev_atTheta, ← hθ] at z3 z4
      rw [ite_eq_right (by decide)]
      refine ⟨m * ev θ (D.coord t 1), mul_ne_zero m0 fun k => nz t (by rw [k] at z3; linarith) k (by rw [k] at z4; linarith), ?_, ?_, ?_⟩
      · rw [c0]; linear_combination m * z3
      · rw [c1]; ring
      · rw [c2]; linear_combination a * m * z4
    · have z3 := z (add3 (Chart.atTheta c.theta (D.coord t 0)) (mul3 pX (Chart.atTheta c.theta (D.coord t 2)))) (by simp [Chart.goals, e])
      have z4 := z (sub3 (Chart.atTheta c.theta (D.coord t 1)) (mul3 pC (Chart.atTheta c.theta (D.coord t 2)))) (by simp [Chart.goals, e])
      simp only [e3_add, e3_sub, e3_mul, e3_X, e3_C, ev_atTheta, ← hθ] at z3 z4
      rw [ite_eq_left rfl]
      refine ⟨m * ev θ (D.coord t 2), mul_ne_zero m0 fun k => nz t (by rw [k] at z3; linarith) (by rw [k] at z4; linarith) k, ?_, ?_, ?_⟩
      · rw [c0]; linear_combination m * z3
      · rw [c1]; linear_combination b * m * z4
      · rw [c2]; ring

/-- Two rays on one line. -/
theorem On.par {v w : E} {p q r : ℝ} (h : On v p q r) (k : On w p q r) : ∃ s : ℝ, s ≠ 0 ∧ v = s • w := by
  obtain ⟨m, m0, h0, h1, h2⟩ := h; obtain ⟨n, n0, k0, k1, k2⟩ := k
  exact ⟨m / n, div_ne_zero m0 n0, ext3 (by simp [h0, k0]; field_simp) (by simp [h1, k1]; field_simp) (by simp [h2, k2]; field_simp)⟩

theorem near_right {v w : Fin 25} (h : near D.bases v w = true) : D.right v w = true := by simp [Config.right, h]

/-- **A good certificate fixes the configuration up to an isometry.** -/
theorem rigid (G : c.Good D) (E8 : ∀ θ, D.Root θ → Described D θ) (loop : ∀ v, D.right v v = false) : Rigid D := by
  intro y hy
  obtain ⟨o1, o2, o3, o4, o5⟩ := G.orth
  obtain ⟨n1, n2, n3, n4⟩ := G.ne
  obtain ⟨φ, a, b, a0, b0, h0, h1, h2, h3, h4⟩ := normal hy.rays (hy.orth _ _ o1) (hy.orth _ _ o2) (hy.orth _ _ o3) (hy.orth _ _ o4) (hy.orth _ _ o5) n1 n2 n3 n4
  have P : Placed D.bases fun v => φ (y v) := ⟨ParityBlocks.RealRays.map hy.rays φ, fun v w vw => by rw [φ.inner_map_map]; exact hy.orth v w vw⟩
  have six : ∃ C : ℝ, ∀ t s, c.sixth = some (t, s) → if s = true then On (φ (y t)) (-a ^ 2) (b * C) a else On (φ (y t)) (-b ^ 2) b (a * C) := by
    have off : ∀ {t u : Fin 25} {p q r : ℝ}, t ≠ u → On (φ (y t)) p q r → On (φ (y u)) p q r → False := fun tu k k' => by
      obtain ⟨s, -, e⟩ := On.par k' k; exact P.rays.2 _ _ tu s e
    rcases e : c.sixth with _ | ⟨t, _ | _⟩
    · exact ⟨0, fun t s h => by simp at h⟩
    · obtain ⟨g1, g2, -⟩ := G.six _ _ e
      simp only [Bool.false_eq_true, ite_false] at g1 g2
      have k := P.orth _ _ g1
      obtain ⟨m, m0, k0, k1, k2⟩ := h4
      rw [inner3, k0, k1, k2] at k
      have k := (mul_eq_zero.1 (by linear_combination k : m * (φ (y t) 0 + b * φ (y t) 1) = 0)).resolve_left m0
      have w0 : φ (y t) 1 ≠ 0 := fun w => by
        have w' : φ (y t) 0 = 0 := by rw [w] at k; linarith
        exact off g2 ⟨φ (y t) 2, fun w2 => P.rays.1 t (ext3 w' w w2), by simp [w'], by simp [w], by simp⟩ h2
      refine ⟨φ (y t) 2 * b / (φ (y t) 1 * a), fun t' s' h => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      rw [ite_eq_right (by decide)]
      refine ⟨φ (y t) 1 / b, div_ne_zero w0 b0.ne', ?_, ?_, ?_⟩
      · field_simp; linear_combination k
      · field_simp
      · field_simp
    · obtain ⟨g1, g2, -⟩ := G.six _ _ e
      simp only [ite_true] at g1 g2
      have k := P.orth _ _ g1
      obtain ⟨m, m0, k0, k1, k2⟩ := h3
      rw [inner3, k0, k1, k2] at k
      have k := (mul_eq_zero.1 (by linear_combination k : m * (φ (y t) 0 + a * φ (y t) 2) = 0)).resolve_left m0
      have w0 : φ (y t) 2 ≠ 0 := fun w => by
        have w' : φ (y t) 0 = 0 := by rw [w] at k; linarith
        exact off g2 ⟨φ (y t) 1, fun w2 => P.rays.1 t (ext3 w' w2 w), by simp [w'], by simp, by simp [w]⟩ h1
      refine ⟨φ (y t) 1 * a / (φ (y t) 2 * b), fun t' s' h => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      rw [ite_eq_left rfl]
      refine ⟨φ (y t) 2 / a, div_ne_zero w0 a0.ne', ?_, ?_, ?_⟩
      · field_simp; linear_combination k
      · field_simp
      · field_simp
  obtain ⟨C, h5⟩ := six
  have l := seeds_all G P a0 b0 ⟨h0, h1, h2, h3, h4, h5⟩
  have z := goals_zero G P a0 b0 l
  have r := (root_of G a0 b0 z).1
  have d := E8 _ r
  have Q : Placed D.bases (D.ray (e3 ⟨a ^ 2, b ^ 2, C⟩ c.theta)) := ⟨d.rays, fun v w vw => (d.right v w fun e => by
    have := near_right vw; rw [e, loop] at this; exact absurd this (by decide)).2 (near_right vw)⟩
  have l' := seeds_all G Q a0 b0 (model_seeds G a0 b0 z d.rays)
  exact ⟨_, r, φ, fun v => On.par (l v) (l' v)⟩

end EqualPairs
