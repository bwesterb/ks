import ConnectedUnits.Rep
import ConnectedUnits.Junction

/-!
# The forced coordinate frame (081i, section 2)
-/

open scoped InnerProductSpace
open Matrix IntegralTurns SimpleGraph TriangleRules BowTies FrameRings DyadicAngles FiveLabels PrimeClearing TwoForests RankFourTable

namespace ConnectedUnits

variable {V : Type} {x : V → E}

/-! ### Tools for frames of real rays -/

/-- One pair of rays decides whether two frames with a common ray are at distance zero. -/
theorem rel_cos (hx : IsRays x) (A : Axes x) {P : ValuationSubring ℝ} {F G : Frame (orthGraph x)} {v y z : V} (h1 : v ∈ F) (h2 : v ∈ G) (h3 : y ∈ F) (h4 : z ∈ G) (yv : y ≠ v) (zv : z ≠ v) :
    (realSystem hx A).Rel P F G ↔ sqCos (x y) (x z) ∈ P := by
  rw [← integral_iff_one hx h1 h2 h3 yv h4 zv, integral_iff_turn hx A]
  exact ⟨fun h => ⟨h1, h2, h⟩, fun h => h.2.2⟩

theorem cos_of_rel (hx : IsRays x) (A : Axes x) {P : ValuationSubring ℝ} {F G : Frame (orthGraph x)} {y z : V} (h3 : y ∈ F) (h4 : z ∈ G) (h : (realSystem hx A).Rel P F G) :
    sqCos (x y) (x z) ∈ P := by
  rw [sqCos_eq, sq_mem, ← entry_ray hx A h3 h4]; exact h _ _

/-- A frame with two given rays at a right angle. -/
theorem frame_with (hx : IsRays x) {u v : V} (h : ⟪x u, x v⟫_ℝ = 0) : u ≠ v ∧ ∃ F : Frame (orthGraph x), u ∈ F ∧ v ∈ F := by
  have ne : u ≠ v := fun e => hx.ne_zero v (by rw [e] at h; exact inner_self_eq_zero.1 h)
  exact ⟨ne, exists_frame (G := orthGraph x) ⟨ne, h⟩⟩

/-- All turns at `v` integral: the frames at `v` are at distance zero. -/
theorem rel_of_turns (hx : IsRays x) (A : Axes x) {P : ValuationSubring ℝ} {F G : Frame (orthGraph x)} {v : V} (h1 : v ∈ F) (h2 : v ∈ G) (h : ∀ y z, TurnAt x v y z → sqCos (x y) (x z) ∈ P) :
    (realSystem hx A).Rel P F G := by
  by_cases ne : F = G
  · subst ne; exact (realSystem hx A).rel_equiv.refl F
  · obtain ⟨y, hy, yv⟩ := F.exists_ne v
    obtain ⟨z, hz, zv⟩ := G.exists_ne v
    exact (rel_cos hx A h1 h2 hy hz yv zv).2 (h y z (turn_of_frames hx ne h1 h2 hy hz yv zv))

theorem not_rel_of_turns (hx : IsRays x) (A : Axes x) {P : ValuationSubring ℝ} {F G : Frame (orthGraph x)} {v : V} (ne : F ≠ G) (h1 : v ∈ F) (h2 : v ∈ G)
    (h : ∀ y z, TurnAt x v y z → sqCos (x y) (x z) ∉ P) : ¬(realSystem hx A).Rel P F G := fun r => by
  obtain ⟨y, hy, yv⟩ := F.exists_ne v
  obtain ⟨z, hz, zv⟩ := G.exists_ne v
  exact h y z (turn_of_frames hx ne h1 h2 hy hz yv zv) (cos_of_rel hx A hy hz r)

/-- `u` and `v` are joined by right angles among the rays with property `S`. -/
def Link (x : V → E) (S : V → Prop) : V → V → Prop := Relation.ReflTransGen fun u v => ⟪x u, x v⟫_ℝ = 0 ∧ S u ∧ S v

theorem Link.reach (hx : IsRays x) {L : V → Lab} {S : V → Prop} {b : Bool} (hS : ∀ v, S v → side L v = b) {u v : V} (h : Link x S u v) :
    (sideGraph (inFrame x) (side L) b).Reachable (.inl u) (.inl v) := by
  induction h with
  | refl => exact Reachable.refl _
  | tail _ h ih =>
    obtain ⟨-, F, a, b⟩ := frame_with hx h.1
    exact ih.trans ((adj_side (hS _ h.2.1) a).reachable.trans (adj_side (mem := inFrame x) (hS _ h.2.2) b).symm.reachable)

/-- The setting of 081h for the labels of `Rep`. -/
theorem Rep.turns {a : ℕ} {L : V → Lab} {y : V → Fin 3 → ℚ} (R : Rep x a L y) (hr : FiveClasses.RationalSquaredCosines x) (h4 : FiveClasses.turnRank x = 4) :
    ∃ q, q.Prime ∧ q ∣ a ∧ q % 24 = 5 ∧ ∀ O P, Over 3 O → Over q P → Turns x L O P := by
  obtain ⟨a', L', h', -, a5', ⟨q, hq, qa, q5⟩, T⟩ := table R.crit hr h4
  obtain ⟨z, hz⟩ := exists_wholeCoordinates R.crit.1 hr
  have e : ∀ v, val a (L v) = val a' (L' v) := fun v => label_unique R.crit hz (R.hasLabel v) (h' v)
  have a5 := R.a5
  have aa : a = a' := by
    obtain ⟨b, -, -, lb, -⟩ := R.bd
    have := e b; rw [lb] at this
    revert this; cases L' b <;> simp only [val] <;> intro h <;> omega
  subst aa
  have LL : L = L' := funext fun v => by
    have := e v
    revert this; generalize L v = m; generalize L' v = n; cases m <;> cases n <;> simp only [val] <;> first | (intros; rfl) | (intro h; omega)
  subst LL
  exact ⟨q, hq, qa, q5, T q hq qa q5⟩

/-! ### The arithmetic of the coordinates -/

theorem diag_scalars {s t s' t' w1 w2 w3 d1 d2 d3 : ℚ} (h1 : s ^ 2 = 1) (h2 : s ^ 2 + t ^ 2 = 2) (h3 : s' ^ 2 = 1) (h4 : s' ^ 2 + t' ^ 2 = 2) (w : w1 ^ 2 + w2 ^ 2 + w3 ^ 2 = 3)
    (e1 : s * w2 + t * w3 = 0) (e2 : s' * w1 + t' * w3 = 0) (wd : w1 * d1 + w2 * d2 + w3 * d3 = 0) (dd : d1 ^ 2 + d2 ^ 2 + d3 ^ 2 = 6)
    (k1 : (s * d2 + t * d3) ^ 2 = 0 ∨ (s * d2 + t * d3) ^ 2 = 9) (k2 : (s' * d1 + t' * d3) ^ 2 = 0 ∨ (s' * d1 + t' * d3) ^ 2 = 9) :
    w1 ^ 2 = 1 ∧ w2 ^ 2 = 1 ∧ (d1 ^ 2 = 1 ∨ d1 ^ 2 = 4) ∧ (d2 ^ 2 = 1 ∨ d2 ^ 2 = 4) ∧ (d3 ^ 2 = 1 ∨ d3 ^ 2 = 4) := by
  have t1 : t ^ 2 = 1 := by linarith
  have t1' : t' ^ 2 = 1 := by linarith
  have a2 : w2 = -(s * t * w3) := by linear_combination s * e1 - w2 * h1
  have a1 : w1 = -(s' * t' * w3) := by linear_combination s' * e2 - w1 * h3
  have b2 : w2 ^ 2 = w3 ^ 2 := by rw [a2]; linear_combination (t ^ 2 * w3 ^ 2) * h1 + w3 ^ 2 * t1
  have b1 : w1 ^ 2 = w3 ^ 2 := by rw [a1]; linear_combination (t' ^ 2 * w3 ^ 2) * h3 + w3 ^ 2 * t1'
  have w3' : w3 ^ 2 = 1 := by linarith
  have w1' : w1 ^ 2 = 1 := by rw [b1, w3']
  have w2' : w2 ^ 2 = 1 := by rw [b2, w3']
  obtain ⟨D1, hD1⟩ : ∃ D, D = w1 * d1 := ⟨_, rfl⟩
  obtain ⟨D2, hD2⟩ : ∃ D, D = w2 * d2 := ⟨_, rfl⟩
  obtain ⟨D3, hD3⟩ : ∃ D, D = w3 * d3 := ⟨_, rfl⟩
  have s1 : D1 ^ 2 = d1 ^ 2 := by rw [hD1]; linear_combination d1 ^ 2 * w1'
  have s2 : D2 ^ 2 = d2 ^ 2 := by rw [hD2]; linear_combination d2 ^ 2 * w2'
  have s3 : D3 ^ 2 = d3 ^ 2 := by rw [hD3]; linear_combination d3 ^ 2 * w3'
  have z : D1 + D2 + D3 = 0 := by rw [hD1, hD2, hD3]; exact wd
  have m1 : (D2 - D3) ^ 2 = (s * d2 + t * d3) ^ 2 := by
    have : D2 - D3 = -(t * w3) * (s * d2 + t * d3) := by rw [hD2, hD3, a2]; linear_combination (w3 * d3) * t1
    rw [this]; linear_combination (w3 ^ 2 * (s * d2 + t * d3) ^ 2) * t1 + (s * d2 + t * d3) ^ 2 * w3'
  have m2 : (D1 - D3) ^ 2 = (s' * d1 + t' * d3) ^ 2 := by
    have : D1 - D3 = -(t' * w3) * (s' * d1 + t' * d3) := by rw [hD1, hD3, a1]; linear_combination (w3 * d3) * t1'
    rw [this]; linear_combination (w3 ^ 2 * (s' * d1 + t' * d3) ^ 2) * t1' + (s' * d1 + t' * d3) ^ 2 * w3'
  rw [← m1] at k1; rw [← m2] at k2
  rw [← s1, ← s2, ← s3] at dd
  rw [← s1, ← s2, ← s3]
  refine ⟨w1', w2', ?_⟩
  have sol : ∀ {u : ℚ}, u ^ 2 = 0 ∨ u ^ 2 = 9 → u = 0 ∨ u = 3 ∨ u = -3 := fun {u} h => by
    rcases h with h | h
    · exact Or.inl (pow_eq_zero_iff two_ne_zero |>.1 h)
    · right; exact sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [h]; norm_num)
  rcases sol k1 with u | u | u <;> rcases sol k2 with v | v | v
  all_goals
    have x3 : D3 = -((D2 - D3) + (D1 - D3)) / 3 := by linarith
    rw [u, v] at x3
    have x2 : D2 = D3 + (D2 - D3) := by ring
    have x1 : D1 = D3 + (D1 - D3) := by ring
    rw [u] at x2; rw [v] at x1
    rw [x3] at x1 x2
    rw [x1, x2, x3] at dd ⊢
    first | (norm_num; done) | (exfalso; norm_num at dd; done)

/-- **Two perpendicular rays of label 1 and two `C` rays at 45 degrees to them**: in the coordinates of these rays their common normal `w` is a body diagonal and every `d` of squared
length 6 at a right angle to `w` has the absolute coordinates 1, 1, 2. -/
theorem diagonal {a1 a2 c1 c2 w d : Fin 3 → ℚ} (h11 : dq a1 a1 = 1) (h22 : dq a2 a2 = 1) (h12 : dq a1 a2 = 0) (c11 : dq c1 c1 = 2) (c22 : dq c2 c2 = 2) (ww : dq w w = 3)
    (dd : dq d d = 6) (o1 : dq a1 c1 = 0) (o2 : dq a2 c2 = 0) (w1 : dq w c1 = 0) (w2 : dq w c2 = 0) (wd : dq w d = 0) (s1 : dq c1 a2 ^ 2 = 1) (s2 : dq c2 a1 ^ 2 = 1)
    (k1 : dq d c1 ^ 2 = 0 ∨ dq d c1 ^ 2 = 9) (k2 : dq d c2 ^ 2 = 0 ∨ dq d c2 ^ 2 = 9) :
    dq a1 w ^ 2 = 1 ∧ dq a2 w ^ 2 = 1 ∧ (dq a1 d ^ 2 = 1 ∨ dq a1 d ^ 2 = 4) ∧ (dq a2 d ^ 2 = 1 ∨ dq a2 d ^ 2 = 4) ∧
      ∀ e, dq e e = 1 → dq e a1 = 0 → dq e a2 = 0 → dq e d ^ 2 = 1 ∨ dq e d ^ 2 = 4 := by
  obtain ⟨e3, he⟩ : ∃ e3, e3 = TwoPrimePentagons.cr a1 a2 := ⟨_, rfl⟩
  have g33 : dq e3 e3 = 1 := by rw [he, TwoPrimePentagons.cr_sq, h11, h22, h12]; norm_num
  have g13 : dq a1 e3 = 0 := by rw [he]; simp [TwoPrimePentagons.cr, dq]; ring
  have g23 : dq a2 e3 = 0 := by rw [he]; simp [TwoPrimePentagons.cr, dq]; ring
  let R : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![a1, a2, e3]
  have o : R * Rᵀ = 1 := by
    have c := fun x y => dq_comm x y
    ext i j
    have : (R * Rᵀ) i j = dq (![a1, a2, e3] i) (![a1, a2, e3] j) := by rw [mul_apply, Fin.sum_univ_three]; rfl
    rw [this]
    fin_cases i <;> fin_cases j <;> simp [h11, h22, h12, g33, g13, g23, c a2 a1, c e3 a1, c e3 a2]
  have P : ∀ u v, dq u v = dq a1 u * dq a1 v + dq a2 u * dq a2 v + dq e3 u * dq e3 v := fun u v => by
    rw [← dq_turn o u v]
    have f : ∀ u, R *ᵥ u = ![dq a1 u, dq a2 u, dq e3 u] := fun u => by
      funext k; rw [mulVec_apply]; fin_cases k <;> rfl
    rw [f, f]; simp [dq]
  have p11 := P c1 c1; have p22 := P c2 c2; have pww := P w w; have pdd := P d d; have pw1 := P w c1; have pw2 := P w c2; have pwd := P w d; have pd1 := P d c1; have pd2 := P d c2
  rw [dq_comm c1 a2] at s1; rw [dq_comm c2 a1] at s2
  rw [c11, o1] at p11; rw [c22, o2] at p22; rw [ww] at pww; rw [dd] at pdd; rw [w1, o1] at pw1; rw [w2, o2] at pw2; rw [wd] at pwd; rw [o1] at pd1; rw [o2] at pd2
  rw [pd1] at k1; rw [pd2] at k2
  obtain ⟨r1, r2, r3, r4, r5⟩ := diag_scalars (s := dq a2 c1) (t := dq e3 c1) (s' := dq a1 c2) (t' := dq e3 c2) (w1 := dq a1 w) (w2 := dq a2 w) (w3 := dq e3 w) (d1 := dq a1 d) (d2 := dq a2 d)
    (d3 := dq e3 d) s1 (by linarith) s2 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by rwa [show dq a2 c1 * dq a2 d + dq e3 c1 * dq e3 d = dq a1 d * 0 + dq a2 d * dq a2 c1 + dq e3 d * dq e3 c1 by ring])
    (by rwa [show dq a1 c2 * dq a1 d + dq e3 c2 * dq e3 d = dq a1 d * dq a1 c2 + dq a2 d * 0 + dq e3 d * dq e3 c2 by ring])
  refine ⟨r1, r2, r3, r4, fun e ee ea1 ea2 => ?_⟩
  have pe := P e e; have ped := P e d
  rw [ee, dq_comm a1 e, dq_comm a2 e, ea1, ea2] at pe
  rw [dq_comm a1 e, dq_comm a2 e, ea1, ea2] at ped
  have : dq e d ^ 2 = dq e3 d ^ 2 := by rw [ped]; linear_combination (-(dq e3 d ^ 2)) * pe
  rw [this]; exact r5

/-! ### The two contacts -/

section
variable {a : ℕ} {L : V → Lab} {y : V → Fin 3 → ℚ} (R : Rep x a L y) (hr : FiveClasses.RationalSquaredCosines x) (h4 : FiveClasses.turnRank x = 4)
include R hr h4

/-- **Section 2**: a `W` ray `w` with two `C` neighbours `c1`, `c2` that are at right angles to `a1`, `a2` in one `A` row.  Then `a1`, `a2` are at a right angle, and each of the `C` rays makes
45 degrees with the other `A` ray. -/
theorem contacts {a1 a2 c1 c2 w : V} (la1 : L a1 = .A) (la2 : L a2 = .A) (lc1 : L c1 = .C) (lc2 : L c2 = .C) (lw : L w = .W) (cc : c1 ≠ c2) (w1 : ⟪x w, x c1⟫_ℝ = 0)
    (w2 : ⟪x w, x c2⟫_ℝ = 0) (o1 : ⟪x a1, x c1⟫_ℝ = 0) (o2 : ⟪x a2, x c2⟫_ℝ = 0) (link : Link x (fun v => L v = .A) a1 a2) :
    ⟪x a1, x a2⟫_ℝ = 0 ∧ sqCos (x c1) (x a2) = 1 / 2 ∧ sqCos (x c2) (x a1) = 1 / 2 := by
  have hx := R.crit.1.isRays
  obtain ⟨A⟩ := exists_axes hx
  obtain ⟨q, hq, qa, q5, T⟩ := R.turns hr h4
  obtain ⟨O, hO⟩ := exists_over Nat.prime_three
  obtain ⟨P, hP⟩ := exists_over hq
  have T := T O P hO hP
  have S := T.setting hx A
  obtain ⟨-, G1, g1, g1'⟩ := frame_with hx o1
  obtain ⟨-, G2, g2, g2'⟩ := frame_with hx o2
  obtain ⟨wc1, K1, k1, k1'⟩ := frame_with hx w1
  obtain ⟨wc2, K2, k2, k2'⟩ := frame_with hx w2
  have col : ∀ {c}, L c = .C → (L c).IsCol := fun h => Or.inr h
  have near : (realSystem hx A).Rel P G1 G2 :=
    (realSystem hx A).rel_equiv.trans (S.q_col c1 G1 K1 g1' k1' (col lc1)) ((realSystem hx A).rel_equiv.trans (S.q_W w K1 K2 k1 k2 lw) (S.q_col c2 K2 G2 k2' g2' (col lc2)))
  have inner_symm : ∀ {u v}, ⟪x u, x v⟫_ℝ = 0 → ⟪x v, x u⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h
  have adj : ∀ {F : Frame (orthGraph x)} {u v}, u ∈ F → v ∈ F → u ≠ v → ⟪x u, x v⟫_ℝ = 0 := fun h k ne => (Frame.adj _ h k ne).2
  have ncc : ⟪x c1, x c2⟫_ℝ ≠ 0 := fun h => R.wcc w c1 c2 w1 w2 h lw lc1 lc2
  have ne : G1 ≠ G2 := by rintro rfl; exact ncc (adj g1' g2' cc)
  -- a ray of the row in a contact frame is the contact ray
  have only : ∀ {G : Frame (orthGraph x)} {a c u}, a ∈ G → c ∈ G → L a = .A → L c = .C → u ∈ G → (L u).IsRow → u = a := fun {G a c u} ha hc la lc hu ru => by
    by_contra n
    have t := (R.types a u (adj ha hu (Ne.symm n))).1 la
    have lu : L u = .A := by
      rcases t with t | t | t
      · exact t
      · rw [t] at ru; rcases ru with h | h | h <;> cases h
      · rw [t] at ru; rcases ru with h | h | h <;> cases h
    have ac : a ≠ c := fun e => by rw [e, lc] at la; cases la
    have uc : u ≠ c := fun e => by rw [e, lc] at lu; cases lu
    exact R.aac a u c (adj ha hu (Ne.symm n)) (adj ha hc ac) (adj hu hc uc) la lu lc
  have sd : ∀ v, L v = .A → side L v = true := fun v h => side_true.2 (Or.inl h)
  have rch : (sideGraph (inFrame x) (side L) true).Reachable (.inr G1) (.inr G2) :=
    (adj_side (sd _ la1) g1).symm.reachable.trans ((link.reach hx sd).trans (adj_side (mem := inFrame x) (sd _ la2) g2).reachable)
  obtain ⟨u, v, c⟩ := chain_of rch ne
  obtain ⟨n, g, wy⟩ := way_of_chain (Y := realSystem hx A) (O := P) (fun _ => side_true.1) c
  have add := S.row_add wy
  rw [dist_rel near] at add
  have lastV : v = a2 := only g2 g2' la2 lc2 wy.last.2 wy.last.1
  cases S.state wy with
  | big h _ => exact absurd add (ne_of_lt h)
  | after h => exact absurd add (ne_of_lt h)
  | single _ h _ =>
    -- one pivot would be a second common normal of the two `C` rays
    have ru : (L v).IsRow := wy.last.1
    have e1 : v = a1 := only g1 g1' la1 lc1 h ru
    have e2 : a1 = a2 := e1.symm.trans lastV
    have wa : w ≠ a1 := fun e => by rw [e, la1] at lw; cases lw
    exact (OneCut.noSquare_orthGraph hx w c1 a1 c2 wa cc ⟨wc1, w1⟩ ⟨fun e => (by rw [e, la1] at lc1; cases lc1), inner_symm o1⟩
      ⟨fun e => (by rw [← e, la1] at lc2; cases lc2), e2 ▸ o2⟩ ⟨wc2.symm, inner_symm w2⟩).elim
  | @double a' _ _ E _ h1 h2 h3 h5 h6 h7 h8 h9 h10 h11 =>
    have e1 : a' = a1 := only g1 g1' la1 lc1 h1 h7
    subst e1; subst lastV
    have ca : c1 ≠ a' := fun e => by rw [e, la1] at lc1; cases lc1
    have ca' : c2 ≠ v := fun e => by rw [e, la2] at lc2; cases lc2
    exact ⟨adj h3 h5 h6, T.q_A a' c1 v (turn_of_frames hx h8 h1 h3 g1' h5 ca h6.symm) la1 (cos_of_rel hx A g1' h5 h10),
      T.q_A v c2 a' (turn_of_frames hx h9.symm wy.last.2 h5 g2' h3 ca' h6) la2 (cos_of_rel hx A g2' h3 ((realSystem hx A).rel_equiv.symm h11))⟩

end

end ConnectedUnits
