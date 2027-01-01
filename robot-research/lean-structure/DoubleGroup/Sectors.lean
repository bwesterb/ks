import DoubleGroup.Setup

/-! # Closed right-angle sectors (064t section 3, 064v sections 4 and 6)

Since a sector may contain its ends, with one preferred end, several perturbations of the text are not needed. -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes PointsBack SecondInterior

namespace DoubleGroup

/-- `a` has nonzero product with `e` and a product of the same sign, or zero, with `f`. -/
def Sg (e f a : E) : Prop := (0 < ⟪e, a⟫_ℝ ∧ 0 ≤ ⟪f, a⟫_ℝ) ∨ (⟪e, a⟫_ℝ < 0 ∧ ⟪f, a⟫_ℝ ≤ 0)

theorem Sg.smul {e f a : E} {κ : ℝ} (κ0 : κ ≠ 0) (h1 : 0 < ⟪e, a⟫_ℝ) (h2 : 0 ≤ ⟪f, a⟫_ℝ) : Sg e f (κ • a) := by
  unfold Sg; rw [real_inner_smul_right, real_inner_smul_right]
  rcases lt_or_gt_of_ne κ0 with h | h
  · exact Or.inr ⟨mul_neg_of_neg_of_pos h h1, mul_nonpos_of_nonpos_of_nonneg h.le h2⟩
  · exact Or.inl ⟨mul_pos h h1, mul_nonneg h.le h2⟩

/-- The rays `q (σ i)` change, the others are kept, the axis `j` is added. -/
theorem sector {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {q : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ double q ax) {ι : Type} (σ : ι → Fin 5) {j : Fin 3}
    (hj : ∀ p, (∀ i, σ i ≠ p) → double p ≠ some j) {e f : ι → E} (e0 : ∀ i, e i ≠ 0) (f0 : ∀ i, f i ≠ 0) (ce : ∀ i, ⟪x (q (σ i)), e i⟫_ℝ = 0) (cf : ∀ i, ⟪x (q (σ i)), f i⟫_ℝ = 0) (ef : ∀ i, ⟪e i, f i⟫_ℝ = 0)
    (pre : ∀ i p, (∀ i, σ i ≠ p) → Sg (e i) (f i) (x (q p))) (prj : ∀ i, Sg (e i) (f i) (x (ax j)))
    (cross : ∀ i i', i ≠ i' → 0 < ⟪e i, e i'⟫_ℝ ∧ 0 ≤ ⟪e i, f i'⟫_ℝ ∧ 0 ≤ ⟪f i, e i'⟫_ℝ ∧ 0 ≤ ⟪f i, f i'⟫_ℝ) : False := by
  have hx := k.sys.rays
  let P : Set V := {a | (∃ p, (∀ i, σ i ≠ p) ∧ a = q p) ∨ a = ax j}
  have hP : NoRightAngle x P := by
    rintro _ (⟨p, hp, rfl⟩ | rfl) _ (⟨p', hp', rfl⟩ | rfl) n
    · exact k.non p p' fun e => n (by rw [e])
    · exact fun e => hj p hp ((k.block p j).1 e)
    · exact fun e => hj p' hp' ((k.block p' j).1 (isy e))
    · exact (n rfl).elim
  have offt := k.off double_two
  have off : ∀ i, q (σ i) ∉ P := by
    rintro i (⟨p, hp, e⟩ | e)
    · exact hp i (by_contra fun h => k.inj _ p h e)
    · exact offt _ (by rw [e]; exact k.mem j)
  refine k.refute double_two (sectors (c := fun i => q (σ i)) hx (fun i i' => ?_) hP off e0 f0 ce cf ef (fun i a ha => ?_) (fun i i' n => Or.inl (cross i i' n))) (fun n => ?_) (Or.inl ⟨j, Or.inr rfl⟩)
  · by_cases h : σ i = σ i'
    · rw [h]; exact (self_pos hx _).ne'
    · exact k.non _ _ h
  · rcases ha with ⟨p, hp, rfl⟩ | rfl
    · exact pre i p hp
    · exact prj i
  · by_cases h : ∃ i, σ i = n
    · obtain ⟨i, h⟩ := h; exact Or.inr ⟨i, by rw [h]⟩
    · exact Or.inl (Or.inl ⟨n, fun i e => h ⟨i, e⟩, rfl⟩)

/-- Four products between two sectors. -/
theorem four {a b c a' b' c' l m n l' m' n' : ℝ} (h1 : 0 < a * l + b * m + c * n) (h2 : 0 ≤ a * l' + b * m' + c * n') (h3 : 0 ≤ a' * l + b' * m + c' * n) (h4 : 0 ≤ a' * l' + b' * m' + c' * n') :
    0 < ⟪(!₂[a, b, c] : E), !₂[l, m, n]⟫_ℝ ∧ 0 ≤ ⟪(!₂[a, b, c] : E), !₂[l', m', n']⟫_ℝ ∧ 0 ≤ ⟪(!₂[a', b', c'] : E), !₂[l, m, n]⟫_ℝ ∧ 0 ≤ ⟪(!₂[a', b', c'] : E), !₂[l', m', n']⟫_ℝ := by
  rw [ip3, ip3, ip3, ip3]; exact ⟨h1, h2, h3, h4⟩

theorem sg3 {a b c a' b' c' l m n : ℝ} (h1 : 0 < a * l + b * m + c * n) (h2 : 0 ≤ a' * l + b' * m + c' * n) : Sg !₂[a, b, c] !₂[a', b', c'] !₂[l, m, n] := Or.inl (by rw [ip3, ip3]; exact ⟨h1, h2⟩)

theorem swap4 {e f e' f' : E} (h : 0 < ⟪e, e'⟫_ℝ ∧ 0 ≤ ⟪e, f'⟫_ℝ ∧ 0 ≤ ⟪f, e'⟫_ℝ ∧ 0 ≤ ⟪f, f'⟫_ℝ) : 0 < ⟪e', e⟫_ℝ ∧ 0 ≤ ⟪e', f⟫_ℝ ∧ 0 ≤ ⟪f', e⟫_ℝ ∧ 0 ≤ ⟪f', f⟫_ℝ := by
  rw [real_inner_comm e e', real_inner_comm f e', real_inner_comm e f', real_inner_comm f f']; exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩

/-- **`A`, `C` and `D` change**, `e₃` is added (064t section 3); `L` the end of the sector at `A`. -/
theorem Conf.acd {u v y z t s : ℝ} (h : Conf u v y z t s) (u0 : 0 < u) (v0 : 0 < v) (y0 : 0 < y) (z0 : 0 < z) (s0 : 0 < s) (st' : s < t) {L : ℝ} (L0 : 0 < L) (L1 : u * t ≤ L) (L2 : 1 + u ^ 2 ≤ L * v) (L3 : 1 + u ^ 2 ≤ L * (z - u * y))
    (hz : (y - s) * ((u + t * L) * (1 + s * t)) < z * ((1 + s ^ 2) * (1 + t ^ 2))) : False := by
  obtain ⟨V, x, F, t₀, q, ax, k, h0, h1, h2, h3, h4, ha⟩ := h
  obtain ⟨κ, κ0, hf⟩ := ha 2
  have t0 := s0.trans st'
  have m0 : 0 < 1 + t ^ 2 := by positivity
  have n0 : 0 < 1 + s ^ 2 := by positivity
  have H0 : 0 < 1 + u ^ 2 := by positivity
  obtain ⟨R, hR⟩ : ∃ R, R = u + t * L := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  have w0 : 0 < 1 + s * t := by positivity
  rw [← hR] at hz
  have ts := sub_pos.2 st'
  -- the second comparison of `A` with the two sectors
  have a1 : R * (t * (1 + u ^ 2) - u * L) ≤ L * (1 + t ^ 2) := by rw [hR]; have := mul_nonneg (sub_nonneg.2 L1) (by positivity : 0 ≤ 1 + u ^ 2 + u * t * L); linarith
  have a2 : R * (1 + s * t) * (s * (1 + u ^ 2) - u * L) ≤ L * ((1 + t ^ 2) * (1 + s ^ 2)) := by
    have b1 := mul_le_mul_of_nonneg_right a1 n0.le
    have b2 := mul_nonneg R0.le (mul_nonneg ts.le (by positivity : 0 ≤ 1 + u ^ 2 + s * u * L)); linarith
  have a3 : t ≤ v * R := by rw [hR]; have := mul_le_mul_of_nonneg_left L2 t0.le; have := mul_pos u0 v0; have := mul_nonneg t0.le (sq_nonneg u); linarith
  have Ly : 1 ≤ L * z := by have := mul_pos L0 (mul_pos u0 y0); have := sq_nonneg u; linarith
  have a4 : t ≤ z * R := by rw [hR]; have := mul_le_mul_of_nonneg_left Ly t0.le; have := mul_pos u0 z0; linarith
  have g1 : s * (1 + t ^ 2) ≤ t * (1 + s * t) := by linarith
  refine sector k ![0, 2, 3] (j := 2) (by decide) (e := ![!₂[L, -u, 1], !₂[t * R, -R, 1 + t ^ 2], !₂[s * (R * (1 + s * t)), -(R * (1 + s * t)), (1 + t ^ 2) * (1 + s ^ 2)]])
    (f := ![!₂[-(1 + u ^ 2), -(u * L), L], !₂[-t, 1, R], !₂[-(s * (1 + t ^ 2)), 1 + t ^ 2, R * (1 + s * t)]]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · exact nz (Or.inl L0.ne')
    · exact nz (Or.inr (Or.inr m0.ne'))
    · exact nz (Or.inr (Or.inr (mul_pos m0 n0).ne'))
  · intro i; fin_cases i
    · exact nz (Or.inr (Or.inr L0.ne'))
    · exact nz (Or.inr (Or.inr R0.ne'))
    · exact nz (Or.inr (Or.inl m0.ne'))
  · intro i; fin_cases i
    · change ⟪x (q 0), !₂[_, _, _]⟫_ℝ = 0; rw [h0, ip3]; ring
    · change ⟪x (q 2), !₂[_, _, _]⟫_ℝ = 0; rw [h2, ip3]; ring
    · change ⟪x (q 3), !₂[_, _, _]⟫_ℝ = 0; rw [h3, ip3]; ring
  · intro i; fin_cases i
    · change ⟪x (q 0), !₂[_, _, _]⟫_ℝ = 0; rw [h0, ip3]; ring
    · change ⟪x (q 2), !₂[_, _, _]⟫_ℝ = 0; rw [h2, ip3]; ring
    · change ⟪x (q 3), !₂[_, _, _]⟫_ℝ = 0; rw [h3, ip3]; ring
  · intro i; fin_cases i <;> (change ⟪(!₂[_, _, _] : E), !₂[_, _, _]⟫_ℝ = 0; rw [ip3]; ring)
  · intro i p hp
    have p3 : p = 1 ∨ p = 4 := (by decide : ∀ p : Fin 5, (∀ i, (![0, 2, 3] : Fin 3 → Fin 5) i ≠ p) → p = 1 ∨ p = 4) p hp
    have r1 : 0 < R * (1 + s * t) := by positivity
    rcases p3 with rfl | rfl <;> fin_cases i
    · rw [h1]; exact sg3 (by linarith) (by linarith)
    · rw [h1]; exact sg3 (by have := mul_pos t0 R0; have := mul_pos m0 v0; linarith) (by linarith)
    · rw [h1]; refine sg3 (by have := mul_pos s0 r1; have := mul_pos (mul_pos m0 n0) v0; linarith) ?_
      have := mul_le_mul_of_nonneg_right a3 w0.le; linarith
    · rw [h4]; exact sg3 (by have := pos_of_mul_pos_right (H0.trans_le L3) L0.le; linarith) (by linarith)
    · rw [h4]; refine sg3 ?_ (by linarith)
      -- at `t` the comparison follows from the one at `s`
      have q1 : (y - t) * R < z * (1 + t ^ 2) := by
        rcases le_or_gt y t with c | c
        · have := mul_nonneg (sub_nonneg.2 c) R0.le; have := mul_pos z0 m0; linarith
        · refine lt_of_mul_lt_mul_right (?_ : _ * (1 + s ^ 2) < _ * (1 + s ^ 2)) n0.le
          have i1 : (y - t) * (1 + s ^ 2) ≤ (y - s) * (1 + s * t) := by
            have := mul_nonneg ts.le w0.le; have := mul_nonneg (mul_nonneg (sub_nonneg.2 c.le) s0.le) ts.le; linarith
          have := mul_le_mul_of_nonneg_right i1 R0.le; linarith
      linarith
    · rw [h4]; refine sg3 (by linarith) ?_
      have := mul_le_mul_of_nonneg_right a4 w0.le; have := mul_pos m0 y0; linarith
  · intro i; rw [hf]; change Sg _ _ (κ • (!₂[0, 0, 1] : E))
    have r1 : 0 < R * (1 + s * t) := by positivity
    have mn := mul_pos m0 n0
    fin_cases i
    · refine Sg.smul κ0 ?_ ?_
      · change 0 < ⟪(!₂[_, _, _] : E), _⟫_ℝ; rw [ip3]; linarith
      · change 0 ≤ ⟪(!₂[_, _, _] : E), _⟫_ℝ; rw [ip3]; linarith
    · refine Sg.smul κ0 ?_ ?_
      · change 0 < ⟪(!₂[_, _, _] : E), _⟫_ℝ; rw [ip3]; linarith
      · change 0 ≤ ⟪(!₂[_, _, _] : E), _⟫_ℝ; rw [ip3]; linarith
    · refine Sg.smul κ0 ?_ ?_
      · change 0 < ⟪(!₂[_, _, _] : E), _⟫_ℝ; rw [ip3]; linarith
      · change 0 ≤ ⟪(!₂[_, _, _] : E), _⟫_ℝ; rw [ip3]; linarith
  · have p1 : 0 < L * (t * R) + u * R + (1 + t ^ 2) := by positivity
    have p2 : 0 < (1 + u ^ 2) * t + L * (t * L) := by positivity
    have p3 : 0 < L * (s * (R * (1 + s * t))) + u * (R * (1 + s * t)) + (1 + t ^ 2) * (1 + s ^ 2) := by positivity
    have p4 : 0 < (1 + u ^ 2) * (s * (1 + t ^ 2)) + L * (s * L * (1 + t ^ 2)) := by positivity
    have p5 : 0 < t * R * (s * (R * (1 + s * t))) + R * (R * (1 + s * t)) + (1 + t ^ 2) * ((1 + t ^ 2) * (1 + s ^ 2)) := by positivity
    have p6 : 0 < t * (s * (1 + t ^ 2)) + (1 + t ^ 2) + R * (R * (1 + s * t)) := by positivity
    have q1 := mul_nonneg ts.le (sub_nonneg.2 L1)
    have q2 := mul_nonneg ts.le (mul_nonneg u0.le t0.le)
    have q3 := mul_nonneg L0.le (mul_nonneg ts.le (sub_nonneg.2 L1))
    have q4 := mul_nonneg R0.le (sq_nonneg (t - s))
    have c01 := four (a := L) (b := -u) (c := 1) (a' := -(1 + u ^ 2)) (b' := -(u * L)) (c' := L) (l := t * R) (m := -R) (n := 1 + t ^ 2) (l' := -t) (m' := 1) (n' := R)
      (by linarith) (by rw [hR]; linarith) (by linarith) (by rw [hR]; linarith)
    have c02 := four (a := L) (b := -u) (c := 1) (a' := -(1 + u ^ 2)) (b' := -(u * L)) (c' := L) (l := s * (R * (1 + s * t))) (m := -(R * (1 + s * t))) (n := (1 + t ^ 2) * (1 + s ^ 2)) (l' := -(s * (1 + t ^ 2))) (m' := 1 + t ^ 2) (n' := R * (1 + s * t))
      (by linarith) (by rw [hR]; linarith) (by linarith) (by rw [hR]; linarith)
    have c12 := four (a := t * R) (b := -R) (c := 1 + t ^ 2) (a' := -t) (b' := 1) (c' := R) (l := s * (R * (1 + s * t))) (m := -(R * (1 + s * t))) (n := (1 + t ^ 2) * (1 + s ^ 2)) (l' := -(s * (1 + t ^ 2))) (m' := 1 + t ^ 2) (n' := R * (1 + s * t))
      (by linarith) (by linarith) (by linarith) (by linarith)
    intro i i' n
    fin_cases i <;> fin_cases i' <;> first | exact (n rfl).elim | exact c01 | exact c02 | exact c12 | exact swap4 c01 | exact swap4 c02 | exact swap4 c12

/-- **`A`, `B` and `E` change**, `e₁` is added (064r section 2); all parameters positive. -/
theorem Conf.abe {u v y z t s : ℝ} (h : Conf u v y z t s) (u0 : 0 < u) (v0 : 0 < v) (y0 : 0 < y) (z0 : 0 < z) (t0 : 0 < t) (s0 : 0 < s) (g : u * y ≤ z) (r : v * z < y ^ 2 + z ^ 2)
    (ht : y * (1 + v ^ 2) * t < v * (v * (y ^ 2 + z ^ 2) + z)) (hs : y * (1 + v ^ 2) * s < v * (v * (y ^ 2 + z ^ 2) + z)) : False := by
  obtain ⟨V, x, F, t₀, q, ax, k, h0, h1, h2, h3, h4, ha⟩ := h
  obtain ⟨κ, κ0, hf⟩ := ha 0
  have J0 : 0 < 1 + v ^ 2 := by positivity
  obtain ⟨R, hR⟩ : ∃ R, R = y ^ 2 + z ^ 2 := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  rw [← hR] at r ht hs
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = v * R + z := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; positivity
  rw [← hQ] at ht hs
  have qz : (1 + v ^ 2) * z ≤ Q := by rw [hQ]; have := mul_lt_mul_of_pos_left r v0; linarith
  have qu : u * (y * (1 + v ^ 2)) ≤ Q := by have := mul_le_mul_of_nonneg_right g J0.le; linarith
  have vQ : v * Q < (1 + v ^ 2) * R := by rw [hQ]; linarith
  have Rt : ∀ t, y * (1 + v ^ 2) * t < v * Q → y * t < R := fun t h => by
    have := h.trans vQ; exact lt_of_mul_lt_mul_left (by linarith : (1 + v ^ 2) * (y * t) < _) J0.le
  have r1 := Rt t ht; have r2 := Rt s hs
  have p1 := mul_pos v0 Q0; have p2 := mul_pos y0 v0; have p3 := mul_pos Q0 t0; have p4 := mul_pos Q0 s0
  refine sector k ![0, 1, 4] (j := 0) (by decide) (e := ![!₂[1, 0, 0], !₂[v * Q, -(y * (1 + v ^ 2)), -Q], !₂[R, -y, -z]])
    (f := ![!₂[0, u, -1], !₂[y * v, Q, -y], !₂[0, z, -y]]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · exact nz (Or.inl one_ne_zero)
    · exact nz (Or.inl p1.ne')
    · exact nz (Or.inl R0.ne')
  · intro i; fin_cases i
    · exact nz (Or.inr (Or.inl u0.ne'))
    · exact nz (Or.inl p2.ne')
    · exact nz (Or.inr (Or.inl z0.ne'))
  · intro i; fin_cases i
    · change ⟪x (q 0), !₂[_, _, _]⟫_ℝ = 0; rw [h0, ip3]; ring
    · change ⟪x (q 1), !₂[_, _, _]⟫_ℝ = 0; rw [h1, ip3]; ring
    · change ⟪x (q 4), !₂[_, _, _]⟫_ℝ = 0; rw [h4, ip3, hR]; ring
  · intro i; fin_cases i
    · change ⟪x (q 0), !₂[_, _, _]⟫_ℝ = 0; rw [h0, ip3]; ring
    · change ⟪x (q 1), !₂[_, _, _]⟫_ℝ = 0; rw [h1, ip3]; ring
    · change ⟪x (q 4), !₂[_, _, _]⟫_ℝ = 0; rw [h4, ip3]; ring
  · intro i; fin_cases i <;> (change ⟪(!₂[_, _, _] : E), !₂[_, _, _]⟫_ℝ = 0; rw [ip3]; ring)
  · intro i p hp
    have p3 : p = 2 ∨ p = 3 := (by decide : ∀ p : Fin 5, (∀ i, (![0, 1, 4] : Fin 3 → Fin 5) i ≠ p) → p = 2 ∨ p = 3) p hp
    have q1 := mul_pos u0 t0; have q2 := mul_pos u0 s0; have q3 := mul_pos z0 t0; have q4 := mul_pos z0 s0
    rcases p3 with rfl | rfl <;> fin_cases i
    · rw [h2]; exact sg3 (by linarith) (by linarith)
    · rw [h2]; exact sg3 (by linarith) (by linarith)
    · rw [h2]; exact sg3 (by linarith) (by linarith)
    · rw [h3]; exact sg3 (by linarith) (by linarith)
    · rw [h3]; exact sg3 (by linarith) (by linarith)
    · rw [h3]; exact sg3 (by linarith) (by linarith)
  · intro i; rw [hf]; change Sg _ _ (κ • (!₂[1, 0, 0] : E))
    fin_cases i
    · refine Sg.smul κ0 ?_ ?_
      · change 0 < ⟪(!₂[_, _, _] : E), _⟫_ℝ; rw [ip3]; linarith
      · change 0 ≤ ⟪(!₂[_, _, _] : E), _⟫_ℝ; rw [ip3]; linarith
    · refine Sg.smul κ0 ?_ ?_
      · change 0 < ⟪(!₂[_, _, _] : E), _⟫_ℝ; rw [ip3]; linarith
      · change 0 ≤ ⟪(!₂[_, _, _] : E), _⟫_ℝ; rw [ip3]; linarith
    · refine Sg.smul κ0 ?_ ?_
      · change 0 < ⟪(!₂[_, _, _] : E), _⟫_ℝ; rw [ip3]; linarith
      · change 0 ≤ ⟪(!₂[_, _, _] : E), _⟫_ℝ; rw [ip3]; linarith
  · have a1 := mul_pos u0 Q0; have a2 := mul_pos u0 z0; have a3 := mul_pos z0 Q0; have a4 := mul_pos p1 R0
    have a5 : 0 < y * (1 + v ^ 2) * y := by positivity
    have a6 := mul_pos y0 y0
    have b1 := mul_le_mul_of_nonneg_left qz y0.le
    have c01 := four (a := 1) (b := 0) (c := 0) (a' := 0) (b' := u) (c' := -1) (l := v * Q) (m := -(y * (1 + v ^ 2))) (n := -Q) (l' := y * v) (m' := Q) (n' := -y) (by linarith) (by linarith) (by linarith) (by linarith)
    have c02 := four (a := 1) (b := 0) (c := 0) (a' := 0) (b' := u) (c' := -1) (l := R) (m := -y) (n := -z) (l' := 0) (m' := z) (n' := -y) (by linarith) (by linarith) (by linarith) (by linarith)
    have c12 := four (a := v * Q) (b := -(y * (1 + v ^ 2))) (c := -Q) (a' := y * v) (b' := Q) (c' := -y) (l := R) (m := -y) (n := -z) (l' := 0) (m' := z) (n' := -y)
      (by linarith) (by linarith) (by rw [hQ]; linarith) (by linarith)
    intro i i' n
    fin_cases i <;> fin_cases i' <;> first | exact (n rfl).elim | exact c01 | exact c02 | exact c12 | exact swap4 c01 | exact swap4 c02 | exact swap4 c12

/-- **`A` and `E` change**, `e₁` is added (064v section 4, first case): `y = t`, `u t z = 1 + u² + u² t²`, `v t ≤ u`. -/
theorem Conf.ae {u v z t d : ℝ} (h : Conf u v t z t (-d)) (u0 : 0 < u) (v0 : 0 < v) (z0 : 0 < z) (t0 : 0 < t) (d0 : 0 < d) (dt : d * t < 1) (e : u * t * z = 1 + u ^ 2 + u ^ 2 * t ^ 2) (w : v * t ≤ u) : False := by
  obtain ⟨V, x, F, t₀, q, ax, k, h0, h1, h2, h3, h4, ha⟩ := h
  obtain ⟨κ, κ0, hf⟩ := ha 0
  have ut := mul_pos u0 t0; have uv := mul_pos u0 v0; have tz := mul_pos t0 z0; have uz := mul_pos u0 z0
  have H0 : 0 < (1 + u ^ 2) * t := by positivity
  have u2d : 0 < u ^ 2 * d := by positivity
  have a1 : 0 < u * (1 - d * t) := mul_pos u0 (by linarith)
  have a2 : 0 < z * (1 - d * t) := mul_pos z0 (by linarith)
  have a3 : 0 < t ^ 2 * z := by positivity
  have a4 : 0 < u * t ^ 2 := by positivity
  have a5 : 0 < t * z - u * (1 + t ^ 2) := pos_of_mul_pos_right (by linarith : 0 < u * (t * z - u * (1 + t ^ 2))) u0.le
  have a6 : 0 < z - (1 + t ^ 2) * v := by
    refine pos_of_mul_pos_right (?_ : 0 < t * (z - (1 + t ^ 2) * v)) t0.le
    have := mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 1 + t ^ 2); linarith
  have a7 : 0 < t * (1 + t ^ 2) := by positivity
  have a8 : 0 < (1 + u ^ 2) * t * t := by positivity
  have a9 : 0 < u * t ^ 2 * z := by positivity
  have b1 := sq_nonneg u
  refine sector k ![0, 4] (j := 0) (by decide) (e := ![!₂[(1 + u ^ 2) * t, -(u ^ 2), u], !₂[z, t * z, -(1 + t ^ 2)]])
    (f := ![!₂[u, u * t, -t], !₂[t, -1, 0]]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · exact nz (Or.inl H0.ne')
    · exact nz (Or.inl z0.ne')
  · intro i; fin_cases i
    · exact nz (Or.inl u0.ne')
    · exact nz (Or.inl t0.ne')
  · intro i; fin_cases i
    · change ⟪x (q 0), !₂[_, _, _]⟫_ℝ = 0; rw [h0, ip3]; first | ring1 | linarith
    · change ⟪x (q 4), !₂[_, _, _]⟫_ℝ = 0; rw [h4, ip3]; first | ring1 | linarith
  · intro i; fin_cases i
    · change ⟪x (q 0), !₂[_, _, _]⟫_ℝ = 0; rw [h0, ip3]; first | ring1 | linarith
    · change ⟪x (q 4), !₂[_, _, _]⟫_ℝ = 0; rw [h4, ip3]; first | ring1 | linarith
  · intro i; fin_cases i <;> (change ⟪(!₂[_, _, _] : E), !₂[_, _, _]⟫_ℝ = 0; rw [ip3]; first | ring1 | linarith)
  · intro i p hp
    have p3 : p = 1 ∨ p = 2 ∨ p = 3 := (by decide : ∀ p : Fin 5, (∀ i, (![0, 4] : Fin 2 → Fin 5) i ≠ p) → p = 1 ∨ p = 2 ∨ p = 3) p hp
    rcases p3 with rfl | rfl | rfl <;> fin_cases i
    · rw [h1]; exact sg3 (by linarith) (by linarith)
    · rw [h1]; exact sg3 (by linarith) (by linarith)
    · rw [h2]; exact sg3 (by linarith) (by linarith)
    · rw [h2]; exact sg3 (by linarith) (by linarith)
    · rw [h3]; exact sg3 (by linarith) (by linarith)
    · rw [h3]; exact sg3 (by linarith) (by linarith)
  · intro i; rw [hf]; change Sg _ _ (κ • (!₂[1, 0, 0] : E))
    fin_cases i
    · refine Sg.smul κ0 ?_ ?_
      · change 0 < ⟪(!₂[_, _, _] : E), _⟫_ℝ; rw [ip3]; linarith
      · change 0 ≤ ⟪(!₂[_, _, _] : E), _⟫_ℝ; rw [ip3]; linarith
    · refine Sg.smul κ0 ?_ ?_
      · change 0 < ⟪(!₂[_, _, _] : E), _⟫_ℝ; rw [ip3]; linarith
      · change 0 ≤ ⟪(!₂[_, _, _] : E), _⟫_ℝ; rw [ip3]; linarith
  · have _u := κ0
    have c01 := four (a := (1 + u ^ 2) * t) (b := -(u ^ 2)) (c := u) (a' := u) (b' := u * t) (c' := -t) (l := z) (m := t * z) (n := -(1 + t ^ 2)) (l' := t) (m' := -1) (n' := 0)
      (by linarith) (by linarith) (by linarith) (by linarith)
    intro i i' n
    fin_cases i <;> fin_cases i' <;> first | exact (n rfl).elim | exact c01 | exact swap4 c01

/-- **`A`, `E` and `C` change**, `e₁` is added (064v section 4, second case): `u v (1 + t²) ≤ t`. -/
theorem Conf.aec {u v z t d : ℝ} (h : Conf u v t z t (-d)) (u0 : 0 < u) (v0 : 0 < v) (z0 : 0 < z) (t0 : 0 < t) (d0 : 0 < d) (dt : d * t < 1) (e : u * t * z = 1 + u ^ 2 + u ^ 2 * t ^ 2) (w : u * v * (1 + t ^ 2) ≤ t) : False := by
  obtain ⟨V, x, F, t₀, q, ax, k, h0, h1, h2, h3, h4, ha⟩ := h
  obtain ⟨κ, κ0, hf⟩ := ha 0
  obtain ⟨K, hK⟩ : ∃ K, K = 1 + t ^ 2 + z ^ 2 := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  have ut := mul_pos u0 t0; have ud := mul_pos u0 d0; have uv := mul_pos u0 v0
  have H0 : 0 < 1 + u ^ 2 := by positivity
  have a1 : 0 < K * (u * t) - z := by
    have i1 : 0 < (1 + t ^ 2) * (u * t) := by positivity
    have i2 : 0 < z * (u ^ 2 + u ^ 2 * t ^ 2) := by positivity
    have i3 : K * (u * t) - z = (1 + t ^ 2) * (u * t) + z * (u * t * z - 1) := by rw [hK]; ring
    rw [i3, e]; linarith
  have a2 : u * v * t ≤ 1 := by
    refine le_of_mul_le_mul_right (?_ : _ * (1 + t ^ 2) ≤ _ * (1 + t ^ 2)) (by positivity)
    have := mul_le_mul_of_nonneg_right w t0.le; linarith
  have a3 : 0 < u ^ 2 * (1 - d * t) := mul_pos (by positivity) (by linarith)
  have a4 : 0 < v * (1 + t ^ 2) := by positivity
  have a5 : 0 < d * (K * u + z * t) := by positivity
  have a6 : 0 < u * t * (u * t) + u * u := by positivity
  have a7 : 0 < (K * (u * t) - z) * (u * t) + (K * u + z * t) * u + (1 + t ^ 2) := by
    have i1 : 0 < (1 + t ^ 2) * (1 + u ^ 2 * (1 + t ^ 2)) + z ^ 2 * (u ^ 2 * (1 + t ^ 2)) := by positivity
    have i2 : (K * (u * t) - z) * (u * t) + (K * u + z * t) * u + (1 + t ^ 2) = (1 + t ^ 2) * (1 + u ^ 2 * (1 + t ^ 2)) + z ^ 2 * (u ^ 2 * (1 + t ^ 2)) := by rw [hK]; ring
    rw [i2]; exact i1
  have a8 : (K * (u * t) - z) * t + (K * u + z * t) - (1 + t ^ 2) * (u * (1 + t ^ 2)) = u * (1 + t ^ 2) * z ^ 2 := by rw [hK]; ring
  have a9 : 0 < u * (1 + t ^ 2) * z ^ 2 := by positivity
  have b1 : (1 + u ^ 2) * (K * (u * t) - z) - t * u ^ 2 * (K * u + z * t) - t * u * (1 + t ^ 2) = 0 := by rw [hK]; linear_combination z * e
  have b2 : 0 < t * u * (u * (1 + t ^ 2)) := by positivity
  have b5 := sq_nonneg u
  have b3 : K * (u * t) - z + t * -(K * u + z * t) + z * (1 + t ^ 2) = 0 := by ring
  have b4 : 0 < (1 + u ^ 2) * (1 + u ^ 2) + t * u ^ 2 * (t * u ^ 2) + t * u * (t * u) := by positivity
  refine sector k ![0, 4, 2] (j := 0) (by decide) (e := ![!₂[u * t, -u, 1], !₂[K * (u * t) - z, -(K * u + z * t), 1 + t ^ 2], !₂[u * t, -u, 1]])
    (f := ![!₂[(1 + u ^ 2), t * u ^ 2, -(t * u)], !₂[(1 + u ^ 2), t * u ^ 2, -(t * u)], !₂[t, -1, -(u * (1 + t ^ 2))]]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · exact nz (Or.inl ut.ne')
    · exact nz (Or.inl a1.ne')
    · exact nz (Or.inl ut.ne')
  · intro i; fin_cases i
    · exact nz (Or.inl H0.ne')
    · exact nz (Or.inl H0.ne')
    · exact nz (Or.inl t0.ne')
  · intro i; fin_cases i
    · change ⟪x (q 0), !₂[_, _, _]⟫_ℝ = 0; rw [h0, ip3]; first | ring1 | linarith
    · change ⟪x (q 4), !₂[_, _, _]⟫_ℝ = 0; rw [h4, ip3]; first | ring1 | linarith
    · change ⟪x (q 2), !₂[_, _, _]⟫_ℝ = 0; rw [h2, ip3]; first | ring1 | linarith
  · intro i; fin_cases i
    · change ⟪x (q 0), !₂[_, _, _]⟫_ℝ = 0; rw [h0, ip3]; first | ring1 | linarith
    · change ⟪x (q 4), !₂[_, _, _]⟫_ℝ = 0; rw [h4, ip3]; first | ring1 | linarith
    · change ⟪x (q 2), !₂[_, _, _]⟫_ℝ = 0; rw [h2, ip3]; first | ring1 | linarith
  · intro i; fin_cases i <;> (change ⟪(!₂[_, _, _] : E), !₂[_, _, _]⟫_ℝ = 0; rw [ip3]; first | ring1 | linarith)
  · intro i p hp
    have p3 : p = 1 ∨ p = 3 := (by decide : ∀ p : Fin 5, (∀ i, (![0, 4, 2] : Fin 3 → Fin 5) i ≠ p) → p = 1 ∨ p = 3) p hp
    rcases p3 with rfl | rfl <;> fin_cases i
    · rw [h1]; exact sg3 (by linarith) (by linarith)
    · rw [h1]; exact sg3 (by linarith) (by linarith)
    · rw [h1]; exact sg3 (by linarith) (by linarith)
    · rw [h3]; exact sg3 (by linarith) (by linarith)
    · rw [h3]; exact sg3 (by linarith) (by linarith)
    · rw [h3]; exact sg3 (by linarith) (by linarith)
  · intro i; rw [hf]; change Sg _ _ (κ • (!₂[1, 0, 0] : E))
    fin_cases i
    · refine Sg.smul κ0 ?_ ?_
      · change 0 < ⟪(!₂[_, _, _] : E), _⟫_ℝ; rw [ip3]; linarith
      · change 0 ≤ ⟪(!₂[_, _, _] : E), _⟫_ℝ; rw [ip3]; linarith
    · refine Sg.smul κ0 ?_ ?_
      · change 0 < ⟪(!₂[_, _, _] : E), _⟫_ℝ; rw [ip3]; linarith
      · change 0 ≤ ⟪(!₂[_, _, _] : E), _⟫_ℝ; rw [ip3]; linarith
    · refine Sg.smul κ0 ?_ ?_
      · change 0 < ⟪(!₂[_, _, _] : E), _⟫_ℝ; rw [ip3]; linarith
      · change 0 ≤ ⟪(!₂[_, _, _] : E), _⟫_ℝ; rw [ip3]; linarith
  · have _u := κ0
    have c01 := four (a := u * t) (b := -u) (c := 1) (a' := (1 + u ^ 2)) (b' := t * u ^ 2) (c' := -(t * u)) (l := K * (u * t) - z) (m := -(K * u + z * t)) (n := 1 + t ^ 2) (l' := (1 + u ^ 2)) (m' := t * u ^ 2) (n' := -(t * u))
      (by linarith) (by linarith) (by linarith) (by linarith)
    have c02 := four (a := u * t) (b := -u) (c := 1) (a' := (1 + u ^ 2)) (b' := t * u ^ 2) (c' := -(t * u)) (l := u * t) (m := -u) (n := 1) (l' := t) (m' := -1) (n' := -(u * (1 + t ^ 2)))
      (by linarith) (by linarith) (by linarith) (by linarith)
    have c12 := four (a := K * (u * t) - z) (b := -(K * u + z * t)) (c := 1 + t ^ 2) (a' := (1 + u ^ 2)) (b' := t * u ^ 2) (c' := -(t * u)) (l := u * t) (m := -u) (n := 1) (l' := t) (m' := -1) (n' := -(u * (1 + t ^ 2)))
      (by linarith) (by linarith) (by linarith) (by linarith)
    intro i i' n
    fin_cases i <;> fin_cases i' <;> first | exact (n rfl).elim | exact c01 | exact swap4 c01 | exact c02 | exact swap4 c02 | exact c12 | exact swap4 c12

/-- **`A`, `B` and the blocker with parameter `-d` change**, `e₁` is added (064v section 6); `L`, `N`, `M` the ends of the three sectors. -/
theorem Conf.abd {u v y z t d : ℝ} (h : Conf u v y z t (-d)) (u0 : 0 < u) (v0 : 0 < v) (y0 : 0 < y) (z0 : 0 < z) (t0 : 0 < t) (d0 : 0 < d) (zu : z < u * y) (zv : z < v) (yt : y ≤ t) (W : v * y ≤ t * (v - z))
    {L N M : ℝ} (L0 : 0 < L) (N0 : 0 < N) (M0 : 0 < M) (c1 : u * t < (1 + u ^ 2) * L) (c2 : (1 + v ^ 2) * t < v * N) (c3 : (1 + d ^ 2) * z ≤ (d + y) * M) (c4 : u * N + 1 ≤ (1 + u ^ 2) * L * v) (c5 : u * L * (1 + v ^ 2) ≤ N * (v + L))
    (c6 : u * M + (1 + d ^ 2) ≤ (1 + u ^ 2) * L * d * M) (c7 : L * (M - u) ≤ d) (c8 : 1 + v ^ 2 + N * M < v * N * d) : False := by
  obtain ⟨V, x, F, t₀, q, ax, k, h0, h1, h2, h3, h4, ha⟩ := h
  obtain ⟨κ, κ0, hf⟩ := ha 0
  have J0 : 0 < 1 + v ^ 2 := by positivity
  have n0 : 0 < 1 + d ^ 2 := by positivity
  have H0 : 0 < (1 + u ^ 2) * L := by positivity
  have vN := mul_pos v0 N0; have dM := mul_pos d0 M0; have tM := mul_pos t0 M0
  have a1 := mul_le_mul_of_nonneg_left yt u0.le
  have a2 := mul_pos L0 (sub_pos.2 zu)
  have a3 : 0 < u * L * t := by positivity
  have a4 := mul_pos N0 t0
  have a5 := mul_pos N0 y0
  have a6 := mul_pos M0 z0
  have a7 : 0 < v * N - (1 + v ^ 2) * y - N * z := by
    refine pos_of_mul_pos_right (?_ : 0 < v * (v * N - (1 + v ^ 2) * y - N * z)) v0.le
    have i1 := mul_lt_mul_of_pos_right c2 (sub_pos.2 zv); have i2 := mul_le_mul_of_nonneg_left W J0.le; linarith
  have a8 := mul_le_mul_of_nonneg_left c4 N0.le
  have a9 : 0 < u * N * N + u * (1 + v ^ 2) := by positivity
  have b1 : 0 < u * L * N := by positivity
  have b2 : 0 < (1 + u ^ 2) * L * d - u + M := by
    have : u < (1 + u ^ 2) * L * d := lt_of_mul_lt_mul_right (by linarith : u * M < (1 + u ^ 2) * L * d * M) M0.le
    linarith
  have b3 : 0 < u * L * M + L * (1 + d ^ 2) := by positivity
  have b4 := mul_lt_mul_of_pos_right c8 M0
  have b5 : 0 < N * M * M + N * (1 + d ^ 2) := by positivity
  have b6 : M < v * d := lt_of_mul_lt_mul_left (by linarith : N * M < N * (v * d)) N0.le
  have b7 : 0 < v * d * M + N * M := by positivity
  refine sector k ![0, 1, 3] (j := 0) (by decide) (e := ![!₂[(1 + u ^ 2) * L, -u, 1], !₂[v * N, -(1 + v ^ 2), -N], !₂[d, 1, M]])
    (f := ![!₂[1, u * L, -L], !₂[v, N, -1], !₂[d * M, M, -(1 + d ^ 2)]]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · exact nz (Or.inl H0.ne')
    · exact nz (Or.inl vN.ne')
    · exact nz (Or.inl d0.ne')
  · intro i; fin_cases i
    · exact nz (Or.inl one_ne_zero)
    · exact nz (Or.inl v0.ne')
    · exact nz (Or.inl dM.ne')
  · intro i; fin_cases i
    · change ⟪x (q 0), !₂[_, _, _]⟫_ℝ = 0; rw [h0, ip3]; first | ring1 | linarith
    · change ⟪x (q 1), !₂[_, _, _]⟫_ℝ = 0; rw [h1, ip3]; first | ring1 | linarith
    · change ⟪x (q 3), !₂[_, _, _]⟫_ℝ = 0; rw [h3, ip3]; first | ring1 | linarith
  · intro i; fin_cases i
    · change ⟪x (q 0), !₂[_, _, _]⟫_ℝ = 0; rw [h0, ip3]; first | ring1 | linarith
    · change ⟪x (q 1), !₂[_, _, _]⟫_ℝ = 0; rw [h1, ip3]; first | ring1 | linarith
    · change ⟪x (q 3), !₂[_, _, _]⟫_ℝ = 0; rw [h3, ip3]; first | ring1 | linarith
  · intro i; fin_cases i <;> (change ⟪(!₂[_, _, _] : E), !₂[_, _, _]⟫_ℝ = 0; rw [ip3]; first | ring1 | linarith)
  · intro i p hp
    have p3 : p = 2 ∨ p = 4 := (by decide : ∀ p : Fin 5, (∀ i, (![0, 1, 3] : Fin 3 → Fin 5) i ≠ p) → p = 2 ∨ p = 4) p hp
    rcases p3 with rfl | rfl <;> fin_cases i
    · rw [h2]; exact sg3 (by linarith) (by linarith)
    · rw [h2]; exact sg3 (by linarith) (by linarith)
    · rw [h2]; exact sg3 (by linarith) (by linarith)
    · rw [h4]; exact sg3 (by linarith) (by linarith)
    · rw [h4]; exact sg3 (by linarith) (by linarith)
    · rw [h4]; exact sg3 (by linarith) (by linarith)
  · intro i; rw [hf]; change Sg _ _ (κ • (!₂[1, 0, 0] : E))
    fin_cases i
    · refine Sg.smul κ0 ?_ ?_
      · change 0 < ⟪(!₂[_, _, _] : E), _⟫_ℝ; rw [ip3]; linarith
      · change 0 ≤ ⟪(!₂[_, _, _] : E), _⟫_ℝ; rw [ip3]; linarith
    · refine Sg.smul κ0 ?_ ?_
      · change 0 < ⟪(!₂[_, _, _] : E), _⟫_ℝ; rw [ip3]; linarith
      · change 0 ≤ ⟪(!₂[_, _, _] : E), _⟫_ℝ; rw [ip3]; linarith
    · refine Sg.smul κ0 ?_ ?_
      · change 0 < ⟪(!₂[_, _, _] : E), _⟫_ℝ; rw [ip3]; linarith
      · change 0 ≤ ⟪(!₂[_, _, _] : E), _⟫_ℝ; rw [ip3]; linarith
  · have _u := κ0
    have c01 := four (a := (1 + u ^ 2) * L) (b := -u) (c := 1) (a' := 1) (b' := u * L) (c' := -L) (l := v * N) (m := -(1 + v ^ 2)) (n := -N) (l' := v) (m' := N) (n' := -1)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have c02 := four (a := (1 + u ^ 2) * L) (b := -u) (c := 1) (a' := 1) (b' := u * L) (c' := -L) (l := d) (m := 1) (n := M) (l' := d * M) (m' := M) (n' := -(1 + d ^ 2))
      (by linarith) (by linarith) (by linarith) (by linarith)
    have c12 := four (a := v * N) (b := -(1 + v ^ 2)) (c := -N) (a' := v) (b' := N) (c' := -1) (l := d) (m := 1) (n := M) (l' := d * M) (m' := M) (n' := -(1 + d ^ 2))
      (by linarith) (by linarith) (by linarith) (by linarith)
    intro i i' n
    fin_cases i <;> fin_cases i' <;> first | exact (n rfl).elim | exact c01 | exact swap4 c01 | exact c02 | exact swap4 c02 | exact c12 | exact swap4 c12

end DoubleGroup
