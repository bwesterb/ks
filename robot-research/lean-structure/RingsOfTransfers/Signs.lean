import RingsOfTransfers.Walk

/-! # Coherent signs on the ring of a closed walk through islands -/

open scoped InnerProductSpace
open Classical TriangleRules OneMistake TouchingIslands

namespace RingsOfTransfers

/-! ### Three orthonormal vectors -/

lemma frame_unit {p p' n : E} (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) (hn : ‖n‖ = 1) (h1 : ⟪p, p'⟫_ℝ = 0) (h2 : ⟪p, n⟫_ℝ = 0) (h3 : ⟪p', n⟫_ℝ = 0)
    (u v : E) : ⟪u, v⟫_ℝ = ⟪u, p⟫_ℝ * ⟪v, p⟫_ℝ + ⟪u, p'⟫_ℝ * ⟪v, p'⟫_ℝ + ⟪u, n⟫_ℝ * ⟪v, n⟫_ℝ := by
  have ne : ∀ {v : E}, ‖v‖ = 1 → v ≠ 0 := fun h k => by rw [k, norm_zero] at h; norm_num at h
  have := TenBases.frame_inner p p' n (ne hp) (ne hp') (ne hn) h1 h2 h3 u v
  rw [this, hp, hp', hn]; ring

/-- If the normals `n` of `p, p'` and `n'` of `q, q'` are orthogonal, then the determinant of the four products is 0. -/
lemma det_zero {p p' n q q' n' : E} (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) (hn : ‖n‖ = 1) (h1 : ⟪p, p'⟫_ℝ = 0) (h2 : ⟪p, n⟫_ℝ = 0) (h3 : ⟪p', n⟫_ℝ = 0)
    (hn' : ‖n'‖ = 1) (k1 : ⟪n', q⟫_ℝ = 0) (k2 : ⟪n', q'⟫_ℝ = 0) (o : ⟪n', n⟫_ℝ = 0) :
    ⟪p, q⟫_ℝ * ⟪p', q'⟫_ℝ - ⟪p, q'⟫_ℝ * ⟪p', q⟫_ℝ = 0 := by
  have f := frame_unit hp hp' hn h1 h2 h3
  have e1 := f n' q
  have e2 := f n' q'
  have e3 := f n' n'
  rw [o, zero_mul, add_zero] at e1 e2 e3
  rw [k1] at e1
  rw [k2] at e2
  rw [real_inner_self_eq_norm_sq, hn'] at e3
  rw [real_inner_comm q p, real_inner_comm q' p', real_inner_comm q' p, real_inner_comm q p']
  set A := ⟪n', p⟫_ℝ
  set B := ⟪n', p'⟫_ℝ
  linear_combination (⟪q, p⟫_ℝ * ⟪q', p'⟫_ℝ - ⟪q', p⟫_ℝ * ⟪q, p'⟫_ℝ) * e3 - (A * ⟪q', p'⟫_ℝ - B * ⟪q', p⟫_ℝ) * e1 -
    (B * ⟪q, p⟫_ℝ - A * ⟪q, p'⟫_ℝ) * e2

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {m h : ℕ} {S : ZMod m → Set V} {F : ZMod m → Finset V} {b : ZMod m → V}

section
variable (hU : RaySystem x T) (W : IslandWalk x T m S F)
include hU W

/-- Three rays that are selected at one time: the product of the three products is positive. -/
lemma three_pos {k : ZMod m} {u v w : V} (hu : u ∈ S k) (hv : v ∈ S k) (hw : w ∈ S k) :
    0 < ⟪ray x u, ray x v⟫_ℝ * ⟪ray x v, ray x w⟫_ℝ * ⟪ray x w, ray x u⟫_ℝ := by
  obtain ⟨p, hp⟩ := W.island k
  have p0 := near_ne (hp u hu)
  have p1 := StarBases.norm_un p0
  have n : ∀ v ∈ S k, 1 / 2 < ⟪StarBases.un p, ray x v⟫_ℝ ^ 2 := fun v hv =>
    (hU.near p1 v).1 (smul_near (inv_ne_zero (norm_ne_zero_iff.2 p0)) (hp v hv))
  have i := (W.walk.single k).one.indep
  have t : ∀ v ∈ S k, ∀ w ∈ S k, _ := fun v hv w hw => tri_pos p1 (hU.unit v) (hU.unit w) (n v hv).le (n w hw).le (hU.ne_zero i hv hw)
  have h1 := mul_pos (mul_pos (t u hu v hv) (t v hv w hw)) (t w hw u hu)
  have ne : ∀ v ∈ S k, ⟪StarBases.un p, ray x v⟫_ℝ ≠ 0 := fun v hv e => by have := n v hv; rw [e] at this; norm_num at this
  have h2 : 0 < (⟪StarBases.un p, ray x u⟫_ℝ * ⟪StarBases.un p, ray x v⟫_ℝ * ⟪StarBases.un p, ray x w⟫_ℝ) ^ 2 := by
    have := ne u hu; have := ne v hv; have := ne w hw; positivity
  exact (mul_pos_iff_of_pos_left h2).1 (h1.trans_eq (by ring))

/-- **Representatives along time.**  `t j = ±ray (b j)` with `t j · t (j+d) > 0` for `1 ≤ d ≤ h-1`, and `t (j+m) = ε t j`. -/
lemma exists_reps (C : Core (orthGraph x) T m h S F b) : ∃ (t : ℕ → E) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧
    (∀ j, t j = ray x (b j) ∨ t j = -ray x (b j)) ∧ (∀ j d, 1 ≤ d → d < h → 0 < ⟪t j, t (j + d)⟫_ℝ) ∧ (∀ j, t (j + m) = ε • t j) ∧
    ∀ a ∈ fixedSet S, ∀ i j, 0 < ⟪ray x a, t i⟫_ℝ * ⟪ray x a, t j⟫_ℝ := by
  let R : ℕ → E := fun j => ray x (b j)
  let g : ℕ → ℝ := fun j => SignType.sign ⟪R j, R (j + 1)⟫_ℝ
  let s : ℕ → ℝ := fun n => ∏ j ∈ Finset.range n, g j
  have tog : ∀ (j d : ℕ), d < h → b j ∈ S (j + d + 1) ∧ b ((j + d : ℕ) : ZMod m) ∈ S (j + d + 1) := fun j d hd => by
    push_cast; exact C.together j hd
  have h2 := C.two
  have ne1 : ∀ j, ⟪R j, R (j + 1)⟫_ℝ ≠ 0 := fun j => by
    obtain ⟨h1, h2⟩ := tog j 1 (by omega)
    exact hU.ne_zero (W.walk.single _).one.indep h1 h2
  have g1 : ∀ j, (g j = 1 ∨ g j = -1) ∧ 0 < g j * ⟪R j, R (j + 1)⟫_ℝ := fun j => by
    rcases lt_or_gt_of_ne (ne1 j) with c | c
    · simp only [g, sign_neg c]; exact ⟨.inr (by simp), by simpa using c⟩
    · simp only [g, sign_pos c]; exact ⟨.inl (by simp), by simpa using c⟩
  have s1 : ∀ n, s n = 1 ∨ s n = -1 := by
    intro n
    induction n with
    | zero => left; simp [s]
    | succ n ih =>
      have e : s (n + 1) = s n * g n := Finset.prod_range_succ _ _
      rw [e]
      rcases ih with e1 | e1 <;> rcases (g1 n).1 with e2 | e2 <;> rw [e1, e2] <;> norm_num
  have sq : ∀ n, s n * s n = 1 := fun n => by rcases s1 n with e | e <;> rw [e] <;> norm_num
  have Rm : ∀ j, R (j + m) = R j := fun j => by simp [R]
  have gm : ∀ j, g (j + m) = g j := fun j => by simp only [g]; rw [Rm, show j + m + 1 = j + 1 + m by ring, Rm]
  have sm : ∀ j, s (j + m) = s m * s j := by
    intro j
    induction j with
    | zero => simp [s]
    | succ j ih =>
      rw [show j + 1 + m = j + m + 1 by ring, show s (j + m + 1) = s (j + m) * g (j + m) from Finset.prod_range_succ _ _, ih, gm,
        show s (j + 1) = s j * g j from Finset.prod_range_succ _ _]; ring
  have stp : ∀ j, 0 < ⟪s j • R j, s (j + 1) • R (j + 1)⟫_ℝ := fun j => by
    rw [show s (j + 1) = s j * g j from Finset.prod_range_succ _ _, real_inner_smul_left, real_inner_smul_right]
    calc 0 < g j * ⟪R j, R (j + 1)⟫_ℝ := (g1 j).2
      _ = _ := by linear_combination -(g j * ⟪R j, R (j + 1)⟫_ℝ) * sq j
  have tri : ∀ (i j k : ℕ) (l : ZMod m), b i ∈ S l → b j ∈ S l → b k ∈ S l →
      0 < ⟪s i • R i, s j • R j⟫_ℝ * ⟪s j • R j, s k • R k⟫_ℝ * ⟪s k • R k, s i • R i⟫_ℝ := by
    intro i j k l h1 h2 h3
    simp only [real_inner_smul_left, real_inner_smul_right]
    refine (three_pos hU W h1 h2 h3).trans_eq ?_
    change ⟪R i, R j⟫_ℝ * ⟪R j, R k⟫_ℝ * ⟪R k, R i⟫_ℝ = _
    have := sq i; have := sq j; have := sq k
    calc _ = (s i * s i) * (s j * s j) * (s k * s k) * (⟪R i, R j⟫_ℝ * ⟪R j, R k⟫_ℝ * ⟪R k, R i⟫_ℝ) := by rw [sq i, sq j, sq k]; ring
      _ = _ := by ring
  refine ⟨fun j => s j • R j, s m, s1 m, fun j => ?_, fun j d => ?_, fun j => ?_, fun a ha i j => ?_⟩
  · rcases s1 j with e | e
    · left; simp only [e, one_smul]; rfl
    · right; simp only [e, neg_one_smul]; rfl
  · induction d with
    | zero => intro h; omega
    | succ d ih =>
      intro _ hd
      by_cases d0 : d = 0
      · subst d0; exact stp j
      have h1 := ih (by omega) (by omega)
      obtain ⟨m1, m2⟩ := tog j (d + 1) hd
      have m3 : b ((j + d : ℕ) : ZMod m) ∈ S (j + (d + 1 : ℕ) + 1) := (C.window _ _).2 ⟨1, by omega, by push_cast; ring⟩
      have h2 := tri j (j + d) (j + (d + 1)) _ m1 m3 m2
      have h3 : 0 < ⟪s (j + d) • R (j + d), s (j + (d + 1)) • R (j + (d + 1))⟫_ℝ := stp (j + d)
      rw [real_inner_comm]
      exact (mul_pos_iff_of_pos_left (mul_pos h1 h3)).1 h2
  · simp only [sm, Rm, mul_smul]
  · -- a fixed ray
    have one : ∀ j, 0 < ⟪ray x a, s j • R j⟫_ℝ * ⟪ray x a, s (j + 1) • R (j + 1)⟫_ℝ := by
      intro j
      obtain ⟨m1, m2⟩ := tog j 1 (by omega)
      have h1 := three_pos hU W (ha _) m1 m2
      have h2 := stp j
      simp only [real_inner_smul_left, real_inner_smul_right] at h2 ⊢
      have e : ⟪ray x (b ((j + 1 : ℕ) : ZMod m)), ray x a⟫_ℝ = ⟪ray x a, R (j + 1)⟫_ℝ := real_inner_comm _ _
      rw [e] at h1
      have h3 := mul_pos h2 h1
      have h4 : 0 < ⟪R j, R (j + 1)⟫_ℝ ^ 2 := by have := ne1 j; positivity
      refine (mul_pos_iff_of_pos_left h4).1 (h3.trans_eq ?_)
      change s (j + 1) * (s j * ⟪R j, R (j + 1)⟫_ℝ) * (⟪ray x a, R j⟫_ℝ * ⟪R j, R (j + 1)⟫_ℝ * ⟪ray x a, R (j + 1)⟫_ℝ) = _
      ring
    have zero : ∀ j, 0 < ⟪ray x a, s 0 • R 0⟫_ℝ * ⟪ray x a, s j • R j⟫_ℝ := by
      intro j
      induction j with
      | zero => exact lt_of_le_of_ne (mul_self_nonneg _) (Ne.symm (mul_self_ne_zero.2 (left_ne_zero_of_mul (one 0).ne')))
      | succ j ih => exact Islands.pos_trans ih (one j)
    exact Islands.pos_trans (by rw [mul_comm]; exact zero i) (zero j)

/-- **The sign is `+1`.** -/
theorem exists_positive (C : Core (orthGraph x) T m h S F b) : ∃ e : ZMod m → E,
    (∀ k, e k = ray x (b k) ∨ e k = -ray x (b k)) ∧ (∀ k l : ZMod m, l ≠ k + h → k ≠ l + h → 0 < ⟪e k, e l⟫_ℝ) ∧
    ∀ a ∈ fixedSet S, ∀ k l, 0 < ⟪ray x a, e k⟫_ℝ * ⟪ray x a, e l⟫_ℝ := by
  obtain ⟨t, ε, hε, rep, pos, per, fix⟩ := exists_reps hU W C
  have hm := C.hm
  have h2 := C.two
  have nz : NeZero m := ⟨by omega⟩
  have half := C.half
  have t1 : ∀ j, ‖t j‖ = 1 := fun j => by rcases rep j with e | e <;> rw [e] <;> simp [hU.unit]
  have sw : ∀ (j : ℕ) (v : E), ⟪v, ray x (b j)⟫_ℝ = 0 → ⟪v, t j⟫_ℝ = 0 := fun j v h => by rcases rep j with e | e <;> rw [e] <;> simp [h]
  have zer : ∀ j, ⟪t j, t (j + h)⟫_ℝ = 0 := fun j => by
    refine sw _ _ ?_
    rw [real_inner_comm]
    refine sw _ _ ?_
    rw [real_inner_comm]
    have := hU.adj (C.adj j)
    push_cast; exact this
  have zer' : ∀ j, ⟪t j, t (j + h + 1)⟫_ℝ = 0 := fun j => by
    have := zer (j + h + 1)
    rw [show j + h + 1 + h = j + m by omega, per, real_inner_smul_right] at this
    have e0 : ε ≠ 0 := by rcases hε with e | e <;> rw [e] <;> norm_num
    rw [real_inner_comm]
    exact (mul_eq_zero.1 this).resolve_left e0
  have far : ∀ j d, h + 2 ≤ d → d ≤ 2 * h → 0 < ε * ⟪t j, t (j + d)⟫_ℝ := fun j d h1 h2 => by
    have := pos (j + d) (m - d) (by omega) (by omega)
    rw [show j + d + (m - d) = j + m by omega, per, real_inner_smul_right, real_inner_comm] at this
    exact this
  have e1 : ε = 1 := by
    refine hε.resolve_right fun e => ?_
    subst e
    -- no ray is selected all the time
    have noA : ∀ a, a ∉ fixedSet S := fun a ha => by
      have := fix a ha 0 (0 + m)
      rw [per, real_inner_smul_right] at this
      nlinarith [mul_self_nonneg ⟪ray x a, t 0⟫_ℝ]
    -- so the ring is the whole list
    have allF : ∀ s ∈ T, ∃ k, s = F k := by
      intro s hs
      by_cases c : s = F 0
      · exact ⟨0, c⟩
      obtain ⟨v, hv, hvS⟩ := (W.walk.single 0).met hs c
      by_cases d : ∃ i, v = b i
      · obtain ⟨i, rfl⟩ := d; exact C.bases i s hs hv
      · push Not at d; exact absurd (fun k => C.fixed 0 v hvS d k) (noA v)
    obtain ⟨w, hw⟩ := C.ring hU.sys W.walk
    have wF : ∀ k, w (-2 * k) ∈ F k := fun k => by rw [hw.missed]; simp
    have bF : ∀ k, b k ∈ F k ∧ b (k + h) ∈ F k ∧ w (-2 * k) ≠ b k ∧ w (-2 * k) ≠ b (k + h) := fun k => by
      refine ⟨(C.mem k).1, (C.mem k).2.1, ?_, ?_⟩
      · have := hw.off (-2 * k) (-2 * k); rwa [show (h : ZMod m) * (-2 * k) = k by linear_combination -k * half] at this
      · have := hw.off (-2 * k) (-2 * k + 1); rwa [show (h : ZMod m) * (-2 * k + 1) = k + h by linear_combination -k * half] at this
    have FT : ∀ k, F k ∈ T := fun k => (W.walk.single k).miss.1
    have orth : ∀ k : ℕ, ⟪ray x (w (-2 * k)), t k⟫_ℝ = 0 ∧ ⟪ray x (w (-2 * k)), t (k + h)⟫_ℝ = 0 := fun k => by
      obtain ⟨a1, a2, a3, a4⟩ := bF k
      refine ⟨sw _ _ (hU.adj (hU.sys.adj (FT k) (wF k) a1 a3)), sw _ _ ?_⟩
      push_cast
      exact hU.adj (hU.sys.adj (FT k) (wF k) a2 a4)
    -- the third members are pairwise not orthogonal
    have near : ∀ (j d : ℕ), 1 ≤ d → d ≤ h → ⟪ray x (w (-2 * ((j + d : ℕ) : ZMod m))), ray x (w (-2 * j))⟫_ℝ ≠ 0 := by
      intro j d d1 d2 o
      have D := det_zero (p := t j) (p' := t (j + h)) (n := ray x (w (-2 * j))) (q := t (j + d)) (q' := t (j + d + h))
        (n' := ray x (w (-2 * ((j + d : ℕ) : ZMod m)))) (t1 _) (t1 _) (hU.unit _) (zer j) (by rw [real_inner_comm]; exact (orth j).1)
        (by rw [real_inner_comm]; exact (orth j).2) (hU.unit _) (orth (j + d)).1 (orth (j + d)).2 o
      have p1 : ⟪t (j + h), t (j + d)⟫_ℝ = ⟪t (j + d), t (j + h)⟫_ℝ := real_inner_comm _ _
      rcases d2.eq_or_lt with c | c
      · subst c
        have n := far j (2 * d) (by omega) le_rfl
        rw [zer, show j + d + d = j + 2 * d by ring, real_inner_self_eq_norm_sq, t1] at D
        linarith
      · have q1 := pos j d d1 c
        have q2 := pos (j + h) d d1 c
        rw [show j + h + d = j + d + h by ring] at q2
        have q3 := pos (j + d) (h - d) (by omega) (by omega)
        rw [show j + d + (h - d) = j + h by omega, ← p1] at q3
        by_cases d' : d = 1
        · subst d'
          have := zer' j
          rw [show j + h + 1 = j + 1 + h by ring] at this
          rw [this] at D
          nlinarith [mul_pos q1 q2]
        · have n := far j (d + h) (by omega) (by omega)
          rw [show j + (d + h) = j + d + h by ring] at n
          nlinarith [mul_pos q1 q2, mul_pos n q3]
    -- select them all
    obtain ⟨s, hs, k⟩ := hU.sys.uncol (Set.range w) (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ a
      -- places to times
      have key : ∀ i j : ZMod m, ((j - i) * h).val ≤ h → (orthGraph x).Adj (w i) (w j) → False := by
        intro i j c a
        have e0 : ∀ i : ZMod m, -2 * (((h * i).val : ℕ) : ZMod m) = i := fun i => by
          rw [ZMod.natCast_zmod_val]; linear_combination -i * half
        have e2 : -2 * (((h * i).val + ((j - i) * h).val : ℕ) : ZMod m) = j := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; linear_combination -j * half
        have c1 : 1 ≤ ((j - i) * h).val := by
          rw [Nat.one_le_iff_ne_zero, Ne, ZMod.val_eq_zero]
          intro e
          have : i = j := by linear_combination 2 * e - (j - i) * half
          exact a.ne (by rw [this])
        have := near (h * i).val _ c1 c
        rw [e2, e0] at this
        exact this (hU.adj a.symm)
      by_cases c : ((j - i) * h).val ≤ h
      · exact key i j c a
      · refine key j i ?_ a.symm
        have : (i - j) * h = -((j - i) * h) := by ring
        rw [this, ZMod.neg_val]
        split_ifs <;> omega)
    obtain ⟨l, rfl⟩ := allF s hs
    exact k _ (wF l) ⟨_, rfl⟩
  subst e1
  have cast : ∀ n j : ℕ, t (j + n * m) = t j := by
    intro n j
    induction n with
    | zero => simp
    | succ n ih => rw [show j + (n + 1) * m = j + n * m + m by ring, per, ih, one_smul]
  have val : ∀ j : ℕ, t j = t (j : ZMod m).val := fun j => by
    rw [ZMod.val_natCast]
    conv_lhs => rw [← Nat.mod_add_div j m, mul_comm m]
    exact cast _ _
  have near : ∀ k l : ZMod m, k ≠ l → (l - k).val ≤ h → l ≠ k + h → 0 < ⟪t k.val, t l.val⟫_ℝ := by
    intro k l kl c c'
    have e : ((k.val + (l - k).val : ℕ) : ZMod m) = l := by push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    have := pos k.val (l - k).val (by
      rw [Nat.one_le_iff_ne_zero, Ne, ZMod.val_eq_zero]; intro e; exact kl (by linear_combination -e)) (lt_of_le_of_ne c fun e' => c' (by
        rw [← e, Nat.cast_add, e', ZMod.natCast_zmod_val]))
    rwa [val (k.val + (l - k).val), e] at this
  refine ⟨fun k => t k.val, fun k => ?_, fun k l c1 c2 => ?_, fun a ha k l => fix a ha _ _⟩
  · have := rep k.val; rwa [ZMod.natCast_zmod_val] at this
  · by_cases kl : k = l
    · subst kl; rw [real_inner_self_eq_norm_sq, t1]; norm_num
    by_cases c : (l - k).val ≤ h
    · exact near k l kl c c1
    · rw [real_inner_comm]
      refine near l k (Ne.symm kl) ?_ c2
      rw [show k - l = -(l - k) by ring, ZMod.neg_val]
      split_ifs <;> omega

end
end RingsOfTransfers
