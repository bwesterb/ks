import AngularCost.Shape

/-! The classification of equality (sections 3 and 4). -/

open scoped InnerProductSpace
open Classical TriangleRules Exchange Cutting QuadrantSwitches

namespace AngularCost

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {A : Set V} {p a b : E} {R R₁ R₂ : List V} {d d₁ d₂ : ℝ}

/-- The turn from one high ray of a ring to the next, without its sign. -/
noncomputable def turnBy (d : ℝ) : Real.Angle := ((Real.pi / 2 + d : ℝ) : Real.Angle)

theorem Around.length_pos (Q : Around x T A p a b R d) : 0 < R.length := List.length_pos_iff.2 Q.ne

theorem Around.up_nat (Q : Around x T A p a b R d) (i : ℕ) :
    up p a b (x (R[i % R.length]'(Nat.mod_lt _ Q.length_pos))) = up p a b (x (R[0]'Q.length_pos)) - i • turnBy d := by
  induction i with
  | zero => simp
  | succ i ih =>
    have k := Q.next (i % R.length) (Nat.mod_lt _ Q.length_pos)
    simp only [Nat.mod_add_mod] at k
    rw [k, ih, succ_nsmul]; unfold turnBy; abel

theorem Around.closed (Q : Around x T A p a b R d) : R.length • turnBy d = 0 := by
  have k := Q.up_nat R.length
  simp only [Nat.mod_self] at k
  exact sub_eq_self.1 k.symm

/-- **The length of a ring**: `l + j` is divisible by 4 for the positive integer `j = 2 l d / π`. -/
theorem Around.length_eq (Q : Around x T A p a b R d) : ∃ N j : ℕ, 1 ≤ j ∧ R.length + j = 4 * N ∧ R.length * d = Real.pi / 2 * j := by
  have hpi := Real.pi_pos
  have k := Q.closed
  unfold turnBy at k
  rw [← Real.Angle.natCast_mul_eq_nsmul, Real.Angle.coe_eq_zero_iff] at k
  obtain ⟨n, hn⟩ := k
  rw [zsmul_eq_mul] at hn
  have l0 : (0 : ℝ) < R.length := by exact_mod_cast Q.length_pos
  have ld : 0 < R.length * d := mul_pos l0 Q.pos
  have e : R.length * d = Real.pi / 2 * (4 * n - R.length) := by linarith
  have j0 : (0 : ℝ) < 4 * n - R.length := by
    by_contra! c; nlinarith
  have j1 : (0 : ℤ) < 4 * n - R.length := by exact_mod_cast j0
  refine ⟨n.toNat, (4 * n - R.length).toNat, by omega, by omega, ?_⟩
  rw [e]; congr 1
  have : (((4 * n - R.length).toNat : ℤ) : ℝ) = 4 * n - R.length := by rw [Int.toNat_of_nonneg j1.le]; push_cast; ring
  rw [← this]; norm_cast

theorem Around.up_int (Q : Around x T A p a b R d) (z : ℤ) : ∃ u ∈ R, up p a b (x u) = up p a b (x (R[0]'Q.length_pos)) + z • turnBy d := by
  have lz : (0 : ℤ) < R.length := by exact_mod_cast Q.length_pos
  refine ⟨_, List.getElem_mem (Nat.mod_lt ((-z) % R.length).toNat Q.length_pos), ?_⟩
  rw [Q.up_nat, sub_eq_add_neg]
  congr 1
  rw [← natCast_zsmul, Int.toNat_of_nonneg (Int.emod_nonneg _ lz.ne'), Int.emod_def, sub_smul, mul_comm, mul_smul, natCast_zsmul, Q.closed, smul_zero, sub_zero, neg_smul, neg_neg]

theorem Around.up_mem (Q : Around x T A p a b R d) {u : V} (hu : u ∈ R) : ∃ i < R.length, up p a b (x u) = up p a b (x (R[0]'Q.length_pos)) - i • turnBy d := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
  have k := Q.up_nat i
  simp only [Nat.mod_eq_of_lt hi] at k
  exact ⟨i, hi, k⟩

/-- Everything that is used of equality. -/
structure Tight (x : V → E) (T : Finset (Finset V)) (A : Set V) (p : E) : Prop where
  capped : Capped x T A p
  rays : Cutting.IsRays x
  stuck : ¬CanSwitchOff x T A
  sum : ∑ t ∈ T, loss x A p t = Real.pi
  hor : ∀ t ∈ T, ∃ w ∈ t, w ∉ A ∧ ⟪p, x w⟫_ℝ = 0

theorem Tight.tile (K : Tight x T A p) (X : Axes p a b) {O : Set Real.Angle} (hO : IsOpen O) (ne : O.Nonempty) :
    ∃ ψ ∈ O, ∃ t ∈ T, ψ ∈ missed x A p a b t ∧ 0 < loss x A p t ∧ ∀ t' ∈ T, ψ ∈ missed x A p a b t' → t' = t :=
  tiling K.capped.unit X K.capped.ne_zero K.capped.orth K.stuck K.sum hO ne

/-- A base with a positive loss has a high ray. -/
theorem Tight.high_of_loss (K : Tight x T A p) {t : Finset V} (ht : t ∈ T) (h : 0 < loss x A p t) : ∃ u ∈ t, High x T A p u := by
  rw [K.capped.loss_eq ht] at h
  obtain ⟨u, hu, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  obtain ⟨hu, uA⟩ := Finset.mem_filter.1 hu
  exact ⟨u, hu, ⟨t, ht, hu⟩, uA, ((K.capped.isFlat ht hu uA).tilt_pos K.capped.unit).1 (lt_of_le_of_ne (tilt_mem _ _).1 (Ne.symm n))⟩

theorem Tight.missed_iff (K : Tight x T A p) (X : Axes p a b) {t : Finset V} (ht : t ∈ T) {u : V} (hu : u ∈ t) (H : High x T A p u) (ψ : Real.Angle) :
    ψ ∈ missed x A p a b t ↔ 0 ≤ (ψ - (2 : ℕ) • up p a b (x u)).cos ∧ (ψ - (2 : ℕ) • up p a b (x u)).cos ≤ Real.sin (tilt p (x u)) :=
  K.capped.high_missed X K.hor ht hu H.2.1 H.2.2 ψ

/-- **No ring has `j = 2`** (section 4): opposite rays of the ring would give two bases with the same missed set. -/
theorem Tight.not_two (K : Tight x T A p) (X : Axes p a b) (Q : Around x T A p a b R d) {N : ℕ} (h : R.length + 2 = 4 * N) : False := by
  have hpi := Real.pi_pos
  have l0 := Q.length_pos
  have hi : 2 * N - 1 < R.length := by omega
  have l0' : (0 : ℝ) < R.length := by exact_mod_cast l0
  set u := R[0]'l0 with hu
  set v := R[2 * N - 1]'hi with hv
  have uv : u ≠ v := fun e => by
    have := (Q.nodup.getElem_inj_iff (hi := l0) (hj := hi)).1 e; omega
  obtain ⟨Hu, tu⟩ := Q.high u (List.getElem_mem _)
  obtain ⟨Hv, tv⟩ := Q.high v (List.getElem_mem _)
  obtain ⟨t, ht, ut⟩ := Hu.1
  obtain ⟨t', ht', vt⟩ := Hv.1
  have nt : t ≠ t' := by
    rintro rfl
    exact uv (K.capped.one_high K.hor ht ut Hu.2.1 Hu.2.2 vt Hv.2.1 Hv.2.2)
  have dbl : (2 : ℕ) • up p a b (x v) = (2 : ℕ) • up p a b (x u) := by
    have k := Q.up_nat (2 * N - 1)
    simp only [Nat.mod_eq_of_lt hi] at k
    rw [hv, k, smul_sub, smul_smul, show 2 * (2 * N - 1) = R.length by omega, Q.closed, sub_zero]
  have same : ∀ ψ, ψ ∈ missed x A p a b t ↔ ψ ∈ missed x A p a b t' := fun ψ => by
    rw [K.missed_iff X ht ut Hu, K.missed_iff X ht' vt Hv, dbl, tu, tv]
  have d2 : d < Real.pi / 2 := by
    obtain ⟨t, ht, hut⟩ := Hu.1
    rw [← tu]; exact (K.capped.isFlat ht hut Hu.2.1).tilt_lt K.capped.unit
  let O : Set Real.Angle := {ψ | 0 < (ψ - (2 : ℕ) • up p a b (x u)).cos ∧ (ψ - (2 : ℕ) • up p a b (x u)).cos < Real.sin d}
  have ct : Continuous fun ψ : Real.Angle => (ψ - (2 : ℕ) • up p a b (x u)).cos := Real.Angle.continuous_cos.comp (continuous_id.sub continuous_const)
  have hO : IsOpen O := (isOpen_lt continuous_const ct).inter (isOpen_lt ct continuous_const)
  have dp := Q.pos
  obtain ⟨ψ, h1, s, -, -, -, h3⟩ := K.tile X hO ⟨((Real.pi / 2 - d / 2 : ℝ) : Real.Angle) + (2 : ℕ) • up p a b (x u), by
    simp only [O, Set.mem_ofPred_eq, add_sub_cancel_right, Real.Angle.cos_coe, Real.cos_pi_div_two_sub]
    exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith), Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)⟩⟩
  have m : ψ ∈ missed x A p a b t := (K.missed_iff X ht ut Hu ψ).2 (by rw [tu]; exact ⟨h1.1.le, h1.2.le⟩)
  exact nt ((h3 t ht m).trans (h3 t' ht' ((same ψ).1 m)).symm)

/-- The missed sets of a ring with `j = 1`. -/
theorem Tight.ring_missed (K : Tight x T A p) (X : Axes p a b) (Q : Around x T A p a b R d) (h4 : R.length % 4 = 3) (hd : d = Real.pi / (2 * R.length)) (ψ : Real.Angle) :
    (∀ u ∈ R, ∀ t ∈ T, u ∈ t → ψ ∈ missed x A p a b t → (R.length • (ψ - (2 : ℕ) • up p a b (x (R[0]'Q.length_pos)))).cos ≤ 0) ∧
    ((R.length • (ψ - (2 : ℕ) • up p a b (x (R[0]'Q.length_pos)))).cos < 0 → ∃ u ∈ R, ∃ t ∈ T, u ∈ t ∧ ψ ∈ missed x A p a b t) := by
  constructor
  · intro u hu t ht ut m
    obtain ⟨Hu, tu⟩ := Q.high u hu
    obtain ⟨m0, m1⟩ := (K.missed_iff X ht ut Hu ψ).1 m
    rw [tu, hd] at m1
    have k := ring_cos_le h4 m0 m1
    obtain ⟨i, -, e⟩ := Q.up_mem hu
    have : R.length • (ψ - (2 : ℕ) • up p a b (x u)) = R.length • (ψ - (2 : ℕ) • up p a b (x (R[0]'Q.length_pos))) := by
      have z : R.length • (2 : ℕ) • i • turnBy d = 0 := by
        rw [smul_smul, smul_smul, show R.length * 2 * i = (2 * i) * R.length by ring, mul_smul, Q.closed, smul_zero]
      simp only [e, smul_sub]; rw [z, sub_zero]
    rwa [this] at k
  · intro n
    obtain ⟨k, hk, h0, h1⟩ := ring_cos_lt h4 n
    have hu := List.getElem_mem hk
    obtain ⟨Hu, tu⟩ := Q.high _ hu
    obtain ⟨t, ht, ut⟩ := Hu.1
    refine ⟨_, hu, t, ht, ut, (K.missed_iff X ht ut Hu ψ).2 ?_⟩
    have e := Q.up_nat k
    simp only [Nat.mod_eq_of_lt hk] at e
    have : ψ - (2 : ℕ) • up p a b (x R[k]) = ψ - (2 : ℕ) • up p a b (x (R[0]'Q.length_pos)) + (2 * k) • ((Real.pi / 2 + Real.pi / (2 * R.length) : ℝ) : Real.Angle) := by
      rw [e, ← hd, smul_sub, mul_smul]; unfold turnBy; abel
    rw [this, tu]; exact ⟨h0, h1.trans_eq (congrArg Real.sin hd.symm)⟩

/-- **Sections 3 and 4**: the high rays are on exactly two rings, of one length `m ≡ 3 (mod 4)`, with opposite phases. -/
theorem Tight.two_rings (K : Tight x T A p) (X : Axes p a b) : ∃ (R₁ R₂ : List V) (d : ℝ) (Q₁ : Around x T A p a b R₁ d) (Q₂ : Around x T A p a b R₂ d),
    R₁.length = R₂.length ∧ R₁.length % 4 = 3 ∧ d = Real.pi / (2 * R₁.length) ∧ (∀ u, High x T A p u → u ∈ R₁ ∨ u ∈ R₂) ∧
      R₁.length • ((2 : ℕ) • up p a b (x (R₁[0]'Q₁.length_pos)) - (2 : ℕ) • up p a b (x (R₂[0]'Q₂.length_pos))) = (Real.pi : Real.Angle) := by
  have hpi := Real.pi_pos
  obtain ⟨L, h1, h2, h3⟩ := K.capped.around K.rays X K.stuck K.sum K.hor
  have ge : ∀ Q ∈ L, Real.pi / 2 ≤ (Q.1.length : ℝ) * Q.2 := fun Q hQ => by
    obtain ⟨N, j, j1, -, e⟩ := (h1 Q hQ).length_eq
    have : (1 : ℝ) ≤ j := by exact_mod_cast j1
    rw [e]; nlinarith
  match L, h1, h2, h3, ge with
  | [], _, _, h3, _ => simp at h3; exact absurd h3.symm hpi.ne'
  | [Q], h1, _, h3, _ =>
    exfalso
    have q := h1 Q (by simp)
    obtain ⟨N, j, -, e1, e2⟩ := q.length_eq
    have h3 : (Q.1.length : ℝ) * Q.2 = Real.pi := by simpa using h3
    have j2 : (j : ℝ) = 2 := by rw [h3] at e2; field_simp at e2; linarith
    have j2 : j = 2 := by exact_mod_cast j2
    subst j2
    exact K.not_two X q e1
  | Q₁ :: Q₂ :: Q₃ :: L', _, _, h3, ge =>
    exfalso
    have g1 := ge Q₁ (by simp)
    have g2 := ge Q₂ (by simp)
    have g3 := ge Q₃ (by simp)
    have g4 : 0 ≤ (L'.map fun R => (R.1.length : ℝ) * R.2).sum := List.sum_nonneg fun z hz => by
      obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hz
      have := ge Q (by simp [hQ]); linarith
    simp only [List.map_cons, List.sum_cons] at h3
    linarith
  | [Q₁, Q₂], h1, h2, h3, ge =>
    have q₁ := h1 Q₁ (by simp)
    have q₂ := h1 Q₂ (by simp)
    have g1 := ge Q₁ (by simp)
    have g2 := ge Q₂ (by simp)
    have h3 : (Q₁.1.length : ℝ) * Q₁.2 + Q₂.1.length * Q₂.2 = Real.pi := by simpa using h3
    have one : ∀ {Q : List V × ℝ}, Around x T A p a b Q.1 Q.2 → (Q.1.length : ℝ) * Q.2 = Real.pi / 2 → Q.1.length % 4 = 3 ∧ Q.2 = Real.pi / (2 * Q.1.length) := by
      intro Q q e
      obtain ⟨N, j, -, e1, e2⟩ := q.length_eq
      have j1 : (j : ℝ) = 1 := by rw [e] at e2; field_simp at e2; linarith
      have j1 : j = 1 := by exact_mod_cast j1
      have l0 : (0 : ℝ) < Q.1.length := by exact_mod_cast q.length_pos
      refine ⟨by omega, ?_⟩
      rw [eq_div_iff (by positivity)]; linarith
    obtain ⟨m1, e1⟩ := one q₁ (by linarith)
    obtain ⟨m2, e2⟩ := one q₂ (by linarith)
    have both : ∀ u, High x T A p u → Q₁.1.count u + Q₂.1.count u = 1 := fun u hu => by simpa using h2 u hu
    set H₁ := (2 : ℕ) • up p a b (x (Q₁.1[0]'q₁.length_pos)) with hH₁
    set H₂ := (2 : ℕ) • up p a b (x (Q₂.1[0]'q₂.length_pos)) with hH₂
    let f₁ : Real.Angle → ℝ := fun ψ => (Q₁.1.length • (ψ - H₁)).cos
    let f₂ : Real.Angle → ℝ := fun ψ => (Q₂.1.length • (ψ - H₂)).cos
    have c₁ : Continuous f₁ := Real.Angle.continuous_cos.comp ((continuous_id.sub continuous_const).nsmul _)
    have c₂ : Continuous f₂ := Real.Angle.continuous_cos.comp ((continuous_id.sub continuous_const).nsmul _)
    have opp : ∀ ψ, f₁ ψ * f₂ ψ ≤ 0 := by
      intro ψ₀
      by_contra! pos
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos pos with ⟨p1, p2⟩ | ⟨p1, p2⟩
      · obtain ⟨ψ, ⟨o1, o2⟩, t, ht, mt, lt, -⟩ := K.tile X ((isOpen_lt continuous_const c₁).inter (isOpen_lt continuous_const c₂)) ⟨ψ₀, p1, p2⟩
        obtain ⟨u, ut, Hu⟩ := K.high_of_loss ht lt
        have o1 : 0 < f₁ ψ := o1
        have o2 : 0 < f₂ ψ := o2
        have k := both u Hu
        by_cases c : u ∈ Q₁.1
        · exact absurd ((K.ring_missed X q₁ m1 e1 ψ).1 u c t ht ut mt) (not_le.2 o1)
        · rw [List.count_eq_zero_of_not_mem c, zero_add] at k
          have c' : u ∈ Q₂.1 := List.count_pos_iff.1 (by omega)
          exact absurd ((K.ring_missed X q₂ m2 e2 ψ).1 u c' t ht ut mt) (not_le.2 o2)
      · obtain ⟨ψ, ⟨o1, o2⟩, t, ht, mt, lt, only⟩ := K.tile X ((isOpen_lt c₁ continuous_const).inter (isOpen_lt c₂ continuous_const)) ⟨ψ₀, p1, p2⟩
        obtain ⟨u, hu, t₁, ht₁, ut, mu⟩ := (K.ring_missed X q₁ m1 e1 ψ).2 o1
        obtain ⟨v, hv, t₂, ht₂, vt, mv⟩ := (K.ring_missed X q₂ m2 e2 ψ).2 o2
        obtain rfl := only t₁ ht₁ mu
        obtain rfl := only t₂ ht₂ mv
        have Hu := (q₁.high u hu).1
        have Hv := (q₂.high v hv).1
        obtain rfl := K.capped.one_high K.hor ht ut Hu.2.1 Hu.2.2 vt Hv.2.1 Hv.2.2
        have := both u Hu
        have := List.count_pos_iff.2 hu
        have := List.count_pos_iff.2 hv
        omega
    have re : ∀ (l : ℕ) (H : Real.Angle) (s : ℝ), (l • ((s : Real.Angle) - H)).cos = Real.cos (l * s + -(l * H.toReal)) := by
      intro l H s
      conv_lhs => rw [← Real.Angle.coe_toReal H, ← Real.Angle.coe_sub, ← Real.Angle.natCast_mul_eq_nsmul, Real.Angle.cos_coe]
      congr 1; ring
    obtain ⟨mm, cc⟩ := opposite_cosines q₁.length_pos q₂.length_pos (α := -(Q₁.1.length * H₁.toReal)) (β := -(Q₂.1.length * H₂.toReal)) fun s => by
      rw [← re, ← re]; exact opp s
    have dd : Q₂.2 = Q₁.2 := by rw [e1, e2, mm]
    refine ⟨Q₁.1, Q₂.1, Q₁.2, q₁, dd ▸ q₂, mm, m1, e1, fun u hu => ?_, ?_⟩
    · have := both u hu
      by_contra! c
      rw [List.count_eq_zero_of_not_mem c.1, List.count_eq_zero_of_not_mem c.2] at this; omega
    · change Q₁.1.length • (H₁ - H₂) = _
      rw [← mm] at cc
      have e : Q₁.1.length • (H₁ - H₂) = ((Q₁.1.length * (H₁.toReal - H₂.toReal) : ℝ) : Real.Angle) := by
        rw [Real.Angle.natCast_mul_eq_nsmul, Real.Angle.coe_sub, Real.Angle.coe_toReal, Real.Angle.coe_toReal]
      obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.1 cc
      rw [e, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
      exact ⟨-k - 1, by push_cast; linear_combination hk⟩

end AngularCost
