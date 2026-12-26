import Ring.Sound

/-! The ring test is sound: `ring_sound`, `ring_refutes`, and the edge form `ring1_sound`. -/

open Matrix

namespace Ring

/-! ### From the linear relations to the table `Compat` (for `K = 1` and `K = 2`) -/

theorem compat_off_off {K : ℕ} (hK : K = 1 ∨ K = 2) {l m : ℕ} (hl : l < 8 * K)
    (hm : m < 8 * K) (h : ¬ Fan.Close (K : ℤ) l m)
    (h' : (l : ℤ) % 2 = 0 → (m : ℤ) % 2 = 0 →
      ¬ ((m : ℤ) - l = 2 * K ∨ (m : ℤ) - l = -(2 * K) ∨ (m : ℤ) - l = 6 * K ∨
        (m : ℤ) - l = -(6 * K))) : Compat K l m := by
  unfold Fan.Close at h
  unfold Compat
  rcases hK with rfl | rfl <;> simp only [Nat.cast_one, Nat.cast_ofNat] at h h' <;>
    split_ifs <;> omega

theorem compat_off_in {K : ℕ} (hK : K = 1 ∨ K = 2) {l m : ℕ} (hl : l < 8 * K)
    (hm : 8 * K ≤ m) (hm' : m < 12 * K)
    (h : (l : ℤ) - (m - 8 * K) = 2 * K ∨ (l : ℤ) - (m - 8 * K) = -(2 * K) ∨
      (l : ℤ) - (m - 8 * K) = 6 * K) : Compat K l m ∧ Compat K m l := by
  unfold Compat
  rcases hK with rfl | rfl <;> simp only [Nat.cast_one, Nat.cast_ofNat] at h <;>
    constructor <;> split_ifs <;> omega

theorem compat_in_in {K : ℕ} (hK : K = 1 ∨ K = 2) {l m : ℕ} (hl : 8 * K ≤ l)
    (hl' : l < 12 * K) (hm : 8 * K ≤ m) (hm' : m < 12 * K)
    (h : (m : ℤ) - l = 2 * K ∨ (m : ℤ) - l = -(2 * K)) : Compat K l m := by
  unfold Compat
  rcases hK with rfl | rfl <;> simp only [Nat.cast_one, Nat.cast_ofNat] at h <;>
    split_ifs <;> omega

/-! ### The labelling passes -/

section
variable {Kz : ℤ} {Fn : Fan Kz} {F : Frame} {x : ℕ → V} {G : Graph} {r : ℕ}

theorem Setup.orth_of_adj (S : Setup F x G r) {v w : ℕ} (h : G.Adj v w) :
    x v ⬝ᵥ x w = 0 := by
  rcases h with h | h
  · exact S.emb.orth _ h
  · rw [dotProduct_comm]; exact S.emb.orth _ h

/-- What is needed of a chosen neighbour `c.1` with direction `c.2`: it is in the plane,
at position `c.2` or opposite. -/
def ChosenOK (Fn : Fan Kz) (F : Frame) (x : ℕ → V) (G : Graph) (c : ℕ × ℕ) : Prop :=
  c.1 < G.n ∧ x c.1 ⬝ᵥ F.r = 0 ∧ (c.2 : ℤ) < 4 * Kz ∧
    (At Fn.u c.2 (F.c (x c.1)) ∨ At Fn.u (c.2 + 4 * Kz) (F.c (x c.1)))

theorem labelling_of_setup {K : ℕ} (hK : K = 1 ∨ K = 2) (hKz : Kz = K)
    (S : Setup F x G r) (chosen : List (ℕ × ℕ)) (hch : ∀ c ∈ chosen, ChosenOK Fn F x G c) :
    RingLabelling G K r chosen (label Fn F x) := by
  have hKpos := Fn.hK
  have hdir : ∀ c ∈ chosen, label Fn F x c.1 = 8 * K + c.2 := by
    intro c hc
    obtain ⟨c1, c2, c3, c4⟩ := hch c hc
    rcases c4 with c4 | c4
    · have := label_of_at (Fn := Fn) S c1 c2 c4 (by omega) (by omega)
      omega
    · have := label_of_at (Fn := Fn) S c1 c2 c4 (by omega) (by omega)
      omega
  refine ⟨?_, ?_, hdir, ?_, ?_, ?_⟩
  · intro v hv hvr
    by_cases h : x v ⬝ᵥ F.r = 0
    · obtain ⟨p, _, p0, p1, hl⟩ := label_planar (Fn := Fn) S hv h
      omega
    · have := (label_off (Fn := Fn) S hv hvr h).2
      omega
  · intro v hv hadj
    have h := S.planar_of_orth (S.orth_of_adj hadj)
    obtain ⟨p, _, p0, p1, hl⟩ := label_planar (Fn := Fn) S hv h
    omega
  · intro c hc w hw hrw hcw
    obtain ⟨c1, c2, c3, c4⟩ := hch c hc
    have h := S.planar_of_orth (S.orth_of_adj hrw)
    have := in_in (Fn := Fn) S c1 hw c2 h (S.orth_of_adj hcw)
    have := hdir c hc
    rcases hK with rfl | rfl <;> omega
  · intro e he h1 h2 h1r h2r
    have ho := S.emb.orth e he
    by_cases p1 : x e.1 ⬝ᵥ F.r = 0 <;> by_cases p2 : x e.2 ⬝ᵥ F.r = 0
    · have := in_in (Fn := Fn) S h1 h2 p1 p2 ho
      exact compat_in_in hK (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [dotProduct_comm] at ho
      have := off_in (Fn := Fn) S h2 h1 h2r p2 p1 ho
      exact (compat_off_in hK (by omega) (by omega) (by omega) (by omega)).2
    · have := off_in (Fn := Fn) S h1 h2 h1r p1 p2 ho
      exact (compat_off_in hK (by omega) (by omega) (by omega) (by omega)).1
    · have := off_off (Fn := Fn) S h1 h2 h1r h2r p1 p2 ho
      have a1 := (label_off (Fn := Fn) S h1 h1r p1).2
      have a2 := (label_off (Fn := Fn) S h2 h2r p2).2
      subst hKz
      exact compat_off_off hK (by omega) (by omega) this.1 this.2
  · intro v hv w hw hvr hwr hvw he ⟨h8, hev⟩
    have p1 : x v ⬝ᵥ F.r = 0 := by
      by_contra h
      have := (label_off (Fn := Fn) S hv hvr h).2
      omega
    have p2 : x w ⬝ᵥ F.r = 0 := by
      by_contra h
      have := (label_off (Fn := Fn) S hw hwr h).2
      omega
    exact in_inj (Fn := Fn) S hv hw hvw p1 p2 he (by omega)

end

/-! ### The frame at an edge -/

theorem c_first (F : Frame) {a : V} {t : ℝ} (ht : 0 < t) (h : F.a = t • a) :
    F.c a = (1 / t) • ((1, 0) : P2) := by
  have : a = (1 / t) • F.a := by
    rw [h, smul_smul, one_div, inv_mul_cancel₀ ht.ne', one_smul]
  rw [this, F.c_smul]
  simp [Frame.c, F.aa, F.ae]

theorem adj_ne {G : Graph} {x : ℕ → V} (hx : IsEmbedding G x) {v w : ℕ} (hv : v < G.n)
    (h : G.Adj v w) : v ≠ w := by
  rintro rfl
  have h0 : x v ⬝ᵥ x v = 0 := by
    rcases h with h | h <;> exact hx.orth _ h
  have := dot_self_pos (hx.ne_zero v hv)
  linarith

theorem orth_of_adj {G : Graph} {x : ℕ → V} (hx : IsEmbedding G x) {v w : ℕ}
    (h : G.Adj v w) : x v ⬝ᵥ x w = 0 := by
  rcases h with h | h
  · exact hx.orth _ h
  · rw [dotProduct_comm]; exact hx.orth _ h

/-- **The edge test is sound.**  If `G` is embedded and `a` is a neighbour of `r`, there is
a labelling for one cross with `a` in direction 0. -/
theorem ring1_sound {G : Graph} {x : ℕ → V} (hx : IsEmbedding G x) {r a : ℕ}
    (hr : r < G.n) (ha : a < G.n) (hra : G.Adj r a) :
    ∃ lab, RingLabelling G 1 r [(a, 0)] lab := by
  have ho := orth_of_adj hx hra
  obtain ⟨F, s, t, hs, ht, hFr, hFa⟩ := exists_frame (hx.ne_zero r hr) (hx.ne_zero a ha) ho
  have S : Setup F x G r := ⟨hx, hr, s, hs.ne', hFr⟩
  refine ⟨label fan1 F x, labelling_of_setup (Or.inl rfl) (by norm_num) S _ ?_⟩
  intro c hc
  simp only [List.mem_singleton] at hc
  subst hc
  refine ⟨ha, S.planar_of_orth ho, by norm_num, Or.inl ?_⟩
  have := at_even (u := fan1.u) 0 (x := F.c (x a)) (t := 1 / t) (by positivity)
    (by rw [c_first F ht hFa]; exact congrArg _ u1_0.symm)
  simpa using this

/-- **The ring test is sound.**  Let `x` embed `G`, and let `a ≠ b` be neighbours of `r`.
If `x a` and `x b` are not orthogonal there is a labelling for two crosses with `a` in
direction 0 and `b` in direction 2; if they are orthogonal there is one for a single
cross, again with directions 0 and 2. -/
theorem ring_sound' {G : Graph} {x : ℕ → V} (hx : IsEmbedding G x) {r a b : ℕ}
    (hr : r < G.n) (ha : a < G.n) (hb : b < G.n) (hab : a ≠ b)
    (hra : G.Adj r a) (hrb : G.Adj r b) :
    (x a ⬝ᵥ x b ≠ 0 → ∃ lab, RingLabelling G 2 r [(a, 0), (b, 2)] lab) ∧
    (x a ⬝ᵥ x b = 0 → ∃ lab, RingLabelling G 1 r [(a, 0), (b, 2)] lab) := by
  have ho := orth_of_adj hx hra
  have hob := orth_of_adj hx hrb
  obtain ⟨F0, s, t, hs, ht, hFr0, hFa0⟩ :=
    exists_frame (hx.ne_zero r hr) (hx.ne_zero a ha) ho
  have S0 : Setup F0 x G r := ⟨hx, hr, s, hs.ne', hFr0⟩
  have hbp0 := S0.planar_of_orth hob
  -- the second coordinate of `b` is not zero
  have hb2 : x b ⬝ᵥ F0.e ≠ 0 := by
    intro h0
    have hc : F0.c (x b) = ((x b ⬝ᵥ F0.a) * t) • F0.c (x a) := by
      rw [c_first F0 ht hFa0]
      ext <;> simp [Frame.c, h0]
      field_simp
    exact hx.not_parallel a ha b hb hab _ (F0.planar_parallel (S0.planar_of_orth ho) hbp0 hc)
  have hb1 : x b ⬝ᵥ F0.a = t * (x a ⬝ᵥ x b) := by
    rw [hFa0, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  constructor
  · intro hne
    have hb1' : x b ⬝ᵥ F0.a ≠ 0 := by rw [hb1]; exact mul_ne_zero ht.ne' hne
    -- reflect the frame if necessary
    obtain ⟨F, hFr, hFa, hpos⟩ : ∃ F : Frame, F.r = s • x r ∧ F.a = t • x a ∧
        0 < (x b ⬝ᵥ F.a) * (x b ⬝ᵥ F.e) := by
      rcases lt_or_gt_of_ne (mul_ne_zero hb1' hb2) with h | h
      · exact ⟨F0.flip, hFr0, hFa0, by simp [Frame.flip]; linarith⟩
      · exact ⟨F0, hFr0, hFa0, h⟩
    have S : Setup F x G r := ⟨hx, hr, s, hs.ne', hFr⟩
    have q1 : x b ⬝ᵥ F.a ≠ 0 := fun h => by rw [h, zero_mul] at hpos; exact lt_irrefl _ hpos
    have q2 : x b ⬝ᵥ F.e ≠ 0 := fun h => by rw [h, mul_zero] at hpos; exact lt_irrefl _ hpos
    let bb : P2 := (|x b ⬝ᵥ F.a|, |x b ⬝ᵥ F.e|)
    let Fn : Fan 2 := fan2 bb (abs_pos.mpr q1) (abs_pos.mpr q2)
    refine ⟨label Fn F x, labelling_of_setup (Or.inr rfl) (by norm_num) S _ ?_⟩
    intro c hc
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · refine ⟨ha, S.planar_of_orth ho, by norm_num, Or.inl ?_⟩
      have := at_even (u := Fn.u) 0 (x := F.c (x a)) (t := 1 / t) (by positivity)
        (by rw [c_first F ht hFa]; exact congrArg _ (u2_0 bb).symm)
      simpa using this
    · refine ⟨hb, S.planar_of_orth hob, by norm_num, ?_⟩
      rcases lt_or_gt_of_ne q1 with g | g
      · -- both coordinates negative: opposite the direction 2
        have g2 : x b ⬝ᵥ F.e < 0 := by nlinarith
        right
        have h1 : At Fn.u (2 * 1) (-(F.c (x b))) :=
          at_even (u := Fn.u) 1 (t := 1) one_pos (by
            rw [one_smul]; show _ = u2 bb 1
            rw [u2_1]; ext <;> simp [Frame.c, bb, abs_of_neg g, abs_of_neg g2])
        have h2 := Fn.at_neg h1
        simpa using h2
      · have g2 : 0 < x b ⬝ᵥ F.e := by nlinarith
        left
        have h1 : At Fn.u (2 * 1) (F.c (x b)) :=
          at_even (u := Fn.u) 1 (t := 1) one_pos (by
            rw [one_smul]; show _ = u2 bb 1
            rw [u2_1]; ext <;> simp [Frame.c, bb, abs_of_pos g, abs_of_pos g2])
        simpa using h1
  · intro heq
    have hb1' : x b ⬝ᵥ F0.a = 0 := by rw [hb1, heq, mul_zero]
    refine ⟨label fan1 F0 x, labelling_of_setup (Or.inl rfl) (by norm_num) S0 _ ?_⟩
    intro c hc
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · refine ⟨ha, S0.planar_of_orth ho, by norm_num, Or.inl ?_⟩
      have := at_even (u := fan1.u) 0 (x := F0.c (x a)) (t := 1 / t) (by positivity)
        (by rw [c_first F0 ht hFa0]; exact congrArg _ u1_0.symm)
      simpa using this
    · refine ⟨hb, hbp0, by norm_num, ?_⟩
      rcases lt_or_gt_of_ne hb2 with g | g
      · right
        have h1 : At fan1.u (2 * 1) (-(F0.c (x b))) :=
          at_even (u := fan1.u) 1 (t := -(x b ⬝ᵥ F0.e)) (by linarith) (by
            show _ = _ • u1 1
            rw [u1_1]; ext <;> simp [Frame.c, hb1'])
        have h2 := fan1.at_neg h1
        simpa using h2
      · left
        have h1 : At fan1.u (2 * 1) (F0.c (x b)) :=
          at_even (u := fan1.u) 1 (t := x b ⬝ᵥ F0.e) g (by
            show _ = _ • u1 1
            rw [u1_1]; ext <;> simp [Frame.c, hb1'])
        simpa using h1

/-- **Soundness of RING(2).**  If `G` is embeddable, the ring test passes at every centre `r`
and every two neighbours `a ≠ b` of `r`. -/
theorem ring_sound {G : Graph} (hG : Embeddable G) {r a b : ℕ}
    (hr : r < G.n) (ha : a < G.n) (hb : b < G.n) (hab : a ≠ b)
    (hra : G.Adj r a) (hrb : G.Adj r b) : RingPasses G r a b := by
  obtain ⟨x, hx⟩ := hG
  have h := ring_sound' hx hr ha hb hab hra hrb
  by_cases h0 : x a ⬝ᵥ x b = 0
  · exact Or.inr (h.2 h0)
  · exact Or.inl (h.1 h0)

/-- If the ring test fails at one centre and one pair of its neighbours, the graph is not
embeddable. -/
theorem ring_refutes {G : Graph} {r a b : ℕ}
    (hr : r < G.n) (ha : a < G.n) (hb : b < G.n) (hab : a ≠ b)
    (hra : G.Adj r a) (hrb : G.Adj r b) (h : ¬ RingPasses G r a b) : ¬ Embeddable G :=
  fun hG => h (ring_sound hG hr ha hb hab hra hrb)

end Ring
