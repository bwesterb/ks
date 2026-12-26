import RingReq.Main

/-! The ring test with colouring requirements is sound.

`ring1_req_sound` (edge), `ring2_req_sound` (path), and the forms the solver uses with the
bases fixed: `req1_sound_fixed`, `req2_sound_fixed`, `req2_refutes`. -/

open Matrix

namespace Ring

variable {G : Graph} {x : ℕ → V} {T : Finset (Finset ℕ)}

/-- The frame and the fan of one cross at an edge `r - a` (as in `ring1_sound`). -/
theorem ring1_setup (hx : IsEmbedding G x) {r a : ℕ} (hr : r < G.n) (ha : a < G.n)
    (hra : G.Adj r a) :
    ∃ F : Frame, Setup F x G r ∧ ∀ c ∈ [(a, 0)], ChosenOK fan1 F x G c := by
  have ho := orth_of_adj hx hra
  obtain ⟨F, s, t, hs, ht, hFr, hFa⟩ := exists_frame (hx.ne_zero r hr) (hx.ne_zero a ha) ho
  have S : Setup F x G r := ⟨hx, hr, s, hs.ne', hFr⟩
  refine ⟨F, S, ?_⟩
  intro c hc
  simp only [List.mem_singleton] at hc
  subst hc
  refine ⟨ha, S.planar_of_orth ho, by norm_num, Or.inl ?_⟩
  have := at_even (u := fan1.u) 0 (x := F.c (x a)) (t := 1 / t) (by positivity)
    (by rw [c_first F ht hFa]; exact congrArg _ u1_0.symm)
  simpa using this

/-- The frame and the fan of two crosses at a path `a - r - b` with `a`, `b` not orthogonal
(as in `ring_sound'`). -/
theorem ring2_setup (hx : IsEmbedding G x) {r a b : ℕ}
    (hr : r < G.n) (ha : a < G.n) (hb : b < G.n) (hab : a ≠ b)
    (hra : G.Adj r a) (hrb : G.Adj r b) (hne : x a ⬝ᵥ x b ≠ 0) :
    ∃ (F : Frame) (Fn : Fan 2), Setup F x G r ∧ ∀ c ∈ [(a, 0), (b, 2)], ChosenOK Fn F x G c := by
  have ho := orth_of_adj hx hra
  have hob := orth_of_adj hx hrb
  obtain ⟨F0, s, t, hs, ht, hFr0, hFa0⟩ :=
    exists_frame (hx.ne_zero r hr) (hx.ne_zero a ha) ho
  have S0 : Setup F0 x G r := ⟨hx, hr, s, hs.ne', hFr0⟩
  have hbp0 := S0.planar_of_orth hob
  have hb2 : x b ⬝ᵥ F0.e ≠ 0 := by
    intro h0
    have hc : F0.c (x b) = ((x b ⬝ᵥ F0.a) * t) • F0.c (x a) := by
      rw [c_first F0 ht hFa0]
      ext <;> simp [Frame.c, h0]
      field_simp
    exact hx.not_parallel a ha b hb hab _ (F0.planar_parallel (S0.planar_of_orth ho) hbp0 hc)
  have hb1 : x b ⬝ᵥ F0.a = t * (x a ⬝ᵥ x b) := by
    rw [hFa0, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have hb1' : x b ⬝ᵥ F0.a ≠ 0 := by rw [hb1]; exact mul_ne_zero ht.ne' hne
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
  refine ⟨F, Fn, S, ?_⟩
  intro c hc
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · refine ⟨ha, S.planar_of_orth ho, by norm_num, Or.inl ?_⟩
    have := at_even (u := Fn.u) 0 (x := F.c (x a)) (t := 1 / t) (by positivity)
      (by rw [c_first F ht hFa]; exact congrArg _ (u2_0 bb).symm)
    simpa using this
  · refine ⟨hb, S.planar_of_orth hob, by norm_num, ?_⟩
    rcases lt_or_gt_of_ne q1 with g | g
    · have g2 : x b ⬝ᵥ F.e < 0 := by nlinarith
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

/-- **The edge test with requirements is sound.**  `x` embeds `G`, the listed bases `T` are
triangles of `G`, and `G` has no colouring with respect to `T`.  Then at every edge `r - a`
one labelling passes the ring test for one cross and meets (R4) and (R5). -/
theorem ring1_req_sound (hx : IsEmbedding G x) (hT : Bases G T) (hU : RayUncolourable x T)
    {r a : ℕ} (hr : r < G.n) (ha : a < G.n) (hra : G.Adj r a) : ReqPasses1 G T r a := by
  obtain ⟨F, S, hch⟩ := ring1_setup hx hr ha hra
  exact ⟨label fan1 F x, labelling_of_setup (Or.inl rfl) (by norm_num) S _ hch,
    requirements_of_setup (by norm_num) S hT hU (hch _ (by simp)) (by simp)⟩

/-- **The path test with requirements is sound.**  As before, at a path `a - r - b` whose
ends have non-orthogonal rays: one labelling passes the ring test for two crosses and
meets (R4) and (R5) at `a` and at `b`. -/
theorem ring2_req_sound (hx : IsEmbedding G x) (hT : Bases G T) (hU : RayUncolourable x T)
    {r a b : ℕ} (hr : r < G.n) (ha : a < G.n) (hb : b < G.n) (hab : a ≠ b)
    (hra : G.Adj r a) (hrb : G.Adj r b) (hne : x a ⬝ᵥ x b ≠ 0) : ReqPasses2 G T r a b := by
  obtain ⟨F, Fn, S, hch⟩ := ring2_setup hx hr ha hb hab hra hrb hne
  exact ⟨label Fn F x, labelling_of_setup (Or.inr rfl) (by norm_num) S _ hch,
    requirements_of_setup (by norm_num) S hT hU (hch _ (by simp)) (by simp),
    requirements_of_setup (by norm_num) S hT hU (hch _ (by simp)) (by simp)⟩

/-- With the bases fixed, two neighbours of `r` that are not joined are not orthogonal. -/
theorem not_orth_of_fixed (hx : IsEmbedding G x) (hfix : FixedBases G x) {r a b : ℕ}
    (hr : r < G.n) (ha : a < G.n) (hb : b < G.n) (hab : a ≠ b)
    (hra : G.Adj r a) (hrb : G.Adj r b) (hnab : ¬G.Adj a b) : x a ⬝ᵥ x b ≠ 0 := fun h =>
  hnab (hfix r hr a ha b hb (adj_ne hx hr hra) (adj_ne hx hr hrb) hab (orth_of_adj hx hra)
    (orth_of_adj hx hrb) h).2.2

/-- With the bases fixed, only the chosen rays and their partners lie on a chosen cross. -/
theorem strict_of_setup {Kz : ℤ} {Fn : Fan Kz} {F : Frame} {r K : ℕ} (hK : K = 1 ∨ K = 2)
    (hKz : Kz = K) (S : Setup F x G r) (hfix : FixedBases G x) (chosen : List (ℕ × ℕ))
    (hch : ∀ c ∈ chosen, ChosenOK Fn F x G c)
    (hall : ∀ p : ℕ, p % 2 = 0 → ∃ c ∈ chosen, c.2 % 2 = 0 ∧ (p + 2 * K - c.2 % (2 * K)) % (2 * K) = 0) :
    Strict G K r chosen (label Fn F x) := by
  subst hKz
  intro v hv hvr h8 he
  have p1 : x v ⬝ᵥ F.r = 0 := by
    by_contra h
    have := (label_off (Fn := Fn) S hv hvr h).2
    omega
  obtain ⟨p, hat, p0, p8, hl⟩ := label_planar (Fn := Fn) S hv p1
  obtain ⟨c, hc, cev, hmod⟩ := hall p.toNat (by omega)
  obtain ⟨c1, c2, c3, c4⟩ := hch c hc
  refine ⟨c, hc, ?_⟩
  obtain ⟨s, hs, hFr⟩ := S.par
  have orth_r : ∀ w, x w ⬝ᵥ F.r = 0 → x r ⬝ᵥ x w = 0 := by
    intro w hw
    rw [hFr, dotProduct_smul, smul_eq_mul] at hw
    rw [dotProduct_comm]
    simpa [hs] using hw
  -- the position of the chosen ray
  obtain ⟨pc, hpc, hatc⟩ : ∃ pc : ℤ, (pc = c.2 ∨ pc = c.2 + 4 * (K : ℤ)) ∧
      At Fn.u pc (F.c (x c.1)) := by
    rcases c4 with h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  have hd : (p = pc ∨ p = pc + 4 * (K : ℤ) ∨ p = pc - 4 * (K : ℤ)) ∨
      (p - pc = 2 * (K : ℤ) ∨ p - pc = -(2 * (K : ℤ)) ∨ p - pc = 6 * (K : ℤ) ∨
        p - pc = -(6 * (K : ℤ))) := by
    rcases hK with rfl | rfl <;> omega
  rcases hd with hd | hd
  · left
    obtain ⟨κ, hκ⟩ := Fn.parallel_of_even hatc hat (by omega) hd
    have hp := F.planar_parallel c2 p1 hκ
    by_contra hne
    exact S.emb.not_parallel c.1 c1 v hv (Ne.symm hne) κ hp
  · right
    have hz := Fn.zero_quarter hatc hat (by omega) (by omega) hd
    rw [F.pd_c, c2, zero_mul, sub_zero] at hz
    have hrc := orth_r _ c2
    have hrv := orth_r _ p1
    have ne1 : r ≠ c.1 := by
      intro h
      rw [← h] at hrc
      have := dot_self_pos (S.emb.ne_zero r S.hr); linarith
    have ne2 : c.1 ≠ v := by
      intro h
      rw [← h] at hz
      have := dot_self_pos (S.emb.ne_zero _ c1); linarith
    have := hfix r S.hr c.1 c1 v hv ne1 (Ne.symm hvr) ne2 hrc hrv hz
    exact ⟨this.2.1, this.2.2⟩

/-- **The edge test as the solver uses it** (`deadQ`): bases fixed. -/
theorem req1_sound_fixed (hx : IsEmbedding G x) (hfix : FixedBases G x) (hT : Bases G T)
    (hU : RayUncolourable x T) {r a : ℕ} (hr : r < G.n) (ha : a < G.n) (hra : G.Adj r a) :
    ReqPassesFixed1 G T r a := by
  obtain ⟨F, S, hch⟩ := ring1_setup hx hr ha hra
  refine ⟨label fan1 F x, labelling_of_setup (Or.inl rfl) (by norm_num) S _ hch,
    strict_of_setup (Or.inl rfl) (by norm_num) S hfix _ hch ?_,
    requirements_of_setup (by norm_num) S hT hU (hch _ (by simp)) (by simp)⟩
  intro p hp
  exact ⟨(a, 0), by simp, by simp, by simp; omega⟩

/-- **The path test as the solver uses it** (`deadQ2`): bases fixed, `a`, `b` neighbours of
`r` that are not joined. -/
theorem req2_sound_fixed (hx : IsEmbedding G x) (hfix : FixedBases G x) (hT : Bases G T)
    (hU : RayUncolourable x T) {r a b : ℕ} (hr : r < G.n) (ha : a < G.n) (hb : b < G.n)
    (hab : a ≠ b) (hra : G.Adj r a) (hrb : G.Adj r b) (hnab : ¬G.Adj a b) :
    ReqPassesFixed2 G T r a b := by
  obtain ⟨F, Fn, S, hch⟩ := ring2_setup hx hr ha hb hab hra hrb
    (not_orth_of_fixed hx hfix hr ha hb hab hra hrb hnab)
  refine ⟨label Fn F x, labelling_of_setup (Or.inr rfl) (by norm_num) S _ hch,
    strict_of_setup (Or.inr rfl) (by norm_num) S hfix _ hch ?_,
    requirements_of_setup (by norm_num) S hT hU (hch _ (by simp)) (by simp),
    requirements_of_setup (by norm_num) S hT hU (hch _ (by simp)) (by simp)⟩
  intro p hp
  by_cases h4 : p % 4 = 0
  · exact ⟨(a, 0), by simp, by simp, by simp; omega⟩
  · exact ⟨(b, 2), by simp, by simp, by simp; omega⟩

/-- **The clause of the solver is sound** (path).  `G` is a partial graph.  If the path test
with requirements fails at `a - r - b`, there is no set of rays `x` such that the pairs of
`G` are orthogonal, every base of `x` is a triangle of `G`, and `x` has no colouring with
respect to the listed bases.  So `G` is below no solution with these bases. -/
theorem req2_refutes (hT : Bases G T) {r a b : ℕ} (hr : r < G.n)
    (ha : a < G.n) (hb : b < G.n) (hab : a ≠ b) (hra : G.Adj r a) (hrb : G.Adj r b)
    (hnab : ¬G.Adj a b) (h : ¬ReqPassesFixed2 G T r a b) :
    ¬∃ x, IsEmbedding G x ∧ FixedBases G x ∧ RayUncolourable x T := fun ⟨_, hx, hfix, hU⟩ =>
  h (req2_sound_fixed hx hfix hT hU hr ha hb hab hra hrb hnab)

/-- **The clause of the solver is sound** (edge). -/
theorem req1_refutes (hT : Bases G T) {r a : ℕ} (hr : r < G.n)
    (ha : a < G.n) (hra : G.Adj r a) (h : ¬ReqPassesFixed1 G T r a) :
    ¬∃ x, IsEmbedding G x ∧ FixedBases G x ∧ RayUncolourable x T := fun ⟨_, hx, hfix, hU⟩ =>
  h (req1_sound_fixed hx hfix hT hU hr ha hra)

/-- The same for a graph that has no colouring itself (for example the full graph of a
Kochen-Specker system): the path test with requirements passes at every path. -/
theorem req2_sound_graph (hx : IsEmbedding G x) (hfix : FixedBases G x) (hT : Bases G T)
    (hU : Uncolourable G T) {r a b : ℕ} (hr : r < G.n) (ha : a < G.n) (hb : b < G.n)
    (hab : a ≠ b) (hra : G.Adj r a) (hrb : G.Adj r b) (hnab : ¬G.Adj a b) :
    ReqPassesFixed2 G T r a b :=
  req2_sound_fixed hx hfix hT (ray_uncol hx hT hU) hr ha hb hab hra hrb hnab

/-- If `H` is a graph without colouring embedded by `x`, the rays have no colouring;
so every subgraph `G` of `H` with the same listed bases inherits `RayUncolourable`. -/
theorem rayUncolourable_of_supergraph {H : Graph} (hx : IsEmbedding H x) (hT : Bases H T)
    (hU : Uncolourable H T) : RayUncolourable x T := ray_uncol hx hT hU

end Ring
