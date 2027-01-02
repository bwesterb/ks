import MissingSignPaths.Main

/-! # Six choices are included (math-model 107q, section 1)

`planes_same` follows `FieldRecovered.found` up to the product of the two ends; there only the plane of the axis is used. -/

open TriangleRules OneFailure AnyDeletion FieldRecovered

namespace FourSignPaths

variable {V : Type} {G : SimpleGraph V} {F : Fin 3 → V} {S : Set V} {a b : V → Fin 3 → ℝ}

set_option maxHeartbeats 1600000 in
theorem planes_same [Fintype V] (T : Two G F S a b) {n m : ℝ} (m0 : 0 < m) (mn : m < n) (u : n ^ 2 + m ^ 2 = 1) (D : Turn S a b (m ^ 2))
    (Sg : ∀ s ∈ S, a s 0 = 0 → b s 1 * b s 2 = a s 1 * a s 2) (no : ∀ t ∈ S, ¬∀ i, a t i ≠ 0) : False := by
  have n0 : 0 < n := m0.trans mn
  have half : m ^ 2 ≠ 1 / 2 := fun h => by nlinarith
  obtain ⟨hx, eG⟩ := isKS T.A T.nc
  -- the two blockers by the sign of their slope
  have squares : ∀ s ∈ S, a s 0 = 0 → a s 1 ^ 2 = n ^ 2 ∧ a s 2 ^ 2 = m ^ 2 ∧ b s 1 ^ 2 = m ^ 2 ∧ b s 2 ^ 2 = n ^ 2 := fun s hs h => by
    obtain ⟨g1, g2, g3, g4⟩ := D 0 s hs h
    exact ⟨by linarith [g1, show a s 1 ^ 2 = a s (0 + 1) ^ 2 from rfl], g2, g3, by linarith [g4, show b s 2 ^ 2 = b s (0 + 2) ^ 2 from rfl]⟩
  have sign : ∀ s ∈ S, a s 0 = 0 → ∃ o, a s 1 * a s 2 = FieldRecovered.sg o * (n * m) := fun s hs h => by
    obtain ⟨g1, g2, -, -⟩ := squares s hs h
    have : (a s 1 * a s 2 - n * m) * (a s 1 * a s 2 + n * m) = 0 := by linear_combination (a s 2 ^ 2) * g1 + n ^ 2 * g2
    rcases mul_eq_zero.1 this with h | h
    exacts [⟨true, by simp only [FieldRecovered.sg, cond_true]; linarith⟩, ⟨false, by simp only [FieldRecovered.sg, cond_false]; linarith⟩]
  have uq : ∀ s ∈ S, ∀ s' ∈ S, a s 0 = 0 → a s' 0 = 0 → a s 1 * a s 2 = a s' 1 * a s' 2 → s = s' := fun s hs s' hs' h h' e => by
    obtain ⟨g1, g2, -, -⟩ := squares s hs h; obtain ⟨g1', g2', -, -⟩ := squares s' hs' h'
    refine T.A.para (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) h h' (mul_right_cancel₀ (T.side hs (by decide : (0 : Fin 3) ≠ 1) h) ?_)
    linear_combination (a s' 2) * g1 - (a s' 2) * g1' - (a s' 1) * e
  obtain ⟨c1, c2, h1, h2, z1, z2, k1, k2⟩ : ∃ c1 c2, c1 ∈ S ∧ c2 ∈ S ∧ a c1 0 = 0 ∧ a c2 0 = 0 ∧ a c1 1 * a c1 2 = n * m ∧ a c2 1 * a c2 2 = -(n * m) := by
    obtain ⟨s, hs, s', hs', ne, z, z'⟩ := T.pair 0
    obtain ⟨o, ho⟩ := sign s hs z; obtain ⟨o', ho'⟩ := sign s' hs' z'
    cases o <;> cases o' <;> simp only [FieldRecovered.sg, cond_true, cond_false, one_mul, neg_mul] at ho ho'
    exacts [absurd (uq s hs s' hs' z z' (ho.trans ho'.symm)) ne, ⟨s', s, hs', hs, z', z, ho', ho⟩, ⟨s, s', hs, hs', z, z', ho, ho'⟩, absurd (uq s hs s' hs' z z' (ho.trans ho'.symm)) ne]
  have cS : ∀ s, cen c1 c2 s ∈ S := fun s => by cases s; exacts [h2, h1]
  have c0 : ∀ s, a (cen c1 c2 s) 0 = 0 := fun s => by cases s; exacts [z2, z1]
  have cp : ∀ s, a (cen c1 c2 s) 1 * a (cen c1 c2 s) 2 = FieldRecovered.sg s * (n * m) := fun s => by cases s <;> simp only [FieldRecovered.sg, cen, cond_true, cond_false]; exacts [by linarith, by linarith]
  have mk : ∀ {c : V → Fin 3 → ℝ} {p q : ℝ}, 0 < p → 0 < q → p ^ 2 + q ^ 2 = 1 → (∀ s, c (cen c1 c2 s) 0 = 0) → (∀ s, c (cen c1 c2 s) 1 ^ 2 = p ^ 2) → (∀ s, c (cen c1 c2 s) 1 * c (cen c1 c2 s) 2 = FieldRecovered.sg s * (p * q)) → Ctr c c1 c2 p q :=
    fun {c p q} hp hq e z h h' => ⟨e, z, fun s => by
      have n1 : c (cen c1 c2 s) 1 ≠ 0 := fun k => by have := h s; rw [k] at this; have : 0 < p ^ 2 := by positivity
                                                     linarith
      refine ⟨c (cen c1 c2 s) 1 / p, div_ne_zero n1 hp.ne', by field_simp, mul_left_cancel₀ n1 ?_⟩
      rw [h' s, show c (cen c1 c2 s) 1 * (c (cen c1 c2 s) 1 / p * (FieldRecovered.sg s * q)) = c (cen c1 c2 s) 1 ^ 2 * (FieldRecovered.sg s * q) / p by ring, h s]
      field_simp⟩
  have A : Ctr a c1 c2 n m := mk n0 m0 u c0 (fun s => (squares _ (cS s) (c0 s)).1) cp
  have B : Ctr b c1 c2 m n := mk m0 n0 (by linarith) (fun s => (T.zero (cS s) 0).2 (c0 s)) (fun s => (squares _ (cS s) (c0 s)).2.2.1) fun s => by
    rw [show b (cen c1 c2 s) 1 * b (cen c1 c2 s) 2 = a (cen c1 c2 s) 1 * a (cen c1 c2 s) 2 from Sg _ (cS s) (c0 s), cp]; ring
  have hB : ∀ s, s ∈ blockers G S (F 0) ↔ s = c1 ∨ s = c2 := fun s => by
    refine ⟨fun ⟨hs, h⟩ => ?_, ?_⟩
    · have z := T.A.zero_of h
      obtain ⟨o, ho⟩ := sign s hs z
      cases o <;> simp only [FieldRecovered.sg, cond_true, cond_false, one_mul, neg_mul] at ho
      exacts [Or.inr (uq s hs c2 h2 z z2 (ho.trans k2.symm)), Or.inl (uq s hs c1 h1 z z1 (ho.trans k1.symm))]
    · rintro (rfl | rfl)
      exacts [⟨h1, (T.A.adjF (T.out h1 0)).2 z1⟩, ⟨h2, (T.A.adjF (T.out h2 0)).2 z2⟩]
  have dc : SignField.DeletionColouring G S (F 0) := ⟨T.fail.out 0, T.fail.indep, fun p q r hb np nq nr => by
    rcases T.fail.met p q r hb with k | k | k | k
    · exact Or.inl k
    · exact Or.inr (Or.inl k)
    · exact Or.inr (Or.inr k)
    · rcases k 0 with k | k | k; exacts [absurd k.symm np, absurd k.symm nq, absurd k.symm nr]⟩
  have hB' := hB; have dc' := dc
  rw [← eG] at hB' dc'
  obtain ⟨s, y, z, st, fy, fz⟩ := conflict hx dc' hB'
  obtain ⟨c, o, i, I⟩ := exists_inv T A B hB hx eG fy
  obtain ⟨c', o', i', I'⟩ := exists_inv T A B hB hx eG fz
  have lf := leaf_free hx hB' st; have lf' := leaf_free hx hB' st.swap
  have st0 := st.1
  rw [eG] at lf lf' st0
  have y0 : a y 0 ≠ 0 := fun e => lf ((T.A.adjF st.2.1.symm).2 e).symm
  have z0 : a z 0 ≠ 0 := fun e => lf' ((T.A.adjF st.2.2.symm).2 e).symm
  have y0' : b y 0 ≠ 0 := fun e => lf ((T.B.adjF st.2.1.symm).2 e).symm
  have z0' : b z 0 ≠ 0 := fun e => lf' ((T.B.adjF st.2.2.symm).2 e).symm
  have E1 := A.perp T.A st0.1 y0 z0 st0.2.2
  have E2 := B.perp T.B st0.1 y0' z0' st0.2.2
  rw [I.fst, I'.fst] at E1; rw [I.snd, I'.snd] at E2
  generalize hd : n ^ 2 - m ^ 2 = d at *
  have hd' : m ^ 2 - n ^ 2 = -d := by linarith
  rw [hd'] at E2
  have nm := mul_pos n0 m0
  have d0 : 0 < d := by rw [← hd]; nlinarith
  have d1 : d < 1 := by have : 0 < m ^ 2 := by positivity
                        linarith
  have dk : d ^ 2 = 1 - (2 * (n * m)) ^ 2 := by rw [← hd]; linear_combination (n ^ 2 + m ^ 2 + 1) * u
  have K1 : 2 * (n * m) < 1 := by nlinarith [sq_pos_of_pos (sub_pos.2 mn)]
  -- both ends have the high value
  have hi := ends T n0 m0 u D half (fun t ht k => absurd k (no t ht)) o I.mem I.c0
  have hi' := ends T n0 m0 u D half (fun t ht k => absurd k (no t ht)) o' I'.mem I'.c0
  have big : 1 ≤ (hh n m o (a c) * hh m n o (b c)) ^ 2 * (hh n m o' (a c') * hh m n o' (b c')) ^ 2 := by
    have e : ((d ^ i * d ^ i') * ((-d) ^ i * (-d) ^ i')) ^ 2 * ((hh n m o (a c) * hh m n o (b c)) ^ 2 * (hh n m o' (a c') * hh m n o' (b c')) ^ 2) = 1 := by
      have f1 : d ^ i * hh n m o (a c) * (d ^ i' * hh n m o' (a c')) = -1 := by linarith
      have f2 : (-d) ^ i * hh m n o (b c) * ((-d) ^ i' * hh m n o' (b c')) = -1 := by linarith
      calc _ = (d ^ i * hh n m o (a c) * (d ^ i' * hh n m o' (a c'))) ^ 2 * ((-d) ^ i * hh m n o (b c) * ((-d) ^ i' * hh m n o' (b c'))) ^ 2 := by ring
        _ = 1 := by rw [f1, f2]; norm_num
    have l : ((d ^ i * d ^ i') * ((-d) ^ i * (-d) ^ i')) ^ 2 ≤ 1 := by
      have : ((d ^ i * d ^ i') * ((-d) ^ i * (-d) ^ i')) ^ 2 = (d ^ (i + i')) ^ 4 := by
        have : ((-d) ^ i * (-d) ^ i') ^ 2 = (d ^ i * d ^ i') ^ 2 := by rw [← pow_add, ← pow_add, ← pow_mul, ← pow_mul, mul_comm, pow_mul, pow_mul, neg_sq]
        rw [mul_pow, this, pow_add]; ring
      rw [this]; exact pow_le_one₀ (by positivity) (pow_le_one₀ d0.le d1.le)
    rw [← e]
    exact mul_le_of_le_one_left (by positivity) l
  -- both ends are blockers of other axes
  have lo : (hh n m o (a c) * hh m n o (b c)) ^ 2 < 1 := by
    rcases hi with h | h | h
    · rw [h]; exact pow_lt_one₀ nm.le (by nlinarith) two_ne_zero
    · rw [h]; exact pow_lt_one₀ (by nlinarith) (by nlinarith) two_ne_zero
    · exact absurd h.1 (no c I.mem)
  have lo' : (hh n m o' (a c') * hh m n o' (b c')) ^ 2 < 1 := by
    rcases hi' with h | h | h
    · rw [h]; exact pow_lt_one₀ nm.le (by nlinarith) two_ne_zero
    · rw [h]; exact pow_lt_one₀ (by nlinarith) (by nlinarith) two_ne_zero
    · exact absurd h.1 (no c' I'.mem)
  exact absurd ((mul_le_of_le_one_right (sq_nonneg _) lo'.le).trans_lt lo) (not_lt.2 big)

/-- With equal squares in a plane the products of two different blockers are opposite. -/
theorem opp (T : Two G F S a b) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {s t : V} (hs : s ∈ S) (ht : t ∈ S) (s0 : a s i = 0) (t0 : a t i = 0) (n : s ≠ t)
    (e1 : a s j ^ 2 = a t j ^ 2) (e2 : a s k ^ 2 = a t k ^ 2) : a s j * a s k = -(a t j * a t k) := by
  have sq : (a s j * a s k) ^ 2 = (a t j * a t k) ^ 2 := by rw [mul_pow, mul_pow, e1, e2]
  refine (sq_eq_sq_iff_eq_or_eq_neg.1 sq).resolve_left fun e => n (T.A.para ij ik jk s0 t0 ?_)
  refine mul_left_cancel₀ (mul_ne_zero (T.side hs ij s0) (T.side ht ij t0)) ?_
  linear_combination (a t j * a t k) * e1 - (a t j) ^ 2 * e

/-- **All squared blocker coordinates stay fixed** when all of `S` lies in the planes, for any number of rays in `S`. -/
theorem kept_of_planes [Fintype V] (T : Two G F S a b) (pl : ∀ s ∈ S, ∃ i, a s i = 0) : Kept S a b := by
  by_contra K
  obtain ⟨p, p0, p1, half, D⟩ := exists_turn T K
  have rs : √p ^ 2 = p := Real.sq_sqrt p0.le
  have rt : √(1 - p) ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
  have no : ∀ t ∈ S, ¬∀ i, a t i ≠ 0 := fun t ht k => by obtain ⟨i, h⟩ := pl t ht; exact k i h
  have no' : ∀ t ∈ S, ¬∀ i, b t i ≠ 0 := fun t ht k => by obtain ⟨i, h⟩ := pl t ht; exact k i ((T.zero ht i).2 h)
  -- one reflection makes the slopes in the plane of the first axis equal
  have main : ∀ {a b : V → Fin 3 → ℝ} {p : ℝ}, Two G F S a b → Turn S a b p → (∀ t ∈ S, ¬∀ i, a t i ≠ 0) → 0 < p → p < 1 / 2 → False := fun {a b p} T D no p0 half => by
    have rs : √p ^ 2 = p := Real.sq_sqrt p0.le
    have rt : √(1 - p) ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
    have D0 : ∀ s ∈ S, a s 0 = 0 → a s 1 ^ 2 = 1 - p ∧ a s 2 ^ 2 = p ∧ b s 1 ^ 2 = p ∧ b s 2 ^ 2 = 1 - p := fun s hs h => D 0 s hs h
    obtain ⟨e, e2, he⟩ := eta T (i := 0) (j := 1) (k := 2) (by decide) (by decide) (fun s hs h => by obtain ⟨d1, d2, d3, d4⟩ := D0 s hs h; rw [mul_pow, mul_pow, d1, d2, d3, d4]; ring)
      fun s hs t ht hs0 ht0 => by
        obtain ⟨d1, d2, d3, d4⟩ := D0 s hs hs0; obtain ⟨e1, e2, e3, e4⟩ := D0 t ht ht0
        by_cases n : s = t
        · subst n
          linear_combination (b s 2 ^ 2) * d3 + p * d4 - (a s 2 ^ 2) * d1 - (1 - p) * d2
        · have o1 := opp T (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) hs ht hs0 ht0 n (by rw [d1, e1]) (by rw [d2, e2])
          have o2 := opp T.symm (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) hs ht ((T.zero hs 0).2 hs0) ((T.zero ht 0).2 ht0) n (by rw [d3, e3]) (by rw [d4, e4])
          linear_combination (b t 1 * b t 2) * o2 - (a t 1 * a t 2) * o1 - (b t 2 ^ 2) * e3 - p * e4 + (a t 2 ^ 2) * e1 + (1 - p) * e2
    have T' := T.flip (fun i => if i = 1 then e else 1) fun i => by split_ifs; exacts [e2, one_pow 2]
    have D' : Turn S a (fun v i => (if i = 1 then e else 1) * b v i) (√p ^ 2) := fun i s hs h => by
      obtain ⟨d1, d2, d3, d4⟩ := D i s hs h
      have q : ∀ l, ((if l = 1 then e else 1) * b s l) ^ 2 = b s l ^ 2 := fun l => by rw [mul_pow]; split_ifs; exacts [by rw [e2, one_mul], by rw [one_pow, one_mul]]
      rw [rs]
      exact ⟨d1, d2, (q _).trans d3, (q _).trans d4⟩
    refine planes_same T' (Real.sqrt_pos.2 p0) (Real.sqrt_lt_sqrt p0.le (by linarith : p < 1 - p)) (by rw [rs, rt]; ring) D' (fun s hs h => ?_) no
    have h1 : e * b s 1 * (1 * b s 2) = a s 1 * a s 2 := by linear_combination e * he s hs h + (a s 1 * a s 2) * e2
    simpa using h1
  rcases lt_or_gt_of_ne half with l | l
  · exact main T D no p0 l
  · exact main T.symm (D.symm T) no' (by linarith) (by linarith)

end FourSignPaths
