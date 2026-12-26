import Sines.Checker
import Sines.Geometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! If the checker accepts, the graph is not embeddable. -/

open scoped InnerProductSpace
open InnerProductGeometry

namespace Sines

/-! ### Reading exponents back from the packed number -/

/-- the exponent of the variable `k` -/
def coef (k : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, k') :: l => (if k' = k then m else 0) + coef k l

/-- the logarithm of the product -/
noncomputable def ev (L : ℕ → ℝ) : List (ℕ × ℕ) → ℝ
  | [] => 0
  | (m, k) :: l => m * L k + ev L l

theorem ev_append (L : ℕ → ℝ) (l l' : List (ℕ × ℕ)) : ev L (l ++ l') = ev L l + ev L l' := by
  induction l with
  | nil => simp [ev]
  | cons a l ih => simp [ev, ih, add_assoc]

theorem coef_le_total (k : ℕ) (l : List (ℕ × ℕ)) : coef k l ≤ total l := by
  induction l with
  | nil => simp [coef, total]
  | cons a l ih => simp only [coef, total]; split <;> omega

theorem exists_bound (l : List (ℕ × ℕ)) : ∃ K, ∀ e ∈ l, e.2 < K := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨K, h⟩ := ih
    refine ⟨max K (a.2 + 1), ?_⟩
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · omega
    · have := h e he; omega

theorem pack_eq_sum (l : List (ℕ × ℕ)) (K : ℕ) (h : ∀ e ∈ l, e.2 < K) :
    pack l = ∑ k ∈ Finset.range K, coef k l * (2 ^ 16) ^ k := by
  induction l with
  | nil => simp [pack, coef]
  | cons a l ih =>
    have ha : a.2 < K := h a (by simp)
    simp only [pack, coef, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [← ih fun e he => h e (by simp [he]), Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 ha),
      pow_mul]

theorem ev_eq_sum (L : ℕ → ℝ) (l : List (ℕ × ℕ)) (K : ℕ) (h : ∀ e ∈ l, e.2 < K) :
    ev L l = ∑ k ∈ Finset.range K, (coef k l : ℝ) * L k := by
  induction l with
  | nil => simp [ev, coef]
  | cons a l ih =>
    have ha : a.2 < K := h a (by simp)
    simp only [ev, coef, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [← ih fun e he => h e (by simp [he]), Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 ha)]

theorem digits_unique (B K : ℕ) : ∀ f g : ℕ → ℕ, (∀ k, f k < B) → (∀ k, g k < B) →
    ∑ k ∈ Finset.range K, f k * B ^ k = ∑ k ∈ Finset.range K, g k * B ^ k →
    ∀ k < K, f k = g k := by
  induction K with
  | zero => intro f g _ _ _ k hk; omega
  | succ K ih =>
    intro f g hf hg h
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hf 0)
    have shift : ∀ u : ℕ → ℕ, ∑ k ∈ Finset.range (K + 1), u k * B ^ k =
        u 0 + B * ∑ k ∈ Finset.range K, u (k + 1) * B ^ k := by
      intro u
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [shift f, shift g] at h
    have h0 : f 0 = g 0 := by
      have := congrArg (· % B) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] using this
    rw [h0] at h
    have h1 := Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel h)
    intro k hk
    cases k with
    | zero => exact h0
    | succ k =>
      exact ih (fun k => f (k + 1)) (fun k => g (k + 1)) (fun k => hf (k + 1))
        (fun k => hg (k + 1))
        h1 k (Nat.lt_of_succ_lt_succ hk)

theorem ev_eq_of_pack_eq (L : ℕ → ℝ) {l l' : List (ℕ × ℕ)} (h : total l < 2 ^ 16)
    (h' : total l' < 2 ^ 16) (e : pack l = pack l') : ev L l = ev L l' := by
  obtain ⟨K, hK⟩ := exists_bound (l ++ l')
  have h1 : ∀ e ∈ l, e.2 < K := fun e he => hK e (by simp [he])
  have h2 : ∀ e ∈ l', e.2 < K := fun e he => hK e (by simp [he])
  rw [pack_eq_sum l K h1, pack_eq_sum l' K h2] at e
  have := digits_unique (2 ^ 16) K (fun k => coef k l) (fun k => coef k l')
    (fun k => (coef_le_total k l).trans_lt h) (fun k => (coef_le_total k l').trans_lt h') e
  rw [ev_eq_sum L l K h1, ev_eq_sum L l' K h2]
  exact Finset.sum_congr rfl fun k hk => by rw [this k (Finset.mem_range.1 hk)]

/-! ### The adjacency matrix -/

theorem mem_of_adj {n : ℕ} (hn : n ≤ 32) {edges : List (ℕ × ℕ)}
    (h : ∀ e ∈ edges, e.1 < n ∧ e.2 < n) {u v : ℕ}
    (ha : adj (mask edges) u v = true) : (u, v) ∈ edges ∨ (v, u) ∈ edges := by
  induction edges with
  | nil => simp [adj, mask] at ha
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    have hab := h (a, b) (by simp)
    simp only [adj, mask, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Nat.blt_eq] at ha ih
    obtain ⟨hv, (ha | ha) | ha⟩ := ha
    · have : a = u ∧ b = v := by simp only at hab; omega
      simp [this]
    · have : b = u ∧ a = v := by simp only at hab; omega
      simp [this]
    · rcases ih (fun e he => h e (by simp [he])) ⟨hv, ha⟩ with h | h <;> simp [h]

/-! ### The logarithms -/

/-- logarithm of the variable `k` -/
noncomputable def lg (x : ℕ → E) (k : ℕ) : ℝ :=
  if k % 2 = 1 then Real.log (Real.cos (angle (x (k / 2 / 32)) (x (k / 2 % 32))) ^ 2)
  else Real.log (Real.sin (angle (x (k / 2 / 32)) (x (k / 2 % 32))) ^ 2)

theorem lg_nonpos (x : ℕ → E) (k : ℕ) : lg x k ≤ 0 := by
  unfold lg
  split
  · exact Real.log_nonpos (sq_nonneg _) (Real.cos_sq_le_one _)
  · exact Real.log_nonpos (sq_nonneg _) (Real.sin_sq_le_one _)

theorem lg_cos (x : ℕ → E) {u v : ℕ} (hu : u < 32) (hv : v < 32) :
    lg x (key 1 u v) = Real.log (Real.cos (angle (x u) (x v)) ^ 2) := by
  unfold key lg
  cases Nat.ble u v
  · have h1 : (2 * (32 * u + v) + 1) % 2 = 1 := by omega
    have h2 : (2 * (32 * u + v) + 1) / 2 / 32 = u := by omega
    have h3 : (2 * (32 * u + v) + 1) / 2 % 32 = v := by omega
    simp only [Bool.cond_false, h1, h2, h3, ite_true]
  · have h1 : (2 * (32 * v + u) + 1) % 2 = 1 := by omega
    have h2 : (2 * (32 * v + u) + 1) / 2 / 32 = v := by omega
    have h3 : (2 * (32 * v + u) + 1) / 2 % 32 = u := by omega
    simp only [Bool.cond_true, h1, h2, h3, ite_true, angle_comm (x v)]

theorem lg_sin (x : ℕ → E) {u v : ℕ} (hu : u < 32) (hv : v < 32) :
    lg x (key 0 u v) = Real.log (Real.sin (angle (x u) (x v)) ^ 2) := by
  unfold key lg
  cases Nat.ble u v
  · have h1 : ¬ (2 * (32 * u + v) + 0) % 2 = 1 := by omega
    have h2 : (2 * (32 * u + v) + 0) / 2 / 32 = u := by omega
    have h3 : (2 * (32 * u + v) + 0) / 2 % 32 = v := by omega
    simp only [Bool.cond_false, h1, h2, h3, ite_false]
  · have h1 : ¬ (2 * (32 * v + u) + 0) % 2 = 1 := by omega
    have h2 : (2 * (32 * v + u) + 0) / 2 / 32 = v := by omega
    have h3 : (2 * (32 * v + u) + 0) / 2 % 32 = u := by omega
    simp only [Bool.cond_true, h1, h2, h3, ite_false, angle_comm (x v)]

/-- What the checker knows about an embedded graph. -/
structure Ctx (n A : ℕ) (x : ℕ → E) : Prop where
  hn : n ≤ 32
  ne : ∀ i < n, x i ≠ 0
  np : ∀ i < n, ∀ j < n, i ≠ j → ∀ r : ℝ, x j ≠ r • x i
  adj : ∀ u v, adj A u v = true → u < n ∧ v < n ∧ ⟪x u, x v⟫_ℝ = 0

section
variable {n A : ℕ} {x : ℕ → E}

theorem ne_of_beq {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := by
  rintro rfl
  rw [Nat.beq_refl] at h
  exact Bool.noConfusion h

theorem Ctx.path (c : Ctx n A x) {p q r t : ℕ} (h : isPath A p q r t = true) :
    p < n ∧ q < n ∧ r < n ∧ t < n ∧ 0 < Real.sin (angle (x p) (x r)) ^ 2 ∧
    0 < Real.sin (angle (x q) (x t)) ^ 2 ∧ 0 < Real.sin (angle (x p) (x t)) ^ 2 ∧
    Real.cos (angle (x p) (x t)) ^ 2 < 1 ∧
    Real.cos (angle (x p) (x t)) ^ 2 =
      Real.sin (angle (x p) (x r)) ^ 2 * Real.sin (angle (x q) (x t)) ^ 2 := by
  simp only [isPath, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  replace h4 := ne_of_beq h4
  replace h5 := ne_of_beq h5
  replace h6 := ne_of_beq h6
  obtain ⟨hp, hq, o1⟩ := c.adj _ _ h1
  obtain ⟨-, hr, o2⟩ := c.adj _ _ h2
  obtain ⟨-, ht, o3⟩ := c.adj _ _ h3
  exact ⟨hp, hq, hr, ht, sinSq_pos (c.np p hp r hr h4), sinSq_pos (c.np q hq t ht h5),
    sinSq_pos (c.np p hp t ht h6), cosSq_lt_one (c.np p hp t ht h6),
    cosSq_eq_sinSq_mul_sinSq (c.ne p hp) (c.ne q hq) (c.ne r hr) (c.ne t ht) o1 o2 o3⟩

theorem Ctx.ev_sinT (c : Ctx n A x) (m : ℕ) {u v : ℕ} (hu : u < n) (hv : v < n) :
    ev (lg x) (sinT A m u v) = m * Real.log (Real.sin (angle (x u) (x v)) ^ 2) := by
  have hn := c.hn
  unfold sinT
  cases h : Sines.adj A u v
  · simp [ev, lg_sin x (hu.trans_le hn) (hv.trans_le hn)]
  · have := (c.adj _ _ h).2.2
    simp [ev, (inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 this]

theorem Ctx.ev_paths (c : Ctx n A x) (l : List PathRow) (h : pathsOK A l = true) :
    ev (lg x) (cosTerms l) = ev (lg x) (sinTerms A l) := by
  have hn := c.hn
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨m, p, q, r, t⟩ := a
    simp only [pathsOK, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hp, hq, hr, ht, s1, s2, -, -, e⟩ := c.path h.1
    simp only [cosTerms, sinTerms, ev, ev_append, c.ev_sinT m hp hr, c.ev_sinT m hq ht]
    rw [ih h.2, lg_cos x (hp.trans_le hn) (ht.trans_le hn), e, Real.log_mul s1.ne' s2.ne']
    ring

theorem Ctx.ev_edges (c : Ctx n A x) (l : List EdgeRow) (h : edgesOK A l = true) :
    ev (lg x) (edgeCos l) ≤ ev (lg x) (edgeSin A l) := by
  have hn := c.hn
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    obtain ⟨m, w, a, b, q, r⟩ := a
    simp only [edgesOK, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨⟨h1, -, h2⟩, h3⟩ := h
    obtain ⟨ha, hb, o⟩ := c.adj _ _ h1
    obtain ⟨hw, -, -, -, s1, s2, -, -, e⟩ := c.path h2
    simp only [edgeCos, edgeSin, ev, ev_append, c.ev_sinT m hw hb]
    rw [lg_cos x (hw.trans_le hn) (ha.trans_le hn)]
    have pos : 0 < Real.cos (angle (x w) (x a)) ^ 2 := by rw [e]; exact mul_pos s1 s2
    have := Real.log_le_log pos (cosSq_le_sinSq (c.ne w hw) (c.ne a ha) (c.ne b hb) o)
    have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) m)
    have := ih h3
    linarith

theorem ev_rest_nonpos (l : List Factor) : ev (lg x) (restTerms l) ≤ 0 := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) a.m)
      (lg_nonpos x (key a.c a.u a.v))
    simp only [restTerms, ev]; linarith

theorem Ctx.ev_rest_neg (c : Ctx n A x) (l : List Factor) (s : PathRow)
    (h : isPath A s.p s.q s.r s.t = true) (hl : restOK n l = true)
    (h' : (l.any fun ⟨m, _, u, v⟩ => Nat.blt 0 m && (Nat.beq u s.p && Nat.beq v s.t)) = true) :
    ev (lg x) (restTerms l) < 0 := by
  have hn := c.hn
  obtain ⟨hp, -, -, ht, s1, s2, s3, s4, e⟩ := c.path h
  have pos : 0 < Real.cos (angle (x s.p) (x s.t)) ^ 2 := by rw [e]; exact mul_pos s1 s2
  have s5 : Real.sin (angle (x s.p) (x s.t)) ^ 2 < 1 := by
    have := Real.sin_sq_add_cos_sq (angle (x s.p) (x s.t)); linarith
  induction l with
  | nil => simp at h'
  | cons a l ih =>
    obtain ⟨m, k, u, v⟩ := a
    simp only [restOK, List.all_cons, Bool.and_eq_true, Nat.blt_eq] at hl
    simp only [List.any_cons, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h'
    have hle := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) m)
      (lg_nonpos x (key k u v))
    simp only [restTerms, ev]
    rcases h' with ⟨hm, rfl, rfl⟩ | h'
    · have hneg : lg x (key k s.p s.t) < 0 := by
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl
        · rw [lg_sin x (hp.trans_le hn) (ht.trans_le hn)]; exact Real.log_neg s3 s5
        · rw [lg_cos x (hp.trans_le hn) (ht.trans_le hn)]; exact Real.log_neg pos s4
      have := mul_neg_of_pos_of_neg (Nat.cast_pos (α := ℝ).2 hm) hneg
      have := ev_rest_nonpos (x := x) l
      linarith
    · have := ih hl.2 h'
      linarith

end

theorem ctx_of_embedding {G : Graph} {x : ℕ → E} (hn : G.n ≤ 32)
    (he : (G.edges.all fun e => Nat.blt e.1 G.n && Nat.blt e.2 G.n) = true)
    (hx : IsEmbedding G x) : Ctx G.n (mask G.edges) x := by
  simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at he
  refine ⟨hn, hx.ne_zero, hx.not_parallel, fun u v huv => ?_⟩
  rcases mem_of_adj hn he huv with h | h
  · exact ⟨(he _ h).1, (he _ h).2, hx.orth _ h⟩
  · exact ⟨(he _ h).2, (he _ h).1, by rw [real_inner_comm]; exact hx.orth _ h⟩

/-- **Soundness.**  If the checker accepts a certificate for `G`, then `G` is not embeddable. -/
theorem not_embeddable_of_check (G : Graph) (C : Cert) (h : check G.n G.edges C = true) :
    ¬ Embeddable G := by
  rintro ⟨x, hx⟩
  simp only [check, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨hn, he, hpos, hneg, hedge, hrest, hstrict, ht, ht', hpack⟩ := h
  have c := ctx_of_embedding hn (List.all_eq_true.2 (by simpa using he)) hx
  simp only [strictOK, Bool.and_eq_true] at hstrict
  have h1 := ev_eq_of_pack_eq (lg x) ht ht' hpack
  simp only [lhs, rhs, ev_append] at h1
  have h2 := c.ev_paths _ hpos
  have h3 := c.ev_paths _ hneg
  have h4 := c.ev_edges _ hedge
  have h5 := c.ev_rest_neg C.rest C.strict hstrict.1 hrest (by
    simpa only [Bool.and_eq_true] using hstrict.2)
  linarith

end Sines
