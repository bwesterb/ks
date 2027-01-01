import UnequalIntervals.Star

/-! # Unequal intervals for three stars (064zu, 064zt1) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes

namespace UnequalIntervals

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V}

/-- **Dropping three of the five**, with separate signs `ε` for the first two planes and `δ` for the third. -/
theorem drop_three_two (k : Five x F t₀ single z ax) {m n o : Fin 5} (mn : m ≠ n) (mo : m ≠ o) (no : n ≠ o) {j : Fin 3} (hj : ∀ p, p ≠ m → p ≠ n → p ≠ o → single p ≠ some j)
    (K₁ K₂ : Set E) (sm1 : ∀ v ∈ K₁, ∀ r : ℝ, 0 < r → r • v ∈ K₁) (sm2 : ∀ v ∈ K₂, ∀ r : ℝ, 0 < r → r • v ∈ K₂) (ad1 : ∀ v ∈ K₁, ∀ w ∈ K₁, v + w ∈ K₁) (ad2 : ∀ v ∈ K₂, ∀ w ∈ K₂, v + w ∈ K₂)
    (o1 : ∀ v ∈ K₁, ⟪x (z m), v⟫_ℝ = 0) (o2 : ∀ v ∈ K₂, ⟪x (z n), v⟫_ℝ = 0) (p1 : ∀ v ∈ K₁, ∀ w ∈ K₁, 0 < ⟪v, w⟫_ℝ) (p2 : ∀ v ∈ K₂, ∀ w ∈ K₂, 0 < ⟪v, w⟫_ℝ)
    (t12 : ∀ v ∈ K₁, pj (x (z n)) v ∈ K₂) (t21 : ∀ v ∈ K₂, pj (x (z m)) v ∈ K₁) (r1 : ∀ v ∈ K₁, pj (x (z n)) (pj (x (z o)) v) ∈ K₂) (r2 : ∀ v ∈ K₂, pj (x (z m)) (pj (x (z o)) v) ∈ K₁)
    (h₁ h₂ h₃ : E) (n1 : h₁ ∈ K₁ ∧ h₁ ∈ K₂) (n2 : h₂ ∈ K₁ ∧ ⟪x (z o), h₂⟫_ℝ = 0) (n3 : h₃ ∈ K₂ ∧ ⟪x (z o), h₃⟫_ℝ = 0)
    (f : E) (hf : ∃ κ : ℝ, κ ≠ 0 ∧ x (ax j) = κ • f) (fK : f ∈ K₁ ∨ f ∈ K₂) (ε δ : Fin 5 → ℝ) (e0 : ∀ p, p ≠ m → p ≠ n → p ≠ o → ε p ≠ 0) (d0 : ∀ p, p ≠ m → p ≠ n → p ≠ o → δ p ≠ 0)
    (q1 : ∀ p, p ≠ m → p ≠ n → p ≠ o → pj (x (z m)) (ε p • x (z p)) ∈ K₁ ∧ pj (x (z n)) (ε p • x (z p)) ∈ K₂ ∧ pj (x (z m)) (pj (x (z o)) (δ p • x (z p))) ∈ K₁ ∧ pj (x (z n)) (pj (x (z o)) (δ p • x (z p))) ∈ K₂)
    (q2 : ∀ p q, p ≠ m → p ≠ n → p ≠ o → q ≠ m → q ≠ n → q ≠ o → p < q → 0 < δ p * δ q * (⟪x (z o), x (z o)⟫_ℝ * ⟪x (z p), x (z q)⟫_ℝ - ⟪x (z o), x (z p)⟫_ℝ * ⟪x (z o), x (z q)⟫_ℝ)) : False := by
  classical
  have hx := k.sys.rays
  let kept : Fin 5 → Prop := fun p => p ≠ m ∧ p ≠ n ∧ p ≠ o
  let P : Set V := {a | (∃ p, kept p ∧ a = z p) ∨ a = ax j}
  have hP : NoRightAngle x P := by
    rintro _ (⟨p, hp, rfl⟩ | rfl) _ (⟨q, hq, rfl⟩ | rfl) n
    · exact k.non p q fun e => n (by rw [e])
    · exact fun e => hj p hp.1 hp.2.1 hp.2.2 ((k.block p j).1 e)
    · exact fun e => hj q hq.1 hq.2.1 hq.2.2 ((k.block q j).1 (isy e))
    · exact (n rfl).elim
  have offt := k.off single_two
  have off : ∀ c : Fin 5, (c = m ∨ c = n ∨ c = o) → z c ∉ P := by
    rintro c hc (⟨p, hp, e⟩ | e)
    · have := (by_contra fun h => k.inj c p h e : c = p); subst this
      rcases hc with h | h | h; exacts [hp.1 h, hp.2.1 h, hp.2.2 h]
    · exact offt c (by rw [e]; exact k.mem j)
  obtain ⟨κ, κ0, hκ⟩ := hf
  -- the sum of the two cones contains the kept rays only if the signs agree
  let s : (Fin 5 → ℝ) → V → E := fun ε v => if h : ∃ p, z p = v then ε h.choose • x v else f
  have sz : ∀ ε p, s ε (z p) = ε p • x (z p) := fun ε p => by
    have h : ∃ q, z q = z p := ⟨p, rfl⟩
    change dite _ _ _ = _
    rw [dif_pos h]; congr 2
    by_contra e; exact k.inj _ _ e h.choose_spec
  have sa : ∀ ε, s ε (ax j) = f := fun ε => by
    change dite _ _ _ = _
    rw [dif_neg]; rintro ⟨p, h⟩; exact offt p (by rw [h]; exact k.mem j)
  have mo' := k.non m o mo; have no' := k.non n o no
  have AA := self_pos hx (z m); have BB := self_pos hx (z n)
  -- if a kept ray lies in a cone we use its sign there in all planes
  have pjid : ∀ c v, ⟪c, v⟫_ℝ = 0 → pj c v = ⟪c, c⟫_ℝ • v := fun c v h => by unfold pj; rw [h, zero_smul, sub_zero]
  refine k.refute single_two (third_star_two hx ⟨k.inj _ _ mn, k.inj _ _ mo, k.inj _ _ no⟩ (k.non m n mn) mo' no' hP ⟨off m (Or.inl rfl), off n (Or.inr (Or.inl rfl)), off o (Or.inr (Or.inr rfl))⟩
    sm1 sm2 ad1 ad2 o1 o2 p1 p2 t12 t21 r1 r2 n1 n2 n3 (s ε) (s δ) ?_ ?_ ?_ ?_ ?_) (fun p => ?_) (Or.inl ⟨j, Or.inr rfl⟩)
  · rintro _ (⟨p, hp, rfl⟩ | rfl)
    · exact ⟨_, e0 p hp.1 hp.2.1 hp.2.2, sz ε p⟩
    · exact ⟨κ⁻¹, inv_ne_zero κ0, by rw [sa, hκ, smul_smul, inv_mul_cancel₀ κ0, one_smul]⟩
  · rintro _ (⟨p, hp, rfl⟩ | rfl)
    · exact ⟨_, d0 p hp.1 hp.2.1 hp.2.2, sz δ p⟩
    · exact ⟨κ⁻¹, inv_ne_zero κ0, by rw [sa, hκ, smul_smul, inv_mul_cancel₀ κ0, one_smul]⟩
  · rintro _ (⟨p, hp, rfl⟩ | rfl) h
    · rw [sz] at h; exfalso
      rcases h with h | h
      · have := o1 _ h; rw [real_inner_smul_right] at this; exact (mul_ne_zero (e0 p hp.1 hp.2.1 hp.2.2) (k.non m p hp.1.symm)) this
      · have := o2 _ h; rw [real_inner_smul_right] at this; exact (mul_ne_zero (e0 p hp.1 hp.2.1 hp.2.2) (k.non n p hp.2.1.symm)) this
    · rw [sa, sa]
  · rintro _ (⟨p, hp, rfl⟩ | rfl)
    · rw [sz, sz]; exact Or.inr (q1 p hp.1 hp.2.1 hp.2.2)
    · rw [sa]; exact Or.inl fK
  · rintro _ (⟨p, hp, rfl⟩ | rfl) _ (⟨q, hq, rfl⟩ | rfl) pK qK
    · rw [sz, sz, (pj_adj _ _ _).1]; simp only [real_inner_smul_left, real_inner_smul_right]
      have w : ∀ p q, kept p → kept q → p < q → 0 < δ p * δ q * (⟪x (z o), x (z o)⟫_ℝ * ⟪x (z p), x (z q)⟫_ℝ - ⟪x (z o), x (z p)⟫_ℝ * ⟪x (z o), x (z q)⟫_ℝ) := fun p q hp hq h => q2 p q hp.1 hp.2.1 hp.2.2 hq.1 hq.2.1 hq.2.2 h
      rcases lt_trichotomy p q with h | h | h
      · have := w p q hp hq h; linarith
      · subst h
        have cs := cs_lt hx (k.inj o p (Ne.symm hp.2.2))
        have : 0 < δ p * δ p := mul_self_pos.2 (d0 p hp.1 hp.2.1 hp.2.2)
        have := mul_pos this (sub_pos.2 cs); linarith
      · have := w q p hq hp h; rw [real_inner_comm (x (z p)) (x (z q))] at this; linarith
    · rw [sa] at qK; exact (qK fK).elim
    · rw [sa] at pK; exact (pK fK).elim
    · rw [sa] at pK; exact (pK fK).elim
  · by_cases h1 : p = m
    · exact Or.inr ⟨0, by rw [h1]; rfl⟩
    by_cases h2 : p = n
    · exact Or.inr ⟨1, by rw [h2]; rfl⟩
    by_cases h3 : p = o
    · exact Or.inr ⟨2, by rw [h3]; rfl⟩
    exact Or.inl (Or.inl ⟨p, ⟨h1, h2, h3⟩, rfl⟩)

/-- A linear function that is nonnegative at both ends. -/
theorem ends {α β x y q : ℝ} (h1 : 0 ≤ α * x + β) (h2 : 0 ≤ α * y + β) (a : x ≤ q) (b : q ≤ y) : 0 ≤ α * q + β := ChainOfThree.ends h1 h2 a b

/-- The rays `(0,1,l)`, `-L ≤ l ≤ U`. -/
def K1 (L U : ℝ) : Set E := {v | v 0 = 0 ∧ 0 < v 1 ∧ -L * v 1 ≤ v 2 ∧ v 2 ≤ U * v 1}
/-- The rays `(-nl,1,l)`, `-L ≤ W l ≤ U`. -/
def K2 (n W L U : ℝ) : Set E := {v | v 0 + n * v 2 = 0 ∧ 0 < v 1 ∧ -L * v 1 ≤ W * v 2 ∧ W * v 2 ≤ U * v 1}

/-- The bounds of a vector in the first two planes: `a, c` for the slope at `A`, `b, d` for `W` times the slope at `D`. -/
def In (n a b c d : ℝ) (v : E) : Prop := v 1 ≠ 0 ∧ -a * v 1 ^ 2 ≤ v 2 * v 1 ∧ v 2 * v 1 ≤ c * v 1 ^ 2 ∧ -b * v 1 ^ 2 ≤ (v 2 - n * v 0) * v 1 ∧ (v 2 - n * v 0) * v 1 ≤ d * v 1 ^ 2

theorem eta (v : E) : v = !₂[v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl

theorem pj3 (c0 c1 c2 v0 v1 v2 : ℝ) : pj !₂[c0, c1, c2] !₂[v0, v1, v2] = !₂[(c0 * c0 + c1 * c1 + c2 * c2) * v0 - (c0 * v0 + c1 * v1 + c2 * v2) * c0, (c0 * c0 + c1 * c1 + c2 * c2) * v1 - (c0 * v0 + c1 * v1 + c2 * v2) * c1, (c0 * c0 + c1 * c1 + c2 * c2) * v2 - (c0 * v0 + c1 * v1 + c2 * v2) * c2] := by
  unfold pj; rw [ip3, ip3]; ext i; fin_cases i <;> simp

theorem pjs (g : ℝ) (c v : E) : pj (g • c) v = g ^ 2 • pj c v := by
  unfold pj; rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left]; module

theorem pjr (g : ℝ) (c v : E) : pj c (g • v) = g • pj c v := by unfold pj; rw [real_inner_smul_right]; module

set_option maxHeartbeats 1600000 in
/-- **064zu in its own frame**, with lists replaced by bounds `a, b, c, d` (`b`, `d` multiplied by `W = 1 + n²`). -/
theorem unequal_frame (k : Five x F t₀ single z ax) {m n o : Fin 5} (mn : m ≠ n) (mo : m ≠ o) (no : n ≠ o) {j : Fin 3} (hj : ∀ p, p ≠ m → p ≠ n → p ≠ o → single p ≠ some j)
    {γ₁ γ₂ γ₃ s t h a b c d : ℝ} (g1 : γ₁ ≠ 0) (g2 : γ₂ ≠ 0) (g3 : γ₃ ≠ 0) (hA : x (z m) = γ₁ • !₂[1, 0, 0]) (hD : x (z n) = γ₂ • !₂[1, 0, s]) (hG : x (z o) = γ₃ • !₂[t, h, 1])
    (s0 : 0 ≤ s) (t0 : 0 ≤ t) (h0 : 0 ≤ h) (st : s * t < 1) (a0 : 0 ≤ a) (c0 : 0 ≤ c) (d0 : 0 ≤ d) (hb : h * (1 + s ^ 2) ≤ b * (1 - s * t))
    (ac : a * c < 1) (ad : a * d < 1 + s ^ 2) (bc : b * c < 1 + s ^ 2) (bd : b * d < 1 + s ^ 2)
    (f : E) (hf : ∃ κ : ℝ, κ ≠ 0 ∧ x (ax j) = κ • f) (fK : (f 0 = 0 ∧ f 1 ≠ 0 ∧ -a * f 1 ^ 2 ≤ f 2 * f 1 ∧ f 2 * f 1 ≤ c * f 1 ^ 2) ∨ (f 0 + s * f 2 = 0 ∧ f 1 ≠ 0 ∧ -b * f 1 ^ 2 ≤ (f 2 - s * f 0) * f 1 ∧ (f 2 - s * f 0) * f 1 ≤ d * f 1 ^ 2))
    (q1 : ∀ p, p ≠ m → p ≠ n → p ≠ o → In s a b c d (x (z p)) ∧ In s a b c d (pj !₂[t, h, 1] (x (z p))))
    (q2 : ∀ p q, p ≠ m → p ≠ n → p ≠ o → q ≠ m → q ≠ n → q ≠ o → p < q → 0 < (pj !₂[t, h, 1] (x (z p))) 1 * (pj !₂[t, h, 1] (x (z q))) 1 * ⟪pj !₂[t, h, 1] (x (z p)), x (z q)⟫_ℝ) : False := by
  obtain ⟨W, hW⟩ : ∃ W, W = 1 + s ^ 2 := ⟨_, rfl⟩
  have W1 : 1 ≤ W := by rw [hW]; have := sq_nonneg s; linarith
  have W0 : 0 < W := by linarith
  rw [← hW] at hb ad bc bd
  obtain ⟨e, he⟩ : ∃ e, e = 1 - s * t := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; linarith
  have e1 : e ≤ 1 := by rw [he]; have := mul_nonneg s0 t0; linarith
  rw [← he] at hb
  have b0 : 0 ≤ b := by by_contra q; have := mul_pos (neg_pos.2 (not_le.1 q)) e0; have := mul_nonneg h0 W0.le; linarith
  -- the intervals `[-L₁, U₁]`, `[-L₂, U₂]/W`
  obtain ⟨L₁, hL₁⟩ : ∃ L, L = max a b := ⟨_, rfl⟩
  obtain ⟨L₂, hL₂⟩ : ∃ L, L = max a b := ⟨_, rfl⟩
  clear hL₁ hL₂
  obtain ⟨L₁, L₂, U₁, U₂, l1, l2, l3, l4, l5, l6, u1, u2, u3, u4, u5, u6, lu1, lu2⟩ : ∃ L₁ L₂ U₁ U₂ : ℝ, a ≤ L₁ ∧ b ≤ L₂ ∧ L₁ ≤ L₂ ∧ L₂ ≤ W * L₁ ∧ 0 ≤ L₁ ∧ 0 ≤ L₂ ∧ c ≤ U₁ ∧ d ≤ U₂ ∧ U₁ ≤ U₂ ∧ U₂ ≤ W * U₁ ∧ 0 ≤ U₁ ∧ 0 ≤ U₂ ∧ L₁ * U₁ < 1 ∧ L₂ * U₂ < W := by
    have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∃ L₁ L₂ : ℝ, a ≤ L₁ ∧ b ≤ L₂ ∧ L₁ ≤ L₂ ∧ L₂ ≤ W * L₁ ∧ 0 ≤ L₁ ∧ 0 ≤ L₂ ∧ (L₁ = a ∨ W * L₁ = b) ∧ (L₂ = a ∨ L₂ = b) := fun a b a0 b0 => by
      have j1 : W * (b / W) = b := by field_simp
      have j2 : 0 ≤ b / W := by positivity
      have j3 : b / W ≤ b := div_le_self b0 W1
      have j4 : a ≤ W * a := le_mul_of_one_le_left a0 W1
      refine ⟨max a (b / W), max a b, le_max_left _ _, le_max_right _ _, max_le_max le_rfl j3, ?_, a0.trans (le_max_left _ _), a0.trans (le_max_left _ _), ?_, max_choice _ _⟩
      · rw [mul_max_of_nonneg _ _ W0.le, j1]; exact max_le_max j4 le_rfl
      · rcases max_choice a (b / W) with q | q <;> rw [q]
        · left; rfl
        · right; exact j1
    obtain ⟨L₁, L₂, k1, k2, k3, k4, k5, k6, k7, k8⟩ := key a b a0 b0
    obtain ⟨U₁, U₂, j1, j2, j3, j4, j5, j6, j7, j8⟩ := key c d c0 d0
    refine ⟨L₁, L₂, U₁, U₂, k1, k2, k3, k4, k5, k6, j1, j2, j3, j4, j5, j6, ?_, ?_⟩
    · rcases k7 with q | q <;> rcases j7 with q' | q'
      · rw [q, q']; exact ac
      · refine lt_of_mul_lt_mul_left (?_ : W * _ < W * _) W0.le
        have : W * (L₁ * U₁) = a * d := by rw [← q', q]; ring
        linarith
      · refine lt_of_mul_lt_mul_left (?_ : W * _ < W * _) W0.le
        have : W * (L₁ * U₁) = b * c := by rw [← q, q']; ring
        linarith
      · refine lt_of_mul_lt_mul_left (?_ : (W * W) * _ < (W * W) * _) (by positivity)
        have : W * W * (L₁ * U₁) = b * d := by rw [← q, ← q']; ring
        have := mul_le_mul_of_nonneg_left W1 W0.le; linarith
    · rcases k8 with q | q <;> rcases j8 with q' | q' <;> rw [q, q'] <;> linarith
  have hL : h * W ≤ L₂ * e := hb.trans (mul_le_mul_of_nonneg_right l2 e0.le)
  have hL2 : h * W ≤ L₂ := hL.trans (mul_le_of_le_one_right l6 e1)
  have hL1 : h ≤ L₁ * e := by
    refine le_of_mul_le_mul_left (?_ : W * _ ≤ W * _) W0
    have := mul_le_mul_of_nonneg_right l4 e0.le; linarith
  have hL1' : h ≤ L₁ := hL1.trans (mul_le_of_le_one_right l5 e1)
  have hU2 : h * U₂ < e := by
    refine lt_of_mul_lt_mul_left (?_ : W * _ < W * _) W0.le
    have := mul_le_mul_of_nonneg_right hL u6; have := mul_lt_mul_of_pos_right lu2 e0; linarith
  have hU1 : h * U₁ < e := (mul_le_mul_of_nonneg_left u3 h0).trans_lt hU2
  have th : 0 ≤ t ^ 2 + s * t := by positivity
  -- the two maps over `G`
  have hz : h = 0 ∨ 0 < h := by rcases h0.lt_or_eq with q | q; exacts [Or.inr q, Or.inl q.symm]
  have R1 : ∀ l, -L₁ ≤ l → l ≤ U₁ → 0 < 1 + t ^ 2 - h * l ∧ -L₂ * (1 + t ^ 2 - h * l) ≤ (t ^ 2 + h ^ 2 + s * t) * l - e * h ∧ (t ^ 2 + h ^ 2 + s * t) * l - e * h ≤ U₂ * (1 + t ^ 2 - h * l) := fun l q1 q2 => by
    have hl : h * l < e := (mul_le_mul_of_nonneg_left q2 h0).trans_lt hU1
    have w : 0 < 1 + t ^ 2 - h * l := by have := sq_nonneg t; linarith
    refine ⟨w, ?_, ?_⟩
    · have i1 : 0 ≤ (t ^ 2 + h ^ 2 + s * t - h * L₂) * -L₂ + (L₂ * (1 + t ^ 2) - e * h) := by
        have : 0 ≤ (L₂ - h) * (h * L₂ + e) := mul_nonneg (by have := mul_le_mul_of_nonneg_left W1 h0; linarith) (by positivity)
        rw [he] at this ⊢; linarith
      rcases hz with q | q
      · subst q; have := mul_nonneg th (by linarith : 0 ≤ l + L₂); have := mul_nonneg l6 (by linarith : 0 ≤ 1 - s * t); linarith
      · have i2 : 0 ≤ (t ^ 2 + h ^ 2 + s * t - h * L₂) * (e / h) + (L₂ * (1 + t ^ 2) - e * h) := by
          have j : e / h * h = e := by field_simp
          have : (t ^ 2 + h ^ 2 + s * t - h * L₂) * (e / h) + (L₂ * (1 + t ^ 2) - e * h) = (t ^ 2 + s * t) * (e / h) + L₂ * (t ^ 2 + s * t) := by
            have : (t ^ 2 + h ^ 2 + s * t - h * L₂) * (e / h) = (t ^ 2 + s * t) * (e / h) + (h - L₂) * (e / h * h) := by ring
            rw [this, j, he]; ring
          rw [this]; positivity
        have := ends i1 i2 (q := l) (by linarith) (by rw [le_div_iff₀ q]; linarith)
        linarith
    · rcases le_total l 0 with q | q
      · have := mul_nonneg (by positivity : 0 ≤ t ^ 2 + h ^ 2 + s * t) (neg_nonneg.2 q); have := mul_nonneg e0.le h0; have := mul_nonneg u6 w.le; linarith
      · have j1 := mul_nonneg (by positivity : 0 ≤ t ^ 2 + h ^ 2 + s * t + h * U₂) (by linarith : 0 ≤ U₂ - l)
        have j2 := mul_nonneg (by linarith : 0 ≤ U₂ + h) (by linarith : 0 ≤ e - h * U₂)
        rw [he] at j2 ⊢; linarith
  have R2 : ∀ l, -L₂ ≤ W * l → W * l ≤ U₂ → 0 < 1 + t ^ 2 - h * e * l ∧ -L₁ * (1 + t ^ 2 - h * e * l) ≤ (t ^ 2 + h ^ 2 + s * t) * l - h ∧ (t ^ 2 + h ^ 2 + s * t) * l - h ≤ U₁ * (1 + t ^ 2 - h * e * l) := fun l q1 q2 => by
    have l1' : l ≤ U₁ := le_of_mul_le_mul_left (q2.trans u4) W0
    have l2' : -L₁ ≤ l := le_of_mul_le_mul_left (by linarith : W * -L₁ ≤ W * l) W0
    have hl : h * l < e := (mul_le_mul_of_nonneg_left l1' h0).trans_lt hU1
    have w : 0 < 1 + t ^ 2 - h * e * l := by
      have := sq_nonneg t
      have : h * e * l < e * e := by have := mul_lt_mul_of_pos_left hl e0; linarith
      have := mul_le_mul_of_nonneg_left e1 e0.le; linarith
    refine ⟨w, ?_, ?_⟩
    · have i1 : 0 ≤ (t ^ 2 + h ^ 2 + s * t - h * e * L₁) * -L₁ + (L₁ * (1 + t ^ 2) - h) := by
        have : 0 ≤ (L₁ * e - h) * (1 + h * L₁) := mul_nonneg (by linarith) (by positivity)
        rw [he] at this ⊢; linarith
      rcases hz with q | q
      · subst q; have := mul_nonneg th (by linarith : 0 ≤ l + L₁); have := mul_nonneg l5 (by linarith : 0 ≤ 1 - s * t); linarith
      · have i2 : 0 ≤ (t ^ 2 + h ^ 2 + s * t - h * e * L₁) * (1 / h) + (L₁ * (1 + t ^ 2) - h) := by
          have j : 1 / h * h = 1 := by field_simp
          have : (t ^ 2 + h ^ 2 + s * t - h * e * L₁) * (1 / h) + (L₁ * (1 + t ^ 2) - h) = (t ^ 2 + s * t) * (1 / h) + L₁ * (t ^ 2 + s * t) := by
            have : (t ^ 2 + h ^ 2 + s * t - h * e * L₁) * (1 / h) = (t ^ 2 + s * t) * (1 / h) + (h - e * L₁) * (1 / h * h) := by ring
            rw [this, j, he]; ring
          rw [this]; positivity
        have := ends i1 i2 (q := l) l2' (by rw [le_div_iff₀ q]; linarith)
        linarith
    · rcases le_total l 0 with q | q
      · have := mul_nonneg (by positivity : 0 ≤ t ^ 2 + h ^ 2 + s * t) (neg_nonneg.2 q); have := mul_nonneg u5 w.le; linarith
      · have j1 := mul_nonneg (by positivity : 0 ≤ t ^ 2 + h ^ 2 + s * t + h * e * U₁) (by linarith : 0 ≤ U₁ - l)
        have j2 := mul_nonneg (by positivity : 0 ≤ e * U₁ + h) (by linarith : 0 ≤ 1 - h * U₁)
        rw [he] at j1 j2 ⊢; linarith
  have Tp : 0 < t * t + h * h + 1 * 1 := by positivity
  have cone1 : ∀ v ∈ K1 L₁ U₁, ∀ r : ℝ, 0 < r → r • v ∈ K1 L₁ U₁ := by
    rintro v ⟨a1, a2, a3, a4⟩ r hr
    have a3 := mul_le_mul_of_nonneg_left a3 hr.le; have a4 := mul_le_mul_of_nonneg_left a4 hr.le
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.smul_apply, smul_eq_mul]
    · rw [a1, mul_zero]
    · exact mul_pos hr a2
    · linarith
    · linarith
  have cone2 : ∀ v ∈ K2 s W L₂ U₂, ∀ r : ℝ, 0 < r → r • v ∈ K2 s W L₂ U₂ := by
    rintro v ⟨a1, a2, a3, a4⟩ r hr
    have a3 := mul_le_mul_of_nonneg_left a3 hr.le; have a4 := mul_le_mul_of_nonneg_left a4 hr.le
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.smul_apply, smul_eq_mul]
    · linear_combination r * a1
    · exact mul_pos hr a2
    · linarith
    · linarith
  have g1' : 0 < γ₁ ^ 2 := by positivity
  have g2' : 0 < γ₂ ^ 2 := by positivity
  have g3' : 0 < γ₃ ^ 2 := by positivity
  have pA : ∀ v : E, pj (x (z m)) v = γ₁ ^ 2 • pj !₂[1, 0, 0] v := fun v => by rw [hA, pjs]
  have pD : ∀ v : E, pj (x (z n)) v = γ₂ ^ 2 • pj !₂[1, 0, s] v := fun v => by rw [hD, pjs]
  have pG : ∀ v : E, pj (x (z o)) v = γ₃ ^ 2 • pj !₂[t, h, 1] v := fun v => by rw [hG, pjs]
  -- membership after projection
  have M1 : ∀ v : E, 0 < v 1 → -L₁ * v 1 ≤ v 2 → v 2 ≤ U₁ * v 1 → pj (x (z m)) v ∈ K1 L₁ U₁ := fun v a1 a2 a3 => by
    rw [pA]; refine cone1 _ ?_ _ g1'
    rw [eta v, pj3]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  have M2 : ∀ v : E, 0 < v 1 → -L₂ * v 1 ≤ v 2 - s * v 0 → v 2 - s * v 0 ≤ U₂ * v 1 → pj (x (z n)) v ∈ K2 s W L₂ U₂ := fun v a1 a2 a3 => by
    rw [pD]; refine cone2 _ ?_ _ g2'
    have a1' := mul_pos W0 a1; have a2' := mul_le_mul_of_nonneg_left a2 W0.le; have a3' := mul_le_mul_of_nonneg_left a3 W0.le
    rw [hW] at a1' a2' a3' ⊢
    rw [eta v, pj3]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  have acu : ∀ v ∈ K1 L₁ U₁, ∀ v' ∈ K1 L₁ U₁, 0 < ⟪v, v'⟫_ℝ := by
    rintro v ⟨a1, a2, a3, a4⟩ v' ⟨b1, b2, b3, b4⟩
    rw [eta v, eta v', ip3, a1, b1]
    have := ChainOfThree.acute' lu1 l5 u5 a2 b2 a3 a4 b3 b4; linarith
  have acu2 : ∀ v ∈ K2 s W L₂ U₂, ∀ v' ∈ K2 s W L₂ U₂, 0 < ⟪v, v'⟫_ℝ := by
    rintro v ⟨a1, a2, a3, a4⟩ v' ⟨b1, b2, b3, b4⟩
    have e1 : v 0 = -(s * v 2) := by linarith
    have e2 : v' 0 = -(s * v' 2) := by linarith
    rw [eta v, eta v', ip3, e1, e2]
    have := ChainOfThree.acute' (N := L₂) (Q := U₂ / W) (a := W * v 2) (a' := v' 2 ) (c := v 1) (c' := W * v' 1) (by rw [← mul_div_assoc, div_lt_one W0]; exact lu2) l6 (by positivity) a2 (mul_pos W0 b2) a3
    have i := mul_pos a2 b2
    have : 0 < (W * v 2) * (W * v' 2) + W * (v 1 * v' 1) := by
      rcases le_total 0 (v 2) with q | q <;> rcases le_total 0 (v' 2) with q' | q'
      · have := mul_nonneg (mul_nonneg W0.le q) (mul_nonneg W0.le q'); have := mul_pos W0 i; linarith
      · have j1 := mul_le_mul_of_nonneg_left b3 (mul_nonneg W0.le q)
        have j2 := mul_le_mul_of_nonneg_right a4 (mul_nonneg l6 b2.le)
        have j3 := mul_lt_mul_of_pos_right lu2 i; linarith
      · have j1 := mul_le_mul_of_nonneg_left a3 (mul_nonneg W0.le q')
        have j2 := mul_le_mul_of_nonneg_right b4 (mul_nonneg l6 a2.le)
        have j3 := mul_lt_mul_of_pos_right lu2 i; linarith
      · have := mul_nonneg (mul_nonneg W0.le (neg_nonneg.2 q)) (mul_nonneg W0.le (neg_nonneg.2 q')); have := mul_pos W0 i; linarith
    have : 0 < W * (-(s * v 2) * -(s * v' 2) + v 1 * v' 1 + v 2 * v' 2) := by
      have e : (W * v 2) * (W * v' 2) = W * (v 2 * v' 2) + W * s ^ 2 * (v 2 * v' 2) := by nth_rw 2 [hW]; ring
      linarith
    exact (mul_pos_iff_of_pos_left W0).1 this
  -- a prescription with its sign
  have sgn : ∀ v : E, In s a b c d v → pj (x (z m)) (v 1 • v) ∈ K1 L₁ U₁ ∧ pj (x (z n)) (v 1 • v) ∈ K2 s W L₂ U₂ := by
    rintro v ⟨a1, a2, a3, a4, a5⟩
    have v1 : 0 < v 1 ^ 2 := by positivity
    have i1 := mul_le_mul_of_nonneg_right l1 v1.le; have i2 := mul_le_mul_of_nonneg_right l2 v1.le
    have i3 := mul_le_mul_of_nonneg_right u1 v1.le; have i4 := mul_le_mul_of_nonneg_right u2 v1.le
    refine ⟨M1 _ ?_ ?_ ?_, M2 _ ?_ ?_ ?_⟩ <;> simp only [PiLp.smul_apply, smul_eq_mul] <;> linarith
  obtain ⟨κ, κ0, hκ⟩ := hf
  have f1 : f 1 ≠ 0 := by rcases fK with q | q; exacts [q.2.1, q.2.1]
  have ff : 0 < f 1 ^ 2 := by positivity
  have j1 := mul_le_mul_of_nonneg_right l1 ff.le; have j2 := mul_le_mul_of_nonneg_right l2 ff.le
  have j3 := mul_le_mul_of_nonneg_right u1 ff.le; have j4 := mul_le_mul_of_nonneg_right u2 ff.le
  have hL3 : h / e * e = h := by field_simp
  have h3 : 0 ≤ h / e := by positivity
  have h3' : W * (h / e) ≤ L₂ := by refine le_of_mul_le_mul_right (?_ : _ * e ≤ _ * e) e0; rw [mul_assoc, hL3]; linarith
  have nz1 : ∀ p, p ≠ m → p ≠ n → p ≠ o → (pj !₂[t, h, 1] (x (z p))) 1 ≠ 0 := fun p p1 p2 p3 => (q1 p p1 p2 p3).2.1
  refine drop_three_two k mn mo no hj (K1 L₁ U₁) (K2 s W L₂ U₂) cone1 cone2 ?_ ?_ ?_ ?_ acu acu2 ?_ ?_ ?_ ?_ !₂[0, 1, 0] !₂[0, 1, -h] !₂[s * (h / e), 1, -(h / e)]
    ⟨⟨rfl, by simp, by simpa using l5, by simpa using u5⟩, ⟨by simp, by simp, by simpa using l6, by simpa using u6⟩⟩ ⟨⟨rfl, by simp, by simpa using hL1', ?_⟩, ?_⟩ ⟨⟨?_, by simp, ?_, ?_⟩, ?_⟩
    (f 1 • f) ⟨κ * (f 1)⁻¹, by positivity, by rw [hκ, smul_smul, mul_assoc, inv_mul_cancel₀ f1, mul_one]⟩ ?_ (fun p => x (z p) 1) (fun p => (pj !₂[t, h, 1] (x (z p))) 1) (fun p p1 p2 p3 => (q1 p p1 p2 p3).1.1) nz1 ?_ ?_
  · rintro v ⟨a1, a2, a3, a4⟩ v' ⟨b1, b2, b3, b4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply] <;> linarith
  · rintro v ⟨a1, a2, a3, a4⟩ v' ⟨b1, b2, b3, b4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply] <;> linarith
  · rintro v ⟨a1, -⟩; rw [hA, eta v, real_inner_smul_left, ip3, a1]; ring
  · rintro v ⟨a1, -⟩; rw [hD, eta v, real_inner_smul_left, ip3]; linear_combination γ₂ * a1
  · rintro v ⟨a1, a2, a3, a4⟩
    have := mul_le_mul_of_nonneg_right l3 a2.le; have := mul_le_mul_of_nonneg_right u3 a2.le
    exact M2 v a2 (by rw [a1]; linarith) (by rw [a1]; linarith)
  · rintro v ⟨a1, a2, a3, a4⟩
    have i1 := mul_le_mul_of_nonneg_right l4 a2.le; have i2 := mul_le_mul_of_nonneg_right u4 a2.le
    exact M1 v a2 (le_of_mul_le_mul_left (by linarith) W0) (le_of_mul_le_mul_left (by linarith) W0)
  · rintro v ⟨a1, a2, a3, a4⟩
    rw [pG, pjr]; refine cone2 _ ?_ _ g3'
    obtain ⟨c1, c2, c3⟩ := R1 (v 2 / v 1) (by rw [le_div_iff₀ a2]; exact a3) (by rw [div_le_iff₀ a2]; exact a4)
    obtain ⟨q, hq⟩ : ∃ q, q = v 2 / v 1 := ⟨_, rfl⟩
    have eq : v 2 = q * v 1 := by rw [hq]; field_simp
    rw [← hq] at c1 c2 c3
    have c1 := mul_pos c1 a2; have c2 := mul_le_mul_of_nonneg_right c2 a2.le; have c3 := mul_le_mul_of_nonneg_right c3 a2.le
    rw [he] at c2 c3
    have E' : pj !₂[t, h, 1] v = !₂[(t * t + h * h + 1 * 1) * 0 - (t * 0 + h * v 1 + 1 * (q * v 1)) * t, (t * t + h * h + 1 * 1) * v 1 - (t * 0 + h * v 1 + 1 * (q * v 1)) * h, (t * t + h * h + 1 * 1) * (q * v 1) - (t * 0 + h * v 1 + 1 * (q * v 1)) * 1] := by nth_rw 1 [eta v]; rw [a1, eq, pj3]
    rw [E']
    refine M2 _ ?_ ?_ ?_ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Matrix.cons_val] <;> linarith
  · rintro v ⟨a1, a2, a3, a4⟩
    rw [pG, pjr]; refine cone1 _ ?_ _ g3'
    have eq' : W * (v 2 / v 1) * v 1 = W * v 2 := by field_simp
    obtain ⟨c1, c2, c3⟩ := R2 (v 2 / v 1) (le_of_mul_le_mul_right (by rw [eq']; exact a3) a2) (le_of_mul_le_mul_right (by rw [eq']; exact a4) a2)
    obtain ⟨q, hq⟩ : ∃ q, q = v 2 / v 1 := ⟨_, rfl⟩
    have eq : v 2 = q * v 1 := by rw [hq]; field_simp
    have a1 : v 0 = -(s * (q * v 1)) := by rw [← eq]; linarith
    rw [← hq] at c1 c2 c3
    have c1 := mul_pos c1 a2; have c2 := mul_le_mul_of_nonneg_right c2 a2.le; have c3 := mul_le_mul_of_nonneg_right c3 a2.le
    rw [he] at c1 c2 c3
    have E' : pj !₂[t, h, 1] v = !₂[(t * t + h * h + 1 * 1) * -(s * (q * v 1)) - (t * -(s * (q * v 1)) + h * v 1 + 1 * (q * v 1)) * t, (t * t + h * h + 1 * 1) * v 1 - (t * -(s * (q * v 1)) + h * v 1 + 1 * (q * v 1)) * h, (t * t + h * h + 1 * 1) * (q * v 1) - (t * -(s * (q * v 1)) + h * v 1 + 1 * (q * v 1)) * 1] := by nth_rw 1 [eta v]; rw [a1, eq, pj3]
    rw [E']
    refine M1 _ ?_ ?_ ?_ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Matrix.cons_val] <;> linarith
  · simp; linarith
  · rw [hG, real_inner_smul_left, ip3]; ring
  · simp
  · simp; linarith
  · simp; have := mul_nonneg W0.le h3; linarith
  · rw [hG, real_inner_smul_left, ip3]; rw [he] at hL3 ⊢; linear_combination (-γ₃) * hL3
  · rcases fK with ⟨b1, -, b3, b4⟩ | ⟨b1, -, b3, b4⟩
    · left; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.smul_apply, smul_eq_mul]
      · rw [b1, mul_zero]
      · linarith
      · linarith
      · linarith
    · right
      have e1 : f 2 - s * f 0 = W * f 2 := by rw [hW]; linear_combination (-s) * b1
      rw [e1] at b3 b4
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.smul_apply, smul_eq_mul]
      · linear_combination f 1 * b1
      · linarith
      · linarith
      · linarith
  · intro p p1 p2 p3
    obtain ⟨r1, r2⟩ := q1 p p1 p2 p3
    obtain ⟨r1, r1'⟩ := sgn _ r1; obtain ⟨r2, r2'⟩ := sgn _ r2
    refine ⟨r1, r1', ?_, ?_⟩
    · rw [pG, pjr, pjr]; exact cone1 _ r2 _ g3'
    · rw [pG, pjr, pjr]; exact cone2 _ r2' _ g3'
  · intro p q p1 p2 p3 r1 r2 r3 lt
    have := q2 p q p1 p2 p3 r1 r2 r3 lt
    have e : ⟪x (z o), x (z o)⟫_ℝ * ⟪x (z p), x (z q)⟫_ℝ - ⟪x (z o), x (z p)⟫_ℝ * ⟪x (z o), x (z q)⟫_ℝ = γ₃ ^ 2 * ⟪pj !₂[t, h, 1] (x (z p)), x (z q)⟫_ℝ := by
      rw [← (pj_adj _ _ _).1, pG, real_inner_smul_left]
    rw [e, mul_left_comm]; exact mul_pos g3' this

end UnequalIntervals
