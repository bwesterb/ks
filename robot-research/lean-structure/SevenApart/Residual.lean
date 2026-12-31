import SevenApart.Random
import SevenApart.Small

/-!
# Five or more unmet bases (027e, section 3), and the rows `m = 5, 6, 7`

`AngularTable` says what is needed from the table `margin7.txt`; it is proved in `Table.lean`.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)
open NineRequired (ov U)

namespace SevenApart

/-- **What the angular table must satisfy.**  `p` are the weights of the rows, `w t c` the weighted half width of the arc in row `t` of
a ray of height `c`; `U` is the sum of the widths and `ov` bounds the overlap of two arcs at a right angle (027b).
`L` is a lower bound for three rays of a base, `C` an upper bound for a right angle, and `ℓ s` a lower bound for two rays
at a right angle whose heights have the sum `s / 48`; between two values of `s` the bound is linear. -/
structure IsSlack {ι : Type} [Fintype ι] (p : ι → ℝ) (w : ι → ℝ → ℝ) (L C : ℝ) (ℓ : ℕ → ℝ) : Prop where
  p_nonneg : ∀ t, 0 ≤ p t
  w_nonneg : ∀ t c, 0 ≤ w t c
  w_le : ∀ t c, w t c ≤ p t
  triple : ∀ c d f, 0 < c → 0 < d → 0 < f → c + d + f = 1 → L ≤ U w c + U w d + U w f - ov p w c d - ov p w c f - ov p w d f
  contact : ∀ c d, 0 < c → 0 < d → c + d ≤ 1 → ov p w c d ≤ C
  pair : ∀ c d, 0 < c → 0 < d → ∀ (M : ℕ) (θ : ℝ), 43 ≤ M → 0 ≤ θ → θ < 1 → M + θ ≤ 48 → c + d = (M + θ) / 48 →
    (1 - θ) * ℓ M + θ * ℓ (M + 1) ≤ U w c + U w d - ov p w c d

/-- The smallest values of `U + U - Q` on the lines `c + c' = s / 48`, `s = 43, …, 48`. -/
def low : ℕ → ℝ
  | 48 => 86835727549
  | 47 => 87582919980
  | 46 => 85596395023
  | 45 => 83548186718
  | 44 => 81537291105
  | 43 => 79532459896
  | _ => 0

/-- **The named hypothesis on the table**: `L = 86679554089`, `C = 313886017`, `P = 100000000014`, as in the text. -/
def AngularTable : Prop := ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (w : ι → ℝ → ℝ),
  ∑ t, p t = 100000000014 ∧ IsSlack p w 86679554089 313886017 low

section slack
variable {ι : Type} [Fintype ι] {p : ι → ℝ} {w : ι → ℝ → ℝ} {L C : ℝ} {ℓ : ℕ → ℝ}

/-- The bound `A(h)` of the text for two rays whose heights sum to at least `1 - h`, `48 h = i + τ`. -/
theorem IsSlack.score (S : IsSlack p w L C ℓ) {i : ℕ} (hi : i ≤ 4) {τ h β : ℝ} (t1 : τ < 1) (hh : 48 * h = i + τ)
    (h1 : ∀ s, 48 - i ≤ s → s ≤ 48 → β ≤ ℓ s) (h2 : β ≤ (1 - τ) * ℓ (48 - i) + τ * ℓ (47 - i)) {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hs : 1 - h ≤ c + d) (hs1 : c + d ≤ 1) : β ≤ U w c + U w d - ov p w c d := by
  obtain ⟨M, hM⟩ : ∃ M, M = ⌊48 * (c + d)⌋₊ := ⟨_, rfl⟩
  have e1 : (M : ℝ) ≤ 48 * (c + d) := hM ▸ Nat.floor_le (by positivity)
  have e2 : 48 * (c + d) < M + 1 := hM ▸ Nat.lt_floor_add_one _
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 48 * (c + d) - M := ⟨_, rfl⟩
  have hi' : (i : ℝ) ≤ 4 := by exact_mod_cast hi
  have M1 : (47 : ℝ) - i < M + 1 := by linarith
  have M2 : 47 - i ≤ M := by
    have : (47 : ℝ) < M + 1 + i := by linarith
    have : 47 < M + 1 + i := by exact_mod_cast this
    omega
  have M3 : M ≤ 48 := by have : (M : ℝ) ≤ 48 := by linarith
                         exact_mod_cast this
  refine le_trans ?_ (S.pair c d hc hd M θ (by omega) (by linarith) (by linarith) (by linarith) (by rw [hθ]; ring))
  have θ0 : 0 ≤ θ := by linarith
  have θ1 : θ < 1 := by linarith
  rcases Nat.lt_or_ge M (48 - i) with h | h
  · obtain rfl : M = 47 - i := by omega
    have b1 := h1 (48 - i) le_rfl (by omega)
    rw [show 47 - i + 1 = 48 - i by omega]
    have c1 : ((47 - i : ℕ) : ℝ) = 47 - i := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [c1] at hθ
    have : 1 - θ ≤ τ := by linarith
    rcases le_total β (ℓ (47 - i)) with q | q
    · nlinarith
    · nlinarith
  · have b1 := h1 M h M3
    rcases θ0.eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · have : M + 1 ≤ 48 := by
        have : (M : ℝ) < 48 := by linarith
        have : M < 48 := by exact_mod_cast this
        omega
      have b2 := h1 (M + 1) (by omega) this
      nlinarith

variable {V : Type} {x : V → E} {v : E} {F : Finset (Finset V)} {d : ℝ}

theorem height_sum (hx : IsRays x) (hv : v ≠ 0) {T : Finset V} (hT : IsBase x T) {a b c : V} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : cosSq v (x a) + cosSq v (x b) + cosSq v (x c) = 1 := by
  have := sum_one (v := nn v) (nn_norm hv) (nn_norm (hx.ne_zero a)) (nn_norm (hx.ne_zero b)) (nn_norm (hx.ne_zero c))
    (nn_orth (hT.isClique ha hb hab).2) (nn_orth (hT.isClique ha hc hac).2) (nn_orth (hT.isClique hb hc hbc).2)
  rwa [nn_sq, nn_sq, nn_sq] at this

theorem third_of {x : V → E} {T : Finset V} (hT : IsBase x T) (a b : V) :
    ∃ c ∈ T, a ≠ c ∧ b ≠ c := by
  classical
  by_contra h
  push Not at h
  have : T ⊆ {a, b} := fun c hc => by
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_cases h' : a = c
    · exact Or.inl h'.symm
    · exact Or.inr (h c hc h').symm
  have := (Finset.card_le_card this).trans Finset.card_le_two
  have := hT.card_eq
  omega

/-- The winner argument with a bound `g T` for every unmet base. -/
theorem rest (S : IsSlack p w L C ℓ) (hC : 0 ≤ C) (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (hd : 0 ≤ d) {k : ℕ} {s : ℕ → V}
    (h2 : ∀ T ∈ unmetB F k s, ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ Avail x v d k s a ∧ Avail x v d k s b) (g : Finset V → ℝ)
    (hgL : ∀ T ∈ unmetB F k s, g T ≤ L)
    (hg : ∀ T ∈ unmetB F k s, ∀ z ∈ T, ¬Avail x v d k s z → ∀ c c', 0 < c → 0 < c' → c + c' = 1 - cosSq v (x z) →
      g T ≤ U w c + U w c' - ov p w c c')
    (hsum : ∑ T ∈ unmetB F k s, (∑ i, p i - g T) + (unmetB F k s).card.choose 2 * C < ∑ i, p i) :
    ∃ c : Set V, (∀ a ∈ c, Avail x v d k s a) ∧ NoRightAngle x c ∧ ∀ T ∈ unmetB F k s, ∃ a ∈ T, a ∈ c := by
  by_contra hcon
  have hB : ∀ T ∈ unmetB F k s, IsBase x T := fun T hT => hF T (unmet_subset hT)
  have pos : ∀ a, Avail x v d k s a → 0 < cosSq v (x a) := fun a h => hd.trans_lt h.1
  refine absurd (winners (A := {a | Avail x v d k s a}) hx hv hB pos (fun c c1 c2 => ?_) S.p_nonneg S.w_nonneg S.w_le hC S.contact g
    fun T hT => ?_) (not_le.2 hsum)
  · by_contra hc
    push Not at hc
    exact hcon ⟨c, c1, c2, hc⟩
  · obtain ⟨a, ha, b, hb, hab, aA, bA⟩ := h2 T hT
    obtain ⟨c, hc, hac, hbc⟩ := third_of (hB T hT) a b
    have hs := height_sum hx hv (hB T hT) ha hb hc hab hac hbc
    by_cases cA : Avail x v d k s c
    · exact Or.inl ⟨a, ha, b, hb, c, hc, hab, hac, hbc, aA, bA, cA,
        (hgL T hT).trans (S.triple _ _ _ (pos a aA) (pos b bA) (pos c cA) hs)⟩
    · exact Or.inr ⟨a, ha, b, hb, hab, aA, bA, hg T hT c hc cA _ _ (pos a aA) (pos b bA) (by linarith)⟩

/-- All unmet bases with the same bound. -/
theorem rest_const (S : IsSlack p w L C ℓ) (hC : 0 ≤ C) (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (hd : 0 ≤ d) {k : ℕ}
    {s : ℕ → V} (h2 : ∀ T ∈ unmetB F k s, ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ Avail x v d k s a ∧ Avail x v d k s b) {β h : ℝ} (hL : β ≤ L)
    (hu : ∀ T ∈ unmetB F k s, ∀ z ∈ T, ¬Avail x v d k s z → cosSq v (x z) ≤ h)
    (hβ : ∀ c c', 0 < c → 0 < c' → 1 - h ≤ c + c' → c + c' ≤ 1 → β ≤ U w c + U w c' - ov p w c c')
    (hsum : (unmetB F k s).card * (∑ i, p i - β) + (unmetB F k s).card.choose 2 * C < ∑ i, p i) :
    ∃ c : Set V, (∀ a ∈ c, Avail x v d k s a) ∧ NoRightAngle x c ∧ ∀ T ∈ unmetB F k s, ∃ a ∈ T, a ∈ c := by
  refine rest S hC hx hv hF hd h2 (fun _ => β) (fun _ _ => hL) (fun T hT z hz hzA c c' c0 c0' e => hβ c c' c0 c0' ?_ ?_) ?_
  · linarith [hu T hT z hz hzA]
  · have : 0 ≤ cosSq v (x z) := by unfold cosSq; positivity
    linarith
  · rw [Finset.sum_const, nsmul_eq_mul]; exact hsum

/-! ### Heights of unavailable rays after 0, 1, 2 selections -/

variable {k : ℕ} {s : ℕ → V} {t : ℕ → Finset V}

theorem others (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (h : IsChain x v F d k s t) {j : ℕ} (j1 : 1 ≤ j) (j2 : j ≤ k) :
    ∃ a b, a ∈ t j ∧ b ∈ t j ∧ a ≠ s j ∧ b ≠ s j ∧ a ≠ b ∧ cosSq v (x (s j)) + cosSq v (x a) + cosSq v (x b) = 1 := by
  classical
  have hb := hF _ (h.memF j j1 j2)
  have hs := h.mem j j1 j2
  obtain ⟨a, ha, hne⟩ : ∃ a ∈ t j, a ≠ s j := by
    by_contra hcon
    push Not at hcon
    have := Finset.card_le_one.2 fun a ha b hb => (hcon a ha).trans (hcon b hb).symm
    have := hb.card_eq
    omega
  obtain ⟨c, hc, h1, h2⟩ := third_of hb (s j) a
  exact ⟨a, c, ha, hc, hne, h1.symm, h2, height_sum hx hv hb hs ha hc hne.symm h1 h2⟩

theorem first_high (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (h : IsChain x v F d k s t) (hk : 1 ≤ k) :
    1 - cosSq v (x (s 1)) ≤ 2 * d := by
  obtain ⟨a, b, ha, hb, a1, b1, -, e⟩ := others hx hv hF h le_rfl hk
  have := (h.unav 1 le_rfl hk a ha a1).resolve_right (by rintro ⟨i, h1, h2, -⟩; omega)
  have := (h.unav 1 le_rfl hk b hb b1).resolve_right (by rintro ⟨i, h1, h2, -⟩; omega)
  linarith

theorem second_high (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (hd : 0 ≤ d) (h : IsChain x v F d k s t) (hk : 2 ≤ k) :
    1 - cosSq v (x (s 2)) ≤ 3 * d := by
  obtain ⟨a, b, ha, hb, a1, b1, hab, e⟩ := others hx hv hF h (by norm_num : 1 ≤ 2) hk
  have f := first_high hx hv hF h (by omega)
  have key : ∀ a ∈ t 2, a ≠ s 2 → cosSq v (x a) ≤ d ∨ ⟪x (s 1), x a⟫_ℝ = 0 ∧ cosSq v (x a) ≤ 2 * d := by
    intro a ha a1
    refine (h.unav 2 (by norm_num) hk a ha a1).imp id fun ⟨i, i1, i2, i3⟩ => ?_
    obtain rfl : i = 1 := by omega
    exact ⟨i3, by linarith [height_two hv (hx.ne_zero (s 1)) (hx.ne_zero a) i3]⟩
  rcases key a ha a1 with p | p <;> rcases key b hb b1 with q | q
  · linarith
  · linarith [q.2]
  · linarith [p.2]
  · exact absurd (separate hx (hF _ (h.memF 2 (by norm_num) hk)) (h.unmet 1 2 le_rfl (by norm_num) hk) ha hb p.1 q.1) hab

/-- After `k ≤ 2` selections unavailable rays have height at most `(k + 1) d`. -/
theorem unavail_le (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (hd : 0 ≤ d) (h : IsChain x v F d k s t) (hk : k ≤ 2) {z : V}
    (hz : ¬Avail x v d k s z) : cosSq v (x z) ≤ (k + 1) * d := by
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rcases not_avail hz with h1 | ⟨i, i1, i2, i3⟩
  · nlinarith
  · have := height_two hv (hx.ne_zero (s i)) (hx.ne_zero z) i3
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
    · have := first_high hx hv hF h (by omega)
      have k1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      nlinarith
    · have := second_high hx hv hF hd h (by omega)
      have k1 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
      nlinarith

/-- **One selection, and every unmet base has a ray above `d` at a right angle to it**: choose in every unmet base an available ray
with squared cosine at least 1/2 to the selected ray. -/
theorem all_at_first (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t)
    (h2 : ∀ T ∈ unmetB F k s, ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ Avail x v d k s a ∧ Avail x v d k s b)
    (hz : ∀ T ∈ unmetB F k s, ∃ z ∈ T, ¬Avail x v d k s z ∧ ⟪x (s 1), x z⟫_ℝ = 0) :
    ∃ c : Set V, (∀ a ∈ c, Avail x v d k s a) ∧ NoRightAngle x c ∧ ∀ T ∈ unmetB F k s, ∃ a ∈ T, a ∈ c := by
  have hB : ∀ T ∈ unmetB F k s, IsBase x T := fun T hT => hF T (unmet_subset hT)
  have s0 := hx.ne_zero (s 1)
  have ex : ∀ T, ∃ a, T ∈ unmetB F k s → a ∈ T ∧ Avail x v d k s a ∧ 1 / 2 ≤ cosSq (x (s 1)) (x a) := by
    intro T
    by_cases hT : T ∈ unmetB F k s
    swap
    · exact ⟨s 1, fun h => absurd h hT⟩
    obtain ⟨a, ha, b, hb, hab, aA, bA⟩ := h2 T hT
    obtain ⟨z, zT, zA, z0⟩ := hz T hT
    have e := height_sum hx s0 (hB T hT) ha hb zT hab (fun e => zA (e ▸ aA)) (fun e => zA (e ▸ bA))
    have e0 : cosSq (x (s 1)) (x z) = 0 := by unfold cosSq; rw [z0]; norm_num
    rcases le_total (1 / 2) (cosSq (x (s 1)) (x a)) with h | h
    · exact ⟨a, fun _ => ⟨ha, aA, h⟩⟩
    · exact ⟨b, fun _ => ⟨hb, bA, by linarith⟩⟩
  choose f hf using ex
  refine ⟨{a | ∃ T ∈ unmetB F k s, a = f T}, ?_, ?_, fun T hT => ⟨f T, (hf T hT).1, T, hT, rfl⟩⟩
  · rintro a ⟨T, hT, rfl⟩; exact (hf T hT).2.1
  · rintro a ⟨T, hT, ea⟩ b ⟨T', hT', eb⟩ hab h0
    obtain ⟨aT, aA, a2⟩ := ea ▸ hf T hT
    obtain ⟨bT', bA, b2⟩ := eb ▸ hf T' hT'
    -- equality: the selected ray lies in the plane of `a` and `b`
    have key : ∀ {a b : V} {T : Finset V}, T ∈ unmetB F k s → a ∈ T → Avail x v d k s a → ⟪x a, x b⟫_ℝ = 0 →
        1 / 2 ≤ cosSq (x (s 1)) (x a) → 1 / 2 ≤ cosSq (x (s 1)) (x b) → b ∈ T := by
      intro a b T hT aT aA h0 a2 b2
      have hle := height_two s0 (hx.ne_zero a) (hx.ne_zero b) h0
      obtain ⟨z, zT, zA, z0⟩ := hz T hT
      have haz : a ≠ z := fun e => zA (e ▸ aA)
      have az : ⟪x a, x z⟫_ℝ = 0 := ((hB T hT).isClique aT zT haz).2
      by_contra hbT
      have hb0 : ⟪x (s 1), x b⟫_ℝ ≠ 0 := by
        intro e; unfold cosSq at b2; rw [e] at b2; norm_num at b2
      -- the residue of the selected ray is zero
      have e1 : cosSq (x (s 1)) (x a) = 1 / 2 := by linarith
      have e2 : cosSq (x (s 1)) (x b) = 1 / 2 := by linarith
      have bz : ⟪x b, x z⟫_ℝ = 0 := by
        have na := nn_norm (hx.ne_zero a)
        have nb := nn_norm (hx.ne_zero b)
        have ns := nn_norm s0
        have oab := nn_orth h0
        set S₁ := nn (x (s 1))
        have r : ‖S₁ - ⟪S₁, nn (x a)⟫_ℝ • nn (x a) - ⟪S₁, nn (x b)⟫_ℝ • nn (x b)‖ ^ 2 = 0 := by
          have aa : ⟪nn (x a), nn (x a)⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, na]; norm_num
          have bb : ⟪nn (x b), nn (x b)⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, nb]; norm_num
          have ss : ⟪S₁, S₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ns]; norm_num
          have oba : ⟪nn (x b), nn (x a)⟫_ℝ = 0 := by rw [real_inner_comm]; exact oab
          have q1 : ⟪S₁, nn (x a)⟫_ℝ ^ 2 = 1 / 2 := by rw [nn_sq, e1]
          have q2 : ⟪S₁, nn (x b)⟫_ℝ ^ 2 = 1 / 2 := by rw [nn_sq, e2]
          rw [← real_inner_self_eq_norm_sq]
          simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, aa, bb, ss, oab, oba,
            real_inner_comm S₁ (nn (x a)), real_inner_comm S₁ (nn (x b))]
          linarith
        have r' : S₁ - ⟪S₁, nn (x a)⟫_ℝ • nn (x a) - ⟪S₁, nn (x b)⟫_ℝ • nn (x b) = 0 := by
          rw [← norm_eq_zero]; exact pow_eq_zero_iff (two_ne_zero) |>.1 r
        have r2 := congrArg (fun y => ⟪y, nn (x z)⟫_ℝ) r'
        simp only [inner_sub_left, real_inner_smul_left, inner_zero_left, nn_orth z0, nn_orth az, S₁, mul_zero, sub_zero, zero_sub,
          neg_eq_zero, mul_eq_zero] at r2
        have cn : ∀ {y y' : E}, y ≠ 0 → y' ≠ 0 → ⟪nn y, nn y'⟫_ℝ = 0 → ⟪y, y'⟫_ℝ = 0 := by
          intro y y' hy hy' e
          rw [nn_inner, mul_eq_zero, mul_eq_zero] at e
          exact (e.resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hy))).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hy'))
        rcases r2 with r2 | r2
        · exact absurd (cn s0 (hx.ne_zero b) r2) hb0
        · exact cn (hx.ne_zero b) (hx.ne_zero z) r2
      exact haz (separate hx (hB T hT) hbT aT zT (by rw [real_inner_comm]; exact h0) bz)
    have bT := key hT aT aA h0 a2 b2
    have aT' := key hT' bT' bA (by rw [real_inner_comm]; exact h0) b2 a2
    have hTT : T = T' := by
      by_contra hne
      exact hab (triangle_share (noSquare hx) (hB T hT) (hB T' hT') hne aT bT aT' bT')
    exact hab (by rw [ea, eb, hTT])

/-- One selection: a base whose unavailable rays are all at most `d` high gets the better bound `β₀`. -/
theorem rest_one (S : IsSlack p w L C ℓ) (hC : 0 ≤ C) (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (hd : 0 ≤ d)
    (h : IsChain x v F d 1 s t)
    (h2 : ∀ T ∈ unmetB F 1 s, ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ Avail x v d 1 s a ∧ Avail x v d 1 s b) {β β₀ : ℝ} (hL : β ≤ L) (hL₀ : β₀ ≤ L)
    (hβ : ∀ c c', 0 < c → 0 < c' → 1 - 2 * d ≤ c + c' → c + c' ≤ 1 → β ≤ U w c + U w c' - ov p w c c')
    (hβ₀ : ∀ c c', 0 < c → 0 < c' → 1 - d ≤ c + c' → c + c' ≤ 1 → β₀ ≤ U w c + U w c' - ov p w c c')
    (hsum : (unmetB F 1 s).card * (∑ i, p i - β) - (β₀ - β) + (unmetB F 1 s).card.choose 2 * C < ∑ i, p i) :
    ∃ c : Set V, (∀ a ∈ c, Avail x v d 1 s a) ∧ NoRightAngle x c ∧ ∀ T ∈ unmetB F 1 s, ∃ a ∈ T, a ∈ c := by
  classical
  by_cases h0 : ∃ T₀ ∈ unmetB F 1 s, ∀ z ∈ T₀, ¬Avail x v d 1 s z → cosSq v (x z) ≤ d
  · obtain ⟨T₀, hT₀, hz₀⟩ := h0
    have nn' : ∀ z, 0 ≤ cosSq v (x z) := fun z => by unfold cosSq; positivity
    refine rest S hC hx hv hF hd h2 (fun T => if T = T₀ then β₀ else β) (fun T _ => by split_ifs <;> assumption)
      (fun T hT z hz hzA c c' c0 c0' e => ?_) ?_
    · split_ifs with hTT
      · subst hTT; exact hβ₀ c c' c0 c0' (by linarith [hz₀ z hz hzA]) (by linarith [nn' z])
      · have := unavail_le hx hv hF hd h (by norm_num) hzA
        push_cast at this
        exact hβ c c' c0 c0' (by linarith) (by linarith [nn' z])
    · have e : ∀ T, ∑ i, p i - (if T = T₀ then β₀ else β) = (∑ i, p i - β) - (if T = T₀ then β₀ - β else 0) := fun T => by
        split_ifs <;> ring
      simp only [e]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq' (unmetB F 1 s) T₀, ite_eq_left hT₀]
      exact hsum
  · push Not at h0
    refine all_at_first hx hF h2 fun T hT => ?_
    obtain ⟨z, zT, zA, hz⟩ := h0 T hT
    obtain ⟨i, i1, i2, i3⟩ := (not_avail zA).resolve_left (not_le.2 hz)
    obtain rfl : i = 1 := by omega
    exact ⟨z, zT, zA, i3⟩

end slack

/-! ### The rows 5, 6, 7 -/

theorem margin_five_of (hT : AngularTable) : Margin 5 (37 / 400) := by
  obtain ⟨ι, _, p, w, hP, S⟩ := hT
  refine margin_of (by norm_num) (fun k hk v => ?_) fun x v F hx hv hF hc k s t h h5 h2 => ?_
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
    · exact no_block0 (by norm_num)
    · exact no_block1 (by norm_num)
    · exact no_block2 (by norm_num)
    · exact no_block3 (by norm_num)
    · exact no_block4 le_rfl
  · have hc' := h.card
    obtain rfl : k = 0 := by omega
    have hr : (unmetB F 0 s).card = 5 := by omega
    refine rest_const S (by norm_num) hx hv hF (by norm_num) h2 (β := 80655165373) (h := 37 / 400) (by norm_num)
      (fun T _ z _ hzA => by have := unavail_le hx hv hF (by norm_num) h (by norm_num) hzA; push_cast at this; linarith)
      (fun c c' => S.score (i := 4) (τ := 11 / 25) le_rfl (by norm_num) (by norm_num) (fun s h1 h2 => ?_) (by norm_num [low])) ?_
    · interval_cases s <;> norm_num [low]
    · rw [hr, hP]; norm_num [Nat.choose]

theorem margin_six_of (hT : AngularTable) : Margin 6 (1 / 20) := by
  obtain ⟨ι, _, p, w, hP, S⟩ := hT
  refine margin_of (by norm_num) (fun k hk v => ?_) fun x v F hx hv hF hc k s t h h5 h2 => ?_
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact no_block0 (by norm_num)
    · exact no_block1 (by norm_num)
    · exact no_block2 (by norm_num)
    · exact no_block3 (by norm_num)
    · exact no_block4 (by norm_num)
    · exact no_block5 le_rfl
  · have hc' := h.card
    have s0 : ∀ c c' : ℝ, 0 < c → 0 < c' → 1 - 1 / 20 ≤ c + c' → c + c' ≤ 1 → 84777111701 ≤ U w c + U w c' - ov p w c c' := fun c c' =>
      S.score (i := 2) (τ := 2 / 5) (by norm_num) (by norm_num) (by norm_num) (fun s h1 h2 => by interval_cases s <;> norm_num [low])
        (by norm_num [low])
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · refine rest_const S (by norm_num) hx hv hF (by norm_num) h2 (β := 84777111701) (h := 1 / 20) (by norm_num)
        (fun T _ z _ hzA => by have := unavail_le hx hv hF (by norm_num) h (by norm_num) hzA; push_cast at this; linarith) s0 ?_
      rw [hP]
      rcases (by omega : (unmetB F 0 s).card = 5 ∨ (unmetB F 0 s).card = 6) with hr | hr <;> rw [hr] <;> norm_num [Nat.choose]
    · refine rest_one S (by norm_num) hx hv hF (by norm_num) h h2 (β := 79933426137) (β₀ := 84777111701) (by norm_num) (by norm_num)
        (fun c c' => S.score (i := 4) (τ := 4 / 5) (by norm_num) (by norm_num) (by norm_num)
          (fun s h1 h2 => by interval_cases s <;> norm_num [low]) (by norm_num [low])) s0 ?_
      rw [hP, show (unmetB F 1 s).card = 5 by omega]; norm_num [Nat.choose]

/-- The search with six forced rays, as a hypothesis here; proved in `Six.lean`. -/
def SearchSix : Prop := go (par 6) 6 [] = true

theorem margin_seven_of (h6 : SearchSix) (hT : AngularTable) : Margin 7 (1 / 33) := by
  obtain ⟨ι, _, p, w, hP, S⟩ := hT
  refine margin_of (by norm_num) (fun k hk v => ?_) fun x v F hx hv hF hc k s t h h5 h2 => ?_
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact no_block0 (by norm_num)
    · exact no_block1 (by norm_num)
    · exact no_block2 (by norm_num)
    · exact no_block3 (by norm_num)
    · exact no_block4 (by norm_num)
    · exact no_block5 (by norm_num)
    · exact fun _ _ _ => not_blocked (P := par 6) h6 (by decide) (by simp only [par]; push_cast; norm_num)
  · have hc' := h.card
    have s0 : ∀ c c' : ℝ, 0 < c → 0 < c' → 1 - 1 / 33 ≤ c + c' → c + c' ≤ 1 → 86679554089 ≤ U w c + U w c' - ov p w c c' := fun c c' =>
      S.score (i := 1) (τ := 5 / 11) (by norm_num) (by norm_num) (by norm_num) (fun s h1 h2 => by interval_cases s <;> norm_num [low])
        (by norm_num [low])
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · refine rest_const S (by norm_num) hx hv hF (by norm_num) h2 (β := 86679554089) (h := 1 / 33) le_rfl
        (fun T _ z _ hzA => by have := unavail_le hx hv hF (by norm_num) h (by norm_num) hzA; push_cast at this; linarith) s0 ?_
      rw [hP]
      rcases (by omega : (unmetB F 0 s).card = 5 ∨ (unmetB F 0 s).card = 6 ∨ (unmetB F 0 s).card = 7) with hr | hr | hr <;> rw [hr] <;>
        norm_num [Nat.choose]
    · refine rest_one S (by norm_num) hx hv hF (by norm_num) h h2 (β := 83734387473) (β₀ := 86679554089) (by norm_num) le_rfl
        (fun c c' => S.score (i := 2) (τ := 10 / 11) (by norm_num) (by norm_num) (by norm_num)
          (fun s h1 h2 => by interval_cases s <;> norm_num [low]) (by norm_num [low])) s0 ?_
      rw [hP]
      rcases (by omega : (unmetB F 1 s).card = 5 ∨ (unmetB F 1 s).card = 6) with hr | hr <;> rw [hr] <;> norm_num [Nat.choose]
    · refine rest_const S (by norm_num) hx hv hF (by norm_num) h2 (β := 80808261574) (h := 3 / 33) (by norm_num)
        (fun T _ z _ hzA => by have := unavail_le hx hv hF (by norm_num) h (by norm_num) hzA; push_cast at this; linarith)
        (fun c c' => S.score (i := 4) (τ := 4 / 11) le_rfl (by norm_num) (by norm_num)
          (fun s h1 h2 => by interval_cases s <;> norm_num [low]) (by norm_num [low])) ?_
      rw [hP, show (unmetB F 2 s).card = 5 by omega]; norm_num [Nat.choose]

end SevenApart
