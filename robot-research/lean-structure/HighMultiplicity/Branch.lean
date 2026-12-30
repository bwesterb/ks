import HighMultiplicity.Check
import HighMultiplicity.Transfer
import HighMultiplicity.Paths

/-!
# Certificates with the better distribution and the counts of paths

As `Check.lean`, with the prices `pT` from `Transfer.lean`, and with a case distinction over the numbers `b`, `c` of bases with two and three shared rays.  A
certificate may use `∑ b_x = 2b`, `∑ c_x = 3c`, (2) of 046g, `path_two` and `path_three`.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace HighMultiplicity

open TriangleRules
open PatternRule TakeOver FlatBudget
open NoFourfold (Covered Shared through)
open ReflectedRepairs (mass vv cm ex priv pay kk uplus)

/-- Twice the price of a type in a system with `∑ (r-2) = L`. -/
def pT (s : Bool) (L r b c : ℕ) : ℕ :=
  if r = 2 then 2 * kN s b c + (if b = 1 ∧ c = 0 then sv s else 0) else top s r b c 10 + sv s * min b (L + 2 - r)

section System
open Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

lemma pT_false (L r b c : ℕ) : pT false L r b c = pN false r b c := by
  unfold pT pN sv; simp

lemma both_zero {v : V} (hv : Shared T v) (h2 : mult T v = 2) : both T v = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun _ ht h' => h'.2 v (Finset.mem_filter.2 ⟨(mem_through.1 ht).2, hv⟩) h2)

/-- **(3) of 046g with the better distribution**, twice; the high rays pay `35500` for each base counted by `both`. -/
theorem budget_both (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) (hG : GraphUncolourable G T)
    (hA : Active G T) :
    2 * 10 ^ 7 + 4 * sv true * (priv T).card ≤ 4 * sl true * numExtra G T +
      ∑ v with Shared T v, (pT true 0 (mult T v) (occ T 2 v) (occ T 3 v) + 71000 * both T v) := by
  have hi : ∀ v, Shared T v → mult T v ≠ 2 → 2 * (mass (Lo G T x v) + 35500 * both T v) ≤
      2 * sl true * ex G T v + (pT true 0 (mult T v) (occ T 2 v) (occ T 3 v) + 71000 * both T v : ℕ) := fun v hv h => by
    have h1 := lo_high cN_bound hx hT hL hv
    rw [high_cN, (type_of hT hv).1, (type_of hT hv).2] at h1
    have h2 := price_high true (b := occ T 2 v) (c := occ T 3 v) h (ex G T v)
    have h4 : hN (mult T v) (occ T 2 v + 2 * occ T 3 v) (jj (occ T 2 v) (occ T 3 v)) (ex G T v) ≤
        2 * sl true * ex G T v + pT true 0 (mult T v) (occ T 2 v) (occ T 3 v) := by
      unfold pN at h2; unfold pT
      rw [ite_eq_right h] at h2 ⊢; omega
    have h5 : ((_ : ℕ) : ℝ) ≤ ((_ : ℕ) : ℝ) := Nat.cast_le.2 h4
    push_cast at h5 ⊢; linarith
  have lo : ∀ v, Shared T v → mult T v = 2 →
      2 * (ReflectedRepairs.uu (most T v) (zz T v - most T v) (ex G T v) + tenth (most T v) (zz T v - most T v) : ℝ) ≤
      2 * sl true * ex G T v + (pT true 0 (mult T v) (occ T 2 v) (occ T 3 v) + 71000 * both T v : ℕ) := fun v hv h => by
    obtain ⟨e1, e2⟩ := type_of hT hv
    have p := price_two true (b := occ T 2 v) (c := occ T 3 v) (m := ex G T v) (by have := (zz_eq hT hv).2; omega)
      (fun h' => hA.2 v h (by omega))
    rw [← e2, ← e1] at p
    have u : (ReflectedRepairs.uu (most T v) (zz T v - most T v) (ex G T v) : ℝ) ≤ uplus (most T v) (zz T v - most T v) (ex G T v) := by
      exact_mod_cast Nat.le_add_right _ _
    have t : (2 * tenth (most T v) (zz T v - most T v) + pN true 2 (occ T 2 v) (occ T 3 v) : ℝ) ≤
        (pT true 0 (mult T v) (occ T 2 v) (occ T 3 v) + 71000 * both T v : ℕ) := by
      have : 2 * tenth (most T v) (zz T v - most T v) + pN true 2 (occ T 2 v) (occ T 3 v) ≤
          pT true 0 (mult T v) (occ T 2 v) (occ T 3 v) + 71000 * both T v := by
        have hb := (zz_eq hT hv).2
        rw [h] at hb
        rw [both_zero hv h, mul_zero, add_zero, e2, e1, h]; unfold pT pN; rw [ite_eq_left rfl, ite_eq_left rfl]
        generalize occ T 2 v = b at *
        generalize occ T 3 v = c at *
        have : b ≤ 2 := by omega
        have : c ≤ 2 := by omega
        interval_cases b <;> interval_cases c <;> first | omega | (norm_num [tenth, jj, sv]; done) | (norm_num [tenth, jj, sv]; omega)
      exact_mod_cast this
    linarith
  have e := ReflectedRepairs.sum_ex (G := G) (T := T)
  have split : ∑ v with Shared T v, ((2 * sl true * ex G T v + (pT true 0 (mult T v) (occ T 2 v) (occ T 3 v) + 71000 * both T v : ℕ)) / 2 : ℝ) =
      sl true * ∑ v with Shared T v, (ex G T v : ℝ) + (∑ v with Shared T v, ((pT true 0 (mult T v) (occ T 2 v) (occ T 3 v) + 71000 * both T v : ℕ) : ℝ)) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have h := part_total hx hT hL hG fun v hv =>
    (show _ ≤ (2 * sl true * ex G T v + (pT true 0 (mult T v) (occ T 2 v) (occ T 3 v) + 71000 * both T v : ℕ) : ℝ) / 2 by
      by_cases h : mult T v = 2
      · have a := two_pays hx hT hL h (hA.2 v h)
        have b := lo v hv h
        linarith
      · have a := high_pays (G := G) hx hT hL h
        have b := hi v hv h
        linarith)
  have p : ∑ v ∈ priv T, pay (ex G T v) ≤ ∑ v ∈ priv T, ((sl true : ℝ) * ex G T v - 2 * sv true) :=
    Finset.sum_le_sum fun v hv => by
      have := ReflectedRepairs.pay_crit (r := 71000) (by norm_num) le_rfl (hA.1 v hv)
      norm_num [sl, sv] at this ⊢; linarith
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at p
  rw [split] at h
  have : (2 * 10 ^ 7 + 4 * sv true * (priv T).card : ℝ) ≤ 4 * sl true * numExtra G T +
      ∑ v with Shared T v, ((pT true 0 (mult T v) (occ T 2 v) (occ T 3 v) + 71000 * both T v : ℕ) : ℝ) := by
    linarith [congrArg (fun y => 2 * (sl true : ℝ) * y) e]
  exact_mod_cast this

/-- The same with `both ≤ min b (L - (r - 2))`, for both slopes. -/
theorem budget' (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) (hG : GraphUncolourable G T)
    (hA : Active G T) (s : Bool) :
    2 * 10 ^ 7 + 4 * sv s * (priv T).card ≤ 4 * sl s * numExtra G T +
      ∑ v with Shared T v, pT s (excess T) (mult T v) (occ T 2 v) (occ T 3 v) := by
  cases s with
  | false => simp only [pT_false]; exact budget hx hT hL hG hA false
  | true =>
  refine (budget_both hx hT hL hG hA).trans (Nat.add_le_add_left (Finset.sum_le_sum fun v hv => ?_) _)
  have hv := (Finset.mem_filter.1 hv).2
  by_cases h : mult T v = 2
  · rw [both_zero hv h]; unfold pT; rw [ite_eq_left h, ite_eq_left h, mul_zero, add_zero]
  · have := both_le hL hv; have := both_le_occ (T := T) v
    unfold pT; rw [ite_eq_right h, ite_eq_right h]
    have : sv true = 71000 := rfl
    have h2 := shared_iff.1 hv
    change 2 ≤ mult T v at h2
    rw [this]; omega

end System

/-- A certificate: multipliers for `∑ (r-1)`, the number of shared rays, (2) of 046g, `∑ b_x`, `∑ c_x`, `path_two k2`, `path_three k3`. -/
structure Mult where
  s : Bool
  p : ℤ
  e : ℤ
  k : ℤ
  be : ℤ
  ce : ℤ
  l2 : ℤ
  k2 : ℕ
  l3 : ℤ
  k3 : ℕ

/-- The value of a certificate at a type. -/
def Mult.val (q : Mult) (r b c : ℤ) : ℤ :=
  q.p * (r - 1) + q.e + q.k * ((b + 2 * c) ^ 2 - 2 * c) + q.be * b + q.ce * c +
    q.l2 * ((b + c) * (b + c - 1) * (2 * q.k2 + 3 - (b + c))) + q.l3 * (c * (c - 1) * (2 * q.k3 + 3 - c) + if 0 < c then 2 * b else 0)

/-- An upper bound of the sum of the values: `w = 3N - n`, `h` shared rays, `b`, `c` bases. -/
def Mult.total (q : Mult) (w h b c : ℤ) : ℤ :=
  q.p * w + q.e * h + q.k * (h * (h - 1)) + q.be * (2 * b) + q.ce * (3 * c) +
    q.l2 * ((b + c) * (b + c - 1 + q.k2 * (q.k2 + 1))) + q.l3 * (c * (c - 1 + q.k3 * (q.k3 + 1)) + 2 * b)

/-- The certificate bounds the price of every type with at most `L + 2` bases. -/
def Mult.Ok (q : Mult) (L : ℕ) : Prop := 0 ≤ q.k ∧ 0 ≤ q.l2 ∧ 0 ≤ q.l3 ∧
  ∀ r < L + 3, ∀ b < r + 1, ∀ c < r + 1, 2 ≤ r → b + c ≤ r → (pT q.s L r b c : ℤ) ≤ q.val r b c

instance (q : Mult) (L : ℕ) : Decidable (q.Ok L) := by unfold Mult.Ok; infer_instance

/-- The certificate excludes `E ≤ L + B - 1` for these `b`, `c`. -/
def Mult.Wins (q : Mult) (n N B L b c : ℕ) : Prop :=
  q.total (3 * N - n) (3 * N - n - L) b c + 4 * sl q.s * (L + B - 1) < 2 * 10 ^ 7 + 4 * (sv q.s : ℤ) * (n - (3 * N - n - L))

instance (q : Mult) (n N B L b c : ℕ) : Decidable (q.Wins n N B L b c) := by unfold Mult.Wins; infer_instance

/-- One of the certificates wins for `b`, `c`, or the case is in `skip`, or `b`, `c` are impossible (`a + b + c ≤ N`, `0 ≤ a`). -/
def Case (n N B : ℕ) (skip : List (ℕ × ℕ × ℕ)) (l : List Mult) (L b c : ℕ) : Prop :=
  2 * (3 * N - n) < 2 * b + 3 * c + L ∨ N + b + 2 * c + L < 2 * (3 * N - n) ∨ (L, b, c) ∈ skip ∨ ∃ q ∈ l, q.Wins n N B L b c

instance (n N B : ℕ) (skip : List (ℕ × ℕ × ℕ)) (l : List Mult) (L b c : ℕ) : Decidable (Case n N B skip l L b c) := by
  unfold Case; infer_instance

/-- For every `L` a list of certificates; for every `b`, `c` that is possible one of them wins, up to the cases in `skip`. -/
def Covers (n N B : ℕ) (skip : List (ℕ × ℕ × ℕ)) (l : List (List Mult)) : Prop :=
  l.length + 1 = 3 * N - n ∧ ∀ i : Fin l.length, (∀ q ∈ l.get i, q.Ok (i + 1)) ∧
    ∀ b < N + 1, ∀ c < N + 1, Case n N B skip (l.get i) (i + 1) b c

instance (n N B : ℕ) (skip : List (ℕ × ℕ × ℕ)) (l : List (List Mult)) : Decidable (Covers n N B skip l) := by unfold Covers; infer_instance

section System
open Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

/-- The sum of the values of a certificate over the shared rays. -/
theorem val_sum (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) {q : Mult} (hk : 0 ≤ q.k) (hl2 : 0 ≤ q.l2) (hl3 : 0 ≤ q.l3) :
    ∑ v with Shared T v, q.val (mult T v) (occ T 2 v) (occ T 3 v) ≤
      q.total (3 * T.card - (T.biUnion id).card) (numSh T) (bases T 2) (bases T 3) := by
  have h3 : (∑ v with Shared T v, zz T v ^ 2 : ℤ) ≤ numSh T * (numSh T - 1) + 6 * bases T 3 := by
    have := mate_count x G T hx hT
    have e : ((numSh T * (numSh T - 1) : ℕ) : ℤ) = numSh T * (numSh T - 1) := by
      rcases Nat.eq_zero_or_pos (numSh T) with h | h
      · rw [h]; simp
      · push_cast [Nat.cast_sub h]; ring
    rw [← e]; exact_mod_cast this
  have h4 : (∑ v with Shared T v, (occ T 3 v : ℤ)) = 3 * bases T 3 := by exact_mod_cast sum_occ (T := T) 3
  have h4' : (∑ v with Shared T v, (occ T 2 v : ℤ)) = 2 * bases T 2 := by exact_mod_cast sum_occ (T := T) 2
  have h5 : (∑ v with Shared T v, ((mult T v : ℤ) - 1)) = 3 * T.card - (T.biUnion id).card := by
    have := sum_mult hT
    have e : (∑ v with Shared T v, ((mult T v : ℤ) - 1)) = ((∑ v with Shared T v, (mult T v - 1) : ℕ) : ℤ) := by
      push_cast
      refine Finset.sum_congr rfl fun v hv => ?_
      have := shared_iff.1 (Finset.mem_filter.1 hv).2
      rw [Nat.cast_sub (by unfold mult; omega)]; rfl
    rw [e]; omega
  have h6 : ∑ v with Shared T v, (((occ T 2 v : ℤ) + 2 * occ T 3 v) ^ 2 - 2 * occ T 3 v) ≤ (numSh T : ℤ) * (numSh T - 1) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h4]
    have : ∑ v with Shared T v, ((occ T 2 v : ℤ) + 2 * occ T 3 v) ^ 2 = ∑ v with Shared T v, (zz T v ^ 2 : ℤ) :=
      Finset.sum_congr rfl fun v hv => by rw [(type_of hT (Finset.mem_filter.1 hv).2).1]; push_cast; rfl
    rw [this]; linarith
  have p2 := path_two hx hT q.k2
  have p3 := path_three hx hT q.k3
  have h7 := mul_le_mul_of_nonneg_left h6 hk
  have h8 := mul_le_mul_of_nonneg_left p2 hl2
  have h9 := mul_le_mul_of_nonneg_left p3 hl3
  have ex : ∑ v with Shared T v, q.val (mult T v) (occ T 2 v) (occ T 3 v) =
      q.p * ∑ v with Shared T v, ((mult T v : ℤ) - 1) + q.e * numSh T +
      q.k * ∑ v with Shared T v, (((occ T 2 v : ℤ) + 2 * occ T 3 v) ^ 2 - 2 * occ T 3 v) +
      q.be * ∑ v with Shared T v, (occ T 2 v : ℤ) + q.ce * ∑ v with Shared T v, (occ T 3 v : ℤ) +
      q.l2 * ∑ v with Shared T v, ((occ T 2 v + occ T 3 v) * (occ T 2 v + occ T 3 v - 1) * (2 * q.k2 + 3 - (occ T 2 v + occ T 3 v)) : ℤ) +
      q.l3 * ∑ v with Shared T v, ((occ T 3 v * (occ T 3 v - 1) * (2 * q.k3 + 3 - occ T 3 v) : ℤ) + if 0 < occ T 3 v then 2 * (occ T 2 v : ℤ) else 0) := by
    have c : q.e * (numSh T : ℤ) = ∑ v with Shared T v, q.e := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
    rw [c]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold Mult.val
    simp only [Nat.cast_pos]
  rw [ex, h5, h4, h4']
  unfold Mult.total
  linarith

/-- A certificate bounds the prices of all shared rays. -/
lemma price_sum (hT : ∀ t ∈ T, G.IsNClique 3 t) {q : Mult} {L : ℕ}
    (hF : ∀ r < excess T + 3, ∀ b < r + 1, ∀ c < r + 1, 2 ≤ r → b + c ≤ r → (pT q.s L r b c : ℤ) ≤ q.val r b c) :
    ∑ v with Shared T v, (pT q.s L (mult T v) (occ T 2 v) (occ T 3 v) : ℤ) ≤
      ∑ v with Shared T v, q.val (mult T v) (occ T 2 v) (occ T 3 v) := Finset.sum_le_sum fun v hv => by
  have hv' := (Finset.mem_filter.1 hv).2
  have := (zz_eq hT hv').2
  have hr := Finset.single_le_sum (f := fun v => mult T v - 2) (fun _ _ => Nat.zero_le _) hv
  change mult T v - 2 ≤ excess T at hr
  exact hF _ (by omega) _ (by omega) _ (by omega) (shared_iff.1 hv') this

/-- **The sum of a certificate.** -/
theorem mult_sum (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hG : GraphUncolourable G T) (hA : Active G T)
    {q : Mult} (hq : q.Ok (excess T)) :
    2 * 10 ^ 7 + 4 * (sv q.s : ℤ) * (priv T).card ≤ 4 * sl q.s * numExtra G T +
      q.total (3 * T.card - (T.biUnion id).card) (numSh T) (bases T 2) (bases T 3) := by
  have hL := linear_of_embedding hx hT
  have h1 : (2 * 10 ^ 7 + 4 * sv q.s * (priv T).card : ℤ) ≤ 4 * sl q.s * numExtra G T +
      ∑ v with Shared T v, (pT q.s (excess T) (mult T v) (occ T 2 v) (occ T 3 v) : ℤ) := by
    exact_mod_cast budget' (pos_of hx) hT hL hG hA q.s
  obtain ⟨hk, hl2, hl3, hF⟩ := hq
  linarith [price_sum hT hF, val_sum hx hT hk hl2 hl3]

/-- **Certificates are sound**: below `L + B` only the cases in `skip` remain. -/
theorem covers_sound {n N B : ℕ} {skip : List (ℕ × ℕ × ℕ)} {l : List (List Mult)} (h : Covers n N B skip l)
    (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hG : GraphUncolourable G T) (hA : Active G T)
    (hn : (T.biUnion id).card = n) (hN : T.card = N) (hE : 1 ≤ excess T) (hlt : numExtra G T < excess T + B) :
    (excess T, bases T 2, bases T 3) ∈ skip := by
  have w := sum_mult hT
  have w' := sum_excess (T := T)
  have p := card_rays (T := T)
  rw [hn, hN] at w
  rw [hn] at p
  have h0 : 1 ≤ numSh T := by
    by_contra h0
    have : Finset.univ.filter (Shared T) = ∅ := Finset.card_eq_zero.1 (by unfold numSh at h0; omega)
    unfold excess at hE; rw [this] at hE; simp at hE
  obtain ⟨o1, o2⟩ := count_one hT
  have o3 : ∑ v with Shared T v, mult T v = ∑ v with Shared T v, (mult T v - 1) + numSh T := by
    unfold numSh
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have := shared_iff.1 (Finset.mem_filter.1 hv).2
    unfold mult; omega
  rw [hN] at o2
  obtain ⟨hl, hg⟩ := h
  obtain ⟨g1, g2⟩ := hg ⟨excess T - 1, by omega⟩
  have eL : ((⟨excess T - 1, by omega⟩ : Fin l.length) : ℕ) + 1 = excess T := by show excess T - 1 + 1 = _; omega
  rw [eL] at g1 g2
  rcases g2 (bases T 2) (by omega) (bases T 3) (by omega) with h | h | h | ⟨q, hq, hw⟩
  · omega
  · omega
  · exact h
  exfalso
  have c := mult_sum hx hT hG hA (g1 q hq)
  rw [hn, hN] at c
  unfold Mult.Wins at hw
  have e1 : (numSh T : ℤ) = 3 * N - n - excess T := by omega
  have e2 : ((priv T).card : ℤ) = n - (3 * N - n - excess T) := by omega
  rw [e1, e2] at c
  have e3 : (numExtra G T : ℤ) ≤ excess T + B - 1 := by omega
  have e4 : 4 * (sl q.s : ℤ) * numExtra G T ≤ 4 * sl q.s * (excess T + B - 1) := mul_le_mul_of_nonneg_left e3 (by positivity)
  linarith

end System

open Classical in
/-- No case left. -/
theorem bound_of' {n N B : ℕ} {l : List (List Mult)} (h : Covers n N B [] l) : Bound n N B := by
  intro V _ x G T hx hT hG hA hn hN hE
  by_contra hlt
  exact absurd (covers_sound h hx hT hG hA hn hN hE (not_le.1 hlt)) (by simp)

end HighMultiplicity
