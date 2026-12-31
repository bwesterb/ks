import TwoTerminals.Patterns
import TwoTerminals.Sources
import TwoTerminals.Four
import TwoTerminals.Data.Forced0
import TwoTerminals.Data.Forced1
import TwoTerminals.Data.Forced2
import TwoTerminals.Data.Forced3
import TwoTerminals.Data.Forced4
import TwoTerminals.Data.Forced5
import TwoTerminals.Data.Forced6
import TwoTerminals.Data.Forced7
import TwoTerminals.Data.Pat0
import TwoTerminals.Data.Pat1
import TwoTerminals.Data.Pat2
import TwoTerminals.Data.Pat3
import TwoTerminals.Data.Pat4
import TwoTerminals.Data.Pat5
import TwoTerminals.Data.Pat6
import TwoTerminals.Data.Pat7
import TwoTerminals.Data.Pat8
import TwoTerminals.Data.Pat9
import SevenApart.Main

/-!
# Two prescribed rays and five bases (027g), from the classification
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)
open SevenApart (nn nn_norm nn_orth nn_inner noSquare Uncolourable margin_five separate)

namespace TwoTerminals

/-! ### The forced lists -/

/-- The configuration `c` is the list of causes `L` for five bases. -/
def fitsF (L : ℕ) (c : Cfg) : Bool :=
  Nat.beq c.n 15 && (c.full.all fun t => (List.range 5).any fun b => Nat.beq t.1 (3 * b) && Nat.beq t.2.1 (3 * b + 1) && Nat.beq t.2.2 (3 * b + 2)) &&
    c.pair.isEmpty && (c.edge.all fun t => Nat.blt t.1 15 && Nat.blt t.2 15 && lnk L t.1 t.2) &&
    c.zero.all fun t => Nat.blt t.1 2 && Nat.blt t.2 15 && Nat.beq (dig L t.2) t.1

theorem fitsF_sat {L : ℕ} {c : Cfg} (h : fitsF L c = true) {z u : ℕ → E} (hO : OK 5 L z u) : Sat c z u := by
  have lt : ∀ {a b : ℕ}, Nat.blt a b = true → a < b := fun h => Eq.mp Nat.blt_eq h
  simp only [fitsF, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range, Nat.beq_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨hO.u0, hO.u1, fun j hj => hO.unit j (by omega), fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨b, hb, ⟨e1, e2⟩, e3⟩ := h2 t ht
    rw [e1, e2, e3]; exact hO.base b hb
  · rw [h3] at ht; simp at ht
  · obtain ⟨⟨l1, l2⟩, l3⟩ := h4 t ht
    exact hO.lnk (lt l1) (lt l2) l3
  · obtain ⟨⟨l1, l2⟩, l3⟩ := h5 t ht
    have := hO.pole t.2 (lt l2) (by rw [l3]; exact lt l1)
    rwa [l3] at this

def forced : List (Cfg × Cert) := forced0 ++ forced1 ++ forced2 ++ forced3 ++ forced4 ++ forced5 ++ forced6 ++ forced7

theorem forced_length : forced.length = 100 := by decide +kernel

/-- The certificate number `i` belongs to the class `20 + i`. -/
theorem forced_fit : allN (fun i => match forced[i]? with | some c => fitsF (cls (20 + i)) c.1 | none => false) 100 = true := by decide +kernel

theorem forced_ok : ∀ c ∈ forced, c.2.ok c.1 645000000 = true := by
  intro c hc
  simp only [forced, List.mem_append] at hc
  rcases hc with ((((((h | h) | h) | h) | h) | h) | h) | h
  exacts [List.all_eq_true.1 forced0_ok c h,
    List.all_eq_true.1 forced1_ok c h,
    List.all_eq_true.1 forced2_ok c h,
    List.all_eq_true.1 forced3_ok c h,
    List.all_eq_true.1 forced4_ok c h,
    List.all_eq_true.1 forced5_ok c h,
    List.all_eq_true.1 forced6_ok c h,
    List.all_eq_true.1 forced7_ok c h]

/-- The hundred classes with four forced rays: `x·y < 0.645`. -/
theorem forced_bound {c : ℕ} (h1 : 20 ≤ c) (h2 : c < 120) {z u : ℕ → E} (h : OK (mcls c) (cls c) z u) : ⟪u 0, u 1⟫_ℝ < 645 / 1000 := by
  have m5 : mcls c = 5 := by
    unfold mcls
    rw [Bool.eq_false_iff.2 (fun e => by have := Eq.mp Nat.beq_eq e; omega : Nat.beq c 0 ≠ true),
      Bool.eq_false_iff.2 (fun e => by have : c < 4 := Eq.mp Nat.blt_eq e; omega : Nat.blt c 4 ≠ true),
      Bool.eq_false_iff.2 (fun e => by have : c < 20 := Eq.mp Nat.blt_eq e; omega : Nat.blt c 20 ≠ true)]
    rfl
  rw [m5] at h
  have k := allN_sound forced_fit (c - 20) (by omega)
  rw [show 20 + (c - 20) = c by omega] at k
  split at k
  · rename_i d hd
    have := Cert.sound (fitsF_sat k h) (forced_ok d (List.mem_of_getElem? hd))
    exact this.trans_le (by norm_num)
  · exact absurd k (by simp)

theorem Bound.absurd {c : ℕ} {p : ℝ} (h : Bound c p) (h1 : p4 < p) (h2 : p < 1) : False := by
  have l := p4_low
  unfold Bound at h
  split_ifs at h with h3 h4
  · linarith
  · nlinarith
  · rcases h with h | ⟨t, t0, t1, ht⟩
    · linarith
    · have := HH_lt (by linarith) h1 h2 t0 t1
      linarith [p4_root.1 t t0 t1]

/-- **A base blocked after at most four forced selections**: `|x·y| < 0.645`. -/
theorem Blk.lt_645 {k : ℕ} {C : ℕ → ℕ → ℕ} {z : ℕ → ℕ → E} {u : ℕ → E} (h : Blk k C z u) (hk : k ≤ 4) (h1 : |⟪u 0, u 1⟫_ℝ| < 1) :
    |⟪u 0, u 1⟫_ℝ| < 645 / 1000 := by
  by_contra hcon
  rw [not_lt] at hcon
  have hp := p4_high
  have h0 : ⟪u 0, u 1⟫_ℝ ≠ 0 := fun h' => by rw [h', abs_zero] at hcon; norm_num at hcon
  rcases (by omega : k ≤ 3 ∨ k = 4) with h3 | rfl
  · rcases (h.bounds h0).2.2.2 h3 with h2 | ⟨t, t0, t1, ht⟩
    · linarith
    · have l := p4_low
      have := HH_lt (by linarith) (show p4 < |⟪u 0, u 1⟫_ℝ| by linarith) h1 t0 t1
      linarith [p4_root.1 t t0 t1]
  · obtain ⟨c, hc, z, u', hO, e, hp'⟩ := h.copy4.abs h0
    rcases Nat.lt_or_ge c 20 with h20 | h20
    · exact (bound_of h20 hO hp').absurd (by rw [e]; linarith) (by rw [e]; exact h1)
    · have := forced_bound h20 hc hO
      rw [e] at this; linarith

/-! ### The patterns with sources -/

def pats : List (Cfg × Cert) := pat0 ++ pat1 ++ pat2 ++ pat3 ++ pat4 ++ pat5 ++ pat6 ++ pat7 ++ pat8 ++ pat9

theorem pats_length : pats.length = 131 := by decide +kernel

theorem pats_ok : ∀ c ∈ pats, c.2.ok c.1 690000000 = true := by
  intro c hc
  simp only [pats, List.mem_append] at hc
  rcases hc with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  exacts [List.all_eq_true.1 pat0_ok c h,
    List.all_eq_true.1 pat1_ok c h,
    List.all_eq_true.1 pat2_ok c h,
    List.all_eq_true.1 pat3_ok c h,
    List.all_eq_true.1 pat4_ok c h,
    List.all_eq_true.1 pat5_ok c h,
    List.all_eq_true.1 pat6_ok c h,
    List.all_eq_true.1 pat7_ok c h,
    List.all_eq_true.1 pat8_ok c h,
    List.all_eq_true.1 pat9_ok c h]

/-- Every pattern with every choice of sources is excluded. -/
theorem sources_ok : allN (fun l => allN (fun S => srcOK pats (states.get l).1 (states.get l).2.1 (states.get l).2.2 (places.getD l []) S
    ((srcTab.getD l []).getD S (.clash 0 0))) (2 ^ (states.get l).1)) 24 = true := by decide +kernel

theorem exists_bits (s : ℕ → ℕ) (hs : ∀ k, s k < 2) (n : ℕ) : ∃ S < 2 ^ n, ∀ k < n, bit S k = s k := by
  induction n generalizing s with
  | zero => exact ⟨0, by norm_num, by omega⟩
  | succ n ih =>
    obtain ⟨S, h1, h2⟩ := ih (fun k => s (k + 1)) fun k => hs _
    have := hs 0
    refine ⟨s 0 + 2 * S, by rw [pow_succ]; omega, fun k hk => ?_⟩
    cases k with
    | zero => unfold bit; rw [pow_zero, Nat.div_one]; omega
    | succ k =>
      rw [← h2 k (by omega)]
      unfold bit
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      congr 2; omega

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {a b : V}

/-- **Five unmet bases with two available rays each**: an independent set of available rays meets them, or `|x·y| < 0.69`. -/
theorem open_bound (hC : Classification) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h5 : F.card = 5) {σ : ℕ → V} (hu : ∀ t ∈ F, ∀ q < 2, σ q ∉ t)
    (hA : ∀ t ∈ F, ∃ y ∈ t, ∃ z ∈ t, y ≠ z ∧ Avail x 0 σ y ∧ Avail x 0 σ z)
    (hno : ¬∃ c : Set V, c ⊆ {y | Avail x 0 σ y} ∧ (∀ a ∈ c, ∀ b ∈ c, ¬(orthGraph x).Adj a b) ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c) :
    |⟪nn (x (σ 0)), nn (x (σ 1))⟫_ℝ| < 69 / 100 := by
  classical
  obtain ⟨P, t, H, hn, t1, t2, t3, t4⟩ := exists_places (noSquare hx) F hF h5 {y | Avail x 0 σ y} hA
  generalize {t ∈ F | ∃ a ∈ t, a ∉ {y | Avail x 0 σ y}}.card = np at H hn
  have nz : ∀ v : V, ‖x v‖⁻¹ ≠ 0 := fun v => inv_ne_zero (norm_ne_zero_iff.2 (hx.ne_zero v))
  rcases hC V _ _ np P hn H with ⟨c, h1, h2, h3⟩ | ⟨l, hl, e, f, R, H', hf⟩
  · refine absurd ⟨c, h1, h2, fun s hs => ?_⟩ hno
    obtain ⟨i, hi, rfl⟩ := t2 s hs
    obtain ⟨p, hp, e, hc⟩ := h3 i hi
    exact ⟨P p, (t4 i hi _).2 ⟨p, hp, e, rfl⟩, hc⟩
  have tab := allN_sound sources_ok l hl
  rw [e] at H' tab
  -- the sources
  have src : ∀ k, ∃ s < 2, k < np → ⟪x (σ s), x (P (f (3 * k + 2)))⟫_ℝ = 0 := fun k => by
    by_cases hk : k < np
    · have := (H'.av (3 * k + 2) (by omega)).1 (isUn_iff.2 ⟨by omega, by omega⟩)
      simp only [Set.mem_ofPred_eq, Avail] at this
      push Not at this
      obtain ⟨q, hq, h0⟩ := this
      exact ⟨q, hq, fun _ => h0⟩
    · exact ⟨0, by norm_num, fun h => absurd h hk⟩
  choose s s2 hs using src
  obtain ⟨S, hS, hb⟩ := exists_bits s s2 np
  -- the prescribed rays with positive product
  obtain ⟨ε, ε2, hε⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ ε * ⟪nn (x (σ 0)), nn (x (σ 1))⟫_ℝ = |⟪nn (x (σ 0)), nn (x (σ 1))⟫_ℝ| := by
    rcases abs_cases ⟪nn (x (σ 0)), nn (x (σ 1))⟫_ℝ with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨1, by norm_num, by rw [h, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [h]; ring⟩
  have ε0 : ε ≠ 0 := fun h => by rw [h] at ε2; norm_num at ε2
  let u : ℕ → E := fun q => if q = 1 then ε • nn (x (σ 1)) else nn (x (σ q))
  have uz : ∀ q w, ⟪u q, nn (x w)⟫_ℝ = 0 ↔ ⟪x (σ q), x w⟫_ℝ = 0 := fun q w => by
    simp only [u]
    split_ifs with h
    · rw [h, real_inner_smul_left, nn_inner, mul_eq_zero, mul_eq_zero, mul_eq_zero]
      exact ⟨fun h => ((h.resolve_left ε0).resolve_left (nz _)).resolve_left (nz _), fun h => Or.inr (Or.inr (Or.inr h))⟩
    · rw [nn_inner, mul_eq_zero, mul_eq_zero]
      exact ⟨fun h => (h.resolve_left (nz _)).resolve_left (nz _), fun h => Or.inr (Or.inr h)⟩
  have e01 : ⟪u 0, u 1⟫_ℝ = |⟪nn (x (σ 0)), nn (x (σ 1))⟫_ℝ| := by
    simp only [u, zero_ne_one, ite_false, ite_true]; rw [real_inner_smul_right, hε]
  have u0 : ‖u 0‖ = 1 := by simp only [u, zero_ne_one, ite_false]; exact nn_norm (hx.ne_zero _)
  have u1 : ‖u 1‖ = 1 := by
    simp only [u, ite_true]
    rw [norm_smul, nn_norm (hx.ne_zero _), mul_one, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, ε2, Real.sqrt_one]
  have notin : ∀ p < 15, ∀ q < 2, σ q ≠ P (f p) := fun p hp q hq h => by
    have := R.lt p hp
    exact hu _ (t1 (f p / 3) (by omega)) q hq ((t4 _ (by omega) _).2 ⟨_, this, rfl, h.symm⟩)
  have := srcOK_sound H' hf hx hn pats_ok (allN_sound tab S hS) u0 u1 (fun k hk => (uz _ _).2 (by rw [hb k hk]; exact hs k hk))
    (fun q hq hall => ?_) fun q hq i hi j hj hij p hp p' hp' e1 e2 m1 m2 hpp h1 h2 => ?_
  · rw [e01] at this; exact this.trans_le (by norm_num)
  · -- all bases of pairs have the same source: the margin of five bases
    obtain ⟨c, c1, c2, c3⟩ := margin_five V x (x (σ q)) F hx (hx.ne_zero _) hF h5.le
    refine hno ⟨{w | w ∈ c ∧ ∃ t ∈ F, w ∈ t}, ?_, fun v hv w hw h => c1 v hv.1 w hw.1 h.1 h.2, fun T hT => ?_⟩
    · rintro w ⟨hw, T, hT, hwT⟩
      obtain ⟨i, hi, rfl⟩ := t2 T hT
      obtain ⟨p, hp, -, rfl⟩ := (t4 i hi _).1 hwT
      obtain ⟨p, hp', rfl⟩ := R.surj hp
      by_contra hn'
      have k := isUn_iff.1 ((H'.av p hp').2 hn')
      have := (uz _ _).1 (hall (p / 3) k.1)
      rw [show 3 * (p / 3) + 2 = p by omega] at this
      have h' := c3 _ hw
      unfold cosSq at h'
      rw [this] at h'
      norm_num at h'
    · obtain ⟨w, hw, hc⟩ := c2 T hT
      exact ⟨w, hw, hc, T, hT, hw⟩
  · -- two pairs with a common ray and the same source
    beta_reduce at hpp
    have q1 := (uz _ _).1 h1
    have q2 := (uz _ _).1 h2
    have ne1 : P (f (3 * i + 2)) ≠ P (f (3 * j + 2)) := fun h =>
      H'.share p hp (3 * i + 2) (by omega) p' hp' (3 * j + 2) (by omega) (by omega) (by omega) (by omega) (by omega) hpp h
    have a1 := H'.tri (3 * i + 2) (by omega) p hp (by omega) (by omega)
    have a2 := H'.tri p' hp' (3 * j + 2) (by omega) (by omega) (by omega)
    beta_reduce at a1 a2
    rw [← hpp] at a2
    exact noSquare hx (σ q) (P (f (3 * i + 2))) (P (f p)) (P (f (3 * j + 2))) (notin p hp q hq) ne1 ⟨notin _ (by omega) q hq, q1⟩ a1 a2
      ⟨(notin _ (by omega) q hq).symm, by rw [real_inner_comm]; exact q2⟩

/-! ### The theorems -/

/-- What failure over at most five bases with `|cos| ≥ 0.645` implies: exactly five bases, none contains `a` or `b`, each has two rays that are
at a right angle neither to `a` nor to `b`. -/
theorem open_of (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h5 : F.card ≤ 5) (hab : a ≠ b) (h : 645 / 1000 ≤ absCos (x a) (x b))
    (hE : ¬Extends x a b F) : ∃ (σ : ℕ → V) (t : ℕ → Finset V), σ 0 = a ∧ σ 1 = b ∧ Chain x F 0 σ t ∧ F.card = 5 ∧ (∀ t ∈ F, ∀ q < 2, σ q ∉ t) ∧
      ∀ t ∈ F, ∃ y ∈ t, ∃ z ∈ t, y ≠ z ∧ Avail x 0 σ y ∧ Avail x 0 σ z := by
  classical
  obtain ⟨k, σ, t, h0, h1, h', ⟨h2, C, z, hB⟩ | ⟨h6, h7⟩⟩ := outcome hx hF (inner_ne_of_pos (by linarith)) hE
  · have l1 := absCos_lt_one hx hab
    rw [absCos_eq] at h l1
    have := hB.lt_645 (by omega) (by rw [h0, h1]; exact l1)
    beta_reduce at this
    rw [h0, h1] at this
    linarith
  · have hc := h'.card
    obtain rfl : k = 0 := by omega
    have e : unmetB F 0 σ = F := Finset.eq_of_subset_of_card_le (fun T hT => (mem_unmet.1 hT).1) (by omega)
    rw [e] at h7
    exact ⟨σ, t, h0, h1, h', by omega, fun T hT => by rw [← e] at hT; exact (mem_unmet.1 hT).2, h7⟩

theorem five_bases_of (hC : Classification) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h5 : F.card ≤ 5) (hab : a ≠ b)
    (h : 69 / 100 ≤ absCos (x a) (x b)) : Extends x a b F := by
  classical
  by_contra hE
  obtain ⟨σ, t, rfl, rfl, h', h5', hu, hA⟩ := open_of hx hF h5 hab (by linarith) hE
  have := open_bound hC hx hF h5' hu hA fun ⟨c, c1, c2, c3⟩ => hE (finish h' (fun a ha => c1 ha) (fun a ha b hb hab h0 => c2 a ha b hb ⟨hab, h0⟩)
    fun T hT => c3 T (mem_unmet.1 hT).1)
  rw [absCos_eq] at h
  linarith

/-- **`|cos| ≥ 0.645` and a base without `a`, `b` that has at most one ray at a right angle neither to `a` nor to `b`**: the choice extends over
at most five bases.  (No classification is needed.) -/
theorem forced_start (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h5 : F.card ≤ 5) (hab : a ≠ b) (h : 645 / 1000 ≤ absCos (x a) (x b))
    {T : Finset V} (hT : T ∈ F) (h1 : ∀ y ∈ T, ∀ z ∈ T, ⟪x a, x y⟫_ℝ ≠ 0 → ⟪x b, x y⟫_ℝ ≠ 0 → ⟪x a, x z⟫_ℝ ≠ 0 → ⟪x b, x z⟫_ℝ ≠ 0 → y = z) :
    Extends x a b F := by
  by_contra hE
  obtain ⟨σ, t, rfl, rfl, -, -, -, hA⟩ := open_of hx hF h5 hab h hE
  obtain ⟨y, hy, z, hz, hyz, ay, az⟩ := hA T hT
  exact hyz (h1 y hy z hz (ay 0 (by norm_num)) (ay 1 (by norm_num)) (az 0 (by norm_num)) (az 1 (by norm_num)))

/-- **From 0.645 on every obstruction over at most five bases is one of the 24 patterns**, `A` being the rays at a right angle neither to
`a` nor to `b`. -/
theorem pattern_start_of (hC : Classification) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h5 : F.card ≤ 5) (hab : a ≠ b)
    (h : 645 / 1000 ≤ absCos (x a) (x b)) (hE : ¬Extends x a b F) :
    ∃ t : ℕ → Finset V, (∀ s, s ∈ F ↔ ∃ i < 5, t i = s) ∧ (∀ i < 5, ∀ j < 5, t i = t j → i = j) ∧
      ∃ p ∈ patterns, Occurs (orthGraph x) {y | ⟪x a, x y⟫_ℝ ≠ 0 ∧ ⟪x b, x y⟫_ℝ ≠ 0} t p := by
  classical
  obtain ⟨σ, t, rfl, rfl, h', -, -, hA⟩ := open_of hx hF h5 hab h hE
  have e : {y | ⟪x (σ 0), x y⟫_ℝ ≠ 0 ∧ ⟪x (σ 1), x y⟫_ℝ ≠ 0} = {y | Avail x 0 σ y} := by
    ext y
    exact ⟨fun h q hq => by rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl; exacts [h.1, h.2], fun h => ⟨h 0 (by norm_num), h 1 (by norm_num)⟩⟩
  rw [e]
  exact pattern_of hC (noSquare hx) F hF h5 hA fun ⟨c, c1, c2, c3⟩ => hE (finish h' (fun a ha => c1 ha)
    (fun a ha b hb hab h0 => c2 a ha b hb ⟨hab, h0⟩) fun T hT => c3 T (mem_unmet.1 hT).1)

open Classical in
/-- **Uncolourable lists**: two rays missed together by at most five bases have `|cos| < 0.69`. -/
theorem uncolourable_five_of (hC : Classification) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hU : Uncolourable x F) (hab : a ≠ b)
    (h : {t ∈ F | a ∉ t ∧ b ∉ t}.card ≤ 5) : absCos (x a) (x b) < 69 / 100 := by
  by_contra hcon
  obtain ⟨c, c1, ca, cb, c2⟩ := five_bases_of hC hx (fun t ht => hF t (Finset.mem_filter.1 ht).1) h hab (not_lt.1 hcon)
  obtain ⟨t, ht, h'⟩ := hU c c1
  by_cases h1 : a ∈ t
  · exact h' a h1 ca
  by_cases h2 : b ∈ t
  · exact h' b h2 cb
  obtain ⟨y, y1, y2⟩ := c2 t (Finset.mem_filter.2 ⟨ht, h1, h2⟩)
  exact h' y y1 y2

end TwoTerminals
