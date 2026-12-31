import AngleTables.Checker
import WeightedWinners.Grid

/-!
# The checker is right
-/

namespace AngleTables

set_option exponentiation.threshold 1000

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 4000
attribute [local irreducible] pk hi31

/-! ### Tables -/

namespace Tame
variable {T : ℤ → ℕ} {B : ℕ} (h : Tame T B)
include h

theorem lanes (hB : B ≤ BB) (N : ℕ) : ∀ i < N, (fun i : ℕ => T i) i < BB := fun i _ => (h.lt i).trans_le hB

theorem low (hB : B ≤ BB) : pk2 T % BB ^ 768 = pk 768 fun i => T i := pk_mod (N := 768) (h.lanes hB 768)

/-- Moving a table. -/
theorem rot_eq (hB : B ≤ BB) {a : ℕ} (ha : a ≤ 768) : rot (BB ^ 768) (pk2 T) a = pk 768 fun j => T (j - a) := by
  unfold rot pk2
  rw [show (1536 : ℕ) = (768 - a) + (768 + a) by omega, pk_shift (h.lanes hB _), pk_mod fun i _ => (h.lt _).trans_le hB]
  refine pk_congr fun i _ => ?_
  rw [← h.per (i - a)]; congr 1; push_cast [Nat.cast_sub ha]; ring

theorem lane_eq (hB : B ≤ BB) {a : ℕ} (ha : a < 1536) : lane (pk2 T) a = T a := lane_pk (h.lanes hB 1536) ha

theorem per_nat (a : ℕ) : T ((a % 768 : ℕ) : ℤ) = T a := by
  have key : ∀ q r : ℕ, T ((r + q * 768 : ℕ) : ℤ) = T r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih => rw [← ih, ← h.per ((r + q * 768 : ℕ) : ℤ)]; congr 1; push_cast; ring
  conv_rhs => rw [← Nat.mod_add_div a 768, mul_comm 768]
  exact (key _ _).symm

end Tame

/-! ### Making a price -/

section Price
variable {D : Dat} {S : Sem} (h : DatOK D S)
include h

/-- The sum for a blocker at `a` that is left above the heights `M + v`. -/
def Sfun (T : ℤ → ℕ) (MV : ℕ → ℕ) (a : ℤ) : ℕ := ∑ j ∈ range 768, (T (j - a) - MV j)

omit h in
theorem Sfun_per {T : ℤ → ℕ} {B : ℕ} (hT : Tame T B) (MV : ℕ → ℕ) (a : ℕ) : Sfun T MV ((a + 768 : ℕ) : ℤ) = Sfun T MV a := by
  unfold Sfun
  refine sum_congr rfl fun j _ => ?_
  rw [← hT.per (j - ((a + 768 : ℕ) : ℤ))]; congr 2; push_cast; ring

omit h in
theorem one_sum {T : ℤ → ℕ} (hT : Tame T 8388608) {MV : ℕ → ℕ} (hMV : ∀ j < 768, MV j < 2147483648)
    (hMV' : ∀ j < 768, 4194304 ≤ MV j) {a : ℕ} (ha : a ≤ 768) :
    psub (hi31 768) (rot (BB ^ 768) (pk2 T) a) (pk 768 MV) % 4294967295 = Sfun T MV a := by
  rw [hT.rot_eq (by norm_num [BB]) ha, psub_eq (fun i _ => (hT.lt _).trans (by norm_num)) hMV, pk_sum]
  · rfl
  · refine lt_of_le_of_lt (b := (range 768).card • 4194304) (sum_le_card_nsmul _ _ 4194304 fun j hj => ?_) ?_
    · have h1 := hMV' j (mem_range.1 hj)
      have h2 := hT.lt ((j : ℤ) - a)
      show T ((j : ℤ) - a) - MV j ≤ _
      omega
    · simp [BB]

omit h in
theorem sfold_zero {H R TT MV mask acc : ℕ} {K : ℕ → Bool} : sfold H R TT MV mask 0 acc K = K acc := rfl

omit h in
theorem sfold_succ {H R TT MV mask a acc : ℕ} {K : ℕ → Bool} (hR : ∀ x, Nat.land x (Nat.sub R 1) = x % R) : sfold H R TT MV mask (a + 1) acc K =
    cond (Nat.beq (mask >>> (a / 8) % 2) 0) (sfold H R TT MV mask a (1799999999 + acc * 4294967296) K)
      (sfold H R TT MV mask a (psub H (rot R TT a) MV % 4294967295 + acc * 4294967296) K) := by
  show cond _ (force _ _) (force _ _) = _
  rw [force_eq, force_eq, hR]; rfl

omit h in
theorem sfold_skip {H R TT MV mask a acc : ℕ} {K : ℕ → Bool} (hR : ∀ x, Nat.land x (Nat.sub R 1) = x % R) (h0 : Nat.beq (mask >>> (a / 8) % 2) 0 = true) :
    sfold H R TT MV mask (a + 1) acc K = sfold H R TT MV mask a (1799999999 + acc * 4294967296) K := by
  rw [sfold_succ hR, h0]; rfl

omit h in
theorem sfold_step {H R TT MV mask a acc : ℕ} {K : ℕ → Bool} (hR : ∀ x, Nat.land x (Nat.sub R 1) = x % R) (h0 : ¬Nat.beq (mask >>> (a / 8) % 2) 0 = true) :
    sfold H R TT MV mask (a + 1) acc K =
      sfold H R TT MV mask a (psub H (rot R TT a) MV % 4294967295 + acc * 4294967296) K := by
  rw [sfold_succ hR, Bool.eq_false_iff.2 h0]; rfl

omit h in
theorem sfold_gen {H R TT MV mask m : ℕ} (hR : ∀ x, Nat.land x (Nat.sub R 1) = x % R) (s : ℕ → ℕ) (hs : ∀ a < m, psub H (rot R TT a) MV % 4294967295 = s a)
    (hm : ∀ a < m, s a < 1800000000) :
    ∀ (a N acc : ℕ) (g : ℕ → ℕ) (K : ℕ → Bool), a ≤ m → acc = pk N (fun i => g (a + i)) → sfold H R TT MV mask a acc K = true →
      ∃ g' : ℕ → ℕ, K (pk (a + N) g') = true ∧ (∀ i < a, s i ≤ g' i ∧ g' i < 1800000000) ∧ ∀ i, a ≤ i → g' i = g i := by
  intro a
  induction a with
  | zero =>
    intro N acc g K _ hacc hk
    rw [sfold_zero, hacc] at hk
    simp only [zero_add] at hk ⊢
    exact ⟨g, hk, fun i hi => by omega, fun _ _ => rfl⟩
  | succ a ih =>
    intro N acc g K ha hacc hk
    have go : ∀ x, s a ≤ x → x < 1800000000 → sfold H R TT MV mask a (x + acc * 4294967296) K = true →
        ∃ g' : ℕ → ℕ, K (pk (a + 1 + N) g') = true ∧ (∀ i < a + 1, s i ≤ g' i ∧ g' i < 1800000000) ∧ ∀ i, a + 1 ≤ i → g' i = g i := by
      intro x x1 x2 hx
      obtain ⟨g', k1, k2, k3⟩ := ih (N + 1) _ (Function.update g a x) K (by omega) (by
        have e2 : (pk N fun i => g (a + 1 + i)) = pk N fun i => Function.update g a x (a + (i + 1)) := pk_congr fun i _ => by
          rw [Function.update_of_ne (by omega)]; congr 1; ring
        rw [pk_succ, hacc, add_zero, mul_comm, e2, Function.update_self]; rfl) hx
      refine ⟨g', by rwa [show a + 1 + N = a + (N + 1) by ring], fun i hi => ?_, fun i hi => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · exact k2 i h
        · rw [k3 i le_rfl, Function.update_self]; exact ⟨x1, x2⟩
      · rw [k3 i (by omega), Function.update_of_ne (by omega)]
    by_cases h0 : Nat.beq (mask >>> (a / 8) % 2) 0 = true
    · rw [sfold_skip hR h0] at hk
      exact go _ (by have := hm a (by omega); omega) (by norm_num) hk
    · rw [sfold_step hR h0, hs a (by omega)] at hk
      exact go _ le_rfl (hm a (by omega)) hk

omit h in
/-- The sums are small, whatever the price. -/
theorem Sfun_lt {T : ℤ → ℕ} (hT : Tame T 8388608) (hs : ∑ j ∈ range 768, (T j - 4194304) < 1800000000) {MV : ℕ → ℕ}
    (hMV' : ∀ j < 768, 4194304 ≤ MV j) (a : ℤ) : Sfun T MV a < 1800000000 := by
  refine lt_of_le_of_lt ?_ hs
  have := WeightedWinners.sum_shift (n := 768) (f := fun j : ℤ => T j - 4194304) (fun j => by rw [show j + ((768 : ℕ) : ℤ) = j + 768 by norm_num, hT.per]) (-a)
  rw [← this]
  refine sum_le_sum fun j hj => ?_
  have := hMV' j (mem_range.1 hj)
  rw [show (j : ℤ) + -a = j - a by ring]
  omega

omit h in
theorem land_two (m x : ℕ) : Nat.land x (Nat.sub (2 ^ m) 1) = x % 2 ^ m := Nat.and_two_pow_sub_one_eq_mod x m

omit h in
theorem land_R (x : ℕ) : Nat.land x (Nat.sub (BB ^ 768) 1) = x % BB ^ 768 := by
  have : BB ^ 768 = 2 ^ (32 * 768) := by rw [pow_mul]; norm_num [BB]
  rw [this]; exact land_two _ x

omit h in
theorem sfold_sound {T : ℤ → ℕ} (hT : Tame T 8388608) (hs : ∑ j ∈ range 768, (T j - 4194304) < 1800000000)
    {MV : ℕ → ℕ} {mask : ℕ} (hMV : ∀ j < 768, MV j < 2147483648)
    (hMV' : ∀ j < 768, 4194304 ≤ MV j) {K : ℕ → Bool}
    (hk : sfold (hi31 768) (BB ^ 768) (pk2 T) (pk 768 MV) mask 768 0 K = true) :
    ∃ g : ℕ → ℕ, K (pk 768 g) = true ∧ ∀ i : ℕ, i < 768 → Sfun T MV i ≤ g i ∧ g i < 1800000000 := by
  obtain ⟨g, h1, h2, -⟩ := sfold_gen (m := 768) land_R (fun i : ℕ => Sfun T MV i) (fun a ha => one_sum hT hMV hMV' ha.le)
    (fun a _ => Sfun_lt hT hs hMV' a) 768 0 0 (fun _ => 0) K le_rfl (by rw [pk]) hk
  exact ⟨g, h1, h2⟩

theorem gTab_eq {c d : ℕ} (hc : c < D.cls.length) (hd : d ≤ 768) (br : Bool) :
    gTab D (pk2 (S.F c)) (S.mu c) d br = pk 768 fun a => S.G D c d br a := by
  have b1 : (65536 : ℕ) ≤ BB := by norm_num [BB]
  unfold gTab Sem.G
  rw [h.JT, h.R, (h.tF c hc).low b1, h.tJ.low b1, (h.tF c hc).rot_eq b1 hd, h.tJ.rot_eq b1 hd]
  split_ifs
  · rw [pk_add, pk_mul, pk_add]
  · rw [pk_add, pk_mul, pk_add]
  · rw [pk_mul, pk_add]

theorem G_lt {c d : ℕ} (hc : c < D.cls.length) (br : Bool) (a : ℤ) : S.G D c d br a < 400000 := by
  have m := h.mu c hc
  have f1 := (h.tF c hc).lt a
  have f2 := (h.tF c hc).lt (a - d)
  have j1 := h.tJ.lt a
  have j2 := h.tJ.lt (a - d)
  unfold Sem.G
  have k1 : S.mu c * (S.J a + S.J (a - d)) ≤ 2 * (S.J a + S.J (a - d)) := Nat.mul_le_mul_right _ m
  have k2 : S.mu c * S.J a ≤ 2 * S.J a := Nat.mul_le_mul_right _ m
  split_ifs <;> omega

theorem G_per {c d : ℕ} (hc : c < D.cls.length) (br : Bool) (a : ℕ) :
    S.G D c d br ((a + 768 : ℕ) : ℤ) = S.G D c d br a := by
  have e1 : ((a + 768 : ℕ) : ℤ) = a + 768 := by push_cast; ring
  have e2 : ((a : ℤ) + 768 - d) = a - d + 768 := by ring
  unfold Sem.G
  rw [e1, e2, (h.tF c hc).per, (h.tF c hc).per, h.tJ.per, h.tJ.per]

/-- What the entry of a class holds. -/
def ClsOK (D : Dat) (S : Sem) (d : ℕ) (MV : ℕ → ℕ) (c : ℕ) (w : List ℕ × List ℕ) : Prop :=
  (w.1.length = 9 ∧ Lev 1536 (fun a => Sfun (S.T c) MV a + 768 * S.G D c d false a) w.1) ∧
  (w.2.length = 9 ∧ Lev 1536 (fun a => Sfun (S.T c) MV a + 768 * S.G D c d true a) w.2)

theorem levels_of {c d : ℕ} (hc : c < D.cls.length) (hd : d ≤ 768) {MV : ℕ → ℕ} (br : Bool) {g : ℕ → ℕ}
    (hS : ∀ i : ℕ, i < 768 → Sfun (S.T c) MV i ≤ g i ∧ g i < 1800000000) {K : List ℕ → Bool}
    (hk : allLevels D.H2 8 ((pk 768 g + 768 * gTab D (pk2 (S.F c)) (S.mu c) d br) * (D.R + 1)) K = true) :
    ∃ l : List ℕ, K l = true ∧ l.length = 9 ∧ Lev 1536 (fun a => Sfun (S.T c) MV a + 768 * S.G D c d br a) l := by
  let f : ℕ → ℕ := fun a => g (a % 768) + 768 * S.G D c d br a
  have per : ∀ a, f (768 + a) = f a := fun a => by
    show g ((768 + a) % 768) + 768 * S.G D c d br ((768 + a : ℕ) : ℤ) = _
    rw [add_comm 768 a, G_per h hc, Nat.add_mod_right]
  have small : ∀ i, f i < 2147483648 := fun i => by
    have := (hS (i % 768) (Nat.mod_lt _ (by norm_num))).2
    have := G_lt h (d := d) hc br i
    show _ + _ < _
    omega
  have e : (pk 768 g + 768 * gTab D (pk2 (S.F c)) (S.mu c) d br) * (D.R + 1) = pk 1536 f := by
    rw [gTab_eq h hc hd, pk_mul, pk_add, h.R, show (1536 : ℕ) = 768 + 768 by norm_num, pk_append]
    have : (pk 768 fun i => f (768 + i)) = pk 768 f := pk_congr fun i _ => per i
    have e2 : pk 768 f = pk 768 fun i => g i + 768 * S.G D c d br i := pk_congr fun i hi => by
      show g (i % 768) + _ = _
      rw [Nat.mod_eq_of_lt hi]
    rw [this, e2, mul_add, mul_one, mul_comm (pk 768 _), add_comm]
  rw [e, h.H2] at hk
  obtain ⟨l, k1, k2, k3⟩ := allLevels_sound (by norm_num) (fun i _ => small i) hk
  have low : ∀ a : ℕ, Sfun (S.T c) MV a + 768 * S.G D c d br a ≤ f a := fun a => by
    refine Nat.add_le_add_right ?_ _
    have e3 : Sfun (S.T c) MV a = Sfun (S.T c) MV ((a % 768 : ℕ) : ℤ) := by
      conv_lhs => rw [← Nat.mod_add_div a 768]
      induction a / 768 with
      | zero => simp
      | succ k ih => rw [show a % 768 + 768 * (k + 1) = a % 768 + 768 * k + 768 by ring, Sfun_per (h.tT c hc), ih]
    rw [e3]
    exact (hS _ (Nat.mod_lt _ (by norm_num))).1
  exact ⟨l, k1, k2, fun e he a ha i hi => (low _).trans (k3.1 e he a ha i hi), fun a ha => (low _).trans (k3.2 a ha)⟩

theorem clsLoop_sound {mask d : ℕ} (hd : d ≤ 768) {MV : ℕ → ℕ} (hMV : ∀ j < 768, MV j < 2147483648)
    (hMV' : ∀ j < 768, 4194304 ≤ MV j) :
    ∀ (r : List (ℕ × ℕ × ℕ)) (c0 : ℕ) (K : List (List ℕ × List ℕ) → Bool), D.cls.drop c0 = r →
      clsLoop D mask d (pk 768 MV) r K = true → ∃ W : List (List ℕ × List ℕ), K W = true ∧
        ∀ i < r.length, ClsOK D S d MV (c0 + i) (W.getD i ([], []))
  | [], _, K, _, hk => ⟨[], hk, fun i hi => by simp at hi⟩
  | (TT, FF, mul) :: r, c0, K, hr, hk => by
      have hc : c0 < D.cls.length := by
        by_contra hn
        rw [List.drop_eq_nil_of_le (not_lt.1 hn)] at hr; simp at hr
      have he := h.cls c0 hc
      have h1 : D.cls.getD c0 (0, 0, 0) = (TT, FF, mul) := by
        have := congrArg (fun l => l.getD 0 (0, 0, 0)) hr
        simpa [List.getD_eq_getElem?_getD] using this
      have h2 : D.cls.drop (c0 + 1) = r := by
        rw [← List.drop_drop, hr]; rfl
      rw [h1, Prod.mk.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rw [clsLoop, force_eq, force_eq, h.H1, h.R] at hk
      obtain ⟨g, k1, k2⟩ := sfold_sound (h.tT c0 hc) (h.sT c0 hc) hMV hMV' hk
      rw [← h.R] at k1
      obtain ⟨l0, k3, k4, k5⟩ := levels_of h hc hd false k2 k1
      have wrap : ∀ l1 : List ℕ, l1.length = 9 → Lev 1536 (fun a => Sfun (S.T c0) MV a + 768 * S.G D c0 d true a) l1 →
          clsLoop D mask d (pk 768 MV) r (fun W => K ((l0, l1) :: W)) = true → ∃ W : List (List ℕ × List ℕ), K W = true ∧
            ∀ i < ((pk2 (S.T c0), pk2 (S.F c0), S.mu c0) :: r).length, ClsOK D S d MV (c0 + i) (W.getD i ([], [])) := by
        intro l1 a1 a2 a3
        obtain ⟨W, w1, w2⟩ := clsLoop_sound hd hMV hMV' r (c0 + 1) _ h2 a3
        refine ⟨_, w1, fun i hi => ?_⟩
        cases i with
        | zero => exact ⟨⟨k4, k5⟩, a1, a2⟩
        | succ i =>
          have := w2 i (by simpa using hi)
          rw [show c0 + 1 + i = c0 + (i + 1) by ring] at this
          simpa using this
      by_cases hcen : D.cen = true
      · rw [ite_eq_left hcen] at k3
        obtain ⟨l1, m1, m2, m3⟩ := levels_of h hc hd true k2 k3
        exact wrap l1 m2 m3 m1
      · rw [ite_eq_right hcen] at k3
        refine wrap l0 k4 ?_ k3
        have : ∀ a, S.G D c0 d true a = S.G D c0 d false a := fun a => by unfold Sem.G; simp [hcen]
        simpa only [this] using k5

/-- A valid price for the second base `d`. -/
def DEOK (D : Dat) (S : Sem) (d : ℕ) (x : DE) : Prop :=
  ∃ v : ℕ → ℕ, ∑ j ∈ range 768, v j + (if D.z then Sfun S.T0 (fun j => S.M D d j + v j) 0 else 0) + S.cst D d ≤ x.1 ∧
    ∀ c < D.cls.length, ClsOK D S d (fun j => S.M D d j + v j) c (x.2.getD c ([], []))

theorem mTab_eq {d : ℕ} (hd : d ≤ 768) : mTab D d = pk 768 (S.M D d) := by
  have b1 : (8388608 : ℕ) ≤ BB := by norm_num [BB]
  unfold mTab Sem.M
  rw [h.LT, h.R, h.H1, h.tL.low b1, h.tL.rot_eq b1 hd]
  split_ifs with hc
  · rw [pmin_eq (fun i _ => (h.tL.lt _).trans (by norm_num)) (fun i _ => (h.tL.lt _).trans (by norm_num))]
  · exact pk_congr fun i _ => rfl

omit h in
theorem foldv_sound {H : ℕ} : ∀ (l : List ℕ) (a b : ℕ) (K : ℕ → ℕ → Bool), foldv H l a b K = true → ∃ p q, K p q = true
  | [], a, b, _, h => ⟨a, b, h⟩
  | x :: l, a, b, K, h => by
      rw [foldv, force_eq, force_eq, force_eq, force_eq] at h
      exact foldv_sound l _ _ K h

theorem mkDE_sound {d : ℕ} (hd : d ≤ 768) {b : Box} {mode mask : ℕ} {K : DE → Bool} (hk : mkDE D b mode mask d K = true) :
    ∃ x, K x = true ∧ DEOK D S d x := by
  have b1 : (65536 : ℕ) ≤ BB := by norm_num [BB]
  rw [mkDE, force_eq] at hk
  obtain ⟨p, q, hk⟩ := foldv_sound _ _ _ _ hk
  rw [force_eq, force_eq, force_eq] at hk
  generalize (if Nat.beq mode 1 then (p + q) >>> 1 else q) = X at hk
  -- `v` is a vector with small lanes
  obtain ⟨v, hv, hv'⟩ : ∃ v : ℕ → ℕ, X &&& D.K22 = pk 768 v ∧ ∀ i < 768, v i ≤ 4194303 := by
    have hlt : X &&& D.K22 < BB ^ 768 := by
      refine lt_of_le_of_lt Nat.and_le_right ?_
      rw [h.K22]; exact pk_lt fun i _ => by norm_num [BB]
    have e := pk_lanes 768 _ hlt
    have e2 : X &&& D.K22 = pk 768 fun i => lane (X &&& D.K22) i &&& 4194303 := by
      have : (X &&& D.K22) &&& D.K22 = X &&& D.K22 := by rw [Nat.and_assoc, Nat.and_self]
      rw [← pk_land (fun i _ => lane_lt _ _) (fun i _ => by norm_num [BB]), ← e, ← h.K22, this]
    exact ⟨_, e2, fun i _ => Nat.and_le_right⟩
  have hM : ∀ j, S.M D d j < 8388608 := fun j => by
    unfold Sem.M; split_ifs
    · exact (min_le_left _ _).trans_lt (h.tL.lt _)
    · exact h.tL.lt _
  have hM' : ∀ j, 4194304 ≤ S.M D d j := fun j => by
    unfold Sem.M; split_ifs
    · exact le_min (h.Ll _) (h.Ll _)
    · exact h.Ll _
  have hMV' : ∀ j < 768, 4194304 ≤ S.M D d j + v j := fun j _ => (hM' j).trans (Nat.le_add_right _ _)
  have hMV : ∀ j < 768, S.M D d j + v j < 2147483648 := fun j hj => by have := hM j; have := hv' j hj; omega
  rw [hv, mTab_eq h hd, pk_add] at hk
  obtain ⟨W, w1, w2⟩ := clsLoop_sound h hd hMV hMV' D.cls 0 _ rfl hk
  refine ⟨_, w1, v, ?_, fun c hc => by simpa using w2 c hc⟩
  have s1 : pk 768 v % 4294967295 = ∑ j ∈ range 768, v j := pk_sum (by
    exact lt_of_le_of_lt (sum_le_card_nsmul _ _ 4194303 fun j hj => hv' j (mem_range.1 hj)) (by simp [BB]))
  have s2 : psub D.H1 (D.TZ % D.R) (pk 768 fun i => S.M D d i + v i) % 4294967295 =
      Sfun S.T0 (fun j => S.M D d j + v j) 0 := by
    have := one_sum h.tT0 hMV hMV' (a := 0) (by norm_num)
    rw [h.tT0.rot_eq (by norm_num [BB]) (by norm_num)] at this
    rw [h.H1, h.TZ, h.R, h.tT0.low (by norm_num [BB])]
    simpa using this
  have s3 : constN D d = S.cst D d := by
    unfold constN Sem.cst
    rw [h.JS, h.FT, h.JT, h.tJs.lane_eq b1 (by omega), h.tF0.lane_eq b1 (by omega), h.tJ.lane_eq b1 (by omega)]
  simp only
  rw [s1, s2, s3]

theorem mkAll_sound {b : Box} {mode mask : ℕ} : ∀ (ds : List ℕ) (K : List DE → Bool), (∀ d ∈ ds, d ≤ 768) →
    mkAll D b mode mask ds K = true → ∃ l, K l = true ∧ List.Forall₂ (DEOK D S) ds l
  | [], K, _, hk => ⟨[], hk, .nil⟩
  | d :: ds, K, hd, hk => by
      rw [mkAll] at hk
      obtain ⟨x, hx, ok⟩ := mkDE_sound h (hd d (by simp)) hk
      obtain ⟨l, h1, h2⟩ := mkAll_sound ds _ (fun d' h' => hd d' (by simp [h'])) hx
      exact ⟨_, h1, .cons ok h2⟩

end Price

/-! ### A leaf -/

/-- `e` lies in the box. -/
def InB : Box → (ℕ → ℤ) → Prop
  | [], _ => True
  | (_, lo, x) :: b, e => ((lo : ℤ) ≤ e 0 ∧ e 0 ≤ lo + 2 ^ x) ∧ InB b fun i => e (i + 1)

section Leaf
variable {D : Dat} {S : Sem} (h : DatOK D S)
include h

/-- Weak duality, and the maxima over the windows. -/
theorem sumW_sound {d : ℕ} {x : DE} {v : ℕ → ℕ}
    (hx : ∀ c < D.cls.length, ClsOK D S d (fun j => S.M D d j + v j) c (x.2.getD c ([], []))) :
    ∀ (b : Box) (bt : ℕ) (e : ℕ → ℤ), boxOK b = true → (∀ y ∈ b, y.1 < D.cls.length) → InB b e →
      ∑ j ∈ range 768, (S.mxl (b.map Prod.fst) e j - (S.M D d j + v j)) + 768 * Sem.Gsum D S (b.map Prod.fst) bt e d ≤
        sumW x b bt
  | [], bt, e, _, _, _ => by simp [Sem.mxl, Sem.Gsum, sumW]
  | (c, lo, w) :: b, bt, e, hb, hc, he => by
      rw [boxOK, List.all_cons, Bool.and_eq_true] at hb
      obtain ⟨h1, h2⟩ := hb
      simp only [Bool.and_eq_true, Nat.blt_eq] at h1
      obtain ⟨⟨e1, e2⟩, e3⟩ := he
      have ih := sumW_sound hx b (bt / 2) (fun i => e (i + 1)) h2 (fun y hy => hc y (by simp [hy])) e3
      obtain ⟨i, hi⟩ := Int.le.dest e1
      have hi2 : i ≤ 2 ^ w := by
        have : (i : ℤ) ≤ (2 : ℤ) ^ w := by linarith
        exact_mod_cast this
      have hcl := hx c (hc (c, lo, w) (by simp))
      have he0 : e 0 = ((lo + i : ℕ) : ℤ) := by rw [← hi]; push_cast; ring
      have one : Sfun (S.T c) (fun j => S.M D d j + v j) (e 0) + 768 * S.G D c d (!Nat.beq (bt % 2) 0) (e 0) ≤
          (if Nat.beq (bt % 2) 0 then lk (x.2.getD c ([], [])).1 w lo else lk (x.2.getD c ([], [])).2 w lo) := by
        rw [he0]
        cases hbt : Nat.beq (bt % 2) 0
        · exact hcl.2.2.1 w (by rw [hcl.2.1]; exact Nat.succ_lt_succ h1.1) lo (h1.2.trans (by norm_num)) i hi2
        · exact hcl.1.2.1 w (by rw [hcl.1.1]; exact Nat.succ_lt_succ h1.1) lo (h1.2.trans (by norm_num)) i hi2
      have two : ∑ j ∈ range 768, (S.mxl (((c, lo, w) :: b).map Prod.fst) e j - (S.M D d j + v j)) ≤
          Sfun (S.T c) (fun j => S.M D d j + v j) (e 0) +
            ∑ j ∈ range 768, (S.mxl (b.map Prod.fst) (fun i => e (i + 1)) j - (S.M D d j + v j)) := by
        rw [Sfun, ← sum_add_distrib]
        refine sum_le_sum fun j _ => ?_
        show max (S.T c (j - e 0)) (S.mxl (b.map Prod.fst) (fun i => e (i + 1)) j) - _ ≤ _
        omega
      rw [List.map_cons, Sem.Gsum, sumW]
      rw [List.map_cons] at two
      rw [mul_add]
      linarith

theorem mass_le {d : ℕ} {x : DE} (hx : DEOK D S d x) {b : Box} {bt : ℕ} {e : ℕ → ℤ} (hb : boxOK b = true)
    (hc : ∀ y ∈ b, y.1 < D.cls.length) (he : InB b e) :
    S.massL D (b.map Prod.fst) d e + 768 * Sem.Gsum D S (b.map Prod.fst) bt e d + S.cst D d ≤ x.1 + sumW x b bt := by
  obtain ⟨v, h1, h2⟩ := hx
  have h3 := sumW_sound h h2 b bt e hb hc he
  have h4 : S.massL D (b.map Prod.fst) d e ≤ ∑ j ∈ range 768, v j +
      (if D.z then Sfun S.T0 (fun j => S.M D d j + v j) 0 else 0) +
      ∑ j ∈ range 768, (S.mxl (b.map Prod.fst) e j - (S.M D d j + v j)) := by
    unfold Sem.massL
    split_ifs
    · rw [Sfun, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      rw [sub_zero]; omega
    · rw [add_zero, ← sum_add_distrib]
      exact sum_le_sum fun j _ => by omega
  linarith

omit h in
theorem le_maxL : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ maxL l
  | y :: l, x, h => by
      rw [maxL]
      rcases List.mem_cons.1 h with rfl | h
      exacts [le_max_left _ _, (le_maxL h).trans (le_max_right _ _)]

/-- A point of the list `pts`. -/
def PtOK (p : ℕ × ℕ × ℕ) (a : ℤ) : Prop :=
  (p.1 : ℤ) ≤ a ∧ a ≤ p.2.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.1 + 2 ^ p.2.2 ∧ p.2.1 < 1024 ∧ p.2.2 < 8

omit h in
theorem box_pts : ∀ (b : Box) (e : ℕ → ℤ), boxOK b = true → InB b e → ∀ i < b.length,
    PtOK ((b.map fun x => (x.2.1, x.2.1 + 2 ^ x.2.2, x.2.2)).getD i (0, 0, 0)) (e i)
  | [], _, _, _, i, hi => by simp at hi
  | (c, lo, w) :: b, e, hb, he, i, hi => by
      rw [boxOK, List.all_cons, Bool.and_eq_true] at hb
      obtain ⟨h1, h2⟩ := hb
      simp only [Bool.and_eq_true, Nat.blt_eq] at h1
      cases i with
      | zero =>
        refine ⟨he.1.1, ?_, Nat.le_add_right _ _, le_rfl, h1.2, h1.1⟩
        have := he.1.2
        push_cast; exact this
      | succ i => exact box_pts b _ h2 he.2 i (by simpa using hi)

omit h in
theorem pts_ok {z : Bool} {b : Box} {e : ℕ → ℤ} (hb : boxOK b = true) (he : InB b e) {i : ℕ} (hi : i < (pts z b).length) :
    PtOK ((pts z b).getD i (0, 0, 0)) (Sem.pe z e i) := by
  cases z with
  | false =>
    have := box_pts b e hb he i (by simpa [pts] using hi)
    simpa [pts, Sem.pe] using this
  | true =>
    cases i with
    | zero => simp [pts, Sem.pe, PtOK]
    | succ i =>
      have := box_pts b e hb he i (by simpa [pts] using hi)
      simpa [pts, Sem.pe] using this

theorem xval_ok {p q : ℕ × ℕ × ℕ} {a c : ℤ} (hp : PtOK p a) (hq : PtOK q c) : S.X (a - c) ≤ xval D.XL p q := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hq
  have hl := h.XL.1
  have hlen := h.XLl
  set w := max p.2.2 q.2.2 with hw
  have w1 : 2 ^ p.2.2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have w2 : 2 ^ q.2.2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  have w7 : w < 8 := max_lt p6 q6
  have w8 : 2 ^ w ≤ 128 := (Nat.pow_le_pow_right (by norm_num) (show w ≤ 7 by omega)).trans (by norm_num)
  have shift : ∀ k : ℤ, S.X (k + 1536) = S.X k := fun k => by
    rw [show k + 1536 = k + 768 + 768 by ring, h.tX.per, h.tX.per]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = a - c + 1536 := ⟨(a - c + 1536).toNat, Int.toNat_of_nonneg (by omega)⟩
  have e : S.X (a - c) = S.X k := by rw [hk, shift]
  rw [e]
  unfold xval
  simp only [← hw]
  by_cases hs : k ≤ 1536 + p.1 - q.2.1 + 2 ^ w
  · refine le_trans ?_ (le_max_left _ _)
    have := hl w (by rw [hlen]; omega) (1536 + p.1 - q.2.1) (by omega) (k - (1536 + p.1 - q.2.1)) (by omega)
    rwa [show 1536 + p.1 - q.2.1 + (k - (1536 + p.1 - q.2.1)) = k by omega] at this
  · refine le_trans ?_ (le_max_right _ _)
    have := hl w (by rw [hlen]; omega) (1536 + p.2.1 - q.1 - 2 ^ w) (by omega) (k - (1536 + p.2.1 - q.1 - 2 ^ w)) (by omega)
    rwa [show 1536 + p.2.1 - q.1 - 2 ^ w + (k - (1536 + p.2.1 - q.1 - 2 ^ w)) = k by omega] at this

theorem xsum_ok {b : Box} {e : ℕ → ℤ} (hb : boxOK b = true) (he : InB b e) :
    ∀ o : List (ℕ × ℕ), (∀ p ∈ o, p.1 < (pts D.z b).length ∧ p.2 < (pts D.z b).length) →
      S.Xs D.z e o ≤ xsum D.XL (pts D.z b) o
  | [], _ => le_rfl
  | (i, j) :: o, ho => by
      rw [Sem.Xs, xsum]
      have := ho (i, j) (by simp)
      exact add_le_add (xval_ok h (pts_ok hb he this.1) (pts_ok hb he this.2))
        (xsum_ok hb he o fun p hp => ho p (by simp [hp]))

/-- The matchings use existing points. -/
def MatsOK (D : Dat) (m : ℕ) : Prop :=
  ∀ o ∈ D.mats, ∀ p ∈ o.1, p.1 < (if D.z then 1 else 0) + m ∧ p.2 < (if D.z then 1 else 0) + m

omit h in
theorem pts_length (z : Bool) (b : Box) : (pts z b).length = (if z then 1 else 0) + b.length := by
  cases z <;> simp [pts, add_comm]

/-- `δ` lies in the box; lower ends `> 0` do not belong to it. -/
def Good : Box → (ℕ → ℝ) → Prop
  | [], _ => True
  | (_, lo, x) :: b, δ => ((lo : ℝ) ≤ δ 0 ∧ δ 0 ≤ lo + 2 ^ x ∧ (0 < lo → (lo : ℝ) < δ 0)) ∧ Good b fun i => δ (i + 1)

/-- Sorted within the classes, inside the windows. -/
def Srt : List (ℕ × ℕ × ℕ) → List ℕ → (ℕ → ℝ) → Prop
  | _, [], _ => True
  | [], _ :: _, _ => True
  | v :: vs, c :: cs, δ => ((v.1 : ℝ) ≤ δ 0 ∧ δ 0 ≤ v.2.1) ∧ (∀ c' ∈ cs.head?, c = c' → δ 0 ≤ δ 1) ∧ Srt vs cs fun i => δ (i + 1)

omit h in
theorem inB_of : ∀ (b : Box) (δ : ℕ → ℝ) (e : ℕ → ℤ), Good b δ → (∀ k < b.length, |(e k : ℝ) - δ k| < 1) → InB b e
  | [], _, _, _, _ => trivial
  | (c, lo, w) :: b, δ, e, hg, hn => by
      obtain ⟨⟨h1, h2, -⟩, h3⟩ := hg
      have h0 := abs_lt.1 (hn 0 (by simp))
      refine ⟨⟨?_, ?_⟩, inB_of b _ _ h3 fun k hk => hn (k + 1) (by simpa using hk)⟩
      · have : ((lo : ℤ) : ℝ) < ((e 0 + 1 : ℤ) : ℝ) := by push_cast; linarith [h0.1]
        have : (lo : ℤ) < e 0 + 1 := by exact_mod_cast this
        omega
      · have : ((e 0 : ℤ) : ℝ) < ((lo + 2 ^ w + 1 : ℤ) : ℝ) := by push_cast; linarith [h0.2]
        have : e 0 < (lo : ℤ) + 2 ^ w + 1 := by exact_mod_cast this
        omega

theorem xpt_ok {e : ℕ → ℤ} {P : List ℕ} {N : ℕ} (hP : ∀ i < N, (P.getD i 0 : ℤ) = Sem.pe D.z e i ∧ P.getD i 0 < 1024) :
    ∀ o : List (ℕ × ℕ), (∀ p ∈ o, p.1 < N ∧ p.2 < N) → S.Xs D.z e o ≤ xpt D.XL P o
  | [], _ => le_rfl
  | (i, j) :: o, ho => by
      rw [Sem.Xs, xpt, force_eq]
      have := ho (i, j) (by simp)
      refine add_le_add ?_ (xpt_ok hP o fun p hp => ho p (by simp [hp]))
      obtain ⟨a1, a2⟩ := hP i this.1
      obtain ⟨b1, b2⟩ := hP j this.2
      have shift : ∀ k : ℤ, S.X (k + 1536) = S.X k := fun k => by
        rw [show k + 1536 = k + 768 + 768 by ring, h.tX.per, h.tX.per]
      have l := h.XL.2 (1536 + P.getD i 0 - P.getD j 0) (by omega)
      rw [h.XLl] at l
      refine le_trans (le_of_eq ?_) l
      rw [← a1, ← b1, ← shift]
      show S.X _ = S.X _
      congr 1; omega

theorem fine_sound {d : ℕ} {x : DE} {v : ℕ → ℕ} {w : ℕ} {mi mj : List (ℕ × ℕ) × ℕ}
    (hx : ∀ c < D.cls.length, ClsOK D S d (fun j => S.M D d j + v j) c (x.2.getD c ([], []))) {N : ℕ} {e0 : ℕ → ℤ}
    (hi : ∀ p ∈ mi.1, p.1 < N ∧ p.2 < N) (hj : ∀ p ∈ mj.1, p.1 < N ∧ p.2 < N) :
    ∀ (b : Box) (bt acc : ℕ) (e : ℕ → ℤ) (P : List ℕ), fine D x w mi mj b bt acc P = true → boxOK b = true →
      (∀ y ∈ b, y.1 < D.cls.length) → InB b e → P.length + b.length = N →
      (∀ i < P.length, (P.getD i 0 : ℤ) = Sem.pe D.z e0 i ∧ P.getD i 0 < 1024) →
      (∀ i < b.length, Sem.pe D.z e0 (P.length + i) = e i) →
      4 * (acc + (∑ j ∈ range 768, (S.mxl (b.map Prod.fst) e j - (S.M D d j + v j)) +
        768 * Sem.Gsum D S (b.map Prod.fst) bt e d)) + 768 * (w * S.Xs D.z e0 mi.1 + (4 - w) * S.Xs D.z e0 mj.1) ≤
        4 * D.cap + (w * mi.2 + (4 - w) * mj.2)
  | [], bt, acc, e, P, hk, _, _, _, hN, hP, _ => by
      rw [fine, Nat.ble_eq] at hk
      have hN : P.length = N := by simpa using hN
      have h1 := Nat.mul_le_mul_left w (xpt_ok h (e := e0) (P := P) (hN ▸ hP) mi.1 hi)
      have h2 := Nat.mul_le_mul_left (4 - w) (xpt_ok h (e := e0) (P := P) (hN ▸ hP) mj.1 hj)
      have h3 : ∑ j ∈ range 768, (S.mxl (([] : Box).map Prod.fst) e j - (S.M D d j + v j)) = 0 := by simp [Sem.mxl]
      have h4 : Sem.Gsum D S (([] : Box).map Prod.fst) bt e d = 0 := rfl
      rw [h3, h4]
      omega
  | (c, lo, k) :: b, bt, acc, e, P, hk, hb, hc, he, hN, hP, hE => by
      rw [boxOK, List.all_cons, Bool.and_eq_true] at hb
      obtain ⟨h1, h2⟩ := hb
      simp only [Bool.and_eq_true, Nat.blt_eq] at h1
      obtain ⟨⟨e1, e2⟩, e3⟩ := he
      obtain ⟨i, hi'⟩ := Int.le.dest e1
      have hi2 : i ≤ 2 ^ k := by
        have : (i : ℤ) ≤ (2 : ℤ) ^ k := by linarith
        exact_mod_cast this
      have hcl := hx c (hc (c, lo, k) (by simp))
      have he0 : e 0 = ((lo + i : ℕ) : ℤ) := by rw [← hi']; push_cast; ring
      rw [fine] at hk
      have hk := List.all_eq_true.1 hk i (List.mem_range.2 (by omega))
      rw [force_eq, force_eq] at hk
      have one : Sfun (S.T c) (fun j => S.M D d j + v j) (e 0) + 768 * S.G D c d (!Nat.beq (bt % 2) 0) (e 0) ≤
          (if Nat.beq (bt % 2) 0 then lk (x.2.getD c ([], [])).1 8 (lo + i) else lk (x.2.getD c ([], [])).2 8 (lo + i)) := by
        rw [he0]
        cases hbt : Nat.beq (bt % 2) 0
        · have := hcl.2.2.2 (lo + i) (by omega)
          rwa [hcl.2.1] at this
        · have := hcl.1.2.2 (lo + i) (by omega)
          rwa [hcl.1.1] at this
      have two : ∑ j ∈ range 768, (S.mxl (((c, lo, k) :: b).map Prod.fst) e j - (S.M D d j + v j)) ≤
          Sfun (S.T c) (fun j => S.M D d j + v j) (e 0) +
            ∑ j ∈ range 768, (S.mxl (b.map Prod.fst) (fun i => e (i + 1)) j - (S.M D d j + v j)) := by
        rw [Sfun, ← sum_add_distrib]
        refine sum_le_sum fun j _ => ?_
        show max (S.T c (j - e 0)) (S.mxl (b.map Prod.fst) (fun i => e (i + 1)) j) - _ ≤ _
        omega
      have ih := fine_sound (e0 := e0) hx hi hj b (bt / 2) _ (fun i => e (i + 1)) _ hk h2 (fun y hy => hc y (by simp [hy])) e3
        (by rw [← hN]; simp; omega) (fun l hl => ?_) (fun l hl => ?_)
      · rw [List.map_cons] at two
        have g1 : Sem.Gsum D S (((c, lo, k) :: b).map Prod.fst) bt e d = S.G D c d (!Nat.beq (bt % 2) 0) (e 0) +
          Sem.Gsum D S (b.map Prod.fst) (bt / 2) (fun i => e (i + 1)) d := rfl
        rw [g1, List.map_cons]
        generalize S.G D c d (!Nat.beq (bt % 2) 0) (e 0) = G0 at *
        generalize S.Xs D.z e0 mi.1 = X1 at *
        generalize S.Xs D.z e0 mj.1 = X2 at *
        generalize w * X1 + (4 - w) * X2 = X3 at *
        rw [mul_add 768]
        omega
      · by_cases hl' : l < P.length
        · rw [List.getD_append _ _ _ _ hl']; exact hP l hl'
        · have : l = P.length := by simp at hl; omega
          subst this
          have h0 := hE 0 (by simp)
          rw [add_zero] at h0
          rw [h0, he0, List.getD_append_right _ _ _ _ le_rfl]
          simp only [Nat.sub_self, List.getD_cons_zero, true_and]
          omega
      · have := hE (l + 1) (by simpa using hl)
        rw [← this]; congr 1; simp; omega

theorem leaf_sound {ds : List ℕ} {es : List DE} (hes : List.Forall₂ (DEOK D S) ds es) {b : Box} {o : ℕ}
    (hc : ∀ y ∈ b, y.1 < D.cls.length) (ho : MatsOK D b.length) (hk : leafOK D es b o = true) {δ : ℕ → ℝ} (hg : Good b δ) :
    S.Concl D ds (b.map Prod.fst) δ := by
  rw [leafOK, Bool.and_eq_true, force_eq, force_eq] at hk
  obtain ⟨hb, hk⟩ := hk
  generalize o % 8 = w at hk
  split at hk
  swap
  · simp at hk
  rename_i mi _ mj _ hi hj
  have hi : mi ∈ D.mats := List.mem_of_mem_drop (by rw [hi]; exact List.mem_cons_self)
  have hj : mj ∈ D.mats := List.mem_of_mem_drop (by rw [hj]; exact List.mem_cons_self)
  rw [Bool.and_eq_true, Nat.ble_eq] at hk
  obtain ⟨hw, hk⟩ := hk
  refine ⟨mi, hi, mj, hj, w, hw, bits es b, fun d hd e he => ?_⟩
  have hin := inB_of b δ e hg (by simpa using he)
  obtain ⟨x, hx, hdx⟩ : ∃ x ∈ es, DEOK D S d x := by
    clear hk hb hg
    induction hes with
    | nil => simp at hd
    | cons h1 _ ih =>
      rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨_, by simp, h1⟩
      · obtain ⟨x, h2, h3⟩ := ih hd
        exact ⟨x, by simp [h2], h3⟩
  rw [Bool.or_eq_true] at hk
  rcases hk with hk | hk
  · rw [coarse, force_eq, Nat.ble_eq] at hk
    have h1 := mass_le h hdx (bt := bits es b) hb hc hin
    have h2 := le_maxL (List.mem_map_of_mem (f := fun x : DE => x.1 + sumW x b (bits es b)) hx)
    have h3 := Nat.mul_le_mul_left w (xsum_ok h hb hin mi.1 (by rw [pts_length]; exact ho mi hi))
    have h4 := Nat.mul_le_mul_left (4 - w) (xsum_ok h hb hin mj.1 (by rw [pts_length]; exact ho mj hj))
    have h5 := (h1.trans h2)
    omega
  · rw [Bool.and_eq_true] at hk
    have hf := List.all_eq_true.1 hk.2 x hx
    obtain ⟨v, v1, v2⟩ := hdx
    have h1 := fine_sound h v2 (e0 := e) (ho mi hi) (ho mj hj) b _ _ e _ hf hb hc hin (by split_ifs <;> simp)
      (fun i hi => by
        cases hz : D.z
        · simp [hz] at hi
        · simp [hz] at hi; subst hi; simp [Sem.pe])
      (fun i hi => by cases hz : D.z <;> simp [Sem.pe, Nat.add_comm 1 i])
    have h4 : S.massL D (b.map Prod.fst) d e ≤ ∑ j ∈ range 768, v j +
        (if D.z then Sfun S.T0 (fun j => S.M D d j + v j) 0 else 0) +
        ∑ j ∈ range 768, (S.mxl (b.map Prod.fst) e j - (S.M D d j + v j)) := by
      unfold Sem.massL
      split_ifs
      · rw [Sfun, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_le_sum fun j _ => ?_
        rw [sub_zero]; omega
      · rw [add_zero, ← sum_add_distrib]
        exact sum_le_sum fun j _ => by omega
    omega

/-! ### The tree -/

omit h in
theorem bad_sound : ∀ (vs : List (ℕ × ℕ × ℕ)) (b : Box) (δ : ℕ → ℝ), bad vs b = true → Good b δ → Srt vs (b.map Prod.fst) δ → False
  | [], b, _, h, _, _ => by cases b <;> simp [bad] at h
  | _ :: _, [], _, h, _, _ => by simp [bad] at h
  | v :: vs, (c, lo, w) :: b, δ, h, hg, hs => by
      unfold bad at h
      rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.blt_eq] at h
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hs
      obtain ⟨⟨g1, g2, g3⟩, g4⟩ := hg
      rcases h with ((⟨a, a'⟩ | a) | a) | a
      · have a : (v.2.1 : ℝ) ≤ lo := by exact_mod_cast a
        have := g3 a'
        linarith
      · have a : (lo : ℝ) + 2 ^ w < v.1 := by exact_mod_cast a
        linarith
      · cases b with
        | nil => simp at a
        | cons y b =>
          obtain ⟨c', lo', w'⟩ := y
          rw [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at a
          have a2 : (lo' : ℝ) + 2 ^ w' < lo := by exact_mod_cast a.2
          have := h3 c' (by simp) a.1
          have := g4.1.2.1
          simp only [zero_add] at *
          linarith
      · exact bad_sound vs b _ a g4 h4

omit h in
theorem half_fst (up : Bool) : ∀ (k : ℕ) (b : Box), (half up k b).map Prod.fst = b.map Prod.fst
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, (c, lo, w) :: b => rfl
  | k + 1, x :: b => by rw [half, List.map_cons, List.map_cons, half_fst up k b]

omit h in
theorem half_cover : ∀ (k : ℕ) (b : Box) (δ : ℕ → ℝ), Good b δ → Good (half false k b) δ ∨ Good (half true k b) δ
  | 0, [], _, h => Or.inl h
  | _ + 1, [], _, h => Or.inl h
  | 0, (c, lo, w) :: b, δ, ⟨⟨h1, h2, h2'⟩, h3⟩ => by
      cases w with
      | zero => exact Or.inl ⟨⟨h1, h2, h2'⟩, h3⟩
      | succ w =>
        by_cases hm : δ 0 ≤ lo + 2 ^ w
        · exact Or.inl ⟨⟨h1, hm, h2'⟩, h3⟩
        · have hm' : ((lo + 2 ^ w : ℕ) : ℝ) < δ 0 := by push_cast; exact not_le.1 hm
          refine Or.inr ⟨⟨hm'.le, ?_, fun _ => hm'⟩, h3⟩
          show δ 0 ≤ ((lo + 2 ^ w : ℕ) : ℝ) + 2 ^ w
          rw [pow_succ] at h2
          push_cast; linarith
  | k + 1, (c, lo, w) :: b, δ, ⟨h1, h2⟩ => by
      rcases half_cover k b _ h2 with h | h
      exacts [Or.inl ⟨h1, h⟩, Or.inr ⟨h1, h⟩]

theorem run_sound {ds : List ℕ} (hds : ∀ d ∈ ds, d ≤ 768) {cs : List ℕ} (hcs : ∀ c ∈ cs, c < D.cls.length)
    (ho : MatsOK D cs.length) : ∀ (f s : ℕ) (ps : List (List DE)) (b : Box) (K : ℕ → List (List DE) → Bool),
      (∀ p ∈ ps, List.Forall₂ (DEOK D S) ds p) → b.map Prod.fst = cs → run D ds f s ps b K = true →
      (∀ δ, Good b δ → Srt D.win cs δ → S.Concl D ds cs δ) ∧
        ∃ s' ps', (∀ p ∈ ps', List.Forall₂ (DEOK D S) ds p) ∧ K s' ps' = true
  | 0, _, _, _, _, _, _, hk => by simp [run] at hk
  | f + 1, s, ps, b, K, hps, hb, hk => by
      have hc : ∀ y ∈ b, y.1 < D.cls.length := fun y hy => hcs _ (hb ▸ List.mem_map_of_mem hy)
      have hl : b.length = cs.length := by rw [← hb, List.length_map]
      rw [run] at hk
      by_cases h0 : bad D.win b = true
      · rw [ite_eq_left h0] at hk
        exact ⟨fun δ hg hs => (bad_sound D.win b δ h0 hg (hb ▸ hs)).elim, s, ps, hps, hk⟩
      rw [ite_eq_right h0, force_eq, force_eq] at hk
      by_cases h1 : Nat.blt (s % 256) 5 = true
      · rw [ite_eq_left h1] at hk
        obtain ⟨g1, s1, ps1, v1, k1⟩ := run_sound hds hcs ho f _ _ _ _ hps ((half_fst _ _ _).trans hb) hk
        obtain ⟨g2, s2, ps2, v2, k2⟩ := run_sound hds hcs ho f _ _ _ _ v1 ((half_fst _ _ _).trans hb) k1
        exact ⟨fun δ hg hs => (half_cover _ b δ hg).elim (fun h => g1 δ h hs) fun h => g2 δ h hs, s2, ps2, v2, k2⟩
      rw [ite_eq_right h1] at hk
      by_cases h2 : Nat.blt (s % 256) 8 = true
      · rw [ite_eq_left h2, force_eq, force_eq, force_eq, force_eq] at hk
        obtain ⟨l, k1, k2⟩ := mkAll_sound h ds _ hds hk
        rw [Bool.and_eq_true] at k1
        refine ⟨fun δ hg _ => hb ▸ leaf_sound h k2 hc (hl ▸ ho) k1.1 hg, _, _, ?_, k1.2⟩
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        exacts [k2, hps p hp]
      rw [ite_eq_right h2] at hk
      split at hk
      · simp at hk
      · rename_i e r hr
        rw [force_eq, force_eq, Bool.and_eq_true] at hk
        have he : e ∈ ps := List.mem_of_mem_drop (i := s % 256 - 8) (by rw [hr]; simp)
        exact ⟨fun δ hg _ => hb ▸ leaf_sound h (hps e he) hc (hl ▸ ho) hk.1 hg, _, _, hps, hk.2⟩

/-- The bound in a box. -/
def Holds (D : Dat) (S : Sem) (ds cs : List ℕ) (b : Box) : Prop := ∀ δ, Good b δ → Srt D.win cs δ → S.Concl D ds cs δ

/-- **A finished piece.** -/
theorem piece_sound {ds : List ℕ} (hds : ∀ d ∈ ds, d ≤ 768) {cs : List ℕ} (hcs : ∀ c ∈ cs, c < D.cls.length)
    (ho : MatsOK D cs.length) {s : ℕ} {b : Box} (hb : b.map Prod.fst = cs) (hk : run D ds 100 s [] b (fun _ _ => true) = true) :
    Holds D S ds cs b := (run_sound h hds hcs ho 100 s [] b _ (by simp) hb hk).1

omit h in
/-- The boxes `Bs` cover `b`: the first widest side is halved again and again. -/
theorem cov_sound {ds cs : List ℕ} {Bs : List Box} (hB : ∀ b ∈ Bs, Holds D S ds cs b) :
    ∀ (f : ℕ) (b : Box), b.map Prod.fst = cs → cov D.win Bs f b = true → Holds D S ds cs b
  | f, b, hb, hk => by
      rw [cov.eq_def, Bool.or_eq_true, Bool.or_eq_true] at hk
      rcases hk with (h1 | h1) | h1
      · exact hB _ (List.elem_iff.1 h1)
      · exact fun δ hg hs => (bad_sound D.win b δ h1 hg (hb ▸ hs)).elim
      · cases f with
        | zero => simp at h1
        | succ f =>
          simp only [Bool.and_eq_true] at h1
          have a1 := cov_sound hB f _ ((half_fst _ _ _).trans hb) h1.1
          have a2 := cov_sound hB f _ ((half_fst _ _ _).trans hb) h1.2
          exact fun δ hg hs => (half_cover _ b δ hg).elim (fun h => a1 δ h hs) fun h => a2 δ h hs

omit h in
/-- The first box contains all positions in the windows. -/
theorem box0_good : ∀ (vs : List (ℕ × ℕ × ℕ)) (cs : List ℕ) (δ : ℕ → ℝ), vs.length = cs.length → (∀ i, 0 ≤ δ i) →
      (∀ i (hi : i < vs.length), δ i ≤ 2 ^ vs[i].2.2) → Good (box0 vs cs) δ ∧ (box0 vs cs).map Prod.fst = cs := by
    intro vs
    induction vs with
    | nil => intro cs δ hl _ _; cases cs with
      | nil => exact ⟨trivial, rfl⟩
      | cons => simp at hl
    | cons v vs ih =>
      intro cs δ hl h0 h1
      cases cs with
      | nil => simp at hl
      | cons c cs =>
        obtain ⟨i1, i2⟩ := ih cs (fun i => δ (i + 1)) (by simpa using hl) (fun i => h0 _) fun i hi => by
          exact h1 (i + 1) (by simpa using hi)
        refine ⟨⟨⟨by simpa using h0 0, ?_, fun h => absurd h (lt_irrefl _)⟩, i1⟩, by rw [box0, List.map_cons, i2]⟩
        have := h1 0 (by simp)
        push_cast; simpa using this

end Leaf

end AngleTables
