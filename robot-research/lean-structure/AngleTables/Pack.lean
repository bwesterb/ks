import Mathlib

/-!
# Vectors of numbers in one big number

`pk N f = ∑ i < N, f i · 2^(32 i)`: `N` lanes of 32 bits.  Subtraction cut off at 0, maximum, sum of the lanes and shifts
are a few operations on big numbers, which the kernel does fast.
-/

namespace AngleTables

/-- `2^32`. -/
def BB : ℕ := 4294967296

/-- The lanes `f 0, …, f (N-1)`. -/
def pk : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | N + 1, f => f 0 + BB * pk N fun i => f (i + 1)

theorem pk_succ (N : ℕ) (f : ℕ → ℕ) : pk (N + 1) f = f 0 + BB * pk N fun i => f (i + 1) := rfl

theorem pk_congr : ∀ {N : ℕ} {f g : ℕ → ℕ}, (∀ i < N, f i = g i) → pk N f = pk N g
  | 0, _, _, _ => rfl
  | N + 1, f, g, h => by
      rw [pk, pk, h 0 (by omega), pk_congr fun i hi => h (i + 1) (by omega)]

theorem pk_add : ∀ (N : ℕ) (f g : ℕ → ℕ), pk N f + pk N g = pk N fun i => f i + g i
  | 0, _, _ => rfl
  | N + 1, f, g => by
      rw [pk, pk, pk, ← pk_add N]; ring

theorem pk_mul (c : ℕ) : ∀ (N : ℕ) (f : ℕ → ℕ), c * pk N f = pk N fun i => c * f i
  | 0, _ => rfl
  | N + 1, f => by rw [pk, pk, ← pk_mul c N]; ring

theorem pk_sub {N : ℕ} {f g : ℕ → ℕ} (h : ∀ i < N, g i ≤ f i) : pk N f - pk N g = pk N fun i => f i - g i := by
  have : pk N f = pk N (fun i => f i - g i) + pk N g := by
    rw [pk_add]; exact pk_congr fun i hi => by have := h i hi; omega
  omega

theorem pk_lt : ∀ {N : ℕ} {f : ℕ → ℕ}, (∀ i < N, f i < BB) → pk N f < BB ^ N
  | 0, _, _ => by simp [pk]
  | N + 1, f, h => by
      have h1 := pk_lt (N := N) (f := fun i => f (i + 1)) fun i hi => h (i + 1) (by omega)
      have h0 := h 0 (by omega)
      rw [pk, pow_succ]
      have : BB * (pk N fun i => f (i + 1)) + BB ≤ BB * BB ^ N := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h1
      rw [mul_comm (BB ^ N)]
      omega

theorem pk_append (N : ℕ) : ∀ (a : ℕ) (f : ℕ → ℕ), pk (a + N) f = pk a f + BB ^ a * pk N fun i => f (a + i)
  | 0, f => by simp [pk]
  | a + 1, f => by
      rw [show a + 1 + N = (a + N) + 1 by ring, pk, pk, pk_append N a, pow_succ]
      have : (fun i => f (a + i + 1)) = fun i => f (a + 1 + i) := by funext i; congr 1; ring
      rw [this]; ring

theorem pk_mod {a N : ℕ} {f : ℕ → ℕ} (h : ∀ i < a, f i < BB) : pk (a + N) f % BB ^ a = pk a f := by
  rw [pk_append, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pk_lt h)]

theorem shr_eq (x a : ℕ) : x >>> (32 * a) = x / BB ^ a := by
  rw [Nat.shiftRight_eq_div_pow, pow_mul]; rfl

theorem pk_shift {a N : ℕ} {f : ℕ → ℕ} (h : ∀ i < a, f i < BB) :
    pk (a + N) f >>> (32 * a) = pk N fun i => f (a + i) := by
  have h0 : 0 < BB ^ a := by unfold BB; positivity
  rw [shr_eq, pk_append, Nat.add_mul_div_left _ _ h0, Nat.div_eq_of_lt (pk_lt h), zero_add]

/-- Lane `a`. -/
def lane (x a : ℕ) : ℕ := x >>> (32 * a) % 4294967296

theorem lane_pk {N a : ℕ} {f : ℕ → ℕ} (h : ∀ i < N, f i < BB) (ha : a < N) : lane (pk N f) a = f a := by
  obtain ⟨k, rfl⟩ : ∃ k, N = a + (k + 1) := ⟨N - a - 1, by omega⟩
  rw [lane, pk_shift fun i hi => h i (by omega), pk]
  show (_ + BB * _) % BB = _
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h _ (by omega))]; simp

/-- Every number is a vector. -/
theorem pk_lanes : ∀ (N x : ℕ), x < BB ^ N → x = pk N (lane x)
  | 0, x, h => by simp at h; simp [pk, h]
  | N + 1, x, h => by
      have h1 : x / BB < BB ^ N := Nat.div_lt_of_lt_mul (by rwa [pow_succ, mul_comm] at h)
      have h2 := pk_lanes N (x / BB) h1
      have h3 : (fun i => lane x (i + 1)) = lane (x / BB) := by
        funext i
        rw [lane, lane, shr_eq, shr_eq, pow_succ', Nat.div_div_eq_div_mul]
      rw [pk, h3, ← h2]
      have : lane x 0 = x % BB := by simp [lane, BB]
      rw [this]; exact (Nat.mod_add_div x BB).symm

theorem lane_lt (x a : ℕ) : lane x a < BB := Nat.mod_lt _ (by norm_num [BB])

theorem land_step {a b x y : ℕ} (ha : a < BB) (hb : b < BB) :
    (a + BB * x) &&& (b + BB * y) = (a &&& b) + BB * (x &&& y) := by
  have e : BB = 2 ^ 32 := by norm_num [BB]
  rw [e] at *
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, add_comm a, add_comm b, add_comm (a &&& b), Nat.testBit_two_pow_mul_add _ ha,
    Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow _ hb)]
  split_ifs <;> rw [Nat.testBit_and]

theorem pk_land : ∀ {N : ℕ} {f g : ℕ → ℕ}, (∀ i < N, f i < BB) → (∀ i < N, g i < BB) →
    pk N f &&& pk N g = pk N fun i => f i &&& g i
  | 0, _, _, _, _ => Nat.and_self 0
  | N + 1, f, g, h, h' => by
      rw [pk, pk, pk, land_step (h 0 (by omega)) (h' 0 (by omega)),
        pk_land (fun i hi => h (i + 1) (by omega)) fun i hi => h' (i + 1) (by omega)]

theorem pk_sum : ∀ {N : ℕ} {f : ℕ → ℕ}, ∑ i ∈ Finset.range N, f i < BB - 1 →
    pk N f % 4294967295 = ∑ i ∈ Finset.range N, f i := by
  have key : ∀ (N : ℕ) (f : ℕ → ℕ), pk N f ≡ ∑ i ∈ Finset.range N, f i [MOD 4294967295] := by
    intro N
    induction N with
    | zero => intro f; exact Nat.ModEq.refl _
    | succ N ih =>
      intro f
      rw [pk, Finset.sum_range_succ', add_comm]
      refine Nat.ModEq.add_right _ ?_
      have : BB ≡ 1 [MOD 4294967295] := by unfold BB; decide
      simpa using this.mul (ih fun i => f (i + 1))
  intro N f h
  have := key N f
  rw [Nat.ModEq, Nat.mod_eq_of_lt (show ∑ i ∈ Finset.range N, f i < 4294967295 by unfold BB at h; omega)] at this
  exact this

/-! ### Forcing -/

/-- `k x`, but the kernel computes `x` first (and remembers the value of this term). -/
def force {α : Type} (x : ℕ) (k : ℕ → α) : α := cond (Nat.beq x x) (k x) (k x)

theorem force_eq {α : Type} (x : ℕ) (k : ℕ → α) : force x k = k x := by unfold force; cases Nat.beq x x <;> rfl

/-! ### Subtraction and maximum -/

/-- Lanes `2^31`. -/
def hi31 (N : ℕ) : ℕ := pk N fun _ => 2147483648

/-- Subtraction cut off at 0, lane by lane; `H` has `2^31` in every lane. -/
def psub (H X Y : ℕ) : ℕ :=
  (fun d => Nat.land d (Nat.mul (Nat.shiftRight (Nat.land d H) 31) 2147483647)) (Nat.sub (Nat.add X H) Y)

theorem psub_def (H X Y : ℕ) : psub H X Y = (X + H - Y) &&& (((X + H - Y) &&& H) >>> 31 * 2147483647) := by
  rfl

theorem lane_sub {x y : ℕ} (hx : x < 2147483648) (hy : y < 2147483648) :
    (x + 2147483648 - y) &&& (((x + 2147483648 - y) &&& 2147483648) / 2147483648 * 2147483647) = x - y := by
  have e : ∀ d, d < 4294967296 → d &&& 2147483648 = if 2147483648 ≤ d then 2147483648 else 0 := by
    intro d hd
    have h := Nat.and_two_pow d 31
    norm_num at h
    rw [h, Nat.testBit_eq_decide_div_mod_eq]
    split_ifs with h1
    · have : d / 2147483648 = 1 := by omega
      simp [this]
    · have : d / 2147483648 = 0 := by omega
      simp [this]
  rw [e _ (by omega)]
  split_ifs with h
  · have h2 := Nat.and_two_pow_sub_one_eq_mod (x + 2147483648 - y) 31
    norm_num at h2 ⊢
    rw [h2]; omega
  · simp; omega

theorem psub_eq {N : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < N, f i < 2147483648) (hg : ∀ i < N, g i < 2147483648) :
    psub (hi31 N) (pk N f) (pk N g) = pk N fun i => f i - g i := by
  rw [psub_def]; unfold hi31
  rw [pk_add, pk_sub fun i hi => by have := hg i hi; omega,
    pk_land (fun i hi => by have := hf i hi; unfold BB; omega) (fun i _ => by norm_num [BB])]
  have e : ∀ i, (f i + 2147483648 - g i) &&& 2147483648 =
      2147483648 * (((f i + 2147483648 - g i) &&& 2147483648) / 2147483648) := by
    intro i
    have h := Nat.and_two_pow (f i + 2147483648 - g i) 31
    norm_num at h
    rw [h]
    cases (f i + 2147483648 - g i).testBit 31 <;> simp
  rw [pk_congr fun i _ => e i, ← pk_mul, Nat.shiftRight_eq_div_pow, show (2 : ℕ) ^ 31 = 2147483648 by norm_num,
    Nat.mul_div_cancel_left _ (by norm_num), mul_comm, pk_mul,
    pk_land (fun i hi => by have := hf i hi; unfold BB; omega) (fun i hi => ?_)]
  · refine pk_congr fun i hi => ?_
    rw [mul_comm]; exact lane_sub (hf i hi) (hg i hi)
  · have : ((f i + 2147483648 - g i) &&& 2147483648) ≤ 2147483648 := Nat.and_le_right
    have : ((f i + 2147483648 - g i) &&& 2147483648) / 2147483648 ≤ 1 := by omega
    unfold BB; omega

/-- Maximum, lane by lane. -/
def pmax (H X Y : ℕ) : ℕ := Y + psub H X Y

theorem pmax_eq {N : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < N, f i < 2147483648) (hg : ∀ i < N, g i < 2147483648) :
    pmax (hi31 N) (pk N f) (pk N g) = pk N fun i => max (f i) (g i) := by
  rw [pmax, psub_eq hf hg, pk_add]; exact pk_congr fun i _ => by omega

/-- Minimum, lane by lane. -/
def pmin (H X Y : ℕ) : ℕ := X - psub H X Y

theorem pmin_eq {N : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < N, f i < 2147483648) (hg : ∀ i < N, g i < 2147483648) :
    pmin (hi31 N) (pk N f) (pk N g) = pk N fun i => min (f i) (g i) := by
  rw [pmin, psub_eq hf hg, pk_sub fun i _ => Nat.sub_le _ _]; exact pk_congr fun i _ => by omega

/-! ### Maxima over windows -/

/-- `l` holds maxima of `f` over the windows of the widths `1, 2, 4, …`, and at the end `f` itself. -/
def Lev (N : ℕ) (f : ℕ → ℕ) (l : List ℕ) : Prop :=
  (∀ e, e + 1 < l.length → ∀ a, a + 2 ^ e < N → ∀ i ≤ 2 ^ e, f (a + i) ≤ lane (l.getD e 0) a) ∧
    ∀ a < N, f a ≤ lane (l.getD (l.length - 1) 0) a

/-- The windows of the widths `w, 2 w, …` (`k` of them); `cur` has the maxima for `w`. -/
def levels (H : ℕ) : ℕ → ℕ → ℕ → (List ℕ → Bool) → Bool
  | 0, _, _, K => K []
  | k + 1, w, cur, K => force cur fun c => levels H k (2 * w) (pmax H c (c >>> (32 * w))) fun l => K (c :: l)

theorem pk_pad {a N : ℕ} {f : ℕ → ℕ} (h : ∀ i < a, f i < BB) (hN : a ≤ N) :
    pk N f >>> (32 * a) = pk N fun i => if a + i < N then f (a + i) else 0 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [pk_shift h, add_comm a M, pk_append a M]
  have z : pk a (fun i => if a + (M + i) < M + a then f (a + (M + i)) else 0) = 0 := by
    rw [pk_congr (g := fun _ => 0 * 0) fun i _ => by rw [ite_eq_right (by omega)], ← pk_mul, zero_mul]
  rw [z, mul_zero, add_zero]
  exact pk_congr fun i hi => by rw [ite_eq_left (by omega)]

theorem levels_sound {N : ℕ} {f : ℕ → ℕ} : ∀ (k e w cur : ℕ) (K : List ℕ → Bool), w = 2 ^ e → 2 ^ (e + k) ≤ N →
    (∃ g : ℕ → ℕ, cur = pk N g ∧ (∀ i < N, g i < 2147483648) ∧ ∀ a, a + w < N → ∀ i ≤ w, f (a + i) ≤ g a) →
    levels (hi31 N) k w cur K = true → ∃ l : List ℕ, K l = true ∧ l.length = k ∧
      ∀ j < k, ∀ a, a + 2 ^ (e + j) < N → ∀ i ≤ 2 ^ (e + j), f (a + i) ≤ lane (l.getD j 0) a
  | 0, _, _, _, K, _, _, _, h => ⟨[], h, rfl, fun j hj => by omega⟩
  | k + 1, e, w, cur, K, hw, hN, ⟨g, hc, hg, hf⟩, h => by
      rw [levels, force_eq] at h
      have hwN : w ≤ N := by
        rw [hw]; exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hN
      have hB : ∀ i < N, g i < BB := fun i hi => (hg i hi).trans (by norm_num [BB])
      have g' : ∀ i < N, (if w + i < N then g (w + i) else 0) < 2147483648 := by
        intro i hi; split_ifs with h
        · exact hg _ h
        · norm_num
      obtain ⟨l, h1, h2, h3⟩ := levels_sound (f := f) k (e + 1) (2 * w) _ _ (by rw [hw, pow_succ]; ring)
        (by rwa [show e + 1 + k = e + (k + 1) by ring])
        ⟨_, by rw [hc, pk_pad (fun i hi => hB i (by omega)) hwN, pmax_eq hg g'],
          fun i hi => max_lt (hg i hi) (g' i hi), fun a ha i hi => by
            by_cases hiw : i ≤ w
            · exact (hf a (by omega) i hiw).trans (le_max_left _ _)
            · refine le_trans ?_ (le_max_right _ _)
              rw [ite_eq_left (by omega)]
              have := hf (w + a) (by omega) (i - w) (by omega)
              rwa [show w + a + (i - w) = a + i by omega] at this⟩ h
      refine ⟨cur :: l, h1, by simp [h2], fun j hj a ha i hi => ?_⟩
      cases j with
      | zero =>
        simp only [List.getD_cons_zero, add_zero] at *
        rw [← hw] at ha hi
        rw [hc, lane_pk hB (by omega)]
        exact hf a ha i hi
      | succ j =>
        rw [List.getD_cons_succ]
        rw [show e + (j + 1) = e + 1 + j by ring] at ha hi
        exact h3 j (by omega) a ha i hi

/-- All windows, from the single values. -/
def allLevels (H k A : ℕ) (K : List ℕ → Bool) : Bool :=
  force A fun A => levels H k 1 (pmax H A (A >>> 32)) fun l => K (l ++ [A])

theorem allLevels_sound {N k : ℕ} {f : ℕ → ℕ} (hN : 2 ^ k ≤ N) (hf : ∀ i < N, f i < 2147483648) {K : List ℕ → Bool}
    (h : allLevels (hi31 N) k (pk N f) K = true) : ∃ l : List ℕ, K l = true ∧ l.length = k + 1 ∧ Lev N f l := by
  rw [allLevels, force_eq] at h
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  have g' : ∀ i < N, (if 1 + i < N then f (1 + i) else 0) < 2147483648 := by
    intro i hi; split_ifs with h
    · exact hf _ h
    · norm_num
  have hB : ∀ i < 1, f i < BB := fun i hi => (hf i (by omega)).trans (by norm_num [BB])
  obtain ⟨l, h1, h2, h3⟩ := levels_sound (f := f) k 0 1 _ (fun l => K (l ++ [pk N f])) rfl (by simpa using hN)
    ⟨_, by rw [show (32 : ℕ) = 32 * 1 from rfl, pk_pad hB hN1, pmax_eq hf g'],
      fun i hi => max_lt (hf i hi) (g' i hi), fun a ha i hi => by
        interval_cases i
        · exact le_max_left _ _
        · refine le_trans ?_ (le_max_right _ _)
          rw [ite_eq_left (by omega), add_comm]⟩ h
  refine ⟨l ++ [pk N f], h1, by simp [h2], fun e he a ha i hi => ?_, fun a ha => ?_⟩
  · have he : e < k := by simpa [h2] using he
    have := h3 e he a (by simpa using ha) i (by simpa using hi)
    rwa [List.getD_append _ _ _ _ (by omega)]
  · have e : (l ++ [pk N f]).getD ((l ++ [pk N f]).length - 1) 0 = pk N f := by
      simp [List.getD_eq_getElem?_getD]
    rw [e, lane_pk (fun i hi => (hf i hi).trans (by norm_num [BB])) ha]

end AngleTables
