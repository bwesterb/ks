import Mathlib

/-!
# Truncated sums, many entries at a time

A list of numbers below `2^30` is packed into one number, `40` bits for each entry (`pk`).  `ps M X W` is then
`∑ (x_j - w_j)₊` for the packed lists `X`, `W` (`ps_eq`): a few operations on long numbers, which the kernel does fast.
-/

namespace ReflectedRepairs

def pk : List ℕ → ℕ
  | [] => 0
  | x :: l => x + 2 ^ 40 * pk l

/-- `M` has the bit `39` in every entry. -/
def ps (M X W : ℕ) : ℕ :=
  (fun D => (fun s => (D &&& (s - s >>> 39)) % (2 ^ 40 - 1)) (D &&& M)) (X + M - W)

lemma land_step {a c : ℕ} (ha : a < 2 ^ 40) (hc : c < 2 ^ 40) (b d : ℕ) :
    (a + 2 ^ 40 * b) &&& (c + 2 ^ 40 * d) = (a &&& c) + 2 ^ 40 * (b &&& d) := by
  rw [← Nat.mod_add_div ((a + 2 ^ 40 * b) &&& (c + 2 ^ 40 * d)) (2 ^ 40), Nat.and_mod_two_pow, Nat.and_div_two_pow]
  rw [show (a + 2 ^ 40 * b) % 2 ^ 40 = a by omega, show (c + 2 ^ 40 * d) % 2 ^ 40 = c by omega,
    show (a + 2 ^ 40 * b) / 2 ^ 40 = b by omega, show (c + 2 ^ 40 * d) / 2 ^ 40 = d by omega]

/-- The entries of the result. -/
def gg (x w : ℕ) : ℕ := x - w

lemma field {x w : ℕ} (hx : x < 2 ^ 30) (hw : w < 2 ^ 30) :
    ∃ s, (x + 2 ^ 39 - w) &&& 2 ^ 39 = 2 ^ 39 * s ∧ s ≤ 1 ∧
      (x + 2 ^ 39 - w) &&& (2 ^ 39 * s - s) = x - w := by
  rcases le_or_gt w x with h | h
  · refine ⟨1, ?_, le_rfl, ?_⟩
    · rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
      rw [show (x + 2 ^ 39 - w) / 2 ^ 39 % 2 = 1 by omega]; rfl
    · rw [mul_one, Nat.and_two_pow_sub_one_eq_mod]; omega
  · refine ⟨0, ?_, by norm_num, ?_⟩
    · rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
      rw [show (x + 2 ^ 39 - w) / 2 ^ 39 % 2 = 0 by omega]; rfl
    · simp; omega

lemma ps_aux : ∀ (xs ws : List ℕ), xs.length = ws.length → (∀ x ∈ xs, x < 2 ^ 30) → (∀ w ∈ ws, w < 2 ^ 30) →
    pk ws ≤ pk xs + pk (xs.map fun _ => 2 ^ 39) ∧
    ∃ s : ℕ, (pk xs + pk (xs.map fun _ => 2 ^ 39) - pk ws) &&& pk (xs.map fun _ => 2 ^ 39) = 2 ^ 39 * s ∧
      (pk xs + pk (xs.map fun _ => 2 ^ 39) - pk ws) &&& (2 ^ 39 * s - s) = pk (List.zipWith gg xs ws)
  | [], [], _, _, _ => ⟨by simp [pk], 0, by simp [pk]⟩
  | x :: xs, w :: ws, hl, hx, hw => by
      obtain ⟨i1, s, i2, i3⟩ := ps_aux xs ws (by simpa using hl) (fun y hy => hx y (by simp [hy]))
        (fun y hy => hw y (by simp [hy]))
      have x0 := hx x (by simp)
      have w0 := hw w (by simp)
      obtain ⟨t, t1, t2, t3⟩ := field x0 w0
      simp only [List.map_cons, pk, List.zipWith_cons_cons]
      set M := pk (xs.map fun _ => 2 ^ 39)
      have e : x + 2 ^ 40 * pk xs + (2 ^ 39 + 2 ^ 40 * M) - (w + 2 ^ 40 * pk ws) =
          (x + 2 ^ 39 - w) + 2 ^ 40 * (pk xs + M - pk ws) := by omega
      refine ⟨by omega, t + 2 ^ 40 * s, ?_, ?_⟩
      · rw [e, land_step (by omega) (by norm_num), i2, t1]; ring
      · have e2 : 2 ^ 39 * (t + 2 ^ 40 * s) - (t + 2 ^ 40 * s) = (2 ^ 39 * t - t) + 2 ^ 40 * (2 ^ 39 * s - s) := by omega
        rw [e, e2, land_step (by omega) (by omega), i3, t3]; rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h

lemma pk_mod (l : List ℕ) : pk l % (2 ^ 40 - 1) = l.sum % (2 ^ 40 - 1) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [pk, List.sum_cons]; omega

lemma sum_gg_lt : ∀ (xs ws : List ℕ), (∀ x ∈ xs, x < 2 ^ 30) → (List.zipWith gg xs ws).sum ≤ 2 ^ 30 * xs.length
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | x :: xs, w :: ws, h => by
      have := sum_gg_lt xs ws fun y hy => h y (by simp [hy])
      have := h x (by simp)
      simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons, gg]; omega

theorem ps_eq {xs ws : List ℕ} (hl : xs.length = ws.length) (hn : xs.length < 512) (hx : ∀ x ∈ xs, x < 2 ^ 30)
    (hw : ∀ w ∈ ws, w < 2 ^ 30) :
    ps (pk (xs.map fun _ => 2 ^ 39)) (pk xs) (pk ws) = (List.zipWith gg xs ws).sum := by
  obtain ⟨-, s, h1, h2⟩ := ps_aux xs ws hl hx hw
  unfold ps; dsimp only
  rw [h1, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by norm_num), h2, pk_mod]
  have := sum_gg_lt xs ws hx
  exact Nat.mod_eq_of_lt (by omega)

lemma pk_drop : ∀ (e : ℕ) (l : List ℕ), (∀ x ∈ l, x < 2 ^ 30) → pk (l.drop e) = pk l >>> (40 * e)
  | 0, l, _ => by simp
  | e + 1, [], _ => by simp [pk]
  | e + 1, x :: l, h => by
      rw [List.drop_succ_cons, pk_drop e l fun y hy => h y (by simp [hy]), pk,
        show 40 * (e + 1) = 40 + 40 * e by ring, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 40]
      have := h x (by simp)
      congr 1; omega

lemma pk_take : ∀ (e : ℕ) (l : List ℕ), (∀ x ∈ l, x < 2 ^ 30) → pk (l.take e) = pk l % 2 ^ (40 * e)
  | 0, l, _ => by simp [pk, Nat.mod_one]
  | e + 1, [], _ => by simp [pk]
  | e + 1, x :: l, h => by
      rw [List.take_succ_cons, pk, pk_take e l fun y hy => h y (by simp [hy]), pk,
        show 40 * (e + 1) = 40 + 40 * e by ring, pow_add]
      have := h x (by simp)
      rw [Nat.mod_mul]
      congr 1
      · omega
      · congr 2; omega

/-! ### Lists of values of a function on the integers -/

/-- The values of `f` at `0, …, n - 1`. -/
def vals (n : ℕ) (f : ℤ → ℕ) : List ℕ := (List.range n).map fun j : ℕ => f (j : ℤ)

lemma sum_zip (n : ℕ) (f g : ℤ → ℕ) :
    (List.zipWith gg (vals n f) (vals n g)).sum = ∑ j ∈ Finset.range n, (f j - g j) := by
  unfold vals
  rw [List.zipWith_map, List.zipWith_self, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rfl

end ReflectedRepairs
