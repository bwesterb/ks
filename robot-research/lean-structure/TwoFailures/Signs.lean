import TwoFailures.Statement
import CoincidentFailures.Main
import TwoThreefold.Main

/-!
# 085e, section 1: the axes and the signs

READ THIS.  `sorted_frame`: the missed base as a frame with the side counts in increasing order; `turn`: signs of the axes with which at EVERY axis two of the three normals given by the poles have a negative
product of coordinates and the third a positive one.  The sign of the axis `i` is that of the product of the three `i`-th pole coordinates: it moves the octant without a pole to the octant `0`.
-/

open scoped InnerProductSpace
open TriangleRules OneMistake Finset SixResidual TwelveInterior
open CoincidentFailures

namespace TwoFailures

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {F : Finset V}

/-- A frame may be renumbered. -/
theorem renumber {f : Fin 3 → V} {e : Fin 3 → E} (h : Frame x T F f e) (σ : Equiv.Perm (Fin 3)) : Frame x T F (f ∘ σ) (e ∘ σ) where
  set := h.set
  listed := h.listed
  inj := h.inj.comp σ.injective
  mem v := (h.mem v).trans ⟨fun ⟨i, k⟩ => ⟨σ.symm i, by simp [k]⟩, fun ⟨i, k⟩ => ⟨σ i, k⟩⟩
  orthonormal := h.orthonormal.comp _ σ.injective
  axis i := h.axis (σ i)

theorem sorted_frame (h : Setting x T) (hF : F ∈ T) : ∃ f e, Frame x T F f e ∧ (sidesAt x T F (f 0)).card ≤ (sidesAt x T F (f 1)).card ∧ (sidesAt x T F (f 1)).card ≤ (sidesAt x T F (f 2)).card := by
  obtain ⟨f, e, k⟩ := exists_frame h hF
  have m := Tuple.monotone_sort fun i => (sidesAt x T F (f i)).card
  exact ⟨_, _, renumber k (Tuple.sort fun i => (sidesAt x T F (f i)).card), m (by decide), m (by decide)⟩

/-- The finite sign rule. -/
theorem sign_rule : ∀ a n : Fin 3 → SignType, (∀ k, n k * (a 0 * a 1 * a 2) * a k = 1) → (∃ k, a k = 1) → (∃ k, a k = -1) → ∃ i j k, i ≠ j ∧ n i = -1 ∧ n j = -1 ∧ n k = 1 := by decide +kernel

/-- **The signs.** -/
theorem turn {f : Fin 3 → V} {e : Fin 3 → E} (h : Frame x T F f e) {q : Fin 3 → E} (hq : ∀ i, q i ≠ 0) (o : ∀ i j, i ≠ j → ⟪q i, q j⟫_ℝ = 0) (m : ∀ i, Misses x T (q i) F) :
    ∃ ε : Fin 3 → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i u v, u ≠ i → v ≠ i → u ≠ v → ∃ a b c, a ≠ b ∧ (∀ y ∈ ({a, b, c} : Set V), ⟪x (f i), x y⟫_ℝ = 0 ∧ ∃ t ∈ away T F, y ∈ t) ∧
      (ε u * coords e (x a) u) * (ε v * coords e (x a) v) < 0 ∧ (ε u * coords e (x b) u) * (ε v * coords e (x b) v) < 0 ∧ 0 < (ε u * coords e (x c) u) * (ε v * coords e (x c) v) := by
  let g : Fin 3 → ℝ := fun i => coords e (q 0) i * coords e (q 1) i * coords e (q 2) i
  let ε : Fin 3 → ℝ := fun i => if 0 < g i then 1 else -1
  have ε1 : ∀ i, ε i = 1 ∨ ε i = -1 := fun i => by dsimp only [ε]; split_ifs <;> simp
  have n0 : ∀ k i, coords e (q k) i ≠ 0 := fun k i => by
    obtain ⟨j, w, ji, jw, iw⟩ : ∃ j w : Fin 3, j ≠ i ∧ j ≠ w ∧ i ≠ w := by revert i; decide
    obtain ⟨_, _, _, _, _, _, r⟩ := h.normal (hq k) (m k) j
    have := r i w ji.symm jw.symm iw
    intro z; rw [z] at this; simp at this
  have g0 : ∀ i, g i ≠ 0 := fun i => mul_ne_zero (mul_ne_zero (n0 0 i) (n0 1 i)) (n0 2 i)
  have εs : ∀ i, SignType.sign (ε i) = SignType.sign (g i) := fun i => by
    dsimp only [ε]
    split_ifs with k
    · rw [sign_pos k, sign_pos one_pos]
    · rw [sign_neg (lt_of_le_of_ne (not_lt.1 k) (g0 i)), sign_neg (by norm_num)]
  refine ⟨ε, ε1, fun i u v hu hv huv => ?_⟩
  choose t at' y my c z s using fun k => h.normal (hq k) (m k) i
  have inj : ∀ k l, k ≠ l → y k ≠ y l := fun k l n => caps_ne (o k l n) (c k) (c l)
  -- the signs of the poles in this plane are not all equal
  have par := RepairPaths.Tri.parseval ⟨hq 0, hq 1, hq 2, o 0 1 (by decide), o 0 2 (by decide), o 1 2 (by decide)⟩ (e u) (e v)
  rw [h.orthonormal.2 huv] at par
  have c' : ∀ k j, ⟪q k, e j⟫_ℝ = coords e (q k) j := fun k j => by unfold TwelveInterior.coords; exact real_inner_comm _ _
  simp only [c'] at par
  have p0 : ∀ k, 0 < ⟪q k, q k⟫_ℝ := fun k => real_inner_self_pos.2 (hq k)
  let a : Fin 3 → ℝ := fun k => coords e (q k) u * coords e (q k) v
  have a0 : ∀ k, a k ≠ 0 := fun k => mul_ne_zero (n0 k u) (n0 k v)
  have ps : ∃ k, 0 < a k := by
    by_contra hn; push Not at hn
    have : ∀ k, a k / ⟪q k, q k⟫_ℝ < 0 := fun k => div_neg_of_neg_of_pos (lt_of_le_of_ne (hn k) (a0 k)) (p0 k)
    have b0 := this 0; have b1 := this 1; have b2 := this 2
    dsimp only [a] at *; linarith
  have ns : ∃ k, a k < 0 := by
    by_contra hn; push Not at hn
    have : ∀ k, 0 < a k / ⟪q k, q k⟫_ℝ := fun k => div_pos (lt_of_le_of_ne (hn k) (a0 k).symm) (p0 k)
    have b0 := this 0; have b1 := this 1; have b2 := this 2
    dsimp only [a] at *; linarith
  let N : Fin 3 → ℝ := fun k => (ε u * coords e (x (y k)) u) * (ε v * coords e (x (y k)) v)
  obtain ⟨i1, i2, i3, ij, h1, h2, h3⟩ := sign_rule (fun k => SignType.sign (a k)) (fun k => SignType.sign (N k)) (fun k => by
    have r := sign_pos (s k u v hu hv huv)
    simp only [N, a, sign_mul, εs, g] at r ⊢
    have S : ∀ k i, SignType.sign (coords e (q k) i) ≠ 0 := fun k i => sign_ne_zero.2 (n0 k i)
    have z1 := S 0 u; have z2 := S 1 u; have z3 := S 2 u; have z4 := S 0 v; have z5 := S 1 v; have z6 := S 2 v
    generalize SignType.sign (coords e (x (y k)) u) = n1 at *
    generalize SignType.sign (coords e (x (y k)) v) = n2 at *
    have r' : (n1 * n2) * (SignType.sign (coords e (q k) u) * SignType.sign (coords e (q k) v)) = 1 := by rw [mul_comm]; exact r
    generalize SignType.sign (coords e (q k) u) * SignType.sign (coords e (q k) v) = w at *
    generalize SignType.sign (coords e (q 0) u) = A at *; generalize SignType.sign (coords e (q 1) u) = B at *; generalize SignType.sign (coords e (q 2) u) = C at *
    generalize SignType.sign (coords e (q 0) v) = A' at *; generalize SignType.sign (coords e (q 1) v) = B' at *; generalize SignType.sign (coords e (q 2) v) = C' at *
    have sq : ∀ s : SignType, s ≠ 0 → s * s = 1 := by decide
    calc _ = ((n1 * n2) * w) * ((A * A) * (B * B) * (C * C) * (A' * A') * (B' * B') * (C' * C')) := by ac_rfl
      _ = 1 := by rw [r', sq A z1, sq B z2, sq C z3, sq A' z4, sq B' z5, sq C' z6]; rfl) (ps.imp fun k hk => sign_pos hk) (ns.imp fun k hk => sign_neg hk)
  refine ⟨y i1, y i2, y i3, inj _ _ ij, ?_, sign_eq_neg_one_iff.1 h1, sign_eq_neg_one_iff.1 h2, sign_eq_one_iff.1 h3⟩
  rintro w (rfl | rfl | rfl)
  exacts [⟨z _, _, at' _, my _⟩, ⟨z _, _, at' _, my _⟩, ⟨z _, _, at' _, my _⟩]

end TwoFailures
