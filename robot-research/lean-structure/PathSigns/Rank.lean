import PathSigns.Rays
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Section 4: rank modulo a prime

`zero_of_rank`: full column rank modulo `p` leaves only the zero solution over ℝ.
`multiple_of_lift`: rank one less, and an integer kernel vector `v` that is not 0 modulo `p` at some
place: every real solution is a multiple of `v`.  `lift_zero`, `lift_mixed`: what this says for
solutions `≤ 0`.  `full_rank`, `lifted_kernel`: the two tests, for graphs.
-/

namespace PathSigns

open TriangleRules Matrix

variable {R Q : Type*} [Fintype R] [Fintype Q] [DecidableEq Q] {p : ℕ} [Fact p.Prime]

/-- The matrix modulo `p`. -/
abbrev mod (p : ℕ) (C : Matrix R Q ℤ) : Matrix R Q (ZMod p) := C.map (Int.cast : ℤ → ZMod p)
abbrev real (C : Matrix R Q ℤ) : Matrix R Q ℝ := C.map (Int.cast : ℤ → ℝ)

/-- No kernel modulo `p`: no real kernel. -/
theorem zero_of_injective (C : Matrix R Q ℤ) (h : ∀ u : Q → ZMod p, mod p C *ᵥ u = 0 → u = 0) (l : Q → ℝ)
    (hl : real C *ᵥ l = 0) : l = 0 := by
  classical
  obtain ⟨L, hL⟩ : ∃ L : Matrix Q R (ZMod p), L * mod p C = 1 := by
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' (mod p C))
      (LinearMap.ker_eq_bot'.2 fun u hu => h u (by simpa using hu))
    refine ⟨LinearMap.toMatrix' g, ?_⟩
    have := congrArg LinearMap.toMatrix' hg
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at this
  let L' : Matrix Q R ℤ := L.map fun z => (z.val : ℤ)
  have e : mod p L' = L := by ext i j; simp [L']
  have d : ((L' * C).det : ZMod p) = 1 := by
    have := (Int.castRingHom (ZMod p)).map_det (L' * C)
    simp only [Int.coe_castRingHom] at this
    rw [this, show (Int.castRingHom (ZMod p)).mapMatrix (L' * C) = mod p L' * mod p C from Matrix.map_mul, e, hL, det_one]
  have d0 : (L' * C).det ≠ 0 := fun z => by rw [z] at d; simp at d
  have d1 : (real (L' * C)).det ≠ 0 := by
    have := (Int.castRingHom ℝ).map_det (L' * C)
    simp only [Int.coe_castRingHom] at this
    rw [show real (L' * C) = (Int.castRingHom ℝ).mapMatrix (L' * C) from rfl, ← this]; exact_mod_cast d0
  refine Matrix.eq_zero_of_mulVec_eq_zero d1 ?_
  rw [show real (L' * C) = real L' * real C from Matrix.map_mul (f := Int.castRingHom ℝ), ← mulVec_mulVec, hl, mulVec_zero]

theorem ker_finrank (A : Matrix R Q (ZMod p)) :
    A.rank + Module.finrank (ZMod p) (LinearMap.ker A.mulVecLin) = Fintype.card Q := by
  have := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rwa [Module.finrank_fintype_fun_eq_card] at this

/-- **Full rank modulo `p`**: every real solution is 0. -/
theorem zero_of_rank (C : Matrix R Q ℤ) (h : (mod p C).rank = Fintype.card Q) (l : Q → ℝ) (hl : real C *ᵥ l = 0) : l = 0 := by
  refine zero_of_injective (p := p) C (fun u hu => ?_) l hl
  have := ker_finrank (mod p C)
  have k : LinearMap.ker (mod p C).mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  exact (Submodule.eq_bot_iff _).1 k u hu

/-- **The lifted kernel vector spans the real kernel.** -/
theorem multiple_of_lift (C : Matrix R Q ℤ) (h : (mod p C).rank + 1 = Fintype.card Q) (v : Q → ℤ) (hv : C *ᵥ v = 0)
    (i₀ : Q) (h0 : (v i₀ : ZMod p) ≠ 0) (l : Q → ℝ) (hl : real C *ᵥ l = 0) : ∀ i, l i = l i₀ / v i₀ * v i := by
  classical
  have k := ker_finrank (mod p C)
  have v0 : (v i₀ : ℝ) ≠ 0 := by intro e; apply h0; rw [show v i₀ = 0 by exact_mod_cast e]; simp
  have hv' : mod p C *ᵥ (fun i => (v i : ZMod p)) = 0 := by
    ext r; have := congrArg (Int.cast : ℤ → ZMod p) (congrFun hv r)
    simpa [mulVec, dotProduct] using this
  have hvR : real C *ᵥ (fun i => (v i : ℝ)) = 0 := by
    ext r; have := congrArg (Int.cast : ℤ → ℝ) (congrFun hv r)
    simpa [mulVec, dotProduct] using this
  -- one more row, the place `i₀`
  let C' : Matrix (R ⊕ Unit) Q ℤ := Matrix.of (Sum.elim C fun _ => Pi.single i₀ 1)
  have key := zero_of_injective (p := p) C' (fun u hu => by
    have h1 : mod p C *ᵥ u = 0 := by ext r; exact congrFun hu (Sum.inl r)
    have h2 : u i₀ = 0 := by
      have := congrFun hu (Sum.inr ())
      change ∑ i, ((Pi.single i₀ 1 : Q → ℤ) i : ZMod p) * u i = 0 at this
      rw [Finset.sum_eq_single i₀ (fun i _ ne => by rw [Pi.single_eq_of_ne ne]; simp) (by simp)] at this
      simpa using this
    have one : Module.finrank (ZMod p) (LinearMap.ker (mod p C).mulVecLin) = 1 := by omega
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨_, hv'⟩ : LinearMap.ker (mod p C).mulVecLin)
      (fun e => h0 (congrFun (congrArg Subtype.val e) i₀))).1 one ⟨u, h1⟩
    have hc' : ∀ i, c * (v i : ZMod p) = u i := fun i => congrFun (congrArg Subtype.val hc) i
    have c0 : c = 0 := (mul_eq_zero.1 ((hc' i₀).trans h2)).resolve_right h0
    ext i; rw [← hc' i, c0, zero_mul]; rfl) (l - (l i₀ / v i₀) • fun i => (v i : ℝ)) (by
    ext r
    rcases r with r | r
    · have := congrFun (show real C *ᵥ (l - (l i₀ / v i₀) • fun i => (v i : ℝ)) = 0 by
        rw [mulVec_sub, mulVec_smul, hl, hvR, smul_zero, sub_zero]) r
      exact this
    · have : l i₀ - l i₀ / v i₀ * v i₀ = 0 := by field_simp; ring
      change ∑ i, ((Pi.single i₀ 1 : Q → ℤ) i : ℝ) * (l i - l i₀ / v i₀ * v i) = 0
      rw [Finset.sum_eq_single i₀ (fun i _ ne => by rw [Pi.single_eq_of_ne ne]; simp) (by simp)]
      rw [Pi.single_eq_same, this]; simp)
  intro i
  have := congrFun key i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  linarith

section lift
variable (C : Matrix R Q ℤ) (h : (mod p C).rank + 1 = Fintype.card Q) (v : Q → ℤ) (hv : C *ᵥ v = 0)
  (i₀ : Q) (h0 : (v i₀ : ZMod p) ≠ 0) (l : Q → ℝ) (hl : real C *ᵥ l = 0)
include h hv h0 hl

/-- Where the kernel vector is 0, every solution is 0. -/
theorem lift_zero {i : Q} (hi : v i = 0) : l i = 0 := by
  rw [multiple_of_lift C h v hv i₀ h0 l hl i, hi]; simp

/-- If it has both signs, every solution `≤ 0` is 0. -/
theorem lift_mixed (neg : ∀ i, l i ≤ 0) {i j : Q} (hi : 0 < v i) (hj : v j < 0) : l = 0 := by
  have m := multiple_of_lift C h v hv i₀ h0 l hl
  have hi' : (0 : ℝ) < v i := by exact_mod_cast hi
  have hj' : (v j : ℝ) < 0 := by exact_mod_cast hj
  have a := neg i; have b := neg j
  rw [m i] at a; rw [m j] at b
  have : l i₀ / v i₀ = 0 := le_antisymm (by by_contra c; push Not at c; nlinarith) (by by_contra c; push Not at c; nlinarith)
  ext k; rw [m k, this, zero_mul]; rfl
end lift

/-! ### For graphs -/

variable {V : Type*} {G : SimpleGraph V}

/-- A column is a wedge: middle vertex and two ends. -/
structure IsWedge (G : SimpleGraph V) (c : V × V × V) : Prop where
  left : G.Adj c.1 c.2.1
  right : G.Adj c.1 c.2.2
  ne : c.2.1 ≠ c.2.2

/-- The row `r` over the wedges `c` is a consequence of the path equations. -/
def IsEquation (G : SimpleGraph V) (c : Q → V × V × V) (r : Q → ℤ) : Prop :=
  ∀ e l, SizeSystem G e l → ∑ j, (r j : ℝ) * l (c j).1 (c j).2.1 (c j).2.2 = 0

/-- Two walks with the same ends give an equation; the rows `eₐ + e_b - e_c - e_d` of the text. -/
theorem compare {e : V → V → ℝ} {l : V → V → V → ℝ} (S : SizeSystem G e l) {p a b q a' b' : V} (w : Walk G p a b q)
    (w' : Walk G p a' b' q) : l a p b + l b a q - l a' p b' - l b' a' q = 0 := by
  have := S.path _ _ _ _ w; have := S.path _ _ _ _ w'; linarith

/-- A closed walk gives an equation. -/
theorem compare_closed {e : V → V → ℝ} {l : V → V → V → ℝ} (S : SizeSystem G e l) {p a b : V} (w : Walk G p a b p) :
    l a p b + l b a p = 0 := by
  have := S.path _ _ _ _ w; rw [S.closed] at this; linarith

/-- **Full rank modulo `p`**: no embedding, if two of the wedges share the middle vertex and one end. -/
theorem full_rank (C : Matrix R Q ℤ) (c : Q → V × V × V) (wc : ∀ j, IsWedge G (c j)) (eq : ∀ r, IsEquation G c (C r))
    (h : (mod p C).rank = Fintype.card Q) {i j : Q} (m : (c i).1 = (c j).1) (s : (c i).2.1 = (c j).2.1)
    (t : (c i).2.2 ≠ (c j).2.2) : ¬∃ x, IsEmbedding G x := by
  rintro ⟨x, hx⟩
  obtain ⟨y, hy⟩ := exists_unit hx
  have S := hy.sizeSystem
  have z := zero_of_rank C h _ (show real C *ᵥ (fun j => _) = 0 from funext fun r => eq r _ _ S)
  have wi := wc i; have wj := wc j
  have a := congrFun z i; have b := congrFun z j
  rw [← m, ← s] at b
  exact S.once _ _ _ _ wi.left wi.right (m ▸ wj.right) wi.ne (s ▸ wj.ne) t ⟨a, b⟩

/-- **The lifted kernel vector**: no embedding, if it is 0 at two such wedges, or has both signs. -/
theorem lifted_kernel (C : Matrix R Q ℤ) (c : Q → V × V × V) (wc : ∀ j, IsWedge G (c j)) (eq : ∀ r, IsEquation G c (C r))
    (h : (mod p C).rank + 1 = Fintype.card Q) (v : Q → ℤ) (hv : C *ᵥ v = 0) (i₀ : Q) (h0 : (v i₀ : ZMod p) ≠ 0)
    {i j : Q} (m : (c i).1 = (c j).1) (s : (c i).2.1 = (c j).2.1) (t : (c i).2.2 ≠ (c j).2.2)
    (test : (v i = 0 ∧ v j = 0) ∨ ∃ k k', 0 < v k ∧ v k' < 0) : ¬∃ x, IsEmbedding G x := by
  rintro ⟨x, hx⟩
  obtain ⟨y, hy⟩ := exists_unit hx
  have S := hy.sizeSystem
  have wi := wc i; have wj := wc j
  have sol := show real C *ᵥ (fun j => Real.log |W (y (c j).2.1) (y (c j).1) (y (c j).2.2)|) = 0 from funext fun r => eq r _ _ S
  have two : (fun j => Real.log |W (y (c j).2.1) (y (c j).1) (y (c j).2.2)|) i = 0 ∧
      (fun j => Real.log |W (y (c j).2.1) (y (c j).1) (y (c j).2.2)|) j = 0 := by
    rcases test with ⟨a, b⟩ | ⟨k, k', a, b⟩
    · exact ⟨lift_zero C h v hv i₀ h0 _ sol a, lift_zero C h v hv i₀ h0 _ sol b⟩
    · have z := lift_mixed C h v hv i₀ h0 _ sol (fun j => S.nonpos _ _ _ (wc j).left (wc j).right (wc j).ne) a b
      exact ⟨congrFun z i, congrFun z j⟩
  obtain ⟨a, b⟩ := two
  beta_reduce at a b
  rw [← m, ← s] at b
  exact S.once _ _ _ _ wi.left wi.right (m ▸ wj.right) wi.ne (s ▸ wj.ne) t ⟨a, b⟩

end PathSigns
