import CubicCurve.Curve
import CubicCurve.Model
import Smallest.Reduction

/-!
# Main theorems

* `no_two_perpendicular`, `one_in_every_zero_frame` (067f): one selection of rays of `H` obeys both
  rules, for every choice of four positive weights.
* `weights_of_petersen` (067e): a cubic whose special directions contain a Petersen graph is a
  four-point probability space.
* `cubic_selection`, `not_ks`: hence no Kochen-Specker system has all its bases among the zero
  frames of such a cubic.
-/

open scoped InnerProductSpace
open TriangleRules (E IsKS)

namespace CubicCurve

variable {p : Fin 4 → ℝ}

/-- **067f, first rule.**  Two selected rays are never perpendicular. -/
theorem no_two_perpendicular (hp : IsWeight p) {f g : Fin 4 → ℝ} (hf : mean p f = 0)
    (hg : mean p g = 0) (sf : Selected p 0 f) (sg : Selected p 0 g) : mean p (f * g) ≠ 0 :=
  pair_rule hp hf hg sf sg

/-- An orthogonal basis with `E(fgh) = 0` as a zero frame. -/
theorem IsBase.zeroFrame {f g h : Fin 4 → ℝ} (b : IsBase p f g h) (z : mean p (f * g * h) = 0) :
    ZeroFrame p ![f, g, h] where
  card := by simp
  ne_zero a := by fin_cases a; exacts [b.ne_zero.1, b.ne_zero.2.1, b.ne_zero.2.2]
  mean_zero a := by fin_cases a; exacts [b.mean_zero.1, b.mean_zero.2.1, b.mean_zero.2.2]
  orth i j hij := by
    have o1 := b.orth.1
    have o2 := b.orth.2.1
    have o3 := b.orth.2.2
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | assumption
      | (rwa [mul_comm])
  zero i j k ij ik jk := by
    have z' : ∀ u : Fin 4 → ℝ, u = f * g * h → mean p u = 0 := fun u hu => by rw [hu, z]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first
      | exact absurd rfl ij
      | exact absurd rfl ik
      | exact absurd rfl jk
      | (apply z'; simp; done)
      | (apply z'; simp; ring)

/-- **067f, second rule.**  Every orthogonal basis `f, g, h` of `H` with `E(fgh) = 0` contains
exactly one selected ray. -/
theorem one_in_every_zero_frame (hp : IsWeight p) {f g h : Fin 4 → ℝ} (b : IsBase p f g h)
    (z : mean p (f * g * h) = 0) :
    (Selected p 0 f ∧ ¬Selected p 0 g ∧ ¬Selected p 0 h) ∨
    (¬Selected p 0 f ∧ Selected p 0 g ∧ ¬Selected p 0 h) ∨
    (¬Selected p 0 f ∧ ¬Selected p 0 g ∧ Selected p 0 h) := by
  have fg : Selected p 0 f → Selected p 0 g → False := fun s t =>
    no_two_perpendicular hp b.mean_zero.1 b.mean_zero.2.1 s t b.orth.1
  have fh : Selected p 0 f → Selected p 0 h → False := fun s t =>
    no_two_perpendicular hp b.mean_zero.1 b.mean_zero.2.2 s t b.orth.2.1
  have gh : Selected p 0 g → Selected p 0 h → False := fun s t =>
    no_two_perpendicular hp b.mean_zero.2.1 b.mean_zero.2.2 s t b.orth.2.2
  obtain ⟨a, ha⟩ := (b.zeroFrame z).exists_selected hp 0
  fin_cases a
  · exact Or.inl ⟨ha, fg ha, fh ha⟩
  · exact Or.inr (Or.inl ⟨fun s => fg s ha, ha, gh ha⟩)
  · exact Or.inr (Or.inr ⟨fun s => fh s ha, fun s => gh s ha, ha⟩)

/-- A harmonic cubic that is not 0 does not vanish on every orthogonal frame. -/
theorem IsHarmonic.exists_frame {C : E → E → E → ℝ} (hC : IsCubic C) (hh : IsHarmonic C)
    (h0 : ∃ x y z, C x y z ≠ 0) :
    ∃ x y z, ⟪x, y⟫_ℝ = 0 ∧ ⟪x, z⟫_ℝ = 0 ∧ ⟪y, z⟫_ℝ = 0 ∧ C x y z ≠ 0 := by
  by_contra hn
  push Not at hn
  set a : E := EuclideanSpace.single 0 1 with ha
  set b : E := EuclideanSpace.single 1 1 with hb
  set c : E := EuclideanSpace.single 2 1 with hc
  have t : ∀ z, C a a z + C b b z + C c c z = 0 := fun z => by
    have := hh z; rwa [Fin.sum_univ_three] at this
  have o : ∀ s0 s1 s2 t0 t1 t2 u0 u1 u2 : ℝ, s0 * t0 + s1 * t1 + s2 * t2 = 0 →
      s0 * u0 + s1 * u1 + s2 * u2 = 0 → t0 * u0 + t1 * u1 + t2 * u2 = 0 →
      C (s0 • a + s1 • b + s2 • c) (t0 • a + t1 • b + t2 • c) (u0 • a + u1 • b + u2 • c) = 0 := by
    intro s0 s1 s2 t0 t1 t2 u0 u1 u2 h1 h2 h3
    apply hn
    · rw [ip]; simpa [ha, hb, hc] using h1
    · rw [ip]; simpa [ha, hb, hc] using h2
    · rw [ip]; simpa [ha, hb, hc] using h3
  have s1 : C a b a = C a a b := hC.swap' _ _ _
  have s2 : C b a a = C a a b := by rw [hC.swap, s1]
  have s3 : C a c a = C a a c := hC.swap' _ _ _
  have s4 : C c a a = C a a c := by rw [hC.swap, s3]
  have s5 : C b a b = C a b b := hC.swap _ _ _
  have s6 : C b b a = C a b b := by rw [hC.swap', s5]
  have s7 : C b c b = C b b c := hC.swap' _ _ _
  have s8 : C c b b = C b b c := by rw [hC.swap, s7]
  have s9 : C c a c = C a c c := hC.swap _ _ _
  have s10 : C c c a = C a c c := by rw [hC.swap', s9]
  have s11 : C c b c = C b c c := hC.swap _ _ _
  have s12 : C c c b = C b c c := by rw [hC.swap', s11]
  have s13 : C a c b = C a b c := hC.swap' _ _ _
  have s14 : C b a c = C a b c := hC.swap _ _ _
  have s15 : C b c a = C a b c := by rw [hC.swap', s14]
  have s16 : C c a b = C a b c := by rw [hC.swap, s13]
  have s17 : C c b a = C a b c := by rw [hC.swap', s16]
  have ta := t a
  have tb := t b
  have tc := t c
  have q0 := o 1 0 0 0 1 0 0 0 1 (by ring) (by ring) (by ring)
  have q1 := o 1 0 0 0 1 1 0 1 (-1) (by ring) (by ring) (by ring)
  have q2 := o 0 1 0 1 0 1 1 0 (-1) (by ring) (by ring) (by ring)
  have q3 := o 0 0 1 1 1 0 1 (-1) 0 (by ring) (by ring) (by ring)
  have q4 := o 1 1 0 1 (-1) 1 1 (-1) (-2) (by ring) (by ring) (by ring)
  have q5 := o 1 (-1) 0 1 1 1 1 1 (-2) (by ring) (by ring) (by ring)
  have q6 := o 0 1 1 1 1 (-1) (-2) 1 (-1) (by ring) (by ring) (by ring)
  simp only [hC.add, hC.add2, hC.add3, hC.smul, hC.smul2, hC.smul3, s1, s2, s3, s4, s5, s6, s7, s8,
    s9, s10, s11, s12, s13, s14, s15, s16, s17] at q0 q1 q2 q3 q4 q5 q6 ta tb tc
  have ex : ∀ x : E, x = x 0 • a + x 1 • b + x 2 • c := by
    intro x; ext i; fin_cases i <;> simp [ha, hb, hc]
  obtain ⟨x, y, z, hxyz⟩ := h0
  apply hxyz
  have z0 : C a b c = 0 := by linarith
  have z1 : C a b b = 0 := by linarith
  have z2 : C a c c = 0 := by linarith
  have z3 : C a a a = 0 := by linarith
  have z4 : C a a b = 0 := by linarith
  have z5 : C b c c = 0 := by linarith
  have z6 : C b b b = 0 := by linarith
  have z7 : C a a c = 0 := by linarith
  have z8 : C b b c = 0 := by linarith
  have z9 : C c c c = 0 := by linarith
  rw [ex x, ex y, ex z]
  simp only [hC.add, hC.add2, hC.add3, hC.smul, hC.smul2, hC.smul3, s1, s2, s3, s4, s5, s6, s7, s8,
    s9, s10, s11, s12, s13, s14, s15, s16, s17, z0, z1, z2, z3, z4, z5, z6, z7, z8, z9]
  ring

variable {C : E → E → E → ℝ} {v : Finset (Fin 5) → E}

/-- **067e.**  Let `C` be a harmonic cubic, not 0, with ten special directions `v S` whose
perpendicularity graph is the Petersen graph.  Then there are four positive weights with sum one and
an isometry `Φ` of ℝ³ onto `H` such that, for a suitable numbering `L` of the five symbols,
`v {L 0, L (i+1)}` becomes the ray `Aᵢ` and `v {L (i+1), L (j+1)}` the ray `Bᵢⱼ`, and an orthogonal
frame is a zero frame of `C` if and only if `E(fgh) = 0`. -/
theorem weights_of_petersen (hC : IsCubic C) (hh : IsHarmonic C) (h0 : ∃ x y z, C x y z ≠ 0)
    (hv : IsPetersen v) (hs : ∀ S : Finset (Fin 5), S.card = 2 → Special C (v S)) :
    ∃ (p : Fin 4 → ℝ) (Φ : E →ₗ[ℝ] (Fin 4 → ℝ)) (L : Fin 5 → Fin 5), IsModel p Φ ∧
      Function.Injective L ∧
      (∀ i : Fin 4, ∃ r : ℝ, r ≠ 0 ∧ Φ (v {L 0, L i.succ}) = r • rayA p i) ∧
      (∀ i j : Fin 4, i ≠ j → ∃ r : ℝ, r ≠ 0 ∧ Φ (v {L i.succ, L j.succ}) = r • rayB p i j) ∧
      ∀ x y z, ⟪x, y⟫_ℝ = 0 → ⟪x, z⟫_ℝ = 0 → ⟪y, z⟫_ℝ = 0 →
        (C x y z = 0 ↔ mean p (Φ x * Φ y * Φ z) = 0) := by
  obtain ⟨L, hL, c, hc, hq⟩ := hv.exists_quad
  set A : Fin 4 → E := fun i => c i • star v L i with hA
  have hm := isModel hq
  have hw := hm.weight
  have s := Fin.succ_injective 4
  have z : ∀ k : Fin 4, L 0 ≠ L k.succ := fun k => hL.ne (Fin.succ_ne_zero k).symm
  have sp : ∀ i : Fin 3, Special C (A i.succ) := by
    intro i y w h1 h2 h3
    rw [hA] at h1 h2 ⊢
    simp only [inner_smul_left, RCLike.conj_to_real] at h1 h2
    rw [hC.smul, star, hs _ (Finset.card_pair (z _)) y w ((mul_eq_zero.1 h1).resolve_left (hc _))
      ((mul_eq_zero.1 h2).resolve_left (hc _)) h3, mul_zero]
  refine ⟨wt A, coord A, L, hm, hL, fun i => ⟨(c i)⁻¹, inv_ne_zero (hc i), ?_⟩, fun i j hij => ?_, ?_⟩
  · rw [← coord_A hq i, ← map_smul, hA]
    simp only [smul_smul, inv_mul_cancel₀ (hc i), one_smul]; rfl
  · -- the function vanishes at the two other points and has mean zero
    set f := coord A (v {L i.succ, L j.succ}) with hf
    have f0 : ∀ k, k ≠ i → k ≠ j → f k = 0 := by
      intro k ki kj
      rw [hf, coord_apply, hA]
      simp only [star, inner_smul_left]
      rw [hv.perp (z k) (hL.ne (s.ne hij)) (z i) (z j) (hL.ne (s.ne ki)) (hL.ne (s.ne kj)),
        mul_zero]
    have fne : f ≠ 0 := hm.inj (hv.ne_zero (hL.ne (s.ne hij)))
    have fm := hm.mean_zero (v {L i.succ, L j.succ})
    rw [← hf, mean, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_eq_single j] at fm
    rotate_left
    · intro k hk kj
      rw [f0 k (Finset.ne_of_mem_erase hk) kj, mul_zero]
    · exact fun hj => absurd (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩) hj
    have pi0 := (hw.pos i).ne'
    have pj0 := (hw.pos j).ne'
    refine ⟨wt A i * f i, ?_, ?_⟩
    · intro e
      have fi := (mul_eq_zero.1 e).resolve_left pi0
      rw [e, zero_add] at fm
      have fj := (mul_eq_zero.1 fm).resolve_left pj0
      apply fne
      funext k
      by_cases ki : k = i
      · rw [ki, fi]; rfl
      by_cases kj : k = j
      · rw [kj, fj]; rfl
      · exact f0 k ki kj
    · funext m
      simp only [rayB, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply]
      by_cases mi : m = i
      · subst mi; simp [hij]; field_simp
      by_cases mj : m = j
      · subst mj; simp [hij.symm]; field_simp; linarith
      · simp [mi, mj, f0 m mi mj]
  · obtain ⟨r, hr⟩ := proportional hq hC sp
    obtain ⟨x0, y0, z0, h1, h2, h3, h4⟩ := hh.exists_frame hC h0
    have r0 : r ≠ 0 := by
      rintro rfl
      exact h4 (by rw [hr _ _ _ h1 h2 h3, zero_mul])
    intro x y w h1 h2 h3
    rw [hr _ _ _ h1 h2 h3, mul_eq_zero, or_iff_right r0]
    rfl

/-- **A selection for the zero frames of the cubic.**  There is one set `S` of rays of ℝ³ (a
condition on vectors that does not change under scaling) without two perpendicular members that
contains exactly one axis of every orthogonal frame on which `C` vanishes. -/
theorem cubic_selection (hC : IsCubic C) (hh : IsHarmonic C) (h0 : ∃ x y z, C x y z ≠ 0)
    (hv : IsPetersen v) (hs : ∀ S : Finset (Fin 5), S.card = 2 → Special C (v S)) :
    ∃ S : Set E, (∀ (r : ℝ) x, r ≠ 0 → (r • x ∈ S ↔ x ∈ S)) ∧
      (∀ x ∈ S, ∀ y ∈ S, ⟪x, y⟫_ℝ ≠ 0) ∧
      ∀ x y z, x ≠ 0 → y ≠ 0 → z ≠ 0 → ⟪x, y⟫_ℝ = 0 → ⟪x, z⟫_ℝ = 0 → ⟪y, z⟫_ℝ = 0 → C x y z = 0 →
        (x ∈ S ∧ y ∉ S ∧ z ∉ S) ∨ (x ∉ S ∧ y ∈ S ∧ z ∉ S) ∨ (x ∉ S ∧ y ∉ S ∧ z ∈ S) := by
  obtain ⟨p, Φ, L, hm, -, -, -, hiff⟩ := weights_of_petersen hC hh h0 hv hs
  refine ⟨{x | Selected p 0 (Φ x)}, fun r x hr => ?_, fun x hx y hy => ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq, map_smul]
    exact selected_smul hr
  · rw [← hm.isometry]
    exact no_two_perpendicular hm.weight (hm.mean_zero x) (hm.mean_zero y) hx hy
  · intro x y z hx hy hz xy xz yz hz0
    exact one_in_every_zero_frame hm.weight (hm.isBase hx hy hz xy xz yz) ((hiff x y z xy xz yz).1 hz0)

/-- **No Kochen-Specker system, finite or infinite, has all its bases among the zero frames of a
cubic whose special directions contain a Petersen graph.** -/
theorem not_ks (hC : IsCubic C) (hh : IsHarmonic C) (h0 : ∃ x y z, C x y z ≠ 0)
    (hv : IsPetersen v) (hs : ∀ S : Finset (Fin 5), S.card = 2 → Special C (v S))
    {V : Type} {x : V → E} (hx : IsKS x) :
    ∃ a b c, ⟪x a, x b⟫_ℝ = 0 ∧ ⟪x a, x c⟫_ℝ = 0 ∧ ⟪x b, x c⟫_ℝ = 0 ∧ C (x a) (x b) (x c) ≠ 0 := by
  obtain ⟨S, -, h2, h3⟩ := cubic_selection hC hh h0 hv hs
  obtain ⟨a, b, c, -, -, -, ab, ac, bc, na, nb, nc⟩ := hx.uncolourable {i | x i ∈ S}
    fun i hi j hj _ => h2 _ hi _ hj
  refine ⟨a, b, c, ab, ac, bc, fun e => ?_⟩
  rcases h3 _ _ _ (hx.ne_zero a) (hx.ne_zero b) (hx.ne_zero c) ab ac bc e with q | q | q
  · exact na q.1
  · exact nb q.2.1
  · exact nc q.2.2

/-- The special directions of `C` are then exactly the ten given ones. -/
theorem special_exactly_ten (hC : IsCubic C) (hh : IsHarmonic C) (h0 : ∃ x y z, C x y z ≠ 0)
    (hv : IsPetersen v) (hs : ∀ S : Finset (Fin 5), S.card = 2 → Special C (v S)) {x : E}
    (hx : x ≠ 0) (sx : Special C x) :
    ∃ S : Finset (Fin 5), S.card = 2 ∧ ∃ r : ℝ, x = r • v S := by
  obtain ⟨p, Φ, L, hm, hL, hA, hB, hiff⟩ := weights_of_petersen hC hh h0 hv hs
  have sx' : Special (mc p Φ) x := fun y z h1 h2 h3 => (hiff x y z h1 h2 h3).1 (sx y z h1 h2 h3)
  have fin : ∀ S : Finset (Fin 5), S.card = 2 → ∀ (f : Fin 4 → ℝ) (r s : ℝ), s ≠ 0 →
      Φ x = r • f → Φ (v S) = s • f → ∃ S : Finset (Fin 5), S.card = 2 ∧ ∃ r : ℝ, x = r • v S := by
    intro S hS f r s hs0 h1 h2
    refine ⟨S, hS, r / s, ?_⟩
    by_contra hne
    refine hm.inj (sub_ne_zero.2 hne) ?_
    rw [map_sub, map_smul, h1, h2, smul_smul, div_mul_cancel₀ _ hs0, sub_self]
  rcases (hm.special_iff hx).1 sx' with ⟨i, r, -, e⟩ | ⟨i, j, hij, r, -, e⟩
  · obtain ⟨s, s0, e'⟩ := hA i
    exact fin _ (Finset.card_pair (hL.ne (Fin.succ_ne_zero i).symm)) _ r s s0 e e'
  · obtain ⟨s, s0, e'⟩ := hB i j hij
    exact fin _ (Finset.card_pair (hL.ne ((Fin.succ_injective 4).ne hij))) _ r s s0 e e'

end CubicCurve
