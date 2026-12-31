import StarsApart.Angles

/-!
# Switching off two stars of arbitrary size: main theorems (math-model 056br)  READ THIS

`Stars x X Y T`: `T` is a list of bases, finite or infinite, each through exactly one of the two different rays `X`, `Y`.
`CanSelect x T X Y f`: some set of 1s without a right angle contains `f`, not `X`, not `Y`, and a ray of every base of `T`.
No hypothesis from a computation is used in this file.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace StarsApart

variable {V : Type} {x : V → E} {X Y f g : V} {T : Set (Finset V)} {H U W : E}

/-- In a selection every listed base has exactly one ray with the value 1. -/
theorem exactly_one (hb : ∀ t ∈ T, IsBase x t) {c : Set V} (nr : NoRightAngle x c) (mt : ∀ t ∈ T, ∃ a ∈ t, a ∈ c) :
    ∀ t ∈ T, ∃! a, a ∈ t ∧ a ∈ c := by
  intro t ht
  obtain ⟨a, ha, hc⟩ := mt t ht
  exact ⟨a, ⟨ha, hc⟩, fun b hb' => by by_contra n; exact nr b hb'.2 a hc n (base_orth (hb t ht) hb'.1 ha n)⟩

/-- If no chain of projections ends at a right angle to `f`, then `f` can be selected, and all other 1s can be taken on leaves. -/
theorem selectIn_of (S : Stars x X Y T) (fX : f ≠ X) (fY : f ≠ Y)
    (h : ¬∃ m, 1 ≤ m ∧ HasChain x T X Y f (2 * m) ∧ ⟪x f, chain (x X) (x Y) (x f) (2 * m - 1)⟫_ℝ = 0) : SelectIn x T X Y f := by
  obtain ⟨H, U, W, A⟩ := exists_axes (S.rays.ne_zero X) (S.rays.ne_zero Y) (ray_ne S.rays S.ne)
  refine select_all S A fX fY fun k hk hc h0 => h ?_
  obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.1 hk
  exact ⟨j + 1, by omega, by rwa [show 2 * (j + 1) = 2 * j + 1 + 1 by ring], by rwa [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]⟩

/-! ### Sections 1 and 2: exactly when a ray fails -/

/-- **The exact obstruction.**  For a ray `f` different from `X`, `Y`: `f` cannot be selected with `X = Y = 0` if and only if for some `m ≥ 1` the first
`2m` projections of `f` (onto `X⊥`, `Y⊥`, `X⊥`, …) are leaves of the stars, in bases at `X`, `Y`, `X`, …, and the last one is at a right angle to `f`. -/
theorem fails_iff (S : Stars x X Y T) (fX : f ≠ X) (fY : f ≠ Y) :
    ¬CanSelect x T X Y f ↔ ∃ m, 1 ≤ m ∧ HasChain x T X Y f (2 * m) ∧ ⟪x f, chain (x X) (x Y) (x f) (2 * m - 1)⟫_ℝ = 0 := by
  constructor
  · intro h; by_contra n; exact h (selectIn_of S fX fY n).can
  · rintro ⟨m, hm, hc, h0⟩
    exact not_select S (k := 2 * m - 1) (by rwa [show 2 * m - 1 + 1 = 2 * m by omega]) h0

/-- **Equation (1)**: with `c = f·H`, `s = f·U`, `t = f·V` (`W` here), `p = U·V` the last condition reads `c² + p^(2m-1) s t = 0`. -/
theorem equation (hX : x X ≠ 0) (hY : x Y ≠ 0) (A : Axes (x X) (x Y) H U W) {m : ℕ} (hm : 1 ≤ m) :
    ⟪x f, chain (x X) (x Y) (x f) (2 * m - 1)⟫_ℝ = ⟪x f, H⟫_ℝ ^ 2 + ⟪U, W⟫_ℝ ^ (2 * m - 1) * (⟪x f, U⟫_ℝ * ⟪x f, W⟫_ℝ) :=
  A.chain_inner hX hY (x f) (by rw [Nat.not_even_iff_odd]; exact ⟨m - 1, by omega⟩)

/-- **What a failure needs.**  If `f` fails, then `0 < p < 1`, and there is exactly one `m ≥ 1` with (1); for it `c ≠ 0`, `s t < 0`, and the stars contain
`m` different bases through `X` and `m` different bases through `Y`.  In particular `X` and `Y` are not at a right angle. -/
theorem failure (S : Stars x X Y T) (fX : f ≠ X) (fY : f ≠ Y) (h : ¬CanSelect x T X Y f) (A : Axes (x X) (x Y) H U W) :
    0 < ⟪U, W⟫_ℝ ∧ ⟪U, W⟫_ℝ < 1 ∧ ⟪x f, H⟫_ℝ ≠ 0 ∧ ⟪x f, U⟫_ℝ * ⟪x f, W⟫_ℝ < 0 ∧
    ∃ m, 1 ≤ m ∧ ⟪x f, H⟫_ℝ ^ 2 + ⟪U, W⟫_ℝ ^ (2 * m - 1) * (⟪x f, U⟫_ℝ * ⟪x f, W⟫_ℝ) = 0 ∧
      (∀ m', 1 ≤ m' → ⟪x f, H⟫_ℝ ^ 2 + ⟪U, W⟫_ℝ ^ (2 * m' - 1) * (⟪x f, U⟫_ℝ * ⟪x f, W⟫_ℝ) = 0 → m' = m) ∧
      (∃ F : Finset (Finset V), (F : Set (Finset V)) ⊆ T ∧ F.card = m ∧ ∀ t ∈ F, X ∈ t) ∧
      ∃ F : Finset (Finset V), (F : Set (Finset V)) ⊆ T ∧ F.card = m ∧ ∀ t ∈ F, Y ∈ t := by
  have x0 := S.rays.ne_zero X
  have y0 := S.rays.ne_zero Y
  obtain ⟨m, hm, hc, h0⟩ := (fails_iff S fX fY).1 h
  have p1 := A.lt_one x0 y0 (ray_ne S.rays S.ne)
  have e := h0
  rw [equation x0 y0 A hm] at e
  have odd : ∀ m, 1 ≤ m → ¬Even (2 * m - 1) := fun m hm => by rw [Nat.not_even_iff_odd]; exact ⟨m - 1, by omega⟩
  -- the second projection is a ray, so `p` or `c` is not 0
  have hor : ⟪U, W⟫_ℝ ≠ 0 ∨ ⟪x f, H⟫_ℝ ≠ 0 := by
    by_contra n; push Not at n
    obtain ⟨t, -, -, a, -, r, -, hr⟩ := hc 1 (by omega)
    obtain ⟨h1, h2⟩ := A.chain x0 y0 (x f) 1
    have h3 := chain_perp (f := x f) x0 y0 1
    rw [alt_odd (by decide)] at h2 h3
    rw [n.1, pow_one, zero_mul] at h2
    rw [n.2] at h1
    exact S.rays.ne_zero a (by rw [hr, A.symm.zero y0 h3 h2 h1, smul_zero])
  obtain ⟨p0, c0, q⟩ := numbers S.rays A fX fY hor e (odd m hm)
  have s0 : ⟪x f, U⟫_ℝ ≠ 0 := by intro h; rw [h, zero_mul] at q; exact lt_irrefl _ q
  refine ⟨p0, p1, c0, q, m, hm, e, fun m' hm' e' => ?_, ?_, ?_⟩
  · have := order_unique p0 p1 q e' e; omega
  · simpa [alt] using chain_card S A p0 c0 s0 hc 0 (by norm_num)
  · simpa [alt] using chain_card S A p0 c0 s0 hc 1 (by norm_num)

/-- **All bases of space at once.**  If (1) holds for no `m ≥ 1`, then `f` can be selected for every pair of stars with these centres; the list `T` may
contain every base through exactly one of `X`, `Y`. -/
theorem select_of_no_order (S : Stars x X Y T) (fX : f ≠ X) (fY : f ≠ Y) (A : Axes (x X) (x Y) H U W)
    (h : ∀ m, 1 ≤ m → ⟪x f, H⟫_ℝ ^ 2 + ⟪U, W⟫_ℝ ^ (2 * m - 1) * (⟪x f, U⟫_ℝ * ⟪x f, W⟫_ℝ) ≠ 0) : CanSelect x T X Y f := by
  by_contra n
  obtain ⟨-, -, -, -, m, hm, e, -⟩ := failure S fX fY n A
  exact h m hm e

/-! ### Special positions -/

/-- **`X ⊥ Y`: every ray `f` can be selected.** -/
theorem select_of_perp (S : Stars x X Y T) (fX : f ≠ X) (fY : f ≠ Y) (h : ⟪x X, x Y⟫_ℝ = 0) : CanSelect x T X Y f := by
  by_contra n
  obtain ⟨H, U, W, A⟩ := exists_axes (S.rays.ne_zero X) (S.rays.ne_zero Y) (ray_ne S.rays S.ne)
  have := (failure S fX fY n A).1
  rw [A.cos (S.rays.ne_zero X) (S.rays.ne_zero Y), h, abs_zero, zero_div] at this
  exact lt_irrefl _ this

/-- **A ray at a right angle to a centre can always be selected**; in particular any single leaf can be prescribed (section 1). -/
theorem select_in_plane (S : Stars x X Y T) (fX : f ≠ X) (fY : f ≠ Y) (h : ⟪x f, x X⟫_ℝ = 0 ∨ ⟪x f, x Y⟫_ℝ = 0) : CanSelect x T X Y f := by
  by_contra n
  obtain ⟨H, U, W, A⟩ := exists_axes (S.rays.ne_zero X) (S.rays.ne_zero Y) (ray_ne S.rays S.ne)
  obtain ⟨p0, -, -, q, -⟩ := failure S fX fY n A
  rcases h with h | h
  · rw [A.wX (S.rays.ne_zero X) h] at q
    nlinarith [mul_nonneg p0.le (mul_self_nonneg ⟪x f, U⟫_ℝ)]
  · rw [A.uY (S.rays.ne_zero Y) h] at q
    nlinarith [mul_nonneg p0.le (mul_self_nonneg ⟪x f, W⟫_ℝ)]

/-- Any single leaf can be prescribed at 1. -/
theorem prescribe_leaf (S : Stars x X Y T) (h : Leaf T X Y f) : CanSelect x T X Y f := by
  have hn := h.choose_spec.2.2
  refine select_in_plane S hn.1 hn.2 ?_
  rcases (S.leaf_iff f).1 h with h | h
  exacts [Or.inl (S.leaf_perp h), Or.inr (S.symm.leaf_perp h)]

/-- **A failing `f` hits a leaf at `X` and a leaf at `Y`** (section 1). -/
theorem failure_hits (S : Stars x X Y T) (fX : f ≠ X) (fY : f ≠ Y) (h : ¬CanSelect x T X Y f) :
    (∃ a, LeafAt T X a ∧ ⟪x f, x a⟫_ℝ = 0) ∧ ∃ b, LeafAt T Y b ∧ ⟪x f, x b⟫_ℝ = 0 := by
  obtain ⟨m, hm, hc, h0⟩ := (fails_iff S fX fY).1 h
  have leaf : ∀ k < 2 * m, ∃ a, (∃ t ∈ T, alt X Y k ∈ t ∧ a ∈ t ∧ a ≠ alt X Y k) ∧ ∃ r : ℝ, r ≠ 0 ∧ x a = r • chain (x X) (x Y) (x f) k := by
    intro k hk
    obtain ⟨t, ht, hZ, a, ha, r, r0, hr⟩ := hc k hk
    refine ⟨a, ⟨t, ht, hZ, ha, fun e => ?_⟩, r, r0, hr⟩
    have h1 := chain_perp (f := x f) (S.rays.ne_zero X) (S.rays.ne_zero Y) k
    have h2 : alt (x X) (x Y) k = x (alt X Y k) := by unfold alt; split_ifs <;> rfl
    have h3 : ⟪x a, x (alt X Y k)⟫_ℝ = 0 := by rw [hr, real_inner_smul_left, ← h2, h1, mul_zero]
    rw [e] at h3
    exact S.rays.ne_zero _ (inner_self_eq_zero.1 h3)
  constructor
  · obtain ⟨a, la, r, r0, hr⟩ := leaf 0 (by omega)
    rw [alt_even (by decide)] at la
    obtain ⟨b, lb, o, -⟩ := S.mate la
    refine ⟨b, lb, ?_⟩
    rw [hr, real_inner_smul_left, chain, flat_inner _ (sy (S.leaf_perp lb))] at o
    exact (mul_eq_zero.1 o).resolve_left r0
  · obtain ⟨a, la, r, r0, hr⟩ := leaf (2 * m - 1) (by omega)
    rw [alt_odd (by rw [Nat.not_even_iff_odd]; exact ⟨m - 1, by omega⟩)] at la
    exact ⟨a, la, by rw [hr, real_inner_smul_right, h0, mul_zero]⟩

/-! ### Section 3: the separation bound -/

/-- **A failing ray lies strictly within half the angle of `X` and `Y` from their acute bisector.** -/
theorem within_half (S : Stars x X Y T) (fX : f ≠ X) (fY : f ≠ Y) (h : ¬CanSelect x T X Y f) :
    rayAngle (x f) (bisector (x X) (x Y)) < rayAngle (x X) (x Y) / 2 := by
  obtain ⟨H, U, W, A⟩ := exists_axes (S.rays.ne_zero X) (S.rays.ne_zero Y) (ray_ne S.rays S.ne)
  obtain ⟨p0, p1, c0, -, m, -, e, -⟩ := failure S fX fY h A
  exact half_of_eq (S.rays.ne_zero X) (S.rays.ne_zero Y) A p0 p1 c0 e

/-- **The theorem.**  Two stars of any size with centres `X`, `Y`, no base through both.  If the angle of the rays `f`, `g` (both different from `X` and
`Y`) is at least the angle of `X` and `Y`, then `f` or `g` can be selected with `X = Y = 0`. -/
theorem select_one (S : Stars x X Y T) (fX : f ≠ X) (fY : f ≠ Y) (gX : g ≠ X) (gY : g ≠ Y) (h : rayAngle (x X) (x Y) ≤ rayAngle (x f) (x g)) :
    CanSelect x T X Y f ∨ CanSelect x T X Y g := by
  by_contra n
  push Not at n
  have h1 := within_half S fX fY n.1
  have h2 := within_half S gX gY n.2
  have h3 := rayAngle_triangle (x f) (bisector (x X) (x Y)) (x g)
  rw [rayAngle_comm (bisector _ _) (x g)] at h3
  linarith

/-- The form used below: of two rays at a right angle one can be selected, with all other 1s on leaves. -/
theorem selectIn_one (S : Stars x X Y T) (fX : f ≠ X) (fY : f ≠ Y) (gX : g ≠ X) (gY : g ≠ Y) (h : ⟪x f, x g⟫_ℝ = 0) :
    SelectIn x T X Y f ∨ SelectIn x T X Y g := by
  have h' : rayAngle (x X) (x Y) ≤ rayAngle (x f) (x g) := by rw [rayAngle_orth h]; exact rayAngle_le _ _
  rcases select_one S fX fY gX gY h' with k | k
  · exact Or.inl (selectIn_of S fX fY fun n => (fails_iff S fX fY).2 n k)
  · exact Or.inr (selectIn_of S gX gY fun n => (fails_iff S gX gY).2 n k)

/-- **One further base `B`** (not through `X` or `Y`): at most one ray of `B` fails. -/
theorem further_base (S : Stars x X Y T) {B : Finset V} (hB : IsBase x B) (hX : X ∉ B) (hY : Y ∉ B) (hf : f ∈ B) (hg : g ∈ B)
    (nf : ¬CanSelect x T X Y f) (ng : ¬CanSelect x T X Y g) : f = g := by
  by_contra n
  have hn : ∀ {a}, a ∈ B → a ≠ X ∧ a ≠ Y := fun h => ⟨fun e => hX (e ▸ h), fun e => hY (e ▸ h)⟩
  rcases selectIn_one S (hn hf).1 (hn hf).2 (hn hg).1 (hn hg).2 (base_orth hB hf hg n) with h | h
  exacts [nf h.can, ng h.can]

/-- **Extending an independent choice `I`** over the two stars and a further base `B`, with `X = Y = 0`: it is enough that no ray of `I` is at a right angle
to a leaf, that `I` does not contain `X` or `Y`, and that two rays of `B` are at a right angle to no ray of `I`.  (The rays of `I` may be at a right angle to
`X` or `Y`.) -/
theorem extend (S : Stars x X Y T) {I : Set V} (hI : NoRightAngle x I) (IX : X ∉ I) (IY : Y ∉ I) (hit : ∀ i ∈ I, ∀ a, Leaf T X Y a → ⟪x i, x a⟫_ℝ ≠ 0)
    {B : Finset V} (hB : IsBase x B) (hX : X ∉ B) (hY : Y ∉ B) (hf : f ∈ B) (hg : g ∈ B) (hfg : f ≠ g)
    (If : ∀ i ∈ I, ⟪x i, x f⟫_ℝ ≠ 0) (Ig : ∀ i ∈ I, ⟪x i, x g⟫_ℝ ≠ 0) :
    ∃ c : Set V, NoRightAngle x c ∧ I ⊆ c ∧ X ∉ c ∧ Y ∉ c ∧ (∀ t ∈ T, ∃ a ∈ t, a ∈ c) ∧ ∃ a ∈ B, a ∈ c := by
  have hn : ∀ {a}, a ∈ B → a ≠ X ∧ a ≠ Y := fun h => ⟨fun e => hX (e ▸ h), fun e => hY (e ▸ h)⟩
  have main : ∀ {b}, b ∈ B → (∀ i ∈ I, ⟪x i, x b⟫_ℝ ≠ 0) → SelectIn x T X Y b →
      ∃ c : Set V, NoRightAngle x c ∧ I ⊆ c ∧ X ∉ c ∧ Y ∉ c ∧ (∀ t ∈ T, ∃ a ∈ t, a ∈ c) ∧ ∃ a ∈ B, a ∈ c := by
    rintro b hb Ib ⟨c, nr, bc, cX, cY, mt, only⟩
    have cross : ∀ i ∈ I, ∀ a ∈ c, ⟪x i, x a⟫_ℝ ≠ 0 := by
      intro i hi a ha
      rcases only a ha with rfl | h
      exacts [Ib i hi, hit i hi a h]
    refine ⟨I ∪ c, ?_, Set.subset_union_left, ?_, ?_, ?_, b, hb, Or.inr bc⟩
    · rintro a (ha | ha) d (hd | hd) n
      exacts [hI a ha d hd n, cross a ha d hd, fun e => cross d hd a ha (sy e), nr a ha d hd n]
    · rintro (h | h); exacts [IX h, cX h]
    · rintro (h | h); exacts [IY h, cY h]
    · intro t ht; obtain ⟨a, ha, h⟩ := mt t ht; exact ⟨a, ha, Or.inr h⟩
  rcases selectIn_one S (hn hf).1 (hn hf).2 (hn hg).1 (hn hg).2 (base_orth hB hf hg hfg) with h | h
  exacts [main hf If h, main hg Ig h]

end StarsApart
