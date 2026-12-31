import StarsApart.Main
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Every order occurs, and the separation bound is sharp (sections 2 and 3)

The rays are here all lines of space: `Line`, with a vector `vec l` on every line.
-/

open scoped InnerProductSpace LinearAlgebra.Projectivization
open TriangleRules Exchange Cutting

namespace StarsApart

/-- All lines through the origin of ℝ³. -/
abbrev Line : Type := ℙ ℝ E

/-- A nonzero vector on each line. -/
noncomputable def vec (l : Line) : E := l.rep

theorem rays_all : IsRays vec := by
  refine ⟨fun l => l.rep_nonzero, fun a b hab r hr => hab ?_⟩
  have hr' : b.rep = r • a.rep := hr
  have r0 : r ≠ 0 := by rintro rfl; exact b.rep_nonzero (by rw [hr', zero_smul])
  rw [← a.mk_rep, ← b.mk_rep, Projectivization.mk_eq_mk_iff']
  exact ⟨r⁻¹, by rw [hr', smul_smul, inv_mul_cancel₀ r0, one_smul]⟩

theorem vec_mk {v : E} (hv : v ≠ 0) : ∃ r : ℝ, r ≠ 0 ∧ vec (Projectivization.mk ℝ v hv) = r • v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v hv
  exact ⟨a, a.ne_zero, ha.symm⟩

theorem mem_ne {a b : Line} (h : ⟪vec a, vec b⟫_ℝ = 0) : a ≠ b := by rintro rfl; exact a.rep_nonzero (inner_self_eq_zero.1 h)

/-- The base through `Z` and a perpendicular vector `v`. -/
theorem exists_base (Z : Line) {v : E} (hv : v ≠ 0) (h : ⟪v, vec Z⟫_ℝ = 0) :
    ∃ t : Finset Line, IsBase vec t ∧ Z ∈ t ∧ ∃ a ∈ t, ∃ r : ℝ, r ≠ 0 ∧ vec a = r • v := by
  classical
  have z0 : vec Z ≠ 0 := Z.rep_nonzero
  obtain ⟨n, n0, n1, n2⟩ := TypeCosts.exists_normal (u := vec Z) (v := v) z0 (by
    rintro r rfl; rw [real_inner_smul_left] at h
    rcases mul_eq_zero.1 h with k | k
    · exact hv (by rw [k, zero_smul])
    · exact z0 (inner_self_eq_zero.1 k))
  obtain ⟨r, r0, hr⟩ := vec_mk hv
  obtain ⟨q, q0, hq⟩ := vec_mk n0
  have o1 : ⟪vec Z, vec (Projectivization.mk ℝ v hv)⟫_ℝ = 0 := by rw [hr, real_inner_smul_right, sy h, mul_zero]
  have o2 : ⟪vec Z, vec (Projectivization.mk ℝ n n0)⟫_ℝ = 0 := by rw [hq, real_inner_smul_right, sy n1, mul_zero]
  have o3 : ⟪vec (Projectivization.mk ℝ v hv), vec (Projectivization.mk ℝ n n0)⟫_ℝ = 0 := by
    rw [hr, hq, real_inner_smul_left, real_inner_smul_right, sy n2, mul_zero, mul_zero]
  refine ⟨{Z, Projectivization.mk ℝ v hv, Projectivization.mk ℝ n n0}, ?_, by simp, _, by simp, r, r0, hr⟩
  exact SimpleGraph.is3Clique_iff.2 ⟨_, _, _, ⟨mem_ne o1, o1⟩, ⟨mem_ne o2, o2⟩, ⟨mem_ne o3, o3⟩, rfl⟩

theorem CanSelect.mono {V : Type} {x : V → E} {X Y f : V} {T T' : Set (Finset V)} (h : T ⊆ T') (k : CanSelect x T' X Y f) : CanSelect x T X Y f := by
  obtain ⟨c, h1, h2, h3, h4, h5⟩ := k; exact ⟨c, h1, h2, h3, h4, fun t ht => h5 t (h ht)⟩

/-- What is needed of a list to be two disjoint stars that avoid `f`: every base goes through exactly one centre, and no leaf is at a right angle to both
centres. -/
structure Clean (X Y f : Line) (T : Finset (Finset Line)) : Prop where
  stars : Stars vec X Y (T : Set (Finset Line))
  leaf : ∀ a, Leaf (T : Set (Finset Line)) X Y a → ¬(⟪vec a, vec X⟫_ℝ = 0 ∧ ⟪vec a, vec Y⟫_ℝ = 0)
  out : ∀ t ∈ T, f ∉ t

/-- A base at `X` and a base at `Y` have no common ray. -/
theorem Clean.disjoint {X Y f : Line} {T : Finset (Finset Line)} (C : Clean X Y f T) {s t : Finset Line} (hs : s ∈ T) (ht : t ∈ T) (hX : X ∈ s)
    (hY : Y ∈ t) : Disjoint s t := by
  rw [Finset.disjoint_left]
  intro a ha hb
  have n1 : a ≠ X := fun e => C.stars.notBoth t ht ⟨e ▸ hb, hY⟩
  have n2 : a ≠ Y := fun e => C.stars.notBoth s hs ⟨hX, e ▸ ha⟩
  exact C.leaf a ⟨s, hs, ha, n1, n2⟩ ⟨base_orth (C.stars.base s hs) ha hX n1, base_orth (C.stars.base t ht) hb hY n2⟩

variable {X Y f : Line} {H U W : E}

/-- **Every solution of (1) is a failure of two stars with `m` bases each** (section 2, converse).  `X`, `Y`, `f` are three different rays, `X` and `Y` not at
a right angle, and (1) holds for `m ≥ 1`.  Then there are `m` bases through `X` and `m` bases through `Y`, those at `X` disjoint from those at `Y`, none
containing `f`, such that `f` cannot be selected with `X = Y = 0`. -/
theorem realised (hXY : X ≠ Y) (fX : f ≠ X) (fY : f ≠ Y) (A : Axes (vec X) (vec Y) H U W) (p0 : 0 < ⟪U, W⟫_ℝ) {m : ℕ} (hm : 1 ≤ m)
    (e : ⟪vec f, H⟫_ℝ ^ 2 + ⟪U, W⟫_ℝ ^ (2 * m - 1) * (⟪vec f, U⟫_ℝ * ⟪vec f, W⟫_ℝ) = 0) :
    ∃ TX TY : Finset (Finset Line), TX.card = m ∧ TY.card = m ∧ (∀ t ∈ TX, IsBase vec t ∧ X ∈ t) ∧ (∀ t ∈ TY, IsBase vec t ∧ Y ∈ t) ∧
      (∀ s ∈ TX, ∀ t ∈ TY, Disjoint s t) ∧ (∀ t ∈ TX, f ∉ t) ∧ (∀ t ∈ TY, f ∉ t) ∧
      ¬CanSelect vec ((TX : Set (Finset Line)) ∪ TY) X Y f ∧ ∃ T, Clean X Y f T ∧ (T : Set (Finset Line)) = (TX : Set (Finset Line)) ∪ TY := by
  classical
  have x0 : vec X ≠ 0 := X.rep_nonzero
  have y0 : vec Y ≠ 0 := Y.rep_nonzero
  have hk : ¬Even (2 * m - 1) := by rw [Nat.not_even_iff_odd]; exact ⟨m - 1, by omega⟩
  obtain ⟨-, c0, q⟩ := numbers rays_all A fX fY (Or.inl p0.ne') e hk
  have p1 := A.lt_one x0 y0 (ray_ne rays_all hXY)
  have s0 : ⟪vec f, U⟫_ℝ ≠ 0 := by intro h; rw [h, zero_mul] at q; exact lt_irrefl _ q
  have ea : ∀ k, alt (vec X) (vec Y) k = vec (alt X Y k) := fun k => by unfold alt; split_ifs <;> rfl
  have hXY0 : ⟪vec X, vec Y⟫_ℝ ≠ 0 := by
    intro h; rw [A.cos x0 y0, h, abs_zero, zero_div] at p0; exact lt_irrefl _ p0
  -- a vector perpendicular to both centres has no `U`- and no `W`-coordinate
  have both : ∀ v : E, ⟪v, vec X⟫_ℝ = 0 → ⟪v, vec Y⟫_ℝ = 0 → ⟪v, U⟫_ℝ = 0 ∧ ⟪v, W⟫_ℝ = 0 := by
    intro v h1 h2
    have a1 := A.wX x0 h1
    have a2 := A.uY y0 h2
    have : ⟪v, U⟫_ℝ = 0 := by
      have h3 : (1 - ⟪U, W⟫_ℝ ^ 2) * ⟪v, U⟫_ℝ = 0 := by rw [a1] at a2; linear_combination a2
      exact (mul_eq_zero.1 h3).resolve_left (by nlinarith)
    exact ⟨this, by rw [a1, this, mul_zero]⟩
  have base : ∀ k, ∃ t : Finset Line, IsBase vec t ∧ alt X Y k ∈ t ∧ ∃ a ∈ t, ∃ r : ℝ, r ≠ 0 ∧ vec a = r • chain (vec X) (vec Y) (vec f) k := fun k =>
    exists_base (alt X Y k) (A.chain_ne x0 y0 c0 k) (by rw [← ea]; exact chain_perp x0 y0 k)
  choose g gb gZ b gm r r0 hr using base
  -- leaves are at a right angle to one centre only
  have lf : ∀ k, ∀ a ∈ g k, a ≠ alt X Y k → ¬(⟪vec a, vec X⟫_ℝ = 0 ∧ ⟪vec a, vec Y⟫_ℝ = 0) := by
    rintro k a ha na ⟨h1, h2⟩
    obtain ⟨b1, b2⟩ := both _ h1 h2
    obtain ⟨c1, c2⟩ := A.chain x0 y0 (vec f) k
    have hps : ⟪U, W⟫_ℝ ^ k * ⟪vec f, U⟫_ℝ ≠ 0 := mul_ne_zero (pow_pos p0 k).ne' s0
    by_cases hab : a = b k
    · have : ⟪vec a, alt U W k⟫_ℝ = 0 := by unfold alt; split_ifs <;> assumption
      rw [hab, hr, real_inner_smul_left, c2] at this
      exact mul_ne_zero (r0 k) hps this
    · have o := base_orth (gb k) ha (gm k) hab
      rw [hr, real_inner_smul_right, A.innerX x0 h1, b1, zero_mul, zero_add, c1] at o
      have hH : ⟪vec a, H⟫_ℝ ≠ 0 := fun h => rays_all.ne_zero a (A.zero x0 h1 b1 h)
      exact mul_ne_zero (r0 k) (mul_ne_zero hH c0) o
  have orth : ∀ k, ∀ a ∈ g k, a ≠ alt X Y k → ⟪vec a, vec (alt X Y k)⟫_ℝ = 0 := fun k a ha na => base_orth (gb k) ha (gZ k) na
  have nb : ∀ k, ¬(X ∈ g k ∧ Y ∈ g k) := fun k ⟨h1, h2⟩ => hXY0 (base_orth (gb k) h1 h2 hXY)
  have fo : ∀ k, f ∉ g k := by
    intro k hf
    have nf : f ≠ alt X Y k := by rcases alt_mem_or (X := X) (Y := Y) (k := k) with h | h <;> rw [h] <;> assumption
    have := orth k f hf nf
    rcases alt_mem_or (X := X) (Y := Y) (k := k) with h | h <;> rw [h] at this
    · rw [A.wX x0 this] at q; nlinarith [mul_nonneg p0.le (mul_self_nonneg ⟪vec f, U⟫_ℝ)]
    · rw [A.uY y0 this] at q; nlinarith [mul_nonneg p0.le (mul_self_nonneg ⟪vec f, W⟫_ℝ)]
  let TX : Finset (Finset Line) := (Finset.range m).image fun i => g (2 * i)
  let TY : Finset (Finset Line) := (Finset.range m).image fun i => g (2 * i + 1)
  have ax : ∀ i, alt X Y (2 * i) = X := fun i => alt_even (by simp)
  have ay : ∀ i, alt X Y (2 * i + 1) = Y := fun i => alt_odd (by simp)
  have mX : ∀ t, t ∈ TX ↔ ∃ i < m, g (2 * i) = t := fun t => by simp [TX]
  have mY : ∀ t, t ∈ TY ↔ ∃ i < m, g (2 * i + 1) = t := fun t => by simp [TY]
  have bX : ∀ t ∈ TX, IsBase vec t ∧ X ∈ t := fun t ht => by obtain ⟨i, -, rfl⟩ := (mX t).1 ht; exact ⟨gb _, by have := gZ (2 * i); rwa [ax] at this⟩
  have bY : ∀ t ∈ TY, IsBase vec t ∧ Y ∈ t := fun t ht => by obtain ⟨i, -, rfl⟩ := (mY t).1 ht; exact ⟨gb _, by have := gZ (2 * i + 1); rwa [ay] at this⟩
  have mem : ∀ t, t ∈ TX ∪ TY → ∃ k, g k = t := fun t ht => by
    rcases Finset.mem_union.1 ht with h | h
    · obtain ⟨i, -, h⟩ := (mX t).1 h; exact ⟨_, h⟩
    · obtain ⟨i, -, h⟩ := (mY t).1 h; exact ⟨_, h⟩
  have C : Clean X Y f (TX ∪ TY) := by
    refine ⟨⟨rays_all, hXY, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro t ht; obtain ⟨k, rfl⟩ := mem t (by simpa using ht); exact gb k
    · intro t ht
      rcases Finset.mem_union.1 (Finset.mem_coe.1 ht) with h | h
      exacts [Or.inl (bX t h).2, Or.inr (bY t h).2]
    · intro t ht; obtain ⟨k, rfl⟩ := mem t (by simpa using ht); exact nb k
    · rintro a ⟨t, ht, ha, n1, n2⟩
      obtain ⟨k, rfl⟩ := mem t (by simpa using ht)
      refine lf k a ha ?_
      rcases alt_mem_or (X := X) (Y := Y) (k := k) with h | h <;> rw [h] <;> assumption
    · intro t ht; obtain ⟨k, rfl⟩ := mem t ht; exact fo k
  have hch : HasChain vec ((TX ∪ TY : Finset (Finset Line)) : Set (Finset Line)) X Y f (2 * m) := by
    intro k hk
    refine ⟨g k, ?_, gZ k, b k, gm k, r k, r0 k, hr k⟩
    rw [Finset.mem_coe, Finset.mem_union]
    rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
    exacts [Or.inl ((mX _).2 ⟨i, by omega, rfl⟩), Or.inr ((mY _).2 ⟨i, by omega, rfl⟩)]
  have disj : ∀ s ∈ TX, ∀ t ∈ TY, Disjoint s t := fun s hs t ht =>
    C.disjoint (Finset.mem_union_left _ hs) (Finset.mem_union_right _ ht) (bX s hs).2 (bY t ht).2
  have le1 : TX.card ≤ m := Finset.card_image_le.trans (by simp)
  have le2 : TY.card ≤ m := Finset.card_image_le.trans (by simp)
  obtain ⟨F, F1, F2, F3⟩ := chain_card C.stars A p0 c0 s0 hch 0 (by norm_num)
  obtain ⟨G, G1, G2, G3⟩ := chain_card C.stars A p0 c0 s0 hch 1 (by norm_num)
  have sF : F ⊆ TX := fun t ht => (Finset.mem_union.1 (Finset.mem_coe.1 (F1 ht))).resolve_right fun h => C.stars.notBoth t (F1 ht) ⟨F3 t ht, (bY t h).2⟩
  have sG : G ⊆ TY := fun t ht => (Finset.mem_union.1 (Finset.mem_coe.1 (G1 ht))).resolve_left fun h =>
    C.stars.notBoth t (G1 ht) ⟨(bX t h).2, by have := G3 t ht; rwa [alt_odd (by decide)] at this⟩
  refine ⟨TX, TY, le_antisymm le1 (F2 ▸ Finset.card_le_card sF), le_antisymm le2 (G2 ▸ Finset.card_le_card sG), bX, bY, disj,
    fun t ht => C.out t (Finset.mem_union_left _ ht), fun t ht => C.out t (Finset.mem_union_right _ ht), ?_, TX ∪ TY, C, Finset.coe_union _ _⟩
  rw [← Finset.coe_union]
  exact (fails_iff C.stars fX fY).2 ⟨m, hm, hch, by rw [equation x0 y0 A hm]; exact e⟩

/-- **The criterion for all bases of space**: `f` cannot be selected together with a ray of every base through exactly one of `X`, `Y`, and `X = Y = 0`, if
and only if (1) holds for some `m ≥ 1`. -/
theorem all_bases_iff (hXY : X ≠ Y) (fX : f ≠ X) (fY : f ≠ Y) (A : Axes (vec X) (vec Y) H U W) (p0 : 0 < ⟪U, W⟫_ℝ) :
    ¬CanSelect vec {t | IsBase vec t ∧ (X ∈ t ∨ Y ∈ t) ∧ ¬(X ∈ t ∧ Y ∈ t)} X Y f ↔
      ∃ m, 1 ≤ m ∧ ⟪vec f, H⟫_ℝ ^ 2 + ⟪U, W⟫_ℝ ^ (2 * m - 1) * (⟪vec f, U⟫_ℝ * ⟪vec f, W⟫_ℝ) = 0 := by
  constructor
  · intro h
    obtain ⟨-, -, -, -, m, hm, e, -⟩ := failure (T := {t | IsBase vec t ∧ (X ∈ t ∨ Y ∈ t) ∧ ¬(X ∈ t ∧ Y ∈ t)})
      ⟨rays_all, hXY, fun t h => h.1, fun t h => h.2.1, fun t h => h.2.2⟩ fX fY h A
    exact ⟨m, hm, e⟩
  · rintro ⟨m, hm, e⟩ h
    obtain ⟨TX, TY, -, -, -, -, -, -, -, n, T, C, hT⟩ := realised hXY fX fY A p0 hm e
    rw [← hT] at n
    refine n (CanSelect.mono (fun t ht => ?_) h)
    exact ⟨C.stars.base t ht, C.stars.centre t ht, C.stars.notBoth t ht⟩

/-- **The bound is sharp** (already with two bases at each centre).  For any two different rays `X`, `Y` that are not at a right angle and any `ε > 0` there are
two rays `f`, `g` whose angle is larger than the angle of `X` and `Y` minus `ε`, and two disjoint stars at `X`, `Y`, at most two bases each, that contain
neither `f` nor `g`, such that neither `f` nor `g` can be selected with `X = Y = 0`. -/
theorem sharp (hXY : X ≠ Y) (hn : ⟪vec X, vec Y⟫_ℝ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f g : Line) (TX TY : Finset (Finset Line)), f ≠ X ∧ f ≠ Y ∧ g ≠ X ∧ g ≠ Y ∧ rayAngle (vec X) (vec Y) - ε < rayAngle (vec f) (vec g) ∧
      TX.card ≤ 2 ∧ TY.card ≤ 2 ∧ (∀ t ∈ TX, IsBase vec t ∧ X ∈ t) ∧ (∀ t ∈ TY, IsBase vec t ∧ Y ∈ t) ∧
      (∀ s ∈ TX, ∀ t ∈ TY, Disjoint s t) ∧ (∀ t, t ∈ TX ∨ t ∈ TY → f ∉ t ∧ g ∉ t) ∧
      ¬CanSelect vec ((TX : Set (Finset Line)) ∪ TY) X Y f ∧ ¬CanSelect vec ((TX : Set (Finset Line)) ∪ TY) X Y g := by
  classical
  have x0 : vec X ≠ 0 := X.rep_nonzero
  have y0 : vec Y ≠ 0 := Y.rep_nonzero
  obtain ⟨H, U, W, A⟩ := exists_axes x0 y0 (ray_ne rays_all hXY)
  have p1 := A.lt_one x0 y0 (ray_ne rays_all hXY)
  have cs := A.cos x0 y0
  have p0 : 0 < ⟪U, W⟫_ℝ := by
    rw [cs]; have := norm_pos_iff.2 x0; have := norm_pos_iff.2 y0; have := abs_pos.2 hn; positivity
  have hXYa : rayAngle (vec X) (vec Y) = Real.arccos ⟪U, W⟫_ℝ := by rw [rayAngle, cs]
  set p := ⟪U, W⟫_ℝ with hp
  -- `e²` for `d = 1`
  let e2 : ℝ → ℝ := fun q => ((1 + p) ^ 2 + q / p) / (1 - p) ^ 2
  let N : ℝ → ℝ := fun q => q + 2 * (1 - p) * e2 q - 2 * (1 + p)
  let D : ℝ → ℝ := fun q => q + 2 * (1 - p) * e2 q + 2 * (1 + p)
  have h1p : 0 < 1 - p := by linarith
  have e2n : ∀ q, 0 ≤ q → 0 ≤ e2 q := fun q hq => by simp only [e2]; positivity
  have D0 : ∀ q, 0 ≤ q → 0 < D q := fun q hq => by have := e2n q hq; simp only [D]; positivity
  have lim : N 0 / D 0 = p := by
    have : 1 - p ≠ 0 := h1p.ne'
    rw [div_eq_iff (D0 0 le_rfl).ne']
    simp only [N, D, e2]
    field_simp; ring
  have cont : ContinuousAt (fun q => Real.arccos (N q / D q)) 0 := by
    refine Real.continuous_arccos.continuousAt.comp (ContinuousAt.div₀ ?_ ?_ (D0 0 le_rfl).ne')
    · apply Continuous.continuousAt; simp only [N, e2]; fun_prop
    · apply Continuous.continuousAt; simp only [D, e2]; fun_prop
  obtain ⟨δ, hδ, near⟩ := Metric.continuousAt_iff.1 cont ε hε
  have hq := near (x := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  simp only [lim] at hq
  set q := δ / 2 with hqd
  have q0 : 0 < q := by rw [hqd]; linarith
  let c := Real.sqrt q
  let e := Real.sqrt (e2 q)
  have hc : c ^ 2 = q := Real.sq_sqrt q0.le
  have he : e ^ 2 = e2 q := Real.sq_sqrt (e2n q q0.le)
  have c0 : c ≠ 0 := (Real.sqrt_pos.2 q0).ne'
  -- the vectors
  let v : ℝ → E := fun d => c • H + (d - e) • U + (d + e) • W
  have UU : ⟪U, U⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, A.nU]; norm_num
  have WW : ⟪W, W⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, A.nW]; norm_num
  have HH : ⟪H, H⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, A.nH]; norm_num
  have WU : ⟪W, U⟫_ℝ = p := by rw [real_inner_comm]
  have vH : ∀ d, ⟪v d, H⟫_ℝ = c := fun d => by
    simp only [v, inner_add_left, real_inner_smul_left, HH, A.UH, A.WH]; ring
  have vU : ∀ d, ⟪v d, U⟫_ℝ = (1 + p) * d - (1 - p) * e := fun d => by
    simp only [v, inner_add_left, real_inner_smul_left, sy A.UH, UU, WU]; ring
  have vW : ∀ d, ⟪v d, W⟫_ℝ = (1 + p) * d + (1 - p) * e := fun d => by
    simp only [v, inner_add_left, real_inner_smul_left, sy A.WH, WW, ← hp]; ring
  have vv : ∀ d d', ⟪v d, v d'⟫_ℝ = c ^ 2 + 2 * (1 - p) * e ^ 2 + 2 * (1 + p) * (d * d') := fun d d' => by
    have : ⟪v d, v d'⟫_ℝ = c * ⟪v d, H⟫_ℝ + (d' - e) * ⟪v d, U⟫_ℝ + (d' + e) * ⟪v d, W⟫_ℝ := by
      conv_lhs => rw [show v d' = c • H + (d' - e) • U + (d' + e) • W from rfl]
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    rw [this, vH, vU, vW]; ring
  have v0 : ∀ d, v d ≠ 0 := fun d h => c0 (by rw [← vH d, h, inner_zero_left])
  have eq1 : ∀ d, d ^ 2 = 1 → c ^ 2 + p ^ (2 * 1 - 1) * (((1 + p) * d - (1 - p) * e) * ((1 + p) * d + (1 - p) * e)) = 0 := by
    intro d hd
    have : c ^ 2 + p ^ (2 * 1 - 1) * (((1 + p) * d - (1 - p) * e) * ((1 + p) * d + (1 - p) * e)) = c ^ 2 + p * ((1 + p) ^ 2 * d ^ 2 - (1 - p) ^ 2 * e ^ 2) := by
      rw [show 2 * 1 - 1 = 1 by norm_num, pow_one]; ring
    rw [this, hd, hc, he]
    have : 1 - p ≠ 0 := h1p.ne'
    simp only [e2]; field_simp; ring
  -- one of the two rays
  have one : ∀ d, d ^ 2 = 1 → let l : Line := Projectivization.mk ℝ (v d) (v0 d)
      l ≠ X ∧ l ≠ Y ∧ ∃ TX TY : Finset (Finset Line), TX.card = 1 ∧ TY.card = 1 ∧ (∀ t ∈ TX, IsBase vec t ∧ X ∈ t) ∧ (∀ t ∈ TY, IsBase vec t ∧ Y ∈ t) ∧
        ¬CanSelect vec ((TX : Set (Finset Line)) ∪ TY) X Y l ∧ ∃ T, Clean X Y l T ∧ (T : Set (Finset Line)) = (TX : Set (Finset Line)) ∪ TY := by
    intro d hd l
    obtain ⟨r, r0, hr⟩ := vec_mk (v0 d)
    have hH : ⟪vec l, H⟫_ℝ = r * c := by rw [show vec l = r • v d from hr, real_inner_smul_left, vH]
    have hU : ⟪vec l, U⟫_ℝ = r * ((1 + p) * d - (1 - p) * e) := by rw [show vec l = r • v d from hr, real_inner_smul_left, vU]
    have hW : ⟪vec l, W⟫_ℝ = r * ((1 + p) * d + (1 - p) * e) := by rw [show vec l = r • v d from hr, real_inner_smul_left, vW]
    have nX : l ≠ X := by intro h; rw [h, A.XH] at hH; exact mul_ne_zero r0 c0 hH.symm
    have nY : l ≠ Y := by intro h; rw [h, A.YH] at hH; exact mul_ne_zero r0 c0 hH.symm
    obtain ⟨TX, TY, h1, h2, h3, h4, -, -, -, h5, h6⟩ := realised hXY nX nY A p0 le_rfl (by
      rw [hH, hU, hW, ← hp]; linear_combination r ^ 2 * eq1 d hd)
    exact ⟨nX, nY, TX, TY, h1, h2, h3, h4, h5, h6⟩
  obtain ⟨fX, fY, TX, TY, c1, c2, b1, b2, n1, T, C, hT⟩ := one 1 (by norm_num)
  obtain ⟨gX, gY, SX, SY, c3, c4, b3, b4, n2, S, C', hS⟩ := one (-1) (by norm_num)
  have hTm : ∀ t, t ∈ T ↔ t ∈ TX ∨ t ∈ TY := fun t => by have := Set.ext_iff.1 hT t; simpa using this
  have hSm : ∀ t, t ∈ S ↔ t ∈ SX ∨ t ∈ SY := fun t => by have := Set.ext_iff.1 hS t; simpa using this
  set f : Line := Projectivization.mk ℝ (v 1) (v0 1) with hf
  set g : Line := Projectivization.mk ℝ (v (-1)) (v0 (-1)) with hg
  -- `f` and `g` are at a right angle to no centre
  have far : ∀ d, d ^ 2 = 1 → ∀ Z : Line, (Z = X ∨ Z = Y) → ⟪v d, vec Z⟫_ℝ ≠ 0 := by
    intro d hd Z hZ h
    have h1 := eq1 d hd
    rw [show 2 * 1 - 1 = 1 by norm_num, pow_one, ← vU, ← vW] at h1
    have c2 : 0 < c ^ 2 := by rw [hc]; exact q0
    rcases hZ with rfl | rfl
    · rw [A.wX x0 h, ← hp] at h1
      nlinarith [mul_nonneg (mul_nonneg p0.le p0.le) (mul_self_nonneg ⟪v d, U⟫_ℝ)]
    · rw [A.uY y0 h, ← hp] at h1
      nlinarith [mul_nonneg (mul_nonneg p0.le p0.le) (mul_self_nonneg ⟪v d, W⟫_ℝ)]
  have off : ∀ d (_ : d ^ 2 = 1), ∀ t : Finset Line, IsBase vec t → (X ∈ t ∨ Y ∈ t) → Projectivization.mk ℝ (v d) (v0 d) ≠ X →
      Projectivization.mk ℝ (v d) (v0 d) ≠ Y → Projectivization.mk ℝ (v d) (v0 d) ∉ t := by
    intro d hd t ht hZ nX nY hl
    obtain ⟨r, r0, hr⟩ := vec_mk (v0 d)
    rcases hZ with h | h
    · have := base_orth ht hl h nX
      rw [hr, real_inner_smul_left] at this
      exact mul_ne_zero r0 (far d hd X (Or.inl rfl)) this
    · have := base_orth ht hl h nY
      rw [hr, real_inner_smul_left] at this
      exact mul_ne_zero r0 (far d hd Y (Or.inr rfl)) this
  have key : Clean X Y f (T ∪ S) := by
    refine ⟨⟨rays_all, hXY, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩, ?_, fun t ht => ?_⟩
    · rcases Finset.mem_union.1 (Finset.mem_coe.1 ht) with h | h
      exacts [C.stars.base t h, C'.stars.base t h]
    · rcases Finset.mem_union.1 (Finset.mem_coe.1 ht) with h | h
      exacts [C.stars.centre t h, C'.stars.centre t h]
    · rcases Finset.mem_union.1 (Finset.mem_coe.1 ht) with h | h
      exacts [C.stars.notBoth t h, C'.stars.notBoth t h]
    · rintro a ⟨t, ht, ha, n⟩
      rcases Finset.mem_union.1 (Finset.mem_coe.1 ht) with h | h
      exacts [C.leaf a ⟨t, h, ha, n⟩, C'.leaf a ⟨t, h, ha, n⟩]
    · rcases Finset.mem_union.1 ht with h | h
      exacts [C.out t h, off 1 (by norm_num) t (C'.stars.base t h) (C'.stars.centre t h) fX fY]
  have sub : ∀ t, t ∈ (TX ∪ SX) ∪ (TY ∪ SY) → t ∈ T ∪ S := by
    intro t; simp only [Finset.mem_union, hTm, hSm]; tauto
  have bX : ∀ t ∈ TX ∪ SX, IsBase vec t ∧ X ∈ t := fun t ht => (Finset.mem_union.1 ht).elim (b1 t) (b3 t)
  have bY : ∀ t ∈ TY ∪ SY, IsBase vec t ∧ Y ∈ t := fun t ht => (Finset.mem_union.1 ht).elim (b2 t) (b4 t)
  refine ⟨f, g, TX ∪ SX, TY ∪ SY, fX, fY, gX, gY, ?_, ?_, ?_, bX, bY, ?_, ?_, ?_, ?_⟩
  · -- the angle of `f` and `g`
    obtain ⟨r, r0, hr⟩ := vec_mk (v0 1)
    obtain ⟨s, s0, hs⟩ := vec_mk (v0 (-1))
    have hN : 0 ≤ N q := by
      have h1 : (1 + p) ^ 2 / (1 - p) ^ 2 ≤ e2 q := by
        simp only [e2]; exact div_le_div_of_nonneg_right (by have := div_nonneg q0.le p0.le; linarith) (by positivity)
      have h2 : 2 * (1 + p) ≤ 2 * (1 - p) * ((1 + p) ^ 2 / (1 - p) ^ 2) := by
        rw [show 2 * (1 - p) * ((1 + p) ^ 2 / (1 - p) ^ 2) = 2 * (1 + p) ^ 2 / (1 - p) by field_simp, le_div_iff₀ h1p]
        nlinarith
      have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * (1 - p))
      simp only [N]; linarith
    have nn : ∀ d, d ^ 2 = 1 → ‖v d‖ = Real.sqrt (D q) := by
      intro d hd
      rw [← Real.sqrt_sq (norm_nonneg (v d)), ← real_inner_self_eq_norm_sq, vv, hc, he]
      congr 1; simp only [D]; linear_combination 2 * (1 + p) * hd
    have : rayAngle (vec f) (vec g) = Real.arccos (N q / D q) := by
      rw [show vec f = r • v 1 from hr, show vec g = s • v (-1) from hs, rayAngle_smul _ _ r0 s0, rayAngle, vv, nn 1 (by norm_num), nn (-1) (by norm_num),
        Real.mul_self_sqrt (D0 q q0.le).le, hc, he]
      rw [show q + 2 * (1 - p) * e2 q + 2 * (1 + p) * (1 * -1) = N q by simp only [N]; ring, abs_of_nonneg hN]
    rw [this, hXYa]
    have := (abs_lt.1 (by rwa [Real.dist_eq] at hq)).1
    linarith
  · exact (Finset.card_union_le _ _).trans (by omega)
  · exact (Finset.card_union_le _ _).trans (by omega)
  · intro s hs t ht
    exact key.disjoint (sub s (Finset.mem_union_left _ hs)) (sub t (Finset.mem_union_right _ ht)) (bX s hs).2 (bY t ht).2
  · intro t ht
    have h := sub t (Finset.mem_union.2 ht)
    exact ⟨key.out t h, off (-1) (by norm_num) t (key.stars.base t h) (key.stars.centre t h) gX gY⟩
  · exact fun h => n1 (h.mono (by intro t; simp only [Set.mem_union, Finset.coe_union, Finset.mem_coe]; tauto))
  · exact fun h => n2 (h.mono (by intro t; simp only [Set.mem_union, Finset.coe_union, Finset.mem_coe]; tauto))

end StarsApart
