import Balance.Tools

/-!
# Main theorems

1. `negative_triple`: unit vectors, no two orthogonal, positive weights with `∑ w v vᵀ = I`: some
   triple has a negative product of inner products.  `Balanced.negative_triple`: in a colouring.
2. `base_on_negative_triple`; `hung_base_zero`, `Balanced.hang`: a base hangs on every balanced
   colouring, and there its three rays are 0.
3. `ks_of_family`, `ks_of_balanced`: one base per colouring makes a KS system.
4. `flexible_by_counting`: fewer than `2n - 3` right angles leave a motion that is no rotation.
-/

open scoped InnerProductSpace

namespace Balance

open TriangleRules

/-! ### 1. The negative triple -/

/-- **Negative triple.**  Finitely many unit vectors in `ℝ³`, no two orthogonal, weights `> 0`,
`∑ wᵢ vᵢ vᵢᵀ = I`.  Then three different ones have a negative product of inner products. -/
theorem negative_triple {ι : Type} [Fintype ι] (v : ι → E) (w : ι → ℝ) (hv : ∀ i, ‖v i‖ = 1)
    (horth : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ ≠ 0) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i, w i • Matrix.vecMulVec (v i).ofLp (v i).ofLp = 1) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ⟪v i, v j⟫_ℝ * ⟪v i, v k⟫_ℝ * ⟪v j, v k⟫_ℝ < 0 := by
  obtain ⟨i, j, k, -, -, -, h⟩ := negative_triple_three v w (fun i => (hw i).le)
    (fun i _ e => by have := hv i; rw [e, norm_zero] at this; exact zero_ne_one this)
    (fun i j _ _ hij => horth i j hij) (gram_of_sum hsum)
  refine ⟨i, j, k, ?_, ?_, ?_, h⟩ <;> rintro rfl <;> refine absurd h (not_lt.2 ?_)
  · rw [mul_assoc]; exact mul_nonneg real_inner_self_nonneg (mul_self_nonneg _)
  · rw [real_inner_comm (v i) (v j), mul_right_comm]
    exact mul_nonneg (mul_self_nonneg _) real_inner_self_nonneg
  · exact mul_nonneg (mul_self_nonneg _) real_inner_self_nonneg

/-- The same for a balanced colouring. -/
theorem Balanced.negative_triple {V : Type} [Fintype V] {x : V → E} {c : Set V}
    (hb : Balanced x c) (hx : ∀ v, x v ≠ 0) (hc : Colouring x c) :
    ∃ p ∈ c, ∃ q ∈ c, ∃ r ∈ c, ⟪x p, x q⟫_ℝ * ⟪x p, x r⟫_ℝ * ⟪x q, x r⟫_ℝ < 0 := by
  obtain ⟨w, hw, hz, hsum⟩ := hb
  have hm : ∀ i, w i ≠ 0 → i ∈ c := fun i hi => by_contra fun e => hi (hz i e)
  obtain ⟨i, j, k, hi, hj, hk, h⟩ := negative_triple_three x w hw (fun i _ => hx i)
    (fun i j hi hj hij => hc.indep i (hm i hi) j (hm j hj) hij) (gram_of_sum hsum)
  exact ⟨i, hm i hi, j, hm j hj, k, hm k hk, h⟩

/-- Lengths do not matter for `Balanced`: every vector may be multiplied by a factor `≠ 0` (for
instance to make it a unit vector). -/
theorem balanced_smul {V : Type} [Fintype V] {x : V → E} {c : Set V} (s : V → ℝ)
    (hs : ∀ v, s v ≠ 0) : Balanced (fun v => s v • x v) c ↔ Balanced x c := by
  have key : ∀ (y : V → E) (t : V → ℝ), Balanced (fun v => t v • y v) c → Balanced y c := by
    rintro y t ⟨w, h1, h2, h3⟩
    refine ⟨fun v => w v * t v ^ 2, fun v => mul_nonneg (h1 v) (sq_nonneg _),
      fun v hv => by simp [h2 v hv], ?_⟩
    rw [← h3]
    refine Finset.sum_congr rfl fun v _ => ?_
    ext a b
    simp [Matrix.vecMulVec_apply]; ring
  refine ⟨key x s, fun h => key _ (fun v => (s v)⁻¹) ?_⟩
  convert h using 2 with v
  rw [smul_smul, inv_mul_cancel₀ (hs v), one_smul]

/-! ### 2. A base on a negative triple -/

/-- **A base on a negative triple.**  If `(p⬝q)(p⬝r)(q⬝r) < 0` there is a base `a, b, c` with
`a ⊥ p`, `b ⊥ q`, `c ⊥ r`. -/
theorem base_on_negative_triple (p q r : E) (h : ⟪p, q⟫_ℝ * ⟪p, r⟫_ℝ * ⟪q, r⟫_ℝ < 0) :
    ∃ b : Fin 3 → E, IsBase b ∧ ⟪b 0, p⟫_ℝ = 0 ∧ ⟪b 1, q⟫_ℝ = 0 ∧ ⟪b 2, r⟫_ℝ = 0 :=
  base_core p q r h

/-- In a set `y` in which the 1s `c` are pairwise not orthogonal, a base whose three rays are
orthogonal to three 1s has three 0s. -/
theorem hung_base_zero {W : Type} {y : W → E} {c : Set W}
    (hc : ∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪y v, y w⟫_ℝ ≠ 0) {a : Fin 3 → W} (h0 : ∀ k, y (a k) ≠ 0)
    {p : Fin 3 → W} (hp : ∀ k, p k ∈ c) (h : ∀ k, ⟪y (a k), y (p k)⟫_ℝ = 0) : ∀ k, a k ∉ c := by
  intro k hk
  refine hc _ hk _ (hp k) ?_ (h k)
  intro e
  have := h k
  rw [← e] at this
  exact h0 k (inner_self_eq_zero.1 this)

/-- **A base hangs on every balanced colouring.** -/
theorem Balanced.hang {V : Type} [Fintype V] {x : V → E} {c : Set V}
    (hb : Balanced x c) (hx : ∀ v, x v ≠ 0) (hc : Colouring x c) :
    ∃ b, IsBase b ∧ HangsOn x c b := by
  obtain ⟨p, hp, q, hq, r, hr, h⟩ := hb.negative_triple hx hc
  obtain ⟨b, h1, h2⟩ := base_on_negative_triple _ _ _ h
  exact ⟨b, h1, p, hp, q, hq, r, hr, h2⟩

/-! ### 3. Extension to a KS system -/

/-- **A family of bases that stops every colouring.**  If on every colouring of the finite set `x`
one of the bases `B i` hangs, then `x` together with these bases is a KS system, on at most
`n + 3·(number of bases)` rays. -/
theorem ks_of_family {V ι : Type} [Fintype V] [Fintype ι] {x : V → E} (hx : IsRays x)
    (B : ι → Fin 3 → E) (hB : ∀ i, IsBase (B i))
    (hh : ∀ c, Colouring x c → ∃ i, HangsOn x c (B i)) :
    ∃ (W : Type) (_ : Fintype W) (y : W → E), ExtendsBy x B y ∧ IsKS y ∧
      Fintype.card W ≤ Fintype.card V + 3 * Fintype.card ι := by
  classical
  let u : ι × Fin 3 → E := fun k => B k.1 k.2
  obtain ⟨T, hT1, hT2, hT3⟩ := representatives x hx.ne_zero hx.not_parallel u fun k => (hB k.1).ne_zero k.2
  let y : T → E := fun a => Sum.elim x u a.1
  have hy0 : ∀ a, y a ≠ 0 := by
    rintro ⟨v | k, _⟩
    exacts [hx.ne_zero v, (hB k.1).ne_zero k.2]
  let j : V ↪ T := ⟨fun v => ⟨Sum.inl v, hT1 v⟩, fun v w e => by simpa using e⟩
  have hbases : ∀ i k, ∃ w, ∃ r : ℝ, r ≠ 0 ∧ y w = r • B i k := by
    intro i k
    obtain ⟨b, hb, r, hr, e⟩ := hT3 (Sum.inr (i, k))
    exact ⟨⟨b, hb⟩, r, hr, e⟩
  refine ⟨T, inferInstance, y, ⟨⟨j, fun v => rfl⟩, hbases, ?_⟩, ⟨hy0, ?_, ?_⟩, ?_⟩
  · rintro ⟨v | k, _⟩
    exacts [Or.inl ⟨v, rfl⟩, Or.inr ⟨k.1, k.2, rfl⟩]
  · intro a b hab r
    exact hT2 a.1 a.2 b.1 b.2 (fun e => hab (Subtype.ext e)) r
  · intro d hd
    by_cases hc : Colouring x {v | j v ∈ d}
    · obtain ⟨i, p, hp, q, hq, r, hr, h0, h1, h2⟩ := hh _ hc
      choose a s hs ha using hbases i
      have hor : ∀ k l, k ≠ l → ⟪y (a k), y (a l)⟫_ℝ = 0 := fun k l hkl => by
        rw [ha, ha, real_inner_smul_left, real_inner_smul_right, (hB i).orth k l hkl]; simp
      have hne : ∀ k l, k ≠ l → a k ≠ a l := fun k l hkl e => by
        have := hor k l hkl
        rw [e] at this
        exact hy0 _ (inner_self_eq_zero.1 this)
      have hz := hung_base_zero hd (a := a) (fun k => hy0 _) (p := ![j p, j q, j r])
        (by intro k; fin_cases k <;> assumption) (by
          intro k; rw [ha, real_inner_smul_left]
          fin_cases k
          · exact mul_eq_zero_of_right _ h0
          · exact mul_eq_zero_of_right _ h1
          · exact mul_eq_zero_of_right _ h2)
      exact ⟨a 0, a 1, a 2, hne _ _ (by decide), hne _ _ (by decide), hne _ _ (by decide),
        hor _ _ (by decide), hor _ _ (by decide), hor _ _ (by decide), hz 0, hz 1, hz 2⟩
    · by_contra hno
      refine hc ⟨fun v hv w hw hvw => hd _ hv _ hw fun e => hvw (j.injective e), ?_⟩
      intro u v w huv huw hvw h1 h2 h3
      by_contra hn
      refine hno ⟨j u, j v, j w, fun e => huv (j.injective e), fun e => huw (j.injective e),
        fun e => hvw (j.injective e), h1, h2, h3, fun e => hn (Or.inl e),
        fun e => hn (Or.inr (Or.inl e)), fun e => hn (Or.inr (Or.inr e))⟩
  · have := Finset.card_le_univ T
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
    rw [Fintype.card_coe]; omega

/-- **Theorem H.**  A finite set of rays all of whose colourings are balanced becomes a KS system
when one base is hung on every colouring: `B c` hangs on `c`.  The system has at most `n + 3N` rays,
`N` the number of colourings. -/
theorem ks_of_balanced {V : Type} [Fintype V] {x : V → E} (hx : IsRays x)
    (hbal : ∀ c, Colouring x c → Balanced x c) :
    ∃ B : {c // Colouring x c} → Fin 3 → E, (∀ c, IsBase (B c)) ∧ (∀ c, HangsOn x c.1 (B c)) ∧
      ∃ (W : Type) (_ : Fintype W) (y : W → E), ExtendsBy x B y ∧ IsKS y ∧
        Fintype.card W ≤ Fintype.card V + 3 * Nat.card {c // Colouring x c} := by
  classical
  choose B h1 h2 using fun c : {c // Colouring x c} => (hbal c.1 c.2).hang hx.ne_zero c.2
  have : Fintype {c // Colouring x c} := Fintype.ofFinite _
  refine ⟨B, h1, h2, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact ks_of_family hx B h1 fun c hc => ⟨⟨c, hc⟩, h2 ⟨c, hc⟩⟩

/-! ### 4. Flexible by counting -/

/-- **Flexible by counting.**  `n` vectors in `ℝ³`, a graph with `m < 2n - 3` edges (the right
angles): there is a first-order motion, keeping lengths and the listed inner products, that is not a
rotation.  This holds at every position `x`. -/
theorem flexible_by_counting {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → E) (h : G.edgeFinset.card + 3 < 2 * Fintype.card V) :
    ∃ d : V → E, IsMotion G x d ∧ ¬IsRotation x d := by
  -- the equations, two (equal) ones replaced by one per edge
  let L : (V → E) →ₗ[ℝ] (V → ℝ) × (G.edgeSet → ℝ) :=
    LinearMap.prod
      (LinearMap.pi fun v => (innerₛₗ ℝ (x v)) ∘ₗ LinearMap.proj v)
      (LinearMap.pi fun e => (innerₛₗ ℝ (x e.1.out.2)) ∘ₗ LinearMap.proj e.1.out.1 +
        (innerₛₗ ℝ (x e.1.out.1)) ∘ₗ LinearMap.proj e.1.out.2)
  let R : (Fin 3 → ℝ) →ₗ[ℝ] (V → E) :=
    LinearMap.pi fun v => (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap ∘ₗ
      (crossProduct.flip (x v).ofLp)
  have hL : 3 < Module.finrank ℝ (LinearMap.ker L) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 := Submodule.finrank_le (LinearMap.range L)
    have h3 : Module.finrank ℝ (V → E) = Fintype.card V * 3 := by
      rw [Module.finrank_pi_fintype]; simp
    have h4 : Module.finrank ℝ ((V → ℝ) × (G.edgeSet → ℝ)) =
        Fintype.card V + G.edgeFinset.card := by
      rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
        Module.finrank_fintype_fun_eq_card, SimpleGraph.edgeFinset_card]
    omega
  have hR : Module.finrank ℝ (LinearMap.range R) ≤ 3 := by
    have := LinearMap.finrank_range_le R
    simpa using this
  obtain ⟨d, hd, hdR⟩ : ∃ d ∈ LinearMap.ker L, d ∉ LinearMap.range R := by
    by_contra hno
    push Not at hno
    have := Submodule.finrank_mono (show LinearMap.ker L ≤ LinearMap.range R from hno)
    omega
  have hd' := LinearMap.mem_ker.1 hd
  have hd1 : ∀ v, ⟪x v, d v⟫_ℝ = 0 := fun v => congrFun (congrArg Prod.fst hd') v
  have hd2 : ∀ e : G.edgeSet, ⟪x e.1.out.2, d e.1.out.1⟫_ℝ + ⟪x e.1.out.1, d e.1.out.2⟫_ℝ = 0 :=
    fun e => congrFun (congrArg Prod.snd hd') e
  refine ⟨d, ⟨fun v => by rw [real_inner_comm]; exact hd1 v, fun v w hvw => ?_⟩, ?_⟩
  · have e := hd2 ⟨s(v, w), hvw⟩
    have ho : s((s(v, w)).out.1, (s(v, w)).out.2) = s(v, w) := Quot.out_eq (s(v, w))
    rcases Sym2.eq_iff.1 ho with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · simp only [e1, e2] at e
      rw [real_inner_comm]; exact e
    · simp only [e1, e2] at e
      rw [real_inner_comm, add_comm]; exact e
  · rintro ⟨ω, hω⟩
    refine hdR ⟨ω, ?_⟩
    funext v
    apply (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective
    exact (hω v).symm

end Balance
