import OneGenerator.Sufficient
import OneGenerator.Colouring
import CosineField.Frames

/-!
# Main theorems (math-model 049)

* `finite_ks_iff`: for `0 < t < 1` there is a finite Kochen-Specker system in `X(t)` if and only if
  `t^a + t^b = 1` for positive integers `a`, `b` of the same parity.
* `finite_ks_interior_iff`: the same for the larger set `Y(t)`: only the rays without a coordinate
  0 have to lie in `X(t)`.
* `colouring`: if there is no such pair, one colouring of all of `Y(t)`.
* `side_bases`: if there is one, bases that contain a ray in a coordinate plane suffice.
-/

open scoped InnerProductSpace
open TriangleRules

namespace OneGenerator

theorem inner_dot (p q : E) : ⟪p, q⟫_ℝ = dot (fun i => p i) (fun i => q i) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, dot]; ring

theorem InProg.expo {t : ℝ} {p : E} (h : InProg t p) (hp : ∀ i, p i ≠ 0) :
    ∃ m, Expo t (fun i => p i) m := by
  choose m hm using fun i => h i 0 (hp i) (hp 0)
  refine ⟨m, |p 0|, abs_pos.2 (hp 0), fun i => ?_⟩
  rw [← hm i, abs_div, mul_div_cancel₀ _ (abs_ne_zero.2 (hp 0))]

theorem fun_ne {p : E} (hp : p ≠ 0) : (fun i => p i) ≠ (0 : Fin 3 → ℝ) := fun h =>
  hp (by ext i; exact congrFun h i)

theorem sel_smul {t : ℝ} (p : Fin 3 → ℝ) {r : ℝ} (hr : r ≠ 0) (h : Sel t p) :
    Sel t (fun i => r * p i) := by
  have d : ∀ {x y : ℝ}, Dom x y → Dom (r * x) (r * y) := by
    intro x y h
    have hr' := abs_pos.2 hr
    unfold Dom
    rw [abs_mul, abs_mul, mul_lt_mul_iff_right₀ hr', mul_right_inj' hr'.ne']
    refine h.imp_right (And.imp_right fun h => ?_)
    have : r * x * (r * y) = r ^ 2 * (x * y) := by ring
    rw [this]; positivity
  refine ⟨mul_ne_zero hr h.1, ?_⟩
  rcases h.2 with h | h | h | ⟨h1, h2, a, b, s, m, ⟨α, hα, hm⟩, h⟩
  · exact Or.inl (by simp [h.1, h.2])
  · exact Or.inr (Or.inl ⟨mul_ne_zero hr h.1, by simp [h.2.1], d h.2.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by simp [h.1], mul_ne_zero hr h.2.1, d h.2.2⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨mul_ne_zero hr h1, mul_ne_zero hr h2, a, b, s, m,
      ⟨|r| * α, mul_pos (abs_pos.2 hr) hα, fun i => ?_⟩, h⟩))
    simp only [abs_mul, hm]; ring

/-- **Section 2.**  If (1) has no solution, all vectors of `Y(t)` together have a colouring; in
particular all of `X(t)`. -/
theorem colouring {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (hS : ¬SameParity t) :
    ∃ c, IsColouring {p | InProgInterior t p} c := by
  refine ⟨{p | Sel t (fun i => p i)}, fun p r hr => ⟨fun h => ?_, fun h => ?_⟩,
    fun p hp q hq o => ?_, fun p hp q hq r hr np nq nr o1 o2 o3 => ?_⟩
  · have := sel_smul _ (inv_ne_zero hr) h
    simpa [← mul_assoc, inv_mul_cancel₀ hr] using this
  · have := sel_smul _ hr h
    simpa using this
  · rw [inner_dot] at o
    exact sel_orth h0 h1 hS hp hq o
  · rw [inner_dot] at o1 o2 o3
    exact sel_base h0 h1 hS (fun_ne np) (fun_ne nq) (fun_ne nr) (fun h => (hp h).expo h)
      (fun h => (hq h).expo h) (fun h => (hr h).expo h) o1 o2 o3

theorem IsColouring.mono {X Y : Set E} {c : Set E} (h : IsColouring Y c) (hXY : X ⊆ Y) :
    IsColouring X c :=
  ⟨h.smul, h.orth, fun p hp q hq r hr => h.base p (hXY hp) q (hXY hq) r (hXY hr)⟩

/-- A Kochen-Specker system is not in a set with a colouring. -/
theorem IsColouring.not_ks {X c : Set E} (h : IsColouring X c) {V : Type} {x : V → E} (hx : IsKS x)
    (hX : ∀ v, x v ∈ X) : False := by
  obtain ⟨u, v, w, -, -, -, o1, o2, o3, a, b, d⟩ := hx.uncolourable {v | x v ∈ c}
    fun v hv w hw _ => h.orth _ hv _ hw
  rcases h.base _ (hX u) _ (hX v) _ (hX w) (hx.ne_zero u) (hx.ne_zero v) (hx.ne_zero w) o1 o2 o3
    with k | k | k
  exacts [a k, b k, d k]

/-- Any Kochen-Specker system, finite or not, whose interior rays lie in `X(t)` gives (1). -/
theorem sameParity_of_ks {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {V : Type} {x : V → E} (hx : IsKS x)
    (hX : ∀ v, InProgInterior t (x v)) : SameParity t := by
  by_contra hS
  obtain ⟨c, hc⟩ := colouring h0 h1 hS
  exact hc.not_ks hx hX

/-! ### The other direction: representatives, and compactness -/

/-- One vector for every ray of `X(t)`: nonzero, the first nonzero coordinate is 1. -/
def Rep (t : ℝ) : Type := {p : E // p ≠ 0 ∧ InProg t p ∧
  (p 0 = 1 ∨ (p 0 = 0 ∧ p 1 = 1) ∨ (p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 1))}

/-- All of `X(t)`. -/
def allRays (t : ℝ) : Rep t → E := Subtype.val

theorem InProg.smul {t : ℝ} {p : E} (h : InProg t p) (r : ℝ) : InProg t (r • p) := by
  intro i j hi hj
  simp only [PiLp.smul_apply, smul_eq_mul, mul_ne_zero_iff] at hi hj ⊢
  rw [mul_div_mul_left _ _ hi.1]
  exact h i j hi.2 hj.2

theorem exists_rep {t : ℝ} {p : E} (hp : p ≠ 0) (h : InProg t p) :
    ∃ v : Rep t, ∃ r : ℝ, r ≠ 0 ∧ allRays t v = r • p := by
  have key : ∀ i, p i ≠ 0 → (p i)⁻¹ • p ≠ 0 ∧ InProg t ((p i)⁻¹ • p) := fun i hi =>
    ⟨smul_ne_zero (inv_ne_zero hi) hp, h.smul _⟩
  by_cases h0 : p 0 = 0
  · by_cases h1 : p 1 = 0
    · have h2 : p 2 ≠ 0 := fun h2 => hp (by ext i; fin_cases i <;> assumption)
      exact ⟨⟨_, (key 2 h2).1, (key 2 h2).2, by simp [h0, h1, h2]⟩, _, inv_ne_zero h2, rfl⟩
    · exact ⟨⟨_, (key 1 h1).1, (key 1 h1).2, by simp [h0, h1]⟩, _, inv_ne_zero h1, rfl⟩
  · exact ⟨⟨_, (key 0 h0).1, (key 0 h0).2, by simp [h0]⟩, _, inv_ne_zero h0, rfl⟩

theorem allRays_not_parallel {t : ℝ} (v w : Rep t) (hvw : v ≠ w) (r : ℝ) :
    allRays t w ≠ r • allRays t v := by
  intro e
  apply hvw
  apply Subtype.ext
  have hp := v.2.1
  have hq := w.2.1
  have hp' := v.2.2.2
  have hq' := w.2.2.2
  change w.1 = r • v.1 at e
  clear hvw
  generalize v.1 = p at *
  generalize w.1 = q at *
  have c : ∀ i, q i = r * p i := fun i => by rw [e]; simp
  have hr : r ≠ 0 := fun h => hq (by rw [e, h, zero_smul])
  have r1 : r = 1 := by
    have c0 := c 0; have c1 := c 1; have c2 := c 2
    rcases hp' with h | ⟨h, h'⟩ | ⟨h, h', h''⟩
    · rw [h] at c0
      rcases hq' with g | ⟨g, g'⟩ | ⟨g, g', g''⟩
      · linarith
      · exact absurd (by linarith) hr
      · exact absurd (by linarith) hr
    · rw [h] at c0; rw [h'] at c1
      rcases hq' with g | ⟨g, g'⟩ | ⟨g, g', g''⟩
      · rw [g] at c0; norm_num at c0
      · linarith
      · exact absurd (by linarith) hr
    · rw [h] at c0; rw [h'] at c1; rw [h''] at c2
      rcases hq' with g | ⟨g, g'⟩ | ⟨g, g', g''⟩
      · rw [g] at c0; norm_num at c0
      · rw [g'] at c1; norm_num at c1
      · linarith
  rw [e, r1, one_smul]

theorem inProg_pw {t : ℝ} (h0 : 0 < t) {x y z : ℝ} (hx : Pw t x) (hy : Pw t y) (hz : Pw t z) :
    InProg t !₂[x, y, z] := by
  have key : ∀ {x y : ℝ}, Pw t x → Pw t y → x ≠ 0 → y ≠ 0 → ∃ n : ℤ, |x / y| = t ^ n := by
    have ab : ∀ {x : ℝ}, Pw t x → x ≠ 0 → ∃ n : ℤ, |x| = t ^ n := by
      rintro x (rfl | ⟨n, rfl | rfl⟩) hx
      · exact absurd rfl hx
      · exact ⟨n, abs_of_pos (zpow_pos h0 n)⟩
      · exact ⟨n, by rw [abs_neg, abs_of_pos (zpow_pos h0 n)]⟩
    intro x y hx hy nx ny
    obtain ⟨n, hn⟩ := ab hx nx
    obtain ⟨m, hm⟩ := ab hy ny
    exact ⟨n - m, by rw [abs_div, hn, hm, zpow_sub₀ h0.ne']⟩
  intro i j hi hj
  have c : ∀ i, Pw t ((!₂[x, y, z] : E) i) := by intro i; fin_cases i <;> assumption
  exact key (c i) (c j) hi hj

/-- **Section 3, infinite form with side bases.**  If (1) holds, no set of rays of `X(t)` without two
orthogonal members meets every base that contains a ray with a coordinate 0. -/
theorem allRays_side {t : ℝ} (h0 : 0 < t) (hS : SameParity t) (c : Set (Rep t))
    (hc : ∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪allRays t v, allRays t w⟫_ℝ ≠ 0) :
    ∃ b : Fin 3 → Rep t, CosineField.IsAxes (allRays t ∘ b) ∧ (∃ i, allRays t (b 2) i = 0) ∧
      ∀ i, b i ∉ c := by
  by_contra hno
  push Not at hno
  obtain ⟨a, b, -, -, hp, H⟩ := hS
  -- the colouring of triples of coordinates
  let P : ℝ → ℝ → ℝ → Prop := fun x y z => ∃ v ∈ c, ∃ r : ℝ, r ≠ 0 ∧ allRays t v = r • !₂[x, y, z]
  have nz : ∀ {x y z : ℝ}, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → (!₂[x, y, z] : E) ≠ 0 := by
    intro x y z h e
    have e0 := congrArg (fun p : E => p 0) e
    have e1 := congrArg (fun p : E => p 1) e
    have e2 := congrArg (fun p : E => p 2) e
    simp at e0 e1 e2
    tauto
  have inn : ∀ x y z u v w : ℝ, ⟪(!₂[x, y, z] : E), !₂[u, v, w]⟫_ℝ = x * u + y * v + z * w := by
    intro x y z u v w; rw [inner_dot]; simp [dot]
  have col : Col t P := by
    constructor
    · rintro x y z u v w - - - - - - n1 n2 o ⟨p, hp, r, hr, e⟩ ⟨q, hq, s, hs, e'⟩
      have o' : ⟪allRays t p, allRays t q⟫_ℝ = 0 := by
        rw [e, e', real_inner_smul_left, real_inner_smul_right, inn, o]; simp
      refine hc p hp q hq ?_ o'
      rintro rfl
      exact p.2.1 (inner_self_eq_zero.1 o')
    · intro x y z u v w k l m a1 a2 a3 a4 a5 a6 a7 a8 a9 n1 n2 n3 hz o1 o2 o3
      obtain ⟨p, r1, hr1, e1⟩ := exists_rep (nz n1) (inProg_pw h0 a1 a2 a3)
      obtain ⟨q, r2, hr2, e2⟩ := exists_rep (nz n2) (inProg_pw h0 a4 a5 a6)
      obtain ⟨s, r3, hr3, e3⟩ := exists_rep (nz n3) (inProg_pw h0 a7 a8 a9)
      have o1' : ⟪allRays t p, allRays t q⟫_ℝ = 0 := by
        rw [e1, e2, real_inner_smul_left, real_inner_smul_right, inn, o1]; simp
      have o2' : ⟪allRays t p, allRays t s⟫_ℝ = 0 := by
        rw [e1, e3, real_inner_smul_left, real_inner_smul_right, inn, o2]; simp
      have o3' : ⟪allRays t q, allRays t s⟫_ℝ = 0 := by
        rw [e2, e3, real_inner_smul_left, real_inner_smul_right, inn, o3]; simp
      obtain ⟨i, hi⟩ := hno ![p, q, s] ⟨fun i => (![p, q, s] i).2.1, fun i j hij => by
          have o1'' := o1'; have o2'' := o2'; have o3'' := o3'
          rw [real_inner_comm] at o1'' o2'' o3''
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption⟩
        (by
          change ∃ i, allRays t s i = 0
          rw [e3]
          rcases hz with rfl | rfl | rfl
          exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩])
      fin_cases i
      · exact Or.inl ⟨p, hi, r1, hr1, e1⟩
      · exact Or.inr (Or.inl ⟨q, hi, r2, hr2, e2⟩)
      · exact Or.inr (Or.inr ⟨s, hi, r3, hr3, e3⟩)
  exact col.false h0.ne' (a := a) (b := b) (by omega) (by simpa using H)

/-- All rays of `X(t)` together are a Kochen-Specker system if (1) holds. -/
theorem allRays_isKS {t : ℝ} (h0 : 0 < t) (hS : SameParity t) : IsKS (allRays t) := by
  refine ⟨fun v => v.2.1, allRays_not_parallel, fun c hc => ?_⟩
  obtain ⟨b, hb, -, hn⟩ := allRays_side h0 hS c hc
  have ne : ∀ i j, i ≠ j → b i ≠ b j := fun i j hij e => by
    have := hb.orth i j hij
    simp only [Function.comp, e] at this
    exact hb.ne_zero j (inner_self_eq_zero.1 this)
  exact ⟨b 0, b 1, b 2, ne 0 1 (by decide), ne 0 2 (by decide), ne 1 2 (by decide),
    hb.orth 0 1 (by decide), hb.orth 0 2 (by decide), hb.orth 1 2 (by decide), hn 0, hn 1, hn 2⟩

/-- Compactness for a prescribed set `B` of bases. -/
theorem compact {V : Type} (x : V → E) (B : Set (Fin 3 → V))
    (h : ∀ c : Set V, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪x v, x w⟫_ℝ ≠ 0) → ∃ b ∈ B, ∀ i, b i ∉ c) :
    ∃ T : Finset (Fin 3 → V), (∀ b ∈ T, b ∈ B) ∧
      ∀ c : Set V, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪x v, x w⟫_ℝ ≠ 0) → ∃ b ∈ T, ∀ i, b i ∉ c := by
  classical
  let K : Set (V → Bool) := {c | ∀ v w, c v = true → c w = true → v ≠ w → ⟪x v, x w⟫_ℝ ≠ 0}
  let Z : B → Set (V → Bool) := fun b => {c | ∃ i, c (b.1 i) = true}
  have ev : ∀ v, IsClosed {c : V → Bool | c v = true} := fun v =>
    isClosed_eq (continuous_apply v) continuous_const
  have ev' : ∀ v, IsClosed {c : V → Bool | ¬c v = true} := fun v => by
    have : {c : V → Bool | ¬c v = true} = {c | c v = false} := by ext c; simp
    rw [this]; exact isClosed_eq (continuous_apply v) continuous_const
  have hK : IsClosed K := by
    have : K = ⋂ v, ⋂ w, ({c | ¬c v = true} ∪ ({c | ¬c w = true} ∪
        {_c | v ≠ w → ⟪x v, x w⟫_ℝ ≠ 0})) := by
      ext c; simp only [K, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union]
      exact forall_congr' fun v => forall_congr' fun w => by tauto
    rw [this]
    exact isClosed_iInter fun v => isClosed_iInter fun w =>
      (ev' v).union ((ev' w).union isClosed_const)
  have hZ : ∀ b, IsClosed (Z b) := fun b => by
    have : Z b = ⋃ i, {c | c (b.1 i) = true} := by ext c; simp [Z]
    rw [this]; exact isClosed_iUnion_of_finite fun i => ev _
  have e : K ∩ ⋂ b, Z b = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro c ⟨hc, hb⟩
    obtain ⟨b, hB, hn⟩ := h {v | c v = true} (fun v hv w hw => hc v w hv hw)
    obtain ⟨i, hi⟩ := Set.mem_iInter.1 hb ⟨b, hB⟩
    exact hn i hi
  obtain ⟨T, hT⟩ := hK.isCompact.elim_finite_subfamily_closed Z hZ
    (Set.disjoint_iff_inter_eq_empty.2 e)
  refine ⟨T.image Subtype.val, fun b hb => ?_, fun c hc => ?_⟩
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hb; exact b.2
  · by_contra h
    push Not at h
    have : (fun v => decide (v ∈ c)) ∈ K ∩ ⋂ b ∈ T, Z b := by
      refine ⟨fun v w hv hw => hc v (by simpa using hv) w (by simpa using hw), ?_⟩
      simp only [Set.mem_iInter]
      intro b hb
      obtain ⟨i, hi⟩ := h b.1 (Finset.mem_image_of_mem _ hb)
      exact ⟨i, by simpa using hi⟩
    rw [Set.disjoint_iff_inter_eq_empty.1 hT] at this
    exact this

/-- **Section 3, with the bases.**  If (1) holds there are finitely many rays `x` of `X(t)` and a
list `T` of bases of them, each with a ray in a coordinate plane (`x (b 2)`), such that no set of
rays without two orthogonal members meets all bases of `T`. -/
theorem side_bases {t : ℝ} (h0 : 0 < t) (hS : SameParity t) :
    ∃ (V : Type) (_ : Fintype V) (x : V → E) (T : Finset (Fin 3 → V)), IsKS x ∧
      (∀ v, InProg t (x v)) ∧
      (∀ b ∈ T, CosineField.IsAxes (x ∘ b) ∧ ∃ i, x (b 2) i = 0) ∧
      ∀ c : Set V, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪x v, x w⟫_ℝ ≠ 0) → ∃ b ∈ T, ∀ i, b i ∉ c := by
  classical
  obtain ⟨T, hT, hu⟩ := compact (allRays t)
    {b | CosineField.IsAxes (allRays t ∘ b) ∧ ∃ i, allRays t (b 2) i = 0} fun c hc => by
      obtain ⟨b, h1, h2, h3⟩ := allRays_side h0 hS c hc
      exact ⟨b, ⟨h1, h2⟩, h3⟩
  let S : Finset (Rep t) := T.biUnion fun b => Finset.univ.image b
  have mem : ∀ b ∈ T, ∀ i, b i ∈ S := fun b hb i =>
    Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  let x : S → E := fun v => allRays t v.1
  let T' : Finset (Fin 3 → S) := T.attach.image fun b i => ⟨b.1 i, mem b.1 b.2 i⟩
  have prop : ∀ b ∈ T', CosineField.IsAxes (x ∘ b) ∧ ∃ i, x (b 2) i = 0 := by
    intro b hb
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hb
    exact hT b.1 b.2
  have unc : ∀ c : Set S, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪x v, x w⟫_ℝ ≠ 0) →
      ∃ b ∈ T', ∀ i, b i ∉ c := by
    intro c hc
    obtain ⟨b, hb, hn⟩ := hu (Subtype.val '' c) (by
      rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hvw
      exact hc v hv w hw fun e => hvw (by rw [e]))
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach T ⟨b, hb⟩),
      fun i hi => hn i ⟨_, hi, rfl⟩⟩
  refine ⟨S, inferInstance, x, T', ⟨fun v => v.1.2.1, fun v w hvw => allRays_not_parallel _ _
    fun e => hvw (Subtype.ext e), fun c hc => ?_⟩, fun v => v.1.2.2.1, prop, unc⟩
  obtain ⟨b, hb', hn⟩ := unc c hc
  have hb := (prop b hb').1
  have ne : ∀ i j, i ≠ j → b i ≠ b j := fun i j hij e => by
    have := hb.orth i j hij
    simp only [Function.comp, e] at this
    exact hb.ne_zero j (inner_self_eq_zero.1 this)
  exact ⟨b 0, b 1, b 2, ne 0 1 (by decide), ne 0 2 (by decide), ne 1 2 (by decide),
    hb.orth 0 1 (by decide), hb.orth 0 2 (by decide), hb.orth 1 2 (by decide), hn 0, hn 1, hn 2⟩

/-- **Theorem (math-model 049).**  Let `0 < t < 1`.  There is a finite Kochen-Specker system all of
whose ratios of nonzero coordinates (within one ray) are `± tⁿ`, `n` an integer, if and only if
`t^a + t^b = 1` for positive integers `a`, `b` of the same parity. -/
theorem finite_ks_iff {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (∃ (V : Type) (_ : Fintype V) (x : V → E), IsKS x ∧ ∀ v, InProg t (x v)) ↔
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a % 2 = b % 2 ∧ t ^ a + t ^ b = 1 := by
  constructor
  · rintro ⟨V, -, x, hx, hX⟩
    exact sameParity_of_ks h0 h1 hx fun v _ => hX v
  · intro h
    obtain ⟨V, i, x, -, hx, hX, -⟩ := side_bases h0 h
    exact ⟨V, i, x, hx, hX⟩

/-- **The same if only the rays without a coordinate 0 are restricted**; rays in the coordinate
planes may have any ratios. -/
theorem finite_ks_interior_iff {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (∃ (V : Type) (_ : Fintype V) (x : V → E), IsKS x ∧ ∀ v, InProgInterior t (x v)) ↔
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a % 2 = b % 2 ∧ t ^ a + t ^ b = 1 := by
  constructor
  · rintro ⟨V, -, x, hx, hX⟩
    exact sameParity_of_ks h0 h1 hx hX
  · intro h
    obtain ⟨V, i, x, -, hx, hX, -⟩ := side_bases h0 h
    exact ⟨V, i, x, hx, fun v _ => hX v⟩

end OneGenerator
