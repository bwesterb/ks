import LocalAngles.Cycle
import LocalAngles.Pentagon

/-! # Local isometries (049f, sections 3 and 4) -/

open scoped Matrix
open CriticalFields

namespace LocalAngles

variable {V : Type} {G : SimpleGraph V} {y y' : V → R3}

theorem Position.on (h : Position G y) {u v : V} (a : G.Adj u v) : ON (y u) (y v) :=
  ⟨h.unit u, h.unit v, (h.orth u v a.ne).2 a⟩

theorem Position.not_same (h : Position G y) {u v : V} (hs : Same (y u) (y v)) : u = v := by
  by_contra hn; exact h.cross u v hn hs.cross

/-- Three neighbours are enough. -/
theorem Position.twoNeighbours (h : Position G y) (hd : MinDegThree G) : TwoNeighbours G := by
  intro v
  obtain ⟨a, b, c, ab, ac, bc, va, vb, vc⟩ := hd v
  by_cases h1 : G.Adj a b
  · by_cases h2 : G.Adj a c
    · exact absurd (h.not_same (same_of_perp (h.cross v a va.ne) (h.unit b) (h.unit c) (h.on vb).vp
        (h.on h1).vp (h.on vc).vp (h.on h2).vp)) bc
    · exact ⟨a, c, ac, va, vc, h2⟩
  · exact ⟨a, b, ab, va, vb, h1⟩

theorem same_of_dot {a b : R3} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (h : (a ⬝ᵥ b) ^ 2 = 1) : Same a b :=
  same_of_cross ha hb ((cross_zero_iff a b).2 (by rw [ha, hb]; linear_combination -h))

/-- Products of the two coordinates in the plane of `N(u)`: equal in both positions up to one sign. -/
theorem side_sign (h : Position G y) (h' : Position G y') (hL : SameLocal G y y') (h2 : TwoNeighbours G)
    {u v : V} (uv : G.Adj u v) : ∃ σ : ℝ, σ ^ 2 = 1 ∧ ∀ w, G.Adj u w →
      (y' w ⬝ᵥ y' v) * (y' w ⬝ᵥ (y' u ⨯₃ y' v)) = σ * ((y w ⬝ᵥ y v) * (y w ⬝ᵥ (y u ⨯₃ y v))) := by
  have dec : ∀ {y : V → R3}, Position G y → ∀ w z, G.Adj u w → G.Adj u z →
      y w ⬝ᵥ y z = (y w ⬝ᵥ y v) * (y z ⬝ᵥ y v) + (y w ⬝ᵥ (y u ⨯₃ y v)) * (y z ⬝ᵥ (y u ⨯₃ y v)) := by
    intro y h w z uw uz
    have := pt_dot (h.on uv) (fr (y u) (y v) (y w)) (fr (y u) (y v) (y z))
    rw [pt_fr (h.on uv), pt_fr (h.on uv)] at this
    rw [this]
    simp [fr, dotProduct, Fin.sum_univ_three]
    left
    have := (h.on uw).vp
    simpa [dotProduct, Fin.sum_univ_three] using this
  have al : ∀ w, G.Adj u w → (y w ⬝ᵥ y v) ^ 2 = (y' w ⬝ᵥ y' v) ^ 2 := fun w uw => hL u w v uw uv
  have be : ∀ w, G.Adj u w → (y w ⬝ᵥ (y u ⨯₃ y v)) ^ 2 = (y' w ⬝ᵥ (y' u ⨯₃ y' v)) ^ 2 := fun w uw => by
    have a := dec h w w uw uw; have b := dec h' w w uw uw
    rw [h.unit] at a; rw [h'.unit] at b
    linear_combination b - a - al w uw
  have pr : ∀ w z, G.Adj u w → G.Adj u z →
      ((y w ⬝ᵥ y v) * (y w ⬝ᵥ (y u ⨯₃ y v))) * ((y z ⬝ᵥ y v) * (y z ⬝ᵥ (y u ⨯₃ y v))) =
      ((y' w ⬝ᵥ y' v) * (y' w ⬝ᵥ (y' u ⨯₃ y' v))) * ((y' z ⬝ᵥ y' v) * (y' z ⬝ᵥ (y' u ⨯₃ y' v))) := by
    intro w z uw uz
    have e := hL u w z uw uz
    rw [dec h w z uw uz, dec h' w z uw uz] at e
    have a1 := al w uw; have a2 := al z uz; have b1 := be w uw; have b2 := be z uz
    linear_combination (1/2) * e - (1/2) * (y z ⬝ᵥ y v) ^ 2 * a1 - (1/2) * (y' w ⬝ᵥ y' v) ^ 2 * a2
      - (1/2) * (y z ⬝ᵥ (y u ⨯₃ y v)) ^ 2 * b1 - (1/2) * (y' w ⬝ᵥ (y' u ⨯₃ y' v)) ^ 2 * b2
  -- a neighbour with product not 0
  obtain ⟨w₀, uw₀, h0⟩ : ∃ w, G.Adj u w ∧ (y w ⬝ᵥ y v) * (y w ⬝ᵥ (y u ⨯₃ y v)) ≠ 0 := by
    by_contra hn
    push Not at hn
    have cls : ∀ w, G.Adj u w → w = v ∨ Same (y w) (y u ⨯₃ y v) := by
      intro w uw
      rcases mul_eq_zero.1 (hn w uw) with e | e
      · right
        exact same_of_perp (h.cross u v uv.ne) (h.unit w) (h.on uv).ww (h.on uw).vp e
          (by rw [dotProduct_comm]; exact dot_self_cross _ _) (by rw [dotProduct_comm]; exact dot_cross_self _ _)
      · left
        exact h.not_same (same_of_perp (h.on uv).right.cross_ne (h.unit w) (h.unit v) (h.on uw).vp e
          (h.on uv).vp (dot_cross_self _ _))
    obtain ⟨a, b, ab, ua, ub, nab⟩ := h2 u
    have orth : ∀ a, Same (y a) (y u ⨯₃ y v) → y v ⬝ᵥ y a = 0 := by
      rintro a (e | e) <;> rw [e] <;> simp
    rcases cls a ua with rfl | ea <;> rcases cls b ub with rfl | eb
    · exact ab rfl
    · exact nab ((h.orth _ _ ab).1 (orth b eb))
    · exact nab ((h.orth _ _ ab.symm).1 (orth a ea)).symm
    · exact ab (h.not_same (ea.trans eb.symm))
  set p0 := (y w₀ ⬝ᵥ y v) * (y w₀ ⬝ᵥ (y u ⨯₃ y v)) with hp0
  set q0 := (y' w₀ ⬝ᵥ y' v) * (y' w₀ ⬝ᵥ (y' u ⨯₃ y' v)) with hq0
  have hq : p0 * p0 = q0 * q0 := pr w₀ w₀ uw₀ uw₀
  have hq0 : q0 ≠ 0 := fun e => h0 (by rw [e, mul_zero] at hq; exact mul_self_eq_zero.1 hq)
  refine ⟨p0 / q0, by rw [div_pow, sq, sq, hq]; exact div_self (mul_self_ne_zero.2 hq0), fun w uw => ?_⟩
  have := pr w w₀ uw uw₀
  rw [div_mul_eq_mul_div, eq_div_iff hq0, ← this]; ring

/-- **Section 3: existence of the local isometry** at the edge `uv`. -/
theorem exists_carries (h : Position G y) (h' : Position G y') (hL : SameLocal G y y') (h2 : TwoNeighbours G)
    {u v : V} (uv : G.Adj u v) : ∃ T, Carries G y y' u v T := by
  obtain ⟨σ, s1, hσ⟩ := side_sign h h' hL h2 uv
  obtain ⟨τ, t1, hτ⟩ := side_sign h h' hL h2 uv.symm
  have o := h.on uv; have o' := h'.on uv
  have o1 : ON (σ • y' u) (τ • y' v) := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, o'.pp, o'.vv, o'.pv]
    · linear_combination s1
    · linear_combination t1
    · ring
  obtain ⟨T, hT, Tu, Tv⟩ := exists_rot o o1
  refine ⟨T, hT, fun w hw => ?_⟩
  refine same_of_dot (by rw [hT.dot, h.unit]) (h'.unit w) ?_
  have e : T (y w) ⬝ᵥ y' w = (y w ⬝ᵥ y u) * (σ * (y' w ⬝ᵥ y' u)) + (y w ⬝ᵥ y v) * (τ * (y' w ⬝ᵥ y' v))
      + (y w ⬝ᵥ (y u ⨯₃ y v)) * (σ * τ * (y' w ⬝ᵥ (y' u ⨯₃ y' v))) := by
    nth_rw 1 [← pt_fr o (y w)]
    rw [hT.pt, Tu, Tv]
    rw [dotProduct_comm]
    simp only [pt, fr, dotProduct_add, dotProduct_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have len : ∀ {y : V → R3}, Position G y →
      (y w ⬝ᵥ y u) ^ 2 + (y w ⬝ᵥ y v) ^ 2 + (y w ⬝ᵥ (y u ⨯₃ y v)) ^ 2 = 1 := by
    intro y h
    have := pt_dot (h.on uv) (fr (y u) (y v) (y w)) (fr (y u) (y v) (y w))
    rw [pt_fr (h.on uv), h.unit] at this
    rw [this]; simp [fr, dotProduct, Fin.sum_univ_three, sq]
  have l1 := len h; have l2 := len h'
  rw [e]
  rcases hw with hw | hw
  · have z := (h.on hw).vp; have z' := (h'.on hw).vp
    have a := hL u w v hw uv; have b := hσ w hw
    rw [z] at l1 ⊢; rw [z'] at l2 ⊢
    set α := y w ⬝ᵥ y v; set β := y w ⬝ᵥ (y u ⨯₃ y v)
    set α' := y' w ⬝ᵥ y' v; set β' := y' w ⬝ᵥ (y' u ⨯₃ y' v)
    have b2 : β' ^ 2 = β ^ 2 := by linear_combination l2 - l1 + a
    have : (0 * (σ * 0) + α * (τ * α') + β * (σ * τ * β')) ^ 2 =
        τ ^ 2 * (α ^ 2 * α' ^ 2 + 2 * σ * (α * β) * (α' * β') + σ ^ 2 * (β ^ 2 * β' ^ 2)) := by ring
    rw [this, b, t1, b2, ← a]
    linear_combination (2 * (α * β) ^ 2 + β ^ 4) * s1 + (α ^ 2 + β ^ 2 + 1) * l1
  · have z := (h.on hw).vp; have z' := (h'.on hw).vp
    have a := hL v w u hw uv.symm; have b := hτ w hw
    have f : ∀ y : V → R3, y w ⬝ᵥ (y v ⨯₃ y u) = -(y w ⬝ᵥ (y u ⨯₃ y v)) := fun y => by
      rw [← cross_anticomm, dotProduct_neg]
    rw [f, f] at b
    rw [z] at l1 ⊢; rw [z'] at l2 ⊢
    set α := y w ⬝ᵥ y u; set β := y w ⬝ᵥ (y u ⨯₃ y v)
    set α' := y' w ⬝ᵥ y' u; set β' := y' w ⬝ᵥ (y' u ⨯₃ y' v)
    have b2 : β' ^ 2 = β ^ 2 := by linear_combination l2 - l1 + a
    have b' : α' * β' = τ * (α * β) := by linear_combination -b
    have : (α * (σ * α') + 0 * (τ * 0) + β * (σ * τ * β')) ^ 2 =
        σ ^ 2 * (α ^ 2 * α' ^ 2 + 2 * τ * (α * β) * (α' * β') + τ ^ 2 * (β ^ 2 * β' ^ 2)) := by ring
    rw [this, b', s1, b2, ← a]
    linear_combination (2 * (α * β) ^ 2 + β ^ 4) * t1 + (α ^ 2 + β ^ 2 + 1) * l1

/-- **Section 3: two rotations that agree on the rays of `N(v)`** differ by the identity or the half turn
about `v`. -/
theorem relative (h : Position G y) (h2 : TwoNeighbours G) {v : V} {S T : R3 ≃ₗ[ℝ] R3} (hS : IsRot S)
    (hT : IsRot T) (s : ∀ w, G.Adj v w → Same (S (y w)) (y' w)) (t : ∀ w, G.Adj v w → Same (T (y w)) (y' w)) :
    S⁻¹ * T = 1 ∨ S⁻¹ * T = half (y v) := by
  obtain ⟨a, b, ab, va, vb, nab⟩ := h2 v
  have key : ∀ w, G.Adj v w → Same ((S⁻¹ * T) (y w)) (y w) := by
    intro w vw
    have := ((t w vw).trans (s w vw).symm).map S⁻¹
    rwa [show S⁻¹ (S (y w)) = y w from S.symm_apply_apply _] at this
  exact fix_lines (hS.inv.mul hT) (h.on va) (h.on vb) (h.cross a b ab)
    (fun e => nab ((h.orth a b ab).1 e)) (key a va) (key b vb)

/-- **Section 3: uniqueness of the local isometry.** -/
theorem carries_unique (h : Position G y) (h2 : TwoNeighbours G) {u v : V} (uv : G.Adj u v)
    {S T : R3 ≃ₗ[ℝ] R3} (hS : Carries G y y' u v S) (hT : Carries G y y' u v T) : S = T := by
  have a := relative h h2 (v := u) hS.1 hT.1 (fun w hw => hS.2 w (Or.inl hw)) (fun w hw => hT.2 w (Or.inl hw))
  have b := relative h h2 (v := v) hS.1 hT.1 (fun w hw => hS.2 w (Or.inr hw)) (fun w hw => hT.2 w (Or.inr hw))
  rcases a with a | a
  · exact inv_mul_eq_one.1 a
  rcases b with b | b
  · exact inv_mul_eq_one.1 b
  · exact absurd (half_inj (h.unit u) (h.unit v) (a.symm.trans b)) (h.cross u v uv.ne)

/-- **Section 4, the lemma**: on an induced cycle of length 5, 6 or 7 all local isometries are equal. -/
theorem cycle_agree (h : Position G y) (h2 : TwoNeighbours G) {n : ℕ} [NeZero n] (hn : n = 5 ∨ n = 6 ∨ n = 7)
    {c : Fin n → V} (hc : IsInducedCycle G c) {T : Fin n → R3 ≃ₗ[ℝ] R3}
    (hT : ∀ i, Carries G y y' (c i) (c (i + 1)) (T i)) (i j : Fin n) : T i = T j := by
  classical
  have ring : Ring (y ∘ c) := ⟨fun i => h.unit _, fun i j hij => h.cross _ _ (hc.inj.ne hij),
    fun i j hij => (h.orth _ _ (hc.inj.ne hij)).trans (hc.adj i j)⟩
  have rel : ∀ i, (T (i - 1))⁻¹ * T i = 1 ∨ (T (i - 1))⁻¹ * T i = half (y (c i)) := by
    intro i
    refine relative h h2 (hT _).1 (hT _).1 (fun w hw => (hT (i - 1)).2 w (Or.inr ?_))
      (fun w hw => (hT i).2 w (Or.inl hw))
    rwa [sub_add_cancel]
  have prod : ((List.finRange n).map fun i => (T (i - 1))⁻¹ * T i).prod = 1 := by
    rcases hn with rfl | rfl | rfl
    · show (T 4)⁻¹ * T 0 * ((T 0)⁻¹ * T 1 * ((T 1)⁻¹ * T 2 * ((T 2)⁻¹ * T 3 * ((T 3)⁻¹ * T 4 * 1)))) = 1
      group
    · show (T 5)⁻¹ * T 0 * ((T 0)⁻¹ * T 1 * ((T 1)⁻¹ * T 2 * ((T 2)⁻¹ * T 3 * ((T 3)⁻¹ * T 4 *
        ((T 4)⁻¹ * T 5 * 1))))) = 1
      group
    · show (T 6)⁻¹ * T 0 * ((T 0)⁻¹ * T 1 * ((T 1)⁻¹ * T 2 * ((T 2)⁻¹ * T 3 * ((T 3)⁻¹ * T 4 *
        ((T 4)⁻¹ * T 5 * ((T 5)⁻¹ * T 6 * 1)))))) = 1
      group
  have none : ∀ i, (T (i - 1))⁻¹ * T i = 1 := by
    by_contra hne
    push Not at hne
    obtain ⟨i, hi⟩ := hne
    refine ring.word_ne hn (fun i => decide ((T (i - 1))⁻¹ * T i ≠ 1)) ⟨i, by simpa using hi⟩ (Eq.trans ?_ prod)
    refine congrArg List.prod ?_
    refine List.map_congr_left fun j _ => ?_
    by_cases hj : (T (j - 1))⁻¹ * T j = 1
    · simp [hj]
    · simp only [ne_eq, hj, not_false_eq_true, decide_true, ite_true]
      exact ((rel j).resolve_left hj).symm
  have step : ∀ i, T (i + 1) = T i := fun i => by
    have := none (i + 1)
    rw [add_sub_cancel_right] at this
    exact (inv_mul_eq_one.1 this).symm
  have all : ∀ k : ℕ, T (Fin.ofNat n k) = T 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have : Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by ext; simp [Fin.val_add]
      rw [this, step, ih]
  have e : ∀ i : Fin n, T i = T 0 := fun i => by
    rw [← all i.1]; congr 1; ext; simp
  rw [e i, e j]

/-! ### Edges as unordered pairs; the classes -/

/-- `T` is the local isometry at the edge `e`. -/
def CarriesE (y y' : V → R3) (e : G.edgeSet) (T : R3 ≃ₗ[ℝ] R3) : Prop :=
  IsRot T ∧ ∀ u ∈ e.1, ∀ w, G.Adj u w → Same (T (y w)) (y' w)

theorem carriesE_iff {u v : V} (uv : G.Adj u v) {T : R3 ≃ₗ[ℝ] R3} (e : G.edgeSet) (he : e.1 = s(u, v)) :
    CarriesE y y' e T ↔ Carries G y y' u v T := by
  unfold CarriesE Carries
  rw [he]
  refine and_congr_right fun _ => ⟨fun h w hw => ?_, fun h z hz w hw => h w ?_⟩
  · rcases hw with hw | hw
    · exact h u (Sym2.mem_mk_left _ _) w hw
    · exact h v (Sym2.mem_mk_right _ _) w hw
  · rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact Or.inl hw
    · exact Or.inr hw

theorem edge_rep (e : G.edgeSet) : ∃ u v, G.Adj u v ∧ e.1 = s(u, v) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ u v => exact ⟨u, v, he, rfl⟩

theorem exists_carriesE (h : Position G y) (h' : Position G y') (hL : SameLocal G y y') (h2 : TwoNeighbours G)
    (e : G.edgeSet) : ∃ T, CarriesE y y' e T := by
  obtain ⟨u, v, uv, he⟩ := edge_rep e
  obtain ⟨T, hT⟩ := exists_carries h h' hL h2 uv
  exact ⟨T, (carriesE_iff uv e he).2 hT⟩

theorem carriesE_unique (h : Position G y) (h2 : TwoNeighbours G) {e : G.edgeSet} {S T : R3 ≃ₗ[ℝ] R3}
    (hS : CarriesE y y' e S) (hT : CarriesE y y' e T) : S = T := by
  obtain ⟨u, v, uv, he⟩ := edge_rep e
  exact carries_unique h h2 uv ((carriesE_iff uv e he).1 hS) ((carriesE_iff uv e he).1 hT)

/-- All edges of one class have the same local isometry. -/
theorem class_agree (h : Position G y) (h' : Position G y') (hL : SameLocal G y y') (h2 : TwoNeighbours G)
    {e f : G.edgeSet} (hef : edgeSetoid G e f) {T : R3 ≃ₗ[ℝ] R3} (hT : CarriesE y y' e T) : CarriesE y y' f T := by
  have key : ∀ e f : G.edgeSet, OnShortCycle G e f → ∀ T, CarriesE y y' e T ↔ CarriesE y y' f T := by
    rintro e f ⟨n, _, c, hn, hc, i, j, he, hf⟩ T
    have adj : ∀ i, G.Adj (c i) (c (i + 1)) := fun i => (hc.adj _ _).2 (Or.inl rfl)
    choose R hR using fun i => exists_carries h h' hL h2 (adj i)
    rw [carriesE_iff (adj i) e he, carriesE_iff (adj j) f hf]
    have := cycle_agree h h2 hn hc hR i j
    constructor <;> intro hT
    · rw [carries_unique h h2 (adj i) hT (hR i), this]; exact hR j
    · rw [carries_unique h h2 (adj j) hT (hR j), ← this]; exact hR i
  have : ∀ e f : G.edgeSet, Relation.EqvGen (OnShortCycle G) e f → ∀ T, CarriesE y y' e T ↔ CarriesE y y' f T := by
    intro e f hef
    induction hef with
    | rel _ _ h => exact key _ _ h
    | refl _ => exact fun T => Iff.rfl
    | symm _ _ _ ih => exact fun T => (ih T).symm
    | trans _ _ _ _ _ ih1 ih2 => exact fun T => (ih1 T).trans (ih2 T)
  exact (this e f hef T).1 hT

/-- **Section 4, the graph criterion, for positions**: if the neighbourhoods of one class generate the graph,
then two positions with the same local squared cosines differ by a rotation, up to signs. -/
theorem congruent_of_class (h : Position G y) (h' : Position G y') (hL : SameLocal G y y') (h2 : TwoNeighbours G)
    (e : G.edgeSet) (hg : Generates G (classNbhd G e)) : ∃ T, IsRot T ∧ ∀ w, Same (T (y w)) (y' w) := by
  obtain ⟨T, hT⟩ := exists_carriesE h h' hL h2 e
  refine ⟨T, hT.1, hg.all ?_ fun w a b ha hb ab wa wb => ?_⟩
  · rintro w ⟨f, hf, u, hu, uw⟩
    exact (class_agree h h' hL h2 hf hT).2 u hu w uw
  · have z : ∀ a, Same (T (y a)) (y' a) → G.Adj w a → T (y w) ⬝ᵥ y' a = 0 := by
      intro a ha wa
      have : T (y w) ⬝ᵥ T (y a) = 0 := by rw [hT.1.dot]; exact (h.on wa).pv
      rcases ha with e | e
      · rw [← e]; exact this
      · rw [← neg_eq_iff_eq_neg.2 e, dotProduct_neg, this, neg_zero]
    exact same_of_perp (h'.cross a b ab) (by rw [hT.1.dot, h.unit]) (h'.unit w) (z a ha wa) (z b hb wb)
      (h'.on wa).pv (h'.on wb).pv

end LocalAngles
