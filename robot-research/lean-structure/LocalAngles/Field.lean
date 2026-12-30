import LocalAngles.Local
import LocalAngles.Roots
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # From local isometries to fields (049f, sections 3 and 4) -/

open scoped InnerProductSpace Matrix
open TriangleRules CosineField CriticalFields

namespace LocalAngles

variable {V : Type}

/-! ### A position in the field of square roots -/

/-- Coordinates in a frame, scaled to length 1. -/
noncomputable def unitPos (x : V → E) (e : Fin 3 → E) (v : V) : R3 := ‖x v‖⁻¹ • coord e (x v)

theorem unitPos_position {x : V → E} (hx : Rays x) {e : Fin 3 → E} (he : IsAxes e) :
    Position (orthGraph x) (unitPos x e) := by
  have n0 : ∀ v, ‖x v‖⁻¹ ≠ 0 := fun v => inv_ne_zero (norm_ne_zero_iff.2 (hx.ne_zero v))
  refine ⟨fun v => ?_, fun v w h => ?_, fun v w h => ?_⟩
  · rw [unitPos, smul_dotProduct, dotProduct_smul, ← inner_coord he, real_inner_self_eq_norm_sq, smul_eq_mul,
      smul_eq_mul]
    have := norm_ne_zero_iff.2 (hx.ne_zero v)
    field_simp
  · simp only [unitPos, map_smul, LinearMap.smul_apply]
    exact smul_ne_zero (n0 w) (smul_ne_zero (n0 v) (coord_cross he (hx.ne_zero v) (hx.not_parallel v w h)))
  · rw [unitPos, unitPos, smul_dotProduct, dotProduct_smul, ← inner_coord he, orthGraph_adj]
    simp [n0, h]

theorem unitPos_sq {x : V → E} {e : Fin 3 → E} (he : IsAxes e) (v w : V) :
    (unitPos x e v ⬝ᵥ unitPos x e w) ^ 2 = cosSq (x v) (x w) := by
  rw [unitPos, unitPos, smul_dotProduct, dotProduct_smul, ← inner_coord he, cosSq, smul_eq_mul, smul_eq_mul,
    mul_pow, mul_pow, inv_pow, inv_pow, div_eq_mul_inv, mul_inv]; ring

theorem adj_ne_zero {x : V → E} (hx : Rays x) {u v : V} (uv : (orthGraph x).Adj u v) :
    ∃ e, IsAxes e ∧ unitPos x e u = ![1, 0, 0] ∧ unitPos x e v = ![0, 1, 0] := by
  obtain ⟨e, he, e0, e1⟩ := exists_axes (hx.ne_zero u) (hx.ne_zero v) uv.2
  have nu := norm_ne_zero_iff.2 (hx.ne_zero u); have nv := norm_ne_zero_iff.2 (hx.ne_zero v)
  have o := he.orth
  refine ⟨e, he, ?_, ?_⟩
  · ext i; rw [unitPos, ← e0]; fin_cases i
    · simp only [Pi.smul_apply, coord, smul_eq_mul, real_inner_self_eq_norm_sq, Fin.zero_eta]
      rw [e0]; field_simp; simp
    · simp [coord, o 0 1 (by decide)]
    · simp [coord, o 0 2 (by decide)]
  · ext i; rw [unitPos, ← e1]; fin_cases i
    · simp [coord, o 1 0 (by decide)]
    · simp only [Pi.smul_apply, coord, smul_eq_mul, real_inner_self_eq_norm_sq, Fin.mk_one]
      rw [e1]; field_simp; simp
    · simp [coord, o 1 2 (by decide)]

/-- Walking through the graph: all coordinates are in the field of square roots over `L`. -/
theorem coords_mem {G : SimpleGraph V} {y : V → R3} (hP : Position G y) {L : Subfield ℝ}
    (hL : ∀ u v w, G.Adj u v → G.Adj u w → (y v ⬝ᵥ y w) ^ 2 ∈ L) (hG : G.Connected) {u v : V} (uv : G.Adj u v)
    (hu : In (rootField L).toSubfield (y u)) (hv : In (rootField L).toSubfield (y v)) (w : V) :
    In (rootField L).toSubfield (y w) := by
  set K := (rootField L).toSubfield with hK
  have LK : ∀ r ∈ L, r ∈ K := fun r hr => (rootField L).algebraMap_mem ⟨r, hr⟩
  have root : ∀ r : ℝ, r ^ 2 ∈ L → r ∈ K := fun r hr => IntermediateField.subset_adjoin L _ hr
  have step : ∀ a b c, G.Adj a b → G.Adj b c → In K (y a) → In K (y b) → In K (y c) := by
    intro a b c ab bc ha hb
    have o := hP.on ab
    have z := (hP.on bc).vp
    have h1 : (y c ⬝ᵥ y a) ^ 2 ∈ L := hL b c a bc ab.symm
    have len : (y c ⬝ᵥ y a) ^ 2 + (y c ⬝ᵥ (y a ⨯₃ y b)) ^ 2 = 1 := by
      have := pt_dot o (fr (y a) (y b) (y c)) (fr (y a) (y b) (y c))
      rw [pt_fr o, hP.unit] at this
      rw [this]; simp [fr, dotProduct, Fin.sum_univ_three, sq]
      simpa [dotProduct, Fin.sum_univ_three] using z
    have h2 : (y c ⬝ᵥ (y a ⨯₃ y b)) ^ 2 ∈ L := by
      rw [eq_sub_of_add_eq' len]; exact L.sub_mem L.one_mem h1
    rw [← pt_fr o (y c)]
    refine pt_in ha hb fun i => ?_
    fin_cases i
    · exact root _ h1
    · show y c ⬝ᵥ y b ∈ K; rw [z]; exact K.zero_mem
    · exact root _ h2
  have walk : ∀ {b c : V}, G.Walk b c → ∀ a, G.Adj a b → In K (y a) → In K (y b) → In K (y c) := by
    intro b c p
    induction p with
    | nil => exact fun a _ _ h => h
    | cons h p ih => exact fun a ab ha hb => ih _ h hb (step _ _ _ ab h ha hb)
  exact walk (hG.preconnected v w).some u uv hu hv

/-- A conjugate position. -/
theorem conj_position {G : SimpleGraph V} {y : V → R3} (hP : Position G y) {L : Subfield ℝ}
    (hL : ∀ u v w, G.Adj u v → G.Adj u w → (y v ⬝ᵥ y w) ^ 2 ∈ L)
    (hy : ∀ v i, y v i ∈ rootField L) (g : rootField L ≃ₐ[L] rootField L) :
    Position G (fun v i => (g ⟨y v i, hy v i⟩ : ℝ)) ∧
    SameLocal G y (fun v i => (g ⟨y v i, hy v i⟩ : ℝ)) ∧
    ∀ v w (h : (y v ⬝ᵥ y w) ^ 2 ∈ rootField L), (g ⟨(y v ⬝ᵥ y w) ^ 2, h⟩ : ℝ) =
      ((fun i => (g ⟨y v i, hy v i⟩ : ℝ)) ⬝ᵥ fun i => (g ⟨y w i, hy w i⟩ : ℝ)) ^ 2 := by
  let z : V → Fin 3 → rootField L := fun v i => ⟨y v i, hy v i⟩
  have hd : ∀ v w, y v ⬝ᵥ y w = ((z v ⬝ᵥ z w : rootField L) : ℝ) := fun v w => by
    simp [dotProduct, Fin.sum_univ_three, z]
  have hd' : ∀ v w, ((fun i => (g (z v i) : ℝ)) ⬝ᵥ fun i => (g (z w i) : ℝ)) = (g (z v ⬝ᵥ z w) : ℝ) := fun v w => by
    simp [dotProduct, Fin.sum_univ_three]
  have sqf : ∀ v w (h : (y v ⬝ᵥ y w) ^ 2 ∈ rootField L), (g ⟨(y v ⬝ᵥ y w) ^ 2, h⟩ : ℝ) =
      ((fun i => (g (z v i) : ℝ)) ⬝ᵥ fun i => (g (z w i) : ℝ)) ^ 2 := by
    intro v w h
    have : (⟨(y v ⬝ᵥ y w) ^ 2, h⟩ : rootField L) = (z v ⬝ᵥ z w) ^ 2 := by
      apply Subtype.ext
      show (y v ⬝ᵥ y w) ^ 2 = _
      rw [hd]; rfl
    rw [this, map_pow, hd']; rfl
  have g0 : ∀ a : rootField L, ((g a : rootField L) : ℝ) = 0 ↔ (a : ℝ) = 0 := fun a => by
    rw [ZeroMemClass.coe_eq_zero, ZeroMemClass.coe_eq_zero, map_eq_zero_iff g g.injective]
  refine ⟨⟨fun v => ?_, fun v w h => ?_, fun v w h => ?_⟩, fun u v w uv uw => ?_, sqf⟩
  · have : z v ⬝ᵥ z v = 1 := Subtype.ext (by rw [← hd, hP.unit]; rfl)
    show ((fun i => (g (z v i) : ℝ)) ⬝ᵥ fun i => (g (z v i) : ℝ)) = 1
    rw [hd', this, map_one]; rfl
  · intro e
    apply hP.cross v w h
    rw [cross_zero_iff] at e ⊢
    change ((fun i => (g (z v i) : ℝ)) ⬝ᵥ fun i => (g (z v i) : ℝ)) * ((fun i => (g (z w i) : ℝ)) ⬝ᵥ fun i => (g (z w i) : ℝ))
      - ((fun i => (g (z v i) : ℝ)) ⬝ᵥ fun i => (g (z w i) : ℝ)) * ((fun i => (g (z v i) : ℝ)) ⬝ᵥ fun i => (g (z w i) : ℝ)) = 0 at e
    rw [hd', hd', hd'] at e
    rw [hd, hd, hd]
    have := (g0 ((z v ⬝ᵥ z v) * (z w ⬝ᵥ z w) - (z v ⬝ᵥ z w) * (z v ⬝ᵥ z w))).1 (by
      rw [map_sub, map_mul, map_mul]; exact e)
    exact this
  · rw [← hP.orth v w h, hd]
    show ((fun i => (g (z v i) : ℝ)) ⬝ᵥ fun i => (g (z w i) : ℝ)) = 0 ↔ _
    rw [hd', g0]
  · have hm := hL u v w uv uw
    have hm' : (y v ⬝ᵥ y w) ^ 2 ∈ rootField L := (rootField L).algebraMap_mem ⟨_, hm⟩
    rw [← sqf v w hm']
    have : (⟨(y v ⬝ᵥ y w) ^ 2, hm'⟩ : rootField L) = algebraMap L _ ⟨_, hm⟩ := Subtype.ext rfl
    rw [this, AlgEquiv.commutes]; rfl

/-- The set-up of section 3: a position with coordinates in the field of all square roots over `L`. -/
theorem exists_position {x : V → E} (hx : Rays x) (hG : (orthGraph x).Connected) {u v : V}
    (uv : (orthGraph x).Adj u v) : ∃ y : V → R3, Position (orthGraph x) y ∧
      (∀ v w, (y v ⬝ᵥ y w) ^ 2 = cosSq (x v) (x w)) ∧
      (∀ u v w, (orthGraph x).Adj u v → (orthGraph x).Adj u w → (y v ⬝ᵥ y w) ^ 2 ∈ localField x) ∧
      ∀ v i, y v i ∈ rootField (localField x) := by
  obtain ⟨e, he, e0, e1⟩ := adj_ne_zero hx uv
  have hP := unitPos_position hx he
  have hL : ∀ u v w, (orthGraph x).Adj u v → (orthGraph x).Adj u w →
      (unitPos x e v ⬝ᵥ unitPos x e w) ^ 2 ∈ localField x := fun u v w a b => by
    rw [unitPos_sq he]; exact Subfield.subset_closure ⟨u, v, w, a, b, rfl⟩
  refine ⟨_, hP, unitPos_sq he, hL, coords_mem hP hL hG uv ?_ ?_⟩
  · rw [e0]; intro i; fin_cases i
    · exact one_mem _
    · exact zero_mem _
    · exact zero_mem _
  · rw [e1]; intro i; fin_cases i
    · exact zero_mem _
    · exact one_mem _
    · exact zero_mem _

theorem dot_mem {L : Subfield ℝ} {y : V → R3} (hy : ∀ v i, y v i ∈ rootField L) (v w : V) :
    (y v ⬝ᵥ y w) ^ 2 ∈ rootField L := by
  rw [dotProduct]
  exact pow_mem (sum_mem fun i _ => mul_mem (hy v i) (hy w i)) 2

theorem cosField_le_root {x : V → E} (hx : Rays x) (hG : (orthGraph x).Connected) :
    ∀ r ∈ cosField x, r ∈ rootField (localField x) := by
  suffices h : cosField x ≤ (rootField (localField x)).toSubfield from fun r hr => h hr
  refine Subfield.closure_le.2 ?_
  rintro _ ⟨v, w, rfl⟩
  by_cases hvw : v = w
  · subst hvw
    have : cosSq (x v) (x v) = 1 := by
      unfold cosSq
      rw [real_inner_self_eq_norm_sq, ← sq]
      exact div_self (pow_ne_zero 2 (pow_ne_zero 2 (norm_ne_zero_iff.2 (hx.ne_zero v))))
    rw [this]; exact one_mem _
  have : Nontrivial V := ⟨v, w, hvw⟩
  obtain ⟨u, hu⟩ := hG.preconnected.exists_adj_of_nontrivial v
  obtain ⟨y, -, h2, -, h4⟩ := exists_position hx hG hu
  rw [← h2]; exact dot_mem h4 v w

/-- **Section 3: `F/L` is multiquadratic** for a connected graph: `F` is generated over `L` by elements whose
squares lie in `L`.  The graph may be infinite. -/
theorem multiquadratic {x : V → E} (hx : Rays x) (hG : (orthGraph x).Connected) :
    cosField x = Subfield.closure {r | r ∈ cosField x ∧ r ^ 2 ∈ localField x} :=
  closure_roots (localField_le V x) (cosField_le_root hx hG)

/-- **Section 3**: for a finite connected graph the degree `[F : L]` is finite and a power of two. -/
theorem degree_two_pow [Finite V] {x : V → E} (hx : Rays x) (hG : (orthGraph x).Connected) :
    ∃ m, (localField x).relfinrank (cosField x) = 2 ^ m := by
  set L := localField x
  have h := localField_le V x
  have hle : Subfield.extendScalars h ≤ rootField L := fun r hr => cosField_le_root hx hG r hr
  rw [relfinrank_restrict h hle]
  -- finite degree
  let c : V × V → rootField L := fun p => ⟨cosSq (x p.1) (x p.2), cosField_le_root hx hG _ (cosSq_mem x _ _)⟩
  have e : IntermediateField.restrict hle = IntermediateField.adjoin L (Set.range c) := by
    apply le_antisymm
    · intro r hr
      have hr' : (r : ℝ) ∈ cosField x := (IntermediateField.mem_restrict hle r).1 hr
      have le : cosField x ≤ (IntermediateField.adjoin L (Set.range c)).toSubfield.map (rootField L).val.toRingHom := by
        refine Subfield.closure_le.2 ?_
        rintro _ ⟨v, w, rfl⟩
        exact ⟨c (v, w), IntermediateField.subset_adjoin L _ ⟨(v, w), rfl⟩, rfl⟩
      obtain ⟨s, hs, e⟩ := le hr'
      rwa [← show s = r from Subtype.ext e]
    · refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ ⟨p, rfl⟩
      exact (IntermediateField.mem_restrict hle _).2 (cosSq_mem x _ _)
  have : FiniteDimensional L (IntermediateField.restrict hle) := by
    rw [e]
    have := (Set.finite_range c).to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun a _ => Algebra.IsIntegral.isIntegral a
  exact finrank_two_pow (rootField_sq L) _

/-! ### The graph criterion and the degree bound -/

theorem reach_of_edge {G : SimpleGraph V} (e : G.edgeSet) {u v : V} (hu : u ∈ e.1) (hv : v ∈ e.1) :
    G.Reachable u v := by
  obtain ⟨a, b, ab, he⟩ := edge_rep e
  rw [he, Sym2.mem_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact .refl _
  · exact ab.reachable
  · exact ab.symm.reachable
  · exact .refl _

/-- The criterion of section 4 implies that the graph is connected. -/
theorem connected_of_class {G : SimpleGraph V} (e : G.edgeSet) (hg : Generates G (classNbhd G e)) : G.Connected := by
  have cyc : ∀ {n : ℕ} [NeZero n] {c : Fin n → V}, IsInducedCycle G c → ∀ i, G.Reachable (c 0) (c i) := by
    intro n _ c hc i
    have all : ∀ k : ℕ, G.Reachable (c 0) (c (Fin.ofNat n k)) := by
      intro k
      induction k with
      | zero => exact .refl _
      | succ k ih =>
        have : Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by ext; simp [Fin.val_add]
        rw [this]
        exact ih.trans ((hc.adj _ _).2 (Or.inl rfl)).reachable
    have := all i.1
    rwa [show Fin.ofNat n i.1 = i by ext; simp] at this
  have rel : ∀ e f : G.edgeSet, Relation.EqvGen (OnShortCycle G) e f → ∀ u ∈ e.1, ∀ v ∈ f.1, G.Reachable u v := by
    intro e f h
    induction h with
    | rel e f h =>
      obtain ⟨n, _, c, -, hc, i, j, he, hf⟩ := h
      intro u hu v hv
      have hu' := reach_of_edge e hu (by rw [he]; exact Sym2.mem_mk_left _ _)
      have hv' := reach_of_edge f (by rw [hf]; exact Sym2.mem_mk_left _ _) hv
      exact hu'.trans (((cyc hc i).symm.trans (cyc hc j)).trans hv')
    | refl e => exact fun u hu v hv => reach_of_edge e hu hv
    | symm _ _ _ ih => exact fun u hu v hv => (ih v hv u hu).symm
    | trans e f k _ _ ih1 ih2 =>
      intro u hu v hv
      obtain ⟨a, b, ab, hf⟩ := edge_rep f
      have : a ∈ f.1 := by rw [hf]; exact Sym2.mem_mk_left _ _
      exact (ih1 u hu a this).trans (ih2 a this v hv)
  obtain ⟨a, b, ab, he⟩ := edge_rep e
  have ha : a ∈ e.1 := by rw [he]; exact Sym2.mem_mk_left _ _
  have all : ∀ w, G.Reachable a w := by
    refine hg.all ?_ fun w p q hp _ _ wp _ => hp.trans wp.symm.reachable
    rintro w ⟨f, hf, u, hu, uw⟩
    exact (rel e f hf a ha u hu).trans uw.reachable
  have : Nonempty V := ⟨a⟩
  exact ⟨fun v w => (all v).symm.trans (all w)⟩

/-- **The graph criterion of section 4.**  Every ray has two neighbours that are not orthogonal, and the
neighbourhoods of the endpoints of one edge class generate the graph: then `F = L`. -/
theorem field_eq_of_class {x : V → E} (hx : Rays x) (h2 : TwoNeighbours (orthGraph x)) (e : (orthGraph x).edgeSet)
    (hg : Generates (orthGraph x) (classNbhd (orthGraph x) e)) : cosField x = localField x := by
  have hG := connected_of_class e hg
  obtain ⟨u, v, uv, -⟩ := edge_rep e
  obtain ⟨y, h1, hc, h3, h4⟩ := exists_position hx hG uv
  refine le_antisymm (Subfield.closure_le.2 ?_) (localField_le V x)
  rintro _ ⟨v, w, rfl⟩
  rw [← hc]
  have key : (⟨_, dot_mem h4 v w⟩ : rootField (localField x)) ∈
      (⊥ : IntermediateField (localField x) (rootField (localField x))) := by
    refine (InfiniteGalois.mem_bot_iff_fixed _).2 fun g => ?_
    obtain ⟨p1, p2, p3⟩ := conj_position h1 h3 h4 g
    obtain ⟨T, hT, hs⟩ := congruent_of_class h1 p1 p2 h2 e hg
    apply Subtype.ext
    rw [p3, ← (hs v).dot_sq (hs w), hT.dot]
  obtain ⟨l, hl⟩ := IntermediateField.mem_bot.1 key
  have : (l : ℝ) = (y v ⬝ᵥ y w) ^ 2 := congrArg Subtype.val hl
  show (y v ⬝ᵥ y w) ^ 2 ∈ localField x
  rw [← this]; exact l.2

/-- Two edge classes with a common vertex. -/
def classGraph (G : SimpleGraph V) : SimpleGraph (EdgeClass G) where
  Adj c d := c ≠ d ∧ ∃ e f : G.edgeSet, Quotient.mk (edgeSetoid G) e = c ∧ Quotient.mk (edgeSetoid G) f = d ∧
    ∃ v, v ∈ e.1 ∧ v ∈ f.1
  symm := ⟨fun _ _ ⟨h, e, f, he, hf, v, ve, vf⟩ => ⟨h.symm, f, e, hf, he, v, vf, ve⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem classGraph_connected {G : SimpleGraph V} (hG : G.Connected) (e₀ : G.edgeSet) : (classGraph G).Connected := by
  have one : ∀ e f : G.edgeSet, ∀ v, v ∈ e.1 → v ∈ f.1 →
      (classGraph G).Reachable (Quotient.mk (edgeSetoid G) e) (Quotient.mk (edgeSetoid G) f) := by
    intro e f v ve vf
    by_cases h : Quotient.mk (edgeSetoid G) e = Quotient.mk (edgeSetoid G) f
    · rw [h]; exact .refl _
    · exact SimpleGraph.Adj.reachable ⟨h, e, f, rfl, rfl, v, ve, vf⟩
  have walk : ∀ {v w : V}, G.Walk v w → ∀ e f : G.edgeSet, v ∈ e.1 → w ∈ f.1 →
      (classGraph G).Reachable (Quotient.mk (edgeSetoid G) e) (Quotient.mk (edgeSetoid G) f) := by
    intro v w p
    induction p with
    | nil => exact fun e f he hf => one e f _ he hf
    | @cons a b _ h p ih =>
      intro e f he hf
      exact (one e ⟨s(a, b), h⟩ a he (Sym2.mem_mk_left _ _)).trans (ih ⟨s(a, b), h⟩ f (Sym2.mem_mk_right _ _) hf)
  have : Nonempty (EdgeClass G) := ⟨Quotient.mk _ e₀⟩
  refine ⟨fun c d => ?_⟩
  induction c using Quotient.inductionOn with
  | _ e =>
    induction d using Quotient.inductionOn with
    | _ f =>
      obtain ⟨a, b, -, he⟩ := edge_rep e
      obtain ⟨a', b', -, hf⟩ := edge_rep f
      exact walk (hG.preconnected a a').some e f (by rw [he]; exact Sym2.mem_mk_left _ _)
        (by rw [hf]; exact Sym2.mem_mk_left _ _)

/-- **The degree bound of section 4**: with `g` edge classes `[F : L] ≤ 2^(g-1)`.  Only the number of classes
has to be finite. -/
theorem degree_bound {x : V → E} (hx : Rays x) (hG : (orthGraph x).Connected) (h2 : TwoNeighbours (orthGraph x))
    [Finite (EdgeClass (orthGraph x))] : 0 < (localField x).relfinrank (cosField x) ∧
    (localField x).relfinrank (cosField x) ≤ 2 ^ (Nat.card (EdgeClass (orthGraph x)) - 1) := by
  classical
  obtain ⟨v₀⟩ := hG.nonempty
  obtain ⟨a₀, -, -, va, -⟩ := h2 v₀
  obtain ⟨y, h1, hc, h3, h4⟩ := exists_position hx hG va
  set G := orthGraph x with hGdef
  set L := localField x with hL
  -- the local isometries to a conjugate position, one for each class
  have ex : ∀ (g : rootField L ≃ₐ[L] rootField L) (c : EdgeClass G), ∃ T, ∀ e : G.edgeSet,
      Quotient.mk (edgeSetoid G) e = c → CarriesE y (fun v i => (g ⟨y v i, h4 v i⟩ : ℝ)) e T := by
    intro g c
    obtain ⟨p1, p2, -⟩ := conj_position h1 h3 h4 g
    induction c using Quotient.inductionOn with
    | _ e =>
      obtain ⟨T, hT⟩ := exists_carriesE h1 p1 p2 h2 e
      exact ⟨T, fun f hf => class_agree h1 p1 p2 h2 (Quotient.exact hf.symm) hT⟩
  choose R hR using ex
  -- a spanning tree of the classes
  have hcl := classGraph_connected hG ⟨s(v₀, a₀), va⟩
  obtain ⟨T, hTle, hT⟩ := hcl.exists_isTree_le
  have := Fintype.ofFinite (EdgeClass G)
  have card : Nat.card (T.edgeSet → Bool) = 2 ^ (Nat.card (EdgeClass G) - 1) := by
    have e := hT.card_edgeFinset
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet, ← e, Nat.add_sub_cancel]
  have rep : ∀ t : T.edgeSet, ∃ c d, T.Adj c d ∧ t.1 = s(c, d) := fun t => edge_rep t
  choose c d cd hcd using rep
  have h := localField_le V x
  have hle : Subfield.extendScalars h ≤ rootField L := fun r hr => cosField_le_root hx hG r hr
  rw [relfinrank_restrict h hle, ← card]
  refine finrank_le_of_sep _ (fun g t => decide ((R g (c t))⁻¹ * R g (d t) = 1)) fun g k hgk => ?_
  -- equal signs give a common rotation
  have rel : ∀ t : T.edgeSet, ∃ v, ∀ g : rootField L ≃ₐ[L] rootField L, ((R g (c t))⁻¹ * R g (d t) = 1 ∨ (R g (c t))⁻¹ * R g (d t) = half (y v)) := by
    intro t
    obtain ⟨-, e, f, he, hf, v, ve, vf⟩ := hTle (cd t)
    exact ⟨v, fun g => relative h1 h2 (hR g _ e he).1 (hR g _ f hf).1 ((hR g _ e he).2 v ve) ((hR g _ f hf).2 v vf)⟩
  have same : ∀ t : T.edgeSet, (R g (c t))⁻¹ * R g (d t) = (R k (c t))⁻¹ * R k (d t) := by
    intro t
    obtain ⟨v, hv⟩ := rel t
    have e := congrFun hgk t
    simp only [decide_eq_decide] at e
    by_cases hh : (R g (c t))⁻¹ * R g (d t) = 1
    · rw [hh, e.1 hh]
    · rw [(hv g).resolve_left hh, (hv k).resolve_left fun h => hh (e.2 h)]
  have adj : ∀ a b, T.Adj a b → R k a * (R g a)⁻¹ = R k b * (R g b)⁻¹ := by
    intro a b ab
    obtain ⟨t, ht⟩ : ∃ t : T.edgeSet, t.1 = s(a, b) := ⟨⟨_, ab⟩, rfl⟩
    have s1 := same t
    have hs := ht.symm.trans (hcd t)
    have key : ∀ {A B C D : R3 ≃ₗ[ℝ] R3}, A⁻¹ * B = C⁻¹ * D → C * A⁻¹ = D * B⁻¹ := by
      intro A B C D h
      have : B = A * (C⁻¹ * D) := by rw [← h]; group
      rw [this]; group
    rcases Sym2.eq_iff.1 hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]; exact key s1
    · rw [e1, e2]; exact (key s1).symm
  have all : ∀ a b, R k a * (R g a)⁻¹ = R k b * (R g b)⁻¹ := by
    intro a b
    obtain ⟨p⟩ := hT.connected.preconnected a b
    induction p with
    | nil => rfl
    | cons h p ih => exact (adj _ _ h).trans ih
  set Q := R k (Quotient.mk (edgeSetoid G) ⟨s(v₀, a₀), va⟩) *
    (R g (Quotient.mk (edgeSetoid G) ⟨s(v₀, a₀), va⟩))⁻¹ with hQ
  obtain ⟨-, -, pg⟩ := conj_position h1 h3 h4 g
  obtain ⟨-, -, pk⟩ := conj_position h1 h3 h4 k
  have Qrot : IsRot Q := (hR k _ _ rfl).1.mul (hR g _ _ rfl).1.inv
  have carry : ∀ w, Same (Q fun i => (g ⟨y w i, h4 w i⟩ : ℝ)) fun i => (k ⟨y w i, h4 w i⟩ : ℝ) := by
    intro w
    obtain ⟨u, -, -, wu, -⟩ := h2 w
    set e : G.edgeSet := ⟨s(w, u), wu⟩
    have hu : u ∈ e.1 := Sym2.mem_mk_right _ _
    have sg := (hR g _ e rfl).2 u hu w wu.symm
    have sk := (hR k _ e rfl).2 u hu w wu.symm
    have := sg.symm.map Q
    have hQ' : Q = R k (Quotient.mk (edgeSetoid G) e) * (R g (Quotient.mk (edgeSetoid G) e))⁻¹ := all _ _
    have h5 : Q (R g (Quotient.mk (edgeSetoid G) e) (y w)) = R k (Quotient.mk (edgeSetoid G) e) (y w) := by
      rw [hQ']
      exact congrArg (R k (Quotient.mk (edgeSetoid G) e)) (LinearEquiv.symm_apply_apply _ _)
    rw [h5] at this
    exact this.trans sk
  -- so all squared cosines have the same image
  have le : cosField x ≤ (RingHom.eqLocusField (g : rootField L →+* rootField L) (k : rootField L →+* rootField L)).map
      (rootField L).val.toRingHom := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨v, w, rfl⟩
    refine ⟨⟨_, dot_mem h4 v w⟩, ?_, hc v w⟩
    show g _ = k _
    apply Subtype.ext
    rw [pg, pk, ← (carry v).dot_sq (carry w), Qrot.dot]
  intro r hr
  obtain ⟨s, hs, e⟩ := le ((IntermediateField.mem_restrict hle r).1 hr)
  have : s = r := Subtype.ext e
  rw [← this]; exact hs

end LocalAngles
