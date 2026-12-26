import TriangleRules.Rules

/-!
# The frame lemma for graphs with pairs left out

`G` is a graph of orthogonal pairs of the rays `x` (pairs may be left out), `T` a set of listed
triples (for example all triangles of `G`), and no colouring respects the pairs of `G` and the
triples of `T`.  For an orthogonal frame `e1, e2, e3` (any nonzero vectors, rays or not) that is
not a listed triple, at least four listed triples have no ray in any of the three coordinate
planes.

For V3: import `TriangleRules.FrameGraph`; use `frameLemmaGraph` (four triples, with their
octant classes), `frameLemmaListed`, `frameLemmaTriangles` (counts), and `cross`.
-/

open scoped InnerProductSpace

namespace TriangleRules

/-! ### Statements -/

/-- Nonzero, pairwise orthogonal vectors (not normalised). -/
def IsOrthFrame (e1 e2 e3 : E) : Prop :=
  e1 ≠ 0 ∧ e2 ≠ 0 ∧ e3 ≠ 0 ∧ ⟪e1, e2⟫_ℝ = 0 ∧ ⟪e1, e3⟫_ℝ = 0 ∧ ⟪e2, e3⟫_ℝ = 0

/-- `u` is on the line of `e` (or zero). -/
def Along (u e : E) : Prop := ∃ r : ℝ, u = r • e

/-- **Frame lemma, with classes, for a graph with pairs left out** (`frameLemmaGraph`): the
conclusion of `FrameLemma`, from uncolourability with the pairs of `G` only. -/
def FrameLemmaGraph : Prop :=
  ∀ {V : Type} (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (a b c : E),
    IsEmbedding G x → Realizes x T → GraphUncolourable G T → IsFrame a b c →
    (∀ t ∈ T, ∃ v ∈ t, ¬OnAxis a b c (x v)) →
    ∃ t : Fin 4 → Finset V, Function.Injective t ∧ ∀ k, t k ∈ T ∧
      (∀ v ∈ t k, OffPlanes a b c (x v)) ∧ (∀ v ∈ t k, ¬InClass a b c k (x v)) ∧
      ∀ l ≠ k, ∃ v ∈ t k, InClass a b c l (x v)

open Classical in
/-- **Frame lemma for vectors, any orthogonal frame** (`frameLemmaOrth`). -/
def FrameLemmaOrth : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)) (e1 e2 e3 : E),
    Realizes x T → VectorUncolourable x T → IsOrthFrame e1 e2 e3 →
    (¬∃ t ∈ T, (∃ v ∈ t, Along (x v) e1) ∧ (∃ v ∈ t, Along (x v) e2) ∧
      ∃ v ∈ t, Along (x v) e3) →
    4 ≤ {t ∈ T | ∀ v ∈ t, ⟪x v, e1⟫_ℝ ≠ 0 ∧ ⟪x v, e2⟫_ℝ ≠ 0 ∧ ⟪x v, e3⟫_ℝ ≠ 0}.card

open Classical in
/-- **Frame lemma, listed triples, graph with pairs left out** (`frameLemmaListed`). -/
def FrameLemmaListed : Prop :=
  ∀ {V : Type} (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (e1 e2 e3 : E),
    IsEmbedding G x → Realizes x T → GraphUncolourable G T → IsOrthFrame e1 e2 e3 →
    (¬∃ t ∈ T, (∃ v ∈ t, Along (x v) e1) ∧ (∃ v ∈ t, Along (x v) e2) ∧
      ∃ v ∈ t, Along (x v) e3) →
    4 ≤ {t ∈ T | ∀ v ∈ t, ⟪x v, e1⟫_ℝ ≠ 0 ∧ ⟪x v, e2⟫_ℝ ≠ 0 ∧ ⟪x v, e3⟫_ℝ ≠ 0}.card

open Classical in
/-- **Frame lemma** (`frameLemmaTriangles`), as in the hand proof: the triples are the
triangles of `G`; if no triangle of `G` consists of rays along `e1`, `e2`, `e3`, at least four
triangles of `G` have no ray in any of the three planes orthogonal to `e1`, `e2`, `e3`. -/
def FrameLemmaTriangles : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E) (e1 e2 e3 : E),
    IsEmbedding G x → GraphUncolourable G (G.cliqueFinset 3) → IsOrthFrame e1 e2 e3 →
    (¬∃ p q r, G.Adj p q ∧ G.Adj p r ∧ G.Adj q r ∧
      Along (x p) e1 ∧ Along (x q) e2 ∧ Along (x r) e3) →
    4 ≤ {t ∈ G.cliqueFinset 3 |
      ∀ v ∈ t, ⟪x v, e1⟫_ℝ ≠ 0 ∧ ⟪x v, e2⟫_ℝ ≠ 0 ∧ ⟪x v, e3⟫_ℝ ≠ 0}.card

/-! ### Proofs -/

theorem frameLemmaGraph : FrameLemmaGraph :=
  fun _ T x a b c hx hT hU hf hF => frameLemma x T a b c hT (hU.vector hx) hf hF

theorem IsOrthFrame.normalize {e1 e2 e3 : E} (h : IsOrthFrame e1 e2 e3) :
    IsFrame (‖e1‖⁻¹ • e1) (‖e2‖⁻¹ • e2) (‖e3‖⁻¹ • e3) := by
  obtain ⟨h1, h2, h3, h12, h13, h23⟩ := h
  have n1 := norm_ne_zero_iff.2 h1
  have n2 := norm_ne_zero_iff.2 h2
  have n3 := norm_ne_zero_iff.2 h3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [norm_smul, n1]
  · simp [norm_smul, n2]
  · simp [norm_smul, n3]
  · simp [real_inner_smul_left, real_inner_smul_right, h12]
  · simp [real_inner_smul_left, real_inner_smul_right, h13]
  · simp [real_inner_smul_left, real_inner_smul_right, h23]

theorem IsFrame.along1 {a b c : E} (h : IsFrame a b c) {v : E} (hb : ⟪v, b⟫_ℝ = 0)
    (hc : ⟪v, c⟫_ℝ = 0) : v = ⟪v, a⟫_ℝ • a := by
  conv_lhs => rw [h.repr v, hb, hc]
  simp

theorem IsFrame.along2 {a b c : E} (h : IsFrame a b c) {v : E} (ha : ⟪v, a⟫_ℝ = 0)
    (hc : ⟪v, c⟫_ℝ = 0) : v = ⟪v, b⟫_ℝ • b := by
  conv_lhs => rw [h.repr v, ha, hc]
  simp

theorem IsFrame.along3 {a b c : E} (h : IsFrame a b c) {v : E} (ha : ⟪v, a⟫_ℝ = 0)
    (hb : ⟪v, b⟫_ℝ = 0) : v = ⟪v, c⟫_ℝ • c := by
  conv_lhs => rw [h.repr v, ha, hb]
  simp

/-- The members of a triple of axes: one on the third axis. -/
theorem axes_third {p1 p2 p3 q1 q2 q3 r1 r2 r3 : ℝ}
    (hp : ¬(p1 = 0 ∧ p2 = 0 ∧ p3 = 0)) (hq : ¬(q1 = 0 ∧ q2 = 0 ∧ q3 = 0))
    (hr : ¬(r1 = 0 ∧ r2 = 0 ∧ r3 = 0))
    (pq : p1 * q1 + p2 * q2 + p3 * q3 = 0) (pr : p1 * r1 + p2 * r2 + p3 * r3 = 0)
    (qr : q1 * r1 + q2 * r2 + q3 * r3 = 0)
    (ap : Axis p1 p2 p3) (aq : Axis q1 q2 q3) (ar : Axis r1 r2 r3) :
    (p1 = 0 ∧ p2 = 0) ∨ (q1 = 0 ∧ q2 = 0) ∨ (r1 = 0 ∧ r2 = 0) := by
  have h := (axes_all (p1 := p3) (p2 := p2) (p3 := p1) (q1 := q3) (q2 := q2) (q3 := q1)
    (r1 := r3) (r2 := r2) (r3 := r1) (by tauto) (by tauto) (by tauto) (by linarith)
    (by linarith) (by linarith) (axis_swap13 ap) (axis_swap13 aq) (axis_swap13 ar)).1
  tauto

theorem frameLemmaOrth : FrameLemmaOrth := by
  classical
  intro V x T e1 e2 e3 hT hU he hno
  have hf := he.normalize
  obtain ⟨g, hi, hg⟩ := frameLemma x T _ _ _ hT hU hf (by
    intro w hw
    by_contra hc
    push Not at hc
    apply hno
    refine ⟨w, hw, ?_⟩
    obtain ⟨h3, h0, ho⟩ := hT w hw
    obtain ⟨u, v, z, huv, huz, hvz, rfl⟩ := Finset.card_eq_three.1 h3
    have o1 := ho u (by simp) v (by simp) huv
    have o2 := ho u (by simp) z (by simp) huz
    have o3 := ho v (by simp) z (by simp) hvz
    rw [hf.inner] at o1 o2 o3
    have nu := hf.ne (h0 u (by simp))
    have nv := hf.ne (h0 v (by simp))
    have nz := hf.ne (h0 z (by simp))
    have au := hc u (by simp)
    have av := hc v (by simp)
    have az := hc z (by simp)
    have k1 := axes_all nu nv nz o1 o2 o3 au av az
    have k2 := axes_third nu nv nz o1 o2 o3 au av az
    have A : ∀ v : E, ⟪v, ‖e2‖⁻¹ • e2⟫_ℝ = 0 ∧ ⟪v, ‖e3‖⁻¹ • e3⟫_ℝ = 0 → Along v e1 :=
      fun v h => ⟨_, by rw [← smul_smul]; exact hf.along1 h.1 h.2⟩
    have B : ∀ v : E, ⟪v, ‖e1‖⁻¹ • e1⟫_ℝ = 0 ∧ ⟪v, ‖e3‖⁻¹ • e3⟫_ℝ = 0 → Along v e2 :=
      fun v h => ⟨_, by rw [← smul_smul]; exact hf.along2 h.1 h.2⟩
    have C : ∀ v : E, ⟪v, ‖e1‖⁻¹ • e1⟫_ℝ = 0 ∧ ⟪v, ‖e2‖⁻¹ • e2⟫_ℝ = 0 → Along v e3 :=
      fun v h => ⟨_, by rw [← smul_smul]; exact hf.along3 h.1 h.2⟩
    refine ⟨?_, ?_, ?_⟩
    · rcases k1.1 with h | h | h
      · exact ⟨u, by simp, A _ h⟩
      · exact ⟨v, by simp, A _ h⟩
      · exact ⟨z, by simp, A _ h⟩
    · rcases k1.2 with h | h | h
      · exact ⟨u, by simp, B _ h⟩
      · exact ⟨v, by simp, B _ h⟩
      · exact ⟨z, by simp, B _ h⟩
    · rcases k2 with h | h | h
      · exact ⟨u, by simp, C _ h⟩
      · exact ⟨v, by simp, C _ h⟩
      · exact ⟨z, by simp, C _ h⟩)
  refine four_le hi fun k => ⟨(hg k).1, fun v hv => ?_⟩
  obtain ⟨p1, p2, p3⟩ := (hg k).2.1 v hv
  refine ⟨fun h => p1 ?_, fun h => p2 ?_, fun h => p3 ?_⟩ <;>
    rw [real_inner_smul_right, h, mul_zero]

theorem frameLemmaListed : FrameLemmaListed :=
  fun _ T x e1 e2 e3 hx hT hU he hno => frameLemmaOrth x T e1 e2 e3 hT (hU.vector hx) he hno

/-- A vector along two orthogonal directions is zero. -/
theorem along_orth {p e e' : E} (h : Along p e) (h' : Along p e') (o : ⟪e, e'⟫_ℝ = 0) :
    p = 0 := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := h'
  have : ⟪r • e, s • e'⟫_ℝ = 0 := by simp [real_inner_smul_left, real_inner_smul_right, o]
  rw [← hr, ← hs] at this
  exact inner_self_eq_zero.1 this

theorem frameLemmaTriangles : FrameLemmaTriangles := by
  intro V _ G x e1 e2 e3 hx hU he hno
  classical
  convert frameLemmaListed G _ x e1 e2 e3 hx (realizes_triangles hx) hU he ?_
  rintro ⟨t, ht, ⟨p, hp, a1⟩, ⟨q, hq, a2⟩, ⟨r, hr, a3⟩⟩
  rw [SimpleGraph.mem_cliqueFinset_iff] at ht
  have pq : p ≠ q := by rintro rfl; exact hx.ne_zero p (along_orth a1 a2 he.2.2.2.1)
  have pr : p ≠ r := by rintro rfl; exact hx.ne_zero p (along_orth a1 a3 he.2.2.2.2.1)
  have qr : q ≠ r := by rintro rfl; exact hx.ne_zero q (along_orth a2 a3 he.2.2.2.2.2)
  exact hno ⟨p, q, r, ht.isClique hp hq pq, ht.isClique hp hr pr, ht.isClique hq hr qr, a1, a2, a3⟩

/-! ### The vector product -/

/-- The vector product. -/
def cross (p q : E) : E :=
  !₂[p 1 * q 2 - p 2 * q 1, p 2 * q 0 - p 0 * q 2, p 0 * q 1 - p 1 * q 0]

theorem cross0 (p q : E) : cross p q 0 = p 1 * q 2 - p 2 * q 1 := rfl
theorem cross1 (p q : E) : cross p q 1 = p 2 * q 0 - p 0 * q 2 := rfl
theorem cross2 (p q : E) : cross p q 2 = p 0 * q 1 - p 1 * q 0 := rfl

theorem inner_cross_left (p q : E) : ⟪p, cross p q⟫_ℝ = 0 := by
  rw [inner_eq, cross0, cross1, cross2]; ring

theorem inner_cross_right (p q : E) : ⟪q, cross p q⟫_ℝ = 0 := by
  rw [inner_eq, cross0, cross1, cross2]; ring

/-- Vanishing vector product: on one line. -/
theorem parallel_of_comp {p q : E} (hp : p ≠ 0) (c0 : p 1 * q 2 - p 2 * q 1 = 0)
    (c1 : p 2 * q 0 - p 0 * q 2 = 0) (c2 : p 0 * q 1 - p 1 * q 0 = 0) : ∃ r : ℝ, q = r • p := by
  have pp : 0 < ⟪p, p⟫_ℝ := real_inner_self_pos.2 hp
  rw [inner_eq] at pp
  refine ⟨(p 0 * q 0 + p 1 * q 1 + p 2 * q 2) / (p 0 * p 0 + p 1 * p 1 + p 2 * p 2), ?_⟩
  have h0 : q 0 = (p 0 * q 0 + p 1 * q 1 + p 2 * q 2) / (p 0 * p 0 + p 1 * p 1 + p 2 * p 2) * p 0 := by
    rw [div_mul_eq_mul_div, eq_div_iff pp.ne']; linear_combination (-(p 1)) * c2 + p 2 * c1
  have h1 : q 1 = (p 0 * q 0 + p 1 * q 1 + p 2 * q 2) / (p 0 * p 0 + p 1 * p 1 + p 2 * p 2) * p 1 := by
    rw [div_mul_eq_mul_div, eq_div_iff pp.ne']; linear_combination p 0 * c2 - p 2 * c0
  have h2 : q 2 = (p 0 * q 0 + p 1 * q 1 + p 2 * q 2) / (p 0 * p 0 + p 1 * p 1 + p 2 * p 2) * p 2 := by
    rw [div_mul_eq_mul_div, eq_div_iff pp.ne']; linear_combination (-(p 0)) * c1 + p 1 * c0
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

theorem parallel_of_cross {p q : E} (hp : p ≠ 0) (h : cross p q = 0) : ∃ r : ℝ, q = r • p := by
  have c0 := congrArg (fun v : E => v 0) h
  have c1 := congrArg (fun v : E => v 1) h
  have c2 := congrArg (fun v : E => v 2) h
  simp only [cross0, cross1, cross2] at c0 c1 c2
  exact parallel_of_comp hp (by simpa using c0) (by simpa using c1) (by simpa using c2)

/-- A vector orthogonal to `p` and `b` is on the line of `p × b`. -/
theorem along_cross {p b a : E} (pa : ⟪p, a⟫_ℝ = 0) (ba : ⟪b, a⟫_ℝ = 0) (hn : cross p b ≠ 0) :
    ∃ r : ℝ, a = r • cross p b := by
  rw [inner_eq] at pa ba
  refine parallel_of_comp hn ?_ ?_ ?_
  · rw [cross1, cross2]; linear_combination b 0 * pa - p 0 * ba
  · rw [cross0, cross2]; linear_combination b 1 * pa - p 1 * ba
  · rw [cross0, cross1]; linear_combination b 2 * pa - p 2 * ba

/-- **No square**: in a cycle `p, a, b, q` of nonzero vectors, each orthogonal to the next, two
opposite ones are on one line. -/
theorem no_square {p a b q : E} (hp : p ≠ 0) (ha : a ≠ 0) (pa : ⟪p, a⟫_ℝ = 0)
    (ab : ⟪a, b⟫_ℝ = 0) (bq : ⟪b, q⟫_ℝ = 0) (qp : ⟪q, p⟫_ℝ = 0) :
    (∃ r : ℝ, b = r • p) ∨ ∃ r : ℝ, q = r • a := by
  by_cases h : cross p b = 0
  · exact Or.inl (parallel_of_cross hp h)
  · right
    obtain ⟨r, hr⟩ := along_cross pa (by rw [real_inner_comm]; exact ab) h
    obtain ⟨s, hs⟩ := along_cross (by rw [real_inner_comm]; exact qp) bq h
    have r0 : r ≠ 0 := by rintro rfl; exact ha (by simpa using hr)
    exact ⟨s / r, by rw [hs, hr, smul_smul, div_mul_cancel₀ s r0]⟩

end TriangleRules
