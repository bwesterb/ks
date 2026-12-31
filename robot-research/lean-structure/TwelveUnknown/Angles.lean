import TwelveUnknown.Moving
import OddTransversal.Roots

/-! # The field of the squared cosines (072g, "Intrinsic field") -/

open scoped InnerProductSpace
open TriangleRules BowTies LinearRelations OneOffPlanes OneCut RaySign CosineField

namespace TwelveUnknown

variable {V : Type} {x y : V → E} {K L : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E}

theorem inner_mem (hG : GramIn K b) {p q : E} (hp : KVec K b p) (hq : KVec K b q) : ⟪p, q⟫_ℝ ∈ K := by
  rw [← b.sum_repr p, ← b.sum_repr q, sum_inner]
  refine sum_mem fun i _ => ?_
  rw [inner_sum]
  refine sum_mem fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  exact K.mul_mem (hp i) (K.mul_mem (hq j) (hG i j))

/-- Squared cosines of rays over `K` are in `K`. -/
theorem cos_mem (hG : GramIn K b) {p q : E} (hp : IsKRay K b p) (hq : IsKRay K b q) : cosSq p q ∈ K := by
  obtain ⟨p', kp, -, c, c0, rfl⟩ := hp.vec
  obtain ⟨q', kq, -, d, d0, rfl⟩ := hq.vec
  rw [cosSq_smul_right d0, show cosSq (c • p') q' = cosSq q' (c • p') by unfold cosSq; rw [real_inner_comm, mul_comm], cosSq_smul_right c0]
  unfold cosSq
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  exact K.div_mem (K.pow_mem (inner_mem hG kq kp) 2) (K.mul_mem (inner_mem hG kq kq) (inner_mem hG kp kp))

theorem cos_le (hG : GramIn K b) (h : ∀ v, IsKRay K b (y v)) : cosField y ≤ K := by
  refine Subfield.closure_le.2 ?_
  rintro _ ⟨v, w, rfl⟩; exact cos_mem hG (h v) (h w)

theorem cos_degree {n : ℕ} (hG : GramIn K b) (h1 : L ≤ K) (h2 : L.relfinrank K ≠ 0) (h3 : L.relfinrank K ≤ 2) (hL : L ≤ cosField y) (W : Within K b n (Set.range y)) :
    L.relfinrank (cosField y) ≠ 0 ∧ L.relfinrank (cosField y) ≤ 2 * n := by
  obtain ⟨M, m1, m2, m3, m4⟩ := W
  have e1 := Subfield.relfinrank_mul_relfinrank h1 m1
  have le : cosField y ≤ M := cos_le (gram_mono m1 hG) fun v => m4 _ ⟨v, rfl⟩
  have e2 := Subfield.relfinrank_mul_relfinrank hL le
  have n0 : L.relfinrank M ≠ 0 := by rw [← e1]; exact mul_ne_zero h2 m2
  rw [← e2] at n0
  refine ⟨left_ne_zero_of_mul n0, (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (right_ne_zero_of_mul n0))).trans ?_⟩
  rw [e2, ← e1]; exact Nat.mul_le_mul h3 m3

theorem root_sq {s : ℝ} (s2 : s ^ 2 ∈ L) : RootOfDegree L 2 s := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨s ^ 2, s2⟩, fun h => ?_, by compute_degree, ?_⟩
  · have := congrArg (fun p => Polynomial.coeff p 2) h; simp [Polynomial.coeff_C] at this
  · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]; exact sub_self _

/-- `S` has coordinates over one square root of the field of its own squared cosines. -/
def OneRootCoordinates (x : V → E) (S : Set V) : Prop :=
  ∃ s : ℝ, s ^ 2 ∈ LinearRelations.partField x S ∧ OddTransversal.Over (adjoinTwo (LinearRelations.partField x S) s 1) x S

/-- **The field of the angles.**  `L` belongs to the squared cosines between rays of `S`; at most twelve (thirteen) rays are not in `S`. -/
theorem angles [Fintype V] (hx : IsSmallestKS x) (T : Thresholds) (tab : TableTwelve) (hn : Fintype.card V ≤ 31) {S : Set V} (hk : Small (Sᶜ).ncard)
    (hS : OneRootCoordinates x S) :
    ((LinearRelations.partField x S).relfinrank (cosField x) ≠ 0 ∧ (LinearRelations.partField x S).relfinrank (cosField x) ≤ 2 * cost (Sᶜ).ncard) ∨
    ((∃ f g p q s t, LoosePair x f g p q s t ∧ Disjoint S (sixSet f g)) ∧ 30 ≤ Fintype.card V ∧
      (∃ r : ℝ, ∀ u ∈ cosField x, IsAlgebraic (slopeField (LinearRelations.partField x S) r) u) ∧
      ∀ ε > 0, ∃ z : V → E, RealEmbeddings.Assignment x z ∧ (∀ v ∈ S, z v = x v) ∧ (∀ v, ‖z v - x v‖ < ε) ∧
        (∀ v w, ⟪z v, z w⟫_ℝ = 0 ↔ ⟪x v, x w⟫_ℝ = 0) ∧ (LinearRelations.partField x S).relfinrank (cosField z) ≠ 0 ∧
        (LinearRelations.partField x S).relfinrank (cosField z) ≤ 2 * cost (Sᶜ).ncard) := by
  classical
  obtain ⟨s, s2, B, hB, BK, hS⟩ := hS
  set L := LinearRelations.partField x S with hL
  have rt : RootOfDegree L 2 s := root_sq s2
  have k1 := K_le_slope L s
  obtain ⟨k2, k3⟩ := degree_le rt
  have ad : adjoinTwo L s 1 ≤ slopeField L s := SignField.adjoinTwo_le k1 (t_mem_slope L s) (Subfield.one_mem _)
  set K := slopeField L s with hK
  have li : LinearIndependent ℝ B := linearIndependent_of_ne_zero_of_inner_eq_zero hB.ne_zero fun i j ij => hB.orth i j ij
  obtain ⟨b, eb⟩ : ∃ b : Module.Basis (Fin 3) ℝ E, ∀ i, b i = B i := ⟨basisOfLinearIndependentOfCardEqFinrank li (by simp), fun i => by simp⟩
  have hG : GramIn K b := fun i j => by
    rw [eb, eb]
    by_cases ij : i = j
    · subst ij; rw [real_inner_self_eq_norm_sq]; exact ad (BK i)
    · rw [hB.orth i j ij]; exact K.zero_mem
  have kS : ∀ v ∈ S, IsKRay K b (x v) := fun v hv => by
    obtain ⟨r, r0, w, hw, e⟩ := hS v hv
    refine ⟨hx.ks.ne_zero v, r, r0, fun i => ?_⟩
    have : b.repr (r • x v) i = w i := by
      rw [e, show ∑ i, w i • B i = ∑ i, w i • b i from Finset.sum_congr rfl fun i _ => by rw [eb], b.repr_sum_self]
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at this
    rw [this]; exact ad (hw i)
  have sub : unknown K b x ⊆ Sᶜ := fun v hv h => hv (kS v h)
  have cd := Set.ncard_le_ncard sub (Set.toFinite _)
  have sm : Small (unknown K b x).ncard := by
    rcases hk with h | ⟨h, t⟩
    · exact Or.inl (by omega)
    · by_cases e : (unknown K b x).ncard ≤ 12
      exacts [Or.inl e, Or.inr ⟨by omega, t⟩]
  have asx : RealEmbeddings.Assignment x x := ⟨hx.ks.ne_zero, fun v w _ h => h⟩
  have cm := cost_mono cd
  have LF : ∀ z : V → E, (∀ v ∈ S, z v = x v) → L ≤ cosField z := fun z hz => by
    refine Subfield.closure_mono ?_
    rintro _ ⟨v, hv, w, hw, rfl⟩; exact ⟨v, w, by rw [hz v hv, hz w hw]⟩
  rcases completion hx T tab hn hG asx sm with W | ⟨M, f, g, p, q, s, t, X⟩
  · obtain ⟨a, c⟩ := cos_degree hG k1 k2 k3 (LF x fun _ _ => rfl) W
    exact Or.inl ⟨a, c.trans (Nat.mul_le_mul_left _ cm)⟩
  · have dis : Disjoint S (sixSet f g) := Set.disjoint_left.2 fun v hv h => X.unknown v h (kray_mono X.le (kS v hv))
    refine Or.inr ⟨⟨f, g, p, q, s, t, X.loose, dis⟩, X.thirty, ?_, fun ε ε0 => ?_⟩
    · obtain ⟨r, M', m1, m2, -, m4⟩ := X.one_more
      refine ⟨r, fun u hu => ?_⟩
      let K₀ := slopeField L r
      let A := (algebraicClosure K₀ ℝ).toSubfield
      have mA : ∀ u, u ∈ A ↔ IsAlgebraic K₀ u := fun u => mem_algebraicClosure_iff
      have cl : ∀ n u, RootOfDegree A n u → u ∈ A := by
        intro n u hr
        obtain ⟨p, p0, -, hp⟩ := hr
        have h1 : IsAlgebraic (algebraicClosure K₀ ℝ) u := ⟨p, p0, hp⟩
        exact (mA u).2 (h1.restrictScalars K₀)
      have h0 : K₀ ≤ A := fun u hu => (mA u).2 (isAlgebraic_algebraMap (⟨u, hu⟩ : K₀))
      have h1 : K ≤ A := absorb cl ((K_le_slope L r).trans h0) k1 k2
      have h2 : M ≤ A := absorb cl h1 X.le X.finite
      have h3 : slopeField M r ≤ A := Subfield.closure_le.2 (Set.union_subset h2 (Set.singleton_subset_iff.2 (h0 (t_mem_slope L r))))
      have h4 : M' ≤ A := absorb cl h3 m1 m2
      exact (mA u).1 (h4 (cos_le (gram_mono (X.le.trans ((K_le_slope M r).trans m1)) hG) m4 hu))
    · obtain ⟨z, z1, -, z3, z4, z5, z6⟩ := X.dense ε ε0
      have zS : ∀ v ∈ S, z v = x v := fun v hv => z3 v (Set.disjoint_left.1 dis hv)
      obtain ⟨a, c⟩ := cos_degree hG k1 k2 k3 (LF z zS) z6
      refine ⟨z, z1, zS, z4, fun v w => ⟨z5 v w, fun h => z1.orth v w ?_ h⟩, a, c.trans (Nat.mul_le_mul_left _ cm)⟩
      rintro rfl; exact hx.ks.ne_zero v (inner_self_eq_zero.1 h)

/-- With a right angle inside `S` the coordinates exist (070a, section 2). -/
theorem coordinates_of_pair (hx : IsKS x) {S : Set V} {p q : V} (hp : p ∈ S) (hq : q ∈ S) (pq : ⟪x p, x q⟫_ℝ = 0) : OneRootCoordinates x S :=
  OddTransversal.one_root (fun v _ => hx.ne_zero v) hp hq pq

end TwelveUnknown
