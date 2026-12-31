import LinearRelations.Statement
import SeventeenActive.Table
import RealEmbeddings.Main

/-! # Vectors, rays and planes over a subfield `K` of the real numbers -/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace LinearRelations

variable {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E}

/-- All coordinates lie in `K`. -/
def KVec (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (p : E) : Prop := ∀ i, b.repr p i ∈ K

/-- No nontrivial real combination of `p` and `q` vanishes. -/
def Indep (p q : E) : Prop := ∀ s t : ℝ, s • p + t • q = 0 → s = 0 ∧ t = 0

theorem KVec.smul {p : E} (h : KVec K b p) {r : ℝ} (hr : r ∈ K) : KVec K b (r • p) := fun i => by
  simpa using K.mul_mem hr (h i)

theorem KVec.add {p q : E} (h : KVec K b p) (h' : KVec K b q) : KVec K b (p + q) := fun i => by
  simpa using K.add_mem (h i) (h' i)

theorem KVec.sub {p q : E} (h : KVec K b p) (h' : KVec K b q) : KVec K b (p - q) := fun i => by
  simpa using K.sub_mem (h i) (h' i)

theorem kvec_basis (j : Fin 3) : KVec K b (b j) := fun i => by
  rw [b.repr_self, Finsupp.single_apply]; split_ifs
  exacts [K.one_mem, K.zero_mem]

theorem inner_repr (p q : E) : ⟪p, q⟫_ℝ = ∑ i, ∑ j, b.repr p i * b.repr q j * ⟪b i, b j⟫_ℝ := by
  conv_lhs => rw [← b.sum_repr p, ← b.sum_repr q]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem KVec.inner (hG : GramIn K b) {p q : E} (h : KVec K b p) (h' : KVec K b q) : ⟪p, q⟫_ℝ ∈ K := by
  rw [inner_repr (b := b)]
  exact K.sum_mem fun i _ => K.sum_mem fun j _ => K.mul_mem (K.mul_mem (h i) (h' j)) (hG i j)

theorem isKRay_iff {p : E} : IsKRay K b p ↔ p ≠ 0 ∧ ∃ q, KVec K b q ∧ ∃ c : ℝ, p = c • q := by
  constructor
  · rintro ⟨h0, r, hr, h⟩
    exact ⟨h0, r • p, fun i => by simpa using h i, r⁻¹, by rw [smul_smul, inv_mul_cancel₀ hr, one_smul]⟩
  · rintro ⟨h0, q, hq, c, rfl⟩
    have hc : c ≠ 0 := by rintro rfl; simp at h0
    exact ⟨h0, c⁻¹, inv_ne_zero hc, fun i => by simpa [hc] using hq i⟩

theorem not_kray {p : E} (h0 : p ≠ 0) (h : ¬IsKRay K b p) {q : E} (hq : KVec K b q) (c : ℝ) : p ≠ c • q :=
  fun e => h (isKRay_iff.2 ⟨h0, q, hq, c, e⟩)

/-- The direction of a `K`-ray, as a vector over `K`. -/
theorem IsKRay.vec {p : E} (h : IsKRay K b p) : ∃ q, KVec K b q ∧ q ≠ 0 ∧ ∃ c : ℝ, c ≠ 0 ∧ p = c • q := by
  obtain ⟨h0, q, hq, c, rfl⟩ := isKRay_iff.1 h
  exact ⟨q, hq, by rintro rfl; simp at h0, c, by rintro rfl; simp at h0, rfl⟩

/-- Two independent vectors over `K` in a `K`-plane. -/
theorem exists_plane {n : E} (hG : GramIn K b) (hn : KVec K b n) (n0 : n ≠ 0) :
    ∃ e f, KVec K b e ∧ KVec K b f ∧ ⟪n, e⟫_ℝ = 0 ∧ ⟪n, f⟫_ℝ = 0 ∧ Indep e f := by
  obtain ⟨i, hi⟩ : ∃ i, ⟪n, b i⟫_ℝ ≠ 0 := by
    by_contra h
    push Not at h
    refine n0 (inner_self_eq_zero (𝕜 := ℝ) |>.1 ?_)
    nth_rw 2 [← b.sum_repr n]
    rw [inner_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [real_inner_smul_right, h, mul_zero]
  obtain ⟨j, k, ij, ik, jk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    clear hi; revert i; decide
  have m : ∀ j, ⟪n, b j⟫_ℝ ∈ K := fun j => hn.inner hG (kvec_basis j)
  refine ⟨⟪n, b i⟫_ℝ • b j - ⟪n, b j⟫_ℝ • b i, ⟪n, b i⟫_ℝ • b k - ⟪n, b k⟫_ℝ • b i,
    ((kvec_basis j).smul (m i)).sub ((kvec_basis i).smul (m j)), ((kvec_basis k).smul (m i)).sub ((kvec_basis i).smul (m k)),
    ?_, ?_, fun s t h => ?_⟩
  · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]; ring
  · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]; ring
  · have hj := congrArg (fun p => b.repr p j) h
    have hk := congrArg (fun p => b.repr p k) h
    simp [ij, ik, jk, jk.symm, hi] at hj hk
    exact ⟨hj, hk⟩

/-- Two independent vectors at a right angle to `n` span its plane. -/
theorem span_plane {n e f p : E} (n0 : n ≠ 0) (he : ⟪n, e⟫_ℝ = 0) (hf : ⟪n, f⟫_ℝ = 0) (hi : Indep e f) (hp : ⟪n, p⟫_ℝ = 0) :
    ∃ s t : ℝ, p = s • e + t • f := by
  have nn : ⟪n, n⟫_ℝ ≠ 0 := inner_self_ne_zero.2 n0
  have li : LinearIndependent ℝ ![n, e, f] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hg
    have g0 : g 0 = 0 := by
      have := congrArg (fun q => ⟪n, q⟫_ℝ) hg
      simpa [inner_add_right, real_inner_smul_right, he, hf, n0] using this
    rw [g0, zero_smul, zero_add] at hg
    obtain ⟨g1, g2⟩ := hi _ _ hg
    intro i; fin_cases i <;> assumption
  let B := basisOfLinearIndependentOfCardEqFinrank li (by simp)
  have hB := B.sum_repr p
  rw [Fin.sum_univ_three] at hB
  simp only [B, coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hB
  set c := (basisOfLinearIndependentOfCardEqFinrank li (by simp)).repr p
  have c0 : c 0 = 0 := by
    rw [← hB] at hp
    simpa [inner_add_right, real_inner_smul_right, he, hf, n0] using hp
  exact ⟨c 1, c 2, by rw [← hB, c0, zero_smul, zero_add]⟩

/-- Two vectors at right angles to two different directions lie on one line. -/
theorem parallel {p q u w : E} (p0 : p ≠ 0) (h : ∀ r : ℝ, q ≠ r • p) (w0 : w ≠ 0) (h1 : ⟪u, p⟫_ℝ = 0) (h2 : ⟪u, q⟫_ℝ = 0)
    (h3 : ⟪w, p⟫_ℝ = 0) (h4 : ⟪w, q⟫_ℝ = 0) : ∃ r : ℝ, u = r • w := by
  by_cases u0 : u = 0
  · exact ⟨0, by rw [u0, zero_smul]⟩
  · obtain ⟨r, -, hr⟩ := SeventeenActive.dir_perp' p0 h u0 w0 h2 h1 h4 h3
    exact ⟨r, hr⟩

/-- **A plane with an equation over `K` has a normal over `K`.** -/
theorem exists_normal (hG : GramIn K b) {p : E} (h : OnKPlane K b p) : ∃ n, KVec K b n ∧ n ≠ 0 ∧ ⟪n, p⟫_ℝ = 0 := by
  obtain ⟨a, ha, a0, hp⟩ := h
  let D : Matrix (Fin 3) (Fin 3) K := fun i j => ⟨⟪b i, b j⟫_ℝ, hG i j⟩
  let vec : (Fin 3 → K) → E := fun q => ∑ j, (q j : ℝ) • b j
  have hv : ∀ q i, ((D.mulVecLin q i : K) : ℝ) = ⟪b i, vec q⟫_ℝ := fun q i => by
    simp only [vec, inner_sum, real_inner_smul_right, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun j _ => by simp [D, mul_comm]
  have rep : ∀ q i, b.repr (vec q) i = q i := fun q i => by
    simp only [vec]; rw [b.repr_sum_self]
  have inj : Function.Injective D.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    have z : vec q = 0 := by
      have h : ⟪∑ i, b.repr (vec q) i • b i, vec q⟫_ℝ = 0 := by
        rw [sum_inner]
        exact Finset.sum_eq_zero fun i _ => by rw [real_inner_smul_left, ← hv, hq]; simp
      rw [b.sum_repr] at h
      exact inner_self_eq_zero.1 h
    ext i; rw [← rep, z]; simp
  obtain ⟨q, hq⟩ := LinearMap.injective_iff_surjective.1 inj fun i => ⟨a i, ha i⟩
  have e : ∀ i, ⟪b i, vec q⟫_ℝ = a i := fun i => by rw [← hv, hq]
  refine ⟨vec q, fun i => by rw [rep]; exact (q i).2, fun h => a0 (funext fun i => ?_), ?_⟩
  · rw [← e, h, inner_zero_right]; rfl
  · rw [real_inner_comm]
    conv_lhs => rw [← b.sum_repr p]
    rw [sum_inner, ← hp]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, e, mul_comm]

/-- **The two ways to say "on a `K`-plane" agree**: a linear relation over `K` between the coordinates, or a right angle
with a `K`-ray. -/
theorem onKPlane_iff (hG : GramIn K b) (p : E) : OnKPlane K b p ↔ ∃ n, IsKRay K b n ∧ ⟪n, p⟫_ℝ = 0 := by
  constructor
  · intro h
    obtain ⟨n, hn, n0, h⟩ := exists_normal hG h
    exact ⟨n, isKRay_iff.2 ⟨n0, n, hn, 1, (one_smul _ _).symm⟩, h⟩
  · rintro ⟨n, hn, h⟩
    obtain ⟨q, hq, q0, c, hc, rfl⟩ := hn.vec
    have h : ⟪q, p⟫_ℝ = 0 := by simpa [real_inner_smul_left, hc] using h
    refine ⟨fun i => ⟪q, b i⟫_ℝ, fun i => hq.inner hG (kvec_basis i), fun e => q0 ?_, ?_⟩
    · rw [← inner_self_eq_zero (𝕜 := ℝ)]
      nth_rw 2 [← b.sum_repr q]
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [real_inner_smul_right, show ⟪q, b i⟫_ℝ = 0 from congrFun e i, mul_zero]
    · rw [← h]
      nth_rw 2 [← b.sum_repr p]
      rw [inner_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right, mul_comm]

/-- A right angle with two different `K`-rays: a `K`-ray. -/
theorem kray_of_two (hG : GramIn K b) {p m n : E} (p0 : p ≠ 0) (hm : IsKRay K b m) (hn : IsKRay K b n)
    (hmn : ∀ r : ℝ, n ≠ r • m) (h1 : ⟪p, m⟫_ℝ = 0) (h2 : ⟪p, n⟫_ℝ = 0) : IsKRay K b p := by
  obtain ⟨m', km, m0, c, hc, rfl⟩ := hm.vec
  obtain ⟨n', kn, n0, d, hd, rfl⟩ := hn.vec
  have h1 : ⟪p, m'⟫_ℝ = 0 := by simpa [real_inner_smul_right, hc] using h1
  have h2 : ⟪p, n'⟫_ℝ = 0 := by simpa [real_inner_smul_right, hd] using h2
  have hmn' : ∀ r : ℝ, n' ≠ r • m' := fun r e => hmn (d * r * c⁻¹) (by
    rw [e, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one])
  obtain ⟨e, f, ke, kf, me, mf, hi⟩ := exists_plane hG km m0
  -- the vector over `K` at right angles to both
  set w := ⟪n', f⟫_ℝ • e - ⟪n', e⟫_ℝ • f with hw
  have kw : KVec K b w := (ke.smul (kn.inner hG kf)).sub (kf.smul (kn.inner hG ke))
  have w0 : w ≠ 0 := by
    intro h
    obtain ⟨h3, h4⟩ := hi ⟪n', f⟫_ℝ (-⟪n', e⟫_ℝ) (by rw [neg_smul, ← sub_eq_add_neg]; exact h)
    have e0 : e ≠ 0 := by rintro rfl; exact one_ne_zero (hi 1 0 (by simp)).1
    obtain ⟨r, hr⟩ := parallel (p := e) (q := f) (u := n') (w := m') e0
      (fun r h => one_ne_zero (hi (-r) 1 (by rw [h]; module)).2) m0 (by linarith) h3 me mf
    exact hmn' r hr
  obtain ⟨r, hr⟩ := parallel (p := m') (q := n') (u := p) (w := w) m0 hmn' w0 h1 h2
    (by rw [hw, real_inner_comm, inner_sub_right, real_inner_smul_right, real_inner_smul_right, me, mf]; ring)
    (by rw [hw, real_inner_comm, inner_sub_right, real_inner_smul_right, real_inner_smul_right]; ring)
  exact isKRay_iff.2 ⟨p0, w, kw, r, hr⟩

end LinearRelations
