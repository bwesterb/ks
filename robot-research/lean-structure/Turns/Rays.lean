import Turns.Matrix
import BowTies.Space

/-! # From matrices to rays: the theorem on turns -/

open scoped InnerProductSpace
open TriangleRules Classical

namespace Turns

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {c : ℝ}

/-! ### Unit vectors, transition matrices -/

/-- The unit vector on a ray. -/
noncomputable def nx (x : V → E) (v : V) : E := (‖x v‖)⁻¹ • x v

theorem nx_inner (u v : V) : ⟪nx x u, nx x v⟫_ℝ = ⟪x u, x v⟫_ℝ / (‖x u‖ * ‖x v‖) := by
  rw [nx, nx, real_inner_smul_left, real_inner_smul_right, div_eq_mul_inv, mul_inv]; ring

theorem nx_sq (u v : V) : ⟪nx x u, nx x v⟫_ℝ ^ 2 = cosSq x u v := by
  rw [nx_inner, cosSq, div_pow, mul_pow]

theorem nx_norm (h : ∀ v, x v ≠ 0) (v : V) : ‖nx x v‖ = 1 := by
  rw [nx, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h v))]

theorem nx_zero {u v : V} (h : ⟪x u, x v⟫_ℝ = 0) : ⟪nx x u, nx x v⟫_ℝ = 0 := by
  rw [nx_inner, h, zero_div]

theorem nx_ne {u v : V} (h0 : ∀ v, x v ≠ 0) (h : ⟪x u, x v⟫_ℝ ≠ 0) : ⟪nx x u, nx x v⟫_ℝ ≠ 0 := by
  rw [nx_inner]
  exact div_ne_zero h (mul_ne_zero (norm_ne_zero_iff.2 (h0 u)) (norm_ne_zero_iff.2 (h0 v)))

theorem cosSq_nonneg (u v : V) : 0 ≤ cosSq x u v := by unfold cosSq; positivity

theorem cosTwoSq_nonneg (u v : V) : 0 ≤ cosTwoSq x u v := sq_nonneg _

theorem cosSq_comm (u v : V) : cosSq x u v = cosSq x v u := by
  unfold cosSq; rw [real_inner_comm, mul_comm (‖x u‖ ^ 2)]

theorem cosSq_self (h : ∀ v, x v ≠ 0) (v : V) : cosSq x v v = 1 := by
  rw [← nx_sq, real_inner_self_eq_norm_sq, nx_norm h]; norm_num

theorem cosSq_orth {u v : V} (h : ⟪x u, x v⟫_ℝ = 0) : cosSq x u v = 0 := by
  rw [cosSq, h]; simp

/-- `b` lists a base. -/
structure Lists (x : V → E) (B : Finset V) (b : Fin 3 → V) : Prop where
  inj : Function.Injective b
  mem : ∀ v, v ∈ B ↔ ∃ i, b i = v
  orth : ∀ i j, i ≠ j → ⟪x (b i), x (b j)⟫_ℝ = 0

theorem exists_list {B : Finset V} (h : (orthGraph x).IsNClique 3 B) : ∃ b, Lists x B b := by
  obtain ⟨p, q, r, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 h
  have hp := h1.2; have hq := h2.2; have hr := h3.2
  refine ⟨![p, q, r], ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact h1.1 hij
    · exact h2.1 hij
    · exact h1.1 hij.symm
    · exact h3.1 hij
    · exact h2.1 hij.symm
    · exact h3.1 hij.symm
  · intro v
    constructor
    · intro hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    · exact hp
    · exact hq
    · exact (real_inner_comm _ _).trans hp
    · exact hr
    · exact (real_inner_comm _ _).trans hq
    · exact (real_inner_comm _ _).trans hr

theorem frame (h0 : ∀ v, x v ≠ 0) {B : Finset V} {b : Fin 3 → V} (h : Lists x B b) :
    ∃ e : OrthonormalBasis (Fin 3) ℝ E, ∀ i, e i = nx x (b i) := by
  have hon : Orthonormal ℝ fun i => nx x (b i) :=
    ⟨fun i => nx_norm h0 _, fun i j hij => nx_zero (h.orth i j hij)⟩
  refine ⟨OrthonormalBasis.mk hon ?_, fun i => by rw [OrthonormalBasis.coe_mk]⟩
  rw [hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)]

/-- The transition matrix of two bases. -/
noncomputable def trans (x : V → E) (b d : Fin 3 → V) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ⟪nx x (b i), nx x (d j)⟫_ℝ

theorem trans_orth (h0 : ∀ v, x v ≠ 0) {B C : Finset V} {b d : Fin 3 → V} (hb : Lists x B b)
    (hd : Lists x C d) : Orth (trans x b d) := by
  obtain ⟨e, he⟩ := frame h0 hb
  obtain ⟨f, hf⟩ := frame h0 hd
  have := e.toMatrix_orthonormalBasis_mem_orthogonal f
  convert this using 1
  ext i j
  rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, he, hf, trans]

theorem trans_transpose (b d : Fin 3 → V) : (trans x b d).transpose = trans x d b := by
  ext i j; exact real_inner_comm (nx x (d i)) (nx x (b j))

/-! ### The angles at the middle ray are the imbalances -/

theorem sq_eq {p v1 v2 X1 X2 : ℝ} (hp : p < 1) (h1 : p + v1 ^ 2 + v2 ^ 2 = 1) (h2 : X1 ^ 2 + X2 ^ 2 = 1)
    (h3 : X1 * v1 + X2 * v2 = 0) :
    (1 - 2 * X1 ^ 2) ^ 2 = (|v1 ^ 2 - v2 ^ 2| / (1 - p)) ^ 2 ∧
    (1 - 2 * X2 ^ 2) ^ 2 = (|v1 ^ 2 - v2 ^ 2| / (1 - p)) ^ 2 := by
  have hn : 1 - p ≠ 0 := by linarith
  have e1 : X1 ^ 2 * (1 - p) = v2 ^ 2 := by
    linear_combination (-X1 ^ 2) * h1 + v2 ^ 2 * h2 + (X1 * v1 - X2 * v2) * h3
  have e2 : X2 ^ 2 * (1 - p) = v1 ^ 2 := by
    linear_combination (-X2 ^ 2) * h1 + v1 ^ 2 * h2 - (X1 * v1 - X2 * v2) * h3
  rw [div_pow, sq_abs, ← div_pow]
  constructor
  · congr 1; rw [eq_div_iff hn]; linear_combination -h1 - 2 * e1
  · rw [← neg_sq]; congr 1; rw [eq_div_iff hn]; linear_combination h1 + 2 * e2

/-- For `m` orthogonal to `b i` and `d j`: the squared cosines of twice the angles between `m` and the two
mates of `d j` are the squared row imbalance of the transition matrix. -/
theorem mates (h0 : ∀ v, x v ≠ 0) {B C : Finset V} {b d : Fin 3 → V} (hb : Lists x B b)
    (hd : Lists x C d) {m : V} {i j : Fin 3} (hi : ⟪x m, x (b i)⟫_ℝ = 0) (hj : ⟪x m, x (d j)⟫_ℝ = 0)
    (hlt : cosSq x (b i) (d j) < 1) {k : Fin 3} (hk : k ≠ j) :
    cosTwoSq x m (d k) = rowImb (trans x b d) i j ^ 2 := by
  obtain ⟨f, hf⟩ := frame h0 hd
  have hr := row_sq (trans_orth h0 hb hd) i j
  have s1 := f.sum_inner_mul_inner (nx x m) (nx x (b i))
  have s2 := f.sum_inner_mul_inner (nx x m) (nx x m)
  rw [real_inner_self_eq_norm_sq, nx_norm h0] at s2
  rw [nx_zero hi] at s1
  simp only [hf] at s1 s2
  have e : ∀ g : Fin 3 → ℝ, ∑ k, g k = g j + g (j + 1) + g (j + 2) := by
    intro g; rw [Fin.sum_univ_three]; fin_cases j <;> simp <;> ring
  rw [e] at s1 s2
  rw [nx_zero hj] at s1 s2
  have hp : trans x b d i j ^ 2 < 1 := by rw [trans, nx_sq]; exact hlt
  have := sq_eq (X1 := ⟪nx x m, nx x (d (j + 1))⟫_ℝ) (X2 := ⟪nx x m, nx x (d (j + 2))⟫_ℝ) hp hr
    (by rw [real_inner_comm (nx x m) (nx x (d (j + 1))), real_inner_comm (nx x m) (nx x (d (j + 2)))] at s2
        linarith)
    (by rw [real_inner_comm (nx x (b i)) (nx x (d (j + 1))), real_inner_comm (nx x (b i)) (nx x (d (j + 2)))] at s1
        simp only [trans]; linarith)
  rw [nx_sq, nx_sq] at this
  have hk' : k = j + 1 ∨ k = j + 2 :=
    (by decide : ∀ k j : Fin 3, k ≠ j → k = j + 1 ∨ k = j + 2) k j hk
  rcases hk' with rfl | rfl
  · exact this.1
  · exact this.2

/-! ### Turns without the superfluous conditions -/

/-- As `IsTurn`, without `y ≠ z` and without the conditions that `m` is not in `B` and not in `C`. -/
structure IsWeakTurn (x : V → E) (T : Finset (Finset V)) (p : Turn V) : Prop where
  my : ⟪x p.m, x p.y⟫_ℝ = 0
  mz : ⟪x p.m, x p.z⟫_ℝ = 0
  not_orth : ⟪x p.y, x p.z⟫_ℝ ≠ 0
  hB : p.B ∈ T
  hC : p.C ∈ T
  yB : p.y ∈ p.B
  zC : p.z ∈ p.C
  uB : p.u ∈ p.B
  wC : p.w ∈ p.C
  uy : p.u ≠ p.y
  wz : p.w ≠ p.z

theorem IsTurn.weak {p : Turn V} (h : IsTurn x T p) : IsWeakTurn x T p :=
  ⟨h.my, h.mz, h.not_orth, h.hB, h.hC, h.yB, h.zC, h.uB, h.wC, h.uy, h.wz⟩

theorem in_base (h0 : ∀ v, x v ≠ 0) (hT : Bases x T) {B : Finset V} (hB : B ∈ T) {m u : V} (hm : m ∈ B)
    (hu : u ∈ B) : cosTwoSq x m u = 1 := by
  unfold cosTwoSq
  by_cases h : m = u
  · subst h; rw [cosSq_self h0]; norm_num
  · rw [cosSq_orth ((hT B hB).1 hm hu h).2]; norm_num

/-- A turn with a positive term satisfies all conditions, and `cos² (y, z) < 1`. -/
theorem strong (hx : BowTies.IsRays x) (hT : Bases x T) (hc : 25 / 48 ≤ c) {p : Turn V}
    (h : IsWeakTurn x T p) (ha : 0 < p.term c x) : IsTurn x T p ∧ cosSq x p.y p.z < 1 := by
  have h1 := cosSq_nonneg (x := x) p.y p.z
  have h2 : 0 ≤ c * cosTwoSq x p.m p.w := mul_nonneg (by linarith) (cosTwoSq_nonneg _ _)
  have h3 : 0 ≤ c * cosTwoSq x p.m p.u := mul_nonneg (by linarith) (cosTwoSq_nonneg _ _)
  unfold Turn.term at ha
  rw [mul_add] at ha
  refine ⟨⟨h.my, h.mz, ?_, h.not_orth, h.hB, h.hC, h.yB, h.zC, ?_, ?_, h.uB, h.wC, h.uy, h.wz⟩, by linarith⟩
  · intro e; rw [e, cosSq_self hx.ne_zero] at ha; linarith
  · intro hm; rw [in_base hx.ne_zero hT h.hB hm h.uB] at ha; linarith
  · intro hm; rw [in_base hx.ne_zero hT h.hC hm h.wC] at ha; linarith

/-- The two bases of a turn have no ray in common. -/
theorem IsTurn.disjoint (hx : BowTies.IsRays x) (hT : Bases x T) {p : Turn V} (h : IsTurn x T p) :
    Disjoint p.B p.C := by
  rw [Finset.disjoint_left]
  intro r hB hC
  have hry : r ≠ p.y := by rintro rfl; exact h.not_orth ((hT _ h.hC).1 hC h.zC h.ne).2
  have hrz : r ≠ p.z := by rintro rfl; exact h.not_orth ((hT _ h.hB).1 h.yB hB h.ne).2
  have h1 := ((hT _ h.hB).1 hB h.yB hry).2
  have h2 := ((hT _ h.hC).1 hC h.zC hrz).2
  obtain ⟨t, ht⟩ := BowTies.perp_unique (hx.ne_zero p.y) (hx.ne_zero p.m) (hx.not_parallel _ _ h.ne)
    h.my h.mz h1 h2
  exact hx.not_parallel p.m r (fun e => h.mB (e ▸ hB)) t ht

/-- The middle ray is determined by the ends. -/
theorem mid_unique (hx : BowTies.IsRays x) {p q : Turn V} (h : IsTurn x T p) (h' : IsTurn x T q)
    (he : s(p.y, p.z) = s(q.y, q.z)) : p.m = q.m := by
  by_contra hne
  have h1 : ⟪x q.m, x p.y⟫_ℝ = 0 ∧ ⟪x q.m, x p.z⟫_ℝ = 0 := by
    rcases Sym2.eq_iff.1 he with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    exacts [⟨h'.my, h'.mz⟩, ⟨h'.mz, h'.my⟩]
  obtain ⟨t, ht⟩ := BowTies.perp_unique (hx.ne_zero p.y) (hx.ne_zero p.m) (hx.not_parallel _ _ h.ne)
    h.my h.mz h1.1 h1.2
  exact hx.not_parallel p.m q.m hne t ht

/-- The term of a turn is `1/3 - L` at the entry `(y, z)` of the transition matrix. -/
theorem term_eq (hx : BowTies.IsRays x) {p : Turn V} (h : IsTurn x T p) (hlt : cosSq x p.y p.z < 1)
    {b d : Fin 3 → V} (hb : Lists x p.B b) (hd : Lists x p.C d) {i j : Fin 3} (hi : b i = p.y)
    (hj : d j = p.z) : p.term c x = 1 / 3 - L c (trans x b d) i j := by
  obtain ⟨k, hk⟩ := (hd.mem _).1 h.wC
  obtain ⟨l, hl⟩ := (hb.mem _).1 h.uB
  have h1 : cosTwoSq x p.m p.w = rowImb (trans x b d) i j ^ 2 := by
    rw [← hk]
    exact mates hx.ne_zero hb hd (by rw [hi]; exact h.my) (by rw [hj]; exact h.mz) (by rwa [hi, hj])
      (by rintro rfl; exact h.wz (hk.symm.trans hj))
  have h2 : cosTwoSq x p.m p.u = colImb (trans x b d) i j ^ 2 := by
    rw [← hl, mates hx.ne_zero hd hb (i := j) (j := i) (by rw [hj]; exact h.mz) (by rw [hi]; exact h.my)
      (by rw [hi, hj, cosSq_comm]; exact hlt) (by rintro rfl; exact h.uy (hl.symm.trans hi)),
      ← trans_transpose]
    rfl
  rw [Turn.term, h1, h2, L, trans, nx_sq, hi, hj]; ring

/-- The set of the two bases of a turn. -/
noncomputable def Turn.pair (p : Turn V) : Finset (Finset V) := {p.B, p.C}

/-- The sets counted by `untouched`. -/
noncomputable def pairsU (x : V → E) (T : Finset (Finset V)) : Finset (Finset (Finset V)) :=
  (T.powersetCard 2).filter fun P => ∀ B ∈ P, ∀ C ∈ P, B ≠ C →
    Disjoint B C ∧ ∀ b ∈ B, ∀ c ∈ C, ⟪x b, x c⟫_ℝ ≠ 0

theorem untouched_le : untouched x T ≤ (T.powersetCard 2).card :=
  Finset.card_le_card (Finset.filter_subset _ _)

theorem untouched_zero (h : ∀ P ∈ T.powersetCard 2, ∃ B ∈ P, ∃ C ∈ P, B ≠ C ∧
    ∃ b ∈ B, ∃ c ∈ C, ⟪x b, x c⟫_ℝ = 0) : untouched x T = 0 := by
  refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun P hPf => ?_)
  obtain ⟨hP, h'⟩ := Finset.mem_filter.1 hPf
  obtain ⟨B, hB, C, hC, hne, b, hb, c, hc, h0⟩ := h P hP
  exact (h' B hB C hC hne).2 b hb c hc h0

theorem pair_mem (hx : BowTies.IsRays x) (hT : Bases x T) (hc : Admissible c) {p : Turn V}
    (h : IsWeakTurn x T p) (ha : 0 < p.term c x) : p.pair ∈ pairsU x T := by
  obtain ⟨h, hlt⟩ := strong hx hT (admissible_ge hc) h ha
  have hd := h.disjoint hx hT
  have hne : p.B ≠ p.C := by
    intro e; rw [← e] at hd; exact Finset.disjoint_left.1 hd h.yB h.yB
  have key : ∀ b ∈ p.B, ∀ c ∈ p.C, ⟪x b, x c⟫_ℝ ≠ 0 := by
    intro r hr s hs h0
    obtain ⟨b, hb⟩ := exists_list (hT _ h.hB)
    obtain ⟨d, hd⟩ := exists_list (hT _ h.hC)
    obtain ⟨i, hi⟩ := (hb.mem _).1 h.yB
    obtain ⟨j, hj⟩ := (hd.mem _).1 h.zC
    obtain ⟨k, hk⟩ := (hb.mem _).1 hr
    obtain ⟨l, hl⟩ := (hd.mem _).1 hs
    rw [term_eq hx h hlt hb hd hi hj] at ha
    have := factTwo hc _ (trans_orth hx.ne_zero hb hd)
      ⟨k, l, by rw [trans, hk, hl]; exact nx_zero h0⟩ i j (by linarith)
    rw [trans, hi, hj] at this
    exact nx_ne hx.ne_zero h.not_orth this
  rw [pairsU, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨?_, Finset.card_pair hne⟩, ?_⟩
  · intro A hA
    rw [Turn.pair, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    exacts [h.hB, h.hC]
  · intro A hA B hB hAB
    rw [Turn.pair, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact absurd rfl hAB
    · exact ⟨hd, key⟩
    · exact ⟨hd.symm, fun b hb c hc => by rw [real_inner_comm]; exact key c hc b hb⟩
    · exact absurd rfl hAB

/-- One pair of bases takes at most `1/3`. -/
theorem fibre (hx : BowTies.IsRays x) (hT : Bases x T) (hc : Admissible c) {A B : Finset V}
    (hA : A ∈ T) (hB : B ∈ T) (P : Finset (Turn V))
    (hP : ∀ p ∈ P, IsWeakTurn x T p ∧ 0 < p.term c x ∧ p.pair = {A, B})
    (hinj : ∀ p ∈ P, ∀ q ∈ P, p.m = q.m → s(p.y, p.z) = s(q.y, q.z) → p = q) :
    ∑ p ∈ P, max 0 (p.term c x) ≤ 1 / 3 := by
  have hcc := admissible_ge hc
  obtain ⟨a, ha⟩ := exists_list (hT _ hA)
  obtain ⟨b, hb⟩ := exists_list (hT _ hB)
  have ex : ∀ p : Turn V, ∃ ij : Fin 3 × Fin 3, p ∈ P →
      s(a ij.1, b ij.2) = s(p.y, p.z) ∧ p.term c x = 1 / 3 - L c (trans x a b) ij.1 ij.2 := by
    intro p
    by_cases hp : p ∈ P
    swap
    · exact ⟨(0, 0), fun h => absurd h hp⟩
    obtain ⟨hw, hpos, he⟩ := hP p hp
    obtain ⟨h, hlt⟩ := strong hx hT hcc hw hpos
    have hne : p.B ≠ p.C := by
      intro e; have hd := h.disjoint hx hT
      rw [← e] at hd; exact Finset.disjoint_left.1 hd h.yB h.yB
    have hBm : p.B = A ∨ p.B = B := by
      have : p.B ∈ p.pair := by simp [Turn.pair]
      simpa [he] using this
    have hCm : p.C = A ∨ p.C = B := by
      have : p.C ∈ p.pair := by simp [Turn.pair]
      simpa [he] using this
    rcases hBm with eB | eB <;> rcases hCm with eC | eC
    · exact absurd (eB.trans eC.symm) hne
    · obtain ⟨i, hi⟩ := (ha.mem _).1 (eB ▸ h.yB)
      obtain ⟨j, hj⟩ := (hb.mem _).1 (eC ▸ h.zC)
      refine ⟨(i, j), fun _ => ⟨by rw [hi, hj], ?_⟩⟩
      exact term_eq hx h hlt (by rwa [eB]) (by rwa [eC]) hi hj
    · obtain ⟨i, hi⟩ := (hb.mem _).1 (eB ▸ h.yB)
      obtain ⟨j, hj⟩ := (ha.mem _).1 (eC ▸ h.zC)
      refine ⟨(j, i), fun _ => ⟨by rw [hi, hj, Sym2.eq_swap], ?_⟩⟩
      rw [term_eq hx h hlt (by rwa [eB]) (by rwa [eC]) hi hj, ← trans_transpose, L_transpose]
    · exact absurd (eB.trans eC.symm) hne
  choose g hg using ex
  calc ∑ p ∈ P, max 0 (p.term c x)
      ≤ ∑ ij : Fin 3 × Fin 3, max 0 (1 / 3 - L c (trans x a b) ij.1 ij.2) := by
        refine Finset.sum_le_sum_of_injOn g ?_ (Finset.subset_univ _) ?_ fun _ _ _ => le_max_left _ _
        · intro p hp q hq e
          have e1 : s(p.y, p.z) = s(q.y, q.z) := by
            rw [← (hg p hp).1, ← (hg q hq).1, e]
          have h1 := hP p hp; have h2 := hP q hq
          exact hinj p hp q hq (mid_unique hx (strong hx hT hcc h1.1 h1.2.1).1
            (strong hx hT hcc h2.1 h2.2.1).1 e1) e1
        · intro p hp; rw [(hg p hp).2]
    _ ≤ 1 / 3 := by
        rw [Fintype.sum_prod_type]
        exact factOne hc _ (trans_orth hx.ne_zero ha hb)

/-- The theorem on turns, for the weaker conditions. -/
theorem turns_weak (hc : Admissible c) (hx : BowTies.IsRays x) (hT : Bases x T) (P : Finset (Turn V))
    (hP : ∀ p ∈ P, IsWeakTurn x T p)
    (hinj : ∀ p ∈ P, ∀ q ∈ P, p.m = q.m → s(p.y, p.z) = s(q.y, q.z) → p = q) :
    ∑ p ∈ P, max 0 (p.term c x) ≤ untouched x T / 3 := by
  have h1 : ∑ p ∈ P, max 0 (p.term c x) = ∑ p ∈ P with 0 < p.term c x, max 0 (p.term c x) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with h
    · rfl
    · exact max_eq_left (not_lt.1 h)
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := Turn.pair) (t := pairsU x T)]
  · calc _ ≤ ∑ _S ∈ pairsU x T, (1 / 3 : ℝ) := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hS' := Finset.mem_powersetCard.1 (Finset.mem_filter.1 hS).1
          obtain ⟨A, B, -, rfl⟩ := Finset.card_eq_two.1 hS'.2
          refine fibre hx hT hc (A := A) (B := B) (hS'.1 (by simp)) (hS'.1 (by simp)) _ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter] at hp
            exact ⟨hP p hp.1.1, hp.1.2, hp.2⟩
          · intro p hp q hq
            simp only [Finset.mem_filter] at hp hq
            exact hinj p hp.1.1 q hq.1.1
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, untouched, pairsU]
          ring
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact pair_mem hx hT hc (hP p hp.1) hp.2

theorem turnTheorem (hc : Admissible c) : TurnTheorem c := fun _ _ hx hT P hP hinj =>
  turns_weak hc hx hT P (fun p hp => (hP p hp).weak) hinj

end Turns
