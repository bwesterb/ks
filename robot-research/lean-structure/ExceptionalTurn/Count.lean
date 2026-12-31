import ExceptionalTurn.Rays
import ExceptionalTurn.Weights
import ExceptionalTurn.Harmonic

/-!
# The count over the turns: (2), (3), (4)

All three are cases of one statement, `count`: a rule `q` whose values over the nine entries add up to at most 1.
-/

open scoped InnerProductSpace
open TriangleRules Classical

namespace ExceptionalTurn

open Turns

/-! ### The matrix of an active entry is `R₊` or `R₋` -/

theorem NF.eq_Rmat {S : Mat} {s t u b d k ε : ℝ} (h : NF S s t u b d k ε) : S = Rmat ε s t u := by
  obtain ⟨s0, t0, u0, t1, u1, lt, b0, d0, k0, ep, bb, dd, kk, -, e00, e01, e02, e10, e20, e11, e12, e21, e22⟩ := h
  have hs : s < 1 := lt.trans_le (mul_le_one₀ t1 u0.le u1)
  have hN : 0 < 1 - s ^ 2 := by nlinarith
  have a0 : 0 < √(1 + t ^ 2) := by positivity
  have c0 : 0 < √(1 + u ^ 2) := by positivity
  have r0 : 0 < √(1 - s ^ 2) := Real.sqrt_pos.2 hN
  have a2 := Real.sq_sqrt (by positivity : 0 ≤ 1 + t ^ 2)
  have c2 := Real.sq_sqrt (by positivity : 0 ≤ 1 + u ^ 2)
  have r2 := Real.sq_sqrt hN.le
  have hb : b = √(1 - s ^ 2) / √(1 + t ^ 2) := by
    rw [eq_div_iff a0.ne']
    refine (sq_eq_sq₀ (by positivity) r0.le).1 ?_
    rw [mul_pow, a2, r2, bb]
  have hd : d = √(1 - s ^ 2) / √(1 + u ^ 2) := by
    rw [eq_div_iff c0.ne']
    refine (sq_eq_sq₀ (by positivity) r0.le).1 ?_
    rw [mul_pow, c2, r2, dd]
  have hk : k = 1 / (√(1 + t ^ 2) * √(1 + u ^ 2)) := by
    refine mul_right_cancel₀ hN.ne' ?_
    rw [kk, hb, hd]; field_simp; exact r2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Rmat]
  · exact e00
  · rw [e01, hb]
  · rw [e02, hb]; ring
  · rw [e10, hd]
  · rw [e11, hk]; ring
  · rw [e12, hk]; ring
  · rw [e20, hd]; ring
  · rw [e21, hk]; ring
  · rw [e22, hk]; ring

/-- At an active entry a rule, and `J`, have the values of `R₊` or of `R₋`. -/
theorem values {q : Mat → Fin 3 → Fin 3 → ℝ} (hq : Rule q) {φ : ℝ → ℝ} (hφ : ∀ t, φ (-t) = φ t) {R : Mat} (hR : Orth R)
    {i j : Fin 3} (hA : Active R i j) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      q R i j = q (Rmat ε |R i j| (rowR R i j) (colR R i j)) 0 0 ∧
      JK φ R = JK φ (Rmat ε |R i j| (rowR R i j) (colR R i j)) := by
  obtain ⟨e, f, α, β, hα, hβ, e0, f0, b, d, k, ε, h⟩ := normal hR hA
  have hO := orth_perm hR e f
  refine ⟨ε, h.ep, ?_, ?_⟩
  · rw [← h.eq_Rmat]
    have := hq.sign _ hO α β hα hβ 0 0
    rw [hq.perm _ hR, e0, f0] at this
    exact this.symm
  · rw [← h.eq_Rmat, JK_sgn hφ hα hβ, JK_perm]

/-! ### Rules with sum at most 1 -/

/-- The sum over the nine entries is at most 1. -/
def Sub (q : Mat → Fin 3 → Fin 3 → ℝ) : Prop := ∀ R, Orth R → ∑ i, ∑ j, q R i j ≤ 1

theorem rule_gY {g : ℝ → ℝ} (hg : Weight g) : Rule (gY g) where
  nonneg _ _ i j := gY_nonneg hg i j
  supp _ _ i j h := by by_contra h'; exact h (gY_not h')
  sign R _ α β hα hβ i j := by
    have h : ∀ k l, |sgn α β R k l| = |R k l| := abs_sgn hα hβ
    change gY g (sgn α β R) i j = _
    unfold gY; simp only [active_congr h, Y_congr h]
  perm R _ e f i j := by unfold gY; simp only [active_perm, Y_perm]
  transpose R _ i j := by unfold gY; simp only [active_transpose, Y_transpose]

theorem rule_normed {w : Mat → Fin 3 → Fin 3 → ℝ} (hw : Rule w) : Rule (normed w) where
  nonneg R hR i j := div_nonneg (hw.nonneg R hR i j)
    (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => hw.nonneg R hR k l)
  supp R hR i j h := hw.supp R hR i j fun h0 => h (by rw [normed, h0, zero_div])
  sign R hR α β hα hβ i j := by unfold normed; simp only [hw.sign R hR α β hα hβ]
  perm R hR e f i j := by
    unfold normed; simp only [hw.perm R hR]
    congr 1
    rw [← Equiv.sum_comp e (fun k => ∑ l, w R k l)]
    exact Finset.sum_congr rfl fun k _ => Equiv.sum_comp f (fun l => w R (e k) l)
  transpose R hR i j := by
    unfold normed; simp only [hw.transpose R hR]
    rw [Finset.sum_comm]

theorem sub_normed (w : Mat → Fin 3 → Fin 3 → ℝ) : Sub (normed w) := by
  intro R _
  unfold normed
  simp only [← Finset.sum_div]
  exact div_self_le_one _

/-! ### One pair of bases -/

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {N : Finset ℕ} {a : ℕ → ℝ} {q : Mat → Fin 3 → Fin 3 → ℝ}

theorem summand_le (hq : Rule q) {φ : ℝ → ℝ} (hφ : ∀ t, φ (-t) = φ t) (hx : BowTies.IsRays x) (hT : Bases x T)
    {p : Turn V} (h : IsTurn x T p) (hlt : sT x p < tT x p * uT x p) (Z : ℝ) {b d : Fin 3 → V} (hb : Lists x p.B b)
    (hd : Lists x p.C d) {i j : Fin 3} (hi : b i = p.y) (hj : d j = p.z) :
    summand φ q Z x p ≤ q (Turns.trans x b d) i j * (Z - JK φ (Turns.trans x b d)) := by
  obtain ⟨h1, h2, h3, -, -⟩ := turn_entry hx h hb hd hi hj
  obtain ⟨ε, he, k1, k2⟩ := values hq hφ (trans_orth hx.ne_zero hb hd) (turn_active hx hT h hlt hb hd hi hj)
  rw [k1, k2, ← h1, ← h2, ← h3]
  unfold summand
  rcases he with rfl | rfl
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- "Its total charge is again at most `Z - J`." -/
theorem fibre (ha : ∀ n ∈ N, 0 ≤ a n) (hq : Rule q) (hs : Sub q) (hx : BowTies.IsRays x) (hT : Bases x T) {Z : ℝ}
    (hZ : JK (ker N a) 1 ≤ Z) {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) (P : Finset (Turn V))
    (hP : ∀ p ∈ P, IsTurn x T p ∧ sT x p < tT x p * uT x p ∧ p.pair = {A, B})
    (hinj : ∀ p ∈ P, ∀ q ∈ P, p.m = q.m → s(p.y, p.z) = s(q.y, q.z) → p = q) :
    ∑ p ∈ P, summand (ker N a) q Z x p ≤ Z - JB (ker N a) x A B := by
  obtain ⟨b, hb⟩ := exists_list (hT _ hA)
  obtain ⟨d, hd⟩ := exists_list (hT _ hB)
  have hφ := ker_neg N a
  have hR := trans_orth hx.ne_zero hb hd
  have hJ := JB_le ha hx.ne_zero hT hA hB
  have hD : 0 ≤ Z - JB (ker N a) x A B := by linarith
  have ex : ∀ p : Turn V, ∃ ij : Fin 3 × Fin 3, p ∈ P → s(b ij.1, d ij.2) = s(p.y, p.z) ∧
      summand (ker N a) q Z x p ≤ q (Turns.trans x b d) ij.1 ij.2 * (Z - JB (ker N a) x A B) := by
    intro p
    by_cases hp : p ∈ P
    swap
    · exact ⟨(0, 0), fun h => absurd h hp⟩
    obtain ⟨h, hlt, he⟩ := hP p hp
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
    · obtain ⟨i, hi⟩ := (hb.mem _).1 (eB ▸ h.yB)
      obtain ⟨j, hj⟩ := (hd.mem _).1 (eC ▸ h.zC)
      refine ⟨(i, j), fun _ => ⟨by rw [hi, hj], ?_⟩⟩
      rw [JB_trans hb hd]
      exact summand_le hq hφ hx hT h hlt Z (by rwa [eB]) (by rwa [eC]) hi hj
    · obtain ⟨i, hi⟩ := (hd.mem _).1 (eB ▸ h.yB)
      obtain ⟨j, hj⟩ := (hb.mem _).1 (eC ▸ h.zC)
      refine ⟨(j, i), fun _ => ⟨by rw [hi, hj, Sym2.eq_swap], ?_⟩⟩
      have := summand_le hq hφ hx hT h hlt Z (b := d) (d := b) (by rwa [eB]) (by rwa [eC]) hi hj
      rwa [← trans_transpose, hq.transpose _ hR, JK_transpose, ← JB_trans hb hd] at this
    · exact absurd (eB.trans eC.symm) hne
  choose f hf using ex
  calc ∑ p ∈ P, summand (ker N a) q Z x p
      ≤ ∑ ij : Fin 3 × Fin 3, q (Turns.trans x b d) ij.1 ij.2 * (Z - JB (ker N a) x A B) := by
        refine Finset.sum_le_sum_of_injOn f ?_ (Finset.subset_univ _) ?_ fun _ _ _ => mul_nonneg (hq.nonneg _ hR _ _) hD
        · intro p hp r hr e
          have e1 : s(p.y, p.z) = s(r.y, r.z) := by rw [← (hf p hp).1, ← (hf r hr).1, e]
          exact hinj p hp r hr (mid_unique hx (hP p hp).1 (hP r hr).1 e1) e1
        · intro p hp; exact (hf p hp).2
    _ = (∑ i, ∑ j, q (Turns.trans x b d) i j) * (Z - JB (ker N a) x A B) := by
        rw [← Finset.sum_mul, Fintype.sum_prod_type]
    _ ≤ 1 * (Z - JB (ker N a) x A B) := mul_le_mul_of_nonneg_right (hs _ hR) hD
    _ = _ := one_mul _

/-! ### All pairs -/

/-- **The general count**: any rule with sum at most 1, over the turns with `s < tu`. -/
theorem count (ha : ∀ n ∈ N, 0 ≤ a n) (hq : Rule q) (hs : Sub q) (hx : BowTies.IsRays x) (hT : Bases x T)
    {P : Finset (Turn V)} (hP : TurnList x T P) {Z : ℝ} (hZ : JK (ker N a) 1 ≤ Z) :
    ∑ p ∈ P with sT x p < tT x p * uT x p, summand (ker N a) q Z x p ≤
      Z * untouched x T + T.card * JK (ker N a) 1 / 2 + otherJ (ker N a) x T := by
  have h1 : ∑ p ∈ P with sT x p < tT x p * uT x p, summand (ker N a) q Z x p ≤
      ∑ S ∈ pairsU x T, (Z - JP (ker N a) x S) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Turn.pair) (t := pairsU x T)]
    · refine Finset.sum_le_sum fun S hS => ?_
      have hS' := Finset.mem_powersetCard.1 (Finset.mem_filter.1 hS).1
      obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.1 hS'.2
      rw [JP_pair hAB]
      refine fibre ha hq hs hx hT hZ (hS'.1 (by simp)) (hS'.1 (by simp)) _ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter] at hp
        exact ⟨hP.1 p hp.1.1, hp.1.2, hp.2⟩
      · intro p hp r hr
        simp only [Finset.mem_filter] at hp hr
        exact hP.2 p hp.1.1 r hr.1.1
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact turn_missing hx hT (hP.1 p hp.1) hp.2
  have h2 := missing_ge (T := T) ha hx.ne_zero hT
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
  have h3 : ((pairsU x T).card : ℝ) = untouched x T := rfl
  rw [h3] at h1
  linarith

theorem ruleCount : RuleCount := fun _ _ ha _ hw _ _ _ hx hT _ hP _ hZ =>
  count ha (rule_normed hw) (sub_normed _) hx hT hP hZ

/-! ### (3) and (2) -/

theorem gY_Rmat {g : ℝ → ℝ} {ε s t u : ℝ} (s0 : 0 < s) (t0 : 0 < t) (t1 : t ≤ 1) (u0 : 0 < u) (u1 : u ≤ 1) (h : s < t * u) :
    gY g (Rmat ε s t u) 0 0 = g (s / (t * u)) := by
  have hs : s < 1 := h.trans_le (mul_le_one₀ t1 u0.le u1)
  have r0 : 0 < √(1 - s ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have e : ∀ v : ℝ, 0 < v → v ≤ 1 → ratio (√(1 - s ^ 2) / √(1 + v ^ 2)) (√(1 - s ^ 2) * v / √(1 + v ^ 2)) = v := by
    intro v v0 v1
    have a0 : 0 < √(1 + v ^ 2) := by positivity
    have p1 : 0 < √(1 - s ^ 2) / √(1 + v ^ 2) := by positivity
    have p2 : √(1 - s ^ 2) * v / √(1 + v ^ 2) = √(1 - s ^ 2) / √(1 + v ^ 2) * v := by ring
    rw [p2, ratio_of_le, abs_mul, mul_div_cancel_left₀ _ (abs_pos.2 p1.ne').ne', abs_of_pos v0]
    rw [abs_mul, abs_of_pos v0]; exact mul_le_of_le_one_right (abs_nonneg _) v1
  have hr : rowR (Rmat ε s t u) 0 0 = t := e t t0 t1
  have hc : colR (Rmat ε s t u) 0 0 = u := e u u0 u1
  have h0 : |Rmat ε s t u 0 0| = s := abs_of_pos s0
  have hA : Active (Rmat ε s t u) 0 0 := by rw [active_iff, hr, hc, h0]; exact ⟨s0, h⟩
  rw [gY_active hA, hA.toReal, hr, hc, h0]

theorem harmonicCount : HarmonicCount := by
  intro N a ha g hg h1 V x T hx hT P hP Z hZ
  refine le_trans (le_of_eq ?_) (count ha (rule_gY hg) (fun R hR => sum_le_one hg h1 hR) hx hT hP hZ)
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨s0, t0, t1, u0, u1⟩ := turn_pos hx hT (hP.1 p hp)
  have tu : 0 < tT x p * uT x p := mul_pos t0 u0
  split_ifs with h
  · unfold summand Jstar
    rw [gY_Rmat s0 t0 t1 u0 u1 h, gY_Rmat s0 t0 t1 u0 u1 h, ← mul_min_of_nonneg _ _ (hg.nonneg _ (div_pos s0 tu)),
      min_sub_sub_left]
  · rw [hg.zero _ ((one_le_div tu).2 (not_lt.1 h)), zero_mul]

theorem ker_empty (a : ℕ → ℝ) (t : ℝ) : ker ∅ a t = 0 := Finset.sum_empty

theorem turnCount : TurnCount := by
  intro g hg h1 V x T hx hT P hP
  have z : ∀ R, JK (ker ∅ fun _ => 0) R = 0 := fun R => by unfold JK; simp [ker_empty]
  have := harmonicCount ∅ (fun _ => 0) (by simp) g hg h1 x T hx hT P hP 1 (by rw [z]; norm_num)
  have o : otherJ (ker ∅ fun _ => 0) x T = 0 := by unfold otherJ JB; simp [ker_empty]
  rw [o, z] at this
  simp only [Jstar, z] at this
  simpa using this

/-! ### The largest tangents -/

theorem tanMax_attained (hT : Bases x T) {y m : V} (h : Eligible x T m y) :
    ∃ B ∈ T, y ∈ B ∧ m ∉ B ∧ ∃ u ∈ B, u ≠ y ∧ tanMax x T m y = tanNear x m u := by
  have hf : {r | ∃ B ∈ T, y ∈ B ∧ m ∉ B ∧ ∃ u ∈ B, u ≠ y ∧ r = tanNear x m u}.Finite := by
    refine ((T.biUnion id).finite_toSet.image fun u : V => tanNear x m u).subset ?_
    rintro r ⟨B, hB, -, -, u, hu, -, rfl⟩
    exact ⟨u, Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨B, hB, hu⟩), rfl⟩
  have hn : {r | ∃ B ∈ T, y ∈ B ∧ m ∉ B ∧ ∃ u ∈ B, u ≠ y ∧ r = tanNear x m u}.Nonempty := by
    obtain ⟨-, B, hB, hy, hm⟩ := h
    obtain ⟨u, hu, huy⟩ := Finset.exists_mem_ne (by rw [(hT B hB).card_eq]; norm_num) y
    exact ⟨_, B, hB, hy, hm, u, hu, huy, rfl⟩
  exact hn.csSup_mem hf

/-- The tangents of any supplying base are at most the largest one. -/
theorem le_tanMax {y m : V} {B : Finset V} (hB : B ∈ T) (hy : y ∈ B) (hm : m ∉ B) {u : V} (hu : u ∈ B) (huy : u ≠ y) :
    tanNear x m u ≤ tanMax x T m y := by
  refine le_csSup (Set.Finite.bddAbove ?_) ⟨B, hB, hy, hm, u, hu, huy, rfl⟩
  refine ((T.biUnion id).finite_toSet.image fun u : V => tanNear x m u).subset ?_
  rintro r ⟨B, hB, -, -, u, hu, -, rfl⟩
  exact ⟨u, Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨B, hB, hu⟩), rfl⟩

/-- "Maximisation gives the largest left side of (2)": for each turn. -/
theorem term_le_max {g : ℝ → ℝ} (hg : Weight g) (hx : BowTies.IsRays x) (hT : Bases x T) {p : Turn V} (h : IsTurn x T p) :
    g (sT x p / (tT x p * uT x p)) ≤ g (√(cosSq x p.y p.z) / (tanMax x T p.m p.z * tanMax x T p.m p.y)) := by
  obtain ⟨s0, t0, t1, u0, u1⟩ := turn_pos hx hT h
  have a1 : tT x p ≤ tanMax x T p.m p.z := le_tanMax h.hC h.zC h.mC h.wC h.wz
  have a2 : uT x p ≤ tanMax x T p.m p.y := le_tanMax h.hB h.yB h.mB h.uB h.uy
  have b1 := t0.trans_le a1; have b2 := u0.trans_le a2
  exact hg.anti _ _ (div_pos s0 (mul_pos b1 b2))
    (div_le_div_of_nonneg_left s0.le (mul_pos t0 u0) (mul_le_mul a1 a2 u0.le b1.le))

theorem turnCountMax : TurnCountMax := by
  intro g hg h1 V x T hx hT P hP hrev
  have ex : ∀ y m : V, ∃ Bu : Finset V × V, Eligible x T m y →
      Bu.1 ∈ T ∧ y ∈ Bu.1 ∧ m ∉ Bu.1 ∧ Bu.2 ∈ Bu.1 ∧ Bu.2 ≠ y ∧ tanMax x T m y = tanNear x m Bu.2 := by
    intro y m
    by_cases h : Eligible x T m y
    · obtain ⟨B, h1, h2, h3, u, h4, h5, h6⟩ := tanMax_attained hT h
      exact ⟨(B, u), fun _ => ⟨h1, h2, h3, h4, h5, h6⟩⟩
    · exact ⟨(∅, y), fun h' => absurd h' h⟩
  choose f hf using ex
  let mk : V × V × V → Turn V := fun p =>
    ⟨p.1, p.2.1, p.2.2, (f p.1 p.2.1).1, (f p.2.2 p.2.1).1, (f p.1 p.2.1).2, (f p.2.2 p.2.1).2⟩
  have hmk : Function.Injective mk := by
    rintro ⟨y, m, z⟩ ⟨y', m', z'⟩ h
    simp only [mk, Turn.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, -⟩ := h
    rfl
  have key := turnCount g hg h1 x T hx hT (P.image mk) ⟨by
      intro p hp
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨h1, h2, h3, h4⟩ := hP r hr
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hf _ _ h1
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hf _ _ h2
      exact ⟨h1.1, h2.1, h3, h4, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5⟩, by
      intro p hp q hq hpq he
      obtain ⟨⟨y, m, z⟩, hr, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨⟨y', m', z'⟩, hr', rfl⟩ := Finset.mem_image.1 hq
      obtain rfl : m = m' := hpq
      have he' : s(y, z) = s(y', z') := he
      rcases Sym2.eq_iff.1 he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hr' (hrev _ hr)⟩
  rw [Finset.sum_image fun _ _ _ _ h => hmk h] at key
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun p hp => ?_)) key
  obtain ⟨h1, h2, -, -⟩ := hP p hp
  simp only [mk, sT, tT, uT]
  rw [(hf _ _ h1).2.2.2.2.2, (hf _ _ h2).2.2.2.2.2]

/-- **The example of the introduction**: at most one turn with both end tangents at least `1/√2` and `s < 1/6` is supplied
by a given pair of bases (in one of the two directions). -/
theorem one_turn (hx : BowTies.IsRays x) (hT : Bases x T) {p r : Turn V} (hp : IsTurn x T p) (hr : IsTurn x T r)
    (he : p.pair = r.pair) (p1 : sT x p < 1 / 6) (r1 : sT x r < 1 / 6) (p2 : 1 / √2 ≤ tT x p) (p3 : 1 / √2 ≤ uT x p)
    (r2 : 1 / √2 ≤ tT x r) (r3 : 1 / √2 ≤ uT x r) : p.m = r.m ∧ s(p.y, p.z) = s(r.y, r.z) := by
  by_contra hne
  have hpr : p ≠ r := by rintro rfl; exact hne ⟨rfl, rfl⟩
  have s2 : 1 / √2 * (1 / √2) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
  have w0 : (0 : ℝ) ≤ 1 / √2 := by positivity
  have val : ∀ p, IsTurn x T p → sT x p < 1 / 6 → 1 / √2 ≤ tT x p → 1 / √2 ≤ uT x p →
      sT x p / (tT x p * uT x p) < 1 / 3 := by
    intro p _ h1 h2 h3
    have := mul_le_mul h2 h3 w0 (w0.trans h2)
    rw [s2] at this
    rw [div_lt_iff₀ (by linarith)]; linarith
  -- the list `{B, C}` of the two bases has at most one missing pair
  have hT' : Bases x p.pair := by
    intro A hA
    rw [Turn.pair, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    exacts [hT _ hp.hB, hT _ hp.hC]
  have mem : ∀ r, IsTurn x T r → r.pair = p.pair → IsTurn x p.pair r := by
    intro r h e
    exact ⟨h.my, h.mz, h.ne, h.not_orth, e ▸ by simp [Turn.pair], e ▸ by simp [Turn.pair], h.yB, h.zC, h.mB, h.mC, h.uB,
      h.wC, h.uy, h.wz⟩
  have key := turnCount gInd weight_ind.1 weight_ind.2 x p.pair hx hT' {p, r} ⟨by
      intro a ha
      rw [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      exacts [mem _ hp rfl, mem _ hr he.symm], by
      intro a ha b hb h1 h2
      rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rfl
      · exact absurd ⟨h1, h2⟩ hne
      · exact absurd ⟨h1.symm, h2.symm⟩ hne
      · rfl⟩
  rw [Finset.sum_pair hpr, gInd, gInd, ite_eq_left (val p hp p1 p2 p3), ite_eq_left (val r hr r1 r2 r3)] at key
  have hc : p.pair.card ≤ 2 := by unfold Turn.pair; exact Finset.card_le_two
  have h5 : untouched x p.pair ≤ 1 := untouched_le.trans (by
    rw [Finset.card_powersetCard]
    exact (Nat.choose_le_choose 2 hc).trans (by decide : Nat.choose 2 2 ≤ 1))
  have : (untouched x p.pair : ℝ) ≤ 1 := by exact_mod_cast h5
  linarith

end ExceptionalTurn
