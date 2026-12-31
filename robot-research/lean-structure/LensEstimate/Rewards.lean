import LensEstimate.Statement
import ExceptionalTurn.Pay

/-!
# Section 3: the rewards of the turns, for any payment

`count_pay`: any rule `q` for the shares of the entries with sum at most 1, any even kernel `φ`, any payment `ψ(J) ≥ 0`: the turns supplied
by a missing pair get together at most `ψ(J)`.  In `ExceptionalTurn` the payment is `Z - J`; here it is `(D - J - 2)₊`.
-/

open scoped InnerProductSpace
open TriangleRules Classical

namespace LensEstimate

open Turns hiding mates
open ExceptionalTurn

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- The share of the turn times the payment, the smaller value for the two matrices. -/
noncomputable def summandP (φ : ℝ → ℝ) (q : ExceptionalTurn.Mat → Fin 3 → Fin 3 → ℝ) (ψ : ℝ → ℝ) (x : V → E) (p : Turn V) : ℝ :=
  min (q (Rmat 1 (sT x p) (tT x p) (uT x p)) 0 0 * ψ (JK φ (Rmat 1 (sT x p) (tT x p) (uT x p))))
    (q (Rmat (-1) (sT x p) (tT x p) (uT x p)) 0 0 * ψ (JK φ (Rmat (-1) (sT x p) (tT x p) (uT x p))))

variable {φ ψ : ℝ → ℝ} {q : ExceptionalTurn.Mat → Fin 3 → Fin 3 → ℝ}

theorem summandP_le (hq : Rule q) (hφ : ∀ t, φ (-t) = φ t) (hx : BowTies.IsRays x) (hT : Bases x T)
    {p : Turn V} (h : IsTurn x T p) (hlt : sT x p < tT x p * uT x p) {b d : Fin 3 → V} (hb : Lists x p.B b)
    (hd : Lists x p.C d) {i j : Fin 3} (hi : b i = p.y) (hj : d j = p.z) :
    summandP φ q ψ x p ≤ q (Turns.trans x b d) i j * ψ (JK φ (Turns.trans x b d)) := by
  obtain ⟨h1, h2, h3, -, -⟩ := turn_entry hx h hb hd hi hj
  obtain ⟨ε, he, k1, k2⟩ := values hq hφ (trans_orth hx.ne_zero hb hd) (turn_active hx hT h hlt hb hd hi hj)
  rw [k1, k2, ← h1, ← h2, ← h3]
  unfold summandP
  rcases he with rfl | rfl
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- The turns supplied by one pair. -/
theorem fibre_pay (hq : Rule q) (hs : Sub q) (hφ : ∀ t, φ (-t) = φ t) (hψ : ∀ j, 0 ≤ ψ j) (hx : BowTies.IsRays x) (hT : Bases x T)
    {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) (P : Finset (Turn V))
    (hP : ∀ p ∈ P, IsTurn x T p ∧ sT x p < tT x p * uT x p ∧ p.pair = {A, B})
    (hinj : ∀ p ∈ P, ∀ q ∈ P, p.m = q.m → s(p.y, p.z) = s(q.y, q.z) → p = q) :
    ∑ p ∈ P, summandP φ q ψ x p ≤ ψ (JB φ x A B) := by
  obtain ⟨b, hb⟩ := exists_list (hT _ hA)
  obtain ⟨d, hd⟩ := exists_list (hT _ hB)
  have hR := trans_orth hx.ne_zero hb hd
  have ex : ∀ p : Turn V, ∃ ij : Fin 3 × Fin 3, p ∈ P → s(b ij.1, d ij.2) = s(p.y, p.z) ∧
      summandP φ q ψ x p ≤ q (Turns.trans x b d) ij.1 ij.2 * ψ (JB φ x A B) := by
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
      exact summandP_le hq hφ hx hT h hlt (by rwa [eB]) (by rwa [eC]) hi hj
    · obtain ⟨i, hi⟩ := (hd.mem _).1 (eB ▸ h.yB)
      obtain ⟨j, hj⟩ := (hb.mem _).1 (eC ▸ h.zC)
      refine ⟨(j, i), fun _ => ⟨by rw [hi, hj, Sym2.eq_swap], ?_⟩⟩
      have := summandP_le (ψ := ψ) hq hφ hx hT h hlt (b := d) (d := b) (by rwa [eB]) (by rwa [eC]) hi hj
      rwa [← trans_transpose, hq.transpose _ hR, JK_transpose, ← JB_trans hb hd] at this
    · exact absurd (eB.trans eC.symm) hne
  choose f hf using ex
  calc ∑ p ∈ P, summandP φ q ψ x p
      ≤ ∑ ij : Fin 3 × Fin 3, q (Turns.trans x b d) ij.1 ij.2 * ψ (JB φ x A B) := by
        refine Finset.sum_le_sum_of_injOn f ?_ (Finset.subset_univ _) ?_ fun _ _ _ => mul_nonneg (hq.nonneg _ hR _ _) (hψ _)
        · intro p hp r hr e
          have e1 : s(p.y, p.z) = s(r.y, r.z) := by rw [← (hf p hp).1, ← (hf r hr).1, e]
          exact hinj p hp r hr (mid_unique hx (hP p hp).1 (hP r hr).1 e1) e1
        · intro p hp; exact (hf p hp).2
    _ = (∑ i, ∑ j, q (Turns.trans x b d) i j) * ψ (JB φ x A B) := by rw [← Finset.sum_mul, Fintype.sum_prod_type]
    _ ≤ 1 * ψ (JB φ x A B) := mul_le_mul_of_nonneg_right (hs _ hR) (hψ _)
    _ = _ := one_mul _

/-- **All pairs.** -/
theorem count_pay (hq : Rule q) (hs : Sub q) (hφ : ∀ t, φ (-t) = φ t) (hψ : ∀ j, 0 ≤ ψ j) (hx : BowTies.IsRays x) (hT : Bases x T)
    {P : Finset (Turn V)} (hP : TurnList x T P) :
    ∑ p ∈ P with sT x p < tT x p * uT x p, summandP φ q ψ x p ≤ ∑ S ∈ pairsU x T, ψ (JP φ x S) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Turn.pair) (t := pairsU x T)]
  · refine Finset.sum_le_sum fun S hS => ?_
    have hS' := Finset.mem_powersetCard.1 (Finset.mem_filter.1 hS).1
    obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.1 hS'.2
    rw [JP_pair hAB]
    refine fibre_pay hq hs hφ hψ hx hT (hS'.1 (by simp)) (hS'.1 (by simp)) _ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter] at hp
      exact ⟨hP.1 p hp.1.1, hp.1.2, hp.2⟩
    · intro p hp r hr
      simp only [Finset.mem_filter] at hp hr
      exact hP.2 p hp.1.1 r hr.1.1
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact turn_missing hx hT (hP.1 p hp.1) hp.2

/-! ### The reward of 057z -/

/-- The payment `(g - 2)₊`. -/
noncomputable def pay2 (j : ℝ) : ℝ := max 0 (21 / 4 - j - 2)

lemma w10_nonneg (v : ℝ) : 0 ≤ w10 v := le_max_left _ _

theorem summand_rewL {p : Turn V} (s0 : 0 < sT x p) (t0 : 0 < tT x p) (t1 : tT x p ≤ 1)
    (u0 : 0 < uT x p) (u1 : uT x p ≤ 1) (h : sT x p < tT x p * uT x p)
    (hO : ∀ ε, ε = 1 ∨ ε = -1 → Orth (Rmat ε (sT x p) (tT x p) (uT x p))) :
    summandP φ4 (qE w10) pay2 x p = rewL (sT x p) (tT x p) (uT x p) := by
  have key : ∀ ε, ε = 1 ∨ ε = -1 → ∀ i j k l : Fin 3,
      (if ε = 1 then (1 : Equiv.Perm (Fin 3)) else Equiv.swap 1 2) i = j →
      (if ε = 1 then (1 : Equiv.Perm (Fin 3)) else Equiv.swap 1 2) k = l → i = 1 → k = 2 →
      qE w10 (Rmat ε (sT x p) (tT x p) (uT x p)) 0 0 * pay2 (JK φ4 (Rmat ε (sT x p) (tT x p) (uT x p))) =
        rewA (Rmat ε (sT x p) (tT x p) (uT x p)) (sT x p) i j k l := by
    intro ε he i j k l hij hkl hi hk
    have nf := nf_Rmat he s0 t0 t1 u0 u1 h
    have p0 : (if ε = 1 then (1 : Equiv.Perm (Fin 3)) else Equiv.swap 1 2) 0 = 0 := by split_ifs <;> decide
    have e : (Finset.univ.filter fun ρ : Equiv.Perm (Fin 3) => Exc (Rmat ε (sT x p) (tT x p) (uT x p)) ρ) =
        {if ε = 1 then (1 : Equiv.Perm (Fin 3)) else Equiv.swap 1 2} := by ext ρ; simp [nf.exc]
    rw [JK_four (hO ε he), rewA, qE, ite_eq_left (nf.active rfl), e, Finset.sum_singleton, Fin.sum_univ_three, p0, nf.e00,
      abs_of_pos s0]
    subst hi hk
    rw [hij, hkl]; rfl
  unfold summandP rewL
  rw [ite_eq_left h, key 1 (Or.inl rfl) 1 1 2 2 (by simp) (by simp) rfl rfl,
    key (-1) (Or.inr rfl) 1 2 2 1 (by rw [ite_eq_right (by norm_num)]; decide) (by rw [ite_eq_right (by norm_num)]; decide) rfl rfl]

/-- "`∑ B ≤ (g - 2)₊`", over all missing pairs. -/
theorem rewards (hx : BowTies.IsRays x) (hT : Bases x T) {P : Finset (Turn V)} (hP : TurnList x T P) :
    ∑ p ∈ P, rewL (sT x p) (tT x p) (uT x p) ≤ ∑ S ∈ pairsU x T, max 0 (21 / 4 - JP φ4 x S - 2) := by
  refine le_trans (le_of_eq ?_) (count_pay (φ := φ4) (ψ := pay2) (rule_qE w10_nonneg) (sub_qE w10_nonneg) (ker_neg _ _)
    (fun j => le_max_left _ _) hx hT hP)
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨s0, t0, t1, u0, u1⟩ := turn_pos hx hT (hP.1 p hp)
  split_ifs with h
  · have s1 := h.trans_le (mul_le_one₀ t1 u0.le u1)
    exact (summand_rewL s0 t0 t1 u0 u1 h fun ε he => orth_Rmat he (pow_le_one₀ s0.le s1.le)).symm
  · unfold rewL; rw [ite_eq_right h]

/-! ### The prices, for any division of `κ J` between the two ends -/

section Prices
open TwoAverages (partners Con unique_angle)
open TurnsHarmonic (Fend)

variable {M : ℝ → ℝ → ℝ} {κ : ℝ}

theorem prices_general (hM : ∀ X Y, M X Y + M Y X = κ * JXY X Y) (hx : BowTies.IsRays x) (hT : Bases x T) :
    ∑ A ∈ T, ∑ v ∈ A, ∑ B ∈ partners x T A v, ∑ y ∈ B with (orthGraph x).Adj v y, M (Fend x A v y) (Fend x B y v) =
      κ / 2 * ∑ q ∈ T ×ˢ T with Con x q.1 q.2, JB φ4 x q.1 q.2 := by
  let G : Finset V → Finset V → ℝ := fun A B => ∑ v ∈ A, ∑ y ∈ B with (orthGraph x).Adj v y, M (Fend x A v y) (Fend x B y v)
  have G0 : ∀ {A B : Finset V}, (¬∃ a ∈ A, ∃ b ∈ B, (orthGraph x).Adj a b) → G A B = 0 := fun h =>
    Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun y hy => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
      exact absurd ⟨v, hv, y, h1, h2⟩ h
  have G1 : ∀ {A B : Finset V}, A ∈ T → B ∈ T → Disjoint A B → ∀ {v y}, v ∈ A → y ∈ B → (orthGraph x).Adj v y →
      G A B = M (Fend x A v y) (Fend x B y v) := by
    intro A B hA hB d v y hv hy h
    simp only [G]
    rw [Finset.sum_eq_single v, Finset.sum_eq_single y]
    · intro y' h' ne
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h'
      exact absurd (unique_angle hx hT hA hB d hv hv h1 hy h2 h).2 ne
    · exact fun hn => absurd (Finset.mem_filter.2 ⟨hy, h⟩) hn
    · intro v' hv' ne
      refine Finset.sum_eq_zero fun y' h' => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h'
      exact absurd (unique_angle hx hT hA hB d hv' hv h1 hy h2 h).1 ne
    · exact fun hn => absurd hv hn
  have Gadd : ∀ {A B : Finset V}, A ∈ T → B ∈ T → Con x A B → G A B + G B A = κ * JB φ4 x A B := by
    intro A B hA hB c
    obtain ⟨d, v, hv, y, hy, h⟩ := c
    rw [G1 hA hB d hv hy h, G1 hB hA d.symm hy hv h.symm, JB_contact hx.ne_zero hT hA hB hv hy h.2, hM]
  have h1 : ∑ A ∈ T, ∑ v ∈ A, ∑ B ∈ partners x T A v, ∑ y ∈ B with (orthGraph x).Adj v y, M (Fend x A v y) (Fend x B y v) =
      ∑ q ∈ T ×ˢ T with Con x q.1 q.2, G q.1 q.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun A hA => ?_
    have : ∀ v ∈ A, ∑ B ∈ partners x T A v, ∑ y ∈ B with (orthGraph x).Adj v y, M (Fend x A v y) (Fend x B y v) =
        ∑ B ∈ T, if Disjoint A B then ∑ y ∈ B with (orthGraph x).Adj v y, M (Fend x A v y) (Fend x B y v) else 0 := by
      intro v hv
      rw [← Finset.sum_filter]
      refine Finset.sum_subset (fun B hB => ?_) fun B hB hn => ?_
      · obtain ⟨a, b, -⟩ := mem_partners.1 hB; exact Finset.mem_filter.2 ⟨a, b⟩
      · obtain ⟨a, b⟩ := Finset.mem_filter.1 hB
        refine Finset.sum_eq_zero fun y hy => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
        exact absurd (mem_partners.2 ⟨a, b, y, h1, h2⟩) hn
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun B hB => ?_
    dsimp only
    by_cases c : Con x A B
    · rw [ite_eq_left c]; simp only [ite_eq_left c.1]; rfl
    · rw [ite_eq_right c]
      by_cases d : Disjoint A B
      · simp only [ite_eq_left d]; exact G0 fun h => c ⟨d, h⟩
      · simp only [ite_eq_right d]; simp
  have h2 : ∑ q ∈ T ×ˢ T with Con x q.1 q.2, G q.1 q.2 = ∑ q ∈ T ×ˢ T with Con x q.1 q.2, G q.2 q.1 := by
    refine Finset.sum_bij' (fun q _ => q.swap) (fun q _ => q.swap) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) <;>
    · intro q hq
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hq
      obtain ⟨a1, a2⟩ := Finset.mem_product.1 a
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨a2, a1⟩, b.symm⟩
  have h3 : ∑ q ∈ T ×ˢ T with Con x q.1 q.2, G q.1 q.2 + ∑ q ∈ T ×ˢ T with Con x q.1 q.2, G q.2 q.1 =
      κ * ∑ q ∈ T ×ˢ T with Con x q.1 q.2, JB φ4 x q.1 q.2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hq
    obtain ⟨a1, a2⟩ := Finset.mem_product.1 a
    exact Gadd a1 a2 b
  rw [h1]; linarith

/-- "The two prices sum to `μ J`." -/
lemma mu38_add (X Y : ℝ) : mu38 X Y + mu38 Y X = 498 * JXY X Y := by
  unfold mu38 JXY
  simp only [Fin.sum_univ_five]
  ring

end Prices

end LensEstimate
