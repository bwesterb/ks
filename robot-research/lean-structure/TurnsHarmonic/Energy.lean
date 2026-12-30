import TurnsHarmonic.Joint
import Turns.Sum

/-!
# The fourth harmonic, summed over all pairs of bases

`Jp x B C` is the sum of `P₄ (cos)` over the nine pairs of rays of two bases.  Its sum over all ordered
pairs of bases of a list, a base with itself included, is not negative.  Then its value for equal bases, for
bases with one common ray, and a bound for disjoint bases with a right angle between them.
-/

open scoped InnerProductSpace
open TriangleRules Classical

namespace TurnsHarmonic

open Turns

/-! ### Fourth moments of unit vectors in space -/

theorem sum_mul_self_expand {ι : Type*} (S : Finset ι) (p : ι → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S, p i * p j = (∑ i ∈ S, p i) ^ 2 := by rw [sq, Finset.sum_mul_sum]

/-- `∑ cos⁴ ≥ n²/5` for `n` unit vectors in 3-space, over all ordered pairs. -/
theorem fourth_moment {ι : Type*} (S : Finset ι) (a b c : ι → ℝ) (h : ∀ i ∈ S, a i ^ 2 + b i ^ 2 + c i ^ 2 = 1) :
    (S.card : ℝ) ^ 2 ≤ 5 * ∑ i ∈ S, ∑ j ∈ S, (a i * a j + b i * b j + c i * c j) ^ 4 := by
  have e : ∑ i ∈ S, ∑ j ∈ S, (a i * a j + b i * b j + c i * c j) ^ 4 =
      (∑ i ∈ S, a i ^ 4) ^ 2 + (∑ i ∈ S, b i ^ 4) ^ 2 + (∑ i ∈ S, c i ^ 4) ^ 2
      + 6 * (∑ i ∈ S, a i ^ 2 * b i ^ 2) ^ 2 + 6 * (∑ i ∈ S, a i ^ 2 * c i ^ 2) ^ 2
      + 6 * (∑ i ∈ S, b i ^ 2 * c i ^ 2) ^ 2
      + 4 * (∑ i ∈ S, a i ^ 3 * b i) ^ 2 + 4 * (∑ i ∈ S, a i ^ 3 * c i) ^ 2 + 4 * (∑ i ∈ S, b i ^ 3 * a i) ^ 2
      + 4 * (∑ i ∈ S, b i ^ 3 * c i) ^ 2 + 4 * (∑ i ∈ S, c i ^ 3 * a i) ^ 2 + 4 * (∑ i ∈ S, c i ^ 3 * b i) ^ 2
      + 12 * (∑ i ∈ S, a i ^ 2 * b i * c i) ^ 2 + 12 * (∑ i ∈ S, a i * b i ^ 2 * c i) ^ 2
      + 12 * (∑ i ∈ S, a i * b i * c i ^ 2) ^ 2 := by
    simp only [← sum_mul_self_expand, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have n : (S.card : ℝ) = (∑ i ∈ S, a i ^ 4) + (∑ i ∈ S, b i ^ 4) + (∑ i ∈ S, c i ^ 4)
      + 2 * (∑ i ∈ S, a i ^ 2 * b i ^ 2) + 2 * (∑ i ∈ S, a i ^ 2 * c i ^ 2) + 2 * (∑ i ∈ S, b i ^ 2 * c i ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : (a i ^ 2 + b i ^ 2 + c i ^ 2) ^ 2 = 1 := by rw [h i hi]; norm_num
    push_cast
    linarith
  rw [e, n]
  generalize ∑ i ∈ S, a i ^ 4 = A
  generalize ∑ i ∈ S, b i ^ 4 = B
  generalize ∑ i ∈ S, c i ^ 4 = C
  generalize ∑ i ∈ S, a i ^ 2 * b i ^ 2 = D
  generalize ∑ i ∈ S, a i ^ 2 * c i ^ 2 = F
  generalize ∑ i ∈ S, b i ^ 2 * c i ^ 2 = G
  have cs : (A + B + C + 2 * D + 2 * F + 2 * G) ^ 2 ≤ 5 * (A ^ 2 + B ^ 2 + C ^ 2 + 6 * D ^ 2 + 6 * F ^ 2 + 6 * G ^ 2) := by
    linarith [sq_nonneg (A - B), sq_nonneg (A - C), sq_nonneg (B - C), sq_nonneg (A - 3 * D), sq_nonneg (A - 3 * F),
      sq_nonneg (A - 3 * G), sq_nonneg (B - 3 * D), sq_nonneg (B - 3 * F), sq_nonneg (B - 3 * G),
      sq_nonneg (C - 3 * D), sq_nonneg (C - 3 * F), sq_nonneg (C - 3 * G), sq_nonneg (D - F), sq_nonneg (D - G),
      sq_nonneg (F - G)]
  refine cs.trans ?_
  have : ∀ z : ℝ, 0 ≤ z ^ 2 := sq_nonneg
  linarith [this (∑ i ∈ S, a i ^ 3 * b i), this (∑ i ∈ S, a i ^ 3 * c i), this (∑ i ∈ S, b i ^ 3 * a i),
    this (∑ i ∈ S, b i ^ 3 * c i), this (∑ i ∈ S, c i ^ 3 * a i), this (∑ i ∈ S, c i ^ 3 * b i),
    this (∑ i ∈ S, a i ^ 2 * b i * c i), this (∑ i ∈ S, a i * b i ^ 2 * c i), this (∑ i ∈ S, a i * b i * c i ^ 2)]

/-! ### Pairs of bases -/

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- The sum of `P₄ (cos)` over the pairs of rays of two bases `B`, `C`; the part `-30 cos² + 3` adds up to
`-63/8`. -/
noncomputable def Jp (x : V → E) (B C : Finset V) : ℝ := (35 * ∑ u ∈ B, ∑ v ∈ C, cosSq x u v ^ 2 - 63) / 8

theorem Jp_comm (B C : Finset V) : Jp x B C = Jp x C B := by
  unfold Jp; rw [Finset.sum_comm]; simp only [cosSq_comm (x := x)]

theorem inner_coord (u v : E) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]; ring

/-- **The energy of the fourth harmonic**: the sum over all ordered pairs of bases is at least 0. -/
theorem energy (h0 : ∀ v, x v ≠ 0) (hT : Bases x T) : 0 ≤ ∑ B ∈ T, ∑ C ∈ T, Jp x B C := by
  have h := fourth_moment (T.sigma fun B => B) (fun p => nx x p.2 0) (fun p => nx x p.2 1) (fun p => nx x p.2 2)
    (fun p _ => by
      have := real_inner_self_eq_norm_sq (nx x p.2)
      rw [nx_norm h0, inner_coord] at this
      linarith)
  have hc : ((T.sigma fun B => B).card : ℝ) = 3 * T.card := by
    have : ∑ B ∈ T, B.card = ∑ _B ∈ T, 3 := Finset.sum_congr rfl fun B hB => (hT B hB).card_eq
    rw [Finset.card_sigma, this]
    simp [mul_comm]
  rw [hc] at h
  have e : ∑ p ∈ T.sigma (fun B => B), ∑ q ∈ T.sigma (fun B => B),
      (nx x p.2 0 * nx x q.2 0 + nx x p.2 1 * nx x q.2 1 + nx x p.2 2 * nx x q.2 2) ^ 4 =
      ∑ B ∈ T, ∑ C ∈ T, ∑ u ∈ B, ∑ v ∈ C, cosSq x u v ^ 2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun B _ => ?_
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun v _ => ?_
    rw [← inner_coord, ← nx_sq]; ring
  rw [e] at h
  have e2 : ∑ B ∈ T, ∑ C ∈ T, Jp x B C = (35 * ∑ B ∈ T, ∑ C ∈ T, ∑ u ∈ B, ∑ v ∈ C, cosSq x u v ^ 2
      - 63 * (T.card : ℝ) ^ 2) / 8 := by
    unfold Jp
    simp only [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [e2]; nlinarith

theorem sum_list {B : Finset V} {b : Fin 3 → V} (hb : Lists x B b) (f : V → ℝ) : ∑ v ∈ B, f v = ∑ i, f (b i) := by
  have : B = Finset.univ.map ⟨b, hb.inj⟩ := by
    ext v; rw [hb.mem]; simp
  rw [this, Finset.sum_map]; rfl

theorem Jp_trans {B C : Finset V} {b d : Fin 3 → V} (hb : Lists x B b) (hd : Lists x C d) :
    Jp x B C = JJ (Turns.trans x b d) := by
  unfold Jp JJ quart
  rw [sum_list hb]
  simp only [sum_list hd, Turns.trans]
  congr 3
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← nx_sq]; ring

theorem Jp_self (h0 : ∀ v, x v ≠ 0) {B : Finset V} (hB : (orthGraph x).IsNClique 3 B) : Jp x B B = 21 / 4 := by
  have : ∀ u ∈ B, ∑ v ∈ B, cosSq x u v ^ 2 = 1 := by
    intro u hu
    rw [Finset.sum_eq_single u, cosSq_self h0]
    · norm_num
    · intro v hv hvu
      rw [cosSq_orth (hB.1 hu hv hvu.symm).2]; norm_num
    · exact fun h => absurd hu h
  unfold Jp
  rw [Finset.sum_congr rfl this, Finset.sum_const, hB.card_eq]; norm_num

theorem list_other {B : Finset V} (hB : (orthGraph x).IsNClique 3 B) {v u : V} (hv : v ∈ B) (hu : u ∈ B)
    (h : u ≠ v) : ∃ b, Lists x B b ∧ b 0 = v ∧ b 1 = u := by
  obtain ⟨b, hb⟩ := exists_list hB
  obtain ⟨i, rfl⟩ := (hb.mem _).1 hv
  obtain ⟨k, rfl⟩ := (hb.mem _).1 hu
  obtain ⟨e, e0, e1⟩ := perm_pair i k (fun e => h (by rw [e]))
  refine ⟨b ∘ e, ⟨hb.inj.comp e.injective, fun w => ?_, fun p q hpq => hb.orth _ _ (e.injective.ne hpq)⟩, ?_, ?_⟩
  · rw [hb.mem]
    exact ⟨fun ⟨p, hp⟩ => ⟨e.symm p, by simp [hp]⟩, fun ⟨p, hp⟩ => ⟨e p, hp⟩⟩
  · simp [e0]
  · simp [e1]

/-- **Two bases with a common ray.** -/
theorem Jp_shared (h0 : ∀ v, x v ≠ 0) {B C : Finset V} (hB : (orthGraph x).IsNClique 3 B)
    (hC : (orthGraph x).IsNClique 3 C) {v u w : V} (hvB : v ∈ B) (hvC : v ∈ C) (hu : u ∈ B) (hw : w ∈ C)
    (huv : u ≠ v) (hwv : w ≠ v) : Jp x B C = js (cosTwoSq x u w) := by
  obtain ⟨b, hb, b0, b1⟩ := list_other hB hvB hu huv
  obtain ⟨d, hd, d0, d1⟩ := list_other hC hvC hw hwv
  have hR := trans_orth h0 hb hd
  have r1 := row_sq hR 1 0
  have k1 := col_sq hR 0 1
  have k2 := col_sq hR 0 2
  have r00 : Turns.trans x b d 0 0 ^ 2 = 1 := by rw [Turns.trans, nx_sq, b0, d0, cosSq_self h0]
  have zr : ∀ j, j ≠ 0 → Turns.trans x b d 0 j = 0 := fun j hj => by
    rw [Turns.trans, b0, ← d0]; exact nx_zero (hd.orth 0 j hj.symm)
  have zc : ∀ i, i ≠ 0 → Turns.trans x b d i 0 = 0 := fun i hi => by
    rw [Turns.trans, d0, ← b0]; exact nx_zero (hb.orth i 0 hi)
  have e : Turns.trans x b d 1 1 ^ 2 = cosSq x u w := by rw [Turns.trans, nx_sq, b1, d1]
  rw [Jp_trans hb hd, JJ, quart, js, cosTwoSq, ← e]
  simp only [Fin.sum_univ_three]
  simp only [zero_add] at r1 k1 k2
  rw [zr 1 (by decide)] at k1 ⊢
  rw [zr 2 (by decide)] at k2 ⊢
  rw [zc 1 (by decide)] at r1 ⊢
  rw [zc 2 (by decide)]
  rw [show Turns.trans x b d 0 0 ^ 4 = (Turns.trans x b d 0 0 ^ 2) ^ 2 by ring, r00]
  have q1 : Turns.trans x b d 1 2 ^ 2 = 1 - Turns.trans x b d 1 1 ^ 2 := by linarith
  have q2 : Turns.trans x b d 2 1 ^ 2 = 1 - Turns.trans x b d 1 1 ^ 2 := by linarith
  have q3 : Turns.trans x b d 2 2 ^ 2 = Turns.trans x b d 1 1 ^ 2 := by linarith
  rw [show Turns.trans x b d 1 2 ^ 4 = (Turns.trans x b d 1 2 ^ 2) ^ 2 by ring, show Turns.trans x b d 2 1 ^ 4 = (Turns.trans x b d 2 1 ^ 2) ^ 2 by ring,
    show Turns.trans x b d 2 2 ^ 4 = (Turns.trans x b d 2 2 ^ 2) ^ 2 by ring, q1, q2, q3]
  ring

/-- **Two bases with a right angle between a ray `v` of `B` and a ray `u` of `C`**; `e` is a mate of `v`, `f` a
mate of `u`. -/
theorem Jp_contact (h0 : ∀ v, x v ≠ 0) {B C : Finset V} (hB : (orthGraph x).IsNClique 3 B)
    (hC : (orthGraph x).IsNClique 3 C) {v u e f : V} (hv : v ∈ B) (hu : u ∈ C) (he : e ∈ B) (hf : f ∈ C)
    (hev : e ≠ v) (hfu : f ≠ u) (h : ⟪x v, x u⟫_ℝ = 0) :
    Jp x B C ≤ jc (cosTwoSq x u e) + jc (cosTwoSq x v f) := by
  obtain ⟨b, hb, b0, b1⟩ := list_other hB hv he hev
  obtain ⟨d, hd, d0, d1⟩ := list_other hC hu hf hfu
  have hR := trans_orth h0 hb hd
  have r00 : Turns.trans x b d 0 0 = 0 := by rw [Turns.trans, b0, d0]; exact nx_zero h
  have h1 := quart_formula hR (by rw [r00]; norm_num)
  have T := tt_sq (R := Turns.trans x b d) 0 0
  have r1 := row_sq hR 0 0
  have k1 := col_sq hR 0 0
  have e1 : Turns.trans x b d 0 1 ^ 2 = cosSq x v f := by rw [Turns.trans, nx_sq, b0, d1]
  have e2 : Turns.trans x b d 1 0 ^ 2 = cosSq x u e := by rw [Turns.trans, nx_sq, b1, d0, cosSq_comm]
  rw [rowImb, colImb, div_pow, div_pow, sq_abs, sq_abs] at T
  simp only [zero_add] at T r1 k1
  rw [r00] at T r1 k1 h1
  rw [abs_zero] at h1
  have e3 : Turns.trans x b d 0 2 ^ 2 = 1 - cosSq x v f := by linarith
  have e4 : Turns.trans x b d 2 0 ^ 2 = 1 - cosSq x u e := by linarith
  rw [e1, e2, e3, e4] at T
  have T' : tt (Turns.trans x b d) 0 0 ^ 2 = (cosTwoSq x v f + cosTwoSq x u e) / 2 := by
    unfold cosTwoSq; linarith
  rw [T'] at h1
  rw [Jp_trans hb hd, JJ, jc, jc]
  linarith [sq_nonneg (cosTwoSq x v f - cosTwoSq x u e)]

/-! ### Sums over ordered and over unordered pairs -/

/-- `Jp` as a function of the set of the two bases. -/
noncomputable def JS (x : V → E) (S : Finset (Finset V)) : ℝ := (∑ p ∈ S.offDiag, Jp x p.1 p.2) / 2

theorem offDiag_pair {α : Type*} [DecidableEq α] {a b : α} (h : a ≠ b) (f : α × α → ℝ) :
    ∑ p ∈ ({a, b} : Finset α).offDiag, f p = f (a, b) + f (b, a) := by
  have : ({a, b} : Finset α).offDiag = {(a, b), (b, a)} := by
    ext ⟨p, q⟩
    simp only [Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl | rfl, rfl | rfl, h3⟩ <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [h, h.symm]
  rw [this, Finset.sum_pair]
  simp [h]

theorem JS_pair {B C : Finset V} (h : B ≠ C) : JS x {B, C} = Jp x B C := by
  rw [JS, offDiag_pair h, Jp_comm C B]; ring

/-- A sum over ordered pairs is a sum over the two-element subsets. -/
theorem sum_offDiag {α : Type*} [DecidableEq α] (S : Finset α) (f : α × α → ℝ) :
    ∑ p ∈ S.offDiag, f p = ∑ P ∈ S.powersetCard 2, ∑ p ∈ P.offDiag, f p := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : α × α => ({p.1, p.2} : Finset α)) (t := S.powersetCard 2)]
  · refine Finset.sum_congr rfl fun P hP => Finset.sum_congr ?_ fun _ _ => rfl
    obtain ⟨hPS, hP2⟩ := Finset.mem_powersetCard.1 hP
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hP2
    have ha := hPS (Finset.mem_insert_self a _)
    have hb := hPS (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    ext ⟨p, q⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      have hp : p ∈ ({a, b} : Finset α) := h4 ▸ Finset.mem_insert_self p _
      have hq : q ∈ ({a, b} : Finset α) := h4 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
      exact ⟨by simpa using hp, by simpa using hq, h3⟩
    · rintro ⟨rfl | rfl, rfl | rfl, h3⟩
      · exact absurd rfl h3
      · exact ⟨⟨ha, hb, h3⟩, rfl⟩
      · exact ⟨⟨hb, ha, h3⟩, Finset.pair_comm _ _⟩
      · exact absurd rfl h3
  · rintro ⟨p, q⟩ h
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 h
    rw [Finset.mem_powersetCard]
    exact ⟨by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption,
      Finset.card_pair h3⟩

/-- The energy, for the sets of two bases. -/
theorem energy_pairs (h0 : ∀ v, x v ≠ 0) (hT : Bases x T) :
    0 ≤ 21 / 8 * (T.card : ℝ) + ∑ S ∈ T.powersetCard 2, JS x S := by
  have h := energy h0 hT
  have e : ∑ B ∈ T, ∑ C ∈ T, Jp x B C = ∑ B ∈ T, Jp x B B + ∑ p ∈ T.offDiag, Jp x p.1 p.2 := by
    rw [← Finset.sum_product', ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _),
      Finset.sum_diag]
  rw [e, Finset.sum_congr rfl fun B hB => Jp_self h0 (hT B hB), sum_offDiag, Finset.sum_const, nsmul_eq_mul] at h
  unfold JS
  rw [← Finset.sum_div]
  linarith

end TurnsHarmonic
