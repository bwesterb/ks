import IndependentHoles.Relabel
import SeventyFive.Statement

/-!
# Counting the bridges (062g section 3)
-/

open Finset
namespace IndependentHoles

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {lab : V → Fin 3}
open scoped Classical

/-- `d - r ≥ 4` at `x`: changing the label of `x` may not be enough. -/
def El (G : SimpleGraph V) (x : V) : Prop := (ba G x).card + 4 ≤ G.degree x

/-- The possible bridges whose two middle rays satisfy `d - r ≥ 4`; each is counted twice (`x` and `y` in both orders). -/
noncomputable def brs (G : SimpleGraph V) : Finset ((V × V) × (Sym2 V × Sym2 V)) := univ.filter fun q =>
  G.Adj q.1.1 q.1.2 ∧ El G q.1.1 ∧ El G q.1.2 ∧ (q.2.1 ∈ ba G q.1.1 ∧ q.1.2 ∉ q.2.1) ∧ (q.2.2 ∈ ba G q.1.2 ∧ q.1.1 ∉ q.2.2)

/-- The bases through `x` that do not contain `y`. -/
noncomputable def rho (G : SimpleGraph V) (x y : V) : ℕ := ((ba G x).filter fun t => y ∉ t).card
noncomputable def tau (G : SimpleGraph V) (x y : V) : ℕ := ((ba G x).filter fun t => y ∈ t).card

theorem tau_rho (x y : V) : tau G x y + rho G x y = (ba G x).card := card_filter_add_card_filter_not _

theorem tau_le (N : Nice G lab) (x y : V) : tau G x y ≤ 1 := by
  refine card_le_one.2 fun t ht t' ht' => ?_
  rw [mem_filter] at ht ht'
  exact ba_disj N ht.1 ht'.1 ht.2 ht'.2

theorem sum_tau (x : V) : ∑ y ∈ G.neighborFinset x, tau G x y = 2 * (ba G x).card := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := G.neighborFinset x) (t := ba G x) fun y t => y ∈ t
  refine h.trans ?_
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun t => Sym2.ind (fun p q => ?_) t
  intro ht
  obtain ⟨h1, h2, h3⟩ := mem_ba.1 ht
  rw [← card_pair h1.ne]
  congr 1
  ext w; simp only [bipartiteBelow, mem_filter, SimpleGraph.mem_neighborFinset, Sym2.mem_iff, mem_insert, mem_singleton]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases h with rfl | rfl <;> assumption

theorem two_r_le (N : Nice G lab) (x : V) : 2 * (ba G x).card ≤ G.degree x := by
  rw [← sum_tau, ← SimpleGraph.card_neighborFinset_eq_degree, card_eq_sum_ones]
  exact sum_le_sum fun y _ => tau_le N x y

/-- `2 r (r-1)² + (d - 2r) r²`. -/
theorem sum_rho (N : Nice G lab) (x : V) : ∑ y ∈ G.neighborFinset x, (rho G x y : ℤ) ^ 2 =
    2 * (ba G x).card * ((ba G x).card - 1) ^ 2 + (G.degree x - 2 * (ba G x).card) * (ba G x).card ^ 2 := by
  have h : ∀ y ∈ G.neighborFinset x, (rho G x y : ℤ) ^ 2 = ((ba G x).card : ℤ) ^ 2 - (2 * (ba G x).card - 1) * tau G x y := fun y _ => by
    have h1 := tau_rho (G := G) x y
    have h2 : tau G x y = 0 ∨ tau G x y = 1 := by have := tau_le N x y; omega
    have h3 : (rho G x y : ℤ) = (ba G x).card - tau G x y := by rw [← h1]; push_cast; ring
    rw [h3]
    rcases h2 with k | k <;> rw [k] <;> push_cast <;> ring
  have h4 : ((∑ y ∈ G.neighborFinset x, tau G x y : ℕ) : ℤ) = 2 * (ba G x).card := by rw [sum_tau]; push_cast; ring
  push_cast at h4
  rw [sum_congr rfl h, sum_sub_distrib, ← mul_sum, h4, sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
  ring

/-- **The bound for the number of bridges**, doubled as `brs`. -/
theorem brs_le (N : Nice G lab) : ((brs G).card : ℤ) ≤ ∑ x ∈ univ.filter (El G),
    (2 * (ba G x).card * (((ba G x).card : ℤ) - 1) ^ 2 + (G.degree x - 2 * (ba G x).card) * (ba G x).card ^ 2) := by
  let D : Finset (V × V) := univ.filter fun p => G.Adj p.1 p.2 ∧ El G p.1 ∧ El G p.2
  have h1 : (brs G).card = ∑ p ∈ D, rho G p.1 p.2 * rho G p.2 p.1 := by
    have : brs G = (D.sigma (fun p => ((ba G p.1).filter fun t => p.2 ∉ t) ×ˢ ((ba G p.2).filter fun t => p.1 ∉ t))).image fun q => (q.1, q.2) := by
      ext ⟨p, q⟩
      simp only [brs, D, mem_filter, mem_univ, true_and, mem_image, mem_sigma, mem_product, Prod.mk.injEq, Sigma.exists]
      constructor
      · rintro ⟨a, b, c, d, e⟩; exact ⟨p, q, ⟨⟨a, b, c⟩, d, e⟩, rfl, rfl⟩
      · rintro ⟨p', q', ⟨⟨a, b, c⟩, d, e⟩, rfl, rfl⟩; exact ⟨a, b, c, d, e⟩
    rw [this, card_image_of_injective _ (fun a b h => by obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; simp at h; obtain ⟨rfl, rfl⟩ := h; rfl), card_sigma]
    exact sum_congr rfl fun p _ => card_product _ _
  have sw : ∑ p ∈ D, (rho G p.2 p.1 : ℤ) ^ 2 = ∑ p ∈ D, (rho G p.1 p.2 : ℤ) ^ 2 := by
    refine sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_ <;> simp [D] <;> intro a b h1 h2 h3 <;> exact ⟨h1.symm, h3, h2⟩
  have h2 : ∑ p ∈ D, (rho G p.1 p.2 : ℤ) ^ 2 ≤ ∑ x ∈ univ.filter (El G), ∑ y ∈ G.neighborFinset x, (rho G x y : ℤ) ^ 2 := by
    have : ∑ x ∈ univ.filter (El G), ∑ y ∈ G.neighborFinset x, (rho G x y : ℤ) ^ 2 =
        ∑ p ∈ (univ : Finset (V × V)).filter fun p => El G p.1 ∧ G.Adj p.1 p.2, (rho G p.1 p.2 : ℤ) ^ 2 := by
      rw [sum_filter, sum_filter, ← univ_product_univ, sum_product]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : El G x
      · simp only [h, ite_true, true_and]
        rw [← sum_filter]; congr 1; ext y; simp
      · simp [h]
    rw [this]
    refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => sq_nonneg _
    simp only [D, mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨hp.2.1, hp.1⟩
  have h3 : 2 * ((brs G).card : ℤ) ≤ ∑ p ∈ D, (rho G p.1 p.2 : ℤ) ^ 2 + ∑ p ∈ D, (rho G p.2 p.1 : ℤ) ^ 2 := by
    rw [h1, ← sum_add_distrib]; push_cast; rw [mul_sum]
    exact sum_le_sum fun p _ => by nlinarith [sq_nonneg ((rho G p.1 p.2 : ℤ) - rho G p.2 p.1)]
  rw [sw] at h3
  rw [← sum_congr rfl fun x _ => sum_rho N x]
  linarith

/-- The table of 062g: in each column `b(d) ≤ 3 + 9 (d - 5) + 7 e(d) / 11`. -/
theorem column : ∀ d : ℕ, d ∈ Icc 3 12 → ∀ r : ℕ, r ∈ range 7 → 2 * r ≤ d → r + 4 ≤ d →
    11 * (2 * (r : ℤ) * (r - 1) ^ 2 + (d - 2 * r) * r ^ 2) ≤ 33 + 99 * ((d : ℤ) - 5) + 7 * SeventyFive.wt d := by
  simp only [mem_Icc, mem_range]; intro d hd; obtain ⟨h1, h2⟩ := hd; interval_cases d <;> decide
theorem column0 : ∀ d : ℕ, d ∈ Icc 3 12 → 0 ≤ 33 + 99 * ((d : ℤ) - 5) + 7 * SeventyFive.wt d := by
  simp only [mem_Icc, mem_range]; intro d hd; obtain ⟨h1, h2⟩ := hd; interval_cases d <;> decide

/-- `11 · 2K ≤ Σ (33 + 99 (d - 5) + 7 e(d))`. -/
theorem brs_bound (N : Nice G lab) (h3 : ∀ x, 3 ≤ G.degree x) (h12 : ∀ x, G.degree x ≤ 12) :
    11 * ((brs G).card : ℤ) ≤ ∑ x, (33 + 99 * ((G.degree x : ℤ) - 5) + 7 * SeventyFive.wt (G.degree x)) := by
  refine (mul_le_mul_of_nonneg_left (brs_le N) (by norm_num)).trans ?_
  rw [mul_sum, sum_filter]
  refine sum_le_sum fun x _ => ?_
  have hd : G.degree x ∈ Icc 3 12 := mem_Icc.2 ⟨h3 x, h12 x⟩
  have h2 := two_r_le N x
  have := h12 x
  split_ifs with h
  · exact column _ hd _ (mem_range.2 (by omega)) h2 h
  · exact column0 _ hd

end IndependentHoles
