import LoopSeries.Statement

/-!
# The expansion of a product of tables over the rays
-/

open Finset

namespace LoopSeries

variable {V ι : Type} [Fintype V] [Fintype ι]

/-- The centred bit `(B_xF - p_x)/p_x`. -/
noncomputable def cbit (p : V → ℝ) (ω : ι → Option V) (x : V) (F : ι) : ℝ := (bit ω x F - p x) / p x

open Classical in
/-- **One site**: the mean of a product of `d` centred bits of different rays of `F` is `(-1)^d (1 - d)`. -/
theorem site_mean (M : Family V ι) (p : V → ℝ) (F : ι) (D : Finset V) (hD : D ⊆ M.rays F) (h0 : ∀ x ∈ D, p x ≠ 0) :
    ∑ o : Option V, law M p F o * ∏ x ∈ D, (((if o = some x then 1 else 0) - p x) / p x) = siteFactor D.card := by
  have hnot : ∀ (o : Option V) (D' : Finset V), D' ⊆ D → (∀ x ∈ D', o ≠ some x) →
      ∏ x ∈ D', (((if o = some x then 1 else 0) - p x) / p x) = (-1) ^ D'.card := by
    intro o D' hs h
    rw [← prod_const]
    refine prod_congr rfl fun x hx => ?_
    rw [if_neg (h x hx), zero_sub, neg_div, div_self (h0 x (hs hx))]
  have hin : ∀ v ∈ D, law M p F (some v) * ∏ x ∈ D, (((if some v = some x then 1 else 0) - p x) / p x) = (-1) ^ D.card * (p v - 1) := by
    intro v hv
    rw [← mul_prod_erase _ _ hv, hnot (some v) (D.erase v) (erase_subset _ _) (fun x hx h => (mem_erase.1 hx).1 (Option.some.inj h).symm)]
    obtain ⟨n, hn⟩ : ∃ n, D.card = n + 1 := ⟨D.card - 1, by have := card_pos.2 ⟨v, hv⟩; omega⟩
    rw [card_erase_of_mem hv, hn]
    have := h0 v hv
    simp only [law, if_pos (hD hv), if_true, Nat.add_sub_cancel, pow_succ]
    field_simp; ring
  have hout : ∀ v ∈ M.rays F \ D, law M p F (some v) * ∏ x ∈ D, (((if some v = some x then 1 else 0) - p x) / p x) = (-1) ^ D.card * p v := by
    intro v hv
    rw [hnot (some v) D subset_rfl (fun x hx h => (mem_sdiff.1 hv).2 (Option.some.inj h ▸ hx))]
    simp only [law, if_pos (mem_sdiff.1 hv).1]; ring
  rw [Fintype.sum_option, hnot none D subset_rfl (fun x _ h => by simp at h)]
  have hs : ∑ v, law M p F (some v) * ∏ x ∈ D, (((if some v = some x then 1 else 0) - p x) / p x)
      = ∑ v ∈ M.rays F, law M p F (some v) * ∏ x ∈ D, (((if some v = some x then 1 else 0) - p x) / p x) := by
    refine (sum_subset (subset_univ _) fun v _ hv => ?_).symm
    simp [law, hv]
  rw [hs, ← sum_sdiff hD, sum_congr rfl hout, sum_congr rfl hin, ← mul_sum, ← mul_sum, sum_sub_distrib]
  simp only [law, siteFactor, ← sum_sdiff hD, sum_const, nsmul_eq_mul, mul_one]
  ring

open Classical in
/-- **The expansion for arbitrary tables** `t x` at the rays, the set `J` of used sites at `x` running over `R x`. -/
theorem expand (M : Family V ι) (p : V → ℝ) (R : V → Finset (Finset ι)) (t : V → Finset ι → ℝ)
    (hR : ∀ x, ∀ J ∈ R x, ∀ F ∈ J, x ∈ M.rays F ∧ p x ≠ 0) :
    mean M p (fun ω => ∏ x, ∑ J ∈ R x, t x J * ∏ F ∈ J, cbit p ω x F)
      = ∑ L ∈ Fintype.piFinset R, (∏ F, siteFactor (siteDegree L F)) * ∏ x, t x (L x) := by
  unfold mean
  simp_rw [prod_univ_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun L hL => ?_
  rw [Fintype.mem_piFinset] at hL
  have h1 : ∀ ω : ι → Option V, (∏ x, t x (L x) * ∏ F ∈ L x, cbit p ω x F)
      = (∏ x, t x (L x)) * ∏ F, ∏ x with F ∈ L x, cbit p ω x F := by
    intro ω
    rw [prod_mul_distrib]
    congr 1
    refine prod_comm' fun x F => by simp
  simp_rw [h1]
  have h2 : ∀ ω : ι → Option V, (∏ F, law M p F (ω F)) * ((∏ x, t x (L x)) * ∏ F, ∏ x with F ∈ L x, cbit p ω x F)
      = (∏ x, t x (L x)) * ∏ F, (law M p F (ω F) * ∏ x with F ∈ L x, (((if ω F = some x then 1 else 0) - p x) / p x)) := by
    intro ω
    rw [prod_mul_distrib]; simp only [cbit, bit]; ring
  simp_rw [h2]
  rw [← mul_sum, mul_comm]
  congr 1
  have h3 := (prod_univ_sum (fun _ : ι => (univ : Finset (Option V)))
    (fun F o => law M p F o * ∏ x with F ∈ L x, (((if o = some x then 1 else 0) - p x) / p x)))
  rw [Fintype.piFinset_univ] at h3
  rw [← h3]
  refine prod_congr rfl fun F _ => ?_
  refine site_mean M p F _ (fun x hx => ?_) (fun x hx => ?_)
  · exact (hR x _ (hL x) F (mem_filter.1 hx).2).1
  · exact (hR x _ (hL x) F (mem_filter.1 hx).2).2

open Classical in
/-- The factor of a ray as a sum over sets of sites. -/
theorem glue_eq (M : Family V ι) (p : V → ℝ) (S : Finset ι) (x : V) (ω : ι → Option V) (h0 : p x ≠ 0) (h1 : p x ≠ 1) :
    glue M p S x ω = ∑ J ∈ (sitesAt M S x).powerset, rayFactor (p x) J.card * ∏ F ∈ J, cbit p ω x F := by
  have h1' : 1 - p x ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  set N := sitesAt M S x
  have e1 : ∑ J ∈ N.powerset, rayFactor (p x) J.card * ∏ F ∈ J, cbit p ω x F
      = p x * ∏ F ∈ N, (1 + cbit p ω x F) + (1 - p x) * ∏ F ∈ N, (1 + -(p x / (1 - p x)) * cbit p ω x F) := by
    rw [prod_one_add, prod_one_add, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun J _ => ?_
    rw [prod_mul_distrib, prod_const, rayFactor]; ring
  have on : ∀ F, ω F = some x → 1 + cbit p ω x F = (p x)⁻¹ ∧ 1 + -(p x / (1 - p x)) * cbit p ω x F = 0 := by
    intro F h; simp only [cbit, bit, if_pos h]; constructor <;> field_simp <;> ring
  have off : ∀ F, ω F ≠ some x → 1 + cbit p ω x F = 0 ∧ 1 + -(p x / (1 - p x)) * cbit p ω x F = (1 - p x)⁻¹ := by
    intro F h; simp only [cbit, bit, if_neg h]; constructor <;> field_simp <;> ring
  rw [e1]
  unfold glue
  rcases N.eq_empty_or_nonempty with he | ⟨G, hG⟩
  · have : sitesAt M S x = ∅ := he
    simp [this, he]
  obtain ⟨n, hn⟩ : ∃ n, N.card = n + 1 := ⟨N.card - 1, by have := card_pos.2 ⟨G, hG⟩; omega⟩
  have hn' : (sitesAt M S x).card = n + 1 := hn
  split_ifs with ha hb
  · have z1 : ∏ F ∈ N, (1 + -(p x / (1 - p x)) * cbit p ω x F) = 0 := prod_eq_zero hG (on G (ha G hG)).2
    have z2 : ∏ F ∈ N, (1 + cbit p ω x F) = (p x)⁻¹ ^ (n + 1) := by
      rw [prod_congr rfl fun F hF => (on F (ha F hF)).1, prod_const, hn]
    rw [z1, z2, hn', pow_succ]
    simp only [Nat.add_sub_cancel]; field_simp; ring
  · have z1 : ∏ F ∈ N, (1 + cbit p ω x F) = 0 := prod_eq_zero hG (off G (hb G hG)).1
    have z2 : ∏ F ∈ N, (1 + -(p x / (1 - p x)) * cbit p ω x F) = (1 - p x)⁻¹ ^ (n + 1) := by
      rw [prod_congr rfl fun F hF => (off F (hb F hF)).2, prod_const, hn]
    rw [z1, z2, hn', pow_succ]
    simp only [Nat.add_sub_cancel]; field_simp; ring
  · push Not at ha hb
    obtain ⟨F, hF, hf⟩ := ha
    obtain ⟨H, hH, hh⟩ := hb
    have z1 : ∏ F ∈ N, (1 + cbit p ω x F) = 0 := prod_eq_zero hF (off F hf).1
    have z2 : ∏ F ∈ N, (1 + -(p x / (1 - p x)) * cbit p ω x F) = 0 := prod_eq_zero hH (on H hh).2
    rw [z1, z2]; ring

end LoopSeries
