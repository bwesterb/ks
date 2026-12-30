import SevenStarts.Blocks
import NoFourfold.Numbers

/-!
# The inequality from areas

`charge`: for a list of bases without a colouring that covers all `n` rays, with `w = 3T - n ≤ 6`:
`1 ≤ 0.015567 (2M - 6T) + 0.0119 · 2 f(w) + 0.0234 w`.

It replaces (1) of math-model 034.  There a ray in `k` bases with `q` possible beaters gets the bound
`F(k,q) ≤ A (q + 1.03 (k-1))`, checked for `k ≤ 7`; here one cut at `w = π/6` gives `0.0117 k + 0.0119 q` for
all `k` and `q` (`loss_six`), so no table of `F` and no bound for `k` is needed.
-/

open scoped InnerProductSpace

namespace SevenStarts

open Classical TriangleRules NoFourfold
open TakeOver PatternRule StarBases Real

lemma cos_six : 0.35358 ≤ Real.cos 1.2094 := by
  have h0 : 0.9999999564096819 ≤ Real.cos (12094 / 10000 / 2 ^ 12) := by
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos; norm_num
  have h1 := Polygon.le_dbl (d := 0.9999998256387313) h0 (by norm_num) (by norm_num)
  have h2 := Polygon.le_dbl (d := 0.9999993025549859) h1 (by norm_num) (by norm_num)
  have h3 := Polygon.le_dbl (d := 0.9999972102209163) h2 (by norm_num) (by norm_num)
  have h4 := Polygon.le_dbl (d := 0.9999888408992308) h3 (by norm_num) (by norm_num)
  have h5 := Polygon.le_dbl (d := 0.9999553638459741) h4 (by norm_num) (by norm_num)
  have h6 := Polygon.le_dbl (d := 0.9998214593686687) h5 (by norm_num) (by norm_num)
  have h7 := Polygon.le_dbl (d := 0.9992859012281887) h6 (by norm_num) (by norm_num)
  have h8 := Polygon.le_dbl (d := 0.9971446247868665) h7 (by norm_num) (by norm_num)
  have h9 := Polygon.le_dbl (d := 0.9885948054826814) h8 (by norm_num) (by norm_num)
  have h10 := Polygon.le_dbl (d := 0.9546393788546812) h9 (by norm_num) (by norm_num)
  have h11 := Polygon.le_dbl (d := 0.8226726873201029) h10 (by norm_num) (by norm_num)
  have h12 := Polygon.le_dbl (d := 0.3535807009249594) h11 (by norm_num) (by norm_num)
  norm_num at h12 ⊢; linarith

/-- The two losses at `w = π/6`. -/
theorem loss_six : lossBase (π / 6) ≤ 0.0117 ∧ lossBeater (π / 6) ≤ 0.0119 := by
  have hπ := pi_pos
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have t := f_ge (w := π / 6) (θ := 1.2094) (arccos_ge (by norm_num) (by linarith)
    (q := 0.35358) (by norm_num) (by rw [sin_pi_div_six]; norm_num) cos_six)
  rw [show 2 * (π / 6) / π = 1 / 3 by field_simp; norm_num] at t
  have u : (0.769927:ℝ) ≤ 2 / π * 1.2094 := by rw [div_mul_eq_mul_div, le_div_iff₀ hπ]; linarith
  have c2 : cos (π / 6) ^ 2 / (1 + cos (π / 6) ^ 2) = 3 / 7 := by
    rw [cos_pi_div_six, div_pow, sq_sqrt (by norm_num)]; norm_num
  have cap1 : NoFourfold.cap (π / 6) ≤ 0.345347 := by
    unfold NoFourfold.cap; rw [c2]
    have : (0.654653:ℝ) ≤ √(3 / 7) := by apply le_sqrt_of_sq_le; norm_num
    linarith
  have cap2 : 0.345346 ≤ NoFourfold.cap (π / 6) := by
    unfold NoFourfold.cap; rw [c2]
    have : √(3 / 7) ≤ (0.654654:ℝ) := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  have b : lossBeater (π / 6) ≤ 0.011856 := by
    unfold lossBeater
    rw [show 2 * (π / 6) / π = 1 / 3 by field_simp; norm_num]
    linarith
  exact ⟨by unfold lossBase; linarith, by linarith⟩

section
variable {V : Type} [Fintype V] {x : V → E} {G : SimpleGraph V} {T : Finset (Finset V)}

/-- The number of extra neighbours of `v`. -/
noncomputable def extras (G : SimpleGraph V) (T : Finset (Finset V)) (v : V) : ℕ :=
  (Finset.univ.filter (Extra G T v)).card

/-- Loss of one ray. -/
lemma loss_le (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) {v : V} (hv : Covered T v) :
    dir.real (Event G T x v) ≤ 0.015567 * extras G T v +
      0.0119 * (if Shared T v then ∑ u ∈ Finset.univ.filter (Shared T), if G.Adj v u then 1 else 0
        else 0 : ℕ) + 0.0234 * (((through T v).card - 1 : ℕ) : ℝ) := by
  have b := bounds x G T hx hT v hv
  by_cases hs : Shared T v
  · rw [ite_eq_left hs]
    have b1 := b.2.1 (π / 6) (by positivity) (by linarith [pi_pos])
    have k2 : 2 ≤ (through T v).card := by
      obtain ⟨s, hs, t, ht, hst, vs, vt⟩ := hs
      exact Finset.one_lt_card.2 ⟨s, mem_through.2 ⟨hs, vs⟩, t, mem_through.2 ⟨ht, vt⟩, hst⟩
    have m : beaters G T v ≤ extras G T v +
        ∑ u ∈ Finset.univ.filter (Shared T), if G.Adj v u then 1 else 0 := by
      rw [← Finset.card_filter]
      refine le_trans (Finset.card_le_card fun u hu => ?_) (Finset.card_union_le _ _)
      obtain ⟨-, h1, -, h3⟩ := Finset.mem_filter.1 hu
      rcases h3 with h3 | h3
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h3⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h3.2⟩, h1⟩)
    generalize (∑ u ∈ Finset.univ.filter (Shared T), if G.Adj v u then 1 else 0) = z at *
    generalize (through T v).card = k at *
    generalize beaters G T v = q at *
    generalize extras G T v = e at *
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have m' : (q : ℝ) ≤ e + z := by exact_mod_cast m
    have a1 := mul_le_mul_of_nonneg_left loss_six.1 (Nat.cast_nonneg (α := ℝ) (j + 2))
    have a2 := mul_le_mul_of_nonneg_left loss_six.2 (Nat.cast_nonneg (α := ℝ) q)
    have e0 : (0:ℝ) ≤ e := Nat.cast_nonneg _
    have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
    rw [show j + 2 - 1 = j + 1 by omega]
    push_cast at *
    linarith
  · have m : beaters G T v ≤ extras G T v := Finset.card_le_card fun u hu => by
      obtain ⟨-, h1, -, h3⟩ := Finset.mem_filter.1 hu
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h3.resolve_right fun h => hs h.1⟩
    have m' : (beaters G T v : ℝ) ≤ extras G T v := by exact_mod_cast m
    have p := (private_bound (beaters G T v)).1
    have h1 := b.2.2 hs
    have : (0:ℝ) ≤ (((through T v).card - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [ite_eq_right hs]
    push_cast
    linarith

/-- The extra pairs and the pairs in bases. -/
lemma sum_extras (hN : NoSquare G) (hT : ∀ t ∈ T, G.IsNClique 3 t) :
    ∑ v, extras G T v + 6 * T.card ≤ pairs G Finset.univ Finset.univ := by
  have h1 : ∑ v, extras G T v =
      ((Finset.univ ×ˢ Finset.univ : Finset (V × V)).filter fun q => Extra G T q.1 q.2).card := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun v _ => by unfold extras; rw [Finset.card_filter]
  have h2 : (T.biUnion fun t => t.offDiag).card = 6 * T.card := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl fun t ht => by rw [Finset.offDiag_card, (hT t ht).card_eq],
        Finset.sum_const, smul_eq_mul]
      omega
    · intro s hs t ht hst
      refine Finset.disjoint_left.2 fun q hq hq' => hst ?_
      obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hq
      obtain ⟨h1', h2', -⟩ := Finset.mem_offDiag.1 hq'
      exact two_common hN hT hs ht h3 h1 h2 h1' h2'
  rw [h1, ← h2, pairs_card, ← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun q hq => ?_
    refine Finset.mem_filter.2 ⟨by simp, ?_⟩
    rcases Finset.mem_union.1 hq with hq | hq
    · exact (Finset.mem_filter.1 hq).2.1
    · obtain ⟨t, ht, hq⟩ := Finset.mem_biUnion.1 hq
      obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hq
      exact (hT t ht).isClique h1 h2 h3
  · refine Finset.disjoint_left.2 fun q hq hq' => ?_
    obtain ⟨t, ht, hq'⟩ := Finset.mem_biUnion.1 hq'
    obtain ⟨h1, h2, -⟩ := Finset.mem_offDiag.1 hq'
    exact (Finset.mem_filter.1 hq).2.2 t ht h1 h2

lemma sum_through (hT : ∀ t ∈ T, G.IsNClique 3 t) : ∑ v, (through T v).card = 3 * T.card := by
  unfold through
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun t ht => by
    rw [← Finset.card_filter, Finset.filter_univ_mem, (hT t ht).card_eq], Finset.sum_const, smul_eq_mul,
    mul_comm]

lemma tbl_mono {a b : ℕ} (h : a ≤ b) (hb : b ≤ 6) : tbl a ≤ tbl b := by
  interval_cases b <;> interval_cases a <;> simp [tbl]

/-- **The inequality from areas.**  `w = 3T - n` is the number of times a ray lies in one more base. -/
theorem charge (hx : TakeOver.Position G x) (hN : NoSquare G) (hT : ∀ t ∈ T, G.IsNClique 3 t)
    (hG : GraphUncolourable G T) (hcov : ∀ v, Covered T v) {w e : ℕ}
    (hw : 3 * T.card = Fintype.card V + w) (hw6 : w ≤ 6)
    (he : pairs G Finset.univ Finset.univ ≤ e + 6 * T.card) :
    (1:ℝ) ≤ 0.015567 * e + 0.0238 * tbl w + 0.0234 * w := by
  have h1 := shares_ge_one dir dir_ac hx (T := T) (fun t ht =>
    ⟨Finset.card_pos.1 (by rw [(hT t ht).card_eq]; norm_num), fun v hv w hw hvw =>
      (hT t ht).isClique hv hw hvw⟩) hG
  rw [Finset.filter_true_of_mem fun v _ => hcov v] at h1
  have h2 := h1.trans (Finset.sum_le_sum fun v _ => loss_le hx hT (hcov v))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum] at h2
  have k1 : ∀ v, 1 ≤ (through T v).card := fun v => by
    obtain ⟨t, ht, hv⟩ := hcov v
    exact Finset.card_pos.2 ⟨t, mem_through.2 ⟨ht, hv⟩⟩
  have s1 : ∑ v, ((through T v).card - 1) = w := by
    have a := sum_through hT
    have b : ∑ v : V, (through T v).card = ∑ v : V, ((through T v).card - 1) + ∑ _v : V, 1 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by have := k1 v; omega
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at b
    omega
  have s2 : (Finset.univ.filter (Shared T)).card ≤ w := by
    rw [← s1, Finset.card_filter]
    refine Finset.sum_le_sum fun v _ => ?_
    split_ifs with h
    · obtain ⟨s, hs, t, ht, hst, vs, vt⟩ := h
      have : 1 < (through T v).card :=
        Finset.one_lt_card.2 ⟨s, mem_through.2 ⟨hs, vs⟩, t, mem_through.2 ⟨ht, vt⟩, hst⟩
      omega
    · exact Nat.zero_le _
  have s3 : ∑ v, (if Shared T v then ∑ u ∈ Finset.univ.filter (Shared T), if G.Adj v u then 1 else 0
      else 0) ≤ 2 * tbl w := by
    rw [← Finset.sum_filter]
    exact (pairs_le hN (s2.trans hw6)).trans (Nat.mul_le_mul_left 2 (tbl_mono s2 hw6))
  have s4 : ∑ v, extras G T v ≤ e := by have := sum_extras hN hT; omega
  rw [s1] at h2
  have s3' : ((∑ v, (if Shared T v then ∑ u ∈ Finset.univ.filter (Shared T), if G.Adj v u then 1
      else 0 else 0) : ℕ) : ℝ) ≤ 2 * tbl w := by exact_mod_cast s3
  have s4' : ((∑ v, extras G T v : ℕ) : ℝ) ≤ e := by exact_mod_cast s4
  linarith

/-- The number of ordered pairs is even. -/
lemma pairs_even : ∃ m, pairs G Finset.univ Finset.univ = 2 * m := by
  refine ⟨G.edgeFinset.card, ?_⟩
  rw [← G.sum_degrees_eq_twice_card_edges]
  unfold pairs
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.card_filter, ← G.card_neighborFinset_eq_degree]
  congr 1; ext u; simp

/-- **The contradiction**: `s` starts with at most three vertices more than `3 + 3s` do not end at a system
without a colouring, if `n ≤ 32`; nor for `n = 33, 34` if `s = 10`. -/
theorem no_budget (hx : TakeOver.Position G x) (hN : NoSquare G)
    (hG : GraphUncolourable G (G.cliqueFinset 3)) (hcov : ∀ v, Covered (G.cliqueFinset 3) v) {s : ℕ}
    (hb : Budget G s Finset.univ) (h6 : Fintype.card V ≤ 3 * s + 6)
    (hn : Fintype.card V ≤ 32 ∨ s = 10 ∧ Fintype.card V ≤ 34) : False := by
  obtain ⟨b1, b2⟩ := hb
  rw [Finset.card_univ] at b1 b2
  obtain ⟨b3, b4⟩ := b2 h6
  have hi : inside G Finset.univ = G.cliqueFinset 3 := by
    unfold inside; exact Finset.filter_true_of_mem fun t _ => Finset.subset_univ t
  rw [hi] at b3
  have hT : ∀ t ∈ G.cliqueFinset 3, G.IsNClique 3 t := fun t ht => SimpleGraph.mem_cliqueFinset_iff.1 ht
  have k : Fintype.card V ≤ 3 * (G.cliqueFinset 3).card := by
    rw [← sum_through hT, ← Finset.card_univ, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨t, ht, hv⟩ := hcov v
    exact Finset.card_pos.2 ⟨t, mem_through.2 ⟨ht, hv⟩⟩
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le k
  obtain ⟨m, hm⟩ := pairs_even (G := G)
  have c := charge hx hN hT hG hcov (w := w) (e := 2 * m - 6 * (G.cliqueFinset 3).card) hw
    (by omega) (by omega)
  set e := 2 * m - 6 * (G.cliqueFinset 3).card with he
  rw [hm] at b4
  generalize (G.cliqueFinset 3).card = T at *
  generalize Fintype.card V = n at *
  have w6 : w ≤ 6 := by omega
  have big : ∀ b : ℕ, e ≤ b → (e:ℝ) ≤ b := fun b h => by exact_mod_cast h
  interval_cases w <;> simp only [tbl] at c <;> push_cast at c
  · have := big 60 (by omega); push_cast at this; linarith
  · have := big 58 (by omega); push_cast at this; linarith
  · have := big 58 (by omega); push_cast at this; linarith
  · have := big 54 (by omega); push_cast at this; linarith
  · have := big 52 (by omega); push_cast at this; linarith
  · have := big 46 (by omega); push_cast at this; linarith
  · have := big 44 (by omega); push_cast at this; linarith

end

end SevenStarts
