import IslandAreas.Cert12
import IslandAreas.Cert13
import IslandAreas.Cert14
import IslandAreas.Cert15
import IslandAreas.Cert16
import IslandAreas.Cert17

/-!
# Areas and islands for 12 to 17 bases (math-model 039b): the main theorems

All definitions and statements are in `Statement.lean`.
-/

open MeasureTheory Set
open Classical TriangleRules OneMistake Islands EveryDirection

namespace IslandAreas

open StarBases (sh c45 g)
open OverlapIslands

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-! ### `b` -/

theorem loadFacts : LoadFacts := by
  intro V T h3
  refine ⟨sum_mult_sq h3, ?_, fun W hW => ?_⟩
  · unfold load
    have : (0:ℤ) ≤ ∑ v ∈ rays T, ((mult T v - 1).choose 2 : ℤ) := Finset.sum_nonneg fun v _ => Int.natCast_nonneg _
    linarith
  · unfold load
    have := Finset.sum_le_sum_of_subset_of_nonneg hW (f := fun v => ((mult T v - 1).choose 2 : ℤ)) fun v _ _ => Int.natCast_nonneg _
    linarith

theorem loadMax : LoadMax := by
  intro V T h3
  have h := sum_mult_sq h3
  have s1 : ∑ v ∈ rays T, (mult T v : ℤ) = 3 * T.card := by exact_mod_cast sum_mult h3
  have : ∑ v ∈ rays T, (mult T v : ℤ) ≤ ∑ v ∈ rays T, (mult T v : ℤ) ^ 2 := Finset.sum_le_sum fun v _ => by
    have : (0:ℤ) ≤ mult T v := Int.natCast_nonneg _
    rcases this.eq_or_lt with e | e
    · rw [← e]; norm_num
    · nlinarith
  linarith

/-! ### The table -/

lemma row_of {d : Data} (hd : d.ok = true) {n : ℕ} {pl : Fin 9 → ℚ × ℕ × List Plan}
    (hp : ∀ i : Fin 9, d.good n (9 * n - 2 * (30 - (i.val : ℚ))) (pl i).1 (pl i).2.1 (pl i).2.2 = true) :
    AreaRow n fun i => ((pl i).1 : ℝ) := by
  intro V x T h hT i hb
  refine area_of hd h hT ?_ (hp i)
  rw [same_eq h, hT]
  have : (load T : ℝ) ≤ 30 - (i.val : ℝ) := by exact_mod_cast hb
  push_cast; linarith

lemma AreaRow.mono {n : ℕ} {p q : Fin 9 → ℝ} (h : AreaRow n q) (hpq : ∀ i, p i ≤ q i) : AreaRow n p :=
  fun x T hU hT i hb => (hpq i).trans_lt (h x T hU hT i hb)

theorem sharper : Sharper := by
  refine ⟨AreaRow.mono (show AreaRow 12 _ from row_of data12_ok (n := 12) plans12_ok) ?_, AreaRow.mono (show AreaRow 13 _ from row_of data13_ok (n := 13) plans13_ok) ?_,
    AreaRow.mono (show AreaRow 14 _ from row_of data14_ok (n := 14) plans14_ok) ?_, AreaRow.mono (show AreaRow 15 _ from row_of data15_ok (n := 15) plans15_ok) ?_,
    AreaRow.mono (show AreaRow 16 _ from row_of data16_ok (n := 16) plans16_ok) ?_, AreaRow.mono (show AreaRow 17 _ from row_of data17_ok (n := 17) plans17_ok) ?_⟩ <;>
  · intro i
    fin_cases i <;> simp [plans12, plans13, plans14, plans15, plans16, plans17] <;> norm_num

/-- **The table of the text.** -/
theorem table : Table := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sharper
  refine ⟨h1.mono ?_, h2.mono ?_, h3.mono ?_, h4.mono ?_, h5.mono ?_, h6.mono ?_⟩ <;>
  · intro i
    fin_cases i <;> simp <;> norm_num

/-! ### Islands -/

/-- The islands cover the directions with one failure; each has at most the share `F(1)`. -/
lemma cover (h : NoCap x T) : sh (single x T) ≤ (islands x T).ncard * F 1 := by
  have fin := isl_finite h
  have cov : single x T ⊆ ⋃ I ∈ fin.toFinset, I := fun q hq =>
    mem_iUnion₂.2 ⟨island x T q, fin.mem_toFinset.2 ⟨q, hq, rfl⟩, mem_island hq⟩
  refine ((StarBases.sh_mono cov).trans (StarBases.sh_biUnion_le _ _)).trans ?_
  rw [ncard_eq_toFinset_card _ fin, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun I hI => isl_area h (fin.mem_toFinset.1 hI)

lemma count_of (h : NoCap x T) {N : ℕ} {P : ℝ} (a : P < sh (single x T)) (hN : N * 0.02052948 ≤ P) :
    N + 1 ≤ (islands x T).ncard := by
  by_contra hn
  have h1 : ((islands x T).ncard : ℝ) ≤ N := by exact_mod_cast (show (islands x T).ncard ≤ N by omega)
  have := mul_le_mul h1 F_one_lt'.le (F_nonneg 1) N.cast_nonneg
  linarith [cover h]

lemma AreaRow.islands {n : ℕ} {p : Fin 9 → ℝ} (h : AreaRow n p) {N : Fin 9 → ℕ}
    (hN : ∀ i, ((N i : ℝ) - 1) * 0.02052948 ≤ p i ∧ 1 ≤ N i) : IslandRow n N := by
  intro V x T hU hT i hb
  refine ⟨isl_finite hU, ?_⟩
  obtain ⟨h1, h2⟩ := hN i
  have := count_of hU (N := N i - 1) (h x T hU hT i hb) (by rw [Nat.cast_sub h2]; exact_mod_cast h1)
  omega

theorem islandTable : IslandTable := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sharper
  refine ⟨h1.islands ?_, h2.islands ?_, h3.islands ?_, h4.islands ?_, h5.islands ?_, h6.islands ?_⟩ <;>
  · intro i
    fin_cases i <;> simp <;> norm_num

lemma load_le_card (h : NoCap x T) : load T ≤ (rays T).card := (loadFacts T fun t ht => (h.triples t ht).card_eq).2.1

theorem thirtyRays : ThirtyRays := by
  intro V x T hU hn
  have h := noCap_of_uncolourable hU
  have hb : load T ≤ 30 - ((0 : Fin 9).val : ℤ) := by
    have := load_le_card h; simp only [Fin.val_zero, Nat.cast_zero, sub_zero]; omega
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sharper
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := islandTable
  exact ⟨fun hT => ⟨h1 x T h hT 0 hb, (i1 x T h hT 0 hb).2⟩, fun hT => ⟨h2 x T h hT 0 hb, (i2 x T h hT 0 hb).2⟩,
    fun hT => ⟨h3 x T h hT 0 hb, (i3 x T h hT 0 hb).2⟩, fun hT => ⟨h4 x T h hT 0 hb, (i4 x T h hT 0 hb).2⟩,
    fun hT => ⟨h5 x T h hT 0 hb, (i5 x T h hT 0 hb).2⟩, fun hT => ⟨h6 x T h hT 0 hb, (i6 x T h hT 0 hb).2⟩⟩

theorem thirtyKS : ThirtyKS := by
  intro V _ x h hn
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := thirtyRays x (bases x) (uncolourable_of_ks h) ((Finset.card_le_univ _).trans hn)
  exact ⟨fun k => (h1 k).2, fun k => (h2 k).2, fun k => (h3 k).2, fun k => (h4 k).2, fun k => (h5 k).2, fun k => (h6 k).2⟩

theorem textExamples : TextExamples := by
  intro V x T h
  obtain ⟨-, l1, l2⟩ := loadFacts T fun t ht => (h.triples t ht).card_eq
  have c4 : ∀ v, 4 ≤ mult T v → (3:ℤ) ≤ ((mult T v - 1).choose 2 : ℤ) := fun v hv => by
    exact_mod_cast (Nat.choose_le_choose 2 (show 3 ≤ mult T v - 1 by omega) : Nat.choose 3 2 ≤ _)
  have c3 : ∀ v, 3 ≤ mult T v → (1:ℤ) ≤ ((mult T v - 1).choose 2 : ℤ) := fun v hv => by
    exact_mod_cast (Nat.choose_le_choose 2 (show 2 ≤ mult T v - 1 by omega) : Nat.choose 2 2 ≤ _)
  obtain ⟨-, -, i3, i4, -⟩ := islandTable
  constructor
  · rintro hT hn ⟨v, hv, h4⟩
    have := l2 {v} (by simpa using hv)
    rw [Finset.sum_singleton] at this
    exact (i4 x T h hT 3 (by have := c4 v h4; simp; omega)).2
  · rintro hT hn ⟨v, hv, h4, W, hW, cW, hvW, h3⟩
    have := l2 (insert v W) (Finset.insert_subset hv hW)
    rw [Finset.sum_insert hvW] at this
    have s := Finset.sum_le_sum fun w hw => c3 w (h3 w hw)
    rw [Finset.sum_const, cW] at s
    exact (i3 x T h hT 7 (by have := c4 v h4; simp at s ⊢; omega)).2

theorem apart : Apart := by
  intro V x T hU hb
  have h := noCap_of_uncolourable hU
  have hb' : load T ≤ 30 - ((0 : Fin 9).val : ℤ) := by simpa using hb
  obtain ⟨-, -, -, h4, h5, -⟩ := sharper
  exact ⟨fun hT => (counts hU (N := 11) (h4 x T h hT 0 hb') (by simp; norm_num)).2 (by simp; norm_num),
    fun hT => (counts hU (N := 6) (h5 x T h hT 0 hb') (by simp; norm_num)).2 (by simp; norm_num)⟩

/-! ### More rays -/

lemma line_of {d : Data} (hd : d.ok = true) (h : NoCap x T) {n e : ℕ} (hT : T.card = n) {y0 y1 : ℚ} {m0 : ℕ} {ts : List ℚ}
    (h0 : d.good n (9 * n - 2 * 30) y0 m0 (plain ts) = true ∧ d.good n (9 * n - 2 * e) y1 m0 (plain ts) = true)
    {b : ℤ} (hb : load T ≤ b) (b0 : 30 ≤ b) (b1 : b ≤ e) (he : 30 < e) :
    (y0 : ℝ) - (y0 - y1) / (e - 30) * (b - 30) < sh (single x T) := by
  have he' : (0:ℚ) < (e:ℚ) - 30 := by have : (30:ℚ) < e := by exact_mod_cast he
                                      linarith
  have b0' : (30:ℚ) ≤ b := by exact_mod_cast b0
  have b1' : (b:ℚ) ≤ e := by exact_mod_cast b1
  have k : 1 - ((b:ℚ) - 30) / (e - 30) = (e - b) / (e - 30) := by field_simp; ring
  have := chord_of hd h hT (l := 1 - ((b:ℚ) - 30) / (e - 30)) (D0 := 9 * n - 2 * 30) (D1 := 9 * n - 2 * e)
    (by rw [k]; exact div_nonneg (by linarith) he'.le) (by linarith [div_nonneg (sub_nonneg.2 b0') he'.le]) (by
      have e1 : (1 - ((b:ℚ) - 30) / (e - 30)) * (9 * n - 2 * 30) + (1 - (1 - ((b:ℚ) - 30) / (e - 30))) * (9 * n - 2 * e) = 9 * n - 2 * b := by
        field_simp; ring
      rw [e1, same_eq h, hT]
      have : (load T : ℝ) ≤ b := by exact_mod_cast hb
      push_cast; linarith) h0.1 h0.2
  refine lt_of_eq_of_lt ?_ this
  push_cast; ring

theorem moreRays : MoreRays := by
  intro V x T h b hb b0
  have r : (30:ℝ) ≤ b := by exact_mod_cast b0
  refine ⟨fun hT b1 => ?_, fun hT b1 => ?_, fun hT b1 => ?_, fun hT b1 => ?_, fun hT b1 => ?_, fun hT b1 => ?_⟩
  · have := line_of data12_ok h hT (e := 36) chord12_ok hb b0 (by exact_mod_cast b1) (by norm_num)
    norm_num at this ⊢; linarith
  · have := line_of data13_ok h hT (e := 39) chord13_ok hb b0 (by exact_mod_cast b1) (by norm_num)
    norm_num at this ⊢; linarith
  · have := line_of data14_ok h hT (e := 42) chord14_ok hb b0 (by exact_mod_cast b1) (by norm_num)
    norm_num at this ⊢; linarith
  · have := line_of data15_ok h hT (e := 45) chord15_ok hb b0 (by exact_mod_cast b1) (by norm_num)
    norm_num at this ⊢; linarith
  · have := line_of data16_ok h hT (e := 48) chord16_ok hb b0 (by exact_mod_cast b1) (by norm_num)
    norm_num at this ⊢; linarith
  · have := line_of data17_ok h hT (e := 39) chord17_ok hb b0 (by exact_mod_cast b1) (by norm_num)
    norm_num at this ⊢; linarith

/-! ### At most `k` failures -/

lemma measurable_atMost (h : NoCap x T) (k : ℕ) : MeasurableSet (atMost x T k) := by
  have : atMost x T k = ⋃ j ∈ Finset.range (k + 1), {p | num x T p = j} := by
    ext p; simp [atMost, num]
  rw [this]; exact Finset.measurableSet_biUnion _ fun j _ => measurable_num h j

theorem firstMoment : FirstMoment := by
  intro V x T h k hk
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have key := avg ((Finset.univ : Finset Unit).disjSum (inc T)) (Sum.elim (fun _ => (k:ℝ)) fun _ => -1)
    (Sum.elim (fun _ => atMost x T k) fun i => StarBases.cap (x i.2)) (by
      intro i _; rcases i with _ | i
      exacts [measurable_atMost h k, StarBases.measurableSet_cap _]) (k + 1 - T.card) (by
      intro p _
      simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton, neg_mul, one_mul,
        Finset.sum_neg_distrib]
      have h1 := num_add h p
      have a : (1:ℝ) ≤ num x T p := by exact_mod_cast num_pos h p
      by_cases c : num x T p ≤ k
      · rw [indicator_of_mem (show p ∈ atMost x T k from c)]; simp only [Pi.one_apply]; linarith
      · rw [indicator_of_notMem (show p ∉ atMost x T k from c)]
        have c' : (k:ℝ) + 1 ≤ num x T p := by exact_mod_cast (not_le.1 c)
        linarith)
  simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
    fun i : Pr V => StarBases.sh_cap (h.ne_zero i.2), Finset.sum_const, inc_card h, nsmul_eq_mul, Finset.card_singleton, Nat.cast_one, one_mul] at key
  have e : g = 1 - 3 * (1 - c45) := by unfold StarBases.g; ring
  rw [show 1 - (T.card * g - 1) / (k:ℝ) = (k + 1 - T.card * g) / k by field_simp; ring, div_le_iff₀ k0, e]
  push_cast at key; linarith

theorem secondMoment : SecondMoment := by
  intro V x T h k
  have l := level_of data12_ok h k
  rw [same_eq h] at l
  have e : g = 1 - 3 * (1 - c45) := by unfold StarBases.g; ring
  have g0 : (0.014157 : ℝ) ≤ data12.gain := by
    have : (14157 / 1000000 : ℚ) ≤ data12.gain := by decide +kernel
    have : ((14157 / 1000000 : ℚ) : ℝ) ≤ data12.gain := by exact_mod_cast this
    norm_num at this ⊢; linarith
  have S0 : (0:ℝ) ≤ 9 * T.card - 2 * load T := by rw [← same_eq h]; exact Nat.cast_nonneg _
  have g1 := mul_le_mul_of_nonneg_left g0 S0
  have u : (0.770499 : ℝ) ≤ 9 * (data12.c.U / 10 ^ 11) + 3 * (data12.c.V / 10 ^ 11) := by
    simp only [data12]; norm_num
  have u1 := mul_le_mul_of_nonneg_left u (sq_nonneg (T.card : ℝ))
  change _ ≤ k * ((T.card:ℝ) - 1) * sh {p | num x T p ≤ k}
  rw [e]
  linarith

theorem twoFailures : TwoFailures := by
  intro V x T h hT hb
  obtain ⟨c1, c2⟩ := c45_bounds
  rcases Nat.lt_or_ge T.card 25 with h1 | h1
  · have f := firstMoment x T h 2 (by norm_num)
    have : (T.card : ℝ) ≤ 24 := by exact_mod_cast (show T.card ≤ 24 by omega)
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ g by unfold StarBases.g; linarith)
    unfold StarBases.g at this f; push_cast at f; linarith
  · have s := secondMoment x T h 2
    have e : T.card = 25 := by omega
    have : (load T : ℝ) ≤ 30 := by exact_mod_cast hb
    rw [e] at s; unfold StarBases.g at s; norm_num at s
    linarith

theorem firstMomentNegative : FirstMomentNegative := by
  unfold FirstMomentNegative StarBases.g; linarith [c45_bounds.1]

end IslandAreas
