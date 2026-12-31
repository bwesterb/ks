import TwentySevenExtra.TreeCheck
import TwentySevenExtra.Second
import TwentyFiveExtra.Main

/-!
# The tree does not occur at 26 extra pairs (section 2)
-/

open scoped InnerProductSpace

namespace TwentySevenExtra

open Classical TriangleRules SinksCandidates BlockedCandidates
open NoFourfold (Covered Shared through)
open FlatBudget
open ReflectedRepairs (ex cm priv OfType pOne surplus RayCritical mem_priv)
open ElevenThrough28 (deg dec gr lv6 lv7)
open TenAway (Listed)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E} {B : ℕ → Finset V} {ct : ℕ → V}

/-- A numbering at 26 extra pairs. -/
lemma lab_of (S : Listed x G T) (e : numExtra G T = 26) : ∃ i < 27, ∃ B ct, Lab T (dec 6 (gr lv6 i)) B ct := by
  obtain ⟨hx, hT, hF, unc, hcr, h12, h30⟩ := S
  obtain ⟨n1, n2⟩ := cover_count hT hF
  obtain ⟨B0, h0, hl⟩ := no_loose hx hT hF unc hcr h12 (Or.inr ⟨h30, e⟩)
  obtain ⟨i, hi, B, ct, L⟩ := exists_lab hx hT hF h12 h0 hl ElevenThrough28.comp6 ElevenThrough28.codes6 (by omega)
  exact ⟨i, hi, B, ct, L⟩

omit [Fintype V] in
lemma three_eq {A : Finset V} (hA : A.card = 3) {u v w : V} (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) : A = {u, v, w} :=
  (Finset.eq_of_subset_of_card_le (fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption) (by rw [hA, Finset.card_eq_three.2 ⟨u, v, w, uv, uw, vw, rfl⟩])).symm

/-- The two full bases of the tree. -/
lemma hub_of (S : Listed x G T) (L : Lab T eT B ct) : Hub T (ct 109) (ct 87) (ct 98) (ct 64) (ct 75) := by
  obtain ⟨hx, hT, hF, -, -, -, -⟩ := S
  have hL := linear_of_embedding hx hT
  have ne : ∀ c ∈ eT, ∀ d ∈ eT, c ≠ d → ct c ≠ ct d := fun c hc d hd n h => n (L.ct_inj hF hc hd h)
  have mm : ∀ c ∈ eT, ∀ i < 12, (c / 11 = i ∨ c % 11 = i) → ct c ∈ B i := fun c hc i hi h => (L.ct_at hF hc hi).2 h
  have b10 := three_eq (hT _ (L.mem 10 (by norm_num))).card_eq (mm 109 (by decide) 10 (by norm_num) (by decide)) (mm 87 (by decide) 10 (by norm_num) (by decide))
    (mm 98 (by decide) 10 (by norm_num) (by decide)) (ne _ (by decide) _ (by decide) (by decide)) (ne _ (by decide) _ (by decide) (by decide)) (ne _ (by decide) _ (by decide) (by decide))
  have b9 := three_eq (hT _ (L.mem 9 (by norm_num))).card_eq (mm 109 (by decide) 9 (by norm_num) (by decide)) (mm 64 (by decide) 9 (by norm_num) (by decide))
    (mm 75 (by decide) 9 (by norm_num) (by decide)) (ne _ (by decide) _ (by decide) (by decide)) (ne _ (by decide) _ (by decide) (by decide)) (ne _ (by decide) _ (by decide) (by decide))
  have leaf : ∀ c ∈ eT, ∀ i < 12, ∀ j < 12, i ≠ j → (c / 11 = i ∨ c % 11 = i) → (∀ d ∈ eT, (d / 11 = i ∨ d % 11 = i) → d = c) → Leaf T (B j) (ct c) := fun c hc i hi j hj ij h o =>
    ⟨B i, L.mem i hi, fun e => ij (L.inj i hi j hj e), mm c hc i hi h, fun u hu uy su => by
      obtain ⟨d, hd, rfl⟩ := L.exists_code hL su
      exact uy (by rw [o d hd ((L.ct_at hF hd hi).1 hu)])⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  any_goals exact ne _ (by decide) _ (by decide) (by decide)
  any_goals exact L.shared_ct (by decide)
  · rw [← b10]; exact L.mem 10 (by norm_num)
  · rw [← b9]; exact L.mem 9 (by norm_num)
  · rw [← b10, ← b9]; exact fun h => absurd (L.inj 10 (by norm_num) 9 (by norm_num) h) (by norm_num)
  · rw [← b10]; exact leaf 87 (by decide) 7 (by norm_num) 10 (by norm_num) (by norm_num) (by decide) (by decide)
  · rw [← b9]; exact leaf 64 (by decide) 5 (by norm_num) 9 (by norm_num) (by norm_num) (by decide) (by decide)
  · rw [← b9]; exact leaf 75 (by decide) 6 (by norm_num) 9 (by norm_num) (by norm_num) (by decide) (by decide)

/-- **Section 2.** -/
theorem tree_out (hJ : ThreeWinners jText) (S : Listed x G T) (hE : numExtra G T = 26) : codes T ≠ [0, 1, 0, 3, 1, 1] := by
  intro hc
  obtain ⟨i, hi, B, ct, L⟩ := lab_of S hE
  have hub := fun L => hub_of (B := B) (ct := ct) S L
  obtain ⟨hx, hT, hF, unc, hcr, h12, h30⟩ := S
  have hL := linear_of_embedding hx hT
  obtain rfl := tree_index i hi (by rw [← L.codes_eq hL hF]; exact hc)
  rw [eT_eq] at L
  have hub := hub L
  have hS := SavingsProof.savings_table
  have hB := TwentyFiveExtra.paired_marks
  have rows := L.excluded_fullS hS hB hJ j_text hx hT hF unc hcr tree_rows h30 hE
  simp only [skT, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at rows
  obtain ⟨⟨H0, M4⟩, M8⟩ := rows
  obtain ⟨a, b, hab⟩ := types hF
  have hpos : ∀ v ∈ priv T, 1 ≤ ex G T v := fun v hv => ReflectedRepairs.private_pos unc hcr (mem_priv.1 hv)
  have hc : ∀ v, Shared T v → a v + b v ≤ 1 → 1 ≤ ex G T v := fun v hv h1 => active_le hT unc hcr (hab v hv).1 (hab v hv).2 h1
  -- the numbers
  obtain ⟨n1, n2⟩ := cover_count hT hF
  have hw : numShared T = 6 := by omega
  have sE : ∑ v ∈ priv T, ex G T v + ∑ v with Shared T v, ex G T v = 52 := by
    have := ReflectedRepairs.sum_ex (G := G) (T := T); rw [hE] at this; exact_mod_cast this
  have sP : pOne G T + ∑ v ∈ priv T, ex G T v = 48 + surplus G T := by
    have : pOne G T + ∑ v ∈ priv T, ex G T v = 2 * (priv T).card + surplus G T := by
      unfold pOne surplus
      rw [Finset.card_filter, Finset.card_eq_sum_ones, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      have := hpos v hv
      split_ifs <;> omega
    omega
  have eM : ∑ v with Shared T v, ex G T v = (eT.map fun c => ex G T (ct c)).sum := L.sum_shared hL hF _
  set M := ∑ v with Shared T v, ex G T v with hM
  have ed : ∑ v ∈ priv T, ex G T v = 52 - M := by omega
  have eδ : pOne G T = M - 4 := by omega
  have ro : (OddCycles.oddRings T).card = 0 := by
    have := L.rings_le hx hT hF; rw [show evens eT = 0 by decide +kernel] at this; omega
  have tm : ∀ f : ℕ → ℕ → ℕ → ℕ, ∑ v with Shared T v, f (a v) (b v) (ex G T v) = (eT.map fun c => f (ca eT c) (cb eT c) (ex G T (ct c))).sum := fun f => by
    rw [L.sum_shared hL hF]
    exact congrArg _ (List.map_congr_left fun c hc => by obtain ⟨e1, e2⟩ := L.type_eq hL hF hab hc; rw [e1, e2])
  have cd : ∑ v with Shared T v, (446582 * ex G T v + 122963 * (a v + b v)) = 446582 * M + 122963 * 14 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, tm fun i j _ => i + j]
    rfl
  -- the inequalities
  have I1 := SavingsProof.first_inequality x G T hx hT hF unc a b hab hpos hc
  have I2 := second_of hS hB (r := 57000) (by norm_num) x G T hx hT hF unc a b hab hpos hc
  have I2' : ex G T (ct 109) = 0 → _ := fun h0 => second_hub hS hB (r := 57000) (by norm_num) hx hT hF unc hab hpos hc hub h0
  have cp := L.capped_eq hT hL hF (G := G)
  rw [cd, ro, ed, H0, tm price] at I2
  rw [cd, ro, ed, H0, tm price10] at I2'
  rw [ed, H0, tm price] at I1
  -- the savings
  have sv : ∀ c, ∑ t ∈ T, saving c G T t = ((List.range 12).map fun i => sve full eT c i (ones G T (B i))).sum := fun c => by
    rw [L.sum_bases]
    exact congrArg _ (List.map_congr_left fun i hi => L.saving_eq hT hL hF c (List.mem_range.1 hi))
  have on : ((List.range 12).map fun i => ones G T (B i)).sum = M - 4 := by rw [← eδ, ← sum_ones, L.sum_bases]
  have ol := fun i (hi : i ∈ List.range 12) => L.ones_le hT hL hF (List.mem_range.1 hi) (G := G)
  have low : ∀ b k, (∀ i ∈ List.range 12, ones G T (B i) ≤ k) → least b k (M - 4) ≤ ∑ t ∈ T, saving b G T t := fun b k hk => by
    have := minT_sound 24 (sl full eT b k) (fun i => ones G T (B i)) (List.range 12) (fun i hi => by simp [sl]; have := ol i hi; have := hk i hi; omega) (by rw [on]; omega)
    rw [on] at this
    refine this.trans (le_of_eq ?_)
    rw [sv]
    exact congrArg _ (List.map_congr_left fun i hi => by unfold sl; rw [range_get _ _ (by have := ol i hi; have := hk i hi; omega)]; rfl)
  have t := List.all_eq_true.1 tree_table M (List.mem_range.2 (by omega))
  rw [Bool.or_eq_true, Nat.blt_eq] at t
  have t := splitAll_sound (fun c => ex G T (ct c)) _ _ _ _ _ _ _ (t.resolve_left (by omega)) (fun c hc => by
    unfold lo; split_ifs with g
    · exact active_le hT unc hcr (L.type hL hF hc) (by unfold ca cb; omega) g
    · exact Nat.zero_le _) eM.symm
  rw [← cp] at t
  have zz : (false || eT.any fun c => Nat.beq c 109 && Nat.beq (ex G T (ct c)) 0) = decide (ex G T (ct 109) = 0) := by
    have f : ∀ c ∈ [52, 64, 75, 87, 98], Nat.beq c 109 = false := by decide
    rw [Bool.eq_iff_iff]
    simp only [eT, List.any_cons, List.any_nil, f _ (show 52 ∈ [52, 64, 75, 87, 98] by decide), f _ (show 64 ∈ [52, 64, 75, 87, 98] by decide), f _ (show 75 ∈ [52, 64, 75, 87, 98] by decide),
      f _ (show 87 ∈ [52, 64, 75, 87, 98] by decide), f _ (show 98 ∈ [52, 64, 75, 87, 98] by decide), Bool.false_and, Bool.false_or, Bool.or_false,
      show Nat.beq 109 109 = true from rfl, Bool.true_and, Nat.beq_eq, decide_eq_true_eq]
  rw [zz] at t
  unfold last at t
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, zero_add] at t
  obtain ⟨t1, t2⟩ := t
  have ok3 : ∀ i ∈ List.range 12, ones G T (B i) ≤ 3 := fun i hi => by have := ol i hi; omega
  have a1 := low false 3 ok3
  have a2 := low true 3 ok3
  -- three private rays with one extra neighbour in one base
  by_cases c3 : ∃ i ∈ List.range 12, ones G T (B i) = 3
  · obtain ⟨i, hi, h3⟩ := c3
    have hi := List.mem_range.1 hi
    have full : ((B i).filter fun v => (through T v).card = 1 ∧ ex G T v = 1) = B i :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [(hT _ (L.mem i hi)).card_eq]; exact h3.ge)
    have q : ∀ v ∈ B i, (through T v).card = 1 ∧ ex G T v = 1 := fun v hv => by rw [← full] at hv; exact (Finset.mem_filter.1 hv).2
    have I5 := deleted hJ (c := 490000) (fun k hk => by have := j_text k hk; push_cast; linarith) hx hT hF unc (L.mem i hi) (fun v hv => (priv_of (q v hv).1).2)
      (fun v hv => (q v hv).2) (fun v hv => by have := Finset.sum_eq_zero_iff.1 H0 v hv; omega) hab
    rw [ed, L.sum_shared hL hF] at I5
    have e : (eT.map fun c => max (price (a (ct c)) (b (ct c)) (ex G T (ct c))) (if ex G T (ct c) = 0 then 0 else price (a (ct c)) (b (ct c)) (ex G T (ct c) - 1) + 155524 +
        if a (ct c) = 2 then 0 else 60000)).sum = (eT.map fun c => v3 BlockedCandidates.full eT c (ex G T (ct c))).sum :=
      congrArg _ (List.map_congr_left fun c hc => by obtain ⟨e1, e2⟩ := L.type_eq hL hF hab hc; rw [e1, e2]; rfl)
    rw [e] at I5
    by_cases h0 : ex G T (ct 109) = 0
    · have I2' := I2' h0
      simp only [h0, decide_true, ite_true] at t2
      omega
    · simp only [h0, decide_false, Bool.false_eq_true, ite_false] at t2
      omega
  · push Not at c3
    have ok2 : ∀ i ∈ List.range 12, ones G T (B i) ≤ 2 := fun i hi => by have := ok3 i hi; have := c3 i hi; omega
    have b1 := low false 2 ok2
    have b2 := low true 2 ok2
    by_cases h0 : ex G T (ct 109) = 0
    · have I2' := I2' h0
      simp only [h0, decide_true, ite_true] at t1
      omega
    · simp only [h0, decide_false, Bool.false_eq_true, ite_false] at t1
      omega

end TwentySevenExtra
