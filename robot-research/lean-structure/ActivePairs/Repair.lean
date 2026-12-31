import ActivePairs.Arcs
import ActivePairs.Tab

/-!
# The repair of several pairs at once: inequality (2) of 056aa

`S` is any set of marked rays.  A pair context with a marked endpoint is always met.  Every contact costs `C`, and `D` more for each
marked end.
-/

open MeasureTheory Metric Set
open scoped InnerProductSpace
open TriangleRules Exchange Cutting ThreeSquares NineRequired

namespace ActivePairs

open Classical in
/-- **The modified width** (section 2): 0 up to the threshold `θ`; the full circle from `1 - θ` on, if `θ > 0`; between them
`max (w c) (p - w (1 - c))` for a marked ray and `w c` for the others. -/
noncomputable def nw (p θ : ℝ) (w : ℝ → ℝ) (marked : Prop) (c : ℝ) : ℝ :=
  if c ≤ θ then 0 else if 0 < θ ∧ 1 - θ ≤ c then p else if marked then max (w c) (p - w (1 - c)) else w c

section width
variable {p θ : ℝ} {w : ℝ → ℝ} {m : Prop} {c d : ℝ}

theorem nw_low (h : c ≤ θ) : nw p θ w m c = 0 := ite_eq_left h

theorem nw_high (h : ¬c ≤ θ) (h' : 0 < θ ∧ 1 - θ ≤ c) : nw p θ w m c = p := by unfold nw; rw [ite_eq_right h, ite_eq_left h']

theorem nw_mid (h : ¬c ≤ θ) (h' : ¬(0 < θ ∧ 1 - θ ≤ c)) (hm : m) : nw p θ w m c = max (w c) (p - w (1 - c)) := by
  unfold nw; rw [ite_eq_right h, ite_eq_right h', ite_eq_left hm]

theorem nw_plain (h : ¬c ≤ θ) (h' : ¬(0 < θ ∧ 1 - θ ≤ c)) (hm : ¬m) : nw p θ w m c = w c := by
  unfold nw; rw [ite_eq_right h, ite_eq_right h', ite_eq_right hm]

theorem nw_nonneg (hp : 0 ≤ p) (h0 : ∀ c, 0 ≤ w c) : 0 ≤ nw p θ w m c := by
  unfold nw; split_ifs
  exacts [le_rfl, hp, (h0 c).trans (le_max_left _ _), h0 c]

theorem nw_le (hp : 0 ≤ p) (h0 : ∀ c, 0 ≤ w c) (h1 : ∀ c, w c ≤ p) : nw p θ w m c ≤ p := by
  unfold nw; split_ifs
  exacts [hp, le_rfl, max_le (h1 c) (by linarith [h0 (1 - c)]), h1 c]

theorem le_nw (h1 : ∀ c, w c ≤ p) (hz : c ≤ θ → w c = 0) : w c ≤ nw p θ w m c := by
  unfold nw; split_ifs with h
  exacts [(hz h).le, h1 c, le_max_left _ _, le_rfl]

/-- A pair with a marked end: the two widths together fill the circle. -/
theorem nw_pair (h0 : ∀ c, 0 ≤ w c) (h1 : ∀ c, w c ≤ p) (hp : 0 ≤ p) {m' : Prop} (h2 : θ < 1 / 2)
    (hz : ∀ c, 0 < c → c ≤ θ → w c = 0) (hc : 0 < c) (hd : 0 < d) (hcd : c + d = 1) (hm : m) :
    p ≤ nw p θ w m c + nw p θ w m' d := by
  have n1 : 0 ≤ nw p θ w m c := nw_nonneg hp h0
  have n2 : 0 ≤ nw p θ w m' d := nw_nonneg hp h0
  by_cases h : c ≤ θ
  · have : nw p θ w m' d = p := nw_high (by linarith) ⟨by linarith, by linarith⟩
    linarith
  by_cases h' : 0 < θ ∧ 1 - θ ≤ c
  · rw [nw_high h h']; linarith
  rw [nw_mid h h' hm]
  have : w d ≤ nw p θ w m' d := le_nw h1 (hz d hd)
  have := le_max_right (w c) (p - w (1 - c))
  rw [show 1 - c = d by linarith] at this ⊢
  linarith

end width

variable {V : Type} {x : V → E} {v : V} {F : Finset (Finset V)}
variable {ι : Type} [Fintype ι] {p : ι → ℝ} {w : ι → ℝ → ℝ} {θ : ι → ℝ} {L B C Δ : ℝ}

open Classical in
/-- The number of marked ends of a contact, 0, 1 or 2. -/
noncomputable def ends (S : Finset V) (a b : V) : ℝ := (if a ∈ S then 1 else 0) + if b ∈ S then 1 else 0

/-- **The price of a contact**: `C` plus `D` for each marked end. -/
theorem contact_price {dir : E → UnitAddCircle} (hdir : GoodDir x v dir) (hx : IsRays x) (hT : IsTable p w L B C)
    (hR : IsRepair p w θ C Δ) (S : Finset V) {a b : V} (hab : ⟪x a, x b⟫_ℝ = 0) (ha : 0 < cosSq (x v) (x a)) (hb : 0 < cosSq (x v) (x b)) :
    ∑ i, p i * volume.real (arc x dir (p i) (nw (p i) (θ i) (w i) (a ∈ S) (cosSq (x v) (x a))) a ∩
      arc x dir (p i) (nw (p i) (θ i) (w i) (b ∈ S) (cosSq (x v) (x b))) b) ≤ C + ends S a b * Δ := by
  have hs := cosSq_add_le (hx.ne_zero a) (hx.ne_zero b) (hx.ne_zero v) hab
  set c := cosSq (x v) (x a)
  set d := cosSq (x v) (x b)
  -- one row; `T` is a bound for the sum of the new widths
  have row : ∀ (J : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ), (∀ p a a' b b', 0 ≤ J p a a' b b') →
      (∀ i, θ i < c → θ i < d → ¬(0 < θ i ∧ 1 - θ i ≤ c) → ¬(0 < θ i ∧ 1 - θ i ≤ d) →
        ∃ T, nw (p i) (θ i) (w i) (a ∈ S) c + nw (p i) (θ i) (w i) (b ∈ S) d ≤ max (w i c + w i d) T ∧
          inc (p i) (w i c + w i d) T ≤ J (p i) (w i c) (w i (1 - c)) (w i d) (w i (1 - d))) →
      ∑ i, p i * volume.real (arc x dir (p i) (nw (p i) (θ i) (w i) (a ∈ S) c) a ∩ arc x dir (p i) (nw (p i) (θ i) (w i) (b ∈ S) d) b) ≤
        ov p w c d + realInc J p w θ c d / 2 := by
    intro J J0 hJ
    unfold ov realInc
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have n1 : (0 : ℝ) ≤ if 0 < w i c ∧ 0 < w i d then ovl (p i) (w i c + w i d) (D c d) else 0 := by
      split_ifs; exacts [le_max_left _ _, le_rfl]
    have n2 : (0 : ℝ) ≤ if θ i < c ∧ θ i < d then J (p i) (w i c) (w i (1 - c)) (w i d) (w i (1 - d)) else 0 := by
      split_ifs; exacts [J0 _ _ _ _ _, le_rfl]
    have n3 : (0 : ℝ) ≤ (if 0 < w i c ∧ 0 < w i d then ovl (p i) (w i c + w i d) (D c d) else 0) +
      (if θ i < c ∧ θ i < d then J (p i) (w i c) (w i (1 - c)) (w i d) (w i (1 - d)) else 0) / 2 := by linarith
    rcases (hT.p_nonneg i).eq_or_lt with h | hp
    · refine le_trans (le_of_eq ?_) n3
      rw [← h, zero_mul]
    have zl : ∀ β b, arc x dir (p i) 0 a ∩ arc x dir (p i) β b = ∅ := fun β b => by
      unfold arc; rw [ite_eq_right (lt_irrefl _), empty_inter]
    have zr : ∀ α a, arc x dir (p i) α a ∩ arc x dir (p i) 0 b = ∅ := fun α a => by
      unfold arc; rw [ite_eq_right (lt_irrefl _), inter_empty]
    by_cases h1 : c ≤ θ i
    · rw [nw_low h1, zl, measureReal_empty, mul_zero]; exact n3
    by_cases h2 : d ≤ θ i
    · rw [nw_low h2, zr, measureReal_empty, mul_zero]; exact n3
    have h3 : ¬(0 < θ i ∧ 1 - θ i ≤ c) := fun h => h2 (by linarith)
    have h4 : ¬(0 < θ i ∧ 1 - θ i ≤ d) := fun h => h1 (by linarith)
    obtain ⟨T, hT1, hT2⟩ := hJ i (not_le.1 h1) (not_le.1 h2) h3 h4
    have q1 := hR.pos i c hp (not_le.1 h1) (by linarith) h3
    have q2 := hR.pos i d hp (not_le.1 h2) (by linarith) h4
    refine (arc_inter hdir hx hp (nw_le hp.le (hT.w_nonneg i) (hT.w_le i)) (nw_le hp.le (hT.w_nonneg i) (hT.w_le i)) hab ha hb).trans ?_
    rw [ite_eq_left (show θ i < c ∧ θ i < d from ⟨not_le.1 h1, not_le.1 h2⟩), ite_eq_left (show 0 < w i c ∧ 0 < w i d from ⟨q1, q2⟩)]
    have mono : ∀ s s' δ, s ≤ s' → ovl (p i) s δ ≤ ovl (p i) s' δ := fun s s' δ h =>
      max_le_max le_rfl (max_le_max (by linarith) (by linarith))
    have A := ((mono _ _ (D c d) hT1).trans (ovl_max _ _ _ _))
    split_ifs
    · linarith
    · have : 0 ≤ ovl (p i) (w i c + w i d) (D c d) := le_max_left _ _
      have := J0 (p i) (w i c) (w i (1 - c)) (w i d) (w i (1 - d))
      linarith
  by_cases ma : a ∈ S <;> by_cases mb : b ∈ S
  · have e : ends S a b = 2 := by unfold ends; rw [ite_eq_left ma, ite_eq_left mb]; norm_num
    rw [e]
    refine (row two two_conv.1 fun i h1 h2 h3 h4 => ⟨max (p i - w i (1 - c) + w i d) (max (w i c + (p i - w i (1 - d)))
      (p i - w i (1 - c) + (p i - w i (1 - d)))), ?_, ?_⟩).trans (hR.two c d ha hb hs)
    · rw [nw_mid (not_le.2 h1) h3 ma, nw_mid (not_le.2 h2) h4 mb]
      rcases max_choice (w i c) (p i - w i (1 - c)) with h | h <;> rcases max_choice (w i d) (p i - w i (1 - d)) with h' | h' <;> rw [h, h']
      · exact le_max_left _ _
      · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    · unfold two
      rcases max_choice (p i - w i (1 - c) + w i d) (max (w i c + (p i - w i (1 - d))) (p i - w i (1 - c) + (p i - w i (1 - d)))) with h | h
      · rw [h]; exact le_max_left _ _
      · rw [h]
        rcases max_choice (w i c + (p i - w i (1 - d))) (p i - w i (1 - c) + (p i - w i (1 - d))) with h' | h' <;> rw [h']
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _)
  · have e : ends S a b = 1 := by unfold ends; rw [ite_eq_left ma, ite_eq_right mb]; norm_num
    rw [e, one_mul]
    refine (row one one_conv.1 fun i h1 h2 h3 h4 => ⟨p i - w i (1 - c) + w i d, ?_, le_rfl⟩).trans (hR.one c d ha hb hs)
    rw [nw_mid (not_le.2 h1) h3 ma, nw_plain (not_le.2 h2) h4 mb, max_add_add_right]
  · have e : ends S a b = 1 := by unfold ends; rw [ite_eq_right ma, ite_eq_left mb]; norm_num
    rw [e, one_mul]
    refine (row (fun p a a' b b' => one p b b' a a') (fun _ _ _ _ _ => one_conv.1 _ _ _ _ _)
      fun i h1 h2 h3 h4 => ⟨p i - w i (1 - d) + w i c, ?_, ?_⟩).trans (le_trans (le_of_eq ?_) (hR.one d c hb ha (by linarith)))
    · rw [nw_plain (not_le.2 h1) h3 ma, nw_mid (not_le.2 h2) h4 mb, add_comm (w i c) (max _ _), add_comm (w i c) (w i d), max_add_add_right]
    · unfold one; rw [add_comm (w i c) (w i d)]
    · unfold ov realInc
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [D_comm c d, add_comm (w i c)]
        by_cases h1 : 0 < w i c <;> by_cases h2 : 0 < w i d <;> simp [h1, h2]
      · congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [and_comm]
  · have e : ends S a b = 0 := by unfold ends; rw [ite_eq_right ma, ite_eq_right mb]; norm_num
    rw [e, zero_mul, add_zero]
    refine (row (fun _ _ _ _ _ => 0) (fun _ _ _ _ _ => le_rfl) fun i h1 h2 h3 h4 => ⟨0, ?_, ?_⟩).trans
      (le_trans (le_of_eq ?_) (hT.contact c d ha hb hs))
    · rw [nw_plain (not_le.2 h1) h3 ma, nw_plain (not_le.2 h2) h4 mb]; exact le_max_left _ _
    · have := hT.w_nonneg i c; have := hT.w_nonneg i d; have := hT.p_nonneg i
      exact inc_le le_rfl (by linarith) (by linarith)
    · simp [realInc]

open Classical in
/-- Every contact at `a` has one other end: the contacts that contain `a` are counted by the degree. -/
theorem deg_eq (a : V) : ((contacts x v F).filter fun s => a ∈ s).card = deg x v F a := by
  unfold deg
  symm
  refine Finset.card_bij (fun b _ => s(a, b)) (fun b hb => ?_) (fun b _ c _ h => ?_) fun s hs => ?_
  · exact Finset.mem_filter.2 ⟨mem_contacts.2 (Finset.mem_filter.1 hb).2, by simp⟩
  · rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h, h'⟩
    exacts [h, h'.trans h]
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 h2
    have l := mem_contacts.1 h1
    exact ⟨b, Finset.mem_filter.2 ⟨linked_rays (linked_symm l), l⟩, rfl⟩

theorem linked_ne {a b : V} (h : Linked x v F a b) : a ≠ b := by
  obtain ⟨A, -, B, -, h⟩ := h
  rintro rfl
  exact Finset.disjoint_left.1 h.disj h.memA h.memB

open Classical in
/-- The pair contexts with a marked endpoint. -/
noncomputable def marked (x : V → E) (v : V) (F : Finset (Finset V)) (S : Finset V) : Finset (Finset V) :=
  (pairs x v F).filter fun t => ∃ a ∈ t, ⟪x v, x a⟫_ℝ ≠ 0 ∧ a ∈ S

open Classical in
/-- **Inequality (2) of 056aa** for any number of bases, any table with prices and any set `S` of marked rays. -/
theorem repair (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hf : Forces x F v) (hT : IsTable p w L B C) (hR : IsRepair p w θ C Δ)
    (S : Finset V) : ∑ i, p i ≤ ∑ t ∈ F \ marked x v F S, (∑ i, p i - if Touched x v t then B else L) +
      ((contacts x v F).card * C + (∑ a ∈ S, deg x v F a : ℕ) * Δ) := by
  have hv := hx.ne_zero v
  obtain ⟨dir, hdir⟩ := exists_dir hv
  have hdir : GoodDir x v dir := hdir
  have nn := CapCircles.cosSq_nonneg' (x v)
  refine (average_gen hx hF hf dir hT.p_nonneg (fun i a => nw (p i) (θ i) (w i) (a ∈ S) (cosSq (x v) (x a))) fun i a h => ?_).trans
    (add_le_add ?_ ?_)
  · have : cosSq (x v) (x a) = 0 := le_antisymm (not_lt.1 fun h' => (cosSq_pos_iff hx a).1 h' h) (nn _)
    rw [this, nw_low (hR.nonneg i)]
  · have hsub : marked x v F S ⊆ F := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    rw [← Finset.sum_sdiff hsub]
    have z : ∑ t ∈ marked x v F S, ∑ i, p i * volume.real (miss x dir (p i) (fun a => nw (p i) (θ i) (w i) (a ∈ S) (cosSq (x v) (x a))) t) ≤ 0 := by
      refine Finset.sum_nonpos fun t ht => Finset.sum_nonpos fun i _ => ?_
      obtain ⟨h1, a, ha, aa, aS⟩ := Finset.mem_filter.1 ht
      obtain ⟨tF, h, hh, h0⟩ := Finset.mem_filter.1 h1
      obtain ⟨tb, vt⟩ := hF t tF
      rcases (hT.p_nonneg i).eq_or_lt with hp | hp
      · rw [← hp, zero_mul]
      have ah : a ≠ h := fun e => aa (e ▸ h0)
      obtain ⟨b, hb, hbn⟩ : ∃ b ∈ t, b ∉ ({a, h} : Finset V) := by
        by_contra h
        push Not at h
        have := (Finset.card_le_card h).trans Finset.card_le_two
        have := tb.card_eq
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hbn
      have ab : ⟪x a, x b⟫_ℝ = 0 := (tb.isClique ha hb (Ne.symm hbn.1)).2
      have bb : ⟪x v, x b⟫_ℝ ≠ 0 := fun h' => hbn.2 (separate hx tb vt hb hh h' h0)
      have et : t = {a, b, h} := by
        symm
        refine Finset.eq_of_subset_of_card_le (fun q hq => ?_) ?_
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> assumption
        · rw [tb.card_eq, Finset.card_eq_three.2 ⟨a, b, h, Ne.symm hbn.1, ah, hbn.2, rfl⟩]
      have cs := CapCircles.base_cosSq hx.ne_zero hv tb
      have c0 : cosSq (x v) (x h) = 0 := le_antisymm (not_lt.1 fun h' => (cosSq_pos_iff hx h).1 h' h0) (nn _)
      rw [et, Finset.sum_insert (by simp [Ne.symm hbn.1, ah]), Finset.sum_insert (by simp [hbn.2]), Finset.sum_singleton, c0, add_zero] at cs
      have ca := (cosSq_pos_iff hx a).2 aa
      have cb := (cosSq_pos_iff hx b).2 bb
      have full := nw_pair (m := a ∈ S) (m' := b ∈ S) (hT.w_nonneg i) (hT.w_le i) hp.le (hR.half i) (hR.zero i) ca cb cs aS
      have big := fun (m : Prop) c => nw_le (θ := θ i) (m := m) (c := c) hp.le (hT.w_nonneg i) (hT.w_le i)
      have pos := fun (m : Prop) c => nw_nonneg (θ := θ i) (m := m) (c := c) hp.le (hT.w_nonneg i)
      have k := miss_three (x := x) dir hp (ω := fun a => nw (p i) (θ i) (w i) (a ∈ S) (cosSq (x v) (x a))) (fun _ => pos _ _) (fun _ => big _ _) a b h
      have eh : arc x dir (p i) (nw (p i) (θ i) (w i) (h ∈ S) (cosSq (x v) (x h))) h = ∅ := by
        unfold arc; rw [c0, nw_low (hR.nonneg i), ite_eq_right (lt_irrefl _)]
      have k2 := arc_inter hdir hx hp (big (a ∈ S) (cosSq (x v) (x a))) (big (b ∈ S) (cosSq (x v) (x b))) ab ca cb
      rw [D_one cs ca cb] at k2
      simp only [eh, inter_empty, measureReal_empty, mul_zero, add_zero] at k
      rw [← et] at k
      have k3 : (if 0 < nw (p i) (θ i) (w i) (a ∈ S) (cosSq (x v) (x a)) ∧ 0 < nw (p i) (θ i) (w i) (b ∈ S) (cosSq (x v) (x b)) then
          ovl (p i) (nw (p i) (θ i) (w i) (a ∈ S) (cosSq (x v) (x a)) + nw (p i) (θ i) (w i) (b ∈ S) (cosSq (x v) (x b))) 1 else 0) ≤
          nw (p i) (θ i) (w i) (a ∈ S) (cosSq (x v) (x a)) + nw (p i) (θ i) (w i) (b ∈ S) (cosSq (x v) (x b)) - p i := by
        split_ifs
        · unfold ovl; exact max_le (by linarith) (max_le (by linarith) le_rfl)
        · linarith
      have := pos (h ∈ S) (cosSq (x v) (x h))
      linarith
    refine (add_le_add le_rfl z).trans ?_
    rw [add_zero]
    refine Finset.sum_le_sum fun t ht => ?_
    obtain ⟨tb, vt⟩ := hF t (Finset.mem_sdiff.1 ht).1
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (miss_le hdir hx hT tb vt)
    rcases (hT.p_nonneg i).eq_or_lt with hp | hp
    · rw [← hp, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left (measureReal_mono (miss_mono dir hp fun a _ => ?_) (measure_ne_top _ _)) hp.le
    split_ifs with h
    · exact le_nw (hT.w_le i) (hR.zero i _ h)
    · exact nw_nonneg hp.le (hT.w_nonneg i)
  · have one : ∀ s ∈ contacts x v F, ∑ i, p i * volume.real (both x dir (p i) (fun a => nw (p i) (θ i) (w i) (a ∈ S) (cosSq (x v) (x a))) s) ≤
        C + (∑ a ∈ S, if a ∈ s then (1 : ℝ) else 0) * Δ := by
      intro s hs
      obtain ⟨a, b, rfl, l⟩ := (Finset.mem_filter.1 hs).2
      have ne := linked_ne l
      obtain ⟨A, -, B', -, l⟩ := l
      have e : (∑ c ∈ S, if c ∈ s(a, b) then (1 : ℝ) else 0) = ends S a b := by
        have : ∀ c, (if c ∈ s(a, b) then (1 : ℝ) else 0) = (if c = a then 1 else 0) + if c = b then 1 else 0 := by
          intro c
          by_cases h1 : c = a
          · subst h1; simp [ne]
          · simp [h1]
        simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', ends]
      rw [e]
      refine le_trans (Finset.sum_le_sum fun i _ => ?_)
        (contact_price hdir hx hT hR S l.orth ((cosSq_pos_iff hx a).2 l.actA) ((cosSq_pos_iff hx b).2 l.actB))
      refine mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top _ _)) (hT.p_nonneg i)
      exact fun y hy => ⟨hy a (by simp), hy b (by simp)⟩
    refine (Finset.sum_le_sum one).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Finset.sum_comm]
    congr 2
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← deg_eq, Finset.card_filter]; push_cast; rfl

end ActivePairs
