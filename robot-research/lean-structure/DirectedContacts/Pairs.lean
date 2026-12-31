import DirectedContacts.Main

/-!
# At most two pairs with a choice of directed contact degree one: section 2 of math-model 056ac

`M` is any set of pair contexts, `u t` the designated active ray of `t ∈ M`.  The enlarged arc of `u t` is used only at the points of the
circle at which the preliminary choice misses `t`.  Then a contact pays for an enlargement only if it is a directed contact of `u t ∈ t`.
The prices, the widths and the tables are those of 056aa (`ActivePairs`).
-/

open MeasureTheory Metric Set
open scoped InnerProductSpace
open TriangleRules Exchange Cutting ThreeSquares ActivePairs
open NineRequired hiding arc

namespace DirectedContacts

variable {V : Type} {x : V → E} {v : V} {F M : Finset (Finset V)} {u : Finset V → V}

/-! ### Which enlargements a contact can use -/

open Classical in
/-- The designated rays of the pairs in `M` for which the contact `s` is directed. -/
noncomputable def payers (x : V → E) (v : V) (F M : Finset (Finset V)) (u : Finset V → V) (s : Sym2 V) : Finset V :=
  (M.filter fun t => ∃ b, s = s(u t, b) ∧ Directed x v F t (u t) b).image u

/-- `M` is a set of pair contexts of `F` and `u t` an active ray of each. -/
structure Marks (x : V → E) (v : V) (F M : Finset (Finset V)) (u : Finset V → V) : Prop where
  pair : ∀ t ∈ M, t ∈ pairs x v F
  mem : ∀ t ∈ M, u t ∈ t
  act : ∀ t ∈ M, ⟪x v, x (u t)⟫_ℝ ≠ 0

theorem Marks.data (h : Marks x v F M u) {t : Finset V} (ht : t ∈ M) : t ∈ F ∧ Touched x v t := by
  classical exact Finset.mem_filter.1 (h.pair t ht)

/-- The final choice: the preliminary choice `P`, and for every pair of `M` that `P` misses its designated ray, if that is in `Q`. -/
def final (P Q : Set V) (M : Finset (Finset V)) (u : Finset V → V) : Set V := {a | a ∈ P ∨ ∃ t ∈ M, u t = a ∧ (∀ b ∈ t, b ∉ P) ∧ a ∈ Q}

/-- **The enlargements that a contact can use.**  `a`, `b` are the ends of a contact of the list and both are in the final choice.  If `a` is
not in the preliminary choice, it is the designated ray of a pair `t` for which `b` is a **directed** contact.  Any sets `P` and `Q`. -/
theorem enlarged_directed (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (h : Marks x v F M u) {P Q : Set V} {A B : Finset V}
    (hB : B ∈ F) {a b : V} (hc : NineRequired.Contact x v A B a b) (ha : a ∈ final P Q M u) (hb : b ∈ final P Q M u) (haP : a ∉ P) :
    a ∈ Q ∧ a ∈ payers x v F M u s(a, b) := by
  classical
  obtain ⟨t, ht, rfl, hm, hQ⟩ := ha.resolve_left haP
  obtain ⟨tF, tT⟩ := h.data ht
  have ne : u t ≠ b := fun e => Finset.disjoint_left.1 hc.disj hc.memA (e ▸ hc.memB)
  have bt : b ∉ t := by
    intro bt
    rcases hb with hb | ⟨t', ht', rfl, -, -⟩
    · exact hm b bt hb
    · obtain ⟨tF', tT'⟩ := h.data ht'
      have : t' = t := by
        by_contra e
        exact h.act t' ht' (touched_share hx (hF t' tF').1 (hF t tF).1 (hF t' tF').2 (hF t tF).2 tT' tT e (h.mem t' ht') bt)
      exact ne (by rw [this])
  refine ⟨hQ, Finset.mem_image.2 ⟨t, Finset.mem_filter.2 ⟨ht, b, rfl, ?_⟩, rfl⟩⟩
  exact (directed_iff hx (fun t ht => (hF t ht).1) (hF t tF).1 (h.mem t ht)).2
    ⟨hc.actB, hc.orth, bt, B, hB, hc.memB, Finset.disjoint_left.1 hc.disj hc.memA⟩

open Classical in
/-- **The bill**: over all contacts, the payers together are at most the sum of the directed degrees of the designated rays. -/
theorem payers_sum : ∑ s ∈ contacts x v F, (payers x v F M u s).card ≤ ∑ t ∈ M, dirDeg x v F t (u t) := by
  have e : ∀ s, (payers x v F M u s).card ≤ ∑ t ∈ M, if ∃ b, s = s(u t, b) ∧ Directed x v F t (u t) b then 1 else 0 := fun s => by
    rw [← Finset.card_filter]; exact Finset.card_image_le
  refine (Finset.sum_le_sum fun s _ => e s).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [← Finset.card_filter]
  unfold dirDeg
  refine (Finset.card_le_card (t := ((rays F).filter (Directed x v F t (u t))).image fun b => s(u t, b)) fun s hs => ?_).trans
    Finset.card_image_le
  obtain ⟨-, b, rfl, hb⟩ := Finset.mem_filter.1 hs
  exact Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb.mem_rays, hb⟩, rfl⟩

/-! ### The widths -/

section
variable {ι : Type} [Fintype ι] {p : ι → ℝ} {w : ι → ℝ → ℝ} {θ : ι → ℝ} {L B C Δ : ℝ}

theorem nw_plain_le {p θ : ℝ} {w : ℝ → ℝ} {m : Prop} {c : ℝ} : nw p θ w False c ≤ nw p θ w m c := by
  by_cases h : c ≤ θ
  · rw [nw_low h, nw_low h]
  by_cases h' : 0 < θ ∧ 1 - θ ≤ c
  · rw [nw_high h h', nw_high h h']
  rw [nw_plain h h' id]
  by_cases hm : m
  · rw [nw_mid h h' hm]; exact le_max_left _ _
  · rw [nw_plain h h' hm]

theorem nw_congr {p θ : ℝ} {w : ℝ → ℝ} {m m' : Prop} {c : ℝ} (h : m ↔ m') : nw p θ w m c = nw p θ w m' c := by rw [propext h]

/-- **A pair is met almost everywhere**, if one of its active rays has the enlarged arc; `m` says which arcs are enlarged. -/
theorem pair_met {dir : E → UnitAddCircle} (hdir : GoodDir x v dir) (hx : IsRays x) (hT : IsTable p w L B C) (hR : IsRepair p w θ C Δ)
    {t : Finset V} (tb : IsBase x t) (vt : v ∉ t) (tT : Touched x v t) {a : V} (ha : a ∈ t) (aa : ⟪x v, x a⟫_ℝ ≠ 0) (m : V → Prop) (ma : m a)
    (i : ι) : p i * volume.real (miss x dir (p i) (fun a => nw (p i) (θ i) (w i) (m a) (cosSq (x v) (x a))) t) ≤ 0 := by
  classical
  have hv := hx.ne_zero v
  have nn := CapCircles.cosSq_nonneg' (x v)
  obtain ⟨h, hh, h0⟩ := tT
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
  have full := nw_pair (m := m a) (m' := m b) (hT.w_nonneg i) (hT.w_le i) hp.le (hR.half i) (hR.zero i) ca cb cs ma
  have big := fun (m : Prop) c => nw_le (θ := θ i) (m := m) (c := c) hp.le (hT.w_nonneg i) (hT.w_le i)
  have pos := fun (m : Prop) c => nw_nonneg (θ := θ i) (m := m) (c := c) hp.le (hT.w_nonneg i)
  have k := miss_three (x := x) dir hp (ω := fun a => nw (p i) (θ i) (w i) (m a) (cosSq (x v) (x a))) (fun _ => pos _ _) (fun _ => big _ _) a b h
  have eh : arc x dir (p i) (nw (p i) (θ i) (w i) (m h) (cosSq (x v) (x h))) h = ∅ := by
    unfold arc; rw [c0, nw_low (hR.nonneg i), ite_eq_right (lt_irrefl _)]
  have k2 := arc_inter hdir hx hp (big (m a) (cosSq (x v) (x a))) (big (m b) (cosSq (x v) (x b))) ab ca cb
  rw [D_one cs ca cb] at k2
  simp only [eh, inter_empty, measureReal_empty, mul_zero, add_zero] at k
  rw [← et] at k
  have k3 : (if 0 < nw (p i) (θ i) (w i) (m a) (cosSq (x v) (x a)) ∧ 0 < nw (p i) (θ i) (w i) (m b) (cosSq (x v) (x b)) then
      ovl (p i) (nw (p i) (θ i) (w i) (m a) (cosSq (x v) (x a)) + nw (p i) (θ i) (w i) (m b) (cosSq (x v) (x b))) 1 else 0) ≤
      nw (p i) (θ i) (w i) (m a) (cosSq (x v) (x a)) + nw (p i) (θ i) (w i) (m b) (cosSq (x v) (x b)) - p i := by
    split_ifs
    · unfold ovl; exact max_le (by linarith) (max_le (by linarith) le_rfl)
    · linarith
  have := pos (m h) (cosSq (x v) (x h))
  linarith

open Classical in
/-- **The average**: at almost every point of the circle the final choice misses a base outside `M` or contains both ends of a contact; the
contact lies in the arcs that are enlarged at its payers only. -/
theorem average_directed (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hf : Forces x F v) (dir : E → UnitAddCircle)
    (hT : IsTable p w L B C) (hR : IsRepair p w θ C Δ) (h : Marks x v F M u) :
    ∑ i, p i ≤ ∑ t ∈ F \ M, ∑ i, p i * volume.real (miss x dir (p i) (fun a => nw (p i) (θ i) (w i) False (cosSq (x v) (x a))) t) +
      ∑ t ∈ M, ∑ i, p i * volume.real (miss x dir (p i) (fun a => nw (p i) (θ i) (w i) (a = u t) (cosSq (x v) (x a))) t) +
      ∑ s ∈ contacts x v F, ∑ i, p i * volume.real
        (both x dir (p i) (fun a => nw (p i) (θ i) (w i) (a ∈ payers x v F M u s) (cosSq (x v) (x a))) s) := by
  have fin : ∀ s : Set UnitAddCircle, volume s ≠ ⊤ := fun s => measure_ne_top _ s
  have nn := CapCircles.cosSq_nonneg' (x v)
  have act : ∀ i (m : Prop) a y, y ∈ arc x dir (p i) (nw (p i) (θ i) (w i) m (cosSq (x v) (x a))) a → ⟪x v, x a⟫_ℝ ≠ 0 := by
    intro i m a y hy h0
    have : cosSq (x v) (x a) = 0 := le_antisymm (not_lt.1 fun h' => (cosSq_pos_iff hx a).1 h' h0) (nn _)
    unfold arc at hy
    rw [this, nw_low (hR.nonneg i), ite_eq_right (lt_irrefl _)] at hy
    exact hy
  have row : ∀ i, p i ≤ ∑ t ∈ F \ M, p i * volume.real (miss x dir (p i) (fun a => nw (p i) (θ i) (w i) False (cosSq (x v) (x a))) t) +
      ∑ t ∈ M, p i * volume.real (miss x dir (p i) (fun a => nw (p i) (θ i) (w i) (a = u t) (cosSq (x v) (x a))) t) +
      ∑ s ∈ contacts x v F, p i * volume.real
        (both x dir (p i) (fun a => nw (p i) (θ i) (w i) (a ∈ payers x v F M u s) (cosSq (x v) (x a))) s) := by
    intro i
    rcases (hT.p_nonneg i).eq_or_lt with h' | hp
    · rw [← h']; simp
    have cov : (univ : Set UnitAddCircle) ⊆
        ((⋃ t ∈ F \ M, miss x dir (p i) (fun a => nw (p i) (θ i) (w i) False (cosSq (x v) (x a))) t) ∪
          ⋃ t ∈ M, miss x dir (p i) (fun a => nw (p i) (θ i) (w i) (a = u t) (cosSq (x v) (x a))) t) ∪
        ⋃ s ∈ contacts x v F, both x dir (p i) (fun a => nw (p i) (θ i) (w i) (a ∈ payers x v F M u s) (cosSq (x v) (x a))) s := by
      intro y _
      by_contra hcon
      simp only [mem_union, mem_iUnion, not_or, not_exists, exists_prop, not_and] at hcon
      obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
      set P : Set V := {a | y ∈ arc x dir (p i) (nw (p i) (θ i) (w i) False (cosSq (x v) (x a))) a}
      set Q : Set V := {a | y ∈ arc x dir (p i) (nw (p i) (θ i) (w i) True (cosSq (x v) (x a))) a}
      obtain ⟨A, hA, B', hB, a, b, hc, ha, hb⟩ := select hx hF hf (final P Q M u) (fun t ht => by
        by_cases hP : ∃ a ∈ t, a ∈ P
        · obtain ⟨a, ha, haP⟩ := hP
          exact ⟨a, ha, Or.inl haP, act i _ a y haP⟩
        by_cases tM : t ∈ M
        · have := h2 t tM
          simp only [miss, mem_compl_iff, not_not, mem_iUnion, exists_prop] at this
          obtain ⟨a, ha, hy⟩ := this
          by_cases e : a = u t
          · rw [nw_congr (m' := True) (by simp [e])] at hy
            exact ⟨a, ha, Or.inr ⟨t, tM, e.symm, fun b hb k => hP ⟨b, hb, k⟩, hy⟩, act i _ a y hy⟩
          · rw [nw_congr (m' := False) (by simp [e])] at hy
            exact absurd ⟨a, ha, hy⟩ hP
        · have := h1 t (Finset.mem_sdiff.2 ⟨ht, tM⟩)
          simp only [miss, mem_compl_iff, not_not, mem_iUnion, exists_prop] at this
          exact absurd this hP)
      have one : ∀ {A B : Finset V} {a b : V}, B ∈ F → NineRequired.Contact x v A B a b → a ∈ final P Q M u → b ∈ final P Q M u →
          y ∈ arc x dir (p i) (nw (p i) (θ i) (w i) (a ∈ payers x v F M u s(a, b)) (cosSq (x v) (x a))) a := by
        intro A B a b hB hc ha hb
        by_cases haP : a ∈ P
        · exact arc_mono dir hp nw_plain_le a haP
        · obtain ⟨k1, k2⟩ := enlarged_directed hx hF h hB hc ha hb haP
          rw [nw_congr (m' := True) (by simp [k2])]
          exact k1
      refine h3 s(a, b) (mem_contacts.2 ⟨A, hA, B', hB, hc⟩) fun c hc' => ?_
      rcases Sym2.mem_iff.1 hc' with rfl | rfl
      · exact one hB hc ha hb
      · have := one hA ⟨hc.disj.symm, hc.memB, hc.memA, hc.actB, hc.actA, by rw [real_inner_comm]; exact hc.orth⟩ hb ha
        rwa [Sym2.eq_swap] at this
    have u1 : volume.real (univ : Set UnitAddCircle) = 1 := by
      rw [measureReal_def, AddCircle.measure_univ, ENNReal.toReal_ofReal zero_le_one]
    have := (measureReal_mono (μ := volume) cov (fin _)).trans ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
    rw [u1] at this
    have := this.trans (add_le_add (add_le_add (measureReal_biUnion_finset_le _ _) (measureReal_biUnion_finset_le _ _))
      (measureReal_biUnion_finset_le _ _))
    have := mul_le_mul_of_nonneg_left this hp.le
    rwa [mul_one, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum] at this
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => row i
  rwa [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := F \ M),
    Finset.sum_comm (s := Finset.univ) (t := M), Finset.sum_comm (s := Finset.univ) (t := contacts x v F)] at hsum

open Classical in
/-- **Inequality (2) of 056aa with directed degrees**, for any number of bases, any table with prices, any set `M` of pair contexts and any
choice of an active ray in each. -/
theorem repair_directed (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hf : Forces x F v) (hT : IsTable p w L B C)
    (hR : IsRepair p w θ C Δ) (hΔ : 0 ≤ Δ) (h : Marks x v F M u) :
    ∑ i, p i ≤ ∑ t ∈ F \ M, (∑ i, p i - if Touched x v t then B else L) +
      ((contacts x v F).card * C + (∑ t ∈ M, dirDeg x v F t (u t) : ℕ) * Δ) := by
  obtain ⟨dir, hdir⟩ := exists_dir (hx.ne_zero v)
  have hdir : GoodDir x v dir := hdir
  refine (average_directed hx hF hf dir hT hR h).trans (add_le_add ?_ ?_)
  · have z : ∑ t ∈ M, ∑ i, p i * volume.real (miss x dir (p i) (fun a => nw (p i) (θ i) (w i) (a = u t) (cosSq (x v) (x a))) t) ≤ 0 :=
      Finset.sum_nonpos fun t ht => Finset.sum_nonpos fun i _ =>
        pair_met hdir hx hT hR (hF t (h.data ht).1).1 (hF t (h.data ht).1).2 (h.data ht).2 (h.mem t ht) (h.act t ht) (fun a => a = u t) rfl i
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
  · have one : ∀ s ∈ contacts x v F, ∑ i, p i * volume.real
        (both x dir (p i) (fun a => nw (p i) (θ i) (w i) (a ∈ payers x v F M u s) (cosSq (x v) (x a))) s) ≤
        C + ((payers x v F M u s).card : ℝ) * Δ := by
      intro s hs
      obtain ⟨a, b, rfl, l⟩ := (Finset.mem_filter.1 hs).2
      have ne := linked_ne l
      obtain ⟨A, -, B', -, l⟩ := l
      set S := payers x v F M u s(a, b)
      have e : ends S a b ≤ (S.card : ℝ) := by
        unfold ends
        by_cases ma : a ∈ S <;> by_cases mb : b ∈ S
        · rw [ite_eq_left ma, ite_eq_left mb]
          have : 1 < S.card := Finset.one_lt_card.2 ⟨a, ma, b, mb, ne⟩
          have : (2 : ℝ) ≤ S.card := by exact_mod_cast this
          linarith
        · rw [ite_eq_left ma, ite_eq_right mb]
          have : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.2 ⟨a, ma⟩
          linarith
        · rw [ite_eq_right ma, ite_eq_left mb]
          have : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.2 ⟨b, mb⟩
          linarith
        · rw [ite_eq_right ma, ite_eq_right mb, add_zero]
          exact Nat.cast_nonneg _
      refine le_trans (Finset.sum_le_sum fun i _ => ?_)
        ((contact_price hdir hx hT hR S l.orth ((cosSq_pos_iff hx a).2 l.actA) ((cosSq_pos_iff hx b).2 l.actB)).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right e hΔ)))
      refine mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top _ _)) (hT.p_nonneg i)
      exact fun y hy => ⟨hy a (by simp), hy b (by simp)⟩
    refine (Finset.sum_le_sum one).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hΔ)
    exact_mod_cast payers_sum
end

/-! ### The numbers -/

open Classical in
/-- Inequality (2) for one list of whole numbers. -/
theorem repair_directed_nat (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hf : Forces x F v) {d : Data} {L B C D : ℕ}
    (hd : d.OK L B C) (hr : repOK d C D = true) (hq : posOK d = true) (h : Marks x v F M u) :
    d.P + ((pairs x v F).card - M.card) * B + (F.card - (pairs x v F).card) * L ≤
      (F.card - M.card) * d.P + (contacts x v F).card * C + (∑ t ∈ M, dirDeg x v F t (u t)) * D := by
  have h' := repair_directed hx hF hf (isTable hd) (isRepair hd hr hq) (Nat.cast_nonneg _) h
  have s1 : M ⊆ pairs x v F := h.pair
  have s2 : pairs x v F ⊆ F := Finset.filter_subset _ _
  have e1 : (F \ M).filter (Touched x v) = pairs x v F \ M := by
    ext t; simp only [Finset.mem_filter, Finset.mem_sdiff, pairs]; tauto
  have e2 : (F \ M).filter (fun t => ¬Touched x v t) = F \ pairs x v F := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1.1, fun k => h.2 (Finset.mem_filter.1 k).2⟩,
      fun h => ⟨⟨h.1, fun k => h.2 (s1 k)⟩, fun k => h.2 (Finset.mem_filter.2 ⟨h.1, k⟩)⟩⟩
  rw [Data.P_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite, e1, e2, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, Finset.card_sdiff_of_subset s1, Finset.card_sdiff_of_subset s2, Finset.card_sdiff_of_subset (s1.trans s2)] at h'
  have : ((d.P + ((pairs x v F).card - M.card) * B + (F.card - (pairs x v F).card) * L : ℕ) : ℝ) ≤
      (((F.card - M.card) * d.P + (contacts x v F).card * C + (∑ t ∈ M, dirDeg x v F t (u t)) * D : ℕ) : ℝ) := by
    push_cast at h' ⊢; linarith
  exact_mod_cast this

open Classical in
/-- **Inequality (2) with the three tables and directed degrees**, for any number `n` of bases, `b` pair contexts, a set `M` of `f` of them with
designated active rays `u t`, `m` contacts, and `q` the sum of the **directed** degrees `d(t, u t)`. -/
theorem inequality_two_directed (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hf : Forces x F v) (h : Marks x v F M u) :
    let n := F.card; let b := (pairs x v F).card; let f := M.card
    let m := (contacts x v F).card; let q := ∑ t ∈ M, dirDeg x v F t (u t)
    100000000012 + (b - f) * 88546262452 + (n - b) * 89418754550 ≤ (n - f) * 100000000012 + m * 485674784 + q * 5726800000 ∧
    100000000014 + (b - f) * 88788620592 + (n - b) * 89000341586 ≤ (n - f) * 100000000014 + m * 445812166 + q * 5605600000 ∧
    100000000012 + (b - f) * 89216867955 + (n - b) * 87405088695 ≤ (n - f) * 100000000012 + m * 314758474 + q * 5392300000 := by
  have h3 := repair_directed_nat hx hF hf table3_ok rep3 pos3 h
  have h4 := repair_directed_nat hx hF hf table4_ok rep4 pos4 h
  have h5 := repair_directed_nat hx hF hf table5_ok rep5 pos5 h
  rw [table3_P] at h3
  rw [table4_P] at h4
  rw [table5_P] at h5
  exact ⟨h3, h4, h5⟩

open Classical in
/-- **The table of 056aa with the directed degree.**  Nine bases forbid `v` at one, `b` of them leave a pair, and `M` is a set of `f ≤ 3` pair
contexts each with an active ray of directed contact degree one: then there are at least `table b f` contacts. -/
theorem table_directed (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hf : Forces x F v) (h9 : F.card = 9)
    (hM : M ⊆ dirLow x v F) (h3 : M.card ≤ 3) : table (pairs x v F).card M.card ≤ (contacts x v F).card := by
  have : Nonempty V := ⟨v⟩
  have key : ∀ t ∈ M, ∃ a ∈ t, ⟪x v, x a⟫_ℝ ≠ 0 ∧ dirDeg x v F t a = 1 := fun t ht => (Finset.mem_filter.1 (hM ht)).2
  choose! u u1 u2 u3 using key
  have mk : Marks x v F M u := ⟨fun t ht => (Finset.mem_filter.1 (hM ht)).1, u1, u2⟩
  have h := inequality_two_directed hx hF hf mk
  have q : ∑ t ∈ M, dirDeg x v F t (u t) = M.card := by
    rw [Finset.sum_congr rfl u3, Finset.sum_const, smul_eq_mul, mul_one]
  simp only [q, h9] at h
  exact table_arith (h9 ▸ Finset.card_le_card (Finset.filter_subset _ _)) h3 (Finset.card_le_card mk.pair) h.1 h.2.1 h.2.2

open Classical in
/-- **Second result of 056ac.**  Nine bases forbid `v` at one: at most two of their pair contexts have an active ray of directed contact
degree one. -/
theorem two_dirLow (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hf : Forces x F v) (h9 : F.card = 9) : (dirLow x v F).card ≤ 2 := by
  by_contra h
  obtain ⟨M, hM, h3⟩ := Finset.exists_subset_card_eq (show 3 ≤ (dirLow x v F).card by omega)
  have a := table_directed hx hF hf h9 hM h3.le
  have b := contacts_le hx hF
  have c : 3 ≤ (pairs x v F).card := h3 ▸ Finset.card_le_card (hM.trans (Finset.filter_subset _ _))
  have d : (pairs x v F).card ≤ 9 := h9 ▸ Finset.card_le_card (Finset.filter_subset _ _)
  rw [h9, show Nat.choose 9 2 = 36 by decide] at b
  rw [h3] at a
  generalize (pairs x v F).card = n at a c d
  interval_cases n <;> simp only [table] at a <;> omega

open Classical in
/-- **After any discards**: if just nine bases remain, at most two pair contexts are low in the directed sense. -/
theorem two_dirLow_remain {F' : Finset (Finset V)} (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hf : Forces x F v)
    (h : Reduces x v F F') (h9 : F'.card = 9) : (dirLow x v F').card ≤ 2 :=
  two_dirLow hx (fun t ht => hF t (h.subset ht)) ((reduces_iff hx (fun t ht => (hF t ht).1) h).1 hf) h9

open Classical in
/-- **In a Kochen-Specker system** with `T` bases and a ray `o` in `T - 9` of them (three of twelve): at most two of the nine bases that miss `o`
leave a pair with an active ray of directed contact degree one. -/
theorem ks_two_dirLow [Fintype V] {o : V} (h : IsKS x)
    (hT : (TwoThreefold.bases (orthGraph x)).card = TwoThreefold.mul (orthGraph x) o + 9) : (dirLow x o (missing x o)).card ≤ 2 := by
  have := card_missing (x := x) o
  exact two_dirLow (Cutting.IsKS.isRays' h) missing_base (missing_forces h o) (by omega)

/-! ### Comparison with the contact degree of 056aa -/

open Classical in
/-- The directed degree is at most the contact degree. -/
theorem dirDeg_le_deg {t : Finset V} {a : V} (ht : t ∈ F) (ha : a ∈ t) (aa : ⟪x v, x a⟫_ℝ ≠ 0) : dirDeg x v F t a ≤ deg x v F a := by
  refine Finset.card_le_card fun y hy => ?_
  obtain ⟨h1, h2, h3, C, hC, h4, h5⟩ := Finset.mem_filter.1 hy
  exact Finset.mem_filter.2 ⟨h1, t, ht, C, hC, h4, ha, h5, aa, h2, h3⟩

open Classical in
/-- **For nine bases a low pair in the sense of 056aa is low in the directed sense**, so `two_dirLow` contains `ActivePairs.two_low`. -/
theorem lowPairs_sub_dirLow (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hf : Forces x F v) (h9 : F.card = 9) :
    lowPairs x v F ⊆ dirLow x v F := by
  intro t ht
  obtain ⟨h1, a, ha, aa, h2⟩ := Finset.mem_filter.1 ht
  have tF := (Finset.mem_filter.1 h1).1
  exact Finset.mem_filter.2 ⟨h1, a, ha, aa, le_antisymm (h2 ▸ dirDeg_le_deg tF ha aa) (one_le_of_nine hx hF hf h9.le tF ha aa)⟩

end DirectedContacts
