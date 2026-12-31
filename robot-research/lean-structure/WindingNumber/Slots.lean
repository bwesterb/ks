import WindingNumber.Winding
import WindingNumber.Switch.Board

/-! Section 3 without geometry: groups with `m` slots of weight `1 + w`. -/

open Classical TriangleRules
set_option linter.unusedSectionVars false

namespace WindingNumber

variable {R H : Type} [Fintype R] {m : ℕ} [NeZero m] {A : SimpleGraph R} {grp : R → H} {k : R → ZMod m} {T : Finset (Finset R)}
  {Γ : Finset H} {φ : H → ℝ}

theorem val_sub (i j : ZMod m) : ((j - i).val : ℤ) = j.val - i.val + if j.val < i.val then (m : ℤ) else 0 := by
  split_ifs with h
  · have h1 : i - j ≠ 0 := by rw [sub_ne_zero]; rintro rfl; exact lt_irrefl _ h
    rw [← neg_sub i j, ZMod.neg_val, ite_eq_right h1, ZMod.val_sub h.le]
    have := ZMod.val_lt i
    rw [Nat.cast_sub (by omega), Nat.cast_sub h.le]; ring
  · rw [ZMod.val_sub (not_lt.1 h), Nat.cast_sub (not_lt.1 h)]; ring

theorem val_add_neg {i j : ZMod m} (n : i ≠ j) : ((j - i).val : ℤ) + (i - j).val = m := by
  have h1 : i - j ≠ 0 := sub_ne_zero.2 n
  rw [← neg_sub i j, ZMod.neg_val, ite_eq_right h1, Nat.cast_sub (ZMod.val_lt _).le]; ring

theorem val_pos {i j : ZMod m} (n : i ≠ j) : (1 : ℤ) ≤ (j - i).val := by
  have : (j - i).val ≠ 0 := by rw [Ne, ZMod.val_eq_zero, sub_eq_zero]; exact n.symm
  omega

/-- **The turn between joined slots** is `D + φ(b) - φ(a)` in units of `1/m` of a circle, more than 0 and less than `m - 2` units above one unit. -/
theorem slot_step (hC : Dial A grp k T Γ φ) {a b : Slot Γ m} (h : (slotGraph A grp k Γ).Adj a b) :
    slotPrice φ a b = (step Prod.snd a b : ℝ) + (φ b.1 - φ a.1) ∧ a.2 ≠ b.2 ∧ (0 : ℤ) ≤ step Prod.snd a b ∧
      turnFrac (slotAngle φ) a b ≠ 0 ∧ (a.1 ≠ b.1 → 0 < slotPrice φ a b) := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have key : a.2 ≠ b.2 ∧ -1 < (step Prod.snd a b : ℝ) + (φ b.1 - φ a.1) ∧ (step Prod.snd a b : ℝ) + (φ b.1 - φ a.1) < m - 1 ∧
      (a.1 ≠ b.1 → 0 < (step Prod.snd a b : ℝ) + (φ b.1 - φ a.1)) := by
    rcases h with ⟨e, n⟩ | ⟨n, u, w, uw, ⟨g1, k1⟩, g2, k2⟩
    · have h1 : (1 : ℝ) ≤ (b.2 - a.2).val := by exact_mod_cast val_pos n
      have h2 : ((b.2 - a.2).val : ℝ) < m := by exact_mod_cast ZMod.val_lt (b.2 - a.2)
      rw [e, sub_self, add_zero]
      unfold step; push_cast
      exact ⟨n, by linarith, by linarith, fun h => absurd rfl h⟩
    · have n' : grp u ≠ grp w := by rw [g1, g2]; exact fun h => n (Subtype.ext h)
      have h1 := hC.turn_pos u w uw n'
      have h2 := hC.turn_pos w u uw.symm n'.symm
      have p := hC.proper u w uw
      rw [k1, k2] at p
      have v : ((b.2 - a.2).val : ℝ) + (a.2 - b.2).val = m := by exact_mod_cast val_add_neg p
      unfold step at h1 h2 ⊢
      rw [g1, g2, k1, k2] at h1 h2
      push_cast at h1 h2 ⊢
      exact ⟨p, by linarith, by linarith, fun _ => by linarith⟩
  obtain ⟨n, h1, h2, h3⟩ := key
  have e : turnFrac (slotAngle φ) a b = ((step Prod.snd a b : ℝ) + (φ b.1 - φ a.1) + 1) / m := by
    unfold turnFrac slotAngle
    rw [Int.fract_eq_iff]
    refine ⟨div_nonneg (by linarith) m0.le, by rw [div_lt_one m0]; linarith, -(if b.2.val < a.2.val then 1 else 0), ?_⟩
    have v : ((b.2 - a.2).val : ℝ) = b.2.val - a.2.val + if b.2.val < a.2.val then (m : ℝ) else 0 := by
      have := val_sub a.2 b.2
      split_ifs at this ⊢ <;> exact_mod_cast this
    unfold step; push_cast
    rw [v]
    split_ifs <;> field_simp <;> ring
  have e' : slotPrice φ a b = (step Prod.snd a b : ℝ) + (φ b.1 - φ a.1) := by
    unfold slotPrice; rw [e]; field_simp; ring
  refine ⟨e', n, by have := val_pos n; unfold step; linarith, ?_, fun h => by rw [e']; exact h3 h⟩
  rw [e]; exact (div_pos (by linarith) m0).ne'

theorem slot_neighbour (hC : Dial A grp k T Γ φ) (a : Slot Γ m) : ∃ b, (slotGraph A grp k Γ).Adj a b := by
  have := Fact.mk (show 1 < m from hC.two_le)
  exact ⟨(a.1, a.2 + 1), Or.inl ⟨rfl, fun h => one_ne_zero (add_eq_left.1 h.symm)⟩⟩

/-- The weights of a set of slots, counted by the members of `T`. -/
theorem wt_sum (hC : Dial A grp k T Γ φ) (S : Finset (Slot Γ m)) :
    ∑ a ∈ S, wt grp k T a.1 a.2 = ∑ t ∈ T, {u ∈ t | ∃ h : grp u ∈ Γ, ((⟨grp u, h⟩, k u) : Slot Γ m) ∈ S}.card := by
  unfold wt times
  simp only [Finset.card_filter, Finset.sum_filter]
  have : ∀ a : Slot Γ m, (∑ u, if grp u = a.1 ∧ k u = a.2 then ∑ t ∈ T, if u ∈ t then 1 else 0 else 0) =
      ∑ t ∈ T, ∑ u ∈ t, if grp u = a.1 ∧ k u = a.2 then 1 else 0 := by
    intro a
    have : ∀ u, (if grp u = a.1 ∧ k u = a.2 then ∑ t ∈ T, if u ∈ t then 1 else 0 else 0) =
        ∑ t ∈ T, if u ∈ t then (if grp u = a.1 ∧ k u = a.2 then 1 else 0) else 0 := by
      intro u; split_ifs <;> simp
    simp only [this]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => by rw [← Finset.sum_filter]; congr 1; ext u; simp
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hg := hC.mem_base t ht u hu
  have e : ∀ a : Slot Γ m, (grp u = a.1 ∧ k u = a.2) ↔ (⟨grp u, hg⟩, k u) = a := fun a =>
    ⟨fun h => Prod.ext (Subtype.ext h.1) h.2, by rintro rfl; exact ⟨rfl, rfl⟩⟩
  simp only [e]
  rw [Finset.sum_ite_eq]
  exact if_congr ⟨fun h => ⟨hg, h⟩, fun ⟨_, h⟩ => h⟩ rfl rfl

/-- **An independent set of slots of weight `g + t` or more** has one slot `h g` in every group, the rays in these slots are pairwise not joined, and they meet every
member of `T`. -/
theorem slot_colours (hC : Dial A grp k T Γ φ) {S : Finset (Slot Γ m)} (hS : (slotGraph A grp k Γ).IsIndepSet S)
    (big : Γ.card + T.card ≤ ∑ a ∈ S, slotWeight grp k T a) :
    ∃ h : H → ZMod m, (∀ g : {g // g ∈ Γ}, (g, h g) ∈ S) ∧ (∀ u w, A.Adj u w → ¬(k u = h (grp u) ∧ k w = h (grp w))) ∧
      ∀ t ∈ T, ∃ u ∈ t, k u = h (grp u) := by
  have inj : ∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 → a = b := fun a ha b hb e => by
    by_contra n
    exact hS ha hb n (Or.inl ⟨e, fun h => n (Prod.ext e h)⟩)
  have cS : S.card = (S.image Prod.fst).card := (Finset.card_image_of_injOn fun a ha b hb e => inj a ha b hb e).symm
  have cΓ : Fintype.card {g // g ∈ Γ} = Γ.card := Fintype.card_coe Γ
  have one : ∀ t ∈ T, {u ∈ t | ∃ h : grp u ∈ Γ, ((⟨grp u, h⟩, k u) : Slot Γ m) ∈ S}.card ≤ 1 := by
    intro t ht
    refine Finset.card_le_one.2 fun u hu w hw => ?_
    obtain ⟨hu, gu, su⟩ := Finset.mem_filter.1 hu
    obtain ⟨hw, gw, sw⟩ := Finset.mem_filter.1 hw
    by_contra n
    have a := hC.cliques t ht hu hw n
    have p := hC.proper u w a
    refine hS su sw (fun h => p (congrArg Prod.snd h)) ?_
    by_cases c : grp u = grp w
    · exact Or.inl ⟨Subtype.ext c, p⟩
    · exact Or.inr ⟨fun h => c (congrArg Subtype.val h), u, w, a, ⟨rfl, rfl⟩, rfl, rfl⟩
  have e : ∑ a ∈ S, slotWeight grp k T a = S.card + ∑ a ∈ S, wt grp k T a.1 a.2 := by
    unfold slotWeight; rw [Finset.sum_add_distrib]; simp
  rw [e, wt_sum hC] at big
  have le := Finset.sum_le_sum one
  rw [Finset.sum_const, smul_eq_mul, mul_one] at le
  have cle : (S.image Prod.fst).card ≤ Γ.card := by rw [← cΓ]; exact Finset.card_le_univ _
  rcases cle.lt_or_eq with c | c
  · exfalso; omega
  -- every group contributes a slot
  have full : ∀ g : {g // g ∈ Γ}, ∃ i, (g, i) ∈ S := by
    intro g
    have : S.image Prod.fst = Finset.univ := Finset.eq_univ_of_card _ (by rw [c, cΓ])
    have hg : g ∈ S.image Prod.fst := by rw [this]; exact Finset.mem_univ g
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hg
    exact ⟨a.2, ha⟩
  choose h hh using full
  refine ⟨fun g => if q : g ∈ Γ then h ⟨g, q⟩ else 0, fun g => by dsimp only; rw [dite_eq_left g.2]; exact hh g, fun u w a ⟨e1, e2⟩ => ?_, ?_⟩
  · dsimp only at e1 e2
    have gu := hC.mem_adj u w a; have gw := hC.mem_adj w u a.symm
    rw [dite_eq_left gu] at e1; rw [dite_eq_left gw] at e2
    have p := hC.proper u w a
    have su := hh ⟨grp u, gu⟩; have sw := hh ⟨grp w, gw⟩
    have c : grp u ≠ grp w := fun c => p (by rw [e1, e2]; congr 2)
    exact hS su sw (fun h => c (congrArg (fun a : Slot Γ m => (a.1 : H)) h))
      (Or.inr ⟨fun h => c (congrArg Subtype.val h), u, w, a, ⟨rfl, e1⟩, rfl, e2⟩)
  by_contra! hc
  obtain ⟨t, ht, n⟩ := hc
  have lt : ∑ t ∈ T, {u ∈ t | ∃ h : grp u ∈ Γ, ((⟨grp u, h⟩, k u) : Slot Γ m) ∈ S}.card < ∑ t ∈ T, 1 := by
    refine Finset.sum_lt_sum one ⟨t, ht, ?_⟩
    rw [Finset.card_eq_zero.2]; · norm_num
    refine Finset.filter_eq_empty_iff.2 fun u hu ⟨g, s⟩ => n u hu ?_
    rw [dite_eq_left g]
    exact congrArg Prod.snd (inj _ s _ (hh ⟨grp u, g⟩) rfl)
  rw [Finset.sum_const, smul_eq_mul, mul_one] at lt
  omega

/-- **An independent set of slots weighs at most `g + t - 1`.** -/
theorem slot_indep (hC : Clock A grp k T Γ φ) {S : Finset (Slot Γ m)} (hS : (slotGraph A grp k Γ).IsIndepSet S) :
    ∑ a ∈ S, slotWeight grp k T a + 1 ≤ Γ.card + T.card := by
  by_contra! c
  obtain ⟨h, -, h1, h2⟩ := slot_colours hC.toDial hS (by omega)
  obtain ⟨t, ht, n⟩ := hC.stuck h h1
  obtain ⟨u, hu, e⟩ := h2 t ht
  exact n u hu e

theorem slotWeight_sum (hC : Dial A grp k T Γ φ) : ∑ a : Slot Γ m, slotWeight grp k T a = m * Γ.card + ∑ t ∈ T, t.card := by
  have := wt_sum hC Finset.univ
  unfold slotWeight
  rw [Finset.sum_add_distrib, this]
  congr 1
  · simp [ZMod.card, mul_comm]
  · refine Finset.sum_congr rfl fun t ht => ?_
    congr 1; ext u; simp only [Finset.mem_univ, exists_prop, and_true, Finset.mem_filter, and_iff_left_iff_imp]
    exact fun hu => hC.mem_base t ht u hu

/-- Price plus visits is `m` times the winding. -/
theorem slot_price_winding (φ : H → ℝ) (L : List (List (Slot Γ m))) :
    total (slotPrice φ) L + ∑ a, (ringVisits L a : ℝ) = m * (L.map (winding (slotAngle φ))).sum := by
  have e : ∑ a, (ringVisits L a : ℝ) = total (fun _ _ => (1 : ℝ)) L := by
    rw [← sum_ringVisits (fun _ => (1 : ℝ)) L]; simp
  rw [e, ← total_add]
  have : m * (L.map (winding (slotAngle φ))).sum = total (fun a b => (m : ℝ) * turnFrac (slotAngle φ) a b) L := by
    unfold total along winding along; simp only [List.sum_map_mul_left]
  rw [this]; congr 1; funext a b; unfold slotPrice; ring

/-- **Section 3**: the slots are covered to their weights `1 + w` by simple rings with total winding at most `g + t - 1`; hence price plus excess visits
is at most `∑ (m - |t|) - m`, which is `t - 4` for `m = 4` and bases of three rays. -/
theorem slot_cover (hC : Clock A grp k T Γ φ) : ∃ L : List (List (Slot Γ m)), RingCover (slotGraph A grp k Γ) (slotWeight grp k T) L ∧
    (L.map (winding (slotAngle φ))).sum + 1 ≤ Γ.card + T.card ∧
    total (slotPrice φ) L + ∑ a, ((ringVisits L a : ℝ) - slotWeight grp k T a) + m + ∑ t ∈ T, (t.card : ℝ) ≤ m * T.card := by
  have hα : ∀ a b, (slotGraph A grp k Γ).Adj a b → turnFrac (slotAngle φ) a b ≠ 0 := fun a b h => (slot_step hC.toDial h).2.2.2.1
  obtain ⟨L, h, s, h1, -, h2, h3⟩ := gallai_dual (r := slotWeight (Γ := Γ) grp k T)
    (fun u w _ => crossing_nonneg (fun a => Int.fract (slotAngle φ a)) u w) (fract_cost hα) fun a _ => slot_neighbour hC.toDial a
  have h4 := slot_indep hC (S := Finset.univ.filter fun a => 0 < s a) (by simpa using h2)
  have w1 : (L.map (winding (slotAngle φ))).sum + 1 ≤ Γ.card + T.card := by
    change total (turnFrac (slotAngle φ)) L + 1 ≤ _
    rw [total_winding, h3]; exact_mod_cast h4
  refine ⟨L, h1, w1, ?_⟩
  have e := slot_price_winding φ L
  have e2 : ∑ a : Slot Γ m, (slotWeight grp k T a : ℝ) = m * Γ.card + ∑ t ∈ T, (t.card : ℝ) := by exact_mod_cast slotWeight_sum hC.toDial
  have := mul_le_mul_of_nonneg_left w1 (Nat.cast_nonneg (α := ℝ) m)
  rw [Finset.sum_sub_distrib, e2]; linarith

/-- **The exact dual of section 3**: if every cover of the slots winds more than `g + t - 1` times, there are integers `h`, `s` with the inequalities of section 1 such that
`{s > 0}` has one slot `j g` in every group, and the rays in these slots are pairwise not joined and meet every member of `T`. -/
theorem slot_witness (hC : Dial A grp k T Γ φ) (big : ∀ L : List (List (Slot Γ m)), RingCover (slotGraph A grp k Γ) (slotWeight grp k T) L →
      (Γ.card : ℝ) + T.card - 1 < (L.map (winding (slotAngle φ))).sum) :
    ∃ (h s : Slot Γ m → ℤ) (j : H → ZMod m), IsPotential (slotGraph A grp k Γ) (crossing fun a => Int.fract (slotAngle φ a)) h s ∧
      (∀ g : {g // g ∈ Γ}, 0 < s (g, j g)) ∧
      (∀ u w, A.Adj u w → ¬(k u = j (grp u) ∧ k w = j (grp w))) ∧ ∀ t ∈ T, ∃ u ∈ t, k u = j (grp u) := by
  have hα : ∀ a b, (slotGraph A grp k Γ).Adj a b → turnFrac (slotAngle φ) a b ≠ 0 := fun a b h => (slot_step hC h).2.2.2.1
  obtain ⟨L, h, s, h1, hp, h2, h3⟩ := gallai_dual (r := slotWeight (Γ := Γ) grp k T)
    (fun u w _ => crossing_nonneg (fun a => Int.fract (slotAngle φ a)) u w) (fract_cost hα) fun a _ => slot_neighbour hC a
  have b : (Γ.card : ℝ) + T.card - 1 < total (turnFrac (slotAngle φ)) L := big L h1
  rw [total_winding, h3] at b
  have b : Γ.card + T.card ≤ ∑ a with 0 < s a, slotWeight (Γ := Γ) grp k T a := by
    have : (Γ.card : ℤ) + T.card - 1 < ((∑ a with 0 < s a, slotWeight (Γ := Γ) grp k T a : ℕ) : ℤ) := by exact_mod_cast b
    omega
  obtain ⟨j, j0, j1, j2⟩ := slot_colours hC (S := Finset.univ.filter fun a => 0 < s a) (by simpa using h2) b
  exact ⟨h, s, j, hp, fun g => (Finset.mem_filter.1 (j0 g)).2, j1, j2⟩

end WindingNumber
