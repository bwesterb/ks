import FewMarksThirty.Main

/-! # An ordinary ray with `k ≤ 1` (math-model 107y, section 2)

READ THIS.  Hypotheses of `smallK`: 087g (`LooseFull.ThirteenBases`, at least thirteen bases through 29 rays) and 057zh (`SixUntouched.LoadBound`). -/

open Classical Finset TriangleRules
open TwoThreefold (bases mul mem_bases)
open LooseFull (kk Loose Full)
open OneCut (RayCritical)
open FewMarksPair

namespace FewMarksThirty

variable {V : Type} [Fintype V] {x : V → E}

/-- Deleting a ray removes a base, so at most twelve bases on at most 29 rays are left. -/
theorem critical (hx : IsKS x) (F : Family (orthGraph x)) (H : LooseFull.ThirteenBases) : RayCritical x := by
  refine ⟨hx, fun q => ?_⟩
  let y : {w // w ≠ q} → E := fun w => x w
  have hno : ¬IsKS y := by
    intro hy
    have h1 := H y hy (by
      have : Fintype.card {w // w ≠ q} = Fintype.card V - 1 := Set.card_ne_eq q
      rcases F.order with h | h <;> omega)
    have h2 : #(bases (orthGraph y)) ≤ #{t ∈ bases (orthGraph x) | q ∉ t} := by
      refine card_le_card_of_injOn (fun t => t.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_
      · intro t ht
        rw [mem_coe] at ht
        rw [mem_coe, mem_filter]
        refine ⟨SimpleGraph.mem_cliqueFinset_iff.2 ⟨?_, by rw [card_map, LooseFull.base_card ht]⟩, ?_⟩
        · intro a ha b hb hab
          rw [mem_coe, mem_map] at ha hb
          obtain ⟨a', ha, rfl⟩ := ha
          obtain ⟨b', hb, rfl⟩ := hb
          exact ⟨hab, (LooseFull.base_adj ht ha hb fun e => hab (congrArg _ e)).2⟩
        · rw [mem_map]; rintro ⟨a, -, e⟩; exact a.2 e
      · intro s _ t _ e; exact map_injective _ e
    have h3 := card_filter_add_card_filter_not (s := bases (orthGraph x)) fun t => q ∈ t
    rw [F.thirteen, ← LooseFull.mul_eq] at h3
    have := F.once_or_twice q
    omega
  have : ∃ c : Set {w // w ≠ q}, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → inner ℝ (y v) (y w) ≠ 0) ∧
      ¬∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ inner ℝ (y u) (y v) = 0 ∧ inner ℝ (y u) (y w) = 0 ∧ inner ℝ (y v) (y w) = 0 ∧ u ∉ c ∧ v ∉ c ∧ w ∉ c := by
    by_contra hc; push Not at hc
    refine hno ⟨fun v => hx.ne_zero v, fun v w hvw => hx.not_parallel v w fun e => hvw (Subtype.ext e), fun c h1 => ?_⟩
    obtain ⟨u, v, w, h⟩ := hc c h1
    exact ⟨u, v, w, h⟩
  obtain ⟨c, h1, h2⟩ := this
  refine ⟨Subtype.val '' c, ?_, ?_, ?_⟩
  · rintro ⟨w, -, e⟩; exact w.2 e
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hvw
    exact h1 v hv w hw (fun e => hvw.1 (congrArg _ e)) hvw.2
  · intro t ht hq
    by_contra hno
    push Not at hno
    obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := card_eq_three.1 (LooseFull.base_card (G := orthGraph x) ht)
    have ma : a ∈ ({a, b, d} : Finset V) := by simp
    have mb : b ∈ ({a, b, d} : Finset V) := by simp
    have md : d ∈ ({a, b, d} : Finset V) := by simp
    refine h2 ⟨⟨a, fun e => hq (e ▸ ma)⟩, ⟨b, fun e => hq (e ▸ mb)⟩, ⟨d, fun e => hq (e ▸ md)⟩,
      fun e => ab (congrArg Subtype.val e), fun e => ad (congrArg Subtype.val e),
      fun e => bd (congrArg Subtype.val e), (LooseFull.base_adj ht ma mb ab).2, (LooseFull.base_adj ht ma md ad).2,
      (LooseFull.base_adj ht mb md bd).2, fun m => hno a ma ⟨_, m, rfl⟩, fun m => hno b mb ⟨_, m, rfl⟩,
      fun m => hno d md ⟨_, m, rfl⟩⟩

/-- **From 046f, section 1**: an ordinary ray with `k ≤ 1` has no ordinary neighbour at all. -/
theorem no_ordinary (F : Family (orthGraph x)) (hc : RayCritical x) {v : V} (v2 : mul (orthGraph x) v = 2) (k1 : kk (orthGraph x) v ≤ 1) : ∀ y, mul (orthGraph x) y = 2 → ¬(orthGraph x).Adj v y := by
  intro y y2 vy
  set G := orthGraph x
  have cb := fun {t} (ht : t ∈ bases G) => (mem_bases.1 ht).1
  -- two different neighbours in bases without `v` would give `k ≥ 2`
  have two : ∀ s ∈ bases G, ∀ t ∈ bases G, v ∉ s → v ∉ t → ∀ a ∈ s, ∀ b ∈ t, G.Adj v a → G.Adj v b → s = t ∧ a = b := fun s hs t ht vs vt a ha b hb va vb => by
    have e : s = t := card_le_one.1 k1 s (mem_filter.2 ⟨hs, vs, a, ha, va⟩) t (mem_filter.2 ⟨ht, vt, b, hb, vb⟩)
    refine ⟨e, ?_⟩; subst e
    by_contra n; exact vs (F.close hs ha hb n va vb)
  obtain ⟨S₁, S₂, ne, hS⟩ := card_eq_two.1 (show #{t ∈ bases G | y ∈ t} = 2 from y2)
  have h1 := mem_filter.1 (hS ▸ mem_insert_self S₁ {S₂} : S₁ ∈ ({t ∈ bases G | y ∈ t} : Finset _))
  have h2 := mem_filter.1 (hS ▸ mem_insert_of_mem (mem_singleton_self S₂) : S₂ ∈ ({t ∈ bases G | y ∈ t} : Finset _))
  have eqb : ∀ s ∈ bases G, ∀ t ∈ bases G, v ∈ s → y ∈ s → v ∈ t → y ∈ t → s = t := fun s hs t ht a b c d => by
    have sub : ∀ s ∈ bases G, ∀ t ∈ bases G, v ∈ s → y ∈ s → v ∈ t → y ∈ t → s ⊆ t := fun s hs t ht xs ws xt wt u hu => by
      by_cases e1 : u = v
      · exact e1 ▸ xt
      by_cases e2 : u = y
      · exact e2 ▸ wt
      exact F.close ht xt wt vy.ne (cb hs u hu v xs e1) (cb hs u hu y ws e2)
    exact Subset.antisymm (sub s hs t ht a b c d) (sub t ht s hs c d a b)
  -- `S` contains `v` and `y`, `T₀` is the other base of `y`
  obtain ⟨S, Sb, vS, yS, T₀, T₀b, vT₀, yT₀⟩ : ∃ S ∈ bases G, v ∈ S ∧ y ∈ S ∧ ∃ T ∈ bases G, v ∉ T ∧ y ∈ T := by
    by_cases a : v ∈ S₁
    · exact ⟨S₁, h1.1, a, h1.2, S₂, h2.1, fun b => ne (eqb _ h1.1 _ h2.1 a h1.2 b h2.2), h2.2⟩
    by_cases b : v ∈ S₂
    · exact ⟨S₂, h2.1, b, h2.2, S₁, h1.1, a, h1.2⟩
    exact absurd (two _ h1.1 _ h2.1 a b y h1.2 y h2.2 vy vy).1 ne
  -- every base of another neighbour contains `v`
  have inv : ∀ w, G.Adj v w → w ≠ y → ∀ t ∈ bases G, w ∈ t → v ∈ t := fun w vw wy t ht wt => by
    by_contra k; exact wy (two t ht T₀ T₀b k vT₀ w wt y yT₀ vw vy).2
  have : 0 < #((S.erase v).erase y) := by rw [card_erase_of_mem (mem_erase.2 ⟨vy.ne', yS⟩), card_erase_of_mem vS, (mem_bases.1 Sb).2]; omega
  obtain ⟨a, ha⟩ := card_pos.1 this
  simp only [mem_erase] at ha
  have va : G.Adj v a := cb Sb v vS a ha.2.2 (Ne.symm ha.2.1)
  have aS : ∀ t ∈ bases G, a ∈ t → t = S := fun t ht at' => by
    have vt := inv a va ha.1 t ht at'
    refine Subset.antisymm (fun u hu => ?_) (fun u hu => ?_)
    · by_cases e1 : u = v
      · exact e1 ▸ vS
      by_cases e2 : u = a
      · exact e2 ▸ ha.2.2
      exact F.close Sb vS ha.2.2 va.ne (cb ht u hu v vt e1) (cb ht u hu a at' e2)
    · by_cases e1 : u = v
      · exact e1 ▸ vt
      by_cases e2 : u = a
      · exact e2 ▸ at'
      exact F.close ht vt at' va.ne (cb Sb u hu v vS e1) (cb Sb u hu a ha.2.2 e2)
  obtain ⟨c, ac, ci, cm⟩ := hc.needed a
  have full : ∀ c : Set V, (∀ a ∈ c, ∀ b ∈ c, ¬G.Adj a b) → (∀ s ∈ bases G, ∃ a ∈ s, a ∈ c) → False := fun c h1 h2 => by
    obtain ⟨p, q, r, hb, n1, n2, n3⟩ := OneFailure.noColouring_of_ks hc.ks c h1
    obtain ⟨a, ha, hac⟩ := h2 _ (base_of hb.1 hb.2.1 hb.2.2)
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    exacts [n1 hac, n2 hac, n3 hac]
  have missS : ∀ u ∈ S, u ∉ c := fun u hu uc => full c ci fun s hs => by
    by_cases as : a ∈ s
    · rw [aS s hs as]; exact ⟨u, hu, uc⟩
    · exact cm s hs as
  refine full (insert v {u | u ∈ c ∧ ¬G.Adj v u}) ?_ fun s hs => ?_
  · rintro p (rfl | hp) q (rfl | hq) k
    exacts [k.ne rfl, hq.2 k, hp.2 k.symm, ci p hp.1 q hq.1 k]
  · by_cases vs : v ∈ s
    · exact ⟨v, vs, Or.inl rfl⟩
    have as : a ∉ s := fun k => vs (inv a va ha.1 s hs k)
    obtain ⟨u, us, uc⟩ := cm s hs as
    refine ⟨u, us, Or.inr ⟨uc, fun k => ?_⟩⟩
    by_cases uy : u = y
    · exact missS y yS (uy ▸ uc)
    · exact vs (inv u k uy s hs us)

theorem sumB (p : V → Prop) : ∑ w, I (p w) = #{w | p w} := by rw [card_filter]; push_cast; rfl

/-- **Section 2.** -/
theorem smallK (H : LooseFull.ThirteenBases) (P : SixUntouched.LoadBound) : SmallK := by
  intro V _ x hx F h30 ⟨v, v2, k1⟩
  have hc := critical hx F H
  have no := no_ordinary F hc v2 k1
  by_contra bad
  push Not at bad
  set G := orthGraph x
  have o9 : #{v : V | mul G v = 2} = 9 := by have := F.order_eq; omega
  have k5 : ∀ y, mul G y = 2 → kk G y ≤ 5 := fun y y2 => by
    have a := P x hx h30.le y
    have sq : TwoThreefold.NoSquare (orthGraph x) := fun a b c d ac bd h1 h2 h3 h4 => bd (F.unique a c b d ac h1 h2.symm h4.symm h3)
    have b : TwoThreefold.load (orthGraph x) y = kk G y := by
      rw [TwoThreefold.load_eq sq]; unfold kk TwoThreefold.touched; rw [filter_filter]; congr 1
      exact filter_congr fun t _ => and_comm
    have th : #(bases (orthGraph x)) = 13 := F.thirteen
    have y2' : mul (orthGraph x) y = 2 := y2
    omega
  -- the eight others
  have oth : ∀ y, mul G y = 2 → y ≠ v → kk G v = 1 ∧ kk G y = 5 ∧ ∀ z, G.Adj v z → ¬G.Adj y z := fun y y2 yv => by
    have c : Compatible G v y := ⟨yv.symm, v2, y2, no y y2⟩
    have m := bad v y c
    have f := F.marks_add c.1 c.2.2.2
    have := k5 y y2
    refine ⟨by omega, by omega, fun z h1 h2 => ?_⟩
    have g := F.marks_common c.1 c.2.2.2 h1 h2
    rcases F.once_or_twice z with q | q <;> omega
  set Y : Finset V := ({v | mul G v = 2} : Finset V).erase v with hY
  have Y8 : #Y = 8 := by rw [hY, card_erase_of_mem (s := ({v | mul G v = 2} : Finset V)) (a := v) (mem_filter.2 ⟨mem_univ _, v2⟩), o9]
  have mY : ∀ y ∈ Y, mul G y = 2 ∧ y ≠ v := fun y hy => ⟨(mem_filter.1 (mem_erase.1 hy).2).2, (mem_erase.1 hy).1⟩
  have k1' : kk G v = 1 := by
    obtain ⟨y, hy⟩ := card_pos.1 (show 0 < #Y by omega); exact (oth y (mY y hy).1 (mY y hy).2).1
  let a : V → ℕ := fun w => #{y ∈ Y | G.Adj w y}
  have s1 : ∑ w, (mul G w : ℤ) * a w = 72 := by
    have e : ∀ w, (mul G w : ℤ) * a w = ∑ y ∈ Y, ((if G.Adj y w then mul G w else 0 : ℕ) : ℤ) := fun w => by
      simp only [a]; rw [card_filter]; push_cast; rw [mul_sum]
      exact sum_congr rfl fun y _ => by rw [G.adj_comm w y]; split_ifs <;> simp
    simp only [e]; rw [sum_comm]
    have e2 : ∀ y ∈ Y, ∑ w, ((if G.Adj y w then mul G w else 0 : ℕ) : ℤ) = 9 := fun y hy => by
      have := F.nbr_sum y
      rw [(mY y hy).1, (oth y (mY y hy).1 (mY y hy).2).2.1] at this; exact_mod_cast this
    rw [sum_congr rfl e2, sum_const, Y8]; norm_num
  have s2 : ∑ w, ((a w : ℤ) * a w - a w) ≤ 56 := by
    have e : ∀ w, (a w : ℤ) * a w - a w = ∑ p, ∑ q, I (p ∈ ({y ∈ Y | G.Adj w y} : Finset V) ∧ q ∈ ({y ∈ Y | G.Adj w y} : Finset V) ∧ p ≠ q) := fun w => (off_diag _).symm
    have e8 : (56 : ℤ) = ∑ p, ∑ q, I (p ∈ Y ∧ q ∈ Y ∧ p ≠ q) := by rw [off_diag, Y8]; norm_num
    have sw : ∀ f : V → V → V → ℤ, ∑ v, ∑ x, ∑ y, f v x y = ∑ x, ∑ y, ∑ v, f v x y := fun f => by rw [sum_comm]; exact sum_congr rfl fun x _ => sum_comm
    simp only [e]; rw [sw, e8]
    refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
    by_cases h : p ∈ Y ∧ q ∈ Y ∧ p ≠ q
    · rw [sumB fun w => p ∈ ({y ∈ Y | G.Adj w y} : Finset V) ∧ q ∈ ({y ∈ Y | G.Adj w y} : Finset V) ∧ p ≠ q]
      simp only [I]; rw [ite_eq_left h]
      exact_mod_cast card_le_one.2 fun w hw w' hw' => by
        simp only [mem_filter, mem_univ, true_and] at hw hw'
        exact F.unique p q w w' h.2.2 hw.1.2.symm hw.2.1.2.symm hw'.1.2.symm hw'.2.1.2.symm
    · rw [sum_eq_zero fun w _ => by simp only [I, mem_filter]; rw [ite_eq_right]; exact fun k => h ⟨k.1.1, k.2.1.1, k.2.2⟩]
      simp [I, h]
  -- the neighbours of `v` are private and have none of the eight as a neighbour
  have degv : ∑ w, I (G.Adj v w) = 5 := by
    have := F.nbr_sum v
    rw [v2, k1'] at this
    have q : ∑ w, ((if G.Adj v w then mul G w else 0 : ℕ) : ℤ) = 5 := by exact_mod_cast this
    rw [← q]; refine sum_congr rfl fun w _ => ?_
    by_cases h : G.Adj v w
    · have : mul G w = 1 := (F.once_or_twice w).resolve_right fun k => no w k h
      simp [I, h, this]
    · simp [I, h]
  have low : ∑ w, (2 * ((mul G w : ℤ) * a w) - (2 + 4 * I (w ∈ Y)) + 2 * I (G.Adj v w) + 2 * I (w = v)) ≤ ∑ w, ((a w : ℤ) * a w - a w) := sum_le_sum fun w _ => by
    by_cases wv : w = v
    · have a0 : a w = 0 := by
        simp only [a]; rw [card_eq_zero, filter_eq_empty_iff, wv]; exact fun y hy => no y (mY y hy).1
      have n1 : w ∉ Y := fun h => (mY w h).2 wv
      have n2 : ¬G.Adj v w := fun h => h.ne wv.symm
      have i1 : I (w ∈ Y) = 0 := ite_eq_right n1
      have i2 : I (G.Adj v w) = 0 := ite_eq_right n2
      have i3 : I (w = v) = 1 := ite_eq_left wv
      rw [a0, i1, i2, i3]; norm_num
    by_cases vw : G.Adj v w
    · have a0 : a w = 0 := by
        simp only [a]; rw [card_eq_zero, filter_eq_empty_iff]; exact fun y hy k => (oth y (mY y hy).1 (mY y hy).2).2.2 w vw k.symm
      have n1 : w ∉ Y := fun h => no w (mY w h).1 vw
      simp only [a0, I, n1, vw, wv, if_true, if_false]; norm_num
    rcases F.once_or_twice w with m | m
    · have n1 : w ∉ Y := fun h => by have := (mY w h).1; omega
      simp only [I, n1, vw, wv, if_false, m]
      generalize a w = b
      rcases b with _ | _ | b <;> push_cast <;> nlinarith
    · have n1 : w ∈ Y := mem_erase.2 ⟨wv, mem_filter.2 ⟨mem_univ _, m⟩⟩
      simp only [I, n1, vw, wv, if_true, if_false, m]
      generalize a w = b
      rcases b with _ | _ | _ | b <;> push_cast <;> nlinarith
  rw [sum_sub_distrib] at s2
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at low
  rw [s1, degv, sumI] at low
  have sY : ∑ w, I (w ∈ Y) = 8 := by rw [sumB fun w => w ∈ Y]; simp [Y8]
  rw [sY] at low
  simp only [sum_const, card_univ, h30] at low
  norm_num at low; omega

end FewMarksThirty
