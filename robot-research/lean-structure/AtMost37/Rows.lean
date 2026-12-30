import AtMost37.Counting

/-!
# The two rows that remain

`rows`: with 38 extra pairs there are only two possible lists of types.  `rowC`: 22 pairs of a wing and a loose
ray, 8 of two wings.  `rowB`: 24 and 6.  Both are impossible.
-/

namespace AtMost37

open Classical TriangleRules
open EndPrices
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {e : P ≃ V}

/-- If three types already account for all of `S`, there are no others. -/
theorem three_types {S : Finset P} {t1 t2 t3 : ℕ × ℕ} (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
    (hc : cnt G e S t1.1 t1.2 + cnt G e S t2.1 t2.2 + cnt G e S t3.1 t3.2 = S.card) :
    ∀ v ∈ S, (m G e v, q G e v) = t1 ∨ (m G e v, q G e v) = t2 ∨ (m G e v, q G e v) = t3 := by
  unfold cnt at hc
  generalize hg : (fun v => (m G e v, q G e v)) = g
  have hg' : ∀ v, (m G e v, q G e v) = g v := fun v => congrFun hg v
  simp only [hg'] at hc ⊢
  have d1 : Disjoint (S.filter fun v => g v = t1) (S.filter fun v => g v = t2) :=
    Finset.disjoint_filter.2 fun v _ a b => h12 (a.symm.trans b)
  have d2 : Disjoint ((S.filter fun v => g v = t1) ∪ (S.filter fun v => g v = t2)) (S.filter fun v => g v = t3) := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.2 fun v _ a b => h13 (a.symm.trans b),
      Finset.disjoint_filter.2 fun v _ a b => h23 (a.symm.trans b)⟩
  have e1 := Finset.card_union_of_disjoint d2
  rw [Finset.card_union_of_disjoint d1] at e1
  have e2 : ((S.filter fun v => g v = t1) ∪ (S.filter fun v => g v = t2)) ∪ (S.filter fun v => g v = t3) = S := by
    refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by rw [e1]; exact le_of_eq (by exact_mod_cast hc.symm))
    simp only [Finset.mem_union, Finset.mem_filter] at hv
    tauto
  intro v hv
  rw [← e2] at hv
  simp only [Finset.mem_union, Finset.mem_filter] at hv
  tauto

attribute [local irreducible] m q k d n D XX cnt Ws Cs Ls Wi Lo

/-- The common part of the two rows. -/
structure Common (G : SimpleGraph V) (e : P ≃ V) : Prop where
  centre : ∀ i, q G e (.c i) = 1 ∧ d G e (.c i) Ws + d G e (.c i) Ls = 1
  wing : ∀ v ∈ Ws, (m G e v = 2 ∧ q G e v = 0) ∨ (m G e v = 2 ∧ q G e v = 1) ∨ (m G e v = 3 ∧ q G e v = 0)
  four : (lowW G e).card = 4
  tight : D G e Ws Ls + 2 * D G e Cs Ls = 24
  exact2 : D G e Ws Ws = 2 * D G e (lowW G e) Ws

section
variable (h : Layout G e)
include h

theorem low_iff {v : P} (hC : Common G e) : v ∈ lowW G e ↔ v ∈ Ws ∧ m G e v = 2 ∧ q G e v = 0 := by
  unfold lowW
  rw [Finset.mem_filter]
  refine and_congr_right fun hv => ?_
  rw [kW h hv]
  have := hC.wing v hv
  omega

/-- **Only two rows remain.** -/
theorem rows (hE : 38 ≤ numExtra G) : Common G e ∧
    ((D G e Cs Ls = 1 ∧ XX G e = 0) ∨
      (D G e Cs Ls = 0 ∧ XX G e = 2 ∧ ∃ u ∈ Ls, m G e u = 4 ∧ q G e u = 0)) := by
  obtain ⟨CC, WW, LL, hc, h1, h2, h3⟩ := counts h hE
  have z0 : ∀ S a b, 0 ≤ cnt G e S a b := fun S a b => by unfold cnt; positivity
  have no : cnt G e Cs 2 2 = 0 := by
    by_contra hne
    have pos : 1 ≤ cnt G e Cs 2 2 := by have := z0 Cs 2 2; omega
    obtain ⟨v, hv, -, hq⟩ := of_cnt_pos pos
    obtain ⟨i, rfl⟩ : ∃ i, v = .c i := by
      have key : ∀ v ∈ Cs, ∃ i, v = .c i := by decide +kernel
      exact key v hv
    refine with_two hc pos ?_ ?_
    · by_contra hw
      obtain ⟨w, hw, -, hq'⟩ := of_cnt_pos (show 1 ≤ cnt G e Ws 2 2 by have := z0 Ws 2 2; omega)
      exact no_both h hq.ge hw hq'.ge
    · by_cases hm : ∀ w ∈ Wi i, 2 ≤ m G e w
      · have := two_low h hq.ge hm
        have := z0 Ws 0 0
        have := z0 Ws 1 0
        have := z0 Ws 1 1
        omega
      · push Not at hm
        obtain ⟨w, hw, hm⟩ := hm
        have hw' := Wi_sub i hw
        have hle := q_le_m (G := G) (e := e) w
        have a0 := z0 Ws 0 0
        have a1 := z0 Ws 1 0
        have a2 := z0 Ws 1 1
        have : 1 ≤ cnt G e Ws 0 0 ∨ 1 ≤ cnt G e Ws 1 0 ∨ 1 ≤ cnt G e Ws 1 1 := by
          rcases (by omega : (m G e w = 0 ∧ q G e w = 0) ∨ (m G e w = 1 ∧ q G e w = 0) ∨ (m G e w = 1 ∧ q G e w = 1)) with
            x | x | x
          · exact Or.inl (cnt_pos hw' x.1 x.2)
          · exact Or.inr (Or.inl (cnt_pos hw' x.1 x.2))
          · exact Or.inr (Or.inr (cnt_pos hw' x.1 x.2))
        omega
  obtain ⟨⟨r1, r2, r3, r4, r5, r6⟩, r⟩ := without_two hc no
  have hcen : ∀ v ∈ Cs, m G e v = 2 ∧ q G e v = 1 := by
    have := three_types (G := G) (e := e) (S := Cs) (t1 := (2, 1)) (t2 := (2, 2)) (t3 := (0, 0)) (by decide)
      (by decide) (by decide) (by
        have := hc.nC
        have := z0 Cs 0 0; have := z0 Cs 1 0; have := z0 Cs 1 1; have := z0 Cs 2 0; have := z0 Cs 3 0
        have := z0 Cs 3 1; have := z0 Cs 3 2; have := z0 Cs 3 3; have := z0 Cs 4 0; have := z0 Cs 4 1
        have := z0 Cs 4 2; have := z0 Cs 5 0; have := z0 Cs 5 1; have := z0 Cs 6 0
        rw [card_Cs]; push_cast; linarith)
    intro v hv
    have z : cnt G e Cs 0 0 = 0 := by
      have := hc.nC
      have := z0 Cs 0 0; have := z0 Cs 1 0; have := z0 Cs 1 1; have := z0 Cs 2 0; have := z0 Cs 3 0
      have := z0 Cs 3 1; have := z0 Cs 3 2; have := z0 Cs 3 3; have := z0 Cs 4 0; have := z0 Cs 4 1
      have := z0 Cs 4 2; have := z0 Cs 5 0; have := z0 Cs 5 1; have := z0 Cs 6 0
      linarith
    rcases this v hv with x | x | x <;> rw [Prod.mk.injEq] at x
    · exact x
    · have := cnt_pos hv x.1 x.2; omega
    · have := cnt_pos hv x.1 x.2; omega
  have hw := three_types (G := G) (e := e) (S := Ws) (t1 := (2, 0)) (t2 := (2, 1)) (t3 := (3, 0)) (by decide)
      (by decide) (by decide) (by rw [card_Ws]; push_cast; rcases r with r | r <;> linarith [r.1, r.2.1])
  simp only [Prod.mk.injEq] at hw
  have qW : (D G e Cs Ws : ℤ) = cnt G e Ws 2 1 := by
    rw [← sum_q]
    unfold cnt
    rw [Finset.card_filter]
    congr 1
    refine Finset.sum_congr rfl fun v hv => ?_
    simp only [Prod.mk.injEq]
    have := hw v hv
    split_ifs <;> omega
  have centre : ∀ i, q G e (.c i) = 1 ∧ d G e (.c i) Ws + d G e (.c i) Ls = 1 := fun i => by
    have a1 := hcen (.c i) (by simp [mem_Cs, isC])
    have a2 := m_eq (G := G) (e := e) (.c i)
    omega
  have cs : D G e Cs Ws + D G e Cs Ls = 4 := by
    rw [← sum_d, ← sum_d, ← Finset.sum_add_distrib, sum_Cs]
    simp only [fun i => (centre i).2]
    simp
  have low4 : ((lowW G e).card : ℤ) = cnt G e Ws 2 0 := by
    unfold cnt lowW
    congr 2
    ext v
    simp only [Finset.mem_filter, Prod.mk.injEq]
    refine and_congr_right fun hv => ?_
    rw [kW h hv]
    have := hw v hv
    omega
  have lowd : D G e (lowW G e) Ws + XX G e = 8 := by
    unfold XX
    rw [← sum_d, ← sum_d, ← Finset.sum_add_distrib]
    have : ∀ v ∈ lowW G e, d G e v Ws + d G e v Ls = 2 := by
      intro v hv
      unfold lowW at hv
      obtain ⟨hv, hk⟩ := Finset.mem_filter.1 hv
      rw [kW h hv] at hk
      have := hw v hv
      have := m_eq (G := G) (e := e) v
      omega
    rw [Finset.sum_congr rfl this, Finset.sum_const]
    have : (lowW G e).card = 4 := by omega
    rw [this]; rfl
  have wl := ww_low h
  refine ⟨⟨centre, hw, by omega, ?_, ?_⟩, ?_⟩
  · rcases r with ⟨a, -, -, b, c⟩ | ⟨a, -, -, b, c⟩ <;> omega
  · rcases r with ⟨a, -, -, b, c⟩ | ⟨a, -, x, b, c⟩
    · omega
    · have := hc.hneed
      have := z0 Ls 4 1; have := z0 Ls 5 0; have := z0 Ls 5 1; have := z0 Ls 6 0
      omega
  · rcases r with ⟨a, -, -, b, c⟩ | ⟨a, -, x, b, c⟩
    · left; omega
    · right
      have := hc.hneed
      have := z0 Ls 4 1; have := z0 Ls 5 0; have := z0 Ls 5 1; have := z0 Ls 6 0
      refine ⟨by omega, by omega, of_cnt_pos (by omega)⟩

/-! ### The centres in pairs -/

/-- Every centre is at a right angle to exactly one other: `s` is the pairing. -/
theorem pairing (hC : Common G e) : ∃ s : Fin 4 → Fin 4, (∀ i, s i ≠ i) ∧ (∀ i, s (s i) = i) ∧
    ∀ i, R G e (.c i) (.c (s i)) := by
  have hex : ∀ i, ∃ j, R G e (.c i) (.c j) := fun i => by
    have : 0 < d G e (.c i) Cs := by rw [← q_eq, (hC.centre i).1]; exact one_pos
    obtain ⟨u, hu, r⟩ := d_pos this
    obtain ⟨j, rfl⟩ : ∃ i, u = .c i := by
      have key : ∀ v ∈ Cs, ∃ i, v = .c i := by decide +kernel
      exact key u hu
    exact ⟨j, r⟩
  choose s hs using hex
  have uniq : ∀ i j k, R G e (.c i) (.c j) → R G e (.c i) (.c k) → j = k := by
    intro i j k h1 h2
    by_contra hjk
    have : 2 ≤ q G e (.c i) := by
      unfold q
      have := Finset.sum_le_sum_of_subset (f := fun x => n G e (.c i) (.c x)) (Finset.subset_univ {j, k})
      rw [Finset.sum_pair hjk] at this
      simp only [n_one h1, n_one h2] at this
      exact this
    have := (hC.centre i).1
    omega
  exact ⟨s, fun i x => (hs i).ne (by rw [x]), fun i => uniq _ _ _ (hs (s i)) (hs i).symm, hs⟩

omit h in
theorem split4 : ∀ s : Fin 4 → Fin 4, (∀ i, s i ≠ i) → (∀ i, s (s i) = i) → ∀ i k, k ≠ i → k ≠ s i →
    ∀ x, x = i ∨ x = s i ∨ x = k ∨ x = s k := by decide +kernel

omit h in
theorem sum4 {s : Fin 4 → Fin 4} (h1 : ∀ i, s i ≠ i) (h2 : ∀ i, s (s i) = i) {i k : Fin 4} (ki : k ≠ i)
    (ks : k ≠ s i) (f : Fin 4 → ℕ) : ∑ x, f x = f i + (f (s i) + (f k + f (s k))) := by
  have a1 : s k ≠ i := fun x => ks (by rw [← x, h2])
  have a2 : s k ≠ s i := fun x => ki (by rw [← h2 k, x, h2])
  have : (Finset.univ : Finset (Fin 4)) = {i, s i, k, s k} := by
    ext x; simpa using split4 s h1 h2 i k ki ks x
  rw [this, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simpa using (h1 k).symm
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ks.symm, a2.symm⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨(h1 i).symm, ki.symm, a1.symm⟩

/-- Every bow-tie has all possible right angles with the loose bases. -/
theorem tight_tie (hC : Common G e) (i : Fin 4) (j : Fin 3) :
    D G e (Wi i) (Lo j) + 2 * d G e (.c i) (Lo j) = 2 := by
  have h0 := hC.tight
  have e1 : D G e Cs Ls = ∑ i, ∑ j, d G e (.c i) (Lo j) := by
    rw [← sum_d, sum_Cs]; exact Finset.sum_congr rfl fun i _ => d_Ls _
  have e2 : D G e Ws Ls = ∑ i, ∑ j, D G e (Wi i) (Lo j) := by
    rw [← sum_d, sum_Ws]; exact Finset.sum_congr rfl fun i _ => by rw [sum_d, D_sum_right _ _ _ d_Ls]
  rw [e1, e2, Finset.mul_sum, ← Finset.sum_add_distrib] at h0
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib] at h0
  have h1 : ∑ i : Fin 4, ∑ j : Fin 3, 2 = 24 := by simp
  have h2 := (Finset.sum_eq_sum_iff_of_le (fun i _ => Finset.sum_le_sum fun j _ => D_tie_lo h i j)).1 (h0.trans h1.symm)
    i (Finset.mem_univ _)
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ => D_tie_lo h i j)).1 h2 j (Finset.mem_univ _)

/-- If the count of low ends is exact, every extra pair of wings has exactly one low wing. -/
theorem ww_exact (hx : D G e Ws Ws = 2 * D G e (lowW G e) Ws) : ∀ v ∈ Ws, ∀ u ∈ Ws,
    n G e v u = (if v ∈ lowW G e then n G e v u else 0) + (if u ∈ lowW G e then n G e v u else 0) := by
  have mem : ∀ v ∈ Ws, (v ∈ lowW G e ↔ k G e v ≤ 3) := fun v hv => by
    unfold lowW; rw [Finset.mem_filter]; exact and_iff_right hv
  have h1 : D G e (lowW G e) Ws = ∑ v ∈ Ws, ∑ u ∈ Ws, if v ∈ lowW G e then n G e v u else 0 := by
    have : D G e (lowW G e) Ws = ∑ v ∈ Ws, if v ∈ lowW G e then d G e v Ws else 0 := by
      rw [← sum_d]
      conv_lhs => unfold lowW
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun v hv => if_congr (mem v hv).symm rfl rfl
    rw [this]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp [d]
  have h2 : D G e (lowW G e) Ws = ∑ v ∈ Ws, ∑ u ∈ Ws, if u ∈ lowW G e then n G e v u else 0 := by
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by rw [n_symm]
  have le : ∀ v ∈ Ws, ∀ u ∈ Ws, n G e v u ≤ (if v ∈ lowW G e then n G e v u else 0) +
      (if u ∈ lowW G e then n G e v u else 0) := by
    intro v hv u hu
    by_cases r : R G e v u
    · have := r.k_le h
      by_cases x : k G e v ≤ 3
      · rw [if_pos ((mem v hv).2 x)]; omega
      · rw [if_pos ((mem u hu).2 (by omega))]; omega
    · simp [n_zero r]
  have tot : ∑ v ∈ Ws, ∑ u ∈ Ws, n G e v u = ∑ v ∈ Ws, ∑ u ∈ Ws, ((if v ∈ lowW G e then n G e v u else 0) +
      (if u ∈ lowW G e then n G e v u else 0)) := by
    simp only [Finset.sum_add_distrib]
    rw [← h1, ← h2, ← two_mul, ← hx, sum_n]
  intro v hv u hu
  exact (Finset.sum_eq_sum_iff_of_le (le v hv)).1
    ((Finset.sum_eq_sum_iff_of_le fun v hv => Finset.sum_le_sum (le v hv)).1 tot v hv) u hu

/-! ### Row C -/

theorem rowC (hC : Common G e) (h1 : D G e Cs Ls = 1) (h2 : XX G e = 0) : False := by
  obtain ⟨s, s1, s2, sR⟩ := pairing h hC
  let l : Fin 4 → ℕ := fun i => ((Wi i).filter fun v => v ∈ lowW G e).card
  let I : Fin 4 → ℕ := fun i => ∑ v ∈ Wi i, q G e v
  let c : Fin 4 → ℕ := fun i => d G e (.c i) Ls
  -- the low wings
  have lsum : ∑ i, l i = 4 := by
    refine Eq.trans ?_ hC.four
    have : (lowW G e).card = ∑ v ∈ Ws, if v ∈ lowW G e then 1 else 0 := by
      rw [← Finset.card_filter]
      congr 1
      ext v
      simp only [Finset.mem_filter, lowW]
      tauto
    rw [this, sum_Ws]
    exact Finset.sum_congr rfl fun i _ => Finset.card_filter _ _
  have lowL : ∀ v ∈ lowW G e, d G e v Ls = 0 := by
    intro v hv
    unfold XX at h2
    rw [← sum_d] at h2
    exact Finset.sum_eq_zero_iff.1 h2 v hv
  have csum : ∑ i, c i = 1 := by rw [← h1, ← sum_d, sum_Cs]
  -- the sums over one bow-tie
  have msum : ∀ i, I i + D G e (Wi i) Ws + D G e (Wi i) Ls + l i + I i = 12 := by
    intro i
    have : ∀ v ∈ Wi i, (q G e v + d G e v Ws + d G e v Ls) + (if v ∈ lowW G e then 1 else 0) + q G e v = 3 := by
      intro v hv
      have a1 := hC.wing v (Wi_sub i hv)
      have a2 := low_iff h (v := v) hC
      have a3 := m_eq (G := G) (e := e) v
      have a4 := Wi_sub i hv
      split_ifs with x
      · have := a2.1 x; omega
      · have : ¬(m G e v = 2 ∧ q G e v = 0) := fun y => x (a2.2 ⟨a4, y⟩)
        omega
    have t := Finset.sum_congr (rfl : Wi i = Wi i) this
    rw [Finset.sum_const, card_Wi] at t
    simp only [Finset.sum_add_distrib, sum_d, ← Finset.card_filter] at t
    exact t
  have wl : ∀ i, D G e (Wi i) Ls + 2 * c i = 6 := by
    intro i
    have a0 := tight_tie h hC i 0
    have a1 := tight_tie h hC i 1
    have a2 := tight_tie h hC i 2
    have e1 : D G e (Wi i) Ls = ∑ j, D G e (Wi i) (Lo j) := D_sum_right _ _ _ d_Ls
    have e2 : c i = ∑ j, d G e (.c i) (Lo j) := d_Ls _
    rw [Fin.sum_univ_three] at e1 e2
    omega
  -- two wings
  have eqv : ∀ v ∈ Ws, ∀ u ∈ Ws, n G e v u = (if v ∈ lowW G e then n G e v u else 0) +
      (if u ∈ lowW G e then n G e v u else 0) := ww_exact h hC.exact2
  have low1 : ∀ i k, k ≠ i → k ≠ s i → ∀ v ∈ Wi i, v ∈ lowW G e → d G e v (Wi k) = 1 := by
    intro i k ki ks v hv hl
    have a1 := (low_iff h hC).1 hl
    have a2 := m_eq (G := G) (e := e) v
    rw [lowL v hl, d_Ws, sum4 s1 s2 ki ks, (own_tie h (Finset.mem_insert_of_mem hv)).2, (no_tie h (sR i) hv).2] at a2
    have a3 := d_tie h v k
    have a4 := d_tie h v (s k)
    omega
  have ww : ∀ i k, k ≠ i → k ≠ s i → D G e (Wi i) (Wi k) = l i + l k := by
    intro i k ki ks
    have ik : i ≠ s k := fun x => ks (by rw [x, s2])
    have e1 : D G e (Wi i) (Wi k) = ∑ v ∈ Wi i, (if v ∈ lowW G e then d G e v (Wi k) else 0) +
        ∑ u ∈ Wi k, (if u ∈ lowW G e then d G e u (Wi i) else 0) := by
      have b1 : ∑ v ∈ Wi i, (if v ∈ lowW G e then d G e v (Wi k) else 0) =
          ∑ v ∈ Wi i, ∑ u ∈ Wi k, if v ∈ lowW G e then n G e v u else 0 :=
        Finset.sum_congr rfl fun v _ => by split_ifs <;> simp [d]
      have b2 : ∑ u ∈ Wi k, (if u ∈ lowW G e then d G e u (Wi i) else 0) =
          ∑ v ∈ Wi i, ∑ u ∈ Wi k, if u ∈ lowW G e then n G e v u else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp [d, n_symm u]
      rw [b1, b2, ← Finset.sum_add_distrib, ← sum_n]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u hu => eqv v (Wi_sub i hv) u (Wi_sub k hu)
    rw [e1]
    congr 1
    · rw [show l i = ∑ v ∈ Wi i, if v ∈ lowW G e then 1 else 0 from Finset.card_filter _ _]
      refine Finset.sum_congr rfl fun v hv => ?_
      split_ifs with x
      · exact low1 i k ki ks v hv x
      · rfl
    · rw [show l k = ∑ v ∈ Wi k, if v ∈ lowW G e then 1 else 0 from Finset.card_filter _ _]
      refine Finset.sum_congr rfl fun v hv => ?_
      split_ifs with x
      · exact low1 k i ki.symm ik v hv x
      · rfl
  have wsum : ∀ i k, k ≠ i → k ≠ s i → D G e (Wi i) Ws = 2 * l i + l k + l (s k) := by
    intro i k ki ks
    have a1 : s k ≠ i := fun x => ks (by rw [← x, s2])
    have a2 : s k ≠ s i := fun x => ki (by rw [← s2 k, x, s2])
    have z : D G e (Wi i) (Wi (s i)) = 0 := D_eq_zero fun v hv => (no_tie h (sR i) hv).2
    rw [D_sum_right _ _ _ d_Ws, sum4 s1 s2 ki ks, DWW_self h, z, ww i k ki ks, ww i (s k) a1 a2]
    ring
  -- the arrows
  have arrow : ∀ i, I i = ∑ k, d G e (.c k) (Wi i) := fun i => by
    have : I i = D G e Cs (Wi i) := sum_q _
    rw [this, ← sum_d, sum_Cs]
  have zero2 : ∀ i, d G e (.c i) (Wi i) = 0 ∧ d G e (.c i) (Wi (s i)) = 0 := by
    intro i
    refine ⟨(own_c h i).2, ?_⟩
    have := (tie_tie h (s1 i).symm).1
    rw [n_one (sR i)] at this
    omega
  have out : ∀ i k, k ≠ i → k ≠ s i → d G e (.c k) (Wi i) + d G e (.c k) (Wi (s i)) + c k = 1 := by
    intro i k ki ks
    have a1 := (hC.centre k).2
    rw [d_Ws, sum4 s1 s2 ki ks, (zero2 k).1, (zero2 k).2] at a1
    change _ + c k = 1 at a1
    omega
  -- the centre with a right angle to a loose ray
  obtain ⟨k, hk⟩ : ∃ k, 0 < c k := by
    by_contra hn
    push Not at hn
    have : ∑ i, c i = 0 := Finset.sum_eq_zero fun i _ => Nat.le_zero.1 (hn i)
    omega
  obtain ⟨i, ik, isk⟩ : ∃ i, k ≠ i ∧ k ≠ s i := by
    have key : ∀ s : Fin 4 → Fin 4, (∀ i, s i ≠ i) → (∀ i, s (s i) = i) → ∀ k, ∃ i, k ≠ i ∧ k ≠ s i := by decide +kernel
    exact key s s1 s2 k
  have b1 : s k ≠ i := fun x => isk (by rw [← x, s2])
  have b2 : s k ≠ s i := fun x => ik (by rw [← s2 k, x, s2])
  have isk' : k ≠ s (s i) := by rw [s2]; exact ik
  have c4 := sum4 s1 s2 ik isk c
  have l4 := sum4 s1 s2 ik isk l
  have o1 := out i k ik isk
  have o2 := out i (s k) b1 b2
  have I1 := arrow i
  have I2 := arrow (s i)
  rw [sum4 s1 s2 ik isk, (zero2 i).1] at I1
  rw [sum4 s1 s2 ik isk, (zero2 i).2, (zero2 (s i)).1] at I2
  have z1 := (zero2 (s i)).2
  rw [s2] at z1
  rw [z1] at I1
  have m1 := msum i
  have m2 := msum (s i)
  have w1 := wsum i k ik isk
  have w2 := wsum (s i) k isk isk'
  have v1 := wl i
  have v2 := wl (s i)
  omega

end

end AtMost37
