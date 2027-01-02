import OneDoubledRay.Count
import OneDoubledRay.Pairs

/-!
# One doubled ray (math-model 107zo): READ THIS
-/

open scoped InnerProductSpace
open Classical
open Finset

namespace OneDoubledRay

open TriangleRules (E)
open Independent WeightedCircle LayersOfWeight EdgeAdditions Mates
open SeventyTwo (deg angles)

variable {V : Type} [Fintype V] {x : V → E}

/-- The rays in a base, the doubled ray left out. -/
noncomputable def covered (x : V → E) (o : V) : Finset V := {v | v ≠ o ∧ ∃ y z, ⟪x v, x y⟫_ℝ = 0 ∧ ⟪x v, x z⟫_ℝ = 0 ∧ ⟪x y, x z⟫_ℝ = 0}

theorem gain_five : gain 5 ≤ 0 := by
  have c := gain_conv (a := 4) (b := 6) (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1:ℝ) / 2 * 4 + 1 / 2 * 6 = 5 by norm_num, gain_six, gain_four] at c
  linarith

/-- Only the degree five is below the line. -/
theorem gain_nat (d : ℕ) : gain 5 ≤ gain d := by
  have g := gain_five
  rcases (by omega : d ≤ 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ 7 ≤ d) with h | rfl | rfl | rfl | h
  · have := gain_le_three (y := (d:ℝ)) (Nat.cast_nonneg _) (by exact_mod_cast h); linarith
  · rw [show ((4:ℕ):ℝ) = 4 by norm_num, gain_four]; exact g
  · norm_num
  · rw [show ((6:ℕ):ℝ) = 6 by norm_num, gain_six]; exact g
  · have := gain_ge_seven (y := (d:ℝ)) (by exact_mod_cast h); linarith

/-- The excess of the score of a ray over the line. -/
noncomputable def excess (ψ : V → ℕ → ℝ) (x : V → E) (w : V → ℕ) (v : V) : ℝ :=
  (w v : ℝ) - loss (ψ v) (len x w v) (w v) - w v * line (len x w v / w v)

section
variable {w : V → ℕ} {o : V} (hx : BowTies.IsRays x) (w2 : w o = 2) (w1 : ∀ v, v ≠ o → w v = 1)
include hx w2 w1

theorem len_deg (v : V) : len x w v = deg x v := by
  have hvv : ∀ {u v : V}, ⟪x u, x v⟫_ℝ = 0 → v ≠ u := by rintro u v h rfl; exact hx.1 _ (inner_self_eq_zero.1 h)
  rw [deg_nbrs hx.1]
  unfold len
  rw [card_eq_sum_ones]
  refine sum_congr rfl fun y hy => ?_
  have h := hvv (mem_filter.1 hy).2
  by_cases e : v = o
  · subst e; rw [w2, w1 y h]; rfl
  · rw [w1 v e]
    by_cases e' : y = o
    · rw [e', w2]; rfl
    · rw [w1 y e']; rfl

theorem excess_ge {b c : V → E} {ψ : V → ℕ → ℝ} {σ : V → ℕ → V} (L : ∀ v, CircleList x w v (b v) (c v) (ψ v) (σ v)) (v : V) :
    w v * gain (len x w v / w v) ≤ excess ψ x w v := by
  have p : 0 < w v := by by_cases e : v = o <;> [rw [e, w2]; rw [w1 v e]] <;> norm_num
  have h := loss_equal (L v).turn (w v)
  have t := one_term x w v p
  unfold excess gain; rw [mul_sub, t]; linarith

/-- The sum of the scores. -/
theorem total (hV : Fintype.card V = 29) (ψ : V → ℕ → ℝ) :
    ∑ v, ((w v : ℝ) - loss (ψ v) (len x w v) (w v)) = ∑ v, excess ψ x w v + 30 * line ((2 * angles x : ℕ) / 30) := by
  have p : ∀ v, (w v : ℝ) ≠ 0 := fun v => by by_cases e : v = o <;> [rw [e, w2]; rw [w1 v e]] <;> norm_num
  have W : ∑ v, (w v : ℝ) = 30 := by
    rw [← add_sum_erase _ _ (mem_univ o), w2, sum_congr rfl (g := fun _ => (1:ℝ)) fun v hv => by rw [w1 v (mem_erase.1 hv).1]; norm_num]
    simp [card_erase_of_mem, hV]; norm_num
  have D : ∑ v, (len x w v : ℝ) = (2 * angles x : ℕ) := by
    rw [← SeventyTwo.sum_deg]; push_cast
    exact sum_congr rfl fun v _ => by rw [len_deg hx w2 w1]
  have e : ∀ v, (w v : ℝ) * line (len x w v / w v) = w v * (pp 4 - 4 * ((pp 6 - pp 4) / 2)) + len x w v * ((pp 6 - pp 4) / 2) := fun v => by
    have := p v
    unfold line; field_simp; ring
  have s : ∑ v, (w v : ℝ) * line (len x w v / w v) = 30 * line ((2 * angles x : ℕ) / 30) := by
    rw [sum_congr rfl fun v _ => e v, sum_add_distrib, ← sum_mul, ← sum_mul, W, D]; unfold line; ring
  rw [← s, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => by unfold excess; ring

end

/-- All gaps, also after the first turn. -/
theorem gaps_all {v : V} {b c : E} {ψ : ℕ → ℝ} {σ : ℕ → V} {n : ℕ} (R : Ring x v b c ψ σ n) {a : ℝ} (h : ∀ i < n, a ≤ ψ (i + 1) - ψ i) (i : ℕ) : a ≤ ψ (i + 1) - ψ i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases lt_or_ge i n with k | k
    · exact h i k
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + n := ⟨i - n, by omega⟩
      have := ih j (by have := R.pos; omega)
      have t1 := R.turn j
      have t2 := R.turn (j + 1)
      rw [show j + n + 1 = j + 1 + n by ring, t1, t2]; linarith

theorem side_end {σ : ℕ → V} {n p : ℕ} (per : ∀ j, σ (j + n) = σ j) (h : p < n) (s : Bool) : side n p s < n ∧ endV σ (side n p s) s = σ p := by
  cases s
  · exact ⟨h, rfl⟩
  · unfold side endV
    simp only [ite_true]
    rcases Nat.eq_zero_or_pos p with rfl | k
    · rw [Nat.mod_eq_of_lt (by omega)]
      refine ⟨by omega, ?_⟩
      rw [show 0 + n - 1 + 1 = 0 + n by omega, per]
    · rw [show p + n - 1 = p - 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      refine ⟨by omega, ?_⟩
      rw [show p - 1 + 1 = p by omega]

/-- **One doubled ray** (107zo).  Twenty-nine rays, one of weight two, the others of weight one, at least 22 of the latter in a base: some independent set has weight at
least ten.  All right angles are allowed, also those outside the bases. -/
theorem one_doubled (hx : BowTies.IsRays x) (hV : Fintype.card V = 29) {w : V → ℕ} {o : V} (w2 : w o = 2) (w1 : ∀ v, v ≠ o → w v = 1) (hc : 22 ≤ #(covered x o)) :
    ∃ S, WeightedCircle.Indep x S ∧ 10 ≤ ∑ v ∈ S, w v := by
  by_contra H
  push Not at H
  have H' : ∀ S, WeightedCircle.Indep x S → ∑ v ∈ S, (w v : ℝ) ≤ 9 := fun S h => by
    have := H S h
    have : ∑ v ∈ S, w v ≤ 9 := by omega
    exact_mod_cast this
  have wp : ∀ v, 1 ≤ w v := fun v => by by_cases e : v = o <;> [rw [e, w2]; rw [w1 v e]] <;> norm_num
  choose b' c' ψ' σ' L using exists_list x hx.1 w
  set K := covered x o with hK
  have ko : ∀ v ∈ K, v ≠ o := fun v hv => (mem_filter.1 hv).2.1
  -- the split rings
  have sp : ∀ v, ∃ q : (E × E) × (ℕ → ℝ) × (ℕ → V) × ℕ, v ∈ K → Split x v (b' v) (c' v) q.2.1 q.2.2.1 (len x w v) q.2.2.2 ∧
      (q.2.2.1 0 = o ∨ q.2.2.1 0 ∈ K) ∧ (q.2.2.1 q.2.2.2 = o ∨ q.2.2.1 q.2.2.2 ∈ K) ∧
      ∑ i ∈ range (len x w v), ft (q.2.1 (i + 1) - q.2.1 i) = loss (ψ' v) (len x w v) (w v) := by
    intro v
    by_cases hv : v ∈ K
    · obtain ⟨-, y, z, h1, h2, h3⟩ := (mem_filter.1 hv).2
      obtain ⟨ψ, σ, k, S, e1, e2, e3⟩ := exists_split hx (w1 v (ko v hv)) wp (L v) h1 h2 h3
      refine ⟨((0, 0), ψ, σ, k), fun _ => ⟨S, ?_, ?_, e3⟩⟩
      · change σ 0 = o ∨ σ 0 ∈ K; rw [e1]; by_cases h : y = o
        · exact Or.inl h
        · exact Or.inr (mem_filter.2 ⟨mem_univ _, h, v, z, by rw [real_inner_comm]; exact h1, h3, h2⟩)
      · change σ k = o ∨ σ k ∈ K; rw [e2]; by_cases h : z = o
        · exact Or.inl h
        · exact Or.inr (mem_filter.2 ⟨mem_univ _, h, v, y, by rw [real_inner_comm]; exact h2, by rw [real_inner_comm]; exact h3, h1⟩)
    · exact ⟨((0, 0), fun _ => 0, fun _ => v, 0), fun h => absurd h hv⟩
  choose q hq using sp
  let ψ : V → ℕ → ℝ := fun v => (q v).2.1
  let σ : V → ℕ → V := fun v => (q v).2.2.1
  let k : V → ℕ := fun v => (q v).2.2.2
  let n : V → ℕ := fun v => len x w v
  have nd : ∀ v, n v = deg x v := len_deg hx w2 w1
  have S : ∀ v ∈ K, Split x v (b' v) (c' v) (ψ v) (σ v) (n v) (k v) := fun v hv => (hq v hv).1
  have R : ∀ v ∈ K, Ring x v (b' v) (c' v) (ψ v) (σ v) (n v) := fun v hv => (S v hv).ring
  -- the excesses
  set e : V → ℝ := excess ψ' x w with he
  have e1 : ∀ v, v ≠ o → gain (deg x v) ≤ e v := fun v hv => by
    have := excess_ge hx w2 w1 L v
    rw [w1 v hv, len_deg hx w2 w1] at this; simpa using this
  have eo : 2 * gain ((deg x o : ℕ) / 2) ≤ e o := by
    have := excess_ge hx w2 w1 L o
    rw [w2, len_deg hx w2 w1] at this; simpa using this
  have ek : ∀ v ∈ K, e v = 1 - ∑ i ∈ range (n v), ft (ψ v (i + 1) - ψ v i) - line (n v) := fun v hv => by
    have h := (hq v hv).2.2.2
    change ∑ i ∈ range (n v), ft (ψ v (i + 1) - ψ v i) = _ at h
    rw [h, he]; unfold excess; rw [w1 v (ko v hv)]; simp [n]
  have e0 : ∀ v ∈ K, 0 ≤ e v := fun v hv => by rw [ek v hv]; linarith [(S v hv).score.1]
  obtain ⟨S₀, iS₀, hS₀⟩ := weighted_circle x hx.1 w b' c' ψ' σ' L
  have tot := total hx w2 w1 hV ψ'
  rw [tot] at hS₀
  have bound := hS₀.trans (H' S₀ iS₀)
  -- the lower bounds
  have g5 := gain_five
  have g5' : line 5 - pp 5 = -gain 5 := by unfold gain; ring
  have def5 := deficit
  rw [g5'] at def5
  let l : V → ℝ := fun v => if v ∈ K then 0 else gain 5
  have l0 : ∀ v, l v ≤ 0 := fun v => by simp only [l]; split_ifs <;> linarith
  have le : ∀ v ∈ univ.erase o, l v ≤ e v := fun v hv => by
    simp only [l]; split_ifs with h
    · exact e0 v h
    · exact (gain_nat _).trans (e1 v (mem_erase.1 hv).1)
  have Ksub : K ⊆ univ.erase o := fun v hv => mem_erase.2 ⟨ko v hv, mem_univ _⟩
  have c28 : #(univ.erase o) = 28 := by rw [card_erase_of_mem (mem_univ _), card_univ, hV]
  have c6 : #(univ.erase o \ K) ≤ 6 := by rw [card_sdiff_of_subset Ksub, c28]; omega
  have c6' : (#(univ.erase o \ K) : ℝ) ≤ 6 := by exact_mod_cast c6
  have suml : 6 * gain 5 ≤ ∑ v ∈ univ.erase o, l v := by
    have : ∑ v ∈ univ.erase o, l v = #(univ.erase o \ K) * gain 5 := by
      rw [← sum_sdiff Ksub, sum_eq_zero (s := K) fun v hv => by simp only [l]; rw [ite_eq_left hv], add_zero,
        sum_congr rfl (g := fun _ => gain 5) fun v hv => by simp only [l]; rw [ite_eq_right (mem_sdiff.1 hv).2]]
      simp
    rw [this]; nlinarith
  have one : ∀ u, u ≠ o → 6 * gain 5 + e u ≤ ∑ v ∈ univ.erase o, e v := fun u hu => by
    have m : u ∈ univ.erase o := mem_erase.2 ⟨hu, mem_univ _⟩
    have a := add_sum_erase _ e m
    have b := add_sum_erase _ l m
    have c := sum_le_sum fun v (hv : v ∈ (univ.erase o).erase u) => le v (mem_erase.1 hv).2
    have := l0 u
    linarith
  have all : 6 * gain 5 ≤ ∑ v ∈ univ.erase o, e v := suml.trans (sum_le_sum le)
  have so := add_sum_erase _ e (mem_univ o)
  have half := gain_half (deg x o)
  have m72 : angles x ≤ 72 := SeventyFive.table.2.2.2.1 V x ⟨hx.1, hx.2⟩ hV
  have ln : ∀ m : ℕ, 30 * line ((2 * m : ℕ) / 30) = 30 * line (24 / 5) + (72 - m) * (2 * -((pp 6 - pp 4) / 2)) := fun m => by unfold line; push_cast; ring
  have sl := slope
  rw [ln] at bound
  have m72' : angles x = 72 := by
    by_contra ne
    have : ((angles x : ℕ) : ℝ) ≤ 71 := by exact_mod_cast (by omega : angles x ≤ 71)
    nlinarith
  rw [m72'] at bound
  norm_num at bound
  have h8 : 8 ≤ deg x o := by
    by_contra c
    have : (deg x o : ℝ) ≤ 7 := by exact_mod_cast (by omega : deg x o ≤ 7)
    have := gain_le_half7 (y := (deg x o : ℝ) / 2) (by positivity) (by linarith)
    linarith
  have h4 : ∀ v, v ≠ o → 4 ≤ deg x v := fun v hv => by
    by_contra c
    have := gain_le_three (y := (deg x v : ℝ)) (by positivity) (by exact_mod_cast (by omega : deg x v ≤ 3))
    have := one v hv
    have := e1 v hv
    linarith
  have d8 := deg_eight hx hV m72' h8 h4
  rw [d8, show ((8:ℕ):ℝ) / 2 = 4 by norm_num, gain_four] at eo
  have h6 : ∀ v, v ≠ o → deg x v ≤ 6 := fun v hv => by
    by_contra c
    have := gain_ge_seven (y := (deg x v : ℝ)) (by exact_mod_cast (by omega : 7 ≤ deg x v))
    have := one v hv
    have := e1 v hv
    linarith
  -- the covered rays
  have prt : ∑ v ∈ univ.erase o, e v = ∑ v ∈ univ.erase o \ K, e v + ∑ v ∈ K, e v := (sum_sdiff Ksub).symm
  have unc : 6 * gain 5 ≤ ∑ v ∈ univ.erase o \ K, e v := by
    have : ∑ v ∈ univ.erase o \ K, gain 5 ≤ ∑ v ∈ univ.erase o \ K, e v := sum_le_sum fun v hv => (gain_nat _).trans (e1 v (mem_erase.1 (mem_sdiff.1 hv).1).1)
    rw [sum_const, nsmul_eq_mul] at this
    refine le_trans ?_ this; nlinarith
  have small : ∀ v ∈ K, e v ≤ 0.000896 := fun v hv => by
    have := single_le_sum e0 hv
    linarith
  have sc := fun v (hv : v ∈ K) => (S v hv).score.2 (by have := small v hv; rw [ek v hv] at this; exact this)
  have chs : ∀ v ∈ K, ∑ i ∈ range (n v), ch ψ n k v i = e v := fun v hv => by rw [ek v hv]; exact (sc v hv).2.2
  have wide : ∀ v ∈ K, ∀ i, 7 * Real.pi / 180 ≤ ψ v (i + 1) - ψ v i := fun v hv => gaps_all (R v hv) fun i hi => by
    by_contra c; push Not at c
    have g := gap_mem (R v hv) i
    have s := short_gap (g := target (lb n k v i)) (by unfold target; split_ifs; exacts [Or.inl rfl, Or.inr rfl]) g.1 c
    have t := single_le_sum (f := ch ψ n k v) (fun j _ => ch_nonneg R hv j) (mem_range.2 hi)
    rw [chs v hv] at t
    have := small v hv
    have t' : charge (ψ v (i + 1) - ψ v i) (target (lb n k v i)) ≤ e v := t
    linarith
  -- the positions
  let pos : V → V → ℕ := fun v y => if h : ∃ j < n v, σ v j = y then h.choose else 0
  have P : Pos x K σ n pos := fun v hv y h => by
    have h' := (R v hv).all y h
    simp only [pos]; rw [dite_eq_left h']; exact h'.choose_spec
  have po : ∀ v ∈ K, ∀ p < n v, ⟪x v, x (σ v p)⟫_ℝ = 0 ∧ pos v (σ v p) = p := fun v hv p hp => by
    have C := (R v hv).corner p false
    have o := (orth_of_corner (hx.1 v) C).1
    exact ⟨o, (R v hv).inj _ (P v hv _ o).1 _ hp (P v hv _ o).2⟩
  -- twelve covered rays of degree five
  have c12 : 12 ≤ #(K.filter fun v => deg x v = 5) := by
    have h18 := eighteen hx hV m72' h8 h4 h6
    have sub : ({v | v ≠ o ∧ deg x v = 5} : Finset V) ⊆ (K.filter fun v => deg x v = 5) ∪ (univ.erase o \ K) := fun v hv => by
      obtain ⟨a, b⟩ := (mem_filter.1 hv).2
      by_cases h : v ∈ K
      · exact mem_union_left _ (mem_filter.2 ⟨h, b⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨mem_erase.2 ⟨a, mem_univ _⟩, h⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    omega
  set K5 := K.filter fun v => deg x v = 5 with hK5
  let at₀ : V × Bool → V × V := fun r => (r.1, σ r.1 (if r.2 then k r.1 else 0))
  have lt : ∀ v ∈ K, ∀ s : Bool, (if s then k v else 0) < n v := fun v hv s => by
    have := (S v hv).kn; split_ifs <;> omega
  have inj : Set.InjOn at₀ (K5 ×ˢ (univ : Finset Bool) : Finset (V × Bool)) := by
    rintro ⟨v, s⟩ h1 ⟨u, t⟩ h2 h
    have hv := (mem_filter.1 (mem_product.1 (mem_coe.1 h1)).1).1
    simp only [at₀, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have := (R v hv).inj _ (lt v hv s) _ (lt v hv t) h
    have k0 := (S v hv).k0
    cases s <;> cases t <;> simp at this ⊢ <;> omega
  set M0 := (K5 ×ˢ (univ : Finset Bool)).image at₀ with hM0
  have cM0 : 24 ≤ #M0 := by rw [hM0, card_image_of_injOn inj, card_product]; simp; omega
  have mem0 : ∀ p ∈ M0, p.1 ∈ K ∧ deg x p.1 = 5 ∧ ⟪x p.1, x p.2⟫_ℝ = 0 ∧ (p.2 = o ∨ p.2 ∈ K) ∧ lb n k p.1 (idx n pos p.1 p.2 false) ≠ lb n k p.1 (idx n pos p.1 p.2 true) := by
    intro p hp
    obtain ⟨⟨v, s⟩, hr, rfl⟩ := mem_image.1 hp
    obtain ⟨hv, h5⟩ := mem_filter.1 (mem_product.1 hr).1
    have a := po v hv _ (lt v hv s)
    have k0 := (S v hv).k0
    have kn := (S v hv).kn
    have n5 : n v = 5 := (nd v).trans h5
    have s1 := (sc v hv).1
    have s2 := (sc v hv).2.1
    refine ⟨hv, h5, a.1, ?_, ?_⟩
    · cases s
      · exact (hq v hv).2.1
      · exact (hq v hv).2.2.1
    · simp only [at₀, idx, lb]
      rw [a.2]
      rcases s1 with h | h
      · cases s <;> simp [side, label, n5, h]
      · cases s <;> simp [side, label, n5, h]
  have cM : 20 ≤ #(M0.filter fun p => p.2 ≠ o) := by
    have f4 := four hx hV m72' h8 h4
    have b : #(M0.filter fun p => ¬ p.2 ≠ o) ≤ 4 := by
      refine le_trans (card_le_card_of_injOn Prod.fst (fun p hp => ?_) fun p hp p' hp' h => ?_) f4
      · obtain ⟨h1, h2⟩ := mem_filter.1 hp
        have m := mem0 p h1
        refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_, m.2.1⟩)
        rw [real_inner_comm, ← not_not.1 h2]; exact m.2.2.1
      · exact Prod.ext h ((not_not.1 (mem_filter.1 hp).2).trans (not_not.1 (mem_filter.1 hp').2).symm)
    have := card_filter_add_card_filter_not (s := M0) fun p => p.2 ≠ o
    omega
  have c20 := cM.trans (mixed (x := x) (K := K) (n := n) (k := k) (pos := pos) _ fun p hp => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    have m := mem0 p h1
    exact ⟨m.1, m.2.2.2.1.resolve_left h2, m.2.2.1, m.2.2.2.2⟩)
  -- the comparisons
  let cm : Quad V → Cmp V := fun q => ⟨q.1, idx n pos q.1 q.2.1 q.2.2.1, q.2.2.1, q.2.1, idx n pos q.2.1 q.1 q.2.2.2, q.2.2.2⟩
  have cmi : Function.Injective cm := by
    rintro ⟨a, b, s, t⟩ ⟨a', b', s', t'⟩ h
    simp only [cm, Cmp.mk.injEq] at h
    obtain ⟨rfl, -, rfl, rfl, -, rfl⟩ := h; rfl
  have RR : Rings x (K : Set V) b' c' ψ σ n := ⟨fun v hv => R v hv, fun v hv => by rw [nd]; have := h4 v (ko v hv); omega⟩
  obtain ⟨S₁, iS₁, hS₁⟩ := comparison_estimate (lab := lb n k) hx RR (fun v hv => w1 v (ko v hv)) wp b' c' ψ' σ' L ((good x K n k pos).image cm)
    (fun c hc => by
      obtain ⟨r, hr, rfl⟩ := mem_image.1 hc
      obtain ⟨h1, h2⟩ := mem_filter.1 hr
      obtain ⟨a, b, d⟩ := (mem_filter.1 h1).2
      have p1 := P _ a _ d
      have p2 := P _ b r.1 (by rw [real_inner_comm]; exact d)
      have s1 := side_end (R _ a).per p1.1 r.2.2.1
      have s2 := side_end (R _ b).per p2.1 r.2.2.2
      exact ⟨a, b, s1.1, s2.1, s1.2.trans p1.2, s2.2.trans p2.2, h2.1, h2.2⟩)
    (fun c hc => by
      obtain ⟨r, hr, rfl⟩ := mem_image.1 hc
      obtain ⟨a, -, -⟩ := (mem_filter.1 (mem_filter.1 hr).1).2
      have np := (R _ a).pos
      unfold other
      split_ifs
      · exact wide _ a _
      · have := wide _ a ((cm r).i + n r.1 - 1)
        rw [show (cm r).i + n r.1 - 1 + 1 = (cm r).i + n r.1 by omega] at this
        exact this)
  rw [sum_image fun a _ b _ h => cmi h, tot] at hS₁
  have last := hS₁.trans (H' S₁ iS₁)
  have cg := charges (k := k) R P
  rw [sum_congr rfl fun v hv => chs v hv] at cg
  have split : ∑ q ∈ good x K n k pos, (0.000046 - (charge (gap ψ (cm q).v (cm q).i) (Real.pi / 4) + charge (gap ψ (cm q).y (cm q).j) (Real.pi / 6)) / 4) =
      #(good x K n k pos) * 0.000046 - (∑ q ∈ good x K n k pos, (ch ψ n k q.1 (idx n pos q.1 q.2.1 q.2.2.1) + ch ψ n k q.2.1 (idx n pos q.2.1 q.1 q.2.2.2))) / 4 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_div]
    congr 2
    refine sum_congr rfl fun r hr => ?_
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hr
    unfold ch; rw [h1, h2]; rfl
  rw [split, ln, m72'] at last
  norm_num at last
  have c20' : (20:ℝ) ≤ #(good x K n k pos) := by exact_mod_cast c20
  linarith

end OneDoubledRay
