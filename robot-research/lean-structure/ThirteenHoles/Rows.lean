import ThirteenHoles.Runs
import ThirteenHoles.Sound

/-! # The integer check of 052f: the rows -/

set_option linter.deprecated false

namespace ThirteenHoles.Check
open TwoHoles.Check

/-- The integer conditions of 052d, section 4, for `T = 13` and at least 29 rays, with `D = 13 - ∑ rᵢ + ∑ eᵢ`, `H = 15 - ∑ rᵢ`. -/
structure Row (r e a f κ : Fin 5 → ℕ) : Prop where
  /-- numbered so that `r 0` is the largest -/
  top : ∀ i, r i ≤ r 0
  /-- read in the direction with `r 4 ≤ r 1` -/
  dir : r 4 ≤ r 1
  r1 : ∀ i, 1 ≤ r i
  edge : ∀ i, 2 < r i + r (i + 1)
  e1 : ∀ i, e i ≤ 1
  two : ∀ i, e i + e (i + 4) ≤ r i
  ae : ∀ i, a i ≤ e i
  sumD : ∑ i, r i ≤ 13 + ∑ i, e i
  shared : ∑ i, a i + ∑ i, r i ≤ 15
  kap : ∀ i, κ i = (r (i + 1) - e i) + (r (i + 4) - e (i + 4)) + a i + a (i + 4) + f i
  low : ∀ i, 2 + (r (i + 1) - e i) ≤ κ i ∧ 2 + (r (i + 4) - e (i + 4)) ≤ κ i
  cap : ∀ i, κ i + r i + 4 ≤ 13 ∧ (r i ≤ 2 → κ i + r i + 5 ≤ 13)
  pair : ∀ i, e i = 0 → κ i + κ (i + 1) ≤ 9
  nine : ∑ i, f i + ∑ i, a i ≤ (13 + ∑ i, e i - ∑ i, r i) + (15 - ∑ i, r i)
  ten : ∑ i, (f i - 2 * (r i - e i - e (i + 4)) - (lim r e κ i - κ i)) ≤ 13 + ∑ i, e i - ∑ i, r i

lemma sum_eq (g : Fin 5 → ℕ) : sum g = ∑ i, g i := by rw [sum, Fin.sum_univ_five]

lemma sum_sub_le {f g : Fin 5 → ℕ} (h : ∀ i, g i ≤ f i) (i : Fin 5) : f i + sum g ≤ g i + sum f := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  unfold sum
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

lemma sum_mono {f g : Fin 5 → ℕ} (h : ∀ i, g i ≤ f i) : sum g ≤ sum f := by
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4
  unfold sum; omega

section Node
variable {r e a p q b h f : Fin 5 → ℕ} {Hh D A : ℕ}

/-- **The branch and bound is right**: if no `g ≥ f` is refuted by `dead`, the check of the leaf `f` was made. -/
lemma node_sound (cap : ∀ i, b i + f i ≤ capk (r i)) (pr : ∀ i, e i = 0 → b i + f i + (b (i + 1) + f (i + 1)) ≤ 9) (hs : sum f + A ≤ D + Hh)
    (nd : ∀ g : Fin 5 → ℕ, (∀ i, f i ≤ g i) → dead p q a g 6 (fun _ => 0) (fun _ => S) ≠ true) :
    ∀ n j (g u' : Fin 5 → ℕ), n + j = 5 → (∀ i, g i ≤ f i) → (∀ i : Fin 5, i.val < j → g i = f i) → node r e a p q b h Hh D A n j g u' = true →
      leaf r e a p q b h f Hh D A = true
  | 0, j, g, u', hj, h1, h2, hd => by
    have : g = f := funext fun i => h2 i (by have := i.isLt; omega)
    subst this
    rw [node, Bool.or_eq_true] at hd
    rcases hd with hd | hd
    · exact absurd (Bool.and_eq_true _ _ ▸ hd).2 (nd _ fun _ => le_refl _)
    · exact hd
  | n + 1, j, g, u', hj, h1, h2, hd => by
    have hm := sum_mono h1
    rw [node] at hd
    replace hd := imp hd (by rw [Nat.ble_eq]; omega)
    rw [force_eq] at hd
    generalize hu : up r e b g j (D + Hh - (sum g + A)) = u at hd
    have fu : ∀ i, f i ≤ u i := fun i => by
      rw [← hu]; unfold up
      split_ifs with c1 c2 c3 c3 <;> try exact (h2 i c1).ge
      all_goals
        have k1 := cap i
        have k2 := sum_sub_le h1 i
        have k3 := h1 (i + 1)
        have k4 := h1 (i + 4)
        have k5 := pr i
        have k6 := pr (i + 4)
        have k7 : capk (r i) ≤ 9 := by unfold capk; split_ifs <;> omega
        rw [(ix i).2.2.1] at k6
        simp only [le_min_iff]
        refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
      all_goals first | (have := k5 c2; have := k6 c3; omega) | (have := k5 c2; omega) | (have := k6 c3; omega) | omega
    replace hd := imp hd (by rw [all5_iff]; intro i; rw [Nat.ble_eq]; exact (h1 i).trans (fu i))
    rw [Bool.or_eq_true] at hd
    rcases hd with hd | hd
    · exact absurd (Bool.and_eq_true _ _ ▸ hd).2 (nd _ fu)
    · have g1 := h1 (Fin.ofNat 5 j)
      have g2 := fu (Fin.ofNat 5 j)
      have := allB_spec _ _ _ hd (f (Fin.ofNat 5 j)) g1 (by omega)
      rw [force_eq] at this
      have val : (Fin.ofNat 5 j).val = j := Nat.mod_eq_of_lt (by omega)
      refine node_sound cap pr hs nd n (j + 1) _ _ (by omega) (fun i => ?_) (fun i hi => ?_) this
      · split_ifs with c
        · exact le_of_eq (congrArg f (Fin.ext (by rw [val, c])))
        · exact h1 i
      · split_ifs with c
        · exact congrArg f (Fin.ext (by rw [val, c]))
        · exact h2 i (by omega)

lemma full_mono {u m : Fin 5 → ℕ} (hum : ∀ i, u i ≤ m i) (hf : full f h m Hh D A = true) : full f h u Hh D A = true := by
  unfold full at hf ⊢
  rw [seq_eq, Nat.blt_eq] at hf ⊢
  have h1 : (sum fun i => min (f i) (h i + u i)) ≤ sum fun i => min (f i) (h i + m i) := sum_mono fun i => by have := hum i; omega
  have h2 : (sum fun i => min (f i) (h i + m i)) ≤ sum f := sum_mono fun i => min_le_left _ _
  generalize (sum fun i => min (f i) (h i + u i)) = x at *
  generalize (sum fun i => min (f i) (h i + m i)) = y at *
  omega

/-- What a leaf says. -/
lemma leaf_spec (ht : sum (fun i => f i - 2 * h i - (lim r e (fun i => b i + f i) i - (b i + f i))) ≤ D) (n0 : deadS r p q a f (fun _ => 0) ≠ true)
    (hl : leaf r e a p q b h f Hh D A = true) :
    good r e = true ∧ ∀ u : Fin 5 → ℕ, (∀ i, u i ≤ h i) → (∀ i, 2 * u i ≤ f i) → full f h u Hh D A = true ∨ deadS r p q a f u = true := by
  unfold leaf at hl
  rw [Bool.or_eq_true] at hl
  replace hl := hl.resolve_right n0
  replace hl := imp hl (by rw [force_eq, ten, Nat.ble_eq]; exact ht)
  rw [Bool.and_eq_true, force_eq, Bool.or_eq_true] at hl
  refine ⟨hl.1, fun u h1 h2 => ?_⟩
  have um : ∀ i, u i ≤ min (h i) (f i / 2) := fun i => le_min (h1 i) (by have := h2 i; omega)
  rcases hl.2 with hl | hl
  · exact .inl (full_mono um hl)
  · have st : ∀ (i : Fin 5) (g : ℕ → Bool), allB (min (h i) (f i / 2) + 1) 0 g = true → g (u i) = true := fun i g hg =>
      allB_spec _ _ _ hg _ (Nat.zero_le _) (by have := um i; omega)
    replace hl := st 0 _ hl; beta_reduce at hl
    replace hl := st 1 _ hl; beta_reduce at hl
    replace hl := st 2 _ hl; beta_reduce at hl
    replace hl := st 3 _ hl; beta_reduce at hl
    replace hl := st 4 _ hl; beta_reduce at hl
    rw [tup_eq] at hl
    exact Bool.or_eq_true _ _ ▸ hl

end Node

/-- **The check of 052f.**  For a row that is compatible with the inequalities: the two statements of the first stage hold, and for every number of pairs either (5)
fails or the inequalities with these pairs do. -/
theorem row_check {r e a f κ : Fin 5 → ℕ} (h : Row r e a f κ) {t K K' : Fin 5 → ℝ}
    (hs : SysF r (fun i => r (i + 1) - e i) (fun i => r (i + 4) - e (i + 4)) a f (fun _ => 0) t K K') :
    good r e = true ∧ ∀ u : Fin 5 → ℕ, (∀ i, u i ≤ r i - e i - e (i + 4)) → (∀ i, 2 * u i ≤ f i) →
      full f (fun i => r i - e i - e (i + 4)) u (15 - ∑ i, r i) (13 + ∑ i, e i - ∑ i, r i) (∑ i, a i) = true ∨
        deadS r (fun i => r (i + 1) - e i) (fun i => r (i + 4) - e (i + 4)) a f u = true := by
  obtain ⟨top, dir, r1, edge, e1, two, ae, sumD, shared, kap, low, cap, pair, nine, ten⟩ := h
  have r7 : ∀ i, r i ≤ 7 := fun i => by have := (cap i).1; have := (low i).1; omega
  simp only [← sum_eq] at sumD shared nine ten ⊢
  let c := (e 0 + a 0) + 3 * (e 1 + a 1) + 9 * (e 2 + a 2) + 27 * (e 3 + a 3) + 81 * (e 4 + a 4)
  have dc : dig c = fun i => e i + a i := by
    have e0 := e1 0; have e1' := e1 1; have e2 := e1 2; have e3 := e1 3; have e4 := e1 4
    have a0 := ae 0; have a1 := ae 1; have a2 := ae 2; have a3 := ae 3; have a4 := ae 4
    clear nine ten
    funext i
    fin_cases i
    · change c % 3 = e 0 + a 0; omega
    · change c / 3 % 3 = e 1 + a 1; omega
    · change c / 9 % 3 = e 2 + a 2; omega
    · change c / 27 % 3 = e 3 + a 3; omega
    · change c / 81 % 3 = e 4 + a 4; omega
  have hc : c < 243 := by
    have e0 := e1 0; have e1' := e1 1; have e2 := e1 2; have e3 := e1 3; have e4 := e1 4
    have a0 := ae 0; have a1 := ae 1; have a2 := ae 2; have a3 := ae 3; have a4 := ae 4
    clear nine ten; omega
  have C := all_runs (r 0) c (r1 0) (r7 0) hc
  unfold part at C
  replace C := allB_spec _ _ _ C c (le_refl _) (by omega)
  rw [force_eq, dc, force_eq, force_eq] at C
  rw [show (fun i => min 1 (e i + a i)) = e from funext fun i => by have := e1 i; have := ae i; omega,
    show (fun i => e i + a i - 1) = a from funext fun i => by have := e1 i; have := ae i; omega] at C
  have ed : ∀ i, Nat.blt 2 (r i + r (i + 1)) = true := fun i => by rw [Nat.blt_eq]; exact edge i
  have st : ∀ (i : Fin 5) (n : ℕ) (_ : r i ≤ n) (p : ℕ → Bool), allB n 1 p = true → p (r i) = true := fun i n hn p hp =>
    allB_spec _ _ _ hp _ (r1 i) (by (clear nine ten; omega))
  unfold chkR at C
  replace C := st 1 _ (top 1) _ C; beta_reduce at C
  replace C := st 2 _ (top 2) _ (imp C (ed 0)); beta_reduce at C
  replace C := st 3 _ (top 3) _ (imp C (ed 1)); beta_reduce at C
  replace C := st 4 _ dir _ (imp C (ed 2)); beta_reduce at C
  replace C := imp (imp C (ed 3)) (ed 4)
  rw [tup_eq] at C
  unfold chkA at C
  replace C := imp C (by rw [all5_iff]; intro i; rw [Nat.ble_eq]; exact two i)
  replace C := imp C (by rw [Nat.ble_eq]; exact shared)
  replace C := imp C (by rw [Nat.ble_eq]; exact sumD)
  simp only [force_eq, seq_eq] at C
  generalize hb : (fun i => r (i + 1) - e i + (r (i + 4) - e (i + 4)) + a i + a (i + 4)) = b at C
  have eb : ∀ i, b i = r (i + 1) - e i + (r (i + 4) - e (i + 4)) + a i + a (i + 4) := fun i => by rw [← hb]
  have ek : κ = fun i => b i + f i := funext fun i => by rw [kap i, eb]
  subst ek
  beta_reduce at low cap pair kap ten
  have ck : ∀ i, b i + f i ≤ capk (r i) := fun i => by have := cap i; unfold capk; split_ifs <;> (clear nine ten; omega)
  have lf := node_sound (f := f) ck (fun i => pair i) (by omega) (fun g hg hd => dead_sound' hs hg hd) 5 0 _ _ rfl
    (fun i => by have := low i; have := eb i; clear nine ten; omega) (fun i hi => by omega) C
  exact leaf_spec ten (fun hd => deadS_sound hs hd) lf

end ThirteenHoles.Check
