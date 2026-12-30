import SharedWinner.Main
import Fields.Moving

/-!
# Uses and controls

* `exists_flat`: the hypotheses of `count_graph` can be met: take a Kochen-Specker system apart into
  loose bases, one copy of a ray for each of its bases.  (Different vertices then lie on one line.
  No system is given here that has the structure `Flat` with all rays different.)
* `uncolourable_needed`: without "no colouring" the count is false.
* `accounting_sharp`: with `0.055595` for a shared ray with three neighbours the accounting fails.
* `shared_one`, `shared_two`, `shared_four`: the other bounds of the text for a shared ray;
  `private_two`: for a private ray with two neighbours.
-/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical TriangleRules

namespace SharedWinner

open TakeOver (share Position)
open PatternRule Polygon

/-! ### 1. The hypotheses can be met -/

/-- A system taken apart: one copy of a ray for each of its bases. -/
theorem apart {R : Type} [Fintype R] {x : R → E} (h : IsKS x) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (T : Finset (Finset V))
    (x : V → E), Position G x ∧ GraphUncolourable G T ∧ (∀ t ∈ T, G.IsNClique 3 t) ∧ Flat T := by
  set S := (orthGraph x).cliqueFinset 3 with hS
  let V := {q : R × Finset R // q.2 ∈ S ∧ q.1 ∈ q.2}
  let G : SimpleGraph V :=
    { Adj := fun q r => (orthGraph x).Adj q.1.1 r.1.1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun q h => h.ne rfl⟩ }
  let B : Finset R → Finset V := fun t => Finset.univ.filter fun q => q.1.2 = t
  have mB : ∀ {q t}, q ∈ B t ↔ q.1.2 = t := by intro q t; simp [B]
  have one : ∀ v : V, (basesAt (S.image B) v).card ≤ 1 := by
    intro v
    refine Finset.card_le_one.2 fun r hr r' hr' => ?_
    obtain ⟨h1, h2⟩ := mem_basesAt.1 hr
    obtain ⟨h3, h4⟩ := mem_basesAt.1 hr'
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.1 h3
    rw [← mB.1 h2, ← mB.1 h4]
  refine ⟨V, inferInstance, G, S.image B, fun q => x q.1.1,
    ⟨fun q => h.ne_zero _, fun q r hqr => hqr.2⟩, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨t, ht, hm⟩ := h.uncol {v | ∃ q ∈ c, q.1.1 = v} (by
      rintro _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩; exact hc q hq r hr)
    refine ⟨B t, Finset.mem_image_of_mem _ ht, fun q hq hqc => hm q.1.1 ?_ ⟨q, hqc, rfl⟩⟩
    rw [← mB.1 hq]; exact q.2.2
  · intro r hr
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hr
    have hq := SimpleGraph.mem_cliqueFinset_iff.1 ht
    have inj : Set.InjOn (fun q : V => q.1.1) (B t) := by
      intro q h1 r h2 e
      exact Subtype.ext (Prod.ext e ((mB.1 h1).trans (mB.1 h2).symm))
    refine ⟨fun q h1 r h2 hqr => ?_, ?_⟩
    · have e1 := mB.1 h1; have e2 := mB.1 h2
      exact hq.isClique (e1 ▸ q.2.2) (e2 ▸ r.2.2) fun e => hqr (inj h1 h2 e)
    · rw [← hq.card_eq, ← Finset.card_image_of_injOn inj]
      congr 1; ext v
      constructor
      · intro hv
        obtain ⟨q, h1, rfl⟩ := Finset.mem_image.1 hv
        rw [← mB.1 h1]; exact q.2.2
      · intro hv
        exact Finset.mem_image.2 ⟨⟨(v, t), ht, hv⟩, mB.2 rfl, rfl⟩
  · refine ⟨fun v => (one v).trans one_le_two, fun t _ v _ w _ h1 _ => ?_⟩
    have := one v
    unfold Shared at h1; omega

theorem exists_flat : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (T : Finset (Finset V))
    (x : V → E), Position G x ∧ GraphUncolourable G T ∧ (∀ t ∈ T, G.IsNClique 3 t) ∧ Flat T :=
  apart Fields.moving36_isKS

lemma card_basesAt_le {V : Type} (T : Finset (Finset V)) (v : V) : (basesAt T v).card ≤ T.card :=
  Finset.card_filter_le _ _

/-! ### 2. "No colouring" is needed -/

/-- One base alone: `Flat`, but the count fails. -/
theorem uncolourable_needed : ∃ x : Fin 3 → E, (∀ v, x v ≠ 0) ∧
    Flat ((orthGraph x).cliqueFinset 3) ∧ ((orthGraph x).cliqueFinset 3).card = 1 ∧
    ¬1 ≤ 2 * lam * ThreeLoose.numExtra (orthGraph x) +
      3 * mu * ((orthGraph x).cliqueFinset 3).card := by
  let x : Fin 3 → E := fun i => EuclideanSpace.single i 1
  have hx : ∀ i j, i ≠ j → (orthGraph x).Adj i j := fun i j h => ⟨h, by
    simp only [x, EuclideanSpace.inner_single_left]; simp [h]⟩
  have e : (orthGraph x).cliqueFinset 3 = {Finset.univ} := by
    ext t
    rw [SimpleGraph.mem_cliqueFinset_iff, Finset.mem_singleton]
    constructor
    · intro h; exact (Finset.card_eq_iff_eq_univ t).1 (by rw [h.card_eq]; simp)
    · rintro rfl; exact ⟨fun i _ j _ h => hx i j h, by simp⟩
  have c1 : ((orthGraph x).cliqueFinset 3).card = 1 := by rw [e]; simp
  refine ⟨x, fun v => by simp [x], ⟨fun v => ?_, fun t _ v _ w _ h _ => ?_⟩, c1, ?_⟩
  · exact (card_basesAt_le _ v).trans (by omega)
  · have := card_basesAt_le ((orthGraph x).cliqueFinset 3) v
    unfold Shared at h; omega
  · have h : ThreeLoose.numExtra (orthGraph x) ≤ (Fintype.card (Fin 3)).choose 2 :=
      SimpleGraph.card_edgeFinset_le_card_choose_two
    have h : ThreeLoose.numExtra (orthGraph x) ≤ 3 := by simpa using h
    have h : (ThreeLoose.numExtra (orthGraph x) : ℝ) ≤ 3 := by exact_mod_cast h
    rw [c1]; unfold lam mu; push_cast; linarith

/-! ### 3. The number `0.055595` cannot be raised -/

/-- Four shared rays with three neighbours and 25 private ones with two: the accounting with
`c = 0.055595` allows 31. -/
theorem accounting_sharp : ∃ (k m : Fin 29 → ℕ) (s : Fin 29 → ℝ), (∀ v, k v ≤ 2) ∧
    (∀ v, InTable 0.055595 (k v) (m v) (s v)) ∧ ∑ v, k v = 33 ∧ ∑ v, m v = 2 * 31 ∧
    1 ≤ ∑ v, s v := by
  refine ⟨fun v => if v < 4 then 2 else 1, fun v => if v < 4 then 3 else 2,
    fun v => if v < 4 then 0.055595 else 2 * 0.0155524, ?_, ?_, by decide, by decide, ?_⟩
  · intro v; dsimp only; split_ifs <;> norm_num
  · intro v; dsimp only
    split_ifs
    · exact ⟨by norm_num, by norm_num, fun _ => ⟨by norm_num, by simp [Fin.ofNat]⟩⟩
    · exact ⟨by norm_num, fun _ => by norm_num, by norm_num⟩
  · rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const,
      show (Finset.univ.filter fun v : Fin 29 => v < 4).card = 4 by decide,
      show (Finset.univ.filter fun v : Fin 29 => ¬v < 4).card = 25 by decide]
    norm_num

/-! ### 4. The other numbers of the text -/

variable {a b c : E}

lemma atan_bounds' {x l r A B : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ x) (h2 : x ≤ r)
    (hA : A < atanSum 32 l) (hB : atanSum 33 r < B) : A < Real.arctan x ∧ Real.arctan x < B :=
  ⟨hA.trans_le ((atan_series h0 16).1.trans (Real.arctan_strictMono.monotone h1)),
    ((Real.arctan_strictMono.monotone h2).trans (atan_series (h0.trans (h1.trans h2)) 16).2).trans_lt hB⟩

lemma num_s : (-3339175448 / 10 ^ 11 : ℝ) < F (836/1329) ∧ F (836/1329) < -3339175047 / 10 ^ 11 := by
  have h1 : (62801347925 / 10 ^ 11 : ℝ) < Real.arctan (607/836) ∧ Real.arctan (607/836) < 62801348046 / 10 ^ 11 :=
    atan_bounds' (l := 72607655502 / 10 ^ 11) (r := 72607655503 / 10 ^ 11) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [atanSum, Finset.sum_range_succ]) (by norm_num [atanSum, Finset.sum_range_succ])
  have h2 : (42844011091 / 10 ^ 11 : ℝ) < Real.arctan (607/1329) ∧ Real.arctan (607/1329) < 42844011212 / 10 ^ 11 :=
    atan_bounds (l := 45673438675 / 10 ^ 11) (r := 45673438676 / 10 ^ 11) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [atanSum, Finset.sum_range_succ]) (by norm_num [atanSum, Finset.sum_range_succ])
  obtain ⟨e1, e2⟩ := eta_rat (z := 836/1329) (s := 607/1329) (by norm_num) (by norm_num)
  rw [show (607/1329 / (836/1329) : ℝ) = 607/836 by norm_num] at e1
  rw [e2, e1]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma num_t : (-1861513291 / 10 ^ 11 : ℝ) < F (760/1161) ∧ F (760/1161) < -1861512890 / 10 ^ 11 := by
  have h1 : (52380973161 / 10 ^ 11 : ℝ) < Real.arctan (439/760) ∧ Real.arctan (439/760) < 52380973282 / 10 ^ 11 :=
    atan_bounds (l := 57763157894 / 10 ^ 11) (r := 57763157895 / 10 ^ 11) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [atanSum, Finset.sum_range_succ]) (by norm_num [atanSum, Finset.sum_range_succ])
  have h2 : (36150522202 / 10 ^ 11 : ℝ) < Real.arctan (439/1161) ∧ Real.arctan (439/1161) < 36150522323 / 10 ^ 11 :=
    atan_bounds (l := 37812230835 / 10 ^ 11) (r := 37812230836 / 10 ^ 11) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [atanSum, Finset.sum_range_succ]) (by norm_num [atanSum, Finset.sum_range_succ])
  obtain ⟨e1, e2⟩ := eta_rat (z := 760/1161) (s := 439/1161) (by norm_num) (by norm_num)
  rw [show (439/1161 / (760/1161) : ℝ) = 439/760 by norm_num] at e1
  rw [e2, e1]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem shared_one (h : Frame a b c) (Φ : Fin 2 → ℝ) (Θ : Fin 1 → ℝ) :
    dir.real (Loss a b c Φ Θ) ≤ 0.0310450 := by
  have := z1_sq; have := z1_pos; have := z2_sq; have := z2_pos
  have A := loss_split h Φ Θ (q := 836 / 1329) (by nlinarith) (by nlinarith)
  have n := num_s; have := Real.pi_gt_d20; have := Real.pi_lt_d20
  norm_num at n A
  refine le_of_mul_le_mul_left (a := Real.pi) ?_ Real.pi_pos
  norm_num; linarith

theorem shared_two (h : Frame a b c) (Φ : Fin 2 → ℝ) (Θ : Fin 2 → ℝ) :
    dir.real (Loss a b c Φ Θ) ≤ 0.0469875 := by
  have := z1_sq; have := z1_pos; have := z2_sq; have := z2_pos
  have A := loss_split h Φ Θ (q := 760 / 1161) (by nlinarith) (by nlinarith)
  have n := num_t; have := Real.pi_gt_d20; have := Real.pi_lt_d20
  norm_num at n A
  refine le_of_mul_le_mul_left (a := Real.pi) ?_ Real.pi_pos
  norm_num; linarith

theorem shared_four (h : Frame a b c) (Φ : Fin 2 → ℝ) (Θ : Fin 4 → ℝ) :
    dir.real (Loss a b c Φ Θ) ≤ 0.0622096 := by
  have := z1_sq; have := z1_pos; have := z2_sq; have := z2_pos
  have A := loss_split h Φ Θ (q := 52970000 / 78058209) (by nlinarith) (by nlinarith)
  have n := num_h; have := Real.pi_gt_d20; have := Real.pi_lt_d20
  norm_num at n A
  refine le_of_mul_le_mul_left (a := Real.pi) ?_ Real.pi_pos
  norm_num; linarith

theorem private_two (h : Frame a b c) (Φ : Fin 1 → ℝ) (Θ : Fin 2 → ℝ) :
    dir.real (Loss a b c Φ Θ) ≤ 2 * 0.0155524 := by
  have := z1_sq; have := z1_pos; have := z2_sq; have := z2_pos
  have A := loss_split h Φ Θ (q := 52970000 / 78058209) (by nlinarith) (by nlinarith)
  have n := num_h; have := Real.pi_gt_d20; have := Real.pi_lt_d20
  norm_num at n A
  refine le_of_mul_le_mul_left (a := Real.pi) ?_ Real.pi_pos
  norm_num; linarith

end SharedWinner
