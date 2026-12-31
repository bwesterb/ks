import SelectedAfterDeletion.Random
import SelectedAfterDeletion.Active

/-!
# The inequality for the numbers (068b, (2) and (5) added)
-/

open MeasureTheory Set
open scoped InnerProductSpace
open TriangleRules
open ThreeSquares (cosSq)
open NineRequired (Contact ov U cosSq_pos_iff exists_dir)
open TwoThreefold (bases)

namespace SelectedAfterDeletion

open Classical

variable {V : Type} [Fintype V] {x : V → E} {u : V}

lemma active_pos (hx : Cutting.IsRays x) {a : V} (ha : a ∈ act (orthGraph x) u) : 0 < cosSq (x u) (x a) := by
  obtain ⟨h1, h2⟩ := mem_act.1 ha
  exact (cosSq_pos_iff hx a).2 fun k => h2 ⟨h1.symm, k⟩

lemma con_act {q : V × V} (h : q ∈ con x u) : q.1 ∈ act (orthGraph x) u ∧ q.2 ∈ act (orthGraph x) u ∧ (orthGraph x).Adj q.1 q.2 := by
  obtain ⟨A, hA, B, hB, k⟩ := mem_con.1 h
  exact ⟨mem_act.2 ⟨fun e => (mem_avoid.1 hA).2 (e ▸ k.memA), fun e => k.actA e.2⟩, mem_act.2 ⟨fun e => (mem_avoid.1 hB).2 (e ▸ k.memB), fun e => k.actB e.2⟩, con_ne h, k.orth⟩

/-- **A contact inside a base has two repeated ends.** -/
lemma con_not_priv {B : Finset V} (hB : B ∈ avoid (orthGraph x) u) {a b : V} (h : (a, b) ∈ con x u) (ha : a ∈ B) (hb : b ∈ B) : ¬Priv (orthGraph x) u a ∧ ¬Priv (orthGraph x) u b := by
  have key : ∀ {a b : V}, (a, b) ∈ con x u → a ∈ B → b ∈ B → ¬Priv (orthGraph x) u a := by
    rintro a b h ha hb ⟨-, c⟩
    obtain ⟨A, hA, B', hB', k⟩ := mem_con.1 h
    have e := Finset.card_le_one.1 c.le A (Finset.mem_filter.2 ⟨hA, k.memA⟩) B (Finset.mem_filter.2 ⟨hB, ha⟩)
    exact Finset.disjoint_left.1 k.disj (e ▸ hb) k.memB
  exact ⟨key h ha hb, key (con_symm h) hb ha⟩

section
variable {ι : Type} [Fintype ι] {p : ι → ℝ} {w : ι → ℝ → ℝ} {dir : E → UnitAddCircle} {P A B C D F : ℝ}

lemma bot_symm (a b : V) : bot p w dir x u (b, a) = bot p w dir x u (a, b) := by unfold bot; simp only [Set.inter_comm]

/-- The internal contacts of a base `{a, b, c}`. -/
lemma internal_sum (T : Priced p w P A B C D F) {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (hB : ({a, b, c} : Finset V) ∈ avoid (orthGraph x) u) :
    (∑ q ∈ con x u with q.1 ∈ ({a, b, c} : Finset V) ∧ q.2 ∈ ({a, b, c} : Finset V), bot p w dir x u q) / 2 ≤
      (if ((a, b) ∈ con x u ∧ ¬Priv (orthGraph x) u a ∧ ¬Priv (orthGraph x) u b) then bot p w dir x u (a, b) else 0) +
        (if ((a, c) ∈ con x u ∧ ¬Priv (orthGraph x) u a ∧ ¬Priv (orthGraph x) u c) then bot p w dir x u (a, c) else 0) +
        (if ((b, c) ∈ con x u ∧ ¬Priv (orthGraph x) u b ∧ ¬Priv (orthGraph x) u c) then bot p w dir x u (b, c) else 0) := by
  let g : V × V → ℝ := fun q => if (q ∈ con x u ∧ ¬Priv (orthGraph x) u q.1 ∧ ¬Priv (orthGraph x) u q.2) then bot p w dir x u q else 0
  have g0 : ∀ q, 0 ≤ g q := fun q => by simp only [g]; split_ifs; exacts [bot_nonneg p w dir T.p_nonneg, le_rfl]
  have gd : ∀ a, g (a, a) = 0 := fun a => ite_eq_right fun h => con_ne h.1 rfl
  have gs : ∀ a b, g (b, a) = g (a, b) := fun a b => by
    simp only [g]
    rw [bot_symm]
    exact if_congr ⟨fun h => ⟨con_symm h.1, h.2.2, h.2.1⟩, fun h => ⟨con_symm h.1, h.2.2, h.2.1⟩⟩ rfl rfl
  have s : ∑ q ∈ con x u with q.1 ∈ ({a, b, c} : Finset V) ∧ q.2 ∈ ({a, b, c} : Finset V), bot p w dir x u q ≤ ∑ q ∈ ({a, b, c} : Finset V) ×ˢ ({a, b, c} : Finset V), g q := by
    refine (Finset.sum_le_sum fun q hq => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => Finset.mem_product.2 (Finset.mem_filter.1 hq).2) fun q _ _ => g0 q)
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hq
    exact le_of_eq (ite_eq_left ⟨h1, con_not_priv hB h1 h2 h3⟩).symm
  have o3 : ∀ φ : V → ℝ, ∑ y ∈ ({a, b, c} : Finset V), φ y = φ a + (φ b + φ c) := fun φ => by
    rw [Finset.sum_insert (by simp [ab, ac]), Finset.sum_insert (by simp [bc]), Finset.sum_singleton]
  rw [Finset.sum_product] at s
  simp only [o3, gd, gs a b, gs a c, gs b c] at s
  change _ ≤ g (a, b) + g (a, c) + g (b, c)
  linarith

/-- **The price of one base with its internal contacts.** -/
theorem base_price (hx : Cutting.IsRays x) (h1 : OneCommon (orthGraph x)) (T : Priced p w P A B C D F) (hd : IsDir x u dir) (hD : 0 ≤ D) {t : Finset V} (ht : t ∈ avoid (orthGraph x) u) :
    1000000 * (mis p w dir x u t + (∑ q ∈ con x u with q.1 ∈ t ∧ q.2 ∈ t, bot p w dir x u q) / 2) ≤
        P * ((if t ∈ full (orthGraph x) u then A else B) - D * ({a ∈ t | Priv (orthGraph x) u a} : Finset V).card) ∧
      1000000 * mis p w dir x u t ≤ P * F := by
  have cs : ∑ a ∈ t, cosSq (x u) (x a) = 1 := CapCircles.base_cosSq hx.ne_zero (hx.ne_zero u) (base_of ht).1
  have PD : 0 ≤ P * D := mul_nonneg T.pos.le hD
  have bl := fun {a b : V} (ha : 0 < cosSq (x u) (x a)) (hb : 0 < cosSq (x u) (x b)) (ab : ⟪x a, x b⟫_ℝ = 0) => bot_le hx hd T.p_nonneg T.w_nonneg T.w_le ha hb ab
  by_cases hf : t ∈ full (orthGraph x) u
  · rw [ite_eq_left hf]
    obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := SimpleGraph.is3Clique_iff.1 (base_of ht).1
    have ha := active_pos hx (full_act hf (show a ∈ ({a, b, c} : Finset V) by simp))
    have hb := active_pos hx (full_act hf (show b ∈ ({a, b, c} : Finset V) by simp))
    have hc := active_pos hx (full_act hf (show c ∈ ({a, b, c} : Finset V) by simp))
    rw [Finset.sum_insert (by simp [ab.1, ac.1]), Finset.sum_insert (by simp [bc.1]), Finset.sum_singleton, ← add_assoc] at cs
    have m := mis_full hx hd T.p_nonneg T.w_nonneg T.w_le ha hb hc ab.2 ac.2 bc.2
    rw [T.sum] at m
    have i := internal_sum (dir := dir) T ab.1 ac.1 bc.1 ht
    have f3 := T.full3 _ _ _ ha hb hc cs
    have f0 := T.full0 _ _ _ ha hb hc cs
    have f1c := T.full1 _ _ _ ha hb hc cs
    have f1b := T.full1 _ _ _ ha hc hb (by linarith)
    have f1a := T.full1 _ _ _ hb hc ha (by linarith)
    rw [ov_comm p w (cosSq (x u) (x c)) (cosSq (x u) (x b))] at f1b
    rw [ov_comm p w (cosSq (x u) (x b)) (cosSq (x u) (x a)), ov_comm p w (cosSq (x u) (x c)) (cosSq (x u) (x a))] at f1a
    have o1 := bl ha hb ab.2
    have o2 := bl ha hc ac.2
    have o3 := bl hb hc bc.2
    have n1 := bot_nonneg (x := x) (u := u) p w dir T.p_nonneg (q := (a, b))
    have n2 := bot_nonneg (x := x) (u := u) p w dir T.p_nonneg (q := (a, c))
    have n3 := bot_nonneg (x := x) (u := u) p w dir T.p_nonneg (q := (b, c))
    change bot p w dir x u (a, b) ≤ _ at o1
    change bot p w dir x u (a, c) ≤ _ at o2
    change bot p w dir x u (b, c) ≤ _ at o3
    refine ⟨?_, by have := T.missF _ _ _ ha hb hc cs; linarith⟩
    have drop : ∀ (Q R S : Prop) [Decidable (Q ∧ R ∧ S)] [Decidable (R ∧ S)] (z : ℝ), 0 ≤ z → (if Q ∧ R ∧ S then z else 0) ≤ if R ∧ S then z else 0 := fun Q R S _ _ z hz => by
      by_cases h : R ∧ S
      · rw [ite_eq_left h]; split_ifs; exacts [le_rfl, hz]
      · rw [ite_eq_right h, ite_eq_right fun k => h k.2]
    have i := i.trans (add_le_add (add_le_add (drop _ _ _ _ n1) (drop _ _ _ _ n2)) (drop _ _ _ _ n3))
    rw [Finset.card_filter, Finset.sum_insert (by simp [ab.1, ac.1]), Finset.sum_insert (by simp [bc.1]), Finset.sum_singleton]
    by_cases pa : Priv (orthGraph x) u a <;> by_cases pb : Priv (orthGraph x) u b <;> by_cases pc : Priv (orthGraph x) u c <;>
      simp only [pa, pb, pc, not_true_eq_false, not_false_eq_true, and_true, true_and, and_false, false_and, ite_true, ite_false, and_self] at i ⊢ <;> push_cast <;> linarith
  · rw [ite_eq_right hf]
    obtain ⟨y, a, b, rfl, uy, ha', hb', ya, yb, ab⟩ := tou_form h1 (Finset.mem_filter.2 ⟨ht, fun k => hf (mem_full.2 ⟨ht, k⟩)⟩)
    have ha := active_pos hx ha'
    have hb := active_pos hx hb'
    have hy : ¬0 < cosSq (x u) (x y) := fun k => (cosSq_pos_iff hx y).1 k uy.2
    have y0 : cosSq (x u) (x y) = 0 := le_antisymm (not_lt.1 hy) (CapCircles.cosSq_nonneg' (x u) (x y))
    rw [Finset.sum_insert (by simp [ya.1, yb.1]), Finset.sum_insert (by simp [ab.1]), Finset.sum_singleton, y0, zero_add] at cs
    have m := mis_pair hx hd T.p_nonneg T.w_nonneg T.w_le hy ha hb ab.2
    rw [T.sum] at m
    have i := internal_sum (dir := dir) T ya.1 yb.1 ab.1 ht
    have py : ¬Priv (orthGraph x) u y := fun k => (mem_act.1 k.1).2 uy
    have c1 : (y, a) ∉ con x u := fun k => (mem_act.1 (con_act k).1).2 uy
    have c2 : (y, b) ∉ con x u := fun k => (mem_act.1 (con_act k).1).2 uy
    rw [ite_eq_right fun k => c1 k.1, ite_eq_right fun k => c2 k.1] at i
    have f2 := T.pair2 _ _ ha hb cs
    have f0 := T.pair0 _ _ ha hb cs
    have o3 := bl ha hb ab.2
    have n3 := bot_nonneg (x := x) (u := u) p w dir T.p_nonneg (q := (a, b))
    change bot p w dir x u (a, b) ≤ _ at o3
    refine ⟨?_, by have := T.missF2 _ _ ha hb cs; linarith⟩
    have i : (∑ q ∈ con x u with q.1 ∈ ({y, a, b} : Finset V) ∧ q.2 ∈ ({y, a, b} : Finset V), bot p w dir x u q) / 2 ≤ if ¬Priv (orthGraph x) u a ∧ ¬Priv (orthGraph x) u b then bot p w dir x u (a, b) else 0 := by
      refine i.trans ?_
      by_cases h : ¬Priv (orthGraph x) u a ∧ ¬Priv (orthGraph x) u b
      · rw [ite_eq_left h]; split_ifs <;> linarith
      · rw [ite_eq_right h, ite_eq_right fun k => h k.2]; norm_num
    rw [Finset.card_filter, Finset.sum_insert (by simp [ya.1, yb.1]), Finset.sum_insert (by simp [ab.1]), Finset.sum_singleton]
    by_cases pa : Priv (orthGraph x) u a <;> by_cases pb : Priv (orthGraph x) u b <;>
      simp only [py, pa, pb, not_true_eq_false, not_false_eq_true, and_true, true_and, and_false, false_and, ite_true, ite_false, and_self] at i ⊢ <;> push_cast <;> linarith

/-- The contacts inside no base that avoids `u`. -/
noncomputable def ext' (x : V → E) (u : V) : Finset (V × V) := {q ∈ con x u | ¬∃ t ∈ avoid (orthGraph x) u, q.1 ∈ t ∧ q.2 ∈ t}

lemma ext_card (h1 : OneCommon (orthGraph x)) :
    (ext' x u).card + 6 * (full (orthGraph x) u).card + 2 * (tou (orthGraph x) u).card ≤ (ed (orthGraph x).Adj (act (orthGraph x) u)).card := by
  have dj : Disjoint (ext' x u) ((avoid (orthGraph x) u).biUnion fun t => ({a ∈ t | a ∈ act (orthGraph x) u} : Finset V).offDiag) := Finset.disjoint_left.2 fun q k1 k2 => by
    obtain ⟨t, ht, k⟩ := Finset.mem_biUnion.1 k2
    simp only [Finset.mem_offDiag, Finset.mem_filter] at k
    exact (Finset.mem_filter.1 k1).2 ⟨t, ht, k.1.1, k.2.1.1⟩
  have c := Finset.card_le_card (show ext' x u ∪ ((avoid (orthGraph x) u).biUnion fun t => ({a ∈ t | a ∈ act (orthGraph x) u} : Finset V).offDiag) ⊆ ed (orthGraph x).Adj (act (orthGraph x) u) from
    Finset.union_subset (fun q hq => mem_ed.2 (con_act (Finset.mem_filter.1 hq).1)) fun q hq => by
      obtain ⟨t, ht, k⟩ := Finset.mem_biUnion.1 hq
      simp only [Finset.mem_offDiag, Finset.mem_filter] at k
      exact mem_ed.2 ⟨k.1.2, k.2.1.2, (mem_bases.1 (mem_avoid.1 ht).1).isClique k.1.1 k.2.1.1 k.2.2⟩)
  rw [Finset.card_union_of_disjoint dj, internal_card h1] at c
  omega

/-- **(2) and (5) of 068b together.**  Twice the number of events is at most the sum of the prices. -/
theorem total (ks : IsKS x) (h1 : OneCommon (orthGraph x)) (T : Priced p w P A B C D F) (hD : 0 ≤ D) (hC0 : 0 ≤ C) :
    2000000 ≤ A * (full (orthGraph x) u).card + B * (tou (orthGraph x) u).card - D * (∑ t ∈ avoid (orthGraph x) u, ({a ∈ t | Priv (orthGraph x) u a} : Finset V).card : ℕ) +
      C * (ext' x u).card / 2 + F * ({t ∈ bases (orthGraph x) | t ⊆ H (orthGraph x) u} : Finset (Finset V)).card + C * (ed (orthGraph x).Adj (H (orthGraph x) u)).card / 2 := by
  have hx : Cutting.IsRays x := ⟨ks.ne_zero, ks.not_parallel⟩
  obtain ⟨dir, hd⟩ := exists_dir (hx.ne_zero u)
  have hd : IsDir x u dir := hd
  have av := average (u := u) dir ks (w := w) T.p_nonneg
  rw [T.sum] at av
  have b0 : ∀ q, 0 ≤ bot p w dir x u q := fun q => bot_nonneg p w dir T.p_nonneg
  have ct : ∀ q ∈ con x u, 1000000 * bot p w dir x u q ≤ P * C := fun q hq => by
    obtain ⟨a1, a2, a3⟩ := con_act hq
    have := bot_le hx hd T.p_nonneg T.w_nonneg T.w_le (active_pos hx a1) (active_pos hx a2) a3.2
    have := T.contact _ _ (active_pos hx a1) (active_pos hx a2) (NineRequired.cosSq_add_le (hx.ne_zero _) (hx.ne_zero _) (hx.ne_zero u) a3.2)
    change 1000000 * ∑ i, _ ≤ _
    linarith
  -- split
  have e1 : ∑ t ∈ avoid (orthGraph x) u, mis p w dir x u t * hB x u t = ∑ t ∈ avoid (orthGraph x) u, mis p w dir x u t + ∑ t ∈ avoid (orthGraph x) u with t ⊆ H (orthGraph x) u, mis p w dir x u t := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by unfold hB; split_ifs <;> ring
  have e2 : ∑ q ∈ con x u, bot p w dir x u q * hC x u q = ∑ q ∈ con x u, bot p w dir x u q + ∑ q ∈ con x u with q.1 ∈ H (orthGraph x) u ∧ q.2 ∈ H (orthGraph x) u, bot p w dir x u q := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by unfold hC; split_ifs <;> ring
  have e3 : ∑ q ∈ con x u, bot p w dir x u q = ∑ t ∈ avoid (orthGraph x) u, ∑ q ∈ con x u with q.1 ∈ t ∧ q.2 ∈ t, bot p w dir x u q + ∑ q ∈ ext' x u, bot p w dir x u q := by
    rw [← Finset.sum_filter_add_sum_filter_not (con x u) (fun q => ∃ t ∈ avoid (orthGraph x) u, q.1 ∈ t ∧ q.2 ∈ t)]
    congr 1
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext q; simp only [Finset.mem_filter, Finset.mem_biUnion]; tauto
    · intro s hs t ht st
      rw [Function.onFun, Finset.disjoint_left]
      intro q k1 k2
      obtain ⟨k1, k3, k4⟩ := Finset.mem_filter.1 k1
      obtain ⟨-, k5, k6⟩ := Finset.mem_filter.1 k2
      exact st (h1.eq_of_two (mem_avoid.1 hs).1 (mem_avoid.1 ht).1 (con_ne k1) k3 k4 k5 k6)
  have p1 := Finset.sum_le_sum fun t ht => (base_price hx h1 T hd hD (t := t) ht).1
  have p2 := Finset.sum_le_sum fun q (hq : q ∈ ext' x u) => ct q (Finset.mem_filter.1 hq).1
  have p3 := Finset.sum_le_sum fun t (ht : t ∈ (avoid (orthGraph x) u).filter fun t => t ⊆ H (orthGraph x) u) => (base_price hx h1 T hd hD (t := t) (Finset.mem_filter.1 ht).1).2
  have p4 := Finset.sum_le_sum fun q (hq : q ∈ (con x u).filter fun q => q.1 ∈ H (orthGraph x) u ∧ q.2 ∈ H (orthGraph x) u) => ct q (Finset.mem_filter.1 hq).1
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at p2 p3 p4
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div] at p1
  have ef : ∑ t ∈ avoid (orthGraph x) u, (if t ∈ full (orthGraph x) u then A else B) = (full (orthGraph x) u).card * A + (tou (orthGraph x) u).card * B := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    congr 4
    · ext t; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(mem_full.1 h).1, h⟩⟩
    · ext t; simp only [Finset.mem_filter, mem_tou, mem_full]; tauto
  rw [ef] at p1
  have T3 : (((avoid (orthGraph x) u).filter fun t => t ⊆ H (orthGraph x) u).card : ℝ) = ({t ∈ bases (orthGraph x) | t ⊆ H (orthGraph x) u} : Finset (Finset V)).card := by
    congr 2; ext t; simp only [Finset.mem_filter, mem_avoid]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun k => not_self u (h.2 k)⟩, h.2⟩⟩
  have T4 : (((con x u).filter fun q => q.1 ∈ H (orthGraph x) u ∧ q.2 ∈ H (orthGraph x) u).card : ℝ) ≤ (ed (orthGraph x).Adj (H (orthGraph x) u)).card := by
    exact_mod_cast Finset.card_le_card fun q hq => by
      obtain ⟨k1, k2, k3⟩ := Finset.mem_filter.1 hq
      exact mem_ed.2 ⟨k2, k3, (con_act k1).2.2⟩
  rw [T3] at p3
  have p4 := p4.trans (mul_le_mul_of_nonneg_right T4 (mul_nonneg T.pos.le hC0))
  rw [e1, e2, e3] at av
  push_cast
  refine le_of_mul_le_mul_left ?_ T.pos
  linarith
end

end SelectedAfterDeletion
