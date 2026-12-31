import EqualPairs.OddStatement
import EqualPairs.OddData
import ThreeColours.Eighteen

/-!
# Odd covers (057zzbg): proofs

READ THIS.  `oneInBase`: a colouring has exactly one 1 in a base; `sum_times`: so the counts in a base add up to the number of colourings.  From these `threeIsProper`, `threeOneOne`.  `reduction`: the rays in no base, one after the
other.  `fiveSuffice`: the exceptions of 073 and 073c, by the kernel.
-/

open TriangleRules Finset
open SevenAndThree (RealRays)
open ThreeColours

namespace EqualPairs

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

@[simp] theorem times_nil (v : V) : times [] v = 0 := rfl
theorem times_cons (c : Finset V) (L : List (Finset V)) (v : V) : times (c :: L) v = times L v + if v ∈ c then 1 else 0 := by simp [times, List.countP_cons]

theorem oneInBase {c t : Finset V} (h : IsColouring G c) (ht : G.IsNClique 3 t) : (∑ v ∈ t, if v ∈ c then 1 else 0) = 1 := by
  obtain ⟨v, hv, hc⟩ := h.meets t ht
  rw [sum_eq_single v (fun w hw wv => if_neg fun hw' => h.apart w hw' v hc (ht.1 hw hv wv)) (fun k => (k hv).elim), if_pos hc]

theorem sum_times {t : Finset V} (ht : G.IsNClique 3 t) : ∀ L : List (Finset V), (∀ c ∈ L, IsColouring G c) → ∑ v ∈ t, times L v = L.length
  | [], _ => by simp
  | c :: L, h => by
    simp only [times_cons, sum_add_distrib, List.length_cons]
    rw [sum_times ht L fun c hc => h c (List.mem_cons_of_mem _ hc), oneInBase (h c List.mem_cons_self) ht]

/-- Two joined vertices are never 1 together. -/
theorem times_adj {v w : V} (vw : G.Adj v w) : ∀ L : List (Finset V), (∀ c ∈ L, IsColouring G c) → times L v + times L w ≤ L.length
  | [], _ => by simp
  | c :: L, h => by
    have := times_adj vw L fun c hc => h c (List.mem_cons_of_mem _ hc)
    have := (h c List.mem_cons_self).apart v
    simp only [times_cons, List.length_cons]
    split_ifs with a b
    · exact (this a w b vw).elim
    all_goals omega

theorem OddCover.add_two {n : ℕ} (n0 : n ≠ 0) (h : OddCover G n) : OddCover G (n + 2) := by
  obtain ⟨L, l, hc, ho⟩ := h
  rcases L with _ | ⟨c, L⟩
  · simp at l; omega
  · refine ⟨c :: c :: c :: L, by simp at l ⊢; omega, fun d hd => hc d (by simpa using hd), fun v => ?_⟩
    have := ho v
    simp only [times_cons] at this ⊢
    split_ifs at this ⊢ <;> (rw [Nat.odd_iff] at this ⊢; omega)

theorem threeIsProper : ThreeIsProper := by
  intro V _ _ G cov
  constructor
  · rintro ⟨L, l, hc, ho⟩
    have one : ∀ v, times L v = 1 := fun v => by
      obtain ⟨t, ht, hv⟩ := cov v
      have s := sum_times ht L hc
      have k : ∑ w ∈ t, times L w = times L v + ∑ w ∈ t.erase v, times L w := (add_sum_erase _ _ hv).symm
      have g : (t.erase v).card • 1 ≤ ∑ w ∈ t.erase v, times L w := card_nsmul_le_sum _ _ _ fun w _ => (ho w).pos
      rw [card_erase_of_mem hv, ht.2] at g
      have := (ho v).pos
      simp only [smul_eq_mul] at g; omega
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 l
    refine ⟨SimpleGraph.Coloring.mk (fun v => if v ∈ a then (0 : Fin 3) else if v ∈ b then 1 else 2) fun {v w} vw e => ?_⟩
    have ov := one v; have ow := one w
    simp only [times_cons, times_nil] at ov ow
    have ha := (hc a (by simp)).apart v; have hb := (hc b (by simp)).apart v; have hc' := (hc c (by simp)).apart v
    by_cases va : v ∈ a <;> by_cases wa : w ∈ a <;> by_cases vb : v ∈ b <;> by_cases wb : w ∈ b <;> by_cases vc : v ∈ c <;> by_cases wc : w ∈ c <;> simp_all
  · rintro ⟨χ⟩
    refine ⟨(List.finRange 3).map fun k => univ.filter fun v => χ v = k, by simp, fun c hc => ?_, fun v => ?_⟩
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc; exact oneLabel V G χ k
    · have : ∀ k : Fin 3, Odd (List.countP (fun j => decide (k = j)) (List.finRange 3)) := by decide
      have := this (χ v)
      rw [times, List.countP_map]; convert this using 3; simp

theorem threeOneOne : ThreeOneOne := by
  intro V _ _ G L l hc ho
  have key : ∀ t, G.IsNClique 3 t → ∃ v ∈ t, times L v = 3 ∧ ∀ w ∈ t, w ≠ v → times L w = 1 := fun t ht => by
    have s := sum_times ht L hc
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
    rw [sum_insert (by simp [hab.ne, hac.ne]), sum_insert (by simp [hbc.ne]), sum_singleton, l] at s
    have oa := Nat.odd_iff.1 (ho a); have ob := Nat.odd_iff.1 (ho b); have oc := Nat.odd_iff.1 (ho c)
    rcases (by omega : times L a = 3 ∧ times L b = 1 ∧ times L c = 1 ∨ times L a = 1 ∧ times L b = 3 ∧ times L c = 1 ∨ times L a = 1 ∧ times L b = 1 ∧ times L c = 3) with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨a, by simp, h1, fun w hw n => by simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl <;> first | exact (n rfl).elim | assumption⟩
    · exact ⟨b, by simp, h2, fun w hw n => by simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl <;> first | exact (n rfl).elim | assumption⟩
    · exact ⟨c, by simp, h3, fun w hw n => by simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl <;> first | exact (n rfl).elim | assumption⟩
  refine ⟨key, fun v hv w hw vw => ?_, fun t ht => ?_⟩
  · have := times_adj vw L hc
    simp only [mem_filter, mem_univ, true_and] at hv hw; omega
  · obtain ⟨v, hv, h, -⟩ := key t ht; exact ⟨v, hv, by simp [h]⟩

theorem reduction : Reduction := by
  intro V _ _ G S hS ⟨n, hn, L, l, hc, ho⟩ one
  have step : ∀ U : Finset V, Disjoint U S → ∃ L' : List (Finset V), Odd L'.length ∧ (∀ c ∈ L', IsColouring G c) ∧ ∀ v, Odd (times L' v) ↔ v ∈ S ∪ U := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      refine fun _ => ⟨L, l ▸ hn, fun c h => (hc c h).1, fun v => ?_⟩
      rw [union_empty]
      refine ⟨fun h => ?_, ho v⟩
      by_contra k
      have z : times L v = 0 := List.countP_eq_zero.2 fun c h => by simpa using fun m => k ((hc c h).2 m)
      rw [z] at h; exact absurd h (by decide)
    | insert u U hu ih =>
      intro d
      rw [disjoint_insert_left] at d
      obtain ⟨L', l', c', o'⟩ := ih d.2
      obtain ⟨c, h, uc⟩ := one u d.1
      refine ⟨c :: c.erase u :: L', by simpa [Nat.odd_add] using l', fun e he => ?_, fun v => ?_⟩
      · simp only [List.mem_cons] at he
        rcases he with rfl | rfl | he
        · exact h
        · refine ⟨fun v hv w hw => h.apart v (mem_of_mem_erase hv) w (mem_of_mem_erase hw), fun t ht => ?_⟩
          obtain ⟨v, hv, k⟩ := h.meets t ht
          exact ⟨v, hv, mem_erase.2 ⟨fun e => d.1 (e ▸ hS t ht hv), k⟩⟩
        · exact c' e he
      · have o := o' v
        simp only [times_cons, mem_erase, mem_union, mem_insert] at o ⊢
        by_cases e : v = u
        · subst e
          simp only [uc, ne_eq, not_true_eq_false, false_and, if_false, if_true, add_zero, true_or, or_true, iff_true]
          have : ¬Odd (times L' v) := fun k => (o.1 k).elim d.1 hu
          rw [Nat.not_odd_iff_even] at this; exact this.add_one
        · by_cases k : v ∈ c
          · simp only [k, e, ne_eq, not_false_eq_true, and_self, if_true, false_or]
            rw [← o, Nat.odd_iff, Nat.odd_iff]; omega
          · simp only [k, e, and_false, if_false, add_zero, false_or]; exact o
  obtain ⟨L', l', c', o'⟩ := step Sᶜ disjoint_compl_left
  exact ⟨_, l', L', rfl, c', fun v => (o' v).2 (by simp)⟩

theorem fewerConditions : FewerConditions := fun V _ G H n le ⟨L, l, hc, ho⟩ =>
  ⟨L, l, fun c h => ⟨fun v hv w hw k => (hc c h).apart v hv w hw (le k), fun t ht => (hc c h).meets t (ht.mono le)⟩, ho⟩

/-! ### Modulo two -/

/-- The sum of the indicators. -/
def total (L : List (Finset V)) : V → ZMod 2 := (L.map indicator).sum

theorem total_apply (v : V) : ∀ L : List (Finset V), total L v = times L v
  | [] => by simp [total]
  | c :: L => by
    have := total_apply v L
    simp only [total, List.map_cons, List.sum_cons, Pi.add_apply] at this ⊢
    rw [this, times_cons, indicator]; push_cast; ring

theorem total_one {L : List (Finset V)} : (total L = fun _ => 1) ↔ ∀ v, Odd (times L v) := by
  rw [funext_iff]
  exact forall_congr' fun v => by rw [total_apply, ZMod.natCast_eq_one_iff_odd]

theorem affineHull : AffineHull := by
  intro V _ _ G
  set A := {u : V → ZMod 2 | ∃ c, IsColouring G c ∧ u = indicator c}
  constructor
  · rintro ⟨n, hn, L, l, hc, ho⟩
    rw [← total_one.2 ho]
    have : ∀ m, ∀ L : List (Finset V), L.length = 2 * m + 1 → (∀ c ∈ L, IsColouring G c) → total L ∈ affineSpan (ZMod 2) A := by
      intro m
      induction m with
      | zero =>
        intro L l hc
        obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 l
        have : total [c] = indicator c := by simp [total]
        rw [this]; exact subset_affineSpan _ _ ⟨c, hc c (by simp), rfl⟩
      | succ m ih =>
        intro L l hc
        rcases L with _ | ⟨c, _ | ⟨d, L⟩⟩
        · simp at l
        · simp at l
        · have := AffineSubspace.smul_vsub_vadd_mem _ (1 : ZMod 2) (subset_affineSpan (ZMod 2) A ⟨c, hc c (by simp), rfl⟩) (subset_affineSpan (ZMod 2) A ⟨d, hc d (by simp), rfl⟩)
            (ih L (by simp at l; omega) fun e he => hc e (by simp [he]))
          convert this using 1
          funext v
          simp only [total, List.map_cons, List.sum_cons, Pi.add_apply, vsub_eq_sub, vadd_eq_add, one_smul, Pi.sub_apply]
          rw [CharTwo.sub_eq_add]; ring
    obtain ⟨m, hm⟩ := hn
    exact this m L (l.trans hm) hc
  · intro h
    suffices k : ∀ u ∈ affineSpan (ZMod 2) A, ∃ L : List (Finset V), Odd L.length ∧ (∀ c ∈ L, IsColouring G c) ∧ total L = u by
      obtain ⟨L, l, hc, e⟩ := k _ h
      exact ⟨_, l, L, rfl, hc, total_one.1 e⟩
    intro u hu
    refine affineSpan_induction hu (fun u hu => ?_) fun r p q s hp hq hs => ?_
    · obtain ⟨c, hc, rfl⟩ := hu; exact ⟨[c], by simp, by simpa using hc, by simp [total]⟩
    · obtain ⟨L1, l1, c1, rfl⟩ := hp; obtain ⟨L2, l2, c2, rfl⟩ := hq; obtain ⟨L3, l3, c3, rfl⟩ := hs
      rcases (by revert r; decide : r = 0 ∨ r = 1) with rfl | rfl
      · exact ⟨L3, l3, c3, by simp⟩
      · refine ⟨L1 ++ L2 ++ L3, ?_, fun c hc => ?_, ?_⟩
        · rw [List.length_append, List.length_append]; exact (l1.add_odd l2).add_odd l3
        · simp only [List.mem_append] at hc; rcases hc with (hc | hc) | hc
          exacts [c1 c hc, c2 c hc, c3 c hc]
        · funext v
          simp only [total, List.map_append, List.sum_append, Pi.add_apply, vsub_eq_sub, vadd_eq_add, one_smul, Pi.sub_apply]
          rw [CharTwo.sub_eq_add]

theorem parity : Parity := by
  intro V _ _ G ⟨n, hn, L, l, hc, ho⟩
  have sum : ∀ w : V → ZMod 2, (L.map fun c => ∑ v ∈ c, w v).sum = ∑ v, w v := fun w => by
    have e : ∀ L : List (Finset V), (L.map fun c => ∑ v ∈ c, w v).sum = ∑ v, (times L v : ZMod 2) * w v := by
      intro L
      induction L with
      | nil => simp
      | cons c L ih =>
        rw [List.map_cons, List.sum_cons, ih]
        simp only [times_cons, Nat.cast_add, add_mul, sum_add_distrib, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
        ring
    rw [e]; exact sum_congr rfl fun v _ => by rw [(ZMod.natCast_eq_one_iff_odd).2 (ho v), one_mul]
  have const : ∀ (w : V → ZMod 2) (β : ZMod 2), (∀ c ∈ L, ∑ v ∈ c, w v = β) → ∑ v, w v = β := fun w β h => by
    rw [← sum w, List.map_congr_left h, List.map_const', List.sum_replicate, l, nsmul_eq_mul, (ZMod.natCast_eq_one_iff_odd).2 hn, one_mul]
  have main : ∀ w : V → ZMod 2, ∃ c, IsColouring G c ∧ ∑ v ∈ c, w v = ∑ v, w v := fun w => by
    by_contra k; push Not at k
    have two : ∀ a b : ZMod 2, a ≠ b → a = b + 1 := by decide
    have := const w (∑ v, w v + 1) fun c h => two _ _ (k c (hc c h))
    exact absurd (left_eq_add.1 this) (by decide)
  refine ⟨main, fun H => ?_, fun w β h => const w β fun c k => h c (hc c k)⟩
  obtain ⟨c, h, e⟩ := main fun v => if v ∈ H then 1 else 0
  refine ⟨c, h, ?_⟩
  rw [sum_ite_mem, sum_ite_mem, univ_inter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, inter_comm] at e
  exact (ZMod.natCast_eq_natCast_iff' _ _ 2).1 e

theorem OddCover.iso {W : Type} [DecidableEq W] {H : SimpleGraph W} (e : G ≃g H) {n : ℕ} (h : OddCover G n) : OddCover H n := by
  obtain ⟨L, l, hc, ho⟩ := h
  refine ⟨L.map fun c => c.map e.toEquiv.toEmbedding, by simpa using l, fun c h => ?_, fun w => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h; exact (hc d hd).iso e
  · have := ho (e.symm w)
    rw [times] at this ⊢
    rw [List.countP_map]; convert this using 3
    rw [Function.comp, decide_eq_decide, mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩; simpa using hv
    · exact fun h => ⟨_, h, by simp⟩
end

/-! ### The exceptions -/

def fiveOk (n : ℕ) (g l : List ℕ) : Bool := l.length == 5 && l.all (okCol n g) && (List.range n).all fun i => l.countP (fun m => m.testBit i) % 2 == 1

theorem five_of {n : ℕ} {g l : List ℕ} (h : fiveOk n g l = true) : OddCover (maskGraph n g) 5 := by
  simp only [fiveOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨l.map (setOf n), by simpa using h.1.1, fun c hc => ?_, fun v => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hc; exact okCol_iff.1 (h.1.2 m hm)
  · rw [times, List.countP_map, Nat.odd_iff, ← h.2 v v.2]
    congr 2; ext m; simp [mem_setOf]

set_option maxRecDepth 100000 in
theorem ok17 : ∀ g ∈ rows17, ∃ l ∈ fives17, fiveOk 17 g l = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok18 : ∀ h : Fin 77, fiveOk 18 (row h) (fives18.getD h []) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem okChoice : ∀ a : Fin 4 → Fin 3, fiveOk 17 (maskOf a) (fivesChoice.getD (27 * (a 0).val + 9 * (a 1).val + 3 * (a 2).val + (a 3).val) []) = true := by decide +kernel

theorem fiveSuffice (h16 : Search16) (h17 : Search17) (h18 : Search18) : FiveSuffice := by
  intro V _ _ x hx cov n
  by_cases c3 : (orthGraph x).Colorable 3
  · exact ((threeIsProper V _ cov).2 c3).add_two (by decide)
  · have : ¬Fintype.card V ≤ 16 := fun h => c3 (threeColours16 h16 V x hx cov h)
    rcases (by omega : Fintype.card V = 17 ∨ Fintype.card V = 18) with h | h
    · obtain ⟨g, hg, ⟨e⟩⟩ := Survivors.apply h17 hx cov h c3
      obtain ⟨l, -, k⟩ := ok17 g hg; exact (five_of k).iso e
    · obtain ⟨g, hg, ⟨e⟩⟩ := Survivors.apply h18 hx cov h c3
      obtain ⟨k, rfl⟩ := rows_index g hg; exact (five_of (ok18 k)).iso e

theorem fiveSharp : FiveSharp := fun a => by
  obtain ⟨h1, h2, h3, -⟩ := allChoices a
  have g : orthGraph (shape a) = maskGraph 17 (maskOf a) := by ext i j; exact shape_adj.trans (choice_adj a i j)
  have n3 : ¬OddCover (orthGraph (shape a)) 3 := fun k => h3 ((threeIsProper _ _ h2).1 k)
  refine ⟨h1, h2, by rw [g]; exact five_of (okChoice a), fun n hn on => ?_⟩
  rcases (by rw [Nat.odd_iff] at on; omega : n = 1 ∨ n = 3) with rfl | rfl
  · exact fun k => n3 (k.add_two (by decide))
  · exact n3

theorem oddThrough18 (h16 : Search16) (h17 : Search17) (h18 : Search18) (one : EveryRayOne) : OddThrough18 := by
  classical
  intro V _ _ x hx n
  have hS : RealRays (part x (inBase (orthGraph x))) := realRays_comp hx Subtype.val_injective
  obtain ⟨L, l, hc, ho⟩ := fiveSuffice h16 h17 h18 _ _ hS (covered_inBase x) (by rw [Fintype.card_coe]; exact (card_le_univ _).trans n)
  refine reduction V (orthGraph x) (inBase (orthGraph x)) (fun t ht => inBase_of ht) ⟨5, by decide, L.map fun c => c.map (Function.Embedding.subtype _), by simpa using l, fun c h => ?_, fun v hv => ?_⟩ fun v _ => one V x hx (by omega) v
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
    have := partial_of (hc d hd); exact ⟨partial_whole this, this.sub⟩
  · have := ho ⟨v, hv⟩
    rw [times] at this ⊢
    rw [List.countP_map]; convert this using 3
    simp [hv]

end EqualPairs
