import OddFive.Statement
import OddFive.Select
import SplitSlots.Uses

/-!
# An odd incidence cycle with three full triples: the theorems (math-model 056an)

No hypothesis is left open.
-/

open scoped InnerProductSpace
open SplitSlots
open SevenStarts (perpGraph)

namespace OddFive

/-- On a ring of five with at most three full contexts and no two consecutive binary ones, the binary ones are at distance two. -/
theorem pattern : ∀ f : ZMod 5 → Bool, (∀ i, f i = true ∨ f (i + 1) = true) → (Finset.univ.filter fun i => f i = true).card ≤ 3 →
    ∃ j, f j = false ∧ f (j + 1) = true ∧ f (j + 2) = false ∧ f (j + 3) = true ∧ f (j + 4) = true := by decide

section
variable {ι V : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {v : V → H} {t : Finset V} {x : V}

theorem spans_clique (h3 : Module.finrank ℝ H = 3) (h0 : ∀ a, v a ≠ 0) (ht : (perpGraph ℝ v).IsNClique 3 t) [DecidableEq H] (e : H) :
    OneFullTriple.Spans e (t.image v) := by
  have orth : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → ⟪v a, v b⟫_ℝ = 0 := fun a ha b hb ne => (ht.isClique ha hb ne).2
  refine ⟨fun y hy => ?_, fun y hy z hz ne => ?_, ?_⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy; exact h0 a
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hz
    exact orth a ha b hb fun e => ne (congrArg v e)
  · have : FiniteDimensional ℝ H := Module.finite_of_finrank_pos (by omega)
    have li : LinearIndependent ℝ fun a : t => v a := linearIndependent_of_ne_zero_of_inner_eq_zero (fun a => h0 a) fun a b h => orth a a.2 b b.2 fun e => h (Subtype.ext e)
    have ne : Nonempty t := by
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (by rw [ht.card_eq]; norm_num : 0 < t.card); exact ⟨⟨a, ha⟩⟩
    have := li.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_coe, ht.card_eq, h3])
    have e2 : ((t.image v : Finset H) : Set H) = Set.range fun a : t => v a := by ext y; simp
    rw [e2, this]; trivial

open Classical in
theorem active_image (hx : x ∉ t) : OneFullTriple.active (v x) (t.image v) = (t.filter fun a => ¬(perpGraph ℝ v).Adj x a).image v := by
  ext y
  simp only [OneFullTriple.active, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h⟩; exact ⟨a, ⟨ha, fun k => h k.2⟩, rfl⟩
  · rintro ⟨a, ⟨ha, h⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, fun k => h ⟨fun e => hx (e ▸ ha), k⟩⟩

end

section
variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {V : Type} {v : V → H} {T : ι → Finset V} {x : V}

variable (h3 : Module.finrank ℝ H = 3) (h0 : ∀ a, v a ≠ 0) (hp : ∀ a b, a ≠ b → ∀ r : ℝ, v b ≠ r • v a) (hT : ∀ i, (perpGraph ℝ v).IsNClique 3 (T i))
include h3 h0 hp hT

open Classical in
/-- **The hand theorem of 056an.**  `v` gives different rays of a real 3-space `H`, `T` lists orthogonal triples of them (finitely or infinitely many, with repetitions), `x` is prescribed at one.
Every perpendicular pair counts.  Suppose there are exactly three full contexts and at most six binary ones, each triple counted once; bases through `x` do not count.
If the incidence graph of contexts and eligible rays has a simple cycle through an odd number of contexts, then `x` can be selected: there is a selection of rays of the WHOLE space, no two
perpendicular, that contains `x` and exactly one ray of every listed triple. -/
theorem odd_cycle (hf : (fulls (perpGraph ℝ v) T x).encard = 3) (hb : (binaries (perpGraph ℝ v) T x).encard ≤ 6)
    {k : ℕ} {c : ZMod k → {i // x ∉ T i}} {r : ZMod k → V} (k1 : 1 < k) (ho : Odd k) (hr : Ring (ctx (perpGraph ℝ v) T x) k c r) :
    ∃ s : H → Prop, OneFullTriple.IsSelection s ∧ s (v x) ∧ ∀ i, ∃! a, a ∈ T i ∧ s (v a) := by
  set G := perpGraph ℝ v with hG
  have sq := SevenStarts.noSquare_perp h3 h0 hp
  have inj : Function.Injective v := fun a b h => by
    by_contra hne
    exact hp a b hne 1 (by rw [one_smul, h])
  obtain ⟨rfl, onring⟩ := hr.of_three sq hT hf k1 ho
  -- the positions of the binary contexts
  have three : (Finset.univ.filter fun i : ZMod 5 => Full G x (T (c i))).card ≤ 3 := by
    have b := Set.encard_le_encard (fulls_maps (G := G) (T := T) (x := x) c).image_subset
    rw [hr.fulls_inj.encard_image, hf] at b
    have e : {i | Full G x (T (c i))}.encard = ((Finset.univ.filter fun i => Full G x (T (c i))).card : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard]; congr 1; ext i; simp
    rw [e] at b
    exact_mod_cast b
  obtain ⟨j, j0, j1, j2, j3, j4⟩ := pattern (fun i => decide (Full G x (T (c i)))) (fun i => by simp only [decide_eq_true_eq]; exact hr.full_or sq hT k1 i) (by simp only [decide_eq_true_eq]; exact three)
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at j0 j1 j2 j3 j4
  -- eligible members
  let el : Finset V → Finset V := fun t => t.filter fun a => ¬G.Adj x a
  have mel : ∀ i, r i ∈ el (T (c i)) ∧ r (i + 1) ∈ el (T (c i)) := fun i =>
    ⟨Finset.mem_filter.2 ⟨(hr.mem i).1.1, (hr.mem i).1.2⟩, Finset.mem_filter.2 ⟨(hr.mem i).2.1, (hr.mem i).2.2⟩⟩
  have rne : ∀ i, r i ≠ r (i + 1) := fun i e => next_ne k1 i (hr.rays e).symm
  have fullel : ∀ t, Full G x t → el t = t := fun t h => Finset.filter_true_of_mem h
  have binel : ∀ i, ¬Full G x (T (c i)) → el (T (c i)) = {r i, r (i + 1)} := by
    intro i h
    refine (Finset.eq_of_subset_of_card_le (by
      intro a ha; rcases Finset.mem_insert.1 ha with rfl | ha
      · exact (mel i).1
      · rw [Finset.mem_singleton.1 ha]; exact (mel i).2) ?_).symm
    rw [Finset.card_pair (rne i)]
    have : el (T (c i)) ⊂ T (c i) := by
      refine Finset.filter_ssubset.2 ?_
      unfold Full at h; push Not at h
      obtain ⟨a, ha, h⟩ := h
      exact ⟨a, ha, fun k => k h⟩
    have := Finset.card_lt_card this
    rw [(hT _).card_eq] at this; omega
  have fullex : ∀ i, Full G x (T (c i)) → ∃ u, el (T (c i)) = {r i, r (i + 1), u} := by
    intro i h
    have m := mel i
    rw [fullel _ h] at m ⊢
    have c1 : (((T (c i)).erase (r i)).erase (r (i + 1))).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨(rne i).symm, m.2⟩), Finset.card_erase_of_mem m.1, (hT _).card_eq]
    obtain ⟨u, hu⟩ := Finset.card_eq_one.1 c1
    refine ⟨u, ?_⟩
    rw [show ({r i, r (i + 1), u} : Finset V) = insert (r i) (insert (r (i + 1)) {u}) from rfl, ← hu,
      Finset.insert_erase (Finset.mem_erase.2 ⟨(rne i).symm, m.2⟩), Finset.insert_erase m.1]
  -- the list of contexts, as sets of vectors
  have fin : (fulls G T x ∪ binaries G T x).Finite :=
    (Set.finite_of_encard_eq_coe (k := 3) hf).union (Set.finite_of_encard_le_coe (k := 6) hb)
  set F : Finset (Finset H) := fin.toFinset.image fun t => t.image v with hF
  have memF : ∀ {t}, t ∈ fulls G T x ∪ binaries G T x → t.image v ∈ F := fun h => Finset.mem_image_of_mem _ (fin.mem_toFinset.2 h)
  have exF : ∀ q ∈ F, ∃ t, (x ∉ t ∧ ∃ i, T i = t) ∧ (Full G x t ∨ t ∈ binaries G T x) ∧ t.image v = q := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    rcases fin.mem_toFinset.1 ht with h | h
    · exact ⟨t, ⟨h.1, h.2.2⟩, Or.inl h.2.1, rfl⟩
    · exact ⟨t, ⟨h.1, h.2.2⟩, Or.inr h, rfl⟩
  have n0 := norm_pos_iff.2 (h0 x)
  have i0 := inv_ne_zero n0.ne'
  set e := ‖v x‖⁻¹ • v x with he
  have he1 : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne']
  have ac : ∀ t, x ∉ t → OneFullTriple.active e (t.image v) = (el t).image v := fun t ht => by rw [he, OneFullTriple.active_smul i0, active_image ht]
  have acc : ∀ t, x ∉ t → (OneFullTriple.active e (t.image v)).card = (el t).card := fun t ht => by rw [ac t ht, Finset.card_image_of_injective _ inj]
  have mring : ∀ i, (T (c i)).image v ∈ F := fun i => memF (by
    by_cases h : Full G x (T (c i))
    · exact Or.inl ⟨(c i).2, h, _, rfl⟩
    · exact Or.inr ⟨(c i).2, h, _, rfl⟩)
  have full3 : ∀ i, Full G x (T (c i)) → (OneFullTriple.active e ((T (c i)).image v)).card = 3 := fun i h => by rw [acc _ (c i).2, fullel _ h, (hT _).card_eq]
  have bin2 : ∀ i, ¬Full G x (T (c i)) → (OneFullTriple.active e ((T (c i)).image v)).card = 2 := fun i h => by rw [acc _ (c i).2, binel i h, Finset.card_pair (rne i)]
  have s2 : j + 1 + 1 = j + 2 := by ring
  have s3 : j + 2 + 1 = j + 3 := by ring
  have s4 : j + 3 + 1 = j + 4 := by ring
  have s5 : j + 4 + 1 = j := by rw [add_assoc, show (4 : ZMod 5) + 1 = 0 by decide, add_zero]
  obtain ⟨u, hu⟩ := fullex (j + 1) j1
  obtain ⟨z, hz⟩ := fullex (j + 3) j3
  obtain ⟨w, hw⟩ := fullex (j + 4) j4
  rw [s2] at hu; rw [s4] at hz; rw [s5] at hw
  have b1 := binel j j0
  have b3 := binel (j + 2) j2
  rw [s3] at b3
  obtain ⟨s, hs, se, k2⟩ := select_five h3 he1 F (fun q hq => by
      obtain ⟨t, ⟨-, i, rfl⟩, -, rfl⟩ := exF q hq
      exact spans_clique h3 h0 (hT i) e)
    (a := v (r j)) (b := v (r (j + 1))) (c := v (r (j + 2))) (d := v (r (j + 3))) (y := v (r (j + 4))) (u := v u) (w := v w) (z := v z)
    (mring j) (mring (j + 1)) (mring (j + 2)) (mring (j + 3)) (mring (j + 4))
    (by rw [ac _ (c j).2, b1]; simp [Finset.image_insert]) (by rw [ac _ (c (j + 1)).2, hu]; simp [Finset.image_insert])
    (by rw [ac _ (c (j + 2)).2, b3]; simp [Finset.image_insert]) (by rw [ac _ (c (j + 3)).2, hz]; simp [Finset.image_insert])
    (by rw [ac _ (c (j + 4)).2, hw]; simp [Finset.image_insert])
    (bin2 _ j0) (full3 _ j1) (bin2 _ j2) (full3 _ j3) (full3 _ j4)
    (fun h => by
      have h1 := hr.contexts (ctx_eq (G := G) (Finset.image_injective inj h))
      have : (2 : ZMod 5) = 0 := by simpa using h1
      exact absurd this (by decide))
    (fun q hq h => by
      obtain ⟨t, ⟨xt, i, rfl⟩, -, rfl⟩ := exF q hq
      have ft : Full G x (T i) := by
        rw [acc _ xt] at h
        have : el (T i) = T i := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [(hT i).card_eq]; exact h)
        exact fun a ha => (Finset.mem_filter.1 (this.symm ▸ ha : a ∈ el (T i))).2
      obtain ⟨i', hi'⟩ := onring _ ⟨xt, ft, i, rfl⟩
      rw [← hi'] at ft ⊢
      obtain ⟨m, rfl⟩ : ∃ m, i' = j + m := ⟨i' - j, by ring⟩
      have ms : ∀ m : ZMod 5, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by decide
      rcases ms m with rfl | rfl | rfl | rfl | rfl
      · exact absurd (by simpa using ft) j0
      · exact Or.inl rfl
      · exact absurd ft j2
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl))
    (by
      have sub : OneFullTriple.pairSets e F ⊆ ((Set.finite_of_encard_le_coe (k := 6) hb).toFinset).image fun t => t.image v := by
        intro q hq
        obtain ⟨hq, h2⟩ := Finset.mem_filter.1 hq
        obtain ⟨t, ⟨xt, i, rfl⟩, h | h, rfl⟩ := exF q hq
        · rw [acc _ xt, fullel _ h, (hT i).card_eq] at h2; omega
        · exact Finset.mem_image_of_mem _ ((Set.finite_of_encard_le_coe (k := 6) hb).mem_toFinset.2 h)
      refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
      rw [(Set.finite_of_encard_le_coe (k := 6) hb).encard_eq_coe_toFinset_card] at hb
      exact_mod_cast hb)
  have sx : s (v x) := (hs.line _ _ i0).1 se
  refine ⟨s, hs, sx, fun i => ?_⟩
  obtain ⟨a, ha, sa⟩ : ∃ a ∈ T i, s (v a) := by
    by_cases xi : x ∈ T i
    · exact ⟨x, xi, sx⟩
    · have : (T i).image v ∈ F := memF (by
        by_cases h : Full G x (T i)
        · exact Or.inl ⟨xi, h, i, rfl⟩
        · exact Or.inr ⟨xi, h, i, rfl⟩)
      obtain ⟨q, ⟨hq, sq⟩, -⟩ := k2 _ this
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨a, ha, sq⟩
  refine ⟨a, ⟨ha, sa⟩, fun b hb => ?_⟩
  by_contra ne
  exact hs.orth _ _ (h0 b) (h0 a) ((hT i).isClique hb.1 ha ne).2 ⟨hb.2, sa⟩

/-- **The hand theorem in the terms of `SplitSlots`.** -/
theorem odd_cycle_colouring (hf : (fulls (perpGraph ℝ v) T x).encard = 3) (hb : (binaries (perpGraph ℝ v) T x).encard ≤ 6)
    (hr : ¬NoOddRing (ctx (perpGraph ℝ v) T x)) : ∃ S, ColouringAt (perpGraph ℝ v) T x S := by
  unfold NoOddRing at hr
  push Not at hr
  obtain ⟨k, k1, ho, c, r, hr⟩ := hr
  obtain ⟨s, hs, sx, h⟩ := odd_cycle h3 h0 hp hT hf hb k1 ho hr
  exact ⟨{a | s (v a)}, fun a ha b hb hab => hs.orth _ _ (h0 a) (h0 b) hab.2 ⟨ha, hb⟩, sx, h⟩

/-- **The consequence, by 056al: repeated slots may be chosen independently.**  With at most three full and at most six binary contexts, `x` can be at one in a colouring if and only if one can pick an
eligible slot in every context, independently for every occurrence of a ray, such that no two picks from disjoint bases are perpendicular. -/
theorem independent_slots (hf : (fulls (perpGraph ℝ v) T x).encard ≤ 3) (hb : (binaries (perpGraph ℝ v) T x).encard ≤ 6) :
    (∃ S, ColouringAt (perpGraph ℝ v) T x S) ↔ ∃ f, SlotChoice (perpGraph ℝ v) (miss T x) (nbr (perpGraph ℝ v) x) f := by
  by_cases hr : NoOddRing (ctx (perpGraph ℝ v) T x)
  · exact rays_split_at h3 h0 hp le_rfl hT hr
  · have hf : (fulls (perpGraph ℝ v) T x).encard = 3 := by
      refine hf.antisymm ?_
      by_contra h
      refine hr (noOddRing_of_two (SevenStarts.noSquare_perp h3 h0 hp) hT ?_)
      exact Order.le_of_lt_add_one (by rw [show (2 : ℕ∞) + 1 = 3 by norm_num]; exact not_le.1 h)
    have := odd_cycle_colouring h3 h0 hp hT hf hb hr
    refine ⟨fun ⟨S, S1, S2, S3⟩ => ?_, fun _ => this⟩
    choose f h1 _ using S3
    exact ⟨fun i => f i.1, fun i => ⟨(h1 i.1).1, S1 x S2 _ (h1 i.1).2⟩, fun i j _ => S1 _ (h1 i.1).2 _ (h1 j.1).2⟩

/-- **In an obstruction of this size there is no odd cycle.** -/
theorem no_odd_cycle (hf : (fulls (perpGraph ℝ v) T x).encard ≤ 3) (hb : (binaries (perpGraph ℝ v) T x).encard ≤ 6)
    (ob : ¬∃ S, ColouringAt (perpGraph ℝ v) T x S) : NoOddRing (ctx (perpGraph ℝ v) T x) ∧
      ¬∃ f, SlotChoice (perpGraph ℝ v) (miss T x) (nbr (perpGraph ℝ v) x) f := by
  refine ⟨?_, fun h => ob ((independent_slots h3 h0 hp hT hf hb).2 h)⟩
  by_contra hr
  have hf : (fulls (perpGraph ℝ v) T x).encard = 3 := by
    refine hf.antisymm ?_
    by_contra h
    refine hr (noOddRing_of_two (SevenStarts.noSquare_perp h3 h0 hp) hT ?_)
    exact Order.le_of_lt_add_one (by rw [show (2 : ℕ∞) + 1 = 3 by norm_num]; exact not_le.1 h)
  exact ob (odd_cycle_colouring h3 h0 hp hT hf hb hr)

end

end OddFive
