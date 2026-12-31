import SelectedAfterDeletion.Count

/-!
# The active rays of `u` (068b, sections 1 and 3)

Active: different from `u` and not joined to it; the neighbours of `u` are called horizontal.  A base that avoids `u` has three active rays (full) or two (touched).
-/

namespace SelectedAfterDeletion

open Classical TriangleRules
open TwoThreefold (bases)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {u : V}

/-- The active rays; `q` is their number. -/
noncomputable def act (G : SimpleGraph V) (u : V) : Finset V := {a | a ≠ u ∧ ¬G.Adj u a}
/-- The full bases; `f` is their number. -/
noncomputable def full (G : SimpleGraph V) (u : V) : Finset (Finset V) := {t ∈ avoid G u | ∀ a ∈ t, ¬G.Adj u a}
/-- The touched bases; `b` is their number. -/
noncomputable def tou (G : SimpleGraph V) (u : V) : Finset (Finset V) := {t ∈ avoid G u | ¬∀ a ∈ t, ¬G.Adj u a}

lemma mem_act {a : V} : a ∈ act G u ↔ a ≠ u ∧ ¬G.Adj u a := by simp [act]
lemma mem_full {t : Finset V} : t ∈ full G u ↔ t ∈ avoid G u ∧ ∀ a ∈ t, ¬G.Adj u a := by simp [full]
lemma mem_tou {t : Finset V} : t ∈ tou G u ↔ t ∈ avoid G u ∧ ¬∀ a ∈ t, ¬G.Adj u a := Finset.mem_filter
lemma avoid_sub : avoid G u ⊆ bases G := Finset.filter_subset _ _

lemma full_sub : full G u ⊆ bases G := (Finset.filter_subset _ _).trans avoid_sub
lemma tou_sub : tou G u ⊆ bases G := (Finset.filter_subset _ _).trans avoid_sub

lemma card_avoid : (full G u).card + (tou G u).card = (avoid G u).card := Finset.card_filter_add_card_filter_not _

lemma card_parts : (act G u).card + (nbr G u).card + 1 = Fintype.card V := by
  have h : (Finset.univ : Finset V) = insert u (act G u ∪ nbr G u) := by
    ext a; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, mem_act, mem_nbr, true_iff]; tauto
  rw [← Finset.card_univ, h, Finset.card_insert_of_notMem, Finset.card_union_of_disjoint]
  · exact Finset.disjoint_left.2 fun a h1 h2 => (mem_act.1 h1).2 (mem_nbr.1 h2)
  · simp only [Finset.mem_union, mem_act, mem_nbr, not_or]; exact ⟨fun h => h.1 rfl, fun h => h.ne rfl⟩

/-- A touched base: one horizontal ray and two active ones. -/
lemma tou_form (h1 : OneCommon G) {t : Finset V} (ht : t ∈ tou G u) : ∃ y a b, t = {y, a, b} ∧ G.Adj u y ∧ a ∈ act G u ∧ b ∈ act G u ∧ G.Adj y a ∧ G.Adj y b ∧ G.Adj a b := by
  obtain ⟨h2, h3⟩ := mem_tou.1 ht
  push Not at h3
  obtain ⟨y, yt, uy⟩ := h3
  obtain ⟨tb, ut⟩ := mem_avoid.1 h2
  have k := mem_bases.1 tb
  have c : (t.erase y).card = 2 := by rw [Finset.card_erase_of_mem yt, k.card_eq]
  obtain ⟨a, b, ab, e⟩ := Finset.card_eq_two.1 c
  have ha := e ▸ Finset.mem_insert_self a {b}
  have hb : b ∈ t.erase y := e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  obtain ⟨ay, ha⟩ := Finset.mem_erase.1 ha
  obtain ⟨by', hb⟩ := Finset.mem_erase.1 hb
  have Yab := k.isClique yt ha (Ne.symm ay)
  have Ybb := k.isClique yt hb (Ne.symm by')
  have Aab := k.isClique ha hb ab
  have key : ∀ z z', z' ∈ t → G.Adj y z → G.Adj z' y → G.Adj z' z → ¬G.Adj u z := fun z z' hz' h2 h3 h4 h5 => ut (h1 y z h2.ne u z' uy h5 h3 h4 ▸ hz')
  exact ⟨y, a, b, by rw [← e, Finset.insert_erase yt], uy, mem_act.2 ⟨fun e => ut (e ▸ ha), key a b hb Yab Ybb.symm Aab.symm⟩,
    mem_act.2 ⟨fun e => ut (e ▸ hb), key b a ha Ybb Yab.symm Aab⟩, Yab, Ybb, Aab⟩

lemma full_act {t : Finset V} (ht : t ∈ full G u) : t ⊆ act G u := fun a ha => by
  obtain ⟨h1, h2⟩ := mem_full.1 ht
  exact mem_act.2 ⟨fun e => (mem_avoid.1 h1).2 (e ▸ ha), h2 a ha⟩

/-- The active part: three rays or two. -/
lemma act_part_full {t : Finset V} (ht : t ∈ full G u) : ({a ∈ t | a ∈ act G u} : Finset V).card = 3 := by
  rw [Finset.filter_true_of_mem fun a ha => full_act ht ha, (mem_bases.1 (avoid_sub (mem_full.1 ht).1)).card_eq]

lemma act_part_tou (h1 : OneCommon G) {t : Finset V} (ht : t ∈ tou G u) : ({a ∈ t | a ∈ act G u} : Finset V).card = 2 := by
  obtain ⟨y, a, b, rfl, uy, ha, hb, ya, yb, ab⟩ := tou_form h1 ht
  have : ({z ∈ ({y, a, b} : Finset V) | z ∈ act G u} : Finset V) = {a, b} := by
    ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | h, hz⟩
      exacts [((mem_act.1 hz).2 uy).elim, h]
    · rintro (rfl | rfl)
      exacts [⟨Or.inr (Or.inl rfl), ha⟩, ⟨Or.inr (Or.inr rfl), hb⟩]
  rw [this, Finset.card_pair ab.ne]

lemma sum_avoid (h1 : OneCommon G) (g : ℕ → ℕ) : ∑ t ∈ avoid G u, g ({a ∈ t | a ∈ act G u} : Finset V).card = (full G u).card * g 3 + (tou G u).card * g 2 := by
  rw [← Finset.sum_filter_add_sum_filter_not (avoid G u) (fun t => ∀ a ∈ t, ¬G.Adj u a)]
  change ∑ t ∈ full G u, _ + ∑ t ∈ tou G u, _ = _
  rw [Finset.sum_congr rfl fun t ht => by rw [act_part_full ht], Finset.sum_congr (rfl : tou G u = _) fun t ht => by rw [act_part_tou h1 ht]]
  simp

/-- The ordered pairs of active rays inside a base: `6 f + 2 b`. -/
lemma internal_card (h1 : OneCommon G) : ((avoid G u).biUnion fun t => ({a ∈ t | a ∈ act G u} : Finset V).offDiag).card = 6 * (full G u).card + 2 * (tou G u).card := by
  rw [pairs_card h1 _ avoid_sub, Finset.sum_congr rfl fun t _ => Finset.offDiag_card _, sum_avoid h1 fun n => n * n - n]
  ring

/-- **(3) of 068b**: `∑ deg² + ∑ m² + q ≤ q² + 6 f + ∑ m + 2 b`, and `2 b ≤ ∑ m ≤ q`; `m` is the number of active neighbours of a horizontal ray. -/
theorem active_count (h1 : OneCommon G) :
    ∑ a ∈ act G u, dg G.Adj (act G u) a ^ 2 + ∑ y ∈ nbr G u, dg G.Adj (act G u) y ^ 2 + (act G u).card ≤ (act G u).card ^ 2 + 6 * (full G u).card + ∑ y ∈ nbr G u, dg G.Adj (act G u) y + 2 * (tou G u).card ∧
      ∑ a ∈ act G u, dg G.Adj (act G u) a ^ 2 + (act G u).card ≤ (act G u).card ^ 2 + 6 * (full G u).card ∧ 2 * (tou G u).card ≤ ∑ y ∈ nbr G u, dg G.Adj (act G u) y ∧ ∑ y ∈ nbr G u, dg G.Adj (act G u) y ≤ (act G u).card := by
  set W := act G u with hWd
  have nW : ∀ {y}, y ∈ nbr G u → y ∉ W := fun h1 h2 => (mem_act.1 h2).2 (mem_nbr.1 h1)
  -- edges in no full base
  let Y := (full G u).biUnion fun t => ({a ∈ t | a ∈ W} : Finset V).offDiag
  have cY : Y.card = 6 * (full G u).card := by
    rw [pairs_card h1 _ full_sub, Finset.sum_congr rfl fun t ht => (by rw [Finset.offDiag_card, act_part_full ht] : ({a ∈ t | a ∈ W} : Finset V).offDiag.card = 6), Finset.sum_const, smul_eq_mul, mul_comm]
  -- pairs at a horizontal ray
  let Z := (nbr G u).biUnion fun y => ({a ∈ W | G.Adj y a} : Finset V).offDiag
  have mZ : ∀ q, q ∈ Z ↔ ∃ y ∈ nbr G u, (q.1 ∈ W ∧ G.Adj y q.1) ∧ (q.2 ∈ W ∧ G.Adj y q.2) ∧ q.1 ≠ q.2 := fun q => by simp [Z, Finset.mem_offDiag]
  have cZ : Z.card + ∑ y ∈ nbr G u, dg G.Adj W y = ∑ y ∈ nbr G u, dg G.Adj W y ^ 2 := by
    rw [Finset.card_biUnion, ← Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.offDiag_card, sq]
      exact Nat.sub_add_cancel (Nat.le_mul_self _)
    · intro w hw w' hw' n
      rw [Function.onFun, Finset.disjoint_left]
      intro q k1 k2
      simp only [Finset.mem_offDiag, Finset.mem_filter] at k1 k2
      exact n (h1 q.1 q.2 k1.2.2 w w' k1.1.2 k1.2.1.2 k2.1.2 k2.2.1.2)
  -- the joined ones are in touched bases
  let Q := (tou G u).biUnion fun t => ({a ∈ t | a ∈ W} : Finset V).offDiag
  have cQ : Q.card = 2 * (tou G u).card := by
    rw [pairs_card h1 _ tou_sub, Finset.sum_congr rfl fun t ht => (by rw [Finset.offDiag_card, act_part_tou h1 ht] : ({a ∈ t | a ∈ W} : Finset V).offDiag.card = 2), Finset.sum_const, smul_eq_mul, mul_comm]
  have ZQ : ∀ q ∈ Z, G.Adj q.1 q.2 → q ∈ Q := fun q hq h => by
    obtain ⟨y, hy, ⟨a1, a2⟩, ⟨b1, b2⟩, n⟩ := (mZ q).1 hq
    refine Finset.mem_biUnion.2 ⟨{y, q.1, q.2}, mem_tou.2 ⟨mem_avoid.2 ⟨base_of_three a2 b2 h, fun k => ?_⟩, fun k => k y (by simp) (mem_nbr.1 hy)⟩, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at k
      rcases k with k | k | k
      exacts [(mem_nbr.1 hy).ne k, (mem_act.1 a1).1 k.symm, (mem_act.1 b1).1 k.symm]
    · simp only [Finset.mem_offDiag, Finset.mem_filter]; exact ⟨⟨by simp, a1⟩, ⟨by simp, b1⟩, n⟩
  have c := square_count (r := G.Adj) W (fun a _ b _ ab w _ w' _ => h1 a b ab w w') ((ed G.Adj W \ Y) ∪ (Z \ Q)) fun q hq => by
    rcases Finset.mem_union.1 hq with hq | hq <;> obtain ⟨q1, q2⟩ := Finset.mem_sdiff.1 hq
    · obtain ⟨a1, a2, a3⟩ := mem_ed.1 q1
      refine ⟨a1, a2, a3.ne, fun w hw k1 k2 => q2 (Finset.mem_biUnion.2 ⟨{w, q.1, q.2}, mem_full.2 ⟨mem_avoid.2 ⟨base_of_three k1 k2 a3, fun k => ?_⟩, fun z hz => ?_⟩, ?_⟩)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at k
        rcases k with k | k | k
        exacts [(mem_act.1 hw).1 k.symm, (mem_act.1 a1).1 k.symm, (mem_act.1 a2).1 k.symm]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        exacts [(mem_act.1 hw).2, (mem_act.1 a1).2, (mem_act.1 a2).2]
      · simp only [Finset.mem_offDiag, Finset.mem_filter]; exact ⟨⟨by simp, a1⟩, ⟨by simp, a2⟩, a3.ne⟩
    · obtain ⟨y, hy, ⟨a1, a2⟩, ⟨b1, b2⟩, n⟩ := (mZ q).1 q1
      exact ⟨a1, b1, n, fun w hw k1 k2 => nW hy (h1 q.1 q.2 n w y k1 k2 a2 b2 ▸ hw)⟩
  have dj : Disjoint (ed G.Adj W \ Y) (Z \ Q) := Finset.disjoint_left.2 fun q k1 k2 => (Finset.mem_sdiff.1 k2).2 (ZQ q (Finset.mem_sdiff.1 k2).1 (mem_ed.1 (Finset.mem_sdiff.1 k1).1).2.2)
  rw [Finset.card_union_of_disjoint dj] at c
  have d1 := Finset.le_card_sdiff Y (ed G.Adj W)
  have d2 := Finset.le_card_sdiff Q Z
  rw [card_ed, cY] at d1
  rw [cQ] at d2
  -- the horizontal degrees
  have m1 : ∑ y ∈ nbr G u, dg G.Adj W y = ((nbr G u).biUnion fun y => ({a ∈ W | G.Adj y a} : Finset V)).card := (Finset.card_biUnion fun y hy z hz yz => Finset.disjoint_left.2 fun a k1 k2 => by
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 k1
    obtain ⟨-, b2⟩ := Finset.mem_filter.1 k2
    exact (mem_act.1 a1).1 (h1 y z yz a u a2.symm b2.symm (mem_nbr.1 hy) (mem_nbr.1 hz))).symm
  refine ⟨by omega, by omega, ?_, by rw [m1]; exact Finset.card_le_card (Finset.biUnion_subset.2 fun y _ => Finset.filter_subset _ _)⟩
  have m2 : ∑ t ∈ tou G u, ({a ∈ t | a ∈ W} : Finset V).card = ((tou G u).biUnion fun t => ({a ∈ t | a ∈ W} : Finset V)).card := (Finset.card_biUnion fun s hs t ht st => Finset.disjoint_left.2 fun a k1 k2 => by
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 k1
    obtain ⟨b1, -⟩ := Finset.mem_filter.1 k2
    obtain ⟨y, c, d, e, uy, -, -, -, -, -⟩ := tou_form h1 hs
    obtain ⟨y', c', d', e', uy', -, -, -, -, -⟩ := tou_form h1 ht
    have sb := avoid_sub (mem_tou.1 hs).1
    have tb := avoid_sub (mem_tou.1 ht).1
    have ys : y ∈ s := e ▸ Finset.mem_insert_self _ _
    have yt : y' ∈ t := e' ▸ Finset.mem_insert_self _ _
    have ya : y ≠ a := fun e => (mem_act.1 a2).2 (e ▸ uy)
    have ya' : y' ≠ a := fun e => (mem_act.1 a2).2 (e ▸ uy')
    have k1 := (mem_bases.1 sb).isClique a1 ys ya.symm
    have k2 := (mem_bases.1 tb).isClique b1 yt ya'.symm
    by_cases yy : y = y'
    · subst yy; exact st (h1.eq_of_two sb tb ya ys a1 yt b1)
    · exact (mem_act.1 a2).1 (h1 y y' yy a u k1 k2 uy uy')).symm
  rw [Finset.sum_congr rfl fun t ht => act_part_tou h1 ht, Finset.sum_const, smul_eq_mul, mul_comm] at m2
  rw [m1, m2]
  refine Finset.card_le_card (Finset.biUnion_subset.2 fun t ht a ha => ?_)
  obtain ⟨y, c, d, e, uy, -, -, yc, yd, -⟩ := tou_form h1 ht
  obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
  refine Finset.mem_biUnion.2 ⟨y, mem_nbr.2 uy, Finset.mem_filter.2 ⟨a2, ?_⟩⟩
  rw [e] at a1
  simp only [Finset.mem_insert, Finset.mem_singleton] at a1
  rcases a1 with rfl | rfl | rfl
  exacts [((mem_act.1 a2).2 uy).elim, yc, yd]

/-! ### Private slots -/

/-- An active ray in exactly one base that avoids `u`. -/
def Priv (G : SimpleGraph V) (u a : V) : Prop := a ∈ act G u ∧ ({t ∈ avoid G u | a ∈ t} : Finset (Finset V)).card = 1

/-- **At least `2 q - 3 f - 2 b` private slots.** -/
theorem private_slots (h1 : OneCommon G) (cov : ∀ a, 1 ≤ (through G a).card) :
    2 * (act G u).card ≤ ∑ t ∈ avoid G u, ({a ∈ t | Priv G u a} : Finset V).card + 3 * (full G u).card + 2 * (tou G u).card ∧ (act G u).card ≤ 3 * (full G u).card + 2 * (tou G u).card := by
  have s := sum_avoid (u := u) h1 fun n => n
  have swap : ∀ P : V → Prop, ∑ t ∈ avoid G u, ({a ∈ t | P a} : Finset V).card = ∑ a with P a, ({t ∈ avoid G u | a ∈ t} : Finset (Finset V)).card := fun P => by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun a => {t ∈ avoid G u | a ∈ t}) (by intro t a; simp), Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · rw [← Finset.sum_filter]
    · simp
  have r1 : ∀ a ∈ act G u, 1 ≤ ({t ∈ avoid G u | a ∈ t} : Finset (Finset V)).card := fun a ha => by
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (cov a)
    obtain ⟨t1, t2⟩ := mem_through.1 ht
    obtain ⟨a1, a2⟩ := mem_act.1 ha
    exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨mem_avoid.2 ⟨t1, fun k => a2 ((mem_bases.1 t1).isClique k t2 a1.symm)⟩, t2⟩⟩
  rw [swap (Priv G u)]
  replace s : ∑ a ∈ act G u, ({t ∈ avoid G u | a ∈ t} : Finset (Finset V)).card = (full G u).card * 3 + (tou G u).card * 2 :=
    (Finset.sum_congr (by ext a; simp) fun _ _ => rfl).trans ((swap fun a => a ∈ act G u).symm.trans (by convert s))
  have e : ({a | Priv G u a} : Finset V) = (act G u).filter fun a => ({t ∈ avoid G u | a ∈ t} : Finset (Finset V)).card = 1 := by
    ext a; rw [Finset.mem_filter, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ a, h⟩⟩
  rw [e, Finset.sum_filter]
  have k : ∑ a ∈ act G u, 2 ≤ ∑ a ∈ act G u, ((if ({t ∈ avoid G u | a ∈ t} : Finset (Finset V)).card = 1 then ({t ∈ avoid G u | a ∈ t} : Finset (Finset V)).card else 0) + ({t ∈ avoid G u | a ∈ t} : Finset (Finset V)).card) :=
    Finset.sum_le_sum fun a ha => by have := r1 a ha; split_ifs <;> omega
  have k1 := Finset.sum_le_sum fun a ha => r1 a ha
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib] at k
  rw [Finset.sum_const, smul_eq_mul] at k1
  constructor <;> omega

end SelectedAfterDeletion
