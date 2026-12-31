import ManyInOneCap.Prescribe

/-! # Main theorems: `table`, `thirtyFour`, `floor`, `floorValues`, `varUpper`, `varLower`, `rows` are in the files before -/

open scoped InnerProductSpace
open Classical TriangleRules OneMistake Islands OverlapIslands
open StarBases (un norm_un)

namespace ManyInOneCap

/-- The first table, second column: the average `Wρ` rounded up is one less than what `table` gives. -/
theorem averages : ⌈(10 : ℝ) * (1 - StarBases.c45)⌉ = 3 ∧ ⌈(17 : ℝ) * (1 - StarBases.c45)⌉ = 5 ∧
    ⌈(34 : ℝ) * (1 - StarBases.c45)⌉ = 10 ∧ ⌈(58 : ℝ) * (1 - StarBases.c45)⌉ = 17 ∧ ⌈(75 : ℝ) * (1 - StarBases.c45)⌉ = 22 ∧
    ⌈(99 : ℝ) * (1 - StarBases.c45)⌉ = 29 ∧ ⌈(116 : ℝ) * (1 - StarBases.c45)⌉ = 34 := by
  obtain ⟨b1, b2⟩ := c45_bounds
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Int.ceil_eq_iff] <;> push_cast <;> constructor <;> linarith

lemma pair_card {T : ℕ} (e f : Fin T × Fin 3) : ({e, f} : Finset (Fin T × Fin 3)).card ≤ 2 := Finset.card_le_two

theorem twelveTwoZeros : TwelveTwoZeros := by
  intro b hb hh e f n z hz
  obtain ⟨p, h1, h2, h3, -⟩ := prescribe table.2.2.1 hb hh {e, f} (κ := Empty) Empty.elim (fun k => k.elim)
    (by have := pair_card e f; simp; omega) (by simp) z hz
  exact ⟨p, h1, h2, h3 e (by simp), h3 f (by simp)⟩

theorem elevenOne : ElevenOne := by
  intro b hb hh v hv n z hz
  obtain ⟨p, h1, h2, -, h4⟩ := prescribe table.2.2.1 hb hh ∅ (κ := Unit) (fun _ => v) (fun _ => hv) (by simp) (by simp) z hz
  exact ⟨p, h1, h2, h4 ()⟩

theorem fourTwoZeros : FourTwoZeros := by
  intro b hb e f n z hz
  obtain ⟨p, h1, h2, h3, -⟩ := prescribe table.1 hb (fun p _ => hits_le p) {e, f} (κ := Empty) Empty.elim (fun k => k.elim)
    (by have := pair_card e f; simp; omega) (by simp) z hz
  exact ⟨p, h1, h2, h3 e (by simp), h3 f (by simp)⟩

theorem sixOneZero : SixOneZero := by
  intro b hb e n z hz
  obtain ⟨p, h1, h2, h3, -⟩ := prescribe table.2.1 hb (fun p _ => hits_le p) {e} (κ := Empty) Empty.elim (fun k => k.elim)
    (by simp) (by simp) z hz
  exact ⟨p, h1, h2, h3 e (by simp)⟩

theorem moreBases : MoreBases := by
  obtain ⟨-, -, -, t4, t5, t6, t7⟩ := table
  refine ⟨fun b hb => many_hits t5 hb (by norm_num), fun b hb => many_hits t6 hb (by norm_num),
    fun b hb => ⟨many_hits t4 hb (by norm_num), fun hh e f => ?_⟩, fun b hb => ⟨many_hits t7 hb (by norm_num), fun hh e => ?_⟩⟩
  · obtain ⟨p, h1, h2, h3, -⟩ := prescribe t4 hb hh {e, f} (κ := Empty) Empty.elim (fun k => k.elim)
      (by have := pair_card e f; simp; omega) (by simp) (n := 0) Fin.elim0 (fun k => k.elim0)
    exact ⟨p, h1.1, h2, h3 e (by simp), h3 f (by simp)⟩
  · obtain ⟨p, h1, h2, h3, -⟩ := prescribe t7 hb hh {e} (κ := Empty) Empty.elim (fun k => k.elim)
      (by simp) (by simp) (n := 0) Fin.elim0 (fun k => k.elim0)
    exact ⟨p, h1.1, h2, h3 e (by simp)⟩

/-! ### Systems without a colouring -/

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- The bases of `T` as a list. -/
lemma listed (hU : Uncolourable x T) {n : ℕ} (hn : T.card = n) : ∃ (t : Fin n ≃ {t // t ∈ T}) (f : Fin n → Fin 3 → V),
    (∀ j v, v ∈ (t j).1 ↔ ∃ i, f j i = v) ∧ IsBases (fun j i => x (f j i)) ∧
    ∀ p, hits (fun j i => x (f j i)) p + (failing T (OneMistake.cap x p)).card = n := by
  let t : Fin n ≃ {t // t ∈ T} := (T.equivFinOfCardEq hn).symm
  have hc : ∀ j, (t j).1.card = 3 := fun j => (hU.triples _ (t j).2).card_eq
  let f : Fin n → Fin 3 → V := fun j i => ((t j).1.equivFinOfCardEq (hc j)).symm i
  have mem : ∀ j v, v ∈ (t j).1 ↔ ∃ i, f j i = v := fun j v =>
    ⟨fun hv => ⟨(t j).1.equivFinOfCardEq (hc j) ⟨v, hv⟩, by simp [f]⟩, fun ⟨i, hi⟩ => hi ▸ (((t j).1.equivFinOfCardEq (hc j)).symm i).2⟩
  refine ⟨t, f, mem, ⟨fun j i => hU.ne_zero _, fun j i i' h => ?_⟩, fun p => ?_⟩
  · refine (cliques hU _ (t j).2 _ ((mem j _).2 ⟨i, rfl⟩) _ ((mem j _).2 ⟨i', rfl⟩) fun e => h ?_).2
    exact ((t j).1.equivFinOfCardEq (hc j)).symm.injective (Subtype.ext e)
  · have e : (failing T (OneMistake.cap x p)).card = (Finset.univ.filter fun j => ¬∃ i, StarBases.Near p (x (f j i))).card := by
      symm
      refine Finset.card_bij (fun j _ => (t j).1) (fun j hj => ?_) (fun j _ j' _ h => t.injective (Subtype.ext h)) fun s hs => ?_
      · refine mem_failing.2 ⟨(t j).2, fun v hv hn => (Finset.mem_filter.1 hj).2 ?_⟩
        obtain ⟨i, rfl⟩ := (mem j v).1 hv; exact ⟨i, hn⟩
      · obtain ⟨h1, h2⟩ := mem_failing.1 hs
        refine ⟨t.symm ⟨s, h1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        rintro ⟨i, hi⟩
        exact h2 _ (by have := (mem (t.symm ⟨s, h1⟩) _).2 ⟨i, rfl⟩; simpa using this) hi
    rw [e]; unfold hits
    rw [Finset.card_filter_add_card_filter_not]; simp

/-- Uncolourable: every cap misses a base. -/
lemma hits_uncol (hU : Uncolourable x T) (p : E) : 1 ≤ (failing T (OneMistake.cap x p)).card := by
  rw [cap_eq]; exact one_fails hU p

theorem twelveUncolourable : TwelveUncolourable := by
  intro V x T hU hT u hu v hv
  obtain ⟨t, f, mem, hb, hh⟩ := listed hU hT
  have loc : ∀ u ∈ rays T, ∃ e : Fin 12 × Fin 3, f e.1 e.2 = u := by
    intro u hu
    obtain ⟨s, hs, hus⟩ := Finset.mem_biUnion.1 hu
    obtain ⟨i, hi⟩ := (mem (t.symm ⟨s, hs⟩) u).1 (by simpa using hus)
    exact ⟨(_, i), hi⟩
  obtain ⟨e, rfl⟩ := loc u hu
  obtain ⟨g, rfl⟩ := loc v hv
  obtain ⟨p, h1, h2, h3, h4⟩ := twelveTwoZeros _ hb (fun p _ => by have := hh p; have := hits_uncol hU p; omega) e g
    (n := 0) Fin.elim0 (fun k => k.elim0)
  refine ⟨p, ?_, cap_indep x p, h3, h4⟩
  show (failing T (OneMistake.cap x p)).card = 1
  have := hh p; omega

theorem missOrSelect : MissOrSelect := by
  intro V x T hU hT t ht a ha
  have h3 := (hU.triples t ht).card_eq
  have h2 : (t.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, h3]
  obtain ⟨u, v, -, huv⟩ := Finset.card_eq_two.1 h2
  have mu : u ∈ t.erase a := by rw [huv]; simp
  have mv : v ∈ t.erase a := by rw [huv]; simp
  have r : ∀ w ∈ t.erase a, w ∈ rays T := fun w hw => Finset.mem_biUnion.2 ⟨t, ht, (Finset.mem_erase.1 hw).2⟩
  obtain ⟨p, hp, -, nu, nv⟩ := twelveUncolourable x T hU hT u (r u mu) v (r v mv)
  refine ⟨p, hp, ?_⟩
  by_cases h : a ∈ OneMistake.cap x p
  · exact Or.inr h
  · left
    obtain ⟨s, hs⟩ := Finset.card_eq_one.1 (show (failing T (OneMistake.cap x p)).card = 1 from hp)
    have : t ∈ failing T (OneMistake.cap x p) := mem_failing.2 ⟨ht, fun w hw => by
      by_cases e : w = a
      · rwa [e]
      · have : w ∈ t.erase a := Finset.mem_erase.2 ⟨e, hw⟩
        rw [huv, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        exacts [nu, nv]⟩
    rw [hs, Finset.mem_singleton] at this
    rw [hs, this]

theorem elevenUncolourable : ElevenUncolourable := by
  intro V x T hU hT v hv
  obtain ⟨t, f, mem, hb, hh⟩ := listed hU hT
  obtain ⟨p, h1, h2, h3⟩ := elevenOne _ hb (fun p _ => by have := hh p; have := hits_uncol hU p; omega) v hv
    (n := 0) Fin.elim0 (fun k => k.elim0)
  refine ⟨p, ?_, h3, cap_indep x p⟩
  show (failing T (OneMistake.cap x p)).card = 1
  have := hh p; omega

/-! ### Which base is missed; the converse for twelve bases; what one ray less would give -/

/-- **Eleven bases: some control over the missed base.**  For any base `t` and any member `a` of it, exactly one base can be
missed with `a` selected; so the missed base is another one than `t`, and does not contain `a`. -/
theorem missed_elsewhere (hU : Uncolourable x T) (hT : T.card = 11) {t : Finset V} {a : V} (ha : a ∈ t) :
    ∃ p ∈ single x T, a ∈ OneMistake.cap x p ∧ ∃ s, failing T (OneMistake.cap x p) = {s} ∧ s ≠ t ∧ a ∉ s := by
  obtain ⟨p, hp, h, -⟩ := elevenUncolourable x T hU hT (x a) (hU.ne_zero a)
  obtain ⟨s, hs⟩ := Finset.card_eq_one.1 (show (failing T (OneMistake.cap x p)).card = 1 from hp)
  have m := mem_failing.1 (show s ∈ failing T (OneMistake.cap x p) by rw [hs]; simp)
  exact ⟨p, hp, h, s, hs, fun e => m.2 a (e ▸ ha) h, fun e => m.2 a e h⟩

/-- **The converse of the text**: if two entries of twelve bases meet every cap that hits exactly eleven, some cap hits all. -/
theorem all_twelve {b : Fin 12 → Fin 3 → E} (hb : IsBases b) (e f : Fin 12 × Fin 3)
    (h : ∀ p, p ≠ 0 → hits b p = 11 → StarBases.Near p (b e.1 e.2) ∨ StarBases.Near p (b f.1 f.2)) : ∃ p, p ≠ 0 ∧ hits b p = 12 := by
  by_contra hn
  push Not at hn
  obtain ⟨p, h1, h2, h3, h4⟩ := twelveTwoZeros b hb (fun p hp => by
    have := hn p hp; have := hits_le (b := b) p; omega) e f (n := 0) Fin.elim0 (fun k => k.elim0)
  rcases h p (by rintro rfl; simpa using h1.1) h2 with h | h
  exacts [h3 h, h4 h]

/-- **A gain of one would settle eleven and twelve bases**: if already 33 rays had eleven in one cap, every list of eleven bases
would have a colouring; and twelve among 36 would do the same for twelve bases.  So this counting cannot give a zero and a one
together at eleven bases, three zeros at twelve, or (`W = 36`) three zeros at thirteen, without that. -/
theorem gain (r : ℕ) (h : Many (3 * r) r) (hU : Uncolourable x T) : T.card ≠ r := by
  intro hT
  obtain ⟨t, f, mem, hb, hh⟩ := listed hU hT
  obtain ⟨p, -, h1⟩ := many_hits h hb le_rfl
  have := hh p; have := hits_uncol hU p; omega

end ManyInOneCap
