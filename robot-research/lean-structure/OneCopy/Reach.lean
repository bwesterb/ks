import OneCopy.Spare

/-! # The search reaches every component (049zzf, section 3) -/

open TriangleRules BowTies BalancedCuts
open scoped Classical

namespace OneCopy

variable {F M Q : Finset Ray} {k B : ℕ}

/-- `M` divided into pairs at the members of `P` and single rays. -/
structure Division (F M P : Finset Ray) (a b : Ray → Ray) (k : ℕ) : Prop where
  sub : P ⊆ F
  base : ∀ p ∈ P, Base rep p (a p) (b p) ∧ a p ∈ M ∧ b p ∈ M
  apart : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → a p ≠ a q ∧ a p ≠ b q ∧ b p ≠ b q
  card : M.card ≤ k + P.card

/-- `x, y` are the pair at `p`. -/
def Pr (P : Finset Ray) (a b : Ray → Ray) (p x y : Ray) : Prop := p ∈ P ∧ (x = a p ∧ y = b p ∨ x = b p ∧ y = a p)

/-- The rays belong to one unit. -/
def Same (P : Finset Ray) (a b : Ray → Ray) (x y : Ray) : Prop := x = y ∨ ∃ p, Pr P a b p x y

variable {P : Finset Ray} {a b : Ray → Ray}

theorem Pr.swap {p x y : Ray} (h : Pr P a b p x y) : Pr P a b p y x := ⟨h.1, h.2.symm.imp And.symm And.symm⟩
theorem Same.symm {x y : Ray} (h : Same P a b x y) : Same P a b y x := h.imp Eq.symm fun ⟨p, h⟩ => ⟨p, h.swap⟩

namespace Division

variable (D : Division F M P a b k)
include D

theorem pr {p x y : Ray} (h : Pr P a b p x y) : Base rep p x y ∧ x ∈ M ∧ y ∈ M ∧ p ∈ F := by
  obtain ⟨B, h1, h2⟩ := D.base p h.1
  rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨B, h1, h2, D.sub h.1⟩, ⟨B.swap, h2, h1, D.sub h.1⟩]

theorem pr_unique {p q x y y' : Ray} (h : Pr P a b p x y) (h' : Pr P a b q x y') : p = q ∧ y = y' := by
  have pq : p = q := by
    by_contra n
    have n1 := D.apart p h.1 q h'.1 n
    have n2 := D.apart q h'.1 p h.1 (Ne.symm n)
    rcases h.2 with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases h'.2 with ⟨e', -⟩ | ⟨e', -⟩
    exacts [n1.1 (e.symm.trans e'), n1.2.1 (e.symm.trans e'), n2.2.1 (e'.symm.trans e), n1.2.2 (e.symm.trans e')]
  subst pq
  have ab := perp_ne (D.base p h.1).1.2.2
  refine ⟨rfl, ?_⟩
  rcases h.2 with ⟨e, f⟩ | ⟨e, f⟩ <;> rcases h'.2 with ⟨e', f'⟩ | ⟨e', f'⟩
  exacts [f.trans f'.symm, absurd (e.symm.trans e') ab, absurd (e'.symm.trans e) ab, f.trans f'.symm]

theorem same_trans {x y z : Ray} (h : Same P a b x y) (h' : Same P a b y z) : Same P a b x z := by
  rcases h with rfl | ⟨p, h⟩
  · exact h'
  rcases h' with rfl | ⟨q, h'⟩
  · exact Or.inr ⟨p, h⟩
  · exact Or.inl (D.pr_unique h.swap h').2

theorem same_mem {x y : Ray} (h : Same P a b x y) (hx : x ∈ M) : y ∈ M := by
  rcases h with rfl | ⟨p, h⟩
  exacts [hx, (D.pr h).2.2.1]

/-- **There are at most `k` units.** -/
theorem count {T : Finset Ray} (hT : T ⊆ M) (h : ∀ x ∈ T, ∀ y ∈ T, Same P a b x y → x = y) : T.card ≤ k := by
  have ib : Set.InjOn b P := fun p hp q hq e => by by_contra n; exact (D.apart p hp q hq n).2.2 e
  have c1 : (M \ P.image b).card ≤ k := by
    have := Finset.card_sdiff_add_card_eq_card (show P.image b ⊆ M from fun r hr => by obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr; exact (D.base p hp).2.2)
    rw [Finset.card_image_of_injOn ib] at this
    have := D.card
    omega
  refine le_trans (Finset.card_le_card_of_injOn (fun x => if h : ∃ p ∈ P, b p = x then a h.choose else x) (fun x hx => ?_) fun x hx y hy e => h x hx y hy ?_) c1
  · by_cases n : ∃ p ∈ P, b p = x
    · simp only [n, dite_true]
      have hp := n.choose_spec.1
      refine Finset.mem_sdiff.2 ⟨(D.base _ hp).2.1, fun hi => ?_⟩
      obtain ⟨q, hq, e⟩ := Finset.mem_image.1 hi
      by_cases pq : n.choose = q
      · exact perp_ne (D.base _ hp).1.2.2 (by rw [← e, ← pq])
      · exact (D.apart _ hp q hq pq).2.1 e.symm
    · simp only [n, dite_false]
      exact Finset.mem_sdiff.2 ⟨hT hx, fun hi => n (by obtain ⟨q, hq, e⟩ := Finset.mem_image.1 hi; exact ⟨q, hq, e⟩)⟩
  · have key : ∀ x, Same P a b x (if h : ∃ p ∈ P, b p = x then a h.choose else x) := fun x => by
      by_cases n : ∃ p ∈ P, b p = x
      · simp only [n, dite_true]
        exact Or.inr ⟨n.choose, n.choose_spec.1, Or.inr ⟨n.choose_spec.2.symm, rfl⟩⟩
      · simp only [n, dite_false]; exact Or.inl rfl
    have e : (if h : ∃ p ∈ P, b p = x then a h.choose else x) = if h : ∃ p ∈ P, b p = y then a h.choose else y := e
    have k1 := key x
    rw [e] at k1
    exact D.same_trans k1 (key y).symm

end Division

/-! ### The states of the search inside `M` -/

/-- A state that consists of whole units of `M`. -/
structure Inside (M P : Finset Ray) (a b : Ray → Ray) (s : State) : Prop where
  sub : s.rays ⊆ M
  used : ∀ p, p ∈ s.used ↔ p ∈ P ∧ a p ∈ s.rays
  whole : ∀ x ∈ s.rays, ∀ y, Same P a b x y → y ∈ s.rays
  card : s.rays.card = s.cost + s.used.card

variable {s : State}

theorem Inside.empty : Inside M P a b ⟨∅, ∅, 0⟩ := ⟨by simp, by simp, by simp, by simp⟩

/-- **The next unit** can always be appended. -/
theorem Inside.add (D : Division F M P a b k) (h : Inside M P a b s) {x : Ray} (hx : x ∈ M) (hn : x ∉ s.rays) :
    ∃ o t, Put F s x o t ∧ Inside M P a b t ∧ (∀ y, y ∈ t.rays ↔ y ∈ s.rays ∨ Same P a b x y) ∧ t.cost = s.cost + 1 ∧ (o = none ∧ (∀ p y, ¬Pr P a b p x y) ∨ ∃ p y, o = some p ∧ Pr P a b p x y) := by
  by_cases c : ∃ p y, Pr P a b p x y
  · obtain ⟨p, y, pr⟩ := c
    obtain ⟨B, -, ym, pF⟩ := D.pr pr
    have yn : y ∉ s.rays := fun k => hn (h.whole y k x (Or.inr ⟨p, pr.swap⟩))
    have apn : a p ∉ s.rays := by rcases pr.2 with ⟨rfl, -⟩ | ⟨-, rfl⟩ <;> assumption
    have pu : p ∉ s.used := fun k => apn ((h.used p).1 k).2
    have mem : ∀ z, z ∈ insert x (insert y s.rays) ↔ z ∈ s.rays ∨ Same P a b x z := fun z => by
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl | rfl | h)
        exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨p, pr⟩), Or.inl h]
      · rintro (h | rfl | ⟨q, h⟩)
        exacts [Or.inr (Or.inr h), Or.inl rfl, Or.inr (Or.inl (D.pr_unique h pr).2)]
    refine ⟨some p, _, .two p y pF pu B hn yn, ⟨fun z hz => ?_, fun q => ?_, fun z hz w hw => ?_, ?_⟩, mem, rfl, Or.inr ⟨p, y, rfl, pr⟩⟩
    · rcases (mem z).1 hz with k | k
      exacts [h.sub k, D.same_mem k hx]
    · constructor
      · intro hq
        rcases Finset.mem_insert.1 hq with rfl | hq
        · refine ⟨pr.1, (mem _).2 (Or.inr ?_)⟩
          rcases pr.2 with ⟨e, -⟩ | ⟨-, e⟩
          exacts [Or.inl e, Or.inr ⟨q, e ▸ pr⟩]
        · exact ⟨((h.used q).1 hq).1, (mem _).2 (Or.inl ((h.used q).1 hq).2)⟩
      · rintro ⟨qP, hq⟩
        rcases (mem _).1 hq with k | k
        · exact Finset.mem_insert_of_mem ((h.used q).2 ⟨qP, k⟩)
        · refine Finset.mem_insert.2 (Or.inl ?_)
          have q1 : Pr P a b q (a q) (b q) := ⟨qP, Or.inl ⟨rfl, rfl⟩⟩
          rcases k with e | ⟨r, k⟩
          · exact (D.pr_unique q1 (e ▸ pr)).1
          · exact (D.pr_unique q1 k.swap).1.trans (D.pr_unique k pr).1
    · rcases (mem z).1 hz with k | k
      exacts [(mem w).2 (Or.inl (h.whole z k w hw)), (mem w).2 (Or.inr (D.same_trans k hw))]
    · show (insert x (insert y s.rays)).card = s.cost + 1 + (insert p s.used).card
      rw [Finset.card_insert_of_notMem (by simp [hn, perp_ne B.2.2]), Finset.card_insert_of_notMem yn, Finset.card_insert_of_notMem pu, h.card]; omega
  · have c' : ∀ p y, ¬Pr P a b p x y := fun p y h => c ⟨p, y, h⟩
    have mem : ∀ z, z ∈ insert x s.rays ↔ z ∈ s.rays ∨ Same P a b x z := fun z => by
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl | h)
        exacts [Or.inr (Or.inl rfl), Or.inl h]
      · rintro (h | rfl | ⟨q, h⟩)
        exacts [Or.inr h, Or.inl rfl, absurd h (c' q z)]
    refine ⟨none, _, .one hn, ⟨fun z hz => ?_, fun q => ?_, fun z hz w hw => ?_, ?_⟩, mem, rfl, Or.inl ⟨rfl, c'⟩⟩
    · rcases (mem z).1 hz with k | k
      exacts [h.sub k, D.same_mem k hx]
    · show q ∈ s.used ↔ q ∈ P ∧ a q ∈ insert x s.rays
      rw [h.used, mem]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inl h2⟩
      · rintro ⟨h1, h2 | h2⟩
        · exact ⟨h1, h2⟩
        · exfalso
          have q1 : Pr P a b q (a q) (b q) := ⟨h1, Or.inl ⟨rfl, rfl⟩⟩
          rcases h2 with e | ⟨r, h2⟩
          exacts [c' q _ (e ▸ q1), c' r _ h2]
    · rcases (mem z).1 hz with k | k
      exacts [(mem w).2 (Or.inl (h.whole z k w hw)), (mem w).2 (Or.inr (D.same_trans k hw))]
    · show (insert x s.rays).card = s.cost + 1 + s.used.card
      rw [Finset.card_insert_of_notMem hn, h.card]; omega

/-- **Fewer than `k` units** as long as a ray is missing. -/
theorem Inside.cost_lt (D : Division F M P a b k) (h : Inside M P a b s) {x : Ray} (hx : x ∈ M) (hn : x ∉ s.rays) : s.cost < k := by
  obtain ⟨o, t, -, ht, -, c, -⟩ := h.add D hx hn
  have hu : t.used ⊆ P := fun p hp => ((ht.used p).1 hp).1
  have p1 := pairs_card (M := M \ t.rays) (P := P \ t.used) (a := a) (b := b) (fun p hp => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hp
      obtain ⟨B, m1, m2⟩ := D.base p h1
      have n1 : a p ∉ t.rays := fun k => h2 ((ht.used p).2 ⟨h1, k⟩)
      exact ⟨B, Finset.mem_sdiff.2 ⟨m1, n1⟩, Finset.mem_sdiff.2 ⟨m2, fun k => n1 (ht.whole _ k _ (Or.inr ⟨p, h1, Or.inr ⟨rfl, rfl⟩⟩))⟩⟩)
    fun p hp q hq => D.apart p (Finset.mem_sdiff.1 hp).1 q (Finset.mem_sdiff.1 hq).1
  have := Finset.card_le_card p1.2
  have := Finset.card_sdiff_add_card_eq_card ht.sub
  have := Finset.card_sdiff_add_card_eq_card hu
  have := ht.card
  have := D.card
  omega

/-- **Following an edge** to a new unit: a pair always, a single ray if the edge is mixed or it has a neighbour in `Q`. -/
theorem Inside.follow (D : Division F M P a b k) (hF : F ⊆ Q) (hd : Disjoint Q M) (h : Inside M P a b s) {i x : Ray} (hi : i ∈ s.rays) (hx : x ∈ M) (hn : x ∉ s.rays) (o : Orth rep i x) {l : Prop}
    (hs : Mixed Q i x ∨ (∃ p y, Pr P a b p x y) ∨ l ∧ ∃ q ∈ Q, Orth rep q x) : ∃ e t, Adjacent Q F s i l x e t ∧ Inside M P a b t ∧ (∀ y, y ∈ t.rays ↔ y ∈ s.rays ∨ Same P a b x y) ∧ t.cost = s.cost + 1 ∧
      (e = none ∧ (∀ p y, ¬Pr P a b p x y) ∨ e ≠ none ∧ ∃ p y, Pr P a b p x y) := by
  obtain ⟨e, t, hp, ht, mem, c, hc⟩ := h.add D hx hn
  have xQ : x ∉ Q := Finset.disjoint_right.1 hd hx
  rcases hc with ⟨rfl, hc⟩ | ⟨p, y, rfl, pr⟩
  · refine ⟨none, t, ?_, ht, mem, c, Or.inl ⟨rfl, hc⟩⟩
    by_cases m : Mixed Q i x
    · exact .mixed x t o m hp
    rcases hs with hs | ⟨p, y, hs⟩ | ⟨hl, q, hq, oq⟩
    · exact absurd hs m
    · exact absurd hs (hc p y)
    · exact .plain q x t hl hq (fun k => m ⟨q, hq, k, oq⟩) oq o xQ m hp
  · refine ⟨some p, t, .pair p x t (fun k => hn ?_) o xQ hp, ht, mem, c, Or.inr ⟨by simp, p, y, pr⟩⟩
    have B := (D.pr pr).1
    have : i = y := normal_eq (perp_ne B.1) k o (orth_symm B.2.1) (orth_symm B.2.2)
    exact h.whole i hi x (this ▸ Or.inr ⟨p, pr.swap⟩)

/-- The seed. -/
theorem seed (D : Division F M P a b k) (hd : Disjoint Q M) {x : Ray} (hx : x ∈ M) (h2 : ∃ u ∈ Q, ∃ v ∈ Q, u ≠ v ∧ Orth rep x u ∧ Orth rep x v) :
    ∃ o s, Seed Q F x o s ∧ Inside M P a b s ∧ (∀ y, y ∈ s.rays ↔ Same P a b x y) ∧ s.cost = 1 ∧ (o = none ∧ (∀ p y, ¬Pr P a b p x y) ∨ ∃ p y, o = some p ∧ Pr P a b p x y) := by
  obtain ⟨o, s, h1, h3, mem, c, h4⟩ := Inside.empty.add D hx (Finset.notMem_empty x)
  exact ⟨o, s, ⟨Finset.disjoint_right.1 hd hx, h2, h1⟩, h3, fun y => by rw [mem]; simp, by simpa using c, h4⟩

/-! ### Every single ray has a mixed edge -/

/-- `v` has a mixed edge in `M`. -/
def HasMixed (Q M : Finset Ray) (v : Ray) : Prop := ∃ w ∈ M, Orth rep v w ∧ Mixed Q v w

theorem Mixed.symm {x y : Ray} (h : Mixed Q x y) : Mixed Q y x := h.imp fun _ h => ⟨h.1, h.2.2, h.2.1⟩

/-- **The recursion `mixed` arrives at `M`**: always follow a mixed edge if there is one; at most one ray waits. -/
theorem reach_mixed (D : Division F M P a b k) (hF : F ⊆ Q) (hd : Disjoint Q M) (hC : Connected M) (hk : k ≤ B) (hm : ∀ v ∈ M, (∀ p y, ¬Pr P a b p v y) → HasMixed Q M v) (s : State) (w : Finset Ray)
    (hs : MixedAt Q F B s w) (hI : Inside M P a b s) (hne : s.rays.Nonempty) (hw : w = ∅ ∨ ∃ v, w = {v} ∧ v ∈ s.rays ∧ ∃ x ∈ M, x ∉ s.rays ∧ Orth rep v x ∧ Mixed Q v x) :
    ∃ t, MixedAt Q F B t ∅ ∧ t.rays = M ∧ t.cost ≤ k := by
  induction hn : (M \ s.rays).card using Nat.strong_induction_on generalizing s w with
  | _ n ih =>
    have less : ∀ {t : State} {x}, x ∈ M → x ∉ s.rays → (∀ y, y ∈ t.rays ↔ y ∈ s.rays ∨ Same P a b x y) → (M \ t.rays).card < n ∧ t.rays.Nonempty := fun {t x} hx hxn mem => by
      refine ⟨hn ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset_sdiff subset_rfl fun y hy => (mem y).2 (Or.inl hy), fun e => ?_⟩), ⟨x, (mem x).2 (Or.inr (Or.inl rfl))⟩⟩
      have : x ∈ M \ s.rays := Finset.mem_sdiff.2 ⟨hx, hxn⟩
      rw [← e] at this
      exact (Finset.mem_sdiff.1 this).2 ((mem x).2 (Or.inr (Or.inl rfl)))
    rcases hw with rfl | ⟨v, rfl, hv, x, hx, hxn, o, mx⟩
    · by_cases e : s.rays = M
      · refine ⟨s, hs, e, ?_⟩
        have hu : s.used ⊆ P := fun p hp => ((hI.used p).1 hp).1
        have eu : s.used = P := Finset.Subset.antisymm hu fun p hp => (hI.used p).2 ⟨hp, by rw [e]; exact (D.base p hp).2.1⟩
        have := hI.card
        have := D.card
        rw [e, eu] at *
        omega
      by_cases c : ∃ i ∈ s.rays, ∃ x ∈ M, x ∉ s.rays ∧ Orth rep i x ∧ Mixed Q i x
      · obtain ⟨i, hi, x, hx, hxn, o, mx⟩ := c
        have lt := hI.cost_lt D hx hxn
        obtain ⟨e', t, A, ht, mem, ct, -⟩ := hI.follow D hF hd hi hx hxn o (l := (∅ : Finset Ray).card + 2 ≤ B - s.cost) (Or.inl mx)
        obtain ⟨l1, l2⟩ := less hx hxn mem
        exact ih _ l1 t ∅ (.step s t ∅ ∅ i x e' hs (by omega) hi (by simp; omega) A (Or.inl ⟨mx, by simp⟩) (by simp)) ht l2 (Or.inl rfl) rfl
      · obtain ⟨i, hi, x, hx, hxn, o⟩ := hC s.rays hI.sub hne e
        have nm : ¬Mixed Q i x := fun k => c ⟨i, hi, x, hx, hxn, o, k⟩
        have lt := hI.cost_lt D hx hxn
        by_cases pr : ∃ p y, Pr P a b p x y
        · obtain ⟨e', t, A, ht, mem, ct, h'⟩ := hI.follow D hF hd hi hx hxn o (l := (∅ : Finset Ray).card + 2 ≤ B - s.cost) (Or.inr (Or.inl pr))
          have e0 : e' ≠ none := by
            rcases h' with ⟨-, h'⟩ | ⟨h', -⟩
            · obtain ⟨p, y, pr⟩ := pr; exact absurd pr (h' p y)
            · exact h'
          obtain ⟨l1, l2⟩ := less hx hxn mem
          exact ih _ l1 t ∅ (.step s t ∅ ∅ i x e' hs (by omega) hi (by simp; omega) A (Or.inr ⟨nm, Or.inr ⟨e0, rfl⟩⟩) (by simp)) ht l2 (Or.inl rfl) rfl
        · push Not at pr
          obtain ⟨w, hw, ow, mw⟩ := hm x hx pr
          have wn : w ∉ s.rays := fun k => c ⟨w, k, x, hx, hxn, orth_symm ow, mw.symm⟩
          obtain ⟨-, t0, -, ht0, mem0, ct0, -⟩ := hI.add D hx hxn
          have same : ¬Same P a b x w := by
            rintro (e | ⟨p, e⟩)
            exacts [perp_ne ow e, pr p w e]
          have wt : ∀ {t : State}, (∀ y, y ∈ t.rays ↔ y ∈ s.rays ∨ Same P a b x y) → w ∉ t.rays := fun mem h => ((mem w).1 h).elim wn same
          have lt2 := ht0.cost_lt D hw (wt mem0)
          obtain ⟨q, hq, -, oq⟩ := mw.symm
          obtain ⟨e', t, A, ht, mem, ct, h'⟩ := hI.follow D hF hd hi hx hxn o (l := (∅ : Finset Ray).card + 2 ≤ B - s.cost) (Or.inr (Or.inr ⟨by simp; omega, q, hq, oq⟩))
          have e0 : e' = none := by
            rcases h' with ⟨h', -⟩ | ⟨-, p, y, h'⟩
            exacts [h', absurd h' (pr p y)]
          obtain ⟨l1, l2⟩ := less hx hxn mem
          exact ih _ l1 t {x} (.step s t ∅ {x} i x e' hs (by omega) hi (by simp; omega) A (Or.inr ⟨nm, Or.inl ⟨e0, by simp⟩⟩) (by simp; omega)) ht l2
            (Or.inr ⟨x, rfl, (mem x).2 (Or.inr (Or.inl rfl)), w, hw, wt mem, ow, mw⟩) rfl
    · have lt := hI.cost_lt D hx hxn
      obtain ⟨e', t, A, ht, mem, ct, -⟩ := hI.follow D hF hd hv hx hxn o (l := ({v} : Finset Ray).card + 2 ≤ B - s.cost) (Or.inl mx)
      obtain ⟨l1, l2⟩ := less hx hxn mem
      exact ih _ l1 t ∅ (.step s t {v} ∅ v x e' hs (by omega) hv (by simp; omega) A (Or.inl ⟨mx, by simp⟩) (by simp)) ht l2 (Or.inl rfl) rfl

end OneCopy
