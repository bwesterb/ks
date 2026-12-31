import FourPairContexts.Statement
import FourPairContexts.ControlData

/-!
# The rules can be met: a checker and one graph

`rules_met`: the first graph that the search of 056bf leaves for the parts (3, 10) satisfies ALL rules of 056bd and of 056bf.  So the rules do not contradict each
other, and `FourSearch` without the numbers (the interval tests) is false: `numbers_needed`.  The checker is that of `ActiveProblem/Control.lean` with the new table
and the rules `Contexts` added.
-/

open Classical
open TwoThreefold ActiveProblem

namespace FourPairContexts
namespace Control

/-- The shape (3, 10). -/
def T0 : Fin 9 → Fin 3 → Fin 23 :=
  ![![0, 4, 5], ![0, 1, 6], ![1, 2, 7], ![2, 3, 8], ![3, 9, 10], ![11, 12, 13], ![14, 15, 16], ![17, 18, 19], ![20, 21, 22]]

def row (i : Fin 9) (a : Fin 23) : Bool := T0 i 0 == a || T0 i 1 == a || T0 i 2 == a
def slot (a : Fin 23) : Bool := ctlSlots.testBit a.1
def pr (a b : Fin 23) : Bool := (ctlPairs.getD a.1 0).testBit b.1
def mt (a b : Fin 23) : Bool := !(a == b) && (List.finRange 9).any fun i => row i a && row i b
def ad (a b : Fin 23) : Bool := mt a b || pr a b
def tm (a : Fin 23) : ℕ := ((List.finRange 9).filter fun i => row i a).length
def all23 : List (Fin 23) := List.finRange 23
def ct (a : Fin 23) : ℕ := (all23.map fun b => (if mt a b && tm b == 2 then 1 else 0) + if pr a b then tm b else 0).sum
/-- adjacency with the pole as number 22 -/
def ap (a b : Fin 24) : Bool :=
  if h : a.1 < 23 then (if h' : b.1 < 23 then ad ⟨a.1, h⟩ ⟨b.1, h'⟩ else slot ⟨a.1, h⟩) else if h' : b.1 < 23 then slot ⟨b.1, h'⟩ else false
def has (w : ℕ) (a : Fin 23) : Bool := w.testBit a.1

/-- Is there no way to continue the selection `ch` through the triples of the list? -/
def closed : List (Fin 9) → List (Fin 23) → Bool
  | [], _ => false
  | i :: l, ch => (List.finRange 3).all fun j => slot (T0 i j) || ch.any (fun c => ad (T0 i j) c) || closed l (T0 i j :: ch)

def r24 : List (Fin 24) := List.finRange 24

def chkSym : Bool := all23.all fun a => !pr a a && all23.all fun b => !pr a b || pr b a && !slot a && !slot b && !mt a b
def chkTri : Bool := (all23.all fun a => all23.all fun b => !(slot a && slot b) || !ad a b) &&
  all23.all fun a => all23.all fun b => !ad a b || all23.all fun c => !ad a c || !ad b c || (List.finRange 9).any fun i => row i a && row i b && row i c
def chkSq : Bool := r24.all fun a => r24.all fun c => a == c || r24.all fun b => !ap a b || !ap b c || r24.all fun d => !ap c d || !ap d a || b == d
def chkOne : Bool := all23.all fun a => all23.all fun b => !pr a b || ctlOne.any fun w => has w a && has w b &&
  (all23.all fun c => !has w c || !slot c && all23.all fun d => !has w d || !ad c d || (c == a && d == b) || (c == b && d == a)) &&
  (List.finRange 9).all fun i => (List.finRange 3).any fun j => has w (T0 i j)
def chkEight : Bool := (List.finRange 9).all fun i => ctlEight.any fun w =>
  (all23.all fun c => !has w c || !slot c && all23.all fun d => !has w d || !ad c d) &&
  (List.finRange 9).all fun k => k == i || (List.finRange 3).any fun j => has w (T0 k j)
def chkNeeds : Bool := (all23.all fun a => slot a || !(tm a == 1) || all23.any fun b => pr a b) &&
  (all23.all fun a => !(tm a == 2) || (List.finRange 9).all fun i => !row i a || (all23.any fun b => row i b && !(b == a) && !(tm b == 1)) || all23.any fun b => pr a b) &&
  all23.all fun a => !slot a || tm a == 1
def chkLoads : Bool := (all23.all fun a => slot a || Nat.ble (tm a + ct a) (5 + if all23.any fun p => slot p && mt a p then 1 else 0)) &&
  (all23.all fun a => all23.all fun b => !pr a b || Nat.ble (ct a + ct b) 8) &&
  (List.finRange 9).all fun i => (List.finRange 3).all fun h => (List.finRange 3).all fun v => (List.finRange 3).all fun w =>
    !slot (T0 i h) || v == h || w == h || v == w || !(tm (T0 i v) + ct (T0 i v) == 6) || Nat.ble (ct (T0 i w)) (tm (T0 i v) + 1)

set_option maxRecDepth 100000 in
theorem ok : (chkSym && chkTri && chkSq && chkOne && chkEight && chkNeeds && chkLoads && closed (List.finRange 9) []) = true := by decide +kernel

/-- The slots and the retained pairs. -/
def P0 : Finset (Fin 23) := Finset.univ.filter fun a => slot a = true

lemma ok' : chkSym = true ∧ chkTri = true ∧ chkSq = true ∧ chkOne = true ∧ chkEight = true ∧ chkNeeds = true ∧ chkLoads = true ∧
    closed (List.finRange 9) [] = true := by
  have := ok
  simp only [Bool.and_eq_true] at this
  obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩ := this
  exact ⟨a, b, c, d, e, f, g, h⟩

lemma mem23 (a : Fin 23) : a ∈ all23 := List.mem_finRange a

lemma sym {a b : Fin 23} (h : pr a b = true) : a ≠ b ∧ pr b a = true ∧ slot a = false ∧ slot b = false ∧ mt a b = false := by
  have h1 := ok'.1
  unfold chkSym at h1
  have h2 := List.all_eq_true.1 h1 a (mem23 a)
  rw [Bool.and_eq_true] at h2
  have h3 := List.all_eq_true.1 h2.2 b (mem23 b)
  simp only [h, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h3
  refine ⟨?_, h3.1.1.1, h3.1.1.2, h3.1.2, h3.2⟩
  rintro rfl
  simp [h] at h2

def F0 : SimpleGraph (Fin 23) where
  Adj a b := pr a b = true
  symm := ⟨fun _ _ h => (sym h).2.1⟩
  loopless := ⟨fun _ h => (sym h).1 rfl⟩

local notation "B0" => ActiveProblem.triples T0

lemma row_iff {i : Fin 9} {a : Fin 23} : row i a = true ↔ a ∈ Finset.univ.image (T0 i) := by
  unfold row
  simp only [Bool.or_eq_true, beq_iff_eq, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ((h | h) | h) <;> exact ⟨_, h⟩
  · rintro ⟨j, h⟩; fin_cases j
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]

lemma mt_iff {a b : Fin 23} : mt a b = true ↔ Mates B0 a b := by
  unfold mt Mates ActiveProblem.triples
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, List.any_eq_true, row_iff, Finset.mem_image (s := (Finset.univ : Finset (Fin 9))), Finset.mem_univ,
    List.mem_finRange, true_and, exists_exists_eq_and]

lemma row_inj : Function.Injective fun i : Fin 9 => Finset.univ.image (T0 i) := by decide +kernel

lemma tm_eq (a : Fin 23) : times B0 a = tm a := by
  unfold times tm
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 9).filter _)]
  symm
  refine Finset.card_bij (fun i _ => Finset.univ.image (T0 i)) (fun i hi => ?_) (fun i _ j _ e => row_inj e) fun t ht => ?_
  · have := (List.mem_filter.1 (List.mem_toFinset.1 hi)).2
    simp only [Finset.mem_filter]
    exact ⟨Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, row_iff.1 this⟩
  · simp only [Finset.mem_filter] at ht
    obtain ⟨h1, h2⟩ := ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1
    exact ⟨i, List.mem_toFinset.2 (List.mem_filter.2 ⟨List.mem_finRange i, row_iff.2 h2⟩), rfl⟩

lemma ct_eq (a : Fin 23) : count B0 F0 a = ct a := by
  unfold count ct all23
  rw [Finset.card_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ← List.ofFn_eq_map, List.sum_ofFn]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [tm_eq, ← mt_iff]
  simp only [Bool.and_eq_true, beq_iff_eq]
  congr!

lemma slot_iff {a : Fin 23} : a ∈ P0 ↔ slot a = true := by unfold P0; simp
lemma slot_not {a : Fin 23} : a ∉ P0 ↔ slot a = false := by rw [slot_iff, Bool.not_eq_true]

lemma ad_iff {a b : Fin 23} : ad a b = true ↔ (retained B0 P0 F0).Adj (some a) (some b) := by
  unfold ad; rw [Bool.or_eq_true, mt_iff]; rfl

/-- The number of a vertex of the retained graph. -/
def num : Option (Fin 23) → Fin 24
  | none => 23
  | some a => ⟨a.1, by omega⟩

lemma num_inj : Function.Injective num := by
  rintro (_ | a) (_ | b) h
  · rfl
  · have := congrArg Fin.val h; simp only [num] at this; have := b.2; simp at *; omega
  · have := congrArg Fin.val h; simp only [num] at this; have := a.2; simp at *; omega
  · have := congrArg Fin.val h; simp only [num] at this; exact congrArg some (Fin.ext this)

lemma ap_of {p q : Option (Fin 23)} (h : (retained B0 P0 F0).Adj p q) : ap (num p) (num q) = true := by
  rcases p with _ | a <;> rcases q with _ | b
  · exact h.elim
  · have : slot b = true := slot_iff.1 h
    simpa [ap, num] using this
  · have : slot a = true := slot_iff.1 h
    simpa [ap, num] using this
  · have := ad_iff.2 h
    simpa [ap, num] using this

lemma closed_sound {c : Set (Fin 23)} (h1 : ∀ a ∈ c, slot a = false) (h2 : ∀ a ∈ c, ∀ b ∈ c, ad a b = false) :
    ∀ (l : List (Fin 9)) (ch : List (Fin 23)), (∀ i ∈ l, ∃ j, T0 i j ∈ c) → (∀ a ∈ ch, a ∈ c) → closed l ch = false := by
  intro l
  induction l with
  | nil => intro ch _ _; rfl
  | cons i l ih =>
      intro ch hl hc
      obtain ⟨j, hj⟩ := hl i (by simp)
      rw [Bool.eq_false_iff]
      intro h
      unfold closed at h
      have h := List.all_eq_true.1 h j (List.mem_finRange j)
      rw [h1 _ hj, Bool.false_or, ih _ (fun k hk => hl k (by simp [hk])) (fun a ha => by
        rcases List.mem_cons.1 ha with rfl | ha
        exacts [hj, hc a ha]), Bool.or_false] at h
      obtain ⟨d, h3, h4⟩ := List.any_eq_true.1 h
      rw [h2 _ hj _ (hc d h3)] at h4
      exact absurd h4 (by simp)

lemma row_mem {t : Finset (Fin 23)} (h : t ∈ B0) : ∃ i, t = Finset.univ.image (T0 i) := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; exact ⟨i, rfl⟩

lemma row_in (i : Fin 9) : Finset.univ.image (T0 i) ∈ B0 := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩

lemma in_row (i : Fin 9) (j : Fin 3) : T0 i j ∈ Finset.univ.image (T0 i) := Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩

lemma row_card : ∀ i, (Finset.univ.image (T0 i)).card = 3 := by decide +kernel

/-- **All rules hold for this graph.** -/
theorem rules : Rules B0 P0 F0 := by
  obtain ⟨-, o2, o3, o4, o5, o6, o7, o8⟩ := ok'
  unfold chkTri at o2
  unfold chkSq at o3
  unfold chkOne at o4
  unfold chkEight at o5
  unfold chkNeeds at o6
  unfold chkLoads at o7
  simp only [Bool.and_eq_true] at o2 o6 o7
  obtain ⟨⟨n1, n2⟩, n3⟩ := o6
  obtain ⟨⟨l1, l2⟩, l3⟩ := o7
  have slots2 : ∀ a b, slot a = true → slot b = true → ad a b = false := fun a b ha hb => by
    have := List.all_eq_true.1 (List.all_eq_true.1 o2.1 a (mem23 a)) b (mem23 b)
    simpa [ha, hb] using this
  exact {
    ends := fun a b h => ⟨slot_not.2 (sym h).2.2.1, slot_not.2 (sym h).2.2.2.1, fun m => by have := (sym h).2.2.2.2; rw [mt_iff.2 m] at this; exact absurd this (by simp)⟩
    slots := fun p hp => by
      have := List.all_eq_true.1 n3 p (mem23 p)
      rw [slot_iff.1 hp] at this
      rw [tm_eq]; simpa using this
    triangle := by
      have main : ∀ a b c : Fin 23, (retained B0 P0 F0).Adj (some a) (some b) → (retained B0 P0 F0).Adj (some a) (some c) → (retained B0 P0 F0).Adj (some b) (some c) →
          ({some a, some b, some c} : Finset (Option (Fin 23))) ∈ lift B0 := fun a b c h1 h2 h3 => by
        have q := List.all_eq_true.1 (List.all_eq_true.1 o2.2 a (mem23 a)) b (mem23 b)
        rw [ad_iff.2 h1, Bool.not_true, Bool.false_or] at q
        have q := List.all_eq_true.1 q c (mem23 c)
        rw [ad_iff.2 h2, ad_iff.2 h3, Bool.not_true, Bool.false_or, Bool.false_or] at q
        obtain ⟨i, -, q⟩ := List.any_eq_true.1 q
        rw [Bool.and_eq_true, Bool.and_eq_true, row_iff, row_iff, row_iff] at q
        have e : ({a, b, c} : Finset (Fin 23)) = Finset.univ.image (T0 i) := by
          refine Finset.eq_of_subset_of_card_le (fun d hd => ?_) ?_
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hd
            rcases hd with rfl | rfl | rfl
            exacts [q.1.1, q.1.2, q.2]
          · rw [row_card, Finset.card_eq_three.2 ⟨a, b, c, fun e => h1.ne (congrArg some e), fun e => h2.ne (congrArg some e), fun e => h3.ne (congrArg some e), rfl⟩]
        refine Finset.mem_map.2 ⟨{a, b, c}, ?_, by simp [Finset.map_insert]⟩
        rw [e]; exact row_in i
      rintro (_ | a) (_ | b) (_ | c) h1 h2 h3
      · exact h1.elim
      · exact h1.elim
      · exact h2.elim
      · have := ad_iff.2 h3; rw [slots2 b c (slot_iff.1 h1) (slot_iff.1 h2)] at this; exact absurd this (by simp)
      · exact h3.elim
      · have := ad_iff.2 h2; rw [slots2 a c (slot_iff.1 h1) (slot_iff.1 h3)] at this; exact absurd this (by simp)
      · have := ad_iff.2 h1; rw [slots2 a b (slot_iff.1 h2) (slot_iff.1 h3)] at this; exact absurd this (by simp)
      · convert main a b c h1 h2 h3
    square := fun a b c d ac bd h1 h2 h3 h4 => by
      have q := List.all_eq_true.1 (List.all_eq_true.1 o3 (num a) (List.mem_finRange _)) (num c) (List.mem_finRange _)
      rw [beq_eq_false_iff_ne.2 (num_inj.ne ac), Bool.false_or] at q
      have q := List.all_eq_true.1 q (num b) (List.mem_finRange _)
      rw [ap_of h1, ap_of h2, Bool.not_true, Bool.false_or, Bool.false_or] at q
      have q := List.all_eq_true.1 q (num d) (List.mem_finRange _)
      rw [ap_of h3, ap_of h4, Bool.not_true, Bool.false_or, Bool.false_or, beq_iff_eq] at q
      exact bd (num_inj q)
    blocked := fun c hc => by
      by_contra n
      push Not at n
      have := closed_sound (c := c) (fun a ha => slot_not.1 (hc.1 a ha)) (fun a ha b hb => by
        rw [Bool.eq_false_iff]
        intro h
        rcases ad_iff.1 h with ⟨m, t, ht, t1, t2⟩ | h
        · exact m ((hc.2 t ht).unique ⟨t1, ha⟩ ⟨t2, hb⟩)
        · exact n a ha b hb h) (List.finRange 9) [] (fun i _ => by
        obtain ⟨a, ⟨h1, h2⟩, -⟩ := hc.2 _ (row_in i)
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h1
        exact ⟨j, h2⟩) (by simp)
      rw [o8] at this; exact absurd this (by simp)
    minimal := fun a b h => by
      have q := List.all_eq_true.1 (List.all_eq_true.1 o4 a (mem23 a)) b (mem23 b)
      rw [show pr a b = true from h, Bool.not_true, Bool.false_or] at q
      obtain ⟨w, -, q⟩ := List.any_eq_true.1 q
      simp only [Bool.and_eq_true] at q
      obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩ := q
      have key : ∀ c, has w c = true → slot c = false ∧ ∀ d, has w d = true → ad c d = true → s(c, d) = s(a, b) := fun c hc => by
        have r := List.all_eq_true.1 q3 c (mem23 c)
        rw [hc, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at r
        refine ⟨r.1, fun d hd h2 => ?_⟩
        have r := List.all_eq_true.1 r.2 d (mem23 d)
        rw [hd, h2, Bool.not_true, Bool.false_or, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at r
        simp only [beq_iff_eq] at r
        exact Sym2.eq_iff.2 r
      refine ⟨{c | has w c = true}, ⟨fun c hc => slot_not.2 (key c hc).1, fun t ht => ?_⟩, q1, q2, fun c hc d hd h2 => (key c hc).2 d hd (ad_iff.2 (Or.inr h2))⟩
      obtain ⟨i, rfl⟩ := row_mem ht
      obtain ⟨j, -, hj⟩ := List.any_eq_true.1 (List.all_eq_true.1 q4 i (List.mem_finRange i))
      refine ⟨T0 i j, ⟨in_row i j, hj⟩, fun d hd => ?_⟩
      by_contra m
      have m2 : Mates B0 d (T0 i j) := ⟨m, _, row_in i, hd.1, in_row i j⟩
      have e := (key d hd.2).2 _ hj (ad_iff.2 (Or.inl m2))
      have f := (sym h).2.2.2.2
      rcases Sym2.eq_iff.1 e with ⟨rfl, e2⟩ | ⟨rfl, e2⟩
      · rw [← e2, mt_iff.2 m2] at f; exact absurd f (by simp)
      · have f := (sym (sym h).2.1).2.2.2.2
        rw [← e2, mt_iff.2 m2] at f; exact absurd f (by simp)
    eight := fun Q hQ h8 => by
      obtain ⟨i, hi⟩ : ∃ i, Finset.univ.image (T0 i) ∉ Q := by
        by_contra n
        push Not at n
        have := Finset.card_le_card (fun t ht => by obtain ⟨i, rfl⟩ := row_mem ht; exact n i : B0 ⊆ Q)
        have c : (B0).card = 9 := Finset.card_image_of_injective _ row_inj
        omega
      obtain ⟨w, -, q⟩ := List.any_eq_true.1 (List.all_eq_true.1 o5 i (List.mem_finRange i))
      rw [Bool.and_eq_true] at q
      have key : ∀ c, has w c = true → slot c = false ∧ ∀ d, has w d = true → ad c d = false := fun c hc => by
        have r := List.all_eq_true.1 q.1 c (mem23 c)
        rw [hc, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at r
        refine ⟨r.1, fun d hd => ?_⟩
        have r := List.all_eq_true.1 r.2 d (mem23 d)
        simpa [hd] using r
      refine ⟨{c | has w c = true}, fun c hc => slot_not.2 (key c hc).1, fun c hc d hd => ?_, fun t ht => ?_⟩
      · have := (key c hc).2 d hd
        exact not_or.1 fun h => by rw [ad_iff.2 h] at this; exact absurd this (by simp)
      · obtain ⟨k, rfl⟩ := row_mem (hQ ht)
        have r := List.all_eq_true.1 q.2 k (List.mem_finRange k)
        rw [beq_eq_false_iff_ne.2 (fun e => hi (by rw [← e]; exact ht)), Bool.false_or] at r
        obtain ⟨j, -, hj⟩ := List.any_eq_true.1 r
        exact ⟨T0 k j, in_row k j, hj⟩
    private_needs := fun a ha h1 => by
      have q := List.all_eq_true.1 n1 a (mem23 a)
      rw [slot_not.1 ha, ← tm_eq, h1] at q
      obtain ⟨b, -, hb⟩ := List.any_eq_true.1 (by simpa using q : all23.any (fun b => pr a b) = true)
      exact ⟨b, hb⟩
    ordinary_needs := fun a h1 t ht h2 h3 => by
      obtain ⟨i, rfl⟩ := row_mem ht
      have q := List.all_eq_true.1 n2 a (mem23 a)
      rw [← tm_eq, h1] at q
      have q := List.all_eq_true.1 (by simpa using q : (List.finRange 9).all (fun i => !row i a || (all23.any fun b => row i b && !(b == a) && !(tm b == 1)) || all23.any fun b => pr a b) = true)
        i (List.mem_finRange i)
      rw [row_iff.2 h2, Bool.not_true, Bool.false_or, Bool.or_eq_true] at q
      rcases q with q | q
      · obtain ⟨b, -, hb⟩ := List.any_eq_true.1 q
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hb
        exact absurd (h3 b (row_iff.1 hb.1.1) hb.1.2) (by rw [tm_eq]; exact hb.2)
      · obtain ⟨b, -, hb⟩ := List.any_eq_true.1 q
        exact ⟨b, hb⟩
    load_one := fun a ha => by
      have q := List.all_eq_true.1 l1 a (mem23 a)
      rw [slot_not.1 ha, Bool.false_or, Nat.ble_eq] at q
      rw [tm_eq, ct_eq]
      refine q.trans (Nat.add_le_add_left ?_ _)
      split_ifs with h1 h2 <;> try norm_num
      obtain ⟨p, -, hp⟩ := List.any_eq_true.1 h1
      rw [Bool.and_eq_true] at hp
      exact h2 ⟨p, slot_iff.2 hp.1, mt_iff.1 hp.2⟩
    load_two := fun a b h => by
      have q := List.all_eq_true.1 (List.all_eq_true.1 l2 a (mem23 a)) b (mem23 b)
      rw [show pr a b = true from h, Bool.not_true, Bool.false_or, Nat.ble_eq] at q
      rw [ct_eq, ct_eq]; exact q
    load_pair := fun t ht h h1 v h2 w h3 hp n1 n2 n3 e => by
      obtain ⟨i, rfl⟩ := row_mem ht
      obtain ⟨jh, -, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨jv, -, rfl⟩ := Finset.mem_image.1 h2
      obtain ⟨jw, -, rfl⟩ := Finset.mem_image.1 h3
      have q := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 l3 i (List.mem_finRange i)) jh (List.mem_finRange _)) jv
        (List.mem_finRange _)) jw (List.mem_finRange _)
      rw [tm_eq, ct_eq] at e
      rw [tm_eq, ct_eq]
      have a1 : jv ≠ jh := fun e => n1 (by rw [e])
      have a2 : jw ≠ jh := fun e => n2 (by rw [e])
      have a3 : jv ≠ jw := fun e => n3 (by rw [e])
      simpa [slot_iff.1 hp, a1, a2, a3, e] using q }

/-! ### The rules of 056bf -/

def y0 : Fin 23 := ⟨ctlY, by decide⟩
def qc (a : Fin 23) : ℕ := (all23.filter fun b => mt a b && tm b == 2).length

def chkFour : Bool := slot y0 && Nat.ble 1 (qc y0) && Nat.ble (qc y0) 2 && Nat.ble 2 ((all23.map fun h => if slot h then qc h else 0).sum) &&
  (all23.all fun h => !slot h || h == y0 || (Nat.ble (qc h) 1 && (all23.all fun h' => !slot h' || h' == y0 || !(qc h == 1) || !(qc h' == 1) || h == h') &&
    (!(qc h == 1) || all23.all fun u => !mt h u || Nat.ble (tm u + ct u) 5))) &&
  all23.all fun a => slot a || !(tm a == 2) || (all23.any fun p => slot p && mt a p) || Nat.ble (ct a) 2

set_option maxRecDepth 100000 in
theorem okFour : chkFour = true := by decide +kernel

lemma qc_eq (a : Fin 23) : qL B0 a = qc a := by
  unfold qL qc
  unfold all23
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 23).filter _)]
  congr 1; ext b
  rw [Finset.mem_filter, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, mt_iff, beq_iff_eq, tm_eq]
  simp

theorem contexts : Contexts B0 P0 F0 y0 := by
  have h := okFour
  unfold chkFour at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have key : ∀ h, h ∈ P0 → h ≠ y0 → qc h ≤ 1 ∧ (∀ h', h' ∈ P0 → h' ≠ y0 → qc h = 1 → qc h' = 1 → h = h') ∧
      (qc h = 1 → ∀ u, mt h u = true → tm u + ct u ≤ 5) := fun h hh n => by
    have r := List.all_eq_true.1 h5 h (mem23 h)
    rw [slot_iff.1 hh, beq_eq_false_iff_ne.2 n] at r
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.ble_eq] at r
    obtain ⟨⟨r1, r2⟩, r3⟩ := r
    refine ⟨r1, fun h' hh' n' e e' => ?_, fun e u hu => ?_⟩
    · have r := List.all_eq_true.1 r2 h' (mem23 h')
      rw [slot_iff.1 hh', beq_eq_false_iff_ne.2 n', e, e'] at r
      simpa using r
    · rw [e] at r3
      have r := List.all_eq_true.1 (by simpa using r3 : (all23.all fun u => !mt h u || Nat.ble (tm u + ct u) 5) = true) u (mem23 u)
      rw [hu, Bool.not_true, Bool.false_or, Nat.ble_eq] at r
      exact r
  refine ⟨slot_iff.2 h1, fun h hh n => ?_, fun h hh h' hh' n n' e e' => ?_, ?_, ?_, fun a ha h2 no => ?_, fun h hh n e u hu => ?_⟩
  · rw [qc_eq]; exact (key h hh n).1
  · rw [qc_eq] at e e'; exact (key h hh n).2.1 h' hh' n' e e'
  · rw [qc_eq]; exact ⟨h2, h3⟩
  · refine h4.trans (le_of_eq ?_)
    unfold P0
    rw [Finset.sum_filter]
    unfold all23
    rw [← List.ofFn_eq_map, List.sum_ofFn]
    exact Finset.sum_congr rfl fun a _ => by rw [qc_eq]
  · have r := List.all_eq_true.1 h6 a (mem23 a)
    rw [slot_not.1 ha, ← tm_eq, h2] at r
    rw [ct_eq]
    have e : (all23.any fun p => slot p && mt a p) = false := by
      rw [List.any_eq_false]
      intro p _ hp
      rw [Bool.and_eq_true] at hp
      exact no p (slot_iff.2 hp.1) (mt_iff.1 hp.2)
    rw [e] at r
    simpa using r
  · rw [qc_eq] at e
    rw [tm_eq, ct_eq]
    exact (key h hh n).2.2 e u (mt_iff.2 hu)

lemma card_P0 : P0.card = 4 := by decide +kernel

lemma T0_mem : T0 ∈ fourShapes := by unfold fourShapes T0; exact List.mem_cons_self

end Control

/-- **All rules of 056bd and 056bf can be met** on a shape of the search, with four slots. -/
theorem rules_met : ∃ T ∈ fourShapes, ∃ P F y, P.card = 4 ∧ Rules (ActiveProblem.triples T) P F ∧ Contexts (ActiveProblem.triples T) P F y :=
  ⟨_, Control.T0_mem, _, _, _, Control.card_P0, Control.rules, Control.contexts⟩

/-- **Without the numbers the statement of the search is false.** -/
theorem numbers_needed : ¬∀ T ∈ fourShapes, ∀ (P : Finset (Fin 23)) (F : SimpleGraph (Fin 23)) (y : Fin 23), P.card = 4 → Rules (ActiveProblem.triples T) P F →
    ¬Contexts (ActiveProblem.triples T) P F y := fun h => by
  obtain ⟨T, hT, P, F, y, hP, hR, hC⟩ := rules_met
  exact h T hT P F y hP hR hC

end FourPairContexts
