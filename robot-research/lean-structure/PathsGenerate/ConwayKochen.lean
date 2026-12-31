import PathsGenerate.Checker
import SixPaths.Examples

/-!
# The 31 rays of Conway and Kochen: one contact for each pair of labels is enough (math-model 060i, the first bullet and section 3)

By a kernel computation over all closed sets.  It holds for every proper labelling with four labels, not only for the octants of a frame.
-/

open TriangleRules hiding cross
open BowTies hiding cross
open SixPaths SixPaths.Examples SevenStarts
open Exchange.Examples (ck ck_isKS)

namespace PathsGenerate.ConwayKochen

open Checker

/-- The neighbours of the 31 rays (as bit patterns), checked in `adj_ok`. -/
def adj : List (ℕ × ℕ) :=
  [(1, 152077320), (2, 33587328), (4, 69239312), (8, 1610866689), (16, 268994564), (32, 8421440), (64, 4227360), (128, 299010), (256,
   1074792512), (512, 9506820), (1024, 8126465), (2048, 34619664), (4096, 537920128), (8192, 1342177288), (16384, 35719176), (32768, 255),
   (65536, 8929800), (131072, 603979784), (262144, 1075840128), (524288, 272696336), (1048576, 7937), (2097152, 67388420), (4194304,
   537396288), (8388608, 134283808), (16777216, 469762049), (33554432, 134236162), (67108864, 19005444), (134217728, 58720257), (268435456,
   17309712), (536870912, 4329480), (1073741824, 270600)]

/-- The 40 pairs that supply contacts between disjoint bases, checked in `contacts_ok`. -/
def contacts : List (Fin 31 × Fin 31) :=
  [(0, 3), (0, 10), (0, 15), (0, 20), (1, 25), (2, 4), (2, 9), (2, 15), (2, 21), (3, 14), (3, 15), (3, 16), (4, 11), (4, 15), (4, 19), (5,
   23), (6, 8), (6, 22), (7, 12), (7, 18), (8, 30), (9, 16), (9, 20), (10, 19), (10, 20), (10, 21), (11, 14), (11, 20), (12, 29), (13, 28),
   (14, 16), (14, 21), (16, 19), (17, 26), (18, 30), (22, 29), (23, 27), (24, 26), (24, 28), (25, 27)]

/-- The same pairs as bit patterns, each with the two rays. -/
def contactBits : List (ℕ × ℕ × ℕ) := contacts.map fun e => (2 ^ e.1.1 ||| 2 ^ e.2.1, 2 ^ e.1.1, 2 ^ e.2.1)

/-- The number of pairs of the list inside `s` that satisfy `p`. -/
def count (s : ℕ) (p : ℕ × ℕ × ℕ → Bool) : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], c => c
  | e :: r, c => bif Nat.beq (Nat.land e.1 s) e.1 && p e then force (c + 1) (count s p r) else count s p r c

/-- The test: everything, or fewer than six pairs inside, or so many of them at one ray `2 ^ z` that they cannot have six different pairs of labels (at one
ray there are only three). -/
def good (s : ℕ) : Bool :=
  Nat.beq s 2147483647 || force (count s (fun _ => true) contactBits 0) fun c =>
    Nat.ble c 5 || (List.range 31).any fun z => Nat.ble (c + 1) (count s (fun e => !Nat.beq (Nat.land e.1 (2 ^ z)) 0) contactBits 0 + 3)

theorem adj_ok : Lists ckG adj := by
  have h : ∀ i : Fin 31, (adj.getD i.1 (0, 0)).1 = 2 ^ i.1 ∧ (∀ j : Fin 31, (adj.getD i.1 (0, 0)).2.testBit j.1 = true → ckG.Adj i j) ∧
      (adj.getD i.1 (0, 0)).2 < 2 ^ 31 := by decide +kernel
  exact lists_of h rfl

/-! The computation, in 3 parts (this keeps the memory small): the states after the rays 0 to 6, then each of them. -/

def part0 : List ℕ := [33023, 32927, 33003, 32907, 32893, 32797, 32873, 32777, 1, 33014, 32918, 32994, 2]
def part1 : List ℕ := [32884, 32788, 4, 8, 16, 32864, 32]
def part2 : List ℕ := [64, 0]

set_option maxRecDepth 100000 in
theorem front_ok : front adj (List.range' 0 7) 0 = part0 ++ part1 ++ part2 := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok0 : part0.all (chk adj good (List.range' 7 24)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok1 : part1.all (chk adj good (List.range' 7 24)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok2 : part2.all (chk adj good (List.range' 7 24)) = true := by decide +kernel

/-- **The computation**: every closed set passes the test. -/
theorem chk_ok : chk adj good (List.range' 0 31) 0 = true := by
  rw [show List.range' 0 31 = List.range' 0 7 ++ List.range' 7 24 from rfl, chk_append, front_ok]
  simp only [List.all_append, ok0, ok1, ok2, Bool.and_true]

/-! ### From the computation to the theorem -/

/-- A base of the list as a set. -/
def tset (t : Fin 31 × Fin 31 × Fin 31) : Finset (Fin 31) := {t.1, t.2.1, t.2.2}

theorem bases_ok : ∀ a b, ckG.Adj a b → ∀ c, ckG.Adj a c → ckG.Adj b c → ∃ t ∈ Exchange.Examples.tris, ({a, b, c} : Finset (Fin 31)) = tset t := by
  decide +kernel

theorem pairs_ok : ∀ t ∈ Exchange.Examples.tris, ∀ t' ∈ Exchange.Examples.tris, Disjoint (tset t) (tset t') → ∀ u ∈ tset t, ∀ w ∈ tset t', ckG.Adj u w →
    (u, w) ∈ contacts ∨ (w, u) ∈ contacts := by decide +kernel

/-- The list of the contacts is complete. -/
theorem contacts_ok {u w : Fin 31} (h : s(u, w) ∈ contactPairs ckG (allBases ckG)) : (u, w) ∈ contacts ∨ (w, u) ∈ contacts := by
  obtain ⟨t, ht, t', ht', hd, p, hp, q, hq, o, e⟩ := h
  obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
  obtain ⟨a', b', c', h1', h2', h3', rfl⟩ := SimpleGraph.is3Clique_iff.1 ht'
  obtain ⟨r, hr, e1⟩ := bases_ok a b h1 c h2 h3
  obtain ⟨r', hr', e2⟩ := bases_ok a' b' h1' c' h2' h3'
  rw [e1] at hd hp; rw [e2] at hd hq
  have := pairs_ok r hr r' hr' hd p hp q hq o
  rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact this
  · exact this.symm

theorem count_eq (s : ℕ) (p : ℕ × ℕ × ℕ → Bool) : ∀ (r : List (ℕ × ℕ × ℕ)) (c : ℕ),
    count s p r c = c + (r.filter fun e => Nat.beq (Nat.land e.1 s) e.1 && p e).length := by
  intro r
  induction r with
  | nil => intro c; simp [count]
  | cons e r ih =>
    intro c
    rw [count, List.filter_cons, force_eq]
    cases Nat.beq (Nat.land e.1 s) e.1 && p e <;> simp [ih]; omega

/-- A pair of the list whose two rays are in `s` is counted. -/
theorem inside_beq {a b s : ℕ} (h1 : s.testBit a = true) (h2 : s.testBit b = true) : Nat.beq (Nat.land (2 ^ a ||| 2 ^ b) s) (2 ^ a ||| 2 ^ b) = true := by
  refine beq_true (Nat.eq_of_testBit_eq fun i => ?_)
  show ((2 ^ a ||| 2 ^ b) &&& s).testBit i = _
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
  by_cases c : a = i
  · subst c; simp [h1]
  · by_cases c' : b = i
    · subst c'; simp [h2]
    · simp [c, c']

theorem at_beq {a b z : ℕ} (ha : a ≠ z) (hb : b ≠ z) : Nat.beq (Nat.land (2 ^ a ||| 2 ^ b) (2 ^ z)) 0 = true := by
  refine beq_true (Nat.eq_of_testBit_eq fun i => ?_)
  show ((2 ^ a ||| 2 ^ b) &&& 2 ^ z).testBit i = _
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow]
  by_cases c : z = i
  · subst c; simp [ha, hb]
  · simp [c]

theorem six_pairs : Fintype.card (Pairs 4) = 6 := by decide

theorem three_off : ∀ x : Fin 4, (Finset.univ.filter fun p : Pairs 4 => p.1.1 ≠ x ∧ p.1.2 ≠ x).card = 3 := by decide

theorem filter_split {α : Type} (q p : α → Bool) (r : List α) :
    (r.filter fun e => q e && true).length = (r.filter fun e => q e && p e).length + (r.filter fun e => q e && !p e).length := by
  induction r with
  | nil => rfl
  | cons e r ih =>
    simp only [List.filter_cons]
    cases q e <;> cases p e <;> simp at ih ⊢ <;> omega

/-- **Conway and Kochen: one contact for each pair of labels is enough.**  For every proper labelling `l` of the 31 rays with four labels, and for each pair
of labels one right angle `u p, w p` between disjoint bases with these labels: these at most 12 rays generate the whole system. -/
theorem one_contact (l : (orthGraph ck).Coloring (Fin 4)) (u w : Pairs 4 → Fin 31) (hl : ∀ p, l (u p) = p.1.1 ∧ l (w p) = p.1.2)
    (hc : ∀ p, s(u p, w p) ∈ contactPairs (orthGraph ck) (allBases (orthGraph ck))) : Generates (orthGraph ck) {v | ∃ p, v = u p ∨ v = w p} := by
  classical
  refine generates_iff.2 fun C hC hS => ?_
  rw [ckG_eq] at hC hc
  obtain ⟨s, hs, rfl⟩ := all_closed adj_ok chk_ok hC
  have mu : ∀ p, s.testBit (u p).1 = true := fun p => hS ⟨p, Or.inl rfl⟩
  have mw : ∀ p, s.testBit (w p).1 = true := fun p => hS ⟨p, Or.inr rfl⟩
  rw [good, force_eq, Bool.or_eq_true, Bool.or_eq_true] at hs
  -- the six pairs in the list
  have ex : ∀ p, ∃ e ∈ contacts, e = (u p, w p) ∨ e = (w p, u p) := fun p => (contacts_ok (hc p)).elim (fun h => ⟨_, h, Or.inl rfl⟩) fun h => ⟨_, h, Or.inr rfl⟩
  choose e he he' using ex
  let g : Fin 31 × Fin 31 → ℕ × ℕ × ℕ := fun e => (2 ^ e.1.1 ||| 2 ^ e.2.1, 2 ^ e.1.1, 2 ^ e.2.1)
  have ginj : Function.Injective g := fun a b h => by
    have h1 := Nat.pow_right_injective le_rfl (congrArg (·.2.1) h)
    have h2 := Nat.pow_right_injective le_rfl (congrArg (·.2.2) h)
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have einj : Function.Injective fun p => g (e p) := fun p q h => by
    by_contra ne
    refine pairs_ne ne ?_
    have h := ginj h
    rw [← (hl p).1, ← (hl p).2, ← (hl q).1, ← (hl q).2]
    rcases he' p with a | a <;> rcases he' q with b | b <;> rw [a, b, Prod.mk.injEq] at h <;> rw [h.1, h.2]
    · exact Sym2.eq_swap
    · exact Sym2.eq_swap
  have mem : ∀ p, g (e p) ∈ contactBits := fun p => List.mem_map.2 ⟨e p, he p, rfl⟩
  have ins : ∀ p, Nat.beq (Nat.land (g (e p)).1 s) (g (e p)).1 = true := fun p => by
    rcases he' p with a | a <;> rw [a]
    · exact inside_beq (mu p) (mw p)
    · exact inside_beq (mw p) (mu p)
  -- many different members of a list make it long
  have long : ∀ (S : Finset (Pairs 4)) (L : List (ℕ × ℕ × ℕ)), (∀ p ∈ S, g (e p) ∈ L) → S.card ≤ L.length := fun S L h => by
    have := Finset.card_le_card_of_injOn (s := S) (t := L.toFinset) (fun p => g (e p)) (fun p hp => by simpa using h p hp) einj.injOn
    exact this.trans (List.toFinset_card_le L)
  have c6 := long Finset.univ (contactBits.filter fun e => Nat.beq (Nat.land e.1 s) e.1 && true) fun p _ => List.mem_filter.2 ⟨mem p, by rw [ins p]; rfl⟩
  rw [Finset.card_univ, six_pairs] at c6
  rcases hs with hs | hs | hs
  · rw [Nat.eq_of_beq_eq_true hs]
    refine Set.eq_univ_of_forall fun v => ?_
    show (2147483647 : ℕ).testBit v.1 = true
    revert v; decide
  · have := Nat.le_of_ble_eq_true hs
    rw [count_eq] at this
    omega
  · obtain ⟨z, hz, h⟩ := List.any_eq_true.1 hs
    have h := Nat.le_of_ble_eq_true h
    rw [count_eq, count_eq, filter_split _ fun e => !Nat.beq (Nat.land e.1 (2 ^ z)) 0] at h
    have hz' : z < 31 := by simpa using hz
    have c3 := long (Finset.univ.filter fun p : Pairs 4 => p.1.1 ≠ l ⟨z, hz'⟩ ∧ p.1.2 ≠ l ⟨z, hz'⟩)
      (contactBits.filter fun e => Nat.beq (Nat.land e.1 s) e.1 && !!Nat.beq (Nat.land e.1 (2 ^ z)) 0) fun p hp => by
        rw [Finset.mem_filter] at hp
        have a1 : (u p).1 ≠ z := fun h => hp.2.1 (by rw [← (hl p).1]; exact congrArg l (Fin.ext h))
        have a2 : (w p).1 ≠ z := fun h => hp.2.2 (by rw [← (hl p).2]; exact congrArg l (Fin.ext h))
        refine List.mem_filter.2 ⟨mem p, ?_⟩
        rw [ins p, Bool.true_and, Bool.not_not]
        rcases he' p with a | a <;> rw [a]
        · exact at_beq a1 a2
        · exact at_beq a2 a1
    rw [three_off] at c3
    omega

/-- **Conway and Kochen: every choice generates.**  For every proper labelling with four labels (in particular for every generic frame) and every choice of the
six paths and of their supporting bases, these bases generate all 31 rays; choices exist. -/
theorem every_choice (l : (orthGraph ck).Coloring (Fin 4)) :
    (∃ k a b F, Choice (orthGraph ck) (allBases (orthGraph ck)) l k a b F) ∧
    ∀ k a b F, Choice (orthGraph ck) (allBases (orthGraph ck)) l k a b F → Generates (orthGraph ck) (supports k F) := by
  have hx := ck_isKS.isRays
  refine ⟨(criterion_rays hx (fun _ ht => ht) (uncolourable_of_isKS ck_isKS) l).1, fun k a b F H => ?_⟩
  have g := one_contact l (fun p => a p 0) (fun p => b p 0) (fun p => ⟨((H p).inA 0 (H p).pos).1, ((H p).inB 0 (H p).pos).1⟩) fun p =>
    ⟨_, (H p).base 0 (by omega), _, (H p).base 1 (H p).pos, (next_disjoint (noSquare hx) cliques_all (fun _ ht => ht.card_eq.ge) (cls_independent l _)
      (cls_independent l _) (H p) (H p).pos).1, _, ((H p).inA 0 (H p).pos).2, _, ((H p).inB 0 (H p).pos).2, (H p).contact 0 (H p).pos, rfl⟩
  refine generates_iff.2 fun C hC hS => generates_iff.1 g C hC ?_
  rintro v ⟨p, rfl | rfl⟩
  · exact hS ⟨p, 0, by omega, ((H p).inA 0 (H p).pos).2⟩
  · exact hS ⟨p, 1, (H p).pos, ((H p).inB 0 (H p).pos).2⟩

/-- So by the criterion every proper closed set of the 31 rays has a colouring using at most two labels, for every proper labelling with four labels. -/
theorem all_two_labels (l : (orthGraph ck).Coloring (Fin 4)) : ∀ C, Closed (orthGraph ck) C → C ≠ Set.univ →
    TwoLabels (orthGraph ck) (allBases (orthGraph ck)) l C :=
  (criterion_rays ck_isKS.isRays (fun _ ht => ht) (uncolourable_of_isKS ck_isKS) l).2.1.1 (every_choice l).2

end PathsGenerate.ConwayKochen
