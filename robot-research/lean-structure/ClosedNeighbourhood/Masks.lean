import ClosedNeighbourhood.Main
import Exchange.Examples

/-! # The 31 rays of Conway and Kochen: all rows at a ray, by kernel computation

Sets of rays are numbers below 2^31 (bit `i` = ray `i`). -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut OneSide
open Exchange.Examples (ck ck_isKS ck_orth dot z tris)

namespace ClosedNeighbourhood.Examples

/-- The neighbours of the rays, as numbers. -/
def nbs : List ℕ := [152077320, 33587328, 69239312, 1610866689, 268994564, 8421440, 4227360, 299010, 1074792512, 9506820, 8126465, 34619664, 537920128, 1342177288, 35719176, 255, 8929800, 603979784, 1075840128, 272696336, 7937, 67388420, 537396288, 134283808, 469762049, 134236162, 19005444, 58720257, 17309712, 4329480, 270600]
def nb (i : Fin 31) : ℕ := nbs.getD i.1 0

theorem nb_dot : ∀ i j : Fin 31, (nb i).testBit j = decide (dot (z i) (z j) = 0) := by decide +kernel

theorem orth_nb {i j : Fin 31} : Orth ck i j ↔ (nb i).testBit j = true := by
  rw [nb_dot, decide_eq_true_eq]; exact ck_orth

/-- The rays of a number. -/
def bits (S : ℕ) : Set (Fin 31) := {i | S.testBit i = true}

theorem mem_bits {S : ℕ} {i : Fin 31} : i ∈ bits S ↔ S.testBit i = true := Iff.rfl

theorem bits_inj {S S' : ℕ} (h : S < 2 ^ 31) (h' : S' < 2 ^ 31) (e : bits S = bits S') : S = S' := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 31
  · have := Set.ext_iff.1 e ⟨i, hi⟩
    rw [mem_bits, mem_bits] at this
    exact Bool.eq_iff_iff.2 this
  · have big : ∀ {S}, S < 2 ^ 31 → S.testBit i = false := fun h =>
      Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [big h, big h']

theorem land_zero {S T : ℕ} (h : S < 2 ^ 31) : S &&& T = 0 ↔ ∀ i : Fin 31, i ∈ bits S → i ∉ bits T := by
  constructor
  · intro e i h1 h2
    have := congrArg (fun n => n.testBit i) e
    simp only [Nat.testBit_and, Nat.zero_testBit] at this
    rw [mem_bits] at h1 h2
    rw [h1, h2] at this; exact absurd this (by decide)
  · intro H
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < 31
    · have := H ⟨i, hi⟩
      simp only [mem_bits] at this
      cases h1 : S.testBit i
      · rfl
      · simpa using this h1
    · rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))), Bool.false_and]

/-! ### The tables at a ray `v` -/

def isAct (v i : Fin 31) : Bool := i != v && !(nb v).testBit i
/-- The active rays. -/
def acts (v : Fin 31) : List (Fin 31) := (List.finRange 31).filter (isAct v)
/-- The horizontal rays. -/
def hors (v : Fin 31) : List (Fin 31) := (List.finRange 31).filter fun i => (nb v).testBit i
/-- The untouched bases. -/
def free (v : Fin 31) : List (Fin 31 × Fin 31 × Fin 31) := tris.filter fun t => isAct v t.1 && (isAct v t.2.1 && isAct v t.2.2)
/-- The pairs: `(h, a, b)`. -/
def prs (v : Fin 31) : List (Fin 31 × Fin 31 × Fin 31) :=
  (tris.flatMap fun t => [(t.1, t.2.1, t.2.2), (t.2.1, t.1, t.2.2), (t.2.2, t.1, t.2.1)]).filter fun p =>
    (nb v).testBit p.1 && (isAct v p.2.1 && isAct v p.2.2)
/-- The right angles between horizontal rays. -/
def hps (v : Fin 31) : List (Fin 31 × Fin 31) :=
  (hors v).flatMap fun h => ((hors v).filter fun k : Fin 31 => (nb h).testBit k.1).map fun k => (h, k)

/-- Every base is in the list `tris`, as a test. -/
def trisOK : Bool := (List.finRange 31).all fun a => ((List.finRange 31).filter fun b : Fin 31 => (nb a).testBit b.1).all fun b =>
  ((List.finRange 31).filter fun d : Fin 31 => (nb a).testBit d.1 && (nb b).testBit d.1).all fun d => tris.any fun t =>
    t == (a, b, d) || (t == (a, d, b) || (t == (b, a, d) || (t == (b, d, a) || (t == (d, a, b) || t == (d, b, a)))))

theorem trisOK_true : trisOK = true := by decide +kernel

theorem tris_all (a b : Fin 31) (ab : (nb a).testBit b = true) (d : Fin 31) (ad : (nb a).testBit d = true) (bd : (nb b).testBit d = true) :
    ∃ t ∈ tris, (t = (a, b, d) ∨ t = (a, d, b) ∨ t = (b, a, d) ∨ t = (b, d, a) ∨ t = (d, a, b) ∨ t = (d, b, a)) := by
  have h := List.all_eq_true.1 trisOK_true a (List.mem_finRange a)
  have h := List.all_eq_true.1 h b (List.mem_filter.2 ⟨List.mem_finRange b, ab⟩)
  have h := List.all_eq_true.1 h d (List.mem_filter.2 ⟨List.mem_finRange d, by simp [ad, bd]⟩)
  simpa only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq] using h

def orthOK : Bool := tris.all fun t => (nb t.1).testBit t.2.1.1 && ((nb t.1).testBit t.2.2.1 && (nb t.2.1).testBit t.2.2.1)

theorem orthOK_true : orthOK = true := by decide +kernel

theorem tris_orth (t : Fin 31 × Fin 31 × Fin 31) (ht : t ∈ tris) : (nb t.1).testBit t.2.1 = true ∧ (nb t.1).testBit t.2.2 = true ∧
    (nb t.2.1).testBit t.2.2 = true := by
  have h := List.all_eq_true.1 orthOK_true t ht
  simpa only [Bool.and_eq_true] using h

theorem act_iff {v i : Fin 31} : isAct v i = true ↔ i ∈ active ck v := by
  simp only [isAct, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', ← Bool.not_eq_true, ← orth_nb]
  rfl

/-! ### All rows -/

/-- One 1 in each of the bases. -/
def addB : List (Fin 31 × Fin 31 × Fin 31) → ℕ → List ℕ
  | [], S => [S]
  | t :: ts, S => if S.testBit t.1 || (S.testBit t.2.1 || S.testBit t.2.2) then addB ts S else
      (if S &&& nb t.1 = 0 then addB ts (S ||| 2 ^ t.1.1) else []) ++
      ((if S &&& nb t.2.1 = 0 then addB ts (S ||| 2 ^ t.2.1.1) else []) ++
        (if S &&& nb t.2.2 = 0 then addB ts (S ||| 2 ^ t.2.2.1) else []))

/-- Each further ray 0 or 1. -/
def addR : List (Fin 31) → ℕ → List ℕ
  | [], S => [S]
  | a :: as, S => if S.testBit a || !(S &&& nb a == 0) then addR as S else addR as S ++ addR as (S ||| 2 ^ a.1)

/-- The rows at `v`. -/
def rows (v : Fin 31) : List ℕ := (addB (free v) 0).flatMap (addR (acts v))

theorem bits_add {S : ℕ} {a : Fin 31} : bits (S ||| 2 ^ a.1) = insert a (bits S) := by
  ext i
  rw [mem_bits, Nat.testBit_or, Nat.testBit_two_pow, Set.mem_insert_iff, mem_bits, Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]
  tauto

theorem add_lt {S : ℕ} (h : S < 2 ^ 31) (a : Fin 31) : S ||| 2 ^ a.1 < 2 ^ 31 :=
  Nat.or_lt_two_pow h (Nat.pow_lt_pow_right (by norm_num) a.2)

section complete
variable {c : Set (Fin 31)} (hc : ∀ a ∈ c, ∀ b ∈ c, ¬Orth ck a b)
include hc

theorem free_add {S : ℕ} (hS : S < 2 ^ 31) (h : bits S ⊆ c) {a : Fin 31} (ha : a ∈ c) : S &&& nb a = 0 :=
  (land_zero hS).2 fun _ hi hn => hc a ha _ (h hi) (orth_nb.2 hn)

theorem addB_complete : ∀ (ts : List (Fin 31 × Fin 31 × Fin 31)) (S : ℕ), S < 2 ^ 31 → bits S ⊆ c →
    (∀ t ∈ ts, t.1 ∈ c ∨ t.2.1 ∈ c ∨ t.2.2 ∈ c) → ∃ S' ∈ addB ts S, S' < 2 ^ 31 ∧ bits S' ⊆ c
  | [], S, hS, h, _ => ⟨S, by simp [addB], hS, h⟩
  | t :: ts, S, hS, h, H => by
    have H' := fun t' h' => H t' (List.mem_cons_of_mem _ h')
    unfold addB
    split
    · exact addB_complete ts S hS h H'
    · have go : ∀ a ∈ c, ∃ S' ∈ (if S &&& nb a = 0 then addB ts (S ||| 2 ^ a.1) else []), S' < 2 ^ 31 ∧ bits S' ⊆ c := by
        intro a ha
        rw [ite_eq_left (free_add hc hS h ha)]
        exact addB_complete ts _ (add_lt hS a) (by rw [bits_add]; exact Set.insert_subset ha h) H'
      rcases H t List.mem_cons_self with k | k | k <;> obtain ⟨S', h1, h2⟩ := go _ k
      exacts [⟨S', List.mem_append_left _ h1, h2⟩, ⟨S', List.mem_append_right _ (List.mem_append_left _ h1), h2⟩,
        ⟨S', List.mem_append_right _ (List.mem_append_right _ h1), h2⟩]

theorem addR_complete : ∀ (as : List (Fin 31)) (S : ℕ), S < 2 ^ 31 → bits S ⊆ c →
    ∃ S' ∈ addR as S, S' < 2 ^ 31 ∧ bits S' ⊆ c ∧ bits S ⊆ bits S' ∧ ∀ a ∈ as, a ∈ c → a ∈ bits S'
  | [], S, hS, h => ⟨S, by simp [addR], hS, h, subset_rfl, by simp⟩
  | a :: as, S, hS, h => by
    unfold addR
    split
    · rename_i hd
      obtain ⟨S', h1, h2, h3, h4, h5⟩ := addR_complete as S hS h
      refine ⟨S', h1, h2, h3, h4, fun b hb hbc => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · rw [free_add hc hS h hbc] at hd
        exact h4 (by simpa [mem_bits] using hd)
      · exact h5 b hb hbc
    · by_cases ha : a ∈ c
      · obtain ⟨S', h1, h2, h3, h4, h5⟩ := addR_complete as _ (add_lt hS a) (by rw [bits_add]; exact Set.insert_subset ha h)
        rw [bits_add] at h4
        refine ⟨S', List.mem_append_right _ h1, h2, h3, (Set.subset_insert _ _).trans h4, fun b hb hbc => ?_⟩
        rcases List.mem_cons.1 hb with rfl | hb
        exacts [h4 (Set.mem_insert _ _), h5 b hb hbc]
      · obtain ⟨S', h1, h2, h3, h4, h5⟩ := addR_complete as S hS h
        refine ⟨S', List.mem_append_left _ h1, h2, h3, h4, fun b hb hbc => ?_⟩
        rcases List.mem_cons.1 hb with rfl | hb
        exacts [absurd hbc ha, h5 b hb hbc]

end complete

/-- `S` is a row, as a test. -/
def rowOK (v : Fin 31) (S : ℕ) : Bool := decide (S < 2 ^ 31) &&
  ((List.finRange 31).all fun a => !S.testBit a || (isAct v a && (S &&& nb a == 0))) &&
  (free v).all fun t => S.testBit t.1 || (S.testBit t.2.1 || S.testBit t.2.2)

theorem row_iff_free {v : Fin 31} {c : Set (Fin 31)} : IsRow ck v c ↔ c ⊆ active ck v ∧ (∀ a ∈ c, ∀ b ∈ c, ¬Orth ck a b) ∧
    ∀ t ∈ free v, t.1 ∈ c ∨ t.2.1 ∈ c ∨ t.2.2 ∈ c := by
  have hr := ck_isKS.isRays
  constructor
  · intro h
    refine ⟨h.subset, fun a ha b hb => col_indep hr h ha hb, fun t ht => ?_⟩
    simp only [free, List.mem_filter, Bool.and_eq_true, act_iff] at ht
    obtain ⟨o1, o2, o3⟩ := tris_orth t ht.1
    exact col_hit h ht.2.1 ht.2.2.1 ht.2.2.2 (orth_nb.2 o1) (orth_nb.2 o2) (orth_nb.2 o3)
  · rintro ⟨h1, h2, h3⟩
    refine col_mk h1 h2 fun a b d ha hb hd ab ad bd => ?_
    obtain ⟨t, ht, e⟩ := tris_all a b (orth_nb.1 ab) d (orth_nb.1 ad) (orth_nb.1 bd)
    have := h3 t (by
      simp only [free, List.mem_filter, Bool.and_eq_true, act_iff]
      rcases e with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨ht, by simp [ha, hb, hd]⟩)
    rcases e with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at this <;> tauto

theorem rowOK_sound {v : Fin 31} {S : ℕ} (h : rowOK v S = true) : S < 2 ^ 31 ∧ IsRow ck v (bits S) := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    act_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h2 : ∀ a ∈ bits S, a ∈ active ck v ∧ S &&& nb a = 0 := fun a ha =>
    (h2 a (List.mem_finRange a)).resolve_left (by rw [mem_bits] at ha; simp [ha])
  refine ⟨h1, row_iff_free.2 ⟨fun a ha => (h2 a ha).1, fun a ha b hb o => ?_, h3⟩⟩
  exact (land_zero h1).1 (h2 a ha).2 b hb (orth_nb.1 o)

/-- **The list `rows v` contains every row.** -/
theorem rows_complete {v : Fin 31} {c : Set (Fin 31)} (h : IsRow ck v c) : ∃ S ∈ rows v, S < 2 ^ 31 ∧ bits S = c := by
  obtain ⟨h1, h2, h3⟩ := row_iff_free.1 h
  have h0 : bits 0 ⊆ c := by intro i hi; simp [mem_bits] at hi
  obtain ⟨S, s1, s2, s3⟩ := addB_complete h2 (free v) 0 (by norm_num) h0 h3
  obtain ⟨S', t1, t2, t3, -, t5⟩ := addR_complete h2 (acts v) S s2 s3
  refine ⟨S', List.mem_flatMap.2 ⟨S, s1, t1⟩, t2, subset_antisymm t3 fun a ha => t5 a ?_ ha⟩
  simp only [acts, List.mem_filter, List.mem_finRange, true_and, act_iff]
  exact h1 ha

/-! ### `P` and `Q` -/

def pm : List (Fin 31 × Fin 31 × Fin 31) → ℕ → ℕ
  | [], _ => 0
  | p :: ps, S => (if S.testBit p.2.1 || S.testBit p.2.2 then 0 else 2 ^ p.1.1) ||| pm ps S

def qm : List (Fin 31) → ℕ → ℕ
  | [], _ => 0
  | h :: hs, S => (if S &&& nb h = 0 then 0 else 2 ^ h.1) ||| qm hs S

theorem bits_pm (S : ℕ) (h : Fin 31) : ∀ ps, h ∈ bits (pm ps S) ↔ ∃ p ∈ ps, p.1 = h ∧ p.2.1 ∉ bits S ∧ p.2.2 ∉ bits S
  | [] => by simp [pm, mem_bits]
  | p :: ps => by
    have ih := bits_pm S h ps
    rw [mem_bits] at ih
    rw [mem_bits, pm, Nat.testBit_or, Bool.or_eq_true, ih, List.exists_mem_cons_iff]
    refine or_congr_left ?_
    simp only [mem_bits]
    split
    · rename_i k
      rw [Bool.or_eq_true] at k
      simp only [Nat.zero_testBit]
      tauto
    · rename_i k
      rw [Bool.or_eq_true, not_or] at k
      rw [Nat.testBit_two_pow, decide_eq_true_eq, Fin.ext_iff]
      tauto

theorem bits_qm {S : ℕ} (hS : S < 2 ^ 31) (h : Fin 31) : ∀ hs, h ∈ bits (qm hs S) ↔ h ∈ hs ∧ ∃ a ∈ bits S, Orth ck h a
  | [] => by simp [qm, mem_bits]
  | p :: ps => by
    have ih := bits_qm hS h ps
    rw [mem_bits] at ih
    rw [mem_bits, qm, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons, or_and_right]
    refine or_congr_left ?_
    split
    · rename_i k
      rw [land_zero hS] at k
      simp only [Nat.zero_testBit]
      constructor
      · intro h; exact absurd h (by decide)
      · rintro ⟨rfl, a, ha, o⟩; exact absurd (orth_nb.1 o) (k a ha)
    · rename_i k
      rw [land_zero hS] at k
      push Not at k
      obtain ⟨a, ha, o⟩ := k
      rw [Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · intro e; obtain rfl := Fin.ext e; exact ⟨rfl, a, ha, orth_nb.2 o⟩
      · rintro ⟨rfl, -⟩; rfl

theorem mem_hors {v h : Fin 31} : h ∈ hors v ↔ Orth ck v h := by
  simp only [hors, List.mem_filter, List.mem_finRange, true_and, orth_nb]

theorem pm_eq (v : Fin 31) (S : ℕ) : bits (pm (prs v) S) = mustOne ck v (bits S) := by
  ext h
  rw [bits_pm]
  constructor
  · rintro ⟨p, hp, rfl, h1, h2⟩
    simp only [prs, List.mem_filter, List.mem_flatMap, Bool.and_eq_true, act_iff] at hp
    obtain ⟨⟨t, ht, hpt⟩, k1, k2, k3⟩ := hp
    obtain ⟨o1, o2, o3⟩ := tris_orth t ht
    rw [← orth_nb] at o1 o2 o3 k1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
    refine ⟨k1, p.2.1, p.2.2, ⟨k2, k3, ?_, ?_, ?_⟩, h1, h2⟩ <;> rcases hpt with rfl | rfl | rfl <;>
      first | assumption | exact orth_symm (by assumption)
  · rintro ⟨vh, a, b, p, ha, hb⟩
    obtain ⟨t, ht, e⟩ := tris_all h a (orth_nb.1 p.ha) b (orth_nb.1 p.hb) (orth_nb.1 p.ab)
    have key : (h, a, b) ∈ prs v ∨ (h, b, a) ∈ prs v := by
      simp only [prs, List.mem_filter, List.mem_flatMap, Bool.and_eq_true, act_iff, List.mem_cons, List.not_mem_nil, or_false]
      rcases e with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Or.inl ⟨⟨_, ht, by simp⟩, orth_nb.1 vh, p.left, p.right⟩, Or.inr ⟨⟨_, ht, by simp⟩, orth_nb.1 vh, p.right, p.left⟩,
        Or.inl ⟨⟨_, ht, by simp⟩, orth_nb.1 vh, p.left, p.right⟩, Or.inl ⟨⟨_, ht, by simp⟩, orth_nb.1 vh, p.left, p.right⟩,
        Or.inr ⟨⟨_, ht, by simp⟩, orth_nb.1 vh, p.right, p.left⟩, Or.inr ⟨⟨_, ht, by simp⟩, orth_nb.1 vh, p.right, p.left⟩]
    rcases key with k | k
    exacts [⟨_, k, rfl, ha, hb⟩, ⟨_, k, rfl, hb, ha⟩]

theorem qm_eq {v : Fin 31} {S : ℕ} (h : IsRow ck v (bits S)) (hS : S < 2 ^ 31) : bits (qm (hors v) S) = mustZero ck v (bits S) := by
  ext g
  rw [bits_qm hS, mem_hors]
  exact and_congr_right fun _ => ⟨fun ⟨a, ha, o⟩ => ⟨a, ⟨h.subset ha, o⟩, ha⟩, fun ⟨a, ha, haS⟩ => ⟨a, haS, ha.2⟩⟩

/-! ### All states -/

/-- A search tree of states: `P`, `Q` and a row that has them. -/
inductive Tr
  | leaf : Tr
  | node (l : Tr) (p q w : ℕ) (r : Tr) : Tr

def Tr.look : Tr → ℕ → ℕ → Bool
  | .leaf, _, _ => false
  | .node l p q _ r, a, b => (Nat.beq a p && Nat.beq b q) || bif Nat.blt a p || (Nat.beq a p && Nat.blt b q) then l.look a b else r.look a b

def Tr.list : Tr → List (ℕ × ℕ)
  | .leaf => []
  | .node l p q _ r => l.list ++ (p, q) :: r.list

theorem Tr.look_sound {a b : ℕ} : ∀ {t : Tr}, t.look a b = true → (a, b) ∈ t.list
  | .leaf, h => by simp [look] at h
  | .node l p q w r, h => by
    rw [look, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h
    rw [list, List.mem_append, List.mem_cons]
    rcases h with ⟨rfl, rfl⟩ | h
    · exact Or.inr (Or.inl rfl)
    · cases k : (Nat.blt a p || (Nat.beq a p && Nat.blt b q)) <;> rw [k] at h
      exacts [Or.inr (Or.inr (look_sound h)), Or.inl (look_sound h)]

/-- Every state in the tree is the state of the row given there. -/
def Tr.ok (v : Fin 31) : Tr → Bool
  | .leaf => true
  | .node l p q w r => l.ok v && (r.ok v && (rowOK v w && (Nat.beq (pm (prs v) w) p && (Nat.beq (qm (hors v) w) q &&
      (Nat.blt p (2 ^ 31) && Nat.blt q (2 ^ 31))))))

theorem Tr.ok_sound {v : Fin 31} {p q : ℕ} : ∀ {t : Tr}, t.ok v = true → (p, q) ∈ t.list → (p < 2 ^ 31 ∧ q < 2 ^ 31) ∧
    ∃ w, rowOK v w = true ∧ pm (prs v) w = p ∧ qm (hors v) w = q
  | .leaf, _, h => by simp [list] at h
  | .node l p' q' w r, h, hm => by
    simp only [ok, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    rw [list, List.mem_append, List.mem_cons] at hm
    rcases hm with hm | hm | hm
    · exact ok_sound h1 hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm; exact ⟨⟨h6, h7⟩, w, h3, h4, h5⟩
    · exact ok_sound h2 hm

/-- The states at `v` are exactly those of the tree, each once. -/
structure IsTree (v : Fin 31) (T : Tr) : Prop where
  all : (rows v).all (fun S => T.look (pm (prs v) S) (qm (hors v) S)) = true
  ok : T.ok v = true
  nodup : (T.list.map fun p => p.1 * 2 ^ 31 + p.2).Nodup

theorem mem_states {v : Fin 31} {T : Tr} (hT : IsTree v T) {p : Set (Fin 31) × Set (Fin 31)} :
    p ∈ states ck v ↔ ∃ q ∈ T.list, p = (bits q.1, bits q.2) := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨m, hm, h2, rfl⟩ := rows_complete hS
    refine ⟨(pm (prs v) m, qm (hors v) m), Tr.look_sound (List.all_eq_true.1 hT.all m hm), ?_⟩
    rw [pm_eq, qm_eq hS h2]
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨-, m, hm, h1, h2⟩ := Tr.ok_sound hT.ok hq
    obtain ⟨h3, h4⟩ := rowOK_sound hm
    exact ⟨bits m, h4, by rw [← h1, ← h2, pm_eq, qm_eq h4 h3]⟩

theorem count_states {v : Fin 31} {T : Tr} (hT : IsTree v T) (f : ℕ × ℕ → Bool)
    {A : Set (Fin 31) → Set (Fin 31) → Prop} (hA : ∀ q ∈ T.list, f q = true ↔ A (bits q.1) (bits q.2)) :
    {p | p ∈ states ck v ∧ A p.1 p.2}.ncard = (T.list.filter f).length := by
  classical
  have nd : (T.list.filter f).Nodup := (List.Nodup.of_map _ hT.nodup).filter _
  have e : {p | p ∈ states ck v ∧ A p.1 p.2} = (fun q : ℕ × ℕ => (bits q.1, bits q.2)) '' ↑((T.list.filter f).toFinset) := by
    ext p
    simp only [Set.mem_ofPred_eq, mem_states hT, Set.mem_image, Finset.mem_coe, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, k⟩; exact ⟨q, ⟨hq, (hA q hq).2 k⟩, rfl⟩
    · rintro ⟨q, ⟨hq, k⟩, rfl⟩; exact ⟨⟨q, hq, rfl⟩, (hA q hq).1 k⟩
  rw [e, Set.InjOn.ncard_image, Set.ncard_coe_finset, List.toFinset_card_of_nodup nd]
  intro q hq q' hq' k
  have hq := (Tr.ok_sound (p := q.1) (q := q.2) hT.ok (List.mem_filter.1 (List.mem_toFinset.1 (Finset.mem_coe.1 hq))).1).1
  have hq' := (Tr.ok_sound (p := q'.1) (q := q'.2) hT.ok (List.mem_filter.1 (List.mem_toFinset.1 (Finset.mem_coe.1 hq'))).1).1
  obtain ⟨k1, k2⟩ := Prod.mk.inj k
  exact Prod.ext (bits_inj hq.1 hq'.1 k1) (bits_inj hq.2 hq'.2 k2)

/-! ### Deleting one horizontal ray -/

/-- After deleting `h` the bit 1 is possible for `v` in the state `q`. -/
def one1 (v h : Fin 31) (q : ℕ × ℕ) : Bool := (hors v).all fun g => g == h || !q.1.testBit g
/-- After deleting `h` the bit 0 is possible for `v` in the state `q`. -/
def zero1 (v h : Fin 31) (q : ℕ × ℕ) : Bool := ((hors v).all fun g => g == h || (!q.1.testBit g || !q.2.testBit g)) &&
  (hps v).all fun g => g.1 == h || (g.2 == h || ((!q.1.testBit g.1 || !q.1.testBit g.2) && (!q.2.testBit g.1 || !q.2.testBit g.2)))

theorem one_iff {v : Fin 31} {T : Tr} (hT : IsTree v T) {h : Fin 31} (vh : Orth ck v h) :
    (∃ c, IsColouring ck {h}ᶜ c ∧ v ∈ c) ↔ T.list.any (one1 v h) = true := by
  rw [one_possible_iff ck_isKS.isRays (Set.singleton_subset_iff.2 vh), List.any_eq_true]
  have key : ∀ S, IsRow ck v S → ∀ q : ℕ × ℕ, mustOne ck v S = bits q.1 → (mustOne ck v S ⊆ {h} ↔ one1 v h q = true) := by
    intro S _ q e
    simp only [one1, List.all_eq_true, mem_hors, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true']
    constructor
    · intro H g _
      by_cases k : q.1.testBit g = true
      · exact Or.inl (H (e ▸ k : g ∈ mustOne ck v S))
      · exact Or.inr (by simpa using k)
    · intro H g hg
      have k : g ∈ bits q.1 := e ▸ hg
      rw [mem_bits] at k
      exact (H g hg.1).resolve_right (by simp [k])
  constructor
  · rintro ⟨S, hS, H⟩
    obtain ⟨q, hq, e⟩ := (mem_states hT).1 ⟨S, hS, rfl⟩
    exact ⟨q, hq, (key S hS q (Prod.mk.inj e).1).1 H⟩
  · rintro ⟨q, hq, H⟩
    obtain ⟨S, hS, e⟩ := (mem_states hT).2 ⟨q, hq, rfl⟩
    exact ⟨S, hS, (key S hS q (Prod.mk.inj e).1.symm).2 H⟩

theorem zero_iff {v : Fin 31} {T : Tr} (hT : IsTree v T) {h : Fin 31} (vh : Orth ck v h) :
    (∃ c, IsColouring ck {h}ᶜ c ∧ v ∉ c) ↔ T.list.any (zero1 v h) = true := by
  rw [zero_possible_iff ck_isKS.isRays (Set.singleton_subset_iff.2 vh), List.any_eq_true]
  have key : ∀ S, IsRow ck v S → ∀ q : ℕ × ℕ, mustOne ck v S = bits q.1 → mustZero ck v S = bits q.2 →
      ((∀ l ∈ obstructions ck v S, (l ∩ {h}).Nonempty) ↔ zero1 v h q = true) := by
    intro S _ q e e'
    have b1 : ∀ {g}, g ∈ mustOne ck v S ↔ q.1.testBit g = true := fun {g} => by rw [e]; rfl
    have b2 : ∀ {g}, g ∈ mustZero ck v S ↔ q.2.testBit g = true := fun {g} => by rw [e']; rfl
    have b3 : ∀ g : Fin 31 × Fin 31, g ∈ hps v ↔ Orth ck v g.1 ∧ Orth ck v g.2 ∧ Orth ck g.1 g.2 := by
      rintro ⟨g, k⟩
      simp only [hps, List.mem_flatMap, List.mem_map, List.mem_filter, mem_hors, Prod.mk.injEq, orth_nb]
      constructor
      · rintro ⟨g, h1, k, ⟨h2, h3⟩, rfl, rfl⟩; exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨g, h1, k, ⟨h2, h3⟩, rfl, rfl⟩
    rw [hit_iff]
    simp only [zero1, Bool.and_eq_true, List.all_eq_true, mem_hors, b3, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
      Set.mem_singleton_iff, ← Bool.not_eq_true, ← b1, ← b2]
    constructor
    · rintro ⟨H1, H2⟩
      refine ⟨fun g _ => ?_, fun g ⟨_, _, o⟩ => ?_⟩
      · have := H1 g; tauto
      · have := fun a b => H2 g.1 g.2 a b o; tauto
    · rintro ⟨H1, H2⟩
      refine ⟨fun g hg h1 => ?_, fun g k hg hk o => ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩⟩
      · have := H1 g h1.1; tauto
      · have := H2 (g, k) ⟨h1.1, h2.1, o⟩; tauto
      · have := H2 (g, k) ⟨h1.1, h2.1, o⟩; tauto
  constructor
  · rintro ⟨S, hS, H⟩
    obtain ⟨q, hq, e⟩ := (mem_states hT).1 ⟨S, hS, rfl⟩
    exact ⟨q, hq, (key S hS q (Prod.mk.inj e).1 (Prod.mk.inj e).2).1 H⟩
  · rintro ⟨q, hq, H⟩
    obtain ⟨S, hS, e⟩ := (mem_states hT).2 ⟨q, hq, rfl⟩
    exact ⟨S, hS, (key S hS q (Prod.mk.inj e).1.symm (Prod.mk.inj e).2.symm).2 H⟩

end ClosedNeighbourhood.Examples
