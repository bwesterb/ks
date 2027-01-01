import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import FivePath.Count

/-!
# The 42,809 starting forms (087, section 2)

READ THIS.  A word is a number below 10, in the order 012, 013, 023, 123, 01, 23, 02, 13, 03, 12.  `Joins`: a component: two words with their common ray (an octant, or `none`: a normal in the plane of `z`); there are
74 (`comps_spec`).  `Allowed`: the test of the text on the nine words: 1 to 3 sides in each plane, and the repair test.  `starts`: one form out of each class (order of the components, exchange of `x` and `y`):
`representative`, `unique`; **`starts_card`: 42,809**.
-/

set_option maxRecDepth 100000

namespace FivePath

open Count

/-! ### 1. The definitions of the text -/

/-- The octants of the ten words. -/
def octs : Fin 10 → Finset (Fin 4) := ![{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1}, {2, 3}, {0, 2}, {1, 3}, {0, 3}, {1, 2}]
/-- The plane of a word of a side; `none` for an interior triple. -/
def planeOf : Fin 10 → Option (Fin 3) := ![none, none, none, none, some 0, some 0, some 1, some 1, some 2, some 2]

/-- Two words and the common ray. -/
abbrev Comp := Fin 10 × Fin 10 × Option (Fin 4)

/-- **The rule for the shared ray**: an interior ray, in an octant common to the two words, which are not sides in one plane; or a normal in the third plane, and then both words are 03 or both are 12.
The two words are written in increasing order. -/
def Joins : Comp → Prop
  | (u, v, none) => u = v ∧ planeOf u = some 2
  | (u, v, some q) => u ≤ v ∧ q ∈ octs u ∧ q ∈ octs v ∧ (planeOf u = none ∨ planeOf u ≠ planeOf v)

instance : DecidablePred Joins := fun c => match c with
  | (u, v, none) => inferInstanceAs (Decidable (u = v ∧ planeOf u = some 2))
  | (u, v, some q) => inferInstanceAs (Decidable (u ≤ v ∧ q ∈ octs u ∧ q ∈ octs v ∧ (planeOf u = none ∨ planeOf u ≠ planeOf v)))

/-- **The test of the text** on the words of the nine bases away from the frame: one to three sides in each plane; for every octant `q` and plane `i` an interior triple or a side in `i` omits `q`. -/
def Allowed (ws : List (Fin 10)) : Prop :=
  (∀ i : Fin 3, 1 ≤ ws.countP (fun u => planeOf u = some i) ∧ ws.countP (fun u => planeOf u = some i) ≤ 3) ∧
  ∀ (q : Fin 4) (i : Fin 3), ∃ u ∈ ws, (planeOf u = none ∨ planeOf u = some i) ∧ q ∉ octs u

/-- All components. -/
def comps : List Comp := [(0, 0, some 0), (0, 0, some 1), (0, 0, some 2), (0, 1, some 0), (0, 1, some 1), (0, 2, some 0), (0, 2, some 2), (0, 3, some 1), (0, 3, some 2), (0, 4, some 0), (0, 4, some 1), (0, 5, some 2), (0, 6, some 0), (0, 6, some 2), (0, 7, some 1), (0, 8, some 0), (0, 9, some 1), (0, 9, some 2), (1, 1, some 0), (1, 1, some 1), (1, 1, some 3), (1, 2, some 0), (1, 2, some 3), (1, 3, some 1), (1, 3, some 3), (1, 4, some 0), (1, 4, some 1), (1, 5, some 3), (1, 6, some 0), (1, 7, some 1), (1, 7, some 3), (1, 8, some 0), (1, 8, some 3), (1, 9, some 1), (2, 2, some 0), (2, 2, some 2), (2, 2, some 3), (2, 3, some 2), (2, 3, some 3), (2, 4, some 0), (2, 5, some 2), (2, 5, some 3), (2, 6, some 0), (2, 6, some 2), (2, 7, some 3), (2, 8, some 0), (2, 8, some 3), (2, 9, some 2), (3, 3, some 1), (3, 3, some 2), (3, 3, some 3), (3, 4, some 1), (3, 5, some 2), (3, 5, some 3), (3, 6, some 2), (3, 7, some 1), (3, 7, some 3), (3, 8, some 3), (3, 9, some 1), (3, 9, some 2), (4, 6, some 0), (4, 7, some 1), (4, 8, some 0), (4, 9, some 1), (5, 6, some 2), (5, 7, some 3), (5, 8, some 3), (5, 9, some 2), (6, 8, some 0), (6, 9, some 2), (7, 8, some 3), (7, 9, some 1), (8, 8, none), (9, 9, none)]

theorem comps_spec : comps.length = 74 ∧ comps.Nodup ∧ ∀ c, c ∈ comps ↔ Joins c := ⟨rfl, by decide +kernel, by decide +kernel⟩

/-- Component number `i`. -/
def comp (i : Fin 74) : Comp := comps.getD i.1 (0, 0, none)

theorem comp_onto {c : Comp} (h : Joins c) : ∃ i, comp i = c := by
  obtain ⟨n, hn, e⟩ := List.mem_iff_getElem.1 ((comps_spec.2.2 c).2 h)
  exact ⟨⟨n, hn⟩, by unfold comp; rw [List.getD_eq_getElem _ _ hn, e]⟩

/-- The nine words: `A` has 01, `B` has 02, then the three components and the isolated base. -/
def wordsOf (i j k : Fin 74) (w : Fin 10) : List (Fin 10) := [4, 6, (comp i).1, (comp i).2.1, (comp j).1, (comp j).2.1, (comp k).1, (comp k).2.1, w]

/-! ### 2. The exchange of `x` and `y` -/

/-- The exchange on words, planes, octants, components. -/
def swW (w : Fin 10) : Fin 10 := ⟨perm SW w, by revert w; decide +kernel⟩
def swC (i : Fin 74) : Fin 74 := ⟨perm ST i, by revert i; decide +kernel⟩
def swP : Fin 3 → Fin 3 := ![1, 0, 2]
def swO : Fin 4 → Fin 4 := ![0, 2, 1, 3]

theorem swW_spec : ∀ u, octs (swW u) = (octs u).image swO ∧ planeOf (swW u) = (planeOf u).map swP ∧ swW (swW u) = u := by decide +kernel
theorem swW_plane : ∀ u i, planeOf (swW u) = some i ↔ planeOf u = some (swP i) := by decide +kernel
theorem swW_none : ∀ u, planeOf (swW u) = none ↔ planeOf u = none := by decide +kernel
theorem swW_oct : ∀ u q, q ∈ octs (swW u) ↔ swO q ∈ octs u := by decide +kernel
theorem swC_spec : ∀ i, ((comp (swC i)).1 = swW (comp i).1 ∧ (comp (swC i)).2.1 = swW (comp i).2.1 ∨ (comp (swC i)).1 = swW (comp i).2.1 ∧ (comp (swC i)).2.1 = swW (comp i).1) ∧
    (comp (swC i)).2.2 = (comp i).2.2.map swO ∧ swC (swC i) = i := by decide +kernel

theorem Allowed.perm {ws ws' : List (Fin 10)} (h : ws.Perm ws') (H : Allowed ws) : Allowed ws' :=
  ⟨fun i => by rw [← h.countP_eq]; exact H.1 i, fun q i => by obtain ⟨u, hu, k⟩ := H.2 q i; exact ⟨u, h.mem_iff.1 hu, k⟩⟩

theorem Allowed.swap {ws : List (Fin 10)} (H : Allowed ws) : Allowed (ws.map swW) := by
  refine ⟨fun i => ?_, fun q i => ?_⟩
  · rw [List.countP_map]
    have : ((fun u => decide (planeOf u = some i)) ∘ swW) = fun u => decide (planeOf u = some (swP i)) := by
      funext u; simp only [Function.comp]; exact decide_eq_decide.2 (swW_plane u i)
    rw [this]; exact H.1 (swP i)
  · obtain ⟨u, hu, h1, h2⟩ := H.2 (swO q) (swP i)
    exact ⟨swW u, List.mem_map_of_mem hu, by rwa [swW_none, swW_plane], by rwa [swW_oct]⟩

theorem two_perm {α : Type} {a b c d : α} (h : a = c ∧ b = d ∨ a = d ∧ b = c) (l : List α) : (a :: b :: l).Perm (c :: d :: l) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [List.Perm.refl _, List.Perm.swap _ _ _]

theorem allowed_swap {i j k : Fin 74} {w : Fin 10} (H : Allowed (wordsOf i j k w)) : Allowed (wordsOf (swC i) (swC j) (swC k) (swW w)) := by
  refine H.swap.perm ?_
  have e4 : swW 4 = 6 ∧ swW 6 = 4 := by decide +kernel
  unfold wordsOf
  simp only [List.map_cons, List.map_nil, e4.1, e4.2]
  refine (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.symm ?_)))
  refine (two_perm (swC_spec i).1 _).trans (List.Perm.cons _ (List.Perm.cons _ ?_))
  refine (two_perm (swC_spec j).1 _).trans (List.Perm.cons _ (List.Perm.cons _ ?_))
  exact two_perm (swC_spec k).1 _

theorem allowed_perm {i j k i' j' k' : Fin 74} {w : Fin 10} (p : [i, j, k].Perm [i', j', k']) (H : Allowed (wordsOf i j k w)) : Allowed (wordsOf i' j' k' w) := by
  have key : ∀ i j k, (wordsOf i j k w).Perm ([4, 6, w] ++ [i, j, k].flatMap fun i => [(comp i).1, (comp i).2.1]) := fun i j k => by
    unfold wordsOf
    refine List.Perm.cons _ (List.Perm.cons _ ?_)
    simpa using (List.perm_append_comm (l₁ := [(comp i).1, (comp i).2.1, (comp j).1, (comp j).2.1, (comp k).1, (comp k).2.1]) (l₂ := [w]))
  exact H.perm ((key i j k).trans ((List.Perm.append_left _ (p.flatMap_right _)).trans (key i' j' k').symm))

/-! ### 3. One form out of each class -/

theorem sorted_three (a b c : Nat) : lo a b c ≤ mid a b c ∧ mid a b c ≤ hi a b c ∧ [lo a b c, mid a b c, hi a b c].Perm [a, b, c] := by
  have h : (lo a b c = a ∧ mid a b c = b ∧ hi a b c = c ∧ a ≤ b ∧ b ≤ c) ∨ (lo a b c = a ∧ mid a b c = c ∧ hi a b c = b ∧ a ≤ c ∧ c ≤ b) ∨ (lo a b c = b ∧ mid a b c = a ∧ hi a b c = c ∧ b ≤ a ∧ a ≤ c) ∨
      (lo a b c = b ∧ mid a b c = c ∧ hi a b c = a ∧ b ≤ c ∧ c ≤ a) ∨ (lo a b c = c ∧ mid a b c = a ∧ hi a b c = b ∧ c ≤ a ∧ a ≤ b) ∨ (lo a b c = c ∧ mid a b c = b ∧ hi a b c = a ∧ c ≤ b ∧ b ≤ a) := by
    simp only [mid, lo, hi, cond_eq_ite, Nat.ble_eq, Nat.sub_eq, Nat.add_eq]
    split_ifs <;> omega
  rcases h with h | h | h | h | h | h <;> obtain ⟨e1, e2, e3, h1, h2⟩ := h <;> rw [e1, e2, e3] <;> refine ⟨h1, h2, ?_⟩
  · exact List.Perm.refl _
  · exact List.Perm.cons _ (List.Perm.swap _ _ _)
  · exact List.Perm.swap _ _ _
  · exact (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
  · exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
  · exact ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))).trans (List.Perm.swap _ _ _)

theorem sorted_unique {a b c x y z : Nat} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : x ≤ y) (h4 : y ≤ z) (p : [a, b, c].Perm [x, y, z]) : a = x ∧ b = y ∧ c = z := by
  have := List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ h h' => le_antisymm h h') (by simp; omega) (by simp; omega) p
  simpa using this

/-- A form: three components and the word of the isolated base. -/
abbrev Form := Fin 74 × Fin 74 × Fin 74 × Fin 10

/-- **The list of starting forms**: the components in increasing order, the test of the text, and not later in the lexicographic order than the form with `x` and `y` exchanged. -/
def IsStart (f : Form) : Prop := f.1 ≤ f.2.1 ∧ f.2.1 ≤ f.2.2.1 ∧ Allowed (wordsOf f.1 f.2.1 f.2.2.1 f.2.2.2) ∧ code f.1 f.2.1 f.2.2.1 f.2.2.2 ≤ swapped f.1 f.2.1 f.2.2.1 f.2.2.2

/-- **The same class**: the components in another order, or this after the exchange of `x` and `y`. -/
def Same (f g : Form) : Prop := [f.1, f.2.1, f.2.2.1].Perm [g.1, g.2.1, g.2.2.1] ∧ f.2.2.2 = g.2.2.2 ∨ [f.1, f.2.1, f.2.2.1].Perm [swC g.1, swC g.2.1, swC g.2.2.1] ∧ f.2.2.2 = swW g.2.2.2

theorem swapped_eq {i j k a b c : Fin 74} {w : Fin 10} (h1 : a ≤ b) (h2 : b ≤ c) (p : [a, b, c].Perm [swC i, swC j, swC k]) : swapped i j k w = code a b c (swW w) := by
  obtain ⟨s1, s2, s3⟩ := sorted_three (swC i) (swC j) (swC k)
  have p' := p.map Fin.val
  obtain ⟨e1, e2, e3⟩ := sorted_unique s1 s2 h1 h2 (s3.trans p'.symm)
  change code (lo (swC i).1 (swC j).1 (swC k).1) (mid (swC i).1 (swC j).1 (swC k).1) (hi (swC i).1 (swC j).1 (swC k).1) (swW w).1 = _
  rw [e1, e2, e3]

theorem exists_sorted (i j k : Fin 74) : ∃ a b c : Fin 74, a ≤ b ∧ b ≤ c ∧ [a, b, c].Perm [i, j, k] := by
  rcases le_total i j with h1 | h1 <;> rcases le_total j k with h2 | h2 <;> rcases le_total i k with h3 | h3
  · exact ⟨i, j, k, h1, h2, List.Perm.refl _⟩
  · exact ⟨i, j, k, h1, h2, List.Perm.refl _⟩
  · exact ⟨i, k, j, h3, h2, List.Perm.cons _ (List.Perm.swap _ _ _)⟩
  · exact ⟨k, i, j, h3, h1, (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))⟩
  · exact ⟨j, i, k, h1, h3, List.Perm.swap _ _ _⟩
  · exact ⟨j, k, i, h2, h3, (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)⟩
  · exact ⟨k, j, i, h2, h1, ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))).trans (List.Perm.swap _ _ _)⟩
  · exact ⟨k, j, i, h2, h1, ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))).trans (List.Perm.swap _ _ _)⟩

theorem perm_back {a b c i j k : Fin 74} (p : [a, b, c].Perm [swC i, swC j, swC k]) : [i, j, k].Perm [swC a, swC b, swC c] := by
  have := (p.map swC).symm
  simpa only [List.map_cons, List.map_nil, (swC_spec _).2.2] using this

/-- **Every form that passes the test is in the class of a listed one.** -/
theorem representative {i j k : Fin 74} {w : Fin 10} (H : Allowed (wordsOf i j k w)) : ∃ f, IsStart f ∧ Same f (i, j, k, w) := by
  obtain ⟨a, b, c, h1, h2, p⟩ := exists_sorted i j k
  obtain ⟨a', b', c', h1', h2', p'⟩ := exists_sorted (swC a) (swC b) (swC c)
  have e := swapped_eq (w := w) h1' h2' p'
  have e' := swapped_eq (w := swW w) h1 h2 (perm_back p')
  rw [(swW_spec w).2.2] at e'
  have H1 := allowed_perm p.symm H
  rcases le_total (code a b c w) (code a' b' c' (swW w)) with h | h
  · exact ⟨(a, b, c, w), ⟨h1, h2, H1, by simp only; rw [e]; exact h⟩, Or.inl ⟨p, rfl⟩⟩
  · exact ⟨(a', b', c', swW w), ⟨h1', h2', allowed_perm p'.symm (allowed_swap H1), by simp only; rw [e']; exact h⟩, Or.inr ⟨p'.trans (by simpa using p.map swC), rfl⟩⟩

theorem code_inj {a b c a' b' c' : Fin 74} {w w' : Fin 10} (h : code a b c w = code a' b' c' w') : (a, b, c, w) = (a', b', c', w') := by
  simp only [code, Nat.add_eq, Nat.mul_eq] at h
  simp only [Prod.mk.injEq, Fin.ext_iff]; omega

/-- **Once each**: two listed forms of one class are equal. -/
theorem unique {f g : Form} (hf : IsStart f) (hg : IsStart g) (h : Same f g) : f = g := by
  obtain ⟨a, b, c, w⟩ := f; obtain ⟨a', b', c', w'⟩ := g
  obtain ⟨f1, f2, -, f3⟩ := hf; obtain ⟨g1, g2, -, g3⟩ := hg
  simp only at f1 f2 f3 g1 g2 g3
  rcases h with ⟨p, e⟩ | ⟨p, e⟩ <;> simp only at p e
  · obtain ⟨e1, e2, e3⟩ := sorted_unique (a := a) (b := b) (c := c) f1 f2 g1 g2 (by simpa using p.map Fin.val)
    rw [Fin.ext e1, Fin.ext e2, Fin.ext e3, e]
  · subst e
    rw [swapped_eq g1 g2 (perm_back p), (swW_spec w').2.2] at f3
    rw [swapped_eq f1 f2 p] at g3
    exact code_inj (le_antisymm f3 g3)

/-! ### 4. The number -/

theorem force_eq (n : Nat) (f : Nat → Nat) : force n f = f n := by cases n <;> rfl
theorem sumTo_eq (n : Nat) (f : Nat → Nat) : sumTo n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih, Nat.add_comm (sumTo n f)]; rfl

theorem digits (ws : List (Fin 10)) : (ws.map fun u : Fin 10 => ent CW u).sum = ws.countP (fun u => planeOf u = some 0) + 16 * ws.countP (fun u => planeOf u = some 1) + 256 * ws.countP (fun u => planeOf u = some 2) := by
  have h : ∀ u : Fin 10, ent CW u = (if planeOf u = some 0 then 1 else 0) + 16 * (if planeOf u = some 1 then 1 else 0) + 256 * (if planeOf u = some 2 then 1 else 0) := by decide +kernel
  induction ws with
  | nil => rfl
  | cons u ws ih => simp only [List.map_cons, List.sum_cons, List.countP_cons, decide_eq_true_eq]; rw [ih, h u]; ring

theorem okc_digits : ∀ a b c : Fin 10, okc (a + 16 * b + 256 * c) = true ↔ (1 ≤ a.1 ∧ a.1 ≤ 3) ∧ (1 ≤ b.1 ∧ b.1 ≤ 3) ∧ (1 ≤ c.1 ∧ c.1 ≤ 3) := by decide +kernel

theorem okc_iff {ws : List (Fin 10)} (h : ws.length ≤ 9) : okc (ws.map fun u : Fin 10 => ent CW u).sum = true ↔ ∀ i : Fin 3, 1 ≤ ws.countP (fun u => planeOf u = some i) ∧ ws.countP (fun u => planeOf u = some i) ≤ 3 := by
  have b : ∀ i : Fin 3, ws.countP (fun u => planeOf u = some i) < 10 := fun i => by have := List.countP_le_length (p := fun u => decide (planeOf u = some i)) (l := ws); omega
  rw [digits]
  refine (okc_digits ⟨_, b 0⟩ ⟨_, b 1⟩ ⟨_, b 2⟩).trans ?_
  constructor
  · rintro ⟨h0, h1, h2⟩ i
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    exacts [h0, h1, h2]
  · exact fun h => ⟨h 0, h 1, h 2⟩

/-- The meet of the masks of the words: bit `3q + i` says that no word omits `q` at the plane `i`. -/
def mask (ws : List (Fin 10)) : Nat := ws.foldr (fun u m => Nat.land (ent MW u) m) 4095

theorem mask_bit (ws : List (Fin 10)) (b : Fin 12) : (mask ws).testBit b = true ↔ ∀ u ∈ ws, (ent MW u).testBit b = true := by
  induction ws with
  | nil => simp only [mask, List.foldr_nil, List.not_mem_nil, false_imp_iff, imp_true_iff, iff_true]; revert b; decide +kernel
  | cons u ws ih =>
    have : mask (u :: ws) = ent MW u &&& mask ws := rfl
    rw [this, Nat.testBit_and, Bool.and_eq_true, ih, List.forall_mem_cons]

theorem mask_lt (ws : List (Fin 10)) : mask ws < 2 ^ 12 := by
  induction ws with
  | nil => decide
  | cons u ws ih => exact lt_of_le_of_lt (Nat.and_le_right) ih

theorem mask_zero (ws : List (Fin 10)) : mask ws = 0 ↔ ∀ (q : Fin 4) (i : Fin 3), ∃ u ∈ ws, (planeOf u = none ∨ planeOf u = some i) ∧ q ∉ octs u := by
  have h : ∀ (u : Fin 10) (q : Fin 4) (i : Fin 3), (ent MW u).testBit (3 * q.1 + i.1) = false ↔ (planeOf u = none ∨ planeOf u = some i) ∧ q ∉ octs u := by decide +kernel
  have z : mask ws = 0 ↔ ∀ b : Fin 12, (mask ws).testBit b = false := by
    constructor
    · intro e b; rw [e]; exact Nat.zero_testBit _
    · intro e
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.zero_testBit]
      by_cases hi : i < 12
      · exact e ⟨i, hi⟩
      · exact Nat.testBit_lt_two_pow ((mask_lt ws).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have k : ∀ b : Fin 12, (mask ws).testBit b = false ↔ ∃ u ∈ ws, (ent MW u).testBit b = false := fun b => by
    rw [← Bool.not_eq_true, mask_bit]; push Not; simp
  rw [z]
  constructor
  · intro e q i
    obtain ⟨u, hu, k'⟩ := (k ⟨3 * q.1 + i.1, by omega⟩).1 (e _)
    exact ⟨u, hu, (h u q i).1 k'⟩
  · intro e b
    obtain ⟨u, hu, k'⟩ := e ⟨b.1 / 3, by omega⟩ ⟨b.1 % 3, by omega⟩
    refine (k b).2 ⟨u, hu, ?_⟩
    have := (h u _ _).2 k'
    rwa [show 3 * (b.1 / 3) + b.1 % 3 = b.1 by omega] at this

theorem tables : ∀ i : Fin 74, ent CT i = ent CW (comp i).1 + ent CW (comp i).2.1 ∧ ent MT i = ent MW (comp i).1 &&& ent MW (comp i).2.1 := by decide +kernel

/-- **The computed test is the test of the text.** -/
theorem test_iff (i j k : Fin 74) (w : Fin 10) : test (Nat.add (Nat.add (Nat.add c0 (ent CT i)) (ent CT j)) (ent CT k)) (Nat.land (Nat.land (Nat.land m0 (ent MT i)) (ent MT j)) (ent MT k)) i j k w = true ↔
    Allowed (wordsOf i j k w) ∧ code i j k w ≤ swapped i j k w := by
  have hc : Nat.add (Nat.add (Nat.add (Nat.add c0 (ent CT i)) (ent CT j)) (ent CT k)) (ent CW w) = ((wordsOf i j k w).map fun u : Fin 10 => ent CW u).sum := by
    simp only [wordsOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_eq, (tables _).1, c0]
    change ent CW 4 + ent CW 6 + _ + _ + _ + _ = ent CW 4 + (ent CW 6 + _)
    ring
  have hw : ∀ w : Fin 10, ent MW w &&& 4095 = ent MW w := by decide +kernel
  have hm : Nat.land (Nat.land (Nat.land (Nat.land m0 (ent MT i)) (ent MT j)) (ent MT k)) (ent MW w) = mask (wordsOf i j k w) := by
    simp only [wordsOf, mask, List.foldr_cons, List.foldr_nil, (tables _).2, m0]
    change ((((ent MW 4 &&& ent MW 6) &&& _) &&& _) &&& _) &&& _ = ent MW 4 &&& (ent MW 6 &&& (_ &&& (_ &&& (_ &&& (_ &&& (_ &&& (_ &&& (ent MW w &&& 4095))))))))
    rw [hw]; simp only [Nat.and_assoc]
  unfold test Allowed
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, hc, hm, okc_iff (by simp [wordsOf]), mask_zero]
  tauto

open Classical in
/-- The set of the starting forms. -/
noncomputable def starts : Finset Form := Finset.univ.filter IsStart

/-- **There are 42,809 starting forms.** -/
theorem starts_card : starts.card = 42809 := by
  classical
  rw [← total_eq, starts, Finset.card_filter, Fintype.sum_prod_type]
  rw [sumTo_eq, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, slice, sumTo_eq, ← Fin.sum_univ_eq_sum_range (n := 74)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  by_cases ij : i ≤ j
  swap
  · rw [show Nat.ble i j = false by rw [← Bool.not_eq_true, Nat.ble_eq]; exact ij, cond_false]
    exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun w _ => if_neg fun h => ij h.1
  rw [show Nat.ble i j = true from Nat.ble_eq ▸ ij, cond_true, force_eq, force_eq, plane, sumTo_eq, ← Fin.sum_univ_eq_sum_range (n := 74)]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases jk : j ≤ k
  swap
  · rw [show Nat.ble j k = false by rw [← Bool.not_eq_true, Nat.ble_eq]; exact jk, cond_false]
    exact Finset.sum_eq_zero fun w _ => if_neg fun h => jk h.2.1
  rw [show Nat.ble j k = true from Nat.ble_eq ▸ jk, cond_true, force_eq, force_eq, row, sumTo_eq, ← Fin.sum_univ_eq_sum_range (n := 10)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [cond_eq_ite]
  refine if_congr ?_ rfl rfl
  rw [test_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨ij, jk, h⟩⟩

end FivePath
