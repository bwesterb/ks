import NineTriples.Main

/-! # Finite facts about the graph on 26 rays

`cs` lists 23 of its 631 colourings, as bits.  Every statement below asks for a member of `cs` with a few prescribed values; all are checked by the kernel. -/

open NineTriples

namespace NoSmallCompletion

set_option maxRecDepth 100000

/-- 23 colourings of the 26 rays; bit `a` is the value of ray `a`. -/
def cs : List ℕ := [25205844, 16918305, 6099084, 2410770, 13648993, 6824521, 26415370, 31457940, 3809418, 28313865, 13177618, 7364692, 18159762, 8440932, 24379466, 5268769, 9114252, 7110804, 11552841, 29365836, 23077457, 26221705, 5083282]

/-- The 22 right angles that lie in no base, as `(ae e, be e)`; number 3 is `(2, 8)`. -/
def ae : Fin 22 → Fin 26 := ![0, 0, 1, 2, 3, 4, 5, 6, 6, 9, 9, 10, 10, 11, 11, 12, 12, 20, 21, 22, 23, 24]
def be : Fin 22 → Fin 26 := ![15, 16, 5, 8, 15, 17, 7, 16, 17, 14, 18, 18, 19, 13, 19, 13, 14, 25, 25, 25, 25, 25]

/-- Possible supports of two orthogonal outside rays that have at least two old neighbours each: `bA i k` and `bB i k`, `k = 0, 1, 2` (two elements are written with a repetition). -/
def bA : Fin 24 → Fin 3 → Fin 26 := ![![1, 22, 22], ![1, 23, 23], ![1, 24, 24], ![2, 3, 3], ![2, 4, 14], ![3, 8, 13], ![4, 8, 8], ![7, 20, 20], ![7, 23, 23], ![7, 24, 24], ![1, 18, 18], ![7, 19, 19], ![15, 19, 19], ![12, 17, 17], ![18, 22, 22], ![12, 13, 13], ![13, 20, 20], ![14, 22, 22], ![12, 14, 14], ![17, 18, 18], ![19, 20, 20], ![12, 15, 15], ![19, 20, 20], ![18, 22, 22]]
def bB : Fin 24 → Fin 3 → Fin 26 := ![![15, 19, 19], ![12, 17, 17], ![18, 22, 22], ![12, 13, 13], ![13, 20, 20], ![14, 22, 22], ![12, 14, 14], ![17, 18, 18], ![19, 20, 20], ![12, 15, 15], ![19, 20, 20], ![18, 22, 22], ![1, 22, 22], ![1, 23, 23], ![1, 24, 24], ![2, 3, 3], ![2, 4, 14], ![3, 8, 13], ![4, 8, 8], ![7, 20, 20], ![7, 23, 23], ![7, 24, 24], ![1, 18, 18], ![7, 19, 19]]

/-- Every member of `cs` is a colouring. -/
theorem cs_col : ∀ c ∈ cs, (∀ v w : Fin 26, c.testBit v = true → c.testBit w = true → ¬G26.Adj v w) ∧
    ∀ t ∈ bases, c.testBit t.1 = true ∨ c.testBit t.2.1 = true ∨ c.testBit t.2.2 = true := by
  have k : (cs.all fun c => ((List.finRange 26).all fun v => (List.finRange 26).all fun w => !(c.testBit v && c.testBit w && (nb v).testBit w)) &&
      bases.all fun t => c.testBit t.1 || c.testBit t.2.1 || c.testBit t.2.2) = true := by decide +kernel
  intro c hc
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 k c hc)
  refine ⟨fun v w hv hw a => ?_, fun t ht => by simpa [or_assoc] using List.all_eq_true.1 h2 t ht⟩
  have := List.all_eq_true.1 (List.all_eq_true.1 h1 v (List.mem_finRange v)) w (List.mem_finRange w)
  have a' : (nb v).testBit w = true := a
  rw [hv, hw, a'] at this
  simp at this

/-- An optional right angle meets `c`. -/
def ht (o : Option (Fin 22)) (c : ℕ) : Bool := match o with | none => true | some e => c.testBit (ae e) || c.testBit (be e)
/-- An optional ray is 0 in `c`. -/
def zr (s : Option (Fin 26)) (c : ℕ) : Bool := match s with | none => true | some a => !c.testBit a
/-- `a` lies on the right angle `e` or is orthogonal to one of its rays, and `e` is not number 3: then a ray that is orthogonal to a neighbour of `a` cannot have the support `e`. -/
def wv (s : Option (Fin 26)) (o : Option (Fin 22)) : Bool := match s, o with
  | some a, some e => e != 3 && (a == ae e || a == be e || (nb a).testBit (ae e) || (nb a).testBit (be e))
  | _, _ => false
/-- The same without the orthogonal rays. -/
def wx (s : Option (Fin 26)) (o : Option (Fin 22)) : Bool := match s, o with
  | some a, some e => e != 3 && (a == ae e || a == be e)
  | _, _ => false

lemma get {p : ℕ → Bool} (h : cs.any p = true) : ∃ c ∈ cs, p c = true := List.any_eq_true.1 h

theorem f1 : ∀ a : Fin 26, a ≠ X → (cs.any fun c => c.testBit a && ht (some 3) c) = true := by decide +kernel
theorem f2 : ∀ o p q : Option (Fin 22), (cs.any fun c => (wv (some X) o || ht o c) && (wv (some X) p || ht p c) && (wv (some X) q || ht q c)) = true := by decide +kernel
theorem f5 : ∀ (a b : Fin 26) (o : Option (Fin 22)), a ≠ b →
    ((cs.any fun c => c.testBit a && c.testBit b && (!(o == some 3 || a == 21 || b == 21) || ht (some 3) c)) ||
     (cs.any fun c => c.testBit a && (wv (some b) o || ht o c) && (!(o == some 3 || a == 21 || b == 21) || ht (some 3) c)) ||
     (cs.any fun c => c.testBit b && (wv (some a) o || ht o c) && (!(o == some 3 || a == 21 || b == 21) || ht (some 3) c))) = true := by decide +kernel
theorem f6 : ∀ (s : Option (Fin 26)) (o p : Option (Fin 22)), (cs.any fun c => zr s c && (wx s o || ht o c) && (wx s p || ht p c)) = true := by decide +kernel
theorem f6s : ∀ o p : Option (Fin 22), (cs.any fun c => zr (some 21) c && (wx (some 21) o || ht o c) && (wx (some 21) p || ht p c) && ht (some 3) c) = true := by decide +kernel
theorem f7 : ∀ a s : Fin 26, a ≠ X → a ≠ s → G26.Adj a s ∨ 20 ≤ s → (cs.any fun c => c.testBit a && zr (some s) c && (a != 21 || ht (some 3) c)) = true := by decide +kernel
theorem f8 : ∀ i : Fin 24, (cs.any fun c => zr (some (bA i 0)) c && zr (some (bA i 1)) c && zr (some (bA i 2)) c && ht (some 3) c) = true := by decide +kernel
theorem f9 : ∀ (s : Fin 26) (e : Fin 22) (o : Option (Fin 22)), (s = ae e ∨ s = be e) → wx (some s) o = false → (o = none ∨ o = some 3 → s < 20) →
    (cs.any fun c => ht (some e) c && ((!ht o c && o != some 3) || (zr (some s) c && ht o c))) = true := by decide +kernel
theorem f10 : ∀ (a b : Fin 26) (o : Option (Fin 22)), a ≠ b → ¬G26.Adj a b → wv (some a) o = false → wv (some b) o = false →
    ((cs.any fun c => zr (some a) c && c.testBit b && ht o c && (!(a == 21 || b == 21) || ht (some 3) c)) ||
     (cs.any fun c => zr (some b) c && c.testBit a && ht o c && (!(a == 21 || b == 21) || ht (some 3) c))) = true := by decide +kernel
theorem f11 : ∀ a b : Option (Fin 26), (cs.any fun c => zr a c && zr b c) = true := by decide +kernel
theorem f11s : ∀ a b : Option (Fin 26), (a ≠ some 2 ∧ a ≠ some 8) → (b ≠ some 2 ∧ b ≠ some 8) →
    (cs.any fun c => zr a c && zr b c && ht (some 3) c) = true := by decide +kernel

/-! ### The list of pairs of supports -/

theorem d1 : ∀ i k k' l l', ¬(G26.Adj (bA i k) (bA i k') ∧ G26.Adj (bB i l) (bB i l')) := by decide +kernel
theorem d2 : ∀ i k l, bA i k ≠ bB i l := by decide +kernel
theorem d3 : ∀ i k k', ¬(bA i k = 2 ∧ bA i k' = 8) := by decide +kernel
/-- Which of the two placements the pair belongs to. -/
def kind (i : Fin 24) : Bool := decide (i.val % 12 < 10)
theorem d4 : ∀ i j k k' l l', kind i = kind j → bA i k ≠ bA i k' → bA i k = bA j l → bA i k' = bA j l' → i = j := by decide +kernel
theorem d4' : ∀ i j k k' l l', kind i = kind j → bB i k ≠ bB i k' → bB i k = bB j l → bB i k' = bB j l' → i = j := by decide +kernel
theorem d5 : ∀ k k' l l' : Fin 3, k ≠ k' → l ≠ l' → k = l ∨ k = l' ∨ k' = l ∨ k' = l' := by decide

end NoSmallCompletion
