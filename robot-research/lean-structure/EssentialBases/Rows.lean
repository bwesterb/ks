import SixResidual.World

/-!
# Any pattern of bases as a propositional problem

`Pt`: a pattern of bases with interior rays `0, …, n - 1` (`n ≤ 15`) in known octants (`C`, two bits each).  A member
`(xs, 0)` of `B` is a base of the interior rays `xs`; `(xs, i)` with `i = 1, 2, 3` is a side base: two interior rays `xs`
and a ray in the plane number `i`.  `W P p`: every choice of one ray in every base is prevented, and every list of
equalities in `G` contains one that fails.  The statements and their numbers, and all clauses about single pairs and
triples of rays (`Desc`), are those of `SixResidual.Search`; their proofs are used as they are.

A chosen ray is a number: `x < 15` is the interior ray `x`; `15 i + z` is the plane ray of the side base with label `i`
that contains the interior ray `z`.
-/

open TwelveInterior SixSearch SixResidual

namespace EssentialBases.Srch

structure Pt where
  C : ℕ
  n : ℕ
  B : List (List ℕ × ℕ)
  G : List (List (ℕ × ℕ × ℕ))

/-- What can prevent that `s` and `t` are both chosen, for the axis `a`. -/
def iblk (C a s t : ℕ) : List ℕ :=
  bif Nat.blt s 15 then
    bif Nat.blt t 15 then blk C a s t
    else bif sy C (Nat.div t 15) s (Nat.mod t 15) then [aQ (Nat.div t 15) s (Nat.mod t 15)] else []
  else bif Nat.blt t 15 then
      bif sy C (Nat.div s 15) t (Nat.mod s 15) then [aQ (Nat.div s 15) t (Nat.mod s 15)] else []
    else bif Nat.beq (Nat.div s 15) (Nat.div t 15) then [aQ (Nat.div s 15) (Nat.mod s 15) (Nat.mod t 15)] else []

def iblks (C a s : ℕ) : List ℕ → List ℕ
  | [] => []
  | t :: ts => app (iblk C a s t) (iblks C a s ts)
def rowL (C a : ℕ) : List ℕ → List ℕ
  | [] => []
  | s :: ss => app (iblks C a s ss) (rowL C a ss)

def mem (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => Nat.beq x y || mem x ys

/-- `s` is a ray of the base `b` and may get the value 1 if the axis `a` has it. -/
def iok (a : ℕ) (b : List ℕ × ℕ) (s : ℕ) : Bool :=
  bif Nat.blt s 15 then mem s b.1 else ne' (Nat.div s 15) a && Nat.beq (Nat.div s 15) b.2 && mem (Nat.mod s 15) b.1

def okR (a : ℕ) : List (List ℕ × ℕ) → List ℕ → Bool
  | [], [] => true
  | b :: bs, s :: ss => iok a b s && okR a bs ss
  | _, _ => false

/-- **Every choice is prevented, and no list of equalities holds completely.** -/
structure W (P : Pt) (p : ℕ → ℝ × ℝ) : Prop where
  ne : ∀ k, Nz (p k)
  oct : ∀ k, TwelveInterior.oct (p k) = oc P.C k
  unit : ∀ b ∈ P.B, ∀ x ∈ b.1, ∀ y ∈ b.1, x ≠ y → Perp p x y
  side : ∀ b ∈ P.B, b.2 ≠ 0 → ∀ x ∈ b.1, ∀ y ∈ b.1, Eqv p b.2 x y
  row : ∀ a xs, is3 a = true → okR a P.B xs = true → ∃ l ∈ rowL P.C a xs, Lit N (Hold p) l
  goal : ∀ g ∈ P.G, ∃ t ∈ g, ¬Eqv p t.1 t.2.1 t.2.2

/-- A pattern of the old kind without bases. -/
def Pt.old (P : Pt) : Pat := ⟨P.C, 0, false⟩

lemma W.old {P : Pt} {p : ℕ → ℝ × ℝ} (h : W P p) : World P.old p where
  ne := h.ne
  oct := h.oct
  unit x y e := by
    have : Nat.blt x 0 = false := by rw [← Bool.not_eq_true, blt_iff]; omega
    simp [Pat.un, Pt.old, this] at e
  side e := by simp [Pt.old] at e
  row a xs b e := by
    exfalso
    have key : ∀ m xs, chk 0 (m + 1) xs 0 = true → False := by
      intro m xs h
      obtain ⟨h1, h2⟩ := chk_iff h
      have := (h2 0 (by omega)).2
      omega
    unfold Pat.ok at e
    cases b
    · exact key 4 xs (by simpa [Pt.old] using (Bool.and_eq_true _ _ ▸ e).2)
    · simp [Pt.old] at e

/-- The clauses. -/
inductive Cl
  | base (d : SixSearch.Desc) | unit (x y : ℕ) | side (i x y : ℕ) | row (a : ℕ) (xs : List ℕ) | goal (k : ℕ)

def anyB (f : List ℕ × ℕ → Bool) : List (List ℕ × ℕ) → Bool
  | [] => false
  | b :: bs => f b || anyB f bs

def goalL : List (ℕ × ℕ × ℕ) → List ℕ
  | [] => []
  | t :: ts => neg (aQ t.1 t.2.1 t.2.2) :: goalL ts
def goalOk : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | t :: ts => is3 t.1 && lt15 t.2.1 && lt15 t.2.2 && goalOk ts

def Cl.good (P : Pt) : Cl → Bool
  | .base d => d.good P.old
  | .unit x y => lt15 x && lt15 y && ne' x y && anyB (fun b => mem x b.1 && mem y b.1) P.B
  | .side i x y => is3 i && lt15 x && lt15 y && anyB (fun b => Nat.beq b.2 i && mem x b.1 && mem y b.1) P.B
  | .row a xs => is3 a && okR a P.B xs
  | .goal k => Nat.blt k P.G.length && goalOk (P.G.getD k [])

def Cl.lits (P : Pt) : Cl → List ℕ
  | .base d => d.lits P.C
  | .unit x y => [aP x y]
  | .side i x y => [aQ i x y]
  | .row a xs => rowL P.C a xs
  | .goal k => goalL (P.G.getD k [])

lemma mem_iff {x : ℕ} {l : List ℕ} : mem x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [mem]
  | cons y l ih => simp [mem, ih, Nat.beq_eq]

lemma anyB_iff {f : List ℕ × ℕ → Bool} {l : List (List ℕ × ℕ)} : anyB f l = true ↔ ∃ b ∈ l, f b = true := by
  induction l with
  | nil => simp [anyB]
  | cons y l ih => simp [anyB, ih]

lemma tr_goal {p : ℕ → ℝ × ℝ} {g : List (ℕ × ℕ × ℕ)} (h : goalOk g = true) (ht : ∃ t ∈ g, ¬Eqv p t.1 t.2.1 t.2.2) :
    Tr p (goalL g) := by
  induction g with
  | nil => simp at ht
  | cons s g ih =>
    simp only [goalOk, Bool.and_eq_true, is3_iff] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine tr_neg (hQ h1 (blt_iff.1 h2) (blt_iff.1 h3)) fun hs => ih h4 ?_
    obtain ⟨t, ht, hn⟩ := ht
    rcases List.mem_cons.1 ht with rfl | ht
    exacts [absurd hs hn, ⟨t, ht, hn⟩]

/-- **Every clause holds in every `W`.** -/
theorem cl_true {P : Pt} {p : ℕ → ℝ × ℝ} (h : W P p) (c : Cl) (hc : c.good P = true) : Tr p (c.lits P) := by
  have b15 : ∀ {x}, lt15 x = true ↔ x < 15 := blt_iff
  cases c with
  | base d => exact SixSearch.desc_true h.old d hc
  | unit x y =>
    simp only [Cl.good, Bool.and_eq_true, b15, ne'_iff, anyB_iff, mem_iff] at hc
    obtain ⟨⟨⟨hx, hy⟩, hn⟩, b, hb, h1, h2⟩ := hc
    exact tr_one (hP hx hy) (h.unit b hb x h1 y h2 hn)
  | side i x y =>
    simp only [Cl.good, Bool.and_eq_true, b15, is3_iff, anyB_iff, mem_iff, Nat.beq_eq] at hc
    obtain ⟨⟨⟨hi, hx⟩, hy⟩, b, hb, ⟨rfl, h1⟩, h2⟩ := hc
    exact tr_one (hQ hi hx hy) (h.side b hb (by omega) x h1 y h2)
  | row a xs =>
    simp only [Cl.good, Bool.and_eq_true] at hc
    exact h.row a xs hc.1 hc.2
  | goal k =>
    simp only [Cl.good, Bool.and_eq_true, blt_iff] at hc
    refine tr_goal hc.2 (h.goal _ ?_)
    rw [List.getD_eq_getElem _ _ hc.1]; exact List.getElem_mem _

theorem cl_mask {P : Pt} {p : ℕ → ℝ × ℝ} (h : W P p) (c : Cl) (hc : c.good P = true) :
    True' N (Hold p) (maskOf (c.lits P)) := by
  obtain ⟨l, hl, h⟩ := cl_true h c hc
  exact ⟨l, testBit_maskOf.2 hl, h⟩

end EssentialBases.Srch
