import ThreeExtraEnds.Rows

/-!
# Rows with several families of lists

As `ThreeExtraEnds.Rows`, but the choice may be made from any one of the families `fs` (each a list of intervals).  Program and proofs are those
of `Rows.lean` with this change; the shape has no list of its own.
-/

namespace ThreeExtraEnds.Rows

/-- A choice from one of the families. -/
def Sol2 (fs : List (List (ℕ × ℕ))) (g : ℕ → ℕ → Prop) : Prop :=
  ∃ s : ℕ → Prop, (∀ a b, s a → s b → ¬g a b) ∧ ∃ L ∈ fs, ∀ l ∈ L, ∃ a, isIn l a = true ∧ s a

/-- `r` maps families into families. -/
def famSym (fs : List (List (ℕ × ℕ))) (n r : ℕ) : Bool :=
  fs.all fun L' => fs.any fun L => L.all fun l => L'.any fun l' => Nat.ble l'.2 n && (pts l').all fun a => isIn l (img r a)

def nodeOk2 (sh : Shape) (fs : List (List (ℕ × ℕ))) (db pt : ℕ → ℕ) (N j : ℕ) (n : List ℕ × List ℕ) : Bool :=
  let E := sh.B ++ digits 24 (db j)
  let P := mat E
  let W := mul E (mul E P)
  fs.any (fun L => fits n.1 L) && go sh db pt N j P W (pairs n.1) n.2

def chunkOk2 (sh : Shape) (fs : List (List (ℕ × ℕ))) (db pt : ℕ → ℕ) (N : ℕ) : ℕ → List (List ℕ × List ℕ) → Bool
  | _, [] => true
  | j, n :: l => nodeOk2 sh fs db pt N j n && chunkOk2 sh fs db pt N (Nat.succ j) l

def Holds2 (sh : Shape) (fs : List (List (ℕ × ℕ))) (db : ℕ → ℕ) (j : ℕ) : Prop :=
  ∀ g, Gr sh g → (∀ c ∈ digits 24 (db j), g (ca c) (cb c)) → Sol2 fs g

variable {sh : Shape} {fs : List (List (ℕ × ℕ))} {g : ℕ → ℕ → Prop} {db pt : ℕ → ℕ} {N : ℕ}

lemma refOk2_sound (hn : sh.n ≤ 32) (hS : ∀ k < N, isSym sh (pt k) = true ∧ famSym fs sh.n (pt k) = true) (hg : Gr sh g) {j C r : ℕ} (hC : Inside g C)
    (ih : ∀ i < j, Holds2 sh fs db i) (h : refOk sh db pt N j C r = true) : Sol2 fs g := by
  simp only [refOk, digOk, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, hk⟩, h3⟩ := h
  obtain ⟨h, hf⟩ := hS _ hk
  generalize pt (Nat.land r 8191) = u at h h3 hf
  simp only [isSym, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, List.any_eq_true, Nat.ble_eq] at h
  simp only [famSym, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Nat.ble_eq] at hf
  obtain ⟨⟨⟨h2, hB⟩, -⟩, hX⟩ := h
  obtain ⟨sur, lt, inj⟩ := isPerm_sound h2
  let g' : ℕ → ℕ → Prop := fun a b => a < sh.n ∧ b < sh.n ∧ g (img u a) (img u b)
  have tr : ∀ {c}, ((ca c < sh.n ∧ cb c < sh.n) ∧ bit C (img u (ca c)) (img u (cb c)) = true) → g' (ca c) (cb c) := fun h =>
    ⟨h.1.1, h.1.2, hC _ ((lt _ h.1.1).trans_le hn) _ ((lt _ h.1.2).trans_le hn) h.2⟩
  have hg' : Gr sh g' := by
    refine ⟨fun a b h => ⟨h.2.1, h.1, hg.symm _ _ h.2.2⟩, fun a h => hg.irr _ h.2.2, fun a b h => h.1, ?_, fun c hc => ⟨(hB c hc).1.1, (hB c hc).1.2, mat_inside hn hg hg.base _ ((lt _ (hB c hc).1.1).trans_le hn) _
        ((lt _ (hB c hc).1.2).trans_le hn) (hB c hc).2⟩, ?_⟩
    · intro a b c d hac hbd h1 h2 h3 h4
      exact hg.sq _ _ _ _ (fun e => hac (inj _ h1.1 _ h2.2.1 e)) (fun e => hbd (inj _ h1.2.1 _ h3.2.1 e))
        h1.2.2 h2.2.2 h3.2.2 h4.2.2
    · intro m hm a ha x y z hx hy hz n1 n2 n3 g1 g2 g3
      obtain ⟨m', hm', hall⟩ := hX m hm
      have key : ∀ a < sh.n, isIn m a = isIn m' (img u a) := fun a ha => by
        have := hall a (List.mem_range.2 ha)
        revert this
        cases isIn m a <;> cases isIn m' (img u a) <;> simp [same]
      exact hg.cap m' hm' (img u a) (by rw [← key a g1.1]; exact ha) (img u x) (img u y) (img u z) (by rw [← key x g1.2.1]; exact hx)
        (by rw [← key y g2.2.1]; exact hy) (by rw [← key z g3.2.1]; exact hz) (fun e => n1 (inj _ g1.2.1 _ g2.2.1 e))
        (fun e => n2 (inj _ g1.2.1 _ g3.2.1 e)) (fun e => n3 (inj _ g2.2.1 _ g3.2.1 e)) g1.2.2 g2.2.2 g3.2.2
  obtain ⟨s, s1, L', hL', s2⟩ := ih _ h1 g' hg' fun c hc => tr (h3 c hc)
  obtain ⟨L, hL, hLL⟩ := hf L' hL'
  refine ⟨fun x => ∃ i < sh.n, img u i = x ∧ s i, ?_, L, hL, ?_⟩
  · rintro _ _ ⟨i, hi, rfl, si⟩ ⟨i', hi', rfl, si'⟩ h
    exact s1 i i' si si' ⟨hi, hi', h⟩
  · intro l hl
    obtain ⟨l', hl', hle, hall⟩ := hLL l hl
    obtain ⟨a, ha, sa⟩ := s2 l' hl'
    exact ⟨img u a, hall a (mem_pts.2 ha), a, (isIn_iff.1 ha).2.trans_le hle, rfl, sa⟩

lemma go2_sound (hn : sh.n ≤ 32) (hS : ∀ k < N, isSym sh (pt k) = true ∧ famSym fs sh.n (pt k) = true) (hX : ∀ m ∈ sh.X, m.2 ≤ sh.n) (hg : Gr sh g) {j : ℕ} {E : List ℕ}
    (hE : ∀ c ∈ E, g (ca c) (cb c)) (ih : ∀ i < j, Holds2 sh fs db i) :
    ∀ {os : List (ℕ × ℕ)} {rs : List ℕ}, go sh db pt N j (mat E) (mul E (mul E (mat E))) os rs = true → ∀ e ∈ os, g e.1 e.2 → Sol2 fs g
  | [], _, _, o, ho, _ => by cases ho
  | o' :: os, rs, h, o, ho, hgo => by
    unfold go at h; rw [cond_eq_ite] at h
    split_ifs at h with hr
    · rcases List.mem_cons.1 ho with rfl | ho
      · simp only [no, Bool.or_eq_true] at hr
        rcases hr with (hr | hr) | hr
        · exact absurd hgo (refused_sound hn hg hE ((hg.lt _ _ (hg.symm _ _ hgo)).trans_le hn) hr)
        · exact absurd hgo (full_sound hg hn hX (mat_inside hn hg hE) hr)
        · exact absurd (hg.symm _ _ hgo) (full_sound hg hn hX (mat_inside hn hg hE) hr)
      · exact go2_sound hn hS hX hg hE ih h o ho hgo
    · cases rs with
      | nil => cases h
      | cons r rs =>
        simp only [Bool.and_eq_true] at h
        rcases List.mem_cons.1 ho with rfl | ho
        · exact refOk2_sound hn hS hg (put_inside hn hg (mat_inside hn hg hE) hgo) ih h.1
        · exact go2_sound hn hS hX hg hE ih h.2 o ho hgo

theorem nodeOk2_sound (hn : sh.n ≤ 32) (hS : ∀ k < N, isSym sh (pt k) = true ∧ famSym fs sh.n (pt k) = true) (hX : ∀ m ∈ sh.X, m.2 ≤ sh.n) {j : ℕ} {n : List ℕ × List ℕ}
    (h : nodeOk2 sh fs db pt N j n = true) (ih : ∀ i < j, Holds2 sh fs db i) : Holds2 sh fs db j := by
  intro g hg hE
  simp only [nodeOk2, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨⟨L, hL, h1⟩, h2⟩ := h
  have hE' : ∀ c ∈ sh.B ++ digits 24 (db j), g (ca c) (cb c) := fun c hc => (List.mem_append.1 hc).elim (hg.base c) (hE c)
  by_cases e : ∃ a ∈ n.1, ∃ b ∈ n.1, g a b
  · obtain ⟨a, ha, b, hb, gab⟩ := e
    have hab : a ≠ b := by rintro rfl; exact hg.irr _ gab
    rcases mem_pairs ha hb hab with h | h
    · exact go2_sound hn hS hX hg hE' ih h2 _ h gab
    · exact go2_sound hn hS hX hg hE' ih h2 _ h (hg.symm _ _ gab)
  · push Not at e
    exact ⟨fun a => a ∈ n.1, fun a b ha hb => e a ha b hb, L, hL, fun l hl => fits_sound h1 l hl⟩

theorem chunk2_sound (hn : sh.n ≤ 32) (hS : ∀ k < N, isSym sh (pt k) = true ∧ famSym fs sh.n (pt k) = true) (hX : ∀ m ∈ sh.X, m.2 ≤ sh.n) :
    ∀ {l : List (List ℕ × List ℕ)} {a : ℕ}, chunkOk2 sh fs db pt N a l = true → (∀ i < a, Holds2 sh fs db i) → ∀ i < a + l.length, Holds2 sh fs db i
  | [], _, _, ih, i, hi => ih i (by simpa using hi)
  | n :: l, a, h, ih, i, hi => by
    simp only [chunkOk2, Bool.and_eq_true] at h
    refine chunk2_sound hn hS hX h.2 (fun i hi => ?_) i (by rw [List.length_cons] at hi; simp only [Nat.succ_eq_add_one]; omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    exacts [ih i hi, nodeOk2_sound hn hS hX h.1 ih]

end ThreeExtraEnds.Rows
