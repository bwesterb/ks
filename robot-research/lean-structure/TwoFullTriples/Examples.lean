import TwoFullTriples.Main

/-!
# Controls

* `candidate_exists`: without the numbers `SearchEmpty 0`, and so every `SearchEmpty d`, would be false: there is a candidate on two full and seven binary contexts, with twenty
  contacts, checked by the kernel.  It is one of the 39 graphs that the search program sends to its interval test.
* `short_contact_needed`: `obstructs_iff` is false if two shorter options may be in contact.
* `height_sharp`: the height bound is attained for two arrows, `c_2 = 1/9`.
* `no_obstruction_below_two`: the claim of section 5 that a path sum below 2 is impossible.
-/

open scoped InnerProductSpace
open OneFullTriple

namespace TwoFullTriples

open Slot

/-! ### A candidate -/

abbrev Sl := Slot (Fin 2) (Fin 3) (Fin 7)

namespace Example

/-- The contacts. -/
def con : List (Sl × Sl) :=
  [(root 0 0, short 0), (root 0 0, short 2), (root 0 1, short 1), (root 0 1, short 3), (root 0 2, short 4), (root 0 2, short 5),
   (root 1 0, short 0), (root 1 0, short 1), (root 1 1, short 2), (root 1 1, short 4), (root 1 2, short 3), (root 1 2, short 5),
   (long 0, long 3), (long 0, short 6), (long 1, long 2), (long 1, short 6), (long 2, long 5), (long 3, long 4), (long 4, long 6), (long 5, long 6)]

/-- For every contact a choice that takes both ends of this contact only: the two roots, and the pairs whose longer option is taken. -/
def wit : List ((Sl × Sl) × (Fin 3 × Fin 3) × List (Fin 7)) :=
  con.zip [((0, 1), [2, 4]), ((0, 0), [0, 1, 6]), ((1, 2), [3, 5]), ((1, 0), [0, 1, 6]), ((2, 2), [3, 5]), ((2, 1), [2, 4]), ((1, 0), [1, 3, 6]),
    ((0, 0), [0, 2, 6]), ((2, 1), [4, 5]), ((0, 1), [0, 2, 6]), ((2, 2), [4, 5]), ((1, 2), [1, 3, 6]), ((1, 0), [0, 1, 3, 6]), ((0, 1), [0, 2, 4]),
    ((0, 0), [0, 1, 2, 6]), ((1, 2), [1, 3, 5]), ((2, 1), [2, 4, 5]), ((2, 2), [3, 4, 5]), ((0, 1), [0, 2, 4, 6]), ((1, 2), [1, 3, 5, 6])]

def adj (a b : Sl) : Bool := con.contains (a, b) || con.contains (b, a)

def gr : SimpleGraph Sl where
  Adj a b := a ≠ b ∧ adj a b = true
  symm := ⟨fun a b h => ⟨h.1.symm, by rw [adj, Bool.or_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel gr.Adj := fun a b => inferInstanceAs (Decidable (a ≠ b ∧ adj a b = true))

/-- Reached within `n` arrows. -/
def reach (z : Fin 2 → Fin 3) : ℕ → Sl → Bool
  | _, root c k => z c == k
  | 0, _ => false
  | n + 1, long i => con.any fun e => (e.2 == short i) && reach z n e.1
  | _ + 1, short _ => false

theorem gr_of_con : ∀ e ∈ con, gr.Adj e.1 e.2 := by decide +kernel

theorem reach_sound (z : Fin 2 → Fin 3) (n : ℕ) : ∀ s, reach z n s = true → Reach gr z s := by
  induction n with
  | zero =>
    rintro (⟨c, k⟩ | i | i) h
    · obtain rfl : z c = k := by simpa [reach] using h
      exact .root c
    · simp [reach] at h
    · simp [reach] at h
  | succ n ih =>
    rintro (⟨c, k⟩ | i | i) h
    · obtain rfl : z c = k := by simpa [reach] using h
      exact .root c
    · simp only [reach, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨e, he, h1, h2⟩ := h
      exact (ih _ h2).step (h1 ▸ gr_of_con e he : gr.Adj e.1 (short i))
    · simp [reach] at h

theorem mem_con {a b : Sl} (h : gr.Adj a b) : (a, b) ∈ con ∨ (b, a) ∈ con := by
  have := h.2
  simpa only [adj, Bool.or_eq_true, List.contains_iff_mem] using this

/-- `a` is taken in the choice of a witness. -/
def taken (w : (Fin 3 × Fin 3) × List (Fin 7)) : Sl → Bool
  | root c k => (if c = 0 then w.1.1 else w.1.2) == k
  | long i => w.2.contains i
  | short i => !w.2.contains i

theorem taken_iff (w : (Fin 3 × Fin 3) × List (Fin 7)) (s : Sl) :
    taken w s = true ↔ Picked (fun c => if c = 0 then w.1.1 else w.1.2) (fun i => i ∈ w.2) s := by
  cases s with
  | root c k => show (_ == _) = true ↔ _ = _; rw [beq_iff_eq]
  | long i => show List.contains _ _ = true ↔ _ ∈ _; rw [List.contains_iff_mem]
  | short i => show (!List.contains _ _) = true ↔ ¬_ ∈ _; simp

def ctxN : Sl → ℕ
  | root c _ => c
  | long i => i + 2
  | short i => i + 2

theorem ctxN_iff (a b : Sl) : ctxN a = ctxN b ↔ ctx a = ctx b := by revert a b; decide +kernel

def slots : List Sl :=
  [root 0 0, root 0 1, root 0 2, root 1 0, root 1 1, root 1 2, long 0, long 1, long 2, long 3, long 4, long 5, long 6,
    short 0, short 1, short 2, short 3, short 4, short 5, short 6]

theorem mem_slots (a : Sl) : a ∈ slots := by revert a; decide +kernel

def perp (a b : Sl) : Bool := (a != b) && (ctxN a == ctxN b || adj a b)

/-- May be equal, as a test. -/
def may (a b : Sl) : Bool := (ctxN a < 2 || ctxN b < 2) && (ctxN a != ctxN b) &&
  con.all fun e => !((ctxN e.1 == ctxN a && ctxN e.2 == ctxN b) || (ctxN e.1 == ctxN b && ctxN e.2 == ctxN a))

theorem may_sound {a b : Sl} (h : may a b = true) : MayEqual gr a b := by
  simp only [may, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have rt : ∀ s : Sl, ctxN s < 2 → s.IsRoot := by
    rintro (_ | i | i) h
    · trivial
    · simp only [ctxN] at h; omega
    · simp only [ctxN] at h; omega
  refine ⟨h1.imp (rt a) (rt b), fun e => h2 ((ctxN_iff a b).2 e), ?_⟩
  rintro ⟨a', b', g, ea, eb⟩
  rw [← ctxN_iff] at ea eb
  rcases mem_con g with m | m
  · rcases (h3 _ m).1 with h | h
    exacts [h ea, h eb]
  · rcases (h3 _ m).2 with h | h
    exacts [h eb, h ea]

theorem squares : (slots.all fun a => slots.all fun c => (a == c) || may a c ||
    ((slots.filter fun b => perp a b && perp b c).all fun b => (slots.filter fun b => perp a b && perp b c).all fun d => (b == d) || may b d)) = true := by
  decide +kernel

theorem ends : ∀ i j : Fin 3, (con.any fun e => reach ![i, j] 7 e.1 && reach ![i, j] 7 e.2) = true := by decide +kernel

theorem irr : ∀ e ∈ con, ∃ w ∈ wit, w.1 = e ∧ taken w.2 e.1 = true ∧ taken w.2 e.2 = true ∧
    ∀ e' ∈ con, taken w.2 e'.1 = true → taken w.2 e'.2 = true → e' = e := by decide +kernel

theorem noShort : ∀ i j : Fin 7, ¬gr.Adj (short i) (short j) := by decide +kernel

theorem irredundant : Irredundant gr := by
  have key : ∀ a b, (a, b) ∈ con → ∃ (z : Fin 2 → Fin 3) (l : Fin 7 → Prop), Picked z l a ∧ Picked z l b ∧
      ∀ a' b', gr.Adj a' b' → Picked z l a' → Picked z l b' → s(a', b') = s(a, b) := by
    intro a b h
    obtain ⟨w, -, -, h1, h2, h3⟩ := irr _ h
    refine ⟨_, _, (taken_iff _ _).1 h1, (taken_iff _ _).1 h2, fun a' b' g ha hb => ?_⟩
    rcases mem_con g with m | m
    · cases h3 _ m ((taken_iff _ _).2 ha) ((taken_iff _ _).2 hb); rfl
    · cases h3 _ m ((taken_iff _ _).2 hb) ((taken_iff _ _).2 ha); exact Sym2.eq_swap
  intro a b h
  rcases mem_con h with m | m
  · exact key a b m
  · obtain ⟨z, l, h1, h2, h3⟩ := key b a m
    exact ⟨z, l, h2, h1, fun a' b' g ha hb => (h3 a' b' g ha hb).trans Sym2.eq_swap⟩

theorem candidate : Candidate gr where
  obstructs := by
    refine (obstructs_iff noShort).2 fun z => ?_
    have h := ends (z 0) (z 1)
    have : ![z 0, z 1] = z := by ext i; fin_cases i <;> rfl
    rw [this] at h
    simp only [List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨e, he, h1, h2⟩ := h
    exact ⟨e.1, e.2, gr_of_con e he, reach_sound z 7 _ h1, reach_sound z 7 _ h2⟩
  irredundant := irredundant
  across := by decide +kernel
  one := by
    have : ∀ e ∈ con, ∀ f ∈ con, (ctxN e.1 = ctxN f.1 → ctxN e.2 = ctxN f.2 → e = f) ∧ (ctxN e.1 = ctxN f.2 → ctxN e.2 = ctxN f.1 → False) := by
      decide +kernel
    intro a b a' b' h h' ea eb
    rw [← ctxN_iff] at ea eb
    rcases mem_con h with m | m <;> rcases mem_con h' with m' | m'
    · cases (this _ m _ m').1 ea eb; exact ⟨rfl, rfl⟩
    · exact ((this _ m _ m').2 ea eb).elim
    · exact ((this _ m _ m').2 eb ea).elim
    · cases (this _ m _ m').1 eb ea; exact ⟨rfl, rfl⟩
  noShort := noShort
  up := by
    have : ∀ i j : Fin 7, gr.Adj (long i) (short j) → i < j := by decide +kernel
    exact this
  covered := by
    have : ∀ a ∈ slots, ∃ b ∈ slots, gr.Adj a b := by decide +kernel
    exact fun a => let ⟨b, _, h⟩ := this a (mem_slots a); ⟨b, h⟩
  square := by
    have pp : ∀ {a b}, Perp gr a b → perp a b = true := by
      rintro a b ⟨ne, h⟩
      simp only [perp, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq]
      exact ⟨ne, h.imp (ctxN_iff a b).2 fun h => h.2⟩
    have ps : ∀ {a b}, Perp gr a b → Perp gr b a := fun h => ⟨h.1.symm, h.2.imp Eq.symm fun g => g.symm⟩
    intro a b c d ac bd h1 h2 h3 h4
    have h := squares
    rw [List.all_eq_true] at h
    have h := List.all_eq_true.1 (h a (mem_slots a)) c (mem_slots c)
    simp only [Bool.or_eq_true, beq_iff_eq, List.all_eq_true, List.mem_filter, Bool.and_eq_true] at h
    rcases h with (h | h) | h
    · exact absurd h ac
    · exact .inl (may_sound h)
    · rcases h b ⟨mem_slots b, pp h1, pp h2⟩ d ⟨mem_slots d, pp (ps h4), pp (ps h3)⟩ with h | h
      · exact absurd h bd
      · exact .inr (may_sound h)

/-- No pair has a slot with a single contact. -/
theorem few : Few 0 gr := by
  have two : ∀ a ∈ slots, 2 ≤ ctxN a → ∃ b ∈ slots, ∃ c ∈ slots, b ≠ c ∧ gr.Adj a b ∧ gr.Adj a c := by decide +kernel
  intro s hs
  by_contra h
  obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < s.card)
  obtain ⟨a, ha, b, -, u⟩ := hs i hi
  have : ctxN a = ctxN (long i) := (ctxN_iff _ _).2 ha
  obtain ⟨p, -, q, -, ne, h1, h2⟩ := two a (mem_slots a) (by rw [this]; simp [ctxN])
  exact ne ((u p h1).trans (u q h2).symm)

end Example

/-- **Without the numbers the hypothesis would be false.** -/
theorem candidate_exists : ∃ G : SimpleGraph (Slot (Fin 2) (Fin 3) (Fin 7)), Candidate G ∧ Few 0 G := ⟨_, Example.candidate, Example.few⟩

/-- Under the hypothesis this candidate has no numbers. -/
theorem no_numbers {d : ℕ} (hs : SearchEmpty d) : ¬∃ q, Numbers Example.gr q := fun ⟨q, h⟩ =>
  hs _ Example.candidate (fun s hs => (Example.few s hs).trans (Nat.zero_le d)) q h

/-! ### Section 1 needs that shorter options are not in contact -/

theorem short_contact_needed : ∃ G : SimpleGraph (Slot Empty Empty (Fin 2)), Obstructs G ∧ ∀ z, ¬Ends G z := by
  refine ⟨⊤ \ SimpleGraph.fromEdgeSet {s(long 0, short 0), s(long 1, short 1)}, fun z l => ?_, fun z ⟨a, b, _, ha, _⟩ => ?_⟩
  · by_cases h0 : l 0 <;> by_cases h1 : l 1
    · exact ⟨long 0, long 1, by simp, h0, h1⟩
    · exact ⟨long 0, short 1, by simp, h0, h1⟩
    · exact ⟨short 0, long 1, by simp, h0, h1⟩
    · exact ⟨short 0, short 1, by simp, h0, h1⟩
  · have : ∀ {s}, Reach (⊤ \ SimpleGraph.fromEdgeSet {s(long 0, short 0), s(long 1, short 1)} : SimpleGraph (Slot Empty Empty (Fin 2))) z s → False := by
      intro s h
      induction h with
      | root c => exact c.elim
      | step _ _ ih => exact ih
    exact this ha

/-! ### The height bound -/

/-- **The height bound is attained**: slopes `r, a, b` of the plane, one projection from `r` to `a` and one to `b`, `a` and `b` in conflict, and
the overlap of `r` equal to `c_2 = 1/9`. -/
theorem height_sharp : ∃ r a b : EuclideanSpace ℝ (Fin 2), r ≠ 0 ∧ Projects r 1 a ∧ Projects r 1 b ∧ Conflict a b ∧ overlap r = bound (1 + 1) := by
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h6 : (√6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have p2 : 0 < √2 := by positivity
  have nz : ∀ t : ℝ, (!₂[√2 / 2, t] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun t h => by
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) h
    simp at this
  refine ⟨!₂[2 * √2, 0], !₂[√2 / 2, √6 / 2], !₂[√2 / 2, -(√6 / 2)], (fun h => ?_), Projects.snoc Projects.nil ?_ (nz _), Projects.snoc Projects.nil ?_ (nz _), ?_, ?_⟩
  · have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) h
    simp at this
  · simp only [Step, EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, Real.norm_eq_abs, sq_abs]
    simp; nlinarith
  · simp only [Step, EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, Real.norm_eq_abs, sq_abs]
    simp; nlinarith
  · simp only [Conflict, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
    simp; nlinarith
  · rw [show 1 + 1 = 2 from rfl, bound_two, overlap, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    simp [mul_pow, h2]; norm_num

/-- **No contact closes a path sum below two.** -/
theorem no_obstruction_below_two {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] {r a b : P} {m n : ℕ} (r0 : r ≠ 0) (ha : Projects r m a)
    (hb : Projects r n b) (h : m + n < 2) : ¬Conflict a b := fun hc => absurd (height_le r0 ha hb hc).1 (by omega)

end TwoFullTriples
