import FiveClasses.Independence

/-! # The colourings of 081c, sections 1 to 3

`Par8` adds to the parity data `Par` of `FiveClasses` the residues modulo 8.  `e v = true` for squared length 1 or 2 modulo 8
(parts A and C of the text), `false` for 5 or 6 (parts B and D).  The fields are verified in `Residue.lean`. -/

namespace FiveLabels

open FiveClasses

variable {V : Type}

structure Par8 (R : V → V → Prop) (l : V → G) (c2 c3 : G) extends Par R l c2 c3 where
  e : V → Bool
  uv8 : ∀ v w, R v w → t v = 1 → t w = 2 → e v = e w
  same8 : ∀ v w, l v = l w → e v = e w
  one8 : ∀ v, l v = 1 → e v = true
  two8 : ∀ v, l v = c2 → e v = true
  uuu8 : ∀ u v w, R u v → R u w → R v w → t u = 1 → t v = 1 → t w = 1 → e w = (e u == e v)
  wvv8 : ∀ u v w, R u v → R u w → R v w → t u = 3 → t v = 2 → t w = 2 → e v = !e w
  /-- a D ray is not at a right angle to a ray if the product of the labels is a product of two W labels -/
  dw : ∀ v w a b, R v w → t v = 2 → e v = false → t a = 3 → t b = 3 → l v * l w = l a * l b → False

namespace Par8
variable {R : V → V → Prop} {l : V → G} {c2 c3 : G} (P : Par8 R l c2 c3)

def A (v : V) : Prop := P.t v = 1 ∧ P.e v = true
def B (v : V) : Prop := P.t v = 1 ∧ P.e v = false
def C (v : V) : Prop := P.t v = 2 ∧ P.e v = true
def D (v : V) : Prop := P.t v = 2 ∧ P.e v = false
def W (v : V) : Prop := P.t v = 3
include P

theorem parts (v : V) : P.A v ∨ P.B v ∨ P.C v ∨ P.D v ∨ P.W v := by
  unfold A B C D W; have := P.range v; cases P.e v <;> simp <;> omega

/-- Write the parts out. -/
macro "parts" : tactic => `(tactic| simp only [Par8.A, Par8.B, Par8.C, Par8.D, Par8.W] at *)

/-- All rules for a right angle. -/
theorem rule {v w : V} (h : R v w) :
    (P.t v = 1 → P.t w = 1 → P.i v ≠ P.i w) ∧
    (P.t v = 1 → P.t w = 2 → P.i v = P.i w ∧ P.e v = P.e w) ∧
    (P.t v = 2 → P.t w = 1 → P.i v = P.i w ∧ P.e v = P.e w) ∧
    (P.t v = 2 → P.t w = 2 → P.i v = P.i w ∧ P.s v = !P.s w) ∧
    (P.t v = 3 → P.t w = 2) ∧ (P.t w = 3 → P.t v = 2) := by
  have h' := P.symm _ _ h
  exact ⟨P.uu _ _ h, fun a b => ⟨P.uv _ _ h a b, P.uv8 _ _ h a b⟩, fun a b => ⟨(P.uv _ _ h' b a).symm, (P.uv8 _ _ h' b a).symm⟩,
    P.vv _ _ h, P.w _ _ h, P.w _ _ h'⟩

omit P in
theorem third : ∀ i a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → a = i ∨ b = i ∨ c = i := by decide

/-- A base meets every index in its rays with one odd coordinate. -/
theorem idx (i : Fin 3) {u v w : V} (uv : R u v) (uw : R u w) (vw : R v w) (h1 : P.t u = 1) (h2 : P.t v = 1) (h3 : P.t w = 1) :
    P.i u = i ∨ P.i v = i ∨ P.i w = i :=
  third i _ _ _ (P.uu _ _ uv h1 h2) (P.uu _ _ uw h1 h3) (P.uu _ _ vw h2 h3)

omit P in
theorem par3 {x y z : ℕ} {i j k : Fin 3} {r s t p q o : Bool} (hx : x = 1 ∨ x = 2 ∨ x = 3) (hy : y = 1 ∨ y = 2 ∨ y = 3)
    (hz : z = 1 ∨ z = 2 ∨ z = 3) (h : ¬(x = 1 ∧ y = 1 ∧ z = 1))
    (r1 : (x = 1 → y = 1 → i ≠ j) ∧ (x = 1 → y = 2 → i = j ∧ p = q) ∧ (x = 2 → y = 1 → i = j ∧ p = q) ∧
      (x = 2 → y = 2 → i = j ∧ r = !s) ∧ (x = 3 → y = 2) ∧ (y = 3 → x = 2))
    (r2 : (x = 1 → z = 1 → i ≠ k) ∧ (x = 1 → z = 2 → i = k ∧ p = o) ∧ (x = 2 → z = 1 → i = k ∧ p = o) ∧
      (x = 2 → z = 2 → i = k ∧ r = !t) ∧ (x = 3 → z = 2) ∧ (z = 3 → x = 2))
    (r3 : (y = 1 → z = 1 → j ≠ k) ∧ (y = 1 → z = 2 → j = k ∧ q = o) ∧ (y = 2 → z = 1 → j = k ∧ q = o) ∧
      (y = 2 → z = 2 → j = k ∧ s = !t) ∧ (y = 3 → z = 2) ∧ (z = 3 → y = 2)) :
    (y = 2 ∧ z = 2 ∧ (x = 1 ∨ x = 3)) ∨ (x = 2 ∧ z = 2 ∧ (y = 1 ∨ y = 3)) ∨ (x = 2 ∧ y = 2 ∧ (z = 1 ∨ z = 3)) := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;> simp at * <;>
    first | grind | (cases r <;> cases s <;> cases t <;> simp_all)

/-- **The five types of bases**, before any bound on the number of labels. -/
theorem types8 {a b c : V} (ab : R a b) (ac : R a c) (bc : R b c) :
    ∃ u v w, ({u, v, w} : Multiset V) = {a, b, c} ∧ R u v ∧ R u w ∧ R v w ∧
      ((P.A u ∧ P.A v ∧ P.A w) ∨ (P.A u ∧ P.B v ∧ P.B w) ∨ (P.A u ∧ P.C v ∧ P.C w) ∨ (P.B u ∧ P.D v ∧ P.D w) ∨
        (P.W u ∧ P.C v ∧ P.D w)) := by
  have ba := P.symm _ _ ab
  have ca := P.symm _ _ ac
  have cb := P.symm _ _ bc
  have p1 : ({b, a, c} : Multiset V) = {a, b, c} := Multiset.cons_swap _ _ _
  have p2 : ({a, c, b} : Multiset V) = {a, b, c} := congrArg (Multiset.cons a) (Multiset.cons_swap c b 0)
  have p3 : ({c, a, b} : Multiset V) = {a, b, c} := by rw [← p2]; exact Multiset.cons_swap _ _ _
  have p4 : ({b, c, a} : Multiset V) = {a, b, c} := by rw [← p1]; exact congrArg (Multiset.cons b) (Multiset.cons_swap c a 0)
  have p5 : ({c, b, a} : Multiset V) = {a, b, c} := by rw [← p4]; exact Multiset.cons_swap _ _ _
  have go : ∀ a b c, R a b → R a c → R b c → P.t b = 2 → P.t c = 2 → (P.t a = 1 ∨ P.t a = 3) →
      (P.A a ∧ P.C b ∧ P.C c) ∨ (P.B a ∧ P.D b ∧ P.D c) ∨ (P.W a ∧ P.C b ∧ P.D c) ∨ (P.W a ∧ P.C c ∧ P.D b) := by
    intro a b c ab ac bc tb tc ta
    unfold A B C D W
    rcases ta with ta | ta
    · have := P.uv8 _ _ ab ta tb; have := P.uv8 _ _ ac ta tc
      grind
    · have := P.wvv8 _ _ _ ab ac bc ta tb tc
      grind
  have r1 := P.rule ab; have r2 := P.rule ac; have r3 := P.rule bc
  have fin : ∀ a' b' c', ({a', b', c'} : Multiset V) = {a, b, c} → ({a', c', b'} : Multiset V) = {a, b, c} →
      R a' b' → R a' c' → R b' c' → P.t b' = 2 → P.t c' = 2 → (P.t a' = 1 ∨ P.t a' = 3) → ∃ u v w,
      ({u, v, w} : Multiset V) = {a, b, c} ∧ R u v ∧ R u w ∧ R v w ∧
      ((P.A u ∧ P.A v ∧ P.A w) ∨ (P.A u ∧ P.B v ∧ P.B w) ∨ (P.A u ∧ P.C v ∧ P.C w) ∨ (P.B u ∧ P.D v ∧ P.D w) ∨
        (P.W u ∧ P.C v ∧ P.D w)) := by
    intro a' b' c' h h' x y z q1 q2 q3
    rcases go a' b' c' x y z q1 q2 q3 with k | k | k | k
    · exact ⟨_, _, _, h, x, y, z, Or.inr (Or.inr (Or.inl k))⟩
    · exact ⟨_, _, _, h, x, y, z, Or.inr (Or.inr (Or.inr (Or.inl k)))⟩
    · exact ⟨_, _, _, h, x, y, z, Or.inr (Or.inr (Or.inr (Or.inr k)))⟩
    · exact ⟨_, _, _, h', y, x, P.symm _ _ z, Or.inr (Or.inr (Or.inr (Or.inr k)))⟩
  by_cases h : P.t a = 1 ∧ P.t b = 1 ∧ P.t c = 1
  · obtain ⟨ta, tb, tc⟩ := h
    have k := P.uuu8 _ _ _ ab ac bc ta tb tc
    cases ea : P.e a <;> cases eb : P.e b <;> rw [ea, eb] at k
    · exact ⟨c, a, b, p3, ca, cb, ab, Or.inr (Or.inl ⟨⟨tc, k⟩, ⟨ta, ea⟩, tb, eb⟩)⟩
    · exact ⟨b, a, c, p1, ba, bc, ac, Or.inr (Or.inl ⟨⟨tb, eb⟩, ⟨ta, ea⟩, tc, k⟩)⟩
    · exact ⟨a, b, c, rfl, ab, ac, bc, Or.inr (Or.inl ⟨⟨ta, ea⟩, ⟨tb, eb⟩, tc, k⟩)⟩
    · exact ⟨a, b, c, rfl, ab, ac, bc, Or.inl ⟨⟨ta, ea⟩, ⟨tb, eb⟩, tc, k⟩⟩
  · have ra := P.range a; have rb := P.range b; have rc := P.range c
    have := par3 ra rb rc h r1 r2 r3
    rcases this with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact fin a b c rfl p2 ab ac bc h1 h2 h3
    · exact fin b a c p1 p4 ba bc ac h1 h2 h3
    · exact fin c a b p3 p5 ca cb ab h1 h2 h3

/-- To show that a set `c` without a right angle cannot exist, it is enough to meet the five types. -/
theorem meet8 (hn : NoCol R) (c : Set V) (hc : ∀ v ∈ c, ∀ w ∈ c, ¬R v w)
    (h1 : ∀ u v w, R u v → R u w → R v w → P.A u → P.A v → P.A w → u ∈ c ∨ v ∈ c ∨ w ∈ c)
    (h2 : ∀ u v w, R u v → R u w → R v w → P.A u → P.B v → P.B w → u ∈ c ∨ v ∈ c ∨ w ∈ c)
    (h3 : ∀ u v w, R u v → R u w → R v w → P.A u → P.C v → P.C w → u ∈ c ∨ v ∈ c ∨ w ∈ c)
    (h4 : ∀ u v w, R u v → R u w → R v w → P.B u → P.D v → P.D w → u ∈ c ∨ v ∈ c ∨ w ∈ c)
    (h5 : ∀ u v w, R u v → R u w → R v w → P.W u → P.C v → P.D w → u ∈ c ∨ v ∈ c ∨ w ∈ c) : False := by
  obtain ⟨a, b, d, ab, ad, bd, ha, hb, hd⟩ := hn c hc
  obtain ⟨u, v, w, hs, uv, uw, vw, ht⟩ := P.types8 ab ad bd
  have no : ∀ x ∈ ({u, v, w} : Multiset V), x ∉ c := by
    intro x hx
    rw [hs] at hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have := no u (by simp); have := no v (by simp); have := no w (by simp)
  rcases ht with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩
  · have := h1 u v w uv uw vw x y z; tauto
  · have := h2 u v w uv uw vw x y z; tauto
  · have := h3 u v w uv uw vw x y z; tauto
  · have := h4 u v w uv uw vw x y z; tauto
  · have := h5 u v w uv uw vw x y z; tauto

/-- The base of a W ray is of type WCD. -/
theorem baseW (T : Tight R) {u : V} (hu : P.W u) : ∃ v w, R u v ∧ R u w ∧ R v w ∧ P.C v ∧ P.D w := by
  obtain ⟨v, w, uv, uw, vw⟩ := T.base u
  have tv := P.w _ _ uv hu; have tw := P.w _ _ uw hu
  have := P.wvv8 _ _ _ uv uw vw hu tv tw
  cases h : P.e w <;> rw [h] at this
  · exact ⟨v, w, uv, uw, vw, ⟨tv, this⟩, tw, h⟩
  · exact ⟨w, v, uw, uv, P.symm _ _ vw, ⟨tw, h⟩, tv, this⟩

/-- The base of a D ray is of type WCD or BDD. -/
theorem baseD (T : Tight R) {w : V} (hw : P.D w) : (∃ u v, R u v ∧ R u w ∧ R v w ∧ P.W u ∧ P.C v) ∨
    (∃ u v, R u v ∧ R u w ∧ R v w ∧ P.B u ∧ P.D v) := by
  obtain ⟨a, b, wa, wb, ab⟩ := T.base w
  obtain ⟨u, v, z, hs, uv, uz, vz, ht⟩ := P.types8 wa wb ab
  have m : w ∈ ({u, v, z} : Multiset V) := by rw [hs]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at m
  have s1 := P.symm _ _ uv; have s2 := P.symm _ _ uz; have s3 := P.symm _ _ vz
  parts
  rcases m with rfl | rfl | rfl
  · grind
  · rcases ht with h | h | h | h | h
    · grind
    · grind
    · grind
    · exact Or.inr ⟨u, z, uz, uv, s3, h.1, h.2.2⟩
    · grind
  · rcases ht with h | h | h | h | h
    · grind
    · grind
    · grind
    · exact Or.inr ⟨u, v, uv, uz, vz, h.1, h.2.1⟩
    · exact Or.inl ⟨u, v, uv, uz, vz, h.1, h.2.1⟩

/-! ### Section 1 -/

/-- **For each index a WCD base of that index.** -/
theorem exWCD (hn : NoCol R) (i : Fin 3) : ∃ u v w, R u v ∧ R u w ∧ R v w ∧ P.W u ∧ P.C v ∧ P.D w ∧ P.i v = i ∧ P.i w = i := by
  by_contra h
  push Not at h
  refine P.meet8 hn {v | (P.t v = 1 ∧ P.i v = i) ∨ (P.t v = 2 ∧ P.i v ≠ i ∧ P.s v = true)} ?_ ?_ ?_ ?_ ?_ ?_
  · rintro v hv w hw vw
    have := P.rule vw
    simp only [Set.mem_ofPred_eq] at hv hw
    grind
  all_goals
    intro u v w uv uw vw hu hv hw
    have a := P.rule uv; have b := P.rule uw; have d := P.rule vw
    have k := h u v w uv uw vw
    have m := P.idx i uv uw vw
    simp only [Set.mem_ofPred_eq]
    parts
    grind

/-- **At least two indices occur at bases with one U ray and two V rays.** -/
theorem exUVV_ne (hn : NoCol R) (i : Fin 3) : ∃ u v w, R u v ∧ R u w ∧ R v w ∧ P.t u = 1 ∧ P.t v = 2 ∧ P.t w = 2 ∧ P.i u ≠ i := by
  by_contra h
  push Not at h
  refine P.meet8 hn {v | P.t v = 3 ∨ (P.t v = 1 ∧ P.i v = i)} ?_ ?_ ?_ ?_ ?_ ?_
  · rintro v hv w hw vw
    have := P.rule vw
    simp only [Set.mem_ofPred_eq] at hv hw
    grind
  all_goals
    intro u v w uv uw vw hu hv hw
    have k := h u v w uv uw vw
    have m := P.idx i uv uw vw
    simp only [Set.mem_ofPred_eq]
    parts
    grind

/-- **If D is independent, there is a right angle between B and D at every index.** -/
theorem edgeBD (hn : NoCol R) (hD : ∀ v w, R v w → P.D v → P.D w → False) (i : Fin 3) :
    ∃ v w, R v w ∧ P.B v ∧ P.D w ∧ P.i v = i ∧ P.i w = i := by
  by_contra h
  push Not at h
  refine P.meet8 hn {v | (P.t v = 1 ∧ P.i v = i) ∨ (P.D v ∧ P.i v = i) ∨ (P.t v = 2 ∧ P.i v ≠ i ∧ P.s v = true)} ?_ ?_ ?_ ?_ ?_ ?_
  · rintro v hv w hw vw
    have a := P.rule vw
    have b := h v w vw; have c := h w v (P.symm _ _ vw)
    have d := hD v w vw
    simp only [Set.mem_ofPred_eq] at hv hw
    parts
    grind
  all_goals
    intro u v w uv uw vw hu hv hw
    have a := P.rule uv; have b := P.rule uw; have d := P.rule vw
    have m := P.idx i uv uw vw
    have n := hD v w vw
    simp only [Set.mem_ofPred_eq]
    parts
    grind

/-- One label in D: D is independent. -/
theorem D_indep (T : Tight R) (h : ∀ v w, P.D v → P.D w → l v = l w) : ∀ v w, R v w → P.D v → P.D w → False := by
  intro v w vw hv hw
  obtain ⟨u, -, -, -, -, -, hu, -⟩ := P.exWCD T.nocol 0
  exact P.dw v w u u vw hv.1 hv.2 hu hu (by rw [h v w hv hw, self_mul, self_mul])

end Par8
end FiveLabels
