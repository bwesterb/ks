import OneSide.Link
import OneSide.Fifteen

/-! # The deduction: from the boards to at least 23 rays (math-model 051b, sections 1 and 3)

`Sigma S`: the horizontal 1s `S` are possible and extend over the forcing component `A`.  Then they never extend over the
rest `R`.  The boards say that some set of each family does; so no family lies in `Sigma`. -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut FifteenActive SeventeenActive

namespace OneSide

/-! ### The configurations -/

/-- Three horizontal rays. -/
def c3 : Cfg := ⟨3, [(1, 2)], [[1], [2, 3]], false⟩
/-- Four, two pairs. -/
def c4t : Cfg := ⟨4, [(1, 2), (3, 4)], [[1, 3], [2, 4]], false⟩
/-- Four, one pair. -/
def c4a : Cfg := ⟨4, [(1, 2)], [[1], [2]], false⟩
/-- Four, one pair. -/
def c4c : Cfg := ⟨4, [(1, 2)], [[1], [2, 3, 4]], false⟩
/-- Four, one pair: here the geometry is used. -/
def c4d : Cfg := ⟨4, [(1, 2)], [[1, 3], [2, 4]], true⟩
/-- Four, one pair: here the geometry is used. -/
def c4e : Cfg := ⟨4, [(1, 2)], [[1, 3], [1, 4], [2, 3, 4]], true⟩
/-- Five. -/
def c5 : Cfg := ⟨5, [(1, 2)], [[1], [2, 3], [2, 4], [2, 5], [1, 3]], false⟩
/-- Six (or fewer), one pair. -/
def c6z : Cfg := ⟨6, [(1, 2)], [[1], [2, 3]], false⟩
/-- Six, one pair outside the four completions. -/
def c6o : Cfg := ⟨6, [(1, 2)], [[1, 3], [1, 4], [2, 3]], false⟩
/-- Six, two pairs. -/
def c6t : Cfg := ⟨6, [(1, 2), (3, 4)], [[1, 4], [2, 3], [2, 4, 5], [2, 4, 6]], false⟩

/-- **The finite checks of section 4**: ten statements about graphs with at most nine or ten points and labels. -/
structure SmallSides : Prop where
  h3 : Boards c3 10
  h4t : Boards c4t 9
  h4a : Boards c4a 9
  h4c : Boards c4c 9
  h4d : Boards c4d 9
  h4e : Boards c4e 9
  h5 : Boards c5 10
  h6z : Boards c6z 9
  h6o : Boards c6o 9
  h6t : Boards c6t 9

variable {V : Type} {x : V → E} {v : V}

/-! ### Numbered horizontal rays -/

/-- The rays with the labels of the list `L`. -/
def im (f : ℕ → V) (L : List ℕ) : Set V := {h | ∃ i ∈ L, h = f i}

/-- `f 1, ..., f k` are the horizontal rays, with the right angles of `c`. -/
structure Listing (x : V → E) (v : V) (c : Cfg) (f : ℕ → V) : Prop where
  hor : ∀ i, 1 ≤ i → i ≤ c.k → Orth x v (f i)
  all : ∀ h, Orth x v h → ∃ i, 1 ≤ i ∧ i ≤ c.k ∧ h = f i
  inj : ∀ i j, 1 ≤ i → i < j → j ≤ c.k → f i ≠ f j
  mate : ∀ i j, 1 ≤ i → i < j → j ≤ c.k → (Orth x (f i) (f j) ↔ (i, j) ∈ c.mates)

/-- What the lists of a configuration satisfy (checked by `decide`). -/
def Cfg.Ok (c : Cfg) : Prop := (∀ p ∈ c.mates, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ c.k) ∧
  (∀ L ∈ c.fam, ∀ i ∈ L, 1 ≤ i ∧ i ≤ c.k) ∧ (c.geo = true → (1, 2) ∈ c.mates)

theorem Listing.extends [Finite V] (hx : IsRays x) {c : Cfg} {f : ℕ → V} (hf : Listing x v c f) (hk : c.Ok) {N : ℕ}
    (hc : Boards c N) {B : Set V} (hB : B ⊆ active x v) (hN : B.ncard ≤ N) : ∃ L ∈ c.fam, Extends x v B (im f L) := by
  classical
  obtain ⟨k1, k2, k3⟩ := hk
  have inj : ∀ {i j}, 1 ≤ i → i ≤ c.k → 1 ≤ j → j ≤ c.k → f i = f j → i = j := by
    intro i j i1 ik j1 jk e
    rcases lt_trichotomy i j with h | h | h
    exacts [absurd e (hf.inj i j i1 h jk), h, absurd e.symm (hf.inj j i j1 h ik)]
  let η : V → ℕ := fun h => if e : ∃ i, 1 ≤ i ∧ i ≤ c.k ∧ h = f i then e.choose else 0
  have ef : ∀ {i}, 1 ≤ i → i ≤ c.k → η (f i) = i := by
    intro i i1 ik
    have e : ∃ j, 1 ≤ j ∧ j ≤ c.k ∧ f i = f j := ⟨i, i1, ik, rfl⟩
    simp only [η, dite_eq_left e]
    exact (inj i1 ik e.choose_spec.1 e.choose_spec.2.1 e.choose_spec.2.2).symm
  have num : Numbering x v c η := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h vh; obtain ⟨i, i1, ik, rfl⟩ := hf.all h vh; rw [ef i1 ik]; omega
    · intro h vh; obtain ⟨i, i1, ik, rfl⟩ := hf.all h vh; rw [ef i1 ik]; exact ik
    · intro h k vh vk e
      obtain ⟨i, i1, ik, rfl⟩ := hf.all h vh
      obtain ⟨j, j1, jk, rfl⟩ := hf.all k vk
      rw [ef i1 ik, ef j1 jk] at e; rw [e]
    · intro h k vh vk
      obtain ⟨i, i1, ik, rfl⟩ := hf.all h vh
      obtain ⟨j, j1, jk, rfl⟩ := hf.all k vk
      rw [ef i1 ik, ef j1 jk]
      rcases lt_trichotomy i j with h | h | h
      · rw [hf.mate i j i1 h jk]
        exact ⟨Or.inl, fun e => e.resolve_right fun e => by have := (k1 _ e).2.1; simp only at this; omega⟩
      · subst h
        exact ⟨fun e => absurd e (orth_irr hx _), fun e => by
          rcases e with e | e <;> · have := (k1 _ e).2.1; simp only at this; omega⟩
      · rw [show Orth x (f i) (f j) ↔ Orth x (f j) (f i) from ⟨orth_symm, orth_symm⟩, hf.mate j i j1 h ik]
        exact ⟨Or.inr, fun e => e.resolve_left fun e => by have := (k1 _ e).2.1; simp only at this; omega⟩
    · rintro i j (e | e) <;> · have := k1 _ e; simp only at this; omega
  obtain ⟨L, hL, h⟩ := extends_of_boards hx hc num (fun hg => Or.inl (k3 hg)) hB hN
  refine ⟨L, hL, ?_⟩
  have : ones x v η L = im f L := by
    ext h
    constructor
    · rintro ⟨vh, hh⟩
      obtain ⟨i, i1, ik, rfl⟩ := hf.all h vh
      exact ⟨i, by rwa [ef i1 ik] at hh, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨i1, ik⟩ := k2 L hL i hi
      exact ⟨hf.hor i i1 ik, by rwa [ef i1 ik]⟩
  rwa [this] at h

/-- Six rays with the labels 1 to 6. -/
def six (a b c d e g : V) : ℕ → V
  | 1 => a | 2 => b | 3 => c | 4 => d | 5 => e | _ => g

/-! ### The two sides -/

/-- `S` is possible on the side `A`. -/
def Sigma (x : V → E) (v : V) (A S : Set V) : Prop := Choice x v S ∧ Extends x v A S

/-- **What is known in a counterexample.** -/
structure Counter (x : V → E) (v : V) (A R : Set V) : Prop where
  rays : IsRays x
  subA : A ⊆ active x v
  subR : R ⊆ active x v
  zero : AllZero x (side x v A) v
  no : ∀ S, Sigma x v A S → ¬Extends x v R S
  off : ∀ h, Orth x v h → ∃ S, Sigma x v A S ∧ h ∉ S
  edge : ∃ a b, Orth x v a ∧ Orth x v b ∧ Orth x a b

section
variable {A R : Set V}

/-- No family of a configuration lies in `Sigma`. -/
theorem Counter.family [Finite V] (H : Counter x v A R) {c : Cfg} {f : ℕ → V} (hf : Listing x v c f) (hk : c.Ok)
    {N : ℕ} (hc : Boards c N) (hN : R.ncard ≤ N) (h : ∀ L ∈ c.fam, Sigma x v A (im f L)) : False := by
  obtain ⟨L, hL, he⟩ := hf.extends H.rays hk hc H.subR hN
  exact H.no _ (h L hL) he

/-- A horizontal ray has one mate. -/
theorem mate_unique (hx : IsRays x) {a b c : V} (va : Orth x v a) (vb : Orth x v b) (vc : Orth x v c)
    (ab : Orth x a b) (ac : Orth x a c) : b = c :=
  third_unique hx va (orth_symm vb) (orth_symm ab) (orth_symm vc) (orth_symm ac)

/-- One of `v`, `b` is 1 on the side `R`: then that side has at least 19 rays. -/
theorem Counter.two_zero [Fintype V] (H : Counter x v A R) (h20 : ThreeLoose.ZeroNeeds 20) {b : V} (vb : Orth x v b)
    (h : ∀ S, Choice x v S → b ∉ S → Extends x v A S) : 19 ≤ (side x v R).ncard := by
  have : No00 x (side x v R) v b := by
    intro c hc
    by_contra hn
    push Not at hn
    obtain ⟨h1, h2⟩ := of_colouring H.rays hc hn.1
    exact H.no _ ⟨h1, h _ h1 fun k => hn.2 k.1⟩ h2
  exact this.card H.rays (zeroZeroNeeds_of (N := 19) h20) (Or.inl rfl) (Or.inr (Or.inl vb)) (H.rays.ne_of_orth vb)

/-! ### Two, three and four horizontal rays -/

/-- A choice meets the pair `a`-`b` in exactly one ray. -/
theorem Choice.one_of {S : Set V} (h : Choice x v S) {a b : V} (va : Orth x v a) (vb : Orth x v b) (ab : Orth x a b) :
    (a ∈ S ∧ b ∉ S) ∨ (a ∉ S ∧ b ∈ S) := by
  by_cases ha : a ∈ S
  · exact Or.inl ⟨ha, fun hb => h.indep a ha b hb ab⟩
  · exact Or.inr ⟨ha, (h.meets a b va vb ab).resolve_left ha⟩

theorem Counter.two [Fintype V] (H : Counter x v A R) (h20 : ThreeLoose.ZeroNeeds 20) {a b : V} (va : Orth x v a)
    (vb : Orth x v b) (ab : Orth x a b) (all : ∀ h, Orth x v h → h = a ∨ h = b) : 19 ≤ (side x v R).ncard := by
  refine H.two_zero h20 vb fun S hS hb => ?_
  obtain ⟨T, hT, bT⟩ := H.off b vb
  have : S = T := by
    have : ∀ {S}, Choice x v S → b ∉ S → S = {a} := by
      intro S hS hb
      ext h
      constructor
      · intro hh
        rcases all h (hS.sub hh) with rfl | rfl
        exacts [rfl, absurd hh hb]
      · rintro rfl
        exact (hS.meets h b va vb ab).resolve_right hb
    rw [this hS hb, this hT.1 bT]
  exact this ▸ hT.2

theorem Counter.three [Fintype V] (H : Counter x v A R) (hs : SmallSides) (h20 : ThreeLoose.ZeroNeeds 20) {a a' b : V}
    (va : Orth x v a) (va' : Orth x v a') (vb : Orth x v b) (aa : Orth x a a') (ab : a ≠ b) (ab' : a' ≠ b)
    (all : ∀ h, Orth x v h → h = a ∨ h = a' ∨ h = b) (hN : R.ncard ≤ 10) : 19 ≤ (side x v R).ncard := by
  have hx := H.rays
  -- `{a}` and `{a', b}` are not both possible
  have key : ∀ {a a'}, Orth x v a → Orth x v a' → Orth x a a' → a ≠ b → a' ≠ b →
      (∀ h, Orth x v h → h = a ∨ h = a' ∨ h = b) → Sigma x v A {a} → Sigma x v A {a', b} → False := by
    intro a a' va va' aa ab ab' all h1 h2
    have nab : ¬Orth x a b := fun h => ab' (mate_unique hx va va' vb aa h)
    have nab' : ¬Orth x a' b := fun h => ab (mate_unique hx va' va vb (orth_symm aa) h)
    refine H.family (c := c3) (f := six a a' b b b b) ⟨?_, ?_, ?_, ?_⟩ (by unfold Cfg.Ok; decide) hs.h3 hN ?_
    · intro i i1 i2; simp only [c3] at i2; interval_cases i <;> assumption
    · intro h vh
      rcases all h vh with rfl | rfl | rfl
      exacts [⟨1, by simp, by simp [c3], rfl⟩, ⟨2, by simp, by simp [c3], rfl⟩, ⟨3, by simp, by simp [c3], rfl⟩]
    · intro i j i1 ij j2
      simp only [c3] at j2
      interval_cases j <;> interval_cases i
      exacts [hx.ne_of_orth aa, ab, ab']
    · intro i j i1 ij j2
      simp only [c3] at j2 ⊢
      interval_cases j <;> interval_cases i <;> simp [six, aa, nab, nab']
    · intro L hL
      simp only [c3, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · convert h1 using 1; ext h; simp [im, six]
      · convert h2 using 1; ext h; simp [im, six]
  -- what a choice is
  have form : ∀ {S}, Choice x v S → (a ∈ S ∧ a' ∉ S ∨ a ∉ S ∧ a' ∈ S) := fun h => h.one_of va va' aa
  have eqs : ∀ {S}, Choice x v S → ∀ (p q r : Prop), (a ∈ S ↔ p) → (a' ∈ S ↔ q) → (b ∈ S ↔ r) →
      S = {h | h = a ∧ p ∨ h = a' ∧ q ∨ h = b ∧ r} := by
    intro S hS p q r hp hq hr
    ext h
    constructor
    · intro hh
      rcases all h (hS.sub hh) with rfl | rfl | rfl
      exacts [Or.inl ⟨rfl, hp.1 hh⟩, Or.inr (Or.inl ⟨rfl, hq.1 hh⟩), Or.inr (Or.inr ⟨rfl, hr.1 hh⟩)]
    · rintro (⟨rfl, k⟩ | ⟨rfl, k⟩ | ⟨rfl, k⟩)
      exacts [hp.2 k, hq.2 k, hr.2 k]
  obtain ⟨S1, s1, b1⟩ := H.off b vb
  obtain ⟨S2, s2, a2⟩ := H.off a va
  obtain ⟨S3, s3, a3⟩ := H.off a' va'
  have all' : ∀ h, Orth x v h → h = a' ∨ h = a ∨ h = b := fun h vh => by
    rcases all h vh with h | h | h
    exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]
  have e2 := (form s2.1).resolve_left fun k => a2 k.1
  have e3 := (form s3.1).resolve_right fun k => a3 k.2
  -- each of `{a}`, `{a'}` is possible, or we are done
  have m1 : ∀ {S}, Sigma x v A S → a ∈ S → a' ∉ S → b ∉ S → Sigma x v A {a} := by
    intro S h k1 k2 k3
    rwa [eqs h.1 True False False (by simp [k1]) (by simp [k2]) (by simp [k3]), show {h | h = a ∧ True ∨ h = a' ∧ False ∨
      h = b ∧ False} = ({a} : Set V) by ext; simp] at h
  have m2 : ∀ {S}, Sigma x v A S → a ∉ S → a' ∈ S → b ∉ S → Sigma x v A {a'} := by
    intro S h k1 k2 k3
    rwa [eqs h.1 False True False (by simp [k1]) (by simp [k2]) (by simp [k3]), show {h | h = a ∧ False ∨ h = a' ∧ True ∨
      h = b ∧ False} = ({a'} : Set V) by ext; simp] at h
  have m3 : ∀ {S}, Sigma x v A S → a ∈ S → a' ∉ S → b ∈ S → Sigma x v A {a, b} := by
    intro S h k1 k2 k3
    rwa [eqs h.1 True False True (by simp [k1]) (by simp [k2]) (by simp [k3]), show {h | h = a ∧ True ∨ h = a' ∧ False ∨
      h = b ∧ True} = ({a, b} : Set V) by ext; simp] at h
  have m4 : ∀ {S}, Sigma x v A S → a ∉ S → a' ∈ S → b ∈ S → Sigma x v A {a', b} := by
    intro S h k1 k2 k3
    rwa [eqs h.1 False True True (by simp [k1]) (by simp [k2]) (by simp [k3]), show {h | h = a ∧ False ∨ h = a' ∧ True ∨
      h = b ∧ True} = ({a', b} : Set V) by ext; simp] at h
  have both : Sigma x v A {a} ∧ Sigma x v A {a'} := by
    rcases form s1.1 with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · refine ⟨m1 s1 k1 k2 b1, ?_⟩
      by_cases k : b ∈ S2
      · exact (key va va' aa ab ab' all (m1 s1 k1 k2 b1) (m4 s2 e2.1 e2.2 k)).elim
      · exact m2 s2 e2.1 e2.2 k
    · refine ⟨?_, m2 s1 k1 k2 b1⟩
      by_cases k : b ∈ S3
      · exact (key va' va (orth_symm aa) ab' ab all' (m2 s1 k1 k2 b1) (m3 s3 e3.1 e3.2 k)).elim
      · exact m1 s3 e3.1 e3.2 k
  refine H.two_zero h20 vb fun S hS hb => ?_
  rcases form hS with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · have := both.1.2
    rwa [eqs hS True False False (by simp [k1]) (by simp [k2]) (by simp [hb]), show {h | h = a ∧ True ∨ h = a' ∧ False ∨
      h = b ∧ False} = ({a} : Set V) by ext; simp]
  · have := both.2.2
    rwa [eqs hS False True False (by simp [k1]) (by simp [k2]) (by simp [hb]), show {h | h = a ∧ False ∨ h = a' ∧ True ∨
      h = b ∧ False} = ({a'} : Set V) by ext; simp]

/-- One pair and two single rays: what the boards exclude. -/
theorem Counter.four_one [Finite V] (H : Counter x v A R) (hs : SmallSides) {a a' b c : V}
    (va : Orth x v a) (va' : Orth x v a') (vb : Orth x v b) (vc : Orth x v c) (aa : Orth x a a') (ab : a ≠ b)
    (ab' : a' ≠ b) (ac : a ≠ c) (ac' : a' ≠ c) (bc : b ≠ c) (nbc : ¬Orth x b c)
    (all : ∀ h, Orth x v h → h = a ∨ h = a' ∨ h = b ∨ h = c) (hN : R.ncard ≤ 9) :
    ¬(Sigma x v A {a} ∧ Sigma x v A {a'}) ∧ ¬(Sigma x v A {a} ∧ Sigma x v A {a', b}) ∧
      ¬(Sigma x v A {a} ∧ Sigma x v A {a', b, c}) ∧ ¬(Sigma x v A {a, b} ∧ Sigma x v A {a', c}) ∧
      ¬(Sigma x v A {a, b} ∧ Sigma x v A {a, c} ∧ Sigma x v A {a', b, c}) := by
  have hx := H.rays
  have nab : ¬Orth x a b := fun h => ab' (mate_unique hx va va' vb aa h)
  have nab' : ¬Orth x a' b := fun h => ab (mate_unique hx va' va vb (orth_symm aa) h)
  have nac : ¬Orth x a c := fun h => ac' (mate_unique hx va va' vc aa h)
  have nac' : ¬Orth x a' c := fun h => ac (mate_unique hx va' va vc (orth_symm aa) h)
  have L : ∀ d : Cfg, d.k = 4 → d.mates = [(1, 2)] → Listing x v d (six a a' b c c c) := by
    intro d h4 hm
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i i1 i2; rw [h4] at i2; interval_cases i <;> assumption
    · intro h vh
      rcases all h vh with rfl | rfl | rfl | rfl
      exacts [⟨1, by simp, by omega, rfl⟩, ⟨2, by simp, by omega, rfl⟩, ⟨3, by simp, by omega, rfl⟩,
        ⟨4, by simp, by omega, rfl⟩]
    · intro i j i1 ij j2
      rw [h4] at j2
      interval_cases j <;> interval_cases i
      exacts [hx.ne_of_orth aa, ab, ab', ac, ac', bc]
    · intro i j i1 ij j2
      rw [h4] at j2; rw [hm]
      interval_cases j <;> interval_cases i <;> simp [six, aa, nab, nab', nac, nac', nbc]
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩
  · refine H.family (L c4a rfl rfl) (by unfold Cfg.Ok; decide) hs.h4a hN fun L hL => ?_
    simp only [c4a, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · convert h1 using 1; ext h; simp [im, six]
    · convert h2 using 1; ext h; simp [im, six]
  · have hc : Boards ⟨4, [(1, 2)], [[1], [2, 3]], false⟩ 9 := fun W _ G l hn hb =>
      hs.h6z W G l hn ⟨hb.sq, fun a => (hb.le a).trans (by simp [c6z]), hb.same, hb.mate, fun h => by simp [c6z] at h⟩
    refine H.family (L _ rfl rfl) (by unfold Cfg.Ok; decide) hc hN fun L hL => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · convert h1 using 1; ext h; simp [im, six]
    · convert h2 using 1; ext h; simp [im, six]
  · refine H.family (L c4c rfl rfl) (by unfold Cfg.Ok; decide) hs.h4c hN fun L hL => ?_
    simp only [c4c, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · convert h1 using 1; ext h; simp [im, six]
    · convert h2 using 1; ext h; simp [im, six]
  · refine H.family (L c4d rfl rfl) (by unfold Cfg.Ok; decide) hs.h4d hN fun L hL => ?_
    simp only [c4d, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · convert h1 using 1; ext h; simp [im, six]
    · convert h2 using 1; ext h; simp [im, six]
  · refine H.family (L c4e rfl rfl) (by unfold Cfg.Ok; decide) hs.h4e hN fun L hL => ?_
    simp only [c4e, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl
    · convert h1 using 1; ext h; simp [im, six]
    · convert h2 using 1; ext h; simp [im, six]
    · convert h3 using 1; ext h; simp [im, six]

/-- Two pairs: what the boards exclude. -/
theorem Counter.four_two [Finite V] (H : Counter x v A R) (hs : SmallSides) {a a' b c : V}
    (va : Orth x v a) (va' : Orth x v a') (vb : Orth x v b) (vc : Orth x v c) (aa : Orth x a a') (ab : a ≠ b)
    (ab' : a' ≠ b) (ac : a ≠ c) (ac' : a' ≠ c) (bc : Orth x b c)
    (all : ∀ h, Orth x v h → h = a ∨ h = a' ∨ h = b ∨ h = c) (hN : R.ncard ≤ 9) :
    ¬(Sigma x v A {a, b} ∧ Sigma x v A {a', c}) := by
  have hx := H.rays
  have nab : ¬Orth x a b := fun h => ab' (mate_unique hx va va' vb aa h)
  have nab' : ¬Orth x a' b := fun h => ab (mate_unique hx va' va vb (orth_symm aa) h)
  have nac : ¬Orth x a c := fun h => ac' (mate_unique hx va va' vc aa h)
  have nac' : ¬Orth x a' c := fun h => ac (mate_unique hx va' va vc (orth_symm aa) h)
  rintro ⟨h1, h2⟩
  refine H.family (c := c4t) (f := six a a' b c c c) ⟨?_, ?_, ?_, ?_⟩ (by unfold Cfg.Ok; decide) hs.h4t hN ?_
  · intro i i1 i2; simp only [c4t] at i2; interval_cases i <;> assumption
  · intro h vh
    rcases all h vh with rfl | rfl | rfl | rfl
    exacts [⟨1, by simp, by simp [c4t], rfl⟩, ⟨2, by simp, by simp [c4t], rfl⟩, ⟨3, by simp, by simp [c4t], rfl⟩,
      ⟨4, by simp, by simp [c4t], rfl⟩]
  · intro i j i1 ij j2
    simp only [c4t] at j2
    interval_cases j <;> interval_cases i
    exacts [hx.ne_of_orth aa, ab, ab', ac, ac', hx.ne_of_orth bc]
  · intro i j i1 ij j2
    simp only [c4t] at j2 ⊢
    interval_cases j <;> interval_cases i <;> simp [six, aa, nab, nab', nac, nac', bc]
  · intro L hL
    simp only [c4t, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · convert h1 using 1; ext h; simp [im, six]
    · convert h2 using 1; ext h; simp [im, six]

theorem bool_aux : ∀ a00 a10 a01 a11 b00 b10 b01 b11 : Bool,
    ((a00 || a10 || a01 || a11) && ((b00 || b10 || b01 || b11) && ((a00 || a01 || b00 || b01) && ((a00 || a10
      || b00 || b10) && ((!(a00 && b00)) && ((!(a00 && b10)) && ((!(a00 && b01)) && ((!(a00 && b11)) && ((!(b00
      && a10)) && ((!(b00 && a01)) && ((!(b00 && a11)) && ((!(a10 && b01)) && ((!(a01 && b10)) && ((!(a10 &&
      a01 && b11)) && (!(b10 && b01 && a11)))))))))))))))) = false := by decide

/-- The case distinction behind four horizontal rays: `p u s t` says that the choice with `a` (`u`) or `a'`, with or
without `b` (`s`) and `c` (`t`) is possible. -/
theorem bool_one : ∀ a00 a10 a01 a11 b00 b10 b01 b11 : Bool,
    (a00 || a10 || a01 || a11) → (b00 || b10 || b01 || b11) → (a00 || a01 || b00 || b01) → (a00 || a10 || b00 || b10) →
    !(a00 && b00) → !(a00 && b10) → !(a00 && b01) → !(a00 && b11) → !(b00 && a10) → !(b00 && a01) → !(b00 && a11) →
    !(a10 && b01) → !(a01 && b10) → !(a10 && a01 && b11) → !(b10 && b01 && a11) → False := by
  intro a00 a10 a01 a11 b00 b10 b01 b11 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have := bool_aux a00 a10 a01 a11 b00 b10 b01 b11
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15] at this
  exact absurd this (by decide)

theorem Counter.four [Finite V] (H : Counter x v A R) (hs : SmallSides) {a a' b c : V}
    (va : Orth x v a) (va' : Orth x v a') (vb : Orth x v b) (vc : Orth x v c) (aa : Orth x a a') (ab : a ≠ b)
    (ab' : a' ≠ b) (ac : a ≠ c) (ac' : a' ≠ c) (bc : b ≠ c)
    (all : ∀ h, Orth x v h → h = a ∨ h = a' ∨ h = b ∨ h = c) (hN : R.ncard ≤ 9) : False := by
  classical
  have na : a ≠ a' := H.rays.ne_of_orth aa
  -- the choice with given values
  let st : Bool → Bool → Bool → Set V := fun u s t =>
    {h | h = a ∧ u = true ∨ h = a' ∧ u = false ∨ h = b ∧ s = true ∨ h = c ∧ t = true}
  have form : ∀ {S}, Choice x v S → ∃ u s t, S = st u s t ∧ (a ∈ S ↔ u = true) ∧ (a' ∈ S ↔ u = false) ∧
      (b ∈ S ↔ s = true) ∧ (c ∈ S ↔ t = true) := by
    intro S hS
    have hu : (a ∈ S ↔ decide (a ∈ S) = true) ∧ (a' ∈ S ↔ decide (a ∈ S) = false) := by
      rcases hS.one_of va va' aa with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    refine ⟨decide (a ∈ S), decide (b ∈ S), decide (c ∈ S), ?_, hu.1, hu.2, by simp, by simp⟩
    ext h
    constructor
    · intro hh
      rcases all h (hS.sub hh) with rfl | rfl | rfl | rfl
      exacts [Or.inl ⟨rfl, hu.1.1 hh⟩, Or.inr (Or.inl ⟨rfl, hu.2.1 hh⟩), Or.inr (Or.inr (Or.inl ⟨rfl, by simpa using hh⟩)),
        Or.inr (Or.inr (Or.inr ⟨rfl, by simpa using hh⟩))]
    · rintro (⟨rfl, k⟩ | ⟨rfl, k⟩ | ⟨rfl, k⟩ | ⟨rfl, k⟩)
      exacts [hu.1.2 k, hu.2.2 k, by simpa using k, by simpa using k]
  let p : Bool → Bool → Bool → Bool := fun u s t => decide (Sigma x v A (st u s t))
  have hp : ∀ {u s t}, p u s t = true → Sigma x v A (st u s t) := fun h => of_decide_eq_true h
  have w1 : (p true false false || p true true false || p true false true || p true true true) = true := by
    obtain ⟨S, h, ha⟩ := H.off a' va'
    obtain ⟨u, s, t, e, -, h2, -, -⟩ := form h.1
    have hu : u = true := by cases u; exacts [absurd (h2.2 rfl) ha, rfl]
    have : p true s t = true := decide_eq_true (by rw [← hu, ← e]; exact h)
    revert this; cases s <;> cases t <;> intro this <;> simp [this]
  have w2 : (p false false false || p false true false || p false false true || p false true true) = true := by
    obtain ⟨S, h, ha⟩ := H.off a va
    obtain ⟨u, s, t, e, h1, -, -, -⟩ := form h.1
    have hu : u = false := by cases u; exacts [rfl, absurd (h1.2 rfl) ha]
    have : p false s t = true := decide_eq_true (by rw [← hu, ← e]; exact h)
    revert this; cases s <;> cases t <;> intro this <;> simp [this]
  have w3 : (p true false false || p true false true || p false false false || p false false true) = true := by
    obtain ⟨S, h, ha⟩ := H.off b vb
    obtain ⟨u, s, t, e, -, -, h1, -⟩ := form h.1
    have hu : s = false := by cases s; exacts [rfl, absurd (h1.2 rfl) ha]
    have : p u false t = true := decide_eq_true (by rw [← hu, ← e]; exact h)
    revert this; cases u <;> cases t <;> intro this <;> simp [this]
  have w4 : (p true false false || p true true false || p false false false || p false true false) = true := by
    obtain ⟨S, h, ha⟩ := H.off c vc
    obtain ⟨u, s, t, e, -, -, -, h1⟩ := form h.1
    have hu : t = false := by cases t; exacts [rfl, absurd (h1.2 rfl) ha]
    have : p u s false = true := decide_eq_true (by rw [← hu, ← e]; exact h)
    revert this; cases u <;> cases s <;> intro this <;> simp [this]
  have e00 : st true false false = {a} := by ext; simp [st]
  have e10 : st true true false = {a, b} := by ext; simp [st]
  have e01 : st true false true = {a, c} := by ext; simp [st]
  have e11 : st true true true = {a, b, c} := by ext; simp [st]
  have f00 : st false false false = {a'} := by ext; simp [st]
  have f10 : st false true false = {a', b} := by ext; simp [st]
  have f01 : st false false true = {a', c} := by ext; simp [st]
  have f11 : st false true true = {a', b, c} := by ext; simp [st]
  have two : ∀ {q r : Bool} {S T : Set V}, (q = true → Sigma x v A S) → (r = true → Sigma x v A T) →
      ¬(Sigma x v A S ∧ Sigma x v A T) → (!(q && r)) = true := by
    intro q r S T h1 h2 h
    cases q <;> cases r <;> first | rfl | exact absurd ⟨h1 rfl, h2 rfl⟩ h
  have thr : ∀ {q r m : Bool} {S T U : Set V}, (q = true → Sigma x v A S) → (r = true → Sigma x v A T) →
      (m = true → Sigma x v A U) → ¬(Sigma x v A S ∧ Sigma x v A T ∧ Sigma x v A U) → (!(q && r && m)) = true := by
    intro q r m S T U h1 h2 h3 h
    cases q <;> cases r <;> cases m <;> first | rfl | exact absurd ⟨h1 rfl, h2 rfl, h3 rfl⟩ h
  have A00 : p true false false = true → Sigma x v A {a} := fun h => e00 ▸ hp h
  have A10 : p true true false = true → Sigma x v A {a, b} := fun h => e10 ▸ hp h
  have A01 : p true false true = true → Sigma x v A {a, c} := fun h => e01 ▸ hp h
  have A11 : p true true true = true → Sigma x v A {a, b, c} := fun h => e11 ▸ hp h
  have B00 : p false false false = true → Sigma x v A {a'} := fun h => f00 ▸ hp h
  have B10 : p false true false = true → Sigma x v A {a', b} := fun h => f10 ▸ hp h
  have B01 : p false false true = true → Sigma x v A {a', c} := fun h => f01 ▸ hp h
  have B11 : p false true true = true → Sigma x v A {a', b, c} := fun h => f11 ▸ hp h
  have aa' := orth_symm aa
  by_cases hbc : Orth x b c
  · -- two pairs: a choice has exactly one of `b`, `c`
    have one : ∀ {u s t}, p u s t = true → s = !t := by
      intro u s t h
      have hc := (hp h).1
      have hb : b ∈ st u s t ↔ s = true := by simp [st, ab.symm, ab'.symm, bc]
      have hc' : c ∈ st u s t ↔ t = true := by simp [st, ac.symm, ac'.symm, bc.symm]
      rcases hc.one_of vb vc hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hb] at h1; rw [hc'] at h2; cases t <;> simp_all
      · rw [hb] at h1; rw [hc'] at h2; cases s <;> simp_all
    have z1 : ∀ u, p u false false = false := fun u => by
      by_contra h; exact absurd (one (Bool.eq_true_of_not_eq_false h)) (by decide)
    have z2 : ∀ u, p u true true = false := fun u => by
      by_contra h; exact absurd (one (Bool.eq_true_of_not_eq_false h)) (by decide)
    have r1 := two A10 B01 (H.four_two hs va va' vb vc aa ab ab' ac ac' hbc all hN)
    have r2 := two A01 B10 (H.four_two hs va va' vc vb aa ac ac' ab ab' (orth_symm hbc)
      (fun h vh => (all h vh).imp_right fun k => k.imp_right Or.symm) hN)
    simp only [z1, z2] at w1 w2 w3 w4
    revert w1 w2 w3 w4 r1 r2
    generalize p true true false = q1
    generalize p true false true = q2
    generalize p false true false = q3
    generalize p false false true = q4
    revert q1 q2 q3 q4; decide
  · have hcb : ¬Orth x c b := fun h => hbc (orth_symm h)
    have s1 : ∀ h, Orth x v h → h = a ∨ h = a' ∨ h = c ∨ h = b := fun h vh =>
      (all h vh).imp_right fun k => k.imp_right Or.symm
    have s2 : ∀ h, Orth x v h → h = a' ∨ h = a ∨ h = b ∨ h = c := fun h vh => by
      rcases all h vh with h | h | h
      exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]
    have s3 : ∀ h, Orth x v h → h = a' ∨ h = a ∨ h = c ∨ h = b := fun h vh =>
      (s2 h vh).imp_right fun k => k.imp_right Or.symm
    obtain ⟨q1, q2, q3, q4, q5⟩ := H.four_one hs va va' vb vc aa ab ab' ac ac' bc hbc all hN
    obtain ⟨-, r2, -, r4, -⟩ := H.four_one hs va va' vc vb aa ac ac' ab ab' bc.symm hcb s1 hN
    obtain ⟨-, t2, t3, -, t5⟩ := H.four_one hs va' va vb vc aa' ab' ab ac' ac bc hbc s2 hN
    obtain ⟨-, u2, -, -, -⟩ := H.four_one hs va' va vc vb aa' ac' ac ab' ab bc.symm hcb s3 hN
    exact bool_one _ _ _ _ _ _ _ _ w1 w2 w3 w4 (two A00 B00 q1) (two A00 B10 q2) (two A00 B01 r2) (two A00 B11 q3)
      (two B00 A10 t2) (two B00 A01 u2) (two B00 A11 t3) (two A10 B01 q4) (two A01 B10 r4) (thr A10 A01 B11 q5)
      (thr B10 B01 A11 t5)

end

end OneSide
