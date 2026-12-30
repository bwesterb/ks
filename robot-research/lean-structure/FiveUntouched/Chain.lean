import FiveUntouched.Complete

/-!
# A shortest chain of forced slopes (math-model 024c and 024d, "word lemma")

A chain starts at a root `r`, each slope is the projection of the one before on the next line, the last one
conflicts with a root `b`.  Lists are written backwards: the head is the last slope.  In a shortest chain
no slope of the fixed rays (`core`) occurs, except next to an end.
-/

open Classical Ring

namespace FiveUntouched

/-- A step between the letters 0 and 2. -/
def Cheap (a l : Fin 4) : Prop := (a = 0 ∧ l = 2) ∨ (a = 2 ∧ l = 0)

namespace Flat
variable {V : Type} {F : Flat V}

namespace Sel
variable (s : Sel F)

/-- The last slope of a chain. -/
def cur (r : V) : List (Fin 4 × V) → V
  | [] => r
  | (_, q) :: _ => q

def Good (r : V) : List (Fin 4 × V) → Prop
  | [] => True
  | (l, q) :: L => Good r L ∧ s.Step l (cur r L) q

theorem cur_append (r : V) (L M : List (Fin 4 × V)) : cur (cur r M) L = cur r (L ++ M) := by
  cases L <;> rfl

theorem good_append (r : V) (L M : List (Fin 4 × V)) :
    s.Good r (L ++ M) ↔ s.Good r M ∧ s.Good (cur r M) L := by
  induction L with
  | nil => simp [Good]
  | cons x L ih =>
    obtain ⟨l, q⟩ := x
    show s.Good r (L ++ M) ∧ s.Step l (cur r (L ++ M)) q ↔ _ ∧ s.Good _ L ∧ s.Step l (cur (cur r M) L) q
    rw [ih, cur_append]; tauto

theorem Reach.good {s : Sel F} {q : V} (h : s.Reach q) : ∃ r ∈ s.R, ∃ L, s.Good r L ∧ cur r L = q := by
  induction h with
  | root r hr => exact ⟨r, hr, [], trivial, rfl⟩
  | step l z q hz hs ih =>
    obtain ⟨r, hr, L, h1, h2⟩ := ih
    exact ⟨r, hr, (l, q) :: L, ⟨h1, by rw [h2]; exact hs⟩, rfl⟩

/-- The slope conflicts with a root at the end of the chain. -/
structure Conf (r : V) (L : List (Fin 4 × V)) (b : V) : Prop where
  hr : r ∈ s.R
  hb : b ∈ s.R
  good : s.Good r L
  bad : pd (F.p (cur r L)) (F.p b) = -1

theorem exists_conf : ∃ r L b, s.Conf r L b := by
  obtain ⟨q, hq, b, hb, h⟩ := s.conflict
  obtain ⟨r, hr, L, h1, rfl⟩ := hq.good
  exact ⟨r, L, b, hr, hb, h1, h⟩

/-- What is known about the roots and the fixed rays. -/
structure Info (core : V → Prop) (lt : V → Fin 4) : Prop where
  on : ∀ r ∈ s.R, s.on (lt r)
  line : ∀ r ∈ s.R, ∃ t : ℝ, F.p r = t • s.a (lt r)
  same : ∀ r ∈ s.R, ∀ b ∈ s.R, lt r = lt b → pd (F.p r) (F.p b) ≠ -1
  root : ∀ l q q', s.on l → F.Pair (s.G l) q q' → core q →
    q ∈ s.R ∨ ∃ b ∈ s.R, pd (F.p b) (F.p q) = -1 ∧ Cheap (lt b) l
  pair : ∀ l q q', s.on l → F.Pair (s.G l) q q' → core q → core q' → q ∈ s.R ∨ q' ∈ s.R

/-- The letters and the free rays along a chain, read from the end `b`: `a` is the letter before, `f` says
that this is the end. -/
def Read (core : V → Prop) (lt : V → Fin 4) (r : V) : Fin 4 → Prop → List (Fin 4 × V) → Prop
  | a, _, [] => a ≠ lt r
  | a, f, (l, q) :: L => a ≠ l ∧ (∃ q', F.Pair (s.G l) q q' ∧ ((¬core q ∧ ¬core q') ∨
      (f ∧ Cheap a l ∧ ¬core q') ∨ (L = [] ∧ Cheap l (lt r) ∧ ¬core q))) ∧ Read core lt r l False L

variable {s} in
theorem Good.z1 {r : V} (hr : r ∈ s.R) {L : List (Fin 4 × V)} (h : s.Good r L) : F.z (cur r L) = 1 := by
  cases L with
  | nil => exact s.zR r hr
  | cons x L => obtain ⟨-, -, ⟨q', k⟩, -⟩ := h; exact k.zq

/-- The letter of the last slope. -/
def clt (lt : V → Fin 4) (r : V) : List (Fin 4 × V) → Fin 4
  | [] => lt r
  | (l, _) :: _ => l

theorem exists_read {core : V → Prop} {lt : V → Fin 4} (h : s.Info core lt) :
    ∃ r L b, s.Conf r L b ∧ s.Read core lt r (lt b) True L := by
  -- a shortest chain
  have hex : ∃ n, ∃ r L b, s.Conf r L b ∧ L.length = n := by
    obtain ⟨r, L, b, hc⟩ := s.exists_conf; exact ⟨_, r, L, b, hc, rfl⟩
  obtain ⟨r0, L, b0, hc0, hn⟩ := Nat.find_spec hex
  have hmin : ∀ r' L' b', s.Conf r' L' b' → L.length ≤ L'.length := fun r' L' b' h' => by
    rw [hn]; exact Nat.find_min' hex ⟨r', L', b', h', rfl⟩
  -- facts for every shortest chain with this list
  have F1 : ∀ {r b}, s.Conf r L b → ∀ L1 l q L2, L = L1 ++ (l, q) :: L2 → L1 ≠ [] → ∀ b' ∈ s.R,
      pd (F.p q) (F.p b') ≠ -1 := by
    intro r b hc L1 l q L2 e h1 b' hb' hq
    have g := hc.good
    rw [e, good_append] at g
    have := hmin r ((l, q) :: L2) b' ⟨hc.hr, hb', g.1, hq⟩
    rw [e, List.length_append] at this
    have := List.length_pos_iff.2 h1
    omega
  have F2 : ∀ {r b}, s.Conf r L b → ∀ L1 l q L2, L = L1 ++ (l, q) :: L2 → q ∉ s.R := by
    intro r b hc L1 l q L2 e hq
    have g := hc.good
    have bd := hc.bad
    rw [e, good_append] at g
    rw [e, ← cur_append] at bd
    have := hmin q L1 b ⟨hq, hc.hb, g.2, bd⟩
    rw [e, List.length_append, List.length_cons] at this
    omega
  have F3 : ∀ {r b}, s.Conf r L b → ∀ L1 l q L2, L = L1 ++ (l, q) :: L2 → ∀ q', F.Pair (s.G l) q q' → q' ∉ s.R := by
    intro r b hc L1 l q L2 e q' k hq'
    by_cases h1 : L1 = []
    · subst h1
      have g := hc.good
      rw [e] at g
      obtain ⟨g1, hl, -, hp⟩ := g
      have := hmin r L2 q' ⟨hc.hr, hq', g1, by rw [s.proj_mul hp (s.on_line hl k.hq')]; exact k.opp⟩
      rw [e, List.nil_append, List.length_cons] at this
      omega
    · exact F1 hc L1 l q L2 e h1 q' hq' k.opp
  have F4 : ∀ {r b}, s.Conf r L b → ∀ L1 l q L2, L = L1 ++ (l, q) :: L2 → ∀ q', F.Pair (s.G l) q q' → L2 ≠ [] →
      ∀ b' ∈ s.R, pd (F.p b') (F.p q') ≠ -1 := by
    intro r b hc L1 l q L2 e q' k h2 b' hb' hq
    have g := hc.good
    have bd := hc.bad
    rw [e, good_append] at g
    rw [e, ← cur_append] at bd
    have hl := g.1.2.1
    have := hmin b' (L1 ++ [(l, q)]) b ⟨hb', hc.hb, (s.good_append _ _ _).2
      ⟨⟨trivial, hl, ⟨q', k⟩, (s.proj_iff hl k.symm).1 hq⟩, g.2⟩, by rw [← cur_append]; exact bd⟩
    rw [e, List.length_append, List.length_append, List.length_cons, List.length_singleton] at this
    have := List.length_pos_iff.2 h2
    omega
  -- the line of the last slope
  have cl : ∀ {r}, r ∈ s.R → ∀ M, s.Good r M → s.on (clt lt r M) ∧ ∃ t : ℝ, F.p (cur r M) = t • s.a (clt lt r M) := by
    intro r hr M g
    cases M with
    | nil => exact ⟨h.on r hr, h.line r hr⟩
    | cons x M => obtain ⟨-, hl, ⟨q', k⟩, -⟩ := g; exact ⟨hl, s.on_line hl k.hq⟩
  have F5 : ∀ {r b}, s.Conf r L b → ∀ L1 l q L2, L = L1 ++ (l, q) :: L2 → l ≠ clt lt r L2 := by
    intro r b hc L1 l q L2 e hl
    have g := hc.good
    have bd := hc.bad
    rw [e, good_append] at g
    rw [e, ← cur_append] at bd
    obtain ⟨⟨g1, hon, ⟨q', k⟩, hp⟩, g2⟩ := g
    obtain ⟨-, t, ht⟩ := cl hc.hr L2 g1
    rw [← hl] at ht
    obtain ⟨t', ht'⟩ := s.on_line hon k.hq
    have hz := g1.z1 hc.hr
    have : cur r L2 = q := by
      refine F.eq_of_p hz k.zq ?_
      unfold Proj at hp
      rw [ht, ht', pd_smul_left, pd_smul_left] at hp
      rw [ht, ht', mul_right_cancel₀ (s.apos l l hon hon).ne' hp]
    change s.Good q L1 at g2
    change pd (F.p (cur q L1)) (F.p b) = -1 at bd
    rw [← this] at g2 bd
    have := hmin r (L1 ++ L2) b ⟨hc.hr, hc.hb, (s.good_append _ _ _).2 ⟨g1, g2⟩, by rw [← cur_append]; exact bd⟩
    rw [e, List.length_append, List.length_append, List.length_cons] at this
    omega
  have F6 : ∀ {r b}, s.Conf r L b → lt b ≠ clt lt r L := by
    intro r b hc he
    match hL : L, hc with
    | [], hc => exact h.same r hc.hr b hc.hb he.symm hc.bad
    | (l, q) :: L2, hc =>
      obtain ⟨g1, hl, -, hp⟩ := hc.good
      have ln := h.line b hc.hb
      rw [he] at ln
      have := hmin r L2 b ⟨hc.hr, hc.hb, g1, by rw [s.proj_mul hp ln]; exact hc.bad⟩
      rw [List.length_cons] at this
      omega
  -- choose the end
  obtain ⟨b, hc1, hb⟩ : ∃ b, s.Conf r0 L b ∧ ∀ l q L2, L = (l, q) :: L2 → core q → Cheap (lt b) l := by
    by_cases hx : ∃ l q L2, L = (l, q) :: L2 ∧ core q
    · obtain ⟨l, q, L2, e, hq⟩ := hx
      have g := hc0.good
      rw [e] at g
      obtain ⟨-, hl, ⟨q', k⟩, -⟩ := g
      rcases h.root l q q' hl k hq with hR | ⟨b, hb, h1, h2⟩
      · exact absurd hR (F2 hc0 [] l q L2 e)
      · refine ⟨b, ⟨hc0.hr, hb, hc0.good, by rw [e, pd_comm]; exact h1⟩, ?_⟩
        intro l' q' L2' e' _
        rw [e] at e'; cases e'; exact h2
    · exact ⟨b0, hc0, fun l q L2 e hq => absurd ⟨l, q, L2, e, hq⟩ hx⟩
  obtain ⟨r, hc, hr⟩ : ∃ r, s.Conf r L b ∧ ∀ L1 l q q', L = L1 ++ [(l, q)] → F.Pair (s.G l) q q' → core q' →
      Cheap l (lt r) := by
    by_cases hx : ∃ L1 l q q', L = L1 ++ [(l, q)] ∧ F.Pair (s.G l) q q' ∧ core q'
    · obtain ⟨L1, l, q, q', e, k, hq⟩ := hx
      have g := hc1.good
      have bd := hc1.bad
      rw [e, good_append] at g
      rw [e, ← cur_append] at bd
      have hl := g.1.2.1
      rcases h.root l q' q hl k.symm hq with hR | ⟨r, hr, h1, h2⟩
      · exact absurd hR (F3 hc1 L1 l q [] e q' k)
      · refine ⟨r, ⟨hr, hc1.hb, by rw [e]; exact (s.good_append _ _ _).2 ⟨⟨trivial, hl, ⟨q', k⟩, (s.proj_iff hl k.symm).1 h1⟩, g.2⟩,
          by rw [e, ← cur_append]; exact bd⟩, ?_⟩
        intro L1' l' q1 q1' e' _ _
        rw [e] at e'
        have := (List.append_inj' e' rfl).2
        cases this
        unfold Cheap at h2 ⊢; tauto
    · exact ⟨r0, hc1, fun L1 l q q' e k hq => absurd ⟨L1, l, q, q', e, k, hq⟩ hx⟩
  refine ⟨r, L, b, hc, ?_⟩
  -- read the list
  have main : ∀ L2 L1 (a : Fin 4) (f : Prop), L = L1 ++ L2 → a ≠ clt lt r L2 → (L1 = [] → f ∧ a = lt b) →
      s.Read core lt r a f L2 := by
    intro L2
    induction L2 with
    | nil => intro L1 a f e ha _; exact ha
    | cons x L2 ih =>
      obtain ⟨l, q⟩ := x
      intro L1 a f e ha hf
      have g := hc.good
      rw [e, good_append] at g
      obtain ⟨⟨-, hl, ⟨q', k⟩, -⟩, -⟩ := g
      refine ⟨ha, ⟨q', k, ?_⟩, ih (L1 ++ [(l, q)]) l False (by rw [e]; simp) (F5 hc L1 l q L2 e) (by simp)⟩
      have nR := F2 hc L1 l q L2 e
      have nR' := F3 hc L1 l q L2 e q' k
      have nb : ¬(core q ∧ core q') := fun hh => (h.pair l q q' hl k hh.1 hh.2).elim nR nR'
      by_cases cq : core q
      · right; left
        have h1 : L1 = [] := by
          by_contra h1
          rcases h.root l q q' hl k cq with hR | ⟨b', hb', h2, -⟩
          · exact nR hR
          · exact F1 hc L1 l q L2 e h1 b' hb' (by rw [pd_comm]; exact h2)
        obtain ⟨hf1, hf2⟩ := hf h1
        subst h1
        exact ⟨hf1, by rw [hf2]; exact hb l q L2 e cq, fun h => nb ⟨cq, h⟩⟩
      · by_cases cq' : core q'
        · right; right
          have h2 : L2 = [] := by
            by_contra h2
            rcases h.root l q' q hl k.symm cq' with hR | ⟨b', hb', h3, -⟩
            · exact nR' hR
            · exact F4 hc L1 l q L2 e q' k h2 b' hb' h3
          subst h2
          exact ⟨rfl, hr L1 l q q' e k cq', cq⟩
        · exact Or.inl ⟨cq, cq'⟩
  exact main L [] (lt b) True rfl (F6 hc) fun _ => ⟨trivial, rfl⟩

end Sel
end Flat
end FiveUntouched
