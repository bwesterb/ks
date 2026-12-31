import TwoTerminals.Lists
import SevenApart.Four

/-!
# Five triples of a graph without 4-cycles: the search (027g, section 2)

Five triangles with 15 places `P (3 i + a)`; `A` is the set of available points; in the first `np` triangles exactly the last place is not
available, in the others all are.  A *state* `(np, r, m)` records what is known: `r` (4 bits per place) gives equal points, `m` (one bit per
pair of places) edges.  A node of the search takes an assignment (one available place in every triangle) and treats every pair of it that may
be an edge, or a 4-cycle `a b c d` and treats `a = c` and `b = d`.  Each case ends in a contradiction or contains, after renumbering, an
earlier state.  The first 24 states are the patterns of the text.
-/

open SevenApart (NoSquare)

namespace TwoTerminals

/-- Place `p` is the ray of a pair that is not available. -/
def isUn (np p : ℕ) : Bool := Nat.blt (p / 3) np && Nat.beq (p % 3) 2

def tb (a b : ℕ) : ℕ := bif Nat.blt a b then 15 * b + a else 15 * a + b

/-- `a`, `b` are known to be joined. -/
def adj (m a b : ℕ) : Bool := Nat.testBit m (tb a b)

def setE (m a b : ℕ) : ℕ := m ||| 1 <<< tb a b

structure Five {W : Type*} (G : SimpleGraph W) (A : Set W) (np : ℕ) (P : ℕ → W) : Prop where
  nosq : NoSquare G
  tri : ∀ p < 15, ∀ q < 15, p / 3 = q / 3 → p ≠ q → G.Adj (P p) (P q)
  av : ∀ p < 15, (isUn np p = true ↔ P p ∉ A)
  share : ∀ p < 15, ∀ p' < 15, ∀ q < 15, ∀ q' < 15, p / 3 = p' / 3 → p ≠ p' → q / 3 = q' / 3 → p / 3 ≠ q / 3 → P p = P q → P p' = P q' → False

structure Facts {W : Type*} (G : SimpleGraph W) (r m : ℕ) (P : ℕ → W) : Prop where
  eq : ∀ p < 15, dig r p < 15 ∧ P p = P (dig r p)
  ed : ∀ a < 15, ∀ b < 15, adj m a b = true → G.Adj (P a) (P b)

/-- The steps of one case.  `(a, b, c, d)`: `a b c d` is a 4-cycle and `b ≠ d`, so `a = c`. -/
abbrev Quad := ℕ × ℕ × ℕ × ℕ

def mergeR (r a c : ℕ) : ℕ := enc ((List.range 15).map fun p => bif Nat.beq (dig r p) c then a else dig r p)

def mergeM (m a c : ℕ) : ℕ → ℕ
  | 0 => m
  | q + 1 => bif adj m c q then setE (mergeM m a c q) a q else mergeM m a c q

def isCycle (np r m : ℕ) (a b c d : ℕ) : Bool :=
  Nat.blt a 15 && (Nat.blt b 15 && (Nat.blt c 15 && (Nat.blt d 15 && (adj m (dig r a) (dig r b) && (adj m (dig r c) (dig r b) &&
    (adj m (dig r c) (dig r d) && (adj m (dig r a) (dig r d) && (adj m (dig r b) (dig r d) || (isUn np b != isUn np d)))))))))

inductive End where
  | loop (p : ℕ)
  | mis (p q : ℕ)
  | shr (p p' q q' : ℕ)
  | ref (l f : ℕ)

/-- States by number. -/
abbrev States := List (List (ℕ × ℕ × ℕ))
def States.get (S : States) (i : ℕ) : ℕ × ℕ × ℕ := (S.getD (i / 64) []).getD (i % 64) (9, 0, 0)

def homB (f : ℕ) : Bool :=
  allN (fun i => Nat.blt (dig f (3 * i)) 15 && Nat.beq (dig f (3 * i) / 3) (dig f (3 * i + 1) / 3) && Nat.beq (dig f (3 * i) / 3) (dig f (3 * i + 2) / 3) &&
    !Nat.beq (dig f (3 * i)) (dig f (3 * i + 1)) && !Nat.beq (dig f (3 * i)) (dig f (3 * i + 2)) && !Nat.beq (dig f (3 * i + 1)) (dig f (3 * i + 2)) &&
    allN (fun j => !Nat.beq (dig f (3 * i) / 3) (dig f (3 * j) / 3)) i) 5

/-- State `(np, r', m')` holds after renumbering the places by `f`, in the state `(np, r, m)`. -/
def homS (np r' m' r m f : ℕ) : Bool :=
  homB f && allN (fun p => Bool.xor (isUn np p) (!isUn np (dig f p)) && Nat.blt (dig r' p) 15 && Nat.beq (dig r (dig f p)) (dig r (dig f (dig r' p))) &&
    allN (fun q => !adj m' p q || adj m (dig r (dig f p)) (dig r (dig f q))) (p + 1)) 15

def fin (S : States) (i np r m : ℕ) : End → Bool
  | .loop p => Nat.blt p 15 && adj m (dig r p) (dig r p)
  | .mis p q => Nat.blt p 15 && Nat.blt q 15 && Nat.beq (dig r p) (dig r q) && (isUn np p != isUn np q)
  | .shr p p' q q' => Nat.blt p 15 && Nat.blt p' 15 && Nat.blt q 15 && Nat.blt q' 15 && Nat.beq (p / 3) (p' / 3) && Nat.beq (q / 3) (q' / 3) &&
      !Nat.beq (p / 3) (q / 3) && !Nat.beq p p' && Nat.beq (dig r p) (dig r q) && Nat.beq (dig r p') (dig r q')
  | .ref l f => Nat.blt l i && match S.get l with | (np', r', m') => Nat.beq np' np && homS np r' m' r m f

def run (S : States) (i np : ℕ) : List Quad → End → ℕ → ℕ → Bool
  | [], e, r, m => fin S i np r m e
  | (a, b, c, d) :: st, e, r, m => isCycle np r m a b c d &&
      run S i np st e (mergeR r (dig r a) (dig r c)) (mergeM m (dig r a) (dig r c) 15)

inductive Node where
  /-- an assignment and its ten pairs -/
  | asg (t0 t1 t2 t3 t4 : ℕ) (ch : List (List Quad × End))
  /-- a 4-cycle -/
  | spl (a b c d : ℕ) (c1 c2 : List Quad × End)

/-- All pairs `t i, t j` with `i < j`, one entry of `ch` for each. -/
def asgOK (S : States) (i np r m : ℕ) : List (ℕ × ℕ) → List (List Quad × End) → Bool
  | [], _ => true
  | (a, b) :: L, (st, e) :: ch => run S i np st e r (setE m (dig r a) (dig r b)) && asgOK S i np r m L ch
  | _ :: _, [] => false

def tp (np i t : ℕ) : Bool := Nat.beq (t / 3) i && !isUn np t

def nodeOK (S : States) (i np r m : ℕ) : Node → Bool
  | .asg t0 t1 t2 t3 t4 ch => tp np 0 t0 && tp np 1 t1 && tp np 2 t2 && tp np 3 t3 && tp np 4 t4 &&
      asgOK S i np r m [(t0, t1), (t0, t2), (t0, t3), (t0, t4), (t1, t2), (t1, t3), (t1, t4), (t2, t3), (t2, t4), (t3, t4)] ch
  | .spl a b c d (s1, e1) (s2, e2) => Nat.blt a 15 && Nat.blt b 15 && Nat.blt c 15 && Nat.blt d 15 && adj m (dig r a) (dig r b) && adj m (dig r c) (dig r b) &&
      adj m (dig r c) (dig r d) && adj m (dig r a) (dig r d) &&
      run S i np s1 e1 (mergeR r (dig r a) (dig r c)) (mergeM m (dig r a) (dig r c) 15) &&
      run S i np s2 e2 (mergeR r (dig r b) (dig r d)) (mergeM m (dig r b) (dig r d) 15)

/-- `m` uses only representatives; every representative represents itself. -/
def wf (r : ℕ) : Bool := allN (fun p => Nat.blt (dig r p) 15) 15

def nodesOK (S : States) : ℕ → List Node → Bool
  | _, [] => true
  | i, N :: L => (match S.get i with | (np, r, m) => wf r && nodeOK S i np r m N) && nodesOK S (i + 1) L

section sound
variable {W : Type*} {G : SimpleGraph W} {A : Set W} {np : ℕ} {P : ℕ → W} {r m : ℕ}

theorem adj_comm (m a b : ℕ) : adj m a b = adj m b a := by
  unfold adj tb
  rcases lt_trichotomy a b with h | h | h
  · rw [Eq.mpr Nat.blt_eq h, Bool.eq_false_iff.2 (fun h' => by have : b < a := Eq.mp Nat.blt_eq h'; omega : Nat.blt b a ≠ true)]; rfl
  · rw [h]
  · rw [Eq.mpr Nat.blt_eq h, Bool.eq_false_iff.2 (fun h' => by have : a < b := Eq.mp Nat.blt_eq h'; omega : Nat.blt a b ≠ true)]; rfl

theorem tb_inj {a b a' b' : ℕ} (ha : a < 15) (hb : b < 15) (ha' : a' < 15) (hb' : b' < 15) (h : tb a b = tb a' b') :
    (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  unfold tb at h
  cases h1 : Nat.blt a b <;> cases h2 : Nat.blt a' b' <;> rw [h1, h2] at h <;> simp only [Bool.cond_true, Bool.cond_false] at h <;> omega

theorem adj_setE {a b a' b' : ℕ} (ha : a < 15) (hb : b < 15) (ha' : a' < 15) (hb' : b' < 15) (h : adj (setE m a b) a' b' = true) :
    adj m a' b' = true ∨ (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) := by
  unfold adj setE at h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl h
  · rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases tb_inj ha hb ha' hb' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

theorem Facts.set (h : Facts G r m P) {a b : ℕ} (ha : a < 15) (hb : b < 15) (hab : G.Adj (P a) (P b)) :
    Facts G r (setE m (dig r a) (dig r b)) P := by
  refine ⟨h.eq, fun a' ha' b' hb' h' => ?_⟩
  rcases adj_setE (h.eq a ha).1 (h.eq b hb).1 ha' hb' h' with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.ed a' ha' b' hb' h1
  · rw [← (h.eq a ha).2, ← (h.eq b hb).2]; exact hab
  · rw [← (h.eq a ha).2, ← (h.eq b hb).2]; exact hab.symm

theorem Facts.at (h : Facts G r m P) {a b : ℕ} (ha : a < 15) (hb : b < 15) (hab : adj m (dig r a) (dig r b) = true) : G.Adj (P a) (P b) := by
  rw [(h.eq a ha).2, (h.eq b hb).2]; exact h.ed _ (h.eq a ha).1 _ (h.eq b hb).1 hab

theorem Facts.merge (h : Facts G r m P) {a c : ℕ} (ha : a < 15) (hc : c < 15) (hac : P a = P c) :
    Facts G (mergeR r (dig r a) (dig r c)) (mergeM m (dig r a) (dig r c) 15) P := by
  have h1 := h.eq a ha
  have h2 := h.eq c hc
  have hr : P (dig r a) = P (dig r c) := by rw [← h1.2, ← h2.2, hac]
  constructor
  · intro p hp
    have h3 := h.eq p hp
    have e : dig (mergeR r (dig r a) (dig r c)) p = bif Nat.beq (dig r p) (dig r c) then dig r a else dig r p := by
      unfold mergeR
      rw [dig_enc]
      · rw [List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_map, List.getElem_range]
      · intro x hx
        obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
        have : ∀ i, dig r i < 16 := fun i => Nat.mod_lt _ (by norm_num)
        cases Nat.beq (dig r q) (dig r c) <;> exact this _
    rw [e]
    cases hb : Nat.beq (dig r p) (dig r c)
    · exact h3
    · rw [Bool.cond_true]
      exact ⟨h1.1, by rw [h3.2, Eq.mp Nat.beq_eq hb, hr]⟩
  · have : ∀ q ≤ 15, ∀ a' < 15, ∀ b' < 15, adj (mergeM m (dig r a) (dig r c) q) a' b' = true → G.Adj (P a') (P b') := by
      intro q
      induction q with
      | zero => intro _; exact h.ed
      | succ q ih =>
        intro hq a' ha' b' hb' h'
        rw [mergeM] at h'
        cases hb : adj m (dig r c) q <;> rw [hb] at h'
        · exact ih (by omega) a' ha' b' hb' h'
        · have k := h.ed _ h2.1 q (by omega) hb
          rw [← hr] at k
          rcases adj_setE h1.1 (by omega : q < 15) ha' hb' h' with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ih (by omega) a' ha' b' hb' h1
          · exact k
          · exact k.symm
    exact this 15 le_rfl

theorem Five.mis (F : Five G A np P) {p q : ℕ} (hp : p < 15) (hq : q < 15) (h : (isUn np p != isUn np q) = true) : P p ≠ P q := by
  intro e
  have h1 := F.av p hp
  have h2 := F.av q hq
  rw [e, ← h2] at h1
  cases e1 : isUn np p <;> cases e2 : isUn np q <;> rw [e1, e2] at h h1 <;> simp at h h1

/-- A renumbering of the 15 places that respects the triangles. -/
structure Ren (f : ℕ → ℕ) : Prop where
  lt : ∀ p < 15, f p < 15
  block : ∀ p < 15, ∀ q < 15, (p / 3 = q / 3 ↔ f p / 3 = f q / 3)
  inj : ∀ p < 15, ∀ q < 15, f p = f q → p = q

theorem Ren.surj {f : ℕ → ℕ} (h : Ren f) {j : ℕ} (hj : j < 15) : ∃ i < 15, f i = j := by
  have : (Finset.range 15).image f = Finset.range 15 := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (h.lt y (Finset.mem_range.1 hy))
    · rw [Finset.card_image_of_injOn]
      intro a ha b hb e
      exact h.inj a (by simpa using ha) b (by simpa using hb) e
  have hj' : j ∈ (Finset.range 15).image f := by rw [this]; exact Finset.mem_range.2 hj
  obtain ⟨i, hi, e⟩ := Finset.mem_image.1 hj'
  exact ⟨i, Finset.mem_range.1 hi, e⟩

theorem Ren.comp {f g : ℕ → ℕ} (hf : Ren f) (hg : Ren g) : Ren fun p => f (g p) :=
  ⟨fun p hp => hf.lt _ (hg.lt p hp), fun p hp q hq => (hg.block p hp q hq).trans (hf.block _ (hg.lt p hp) _ (hg.lt q hq)),
    fun p hp q hq e => hg.inj p hp q hq (hf.inj _ (hg.lt p hp) _ (hg.lt q hq) e)⟩

theorem homB_sound {f : ℕ} (h : homB f = true) : Ren (dig f) := by
  have k := allN_sound h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at k
  have bf : ∀ {a b : ℕ}, Nat.beq a b = false → a ≠ b := fun h e => by rw [Eq.mpr Nat.beq_eq e] at h; exact Bool.noConfusion h
  have blt : ∀ i < 5, dig f (3 * i) < 15 := fun i hi => Eq.mp Nat.blt_eq (k i hi).1.1.1.1.1.1
  have bl : ∀ p < 15, dig f p / 3 = dig f (3 * (p / 3)) / 3 := fun p hp => by
    obtain ⟨⟨⟨⟨⟨⟨-, h1⟩, h2⟩, -⟩, -⟩, -⟩, -⟩ := k (p / 3) (by omega)
    rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h
    · rw [show 3 * (p / 3) = p by omega]
    · rw [h1, show 3 * (p / 3) + 1 = p by omega]
    · rw [h2, show 3 * (p / 3) + 2 = p by omega]
  have dj : ∀ i < 5, ∀ j < i, dig f (3 * i) / 3 ≠ dig f (3 * j) / 3 := fun i hi j hj => by
    have := allN_sound (k i hi).2 j hj
    rw [Bool.not_eq_true'] at this
    exact bf this
  have bk : ∀ p < 15, ∀ q < 15, (p / 3 = q / 3 ↔ dig f p / 3 = dig f q / 3) := fun p hp q hq => by
    rw [bl p hp, bl q hq]
    refine ⟨fun h => by rw [h], fun h => ?_⟩
    rcases lt_trichotomy (p / 3) (q / 3) with h1 | h1 | h1
    · exact absurd h.symm (dj _ (by omega) _ h1)
    · exact h1
    · exact absurd h (dj _ (by omega) _ h1)
  refine ⟨fun p hp => ?_, bk, fun p hp q hq e => ?_⟩
  · have := bl p hp; have := blt (p / 3) (by omega); omega
  · have b := (bk p hp q hq).2 (by rw [e])
    obtain ⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, -⟩ := k (p / 3) (by omega)
    have h1 := bf h1
    have h2 := bf h2
    have h3 := bf h3
    have ep : p = 3 * (p / 3) + p % 3 := by omega
    have eq : q = 3 * (p / 3) + q % 3 := by omega
    have lp : p % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have lq : q % 3 < 3 := Nat.mod_lt _ (by norm_num)
    rw [ep, eq] at e ⊢
    generalize p % 3 = x at *
    generalize q % 3 = y at *
    interval_cases x <;> interval_cases y <;> first
      | rfl
      | exact absurd e h1
      | exact absurd e h2
      | exact absurd e h3
      | exact absurd e.symm h1
      | exact absurd e.symm h2
      | exact absurd e.symm h3

theorem Five.ren (F : Five G A np P) {f : ℕ → ℕ} (hf : Ren f) (ht : ∀ p < 15, isUn np p = isUn np (f p)) : Five G A np fun p => P (f p) :=
  ⟨F.nosq, fun p hp q hq h1 h2 => F.tri _ (hf.lt p hp) _ (hf.lt q hq) ((hf.block p hp q hq).1 h1) fun e => h2 (hf.inj p hp q hq e),
    fun p hp => by rw [ht p hp]; exact F.av _ (hf.lt p hp),
    fun p hp p' hp' q hq q' hq' h1 h2 h3 h4 h5 h6 => F.share _ (hf.lt p hp) _ (hf.lt p' hp') _ (hf.lt q hq) _ (hf.lt q' hq')
      ((hf.block p hp p' hp').1 h1) (fun e => h2 (hf.inj p hp p' hp' e)) ((hf.block q hq q' hq').1 h3) (fun e => h4 ((hf.block p hp q hq).2 e)) h5 h6⟩

theorem homS_sound {r' m' f : ℕ} (h : homS np r' m' r m f = true) (hF : Facts G r m P) :
    Ren (dig f) ∧ (∀ p < 15, isUn np p = isUn np (dig f p)) ∧ Facts G r' m' fun p => P (dig f p) := by
  rw [homS, Bool.and_eq_true] at h
  have R := homB_sound h.1
  have k := allN_sound h.2
  simp only [Bool.and_eq_true] at k
  refine ⟨R, fun p hp => ?_, fun p hp => ?_, fun p hp q hq hpq => ?_⟩
  · have := (k p hp).1.1.1
    revert this; cases isUn np p <;> cases isUn np (dig f p) <;> simp
  · obtain ⟨⟨⟨-, h1⟩, h2⟩, -⟩ := k p hp
    have h1 : dig r' p < 15 := Eq.mp Nat.blt_eq h1
    refine ⟨h1, ?_⟩
    rw [(hF.eq _ (R.lt p hp)).2, Eq.mp Nat.beq_eq h2, ← (hF.eq _ (R.lt _ h1)).2]
  · have key : ∀ p < 15, ∀ q < p + 1, adj m' p q = true → G.Adj (P (dig f p)) (P (dig f q)) := fun p hp q hq hpq => by
      have := allN_sound (k p hp).2 q hq
      rw [hpq, Bool.not_true, Bool.false_or] at this
      exact hF.at (R.lt p hp) (R.lt q (by omega)) this
    rcases Nat.lt_or_ge p q with h' | h'
    · exact (key q hq p (by omega) (by rw [adj_comm]; exact hpq)).symm
    · exact key p hp q (by omega) hpq

/-- State number `l` holds for the points `P`. -/
def Holds (G : SimpleGraph W) (A : Set W) (S : States) (l : ℕ) (P : ℕ → W) : Prop :=
  Five G A (S.get l).1 P ∧ Facts G (S.get l).2.1 (S.get l).2.2 P

/-- An independent set of available points that meets the five triangles, or one of the first 24 states after renumbering. -/
def Concl (G : SimpleGraph W) (A : Set W) (S : States) (np : ℕ) (P : ℕ → W) : Prop :=
  (∃ c : Set W, c ⊆ A ∧ (∀ a ∈ c, ∀ b ∈ c, ¬G.Adj a b) ∧ ∀ i < 5, ∃ p < 15, p / 3 = i ∧ P p ∈ c) ∨
    ∃ l < 24, (S.get l).1 = np ∧ ∃ f, Ren f ∧ Holds G A S l fun p => P (f p)

theorem Concl.ren {S : States} {f : ℕ → ℕ} (hf : Ren f) (h : Concl G A S np fun p => P (f p)) : Concl G A S np P := by
  rcases h with ⟨c, h1, h2, h3⟩ | ⟨l, hl, hn, g, hg, h⟩
  · refine Or.inl ⟨c, h1, h2, fun j hj => ?_⟩
    obtain ⟨q, hq, e⟩ := hf.surj (show 3 * j < 15 by omega)
    obtain ⟨p, hp, e1, e2⟩ := h3 (q / 3) (by omega)
    refine ⟨f p, hf.lt p hp, ?_, e2⟩
    rw [(hf.block p hp q hq).1 e1, e]; omega
  · exact Or.inr ⟨l, hl, hn, _, hf.comp hg, h⟩

variable {S : States} {i : ℕ}

theorem fin_sound (F : Five G A np P) (hF : Facts G r m P) (ih : ∀ l < i, ∀ P : ℕ → W, Holds G A S l P → Concl G A S (S.get l).1 P) {e : End}
    (h : fin S i np r m e = true) : Concl G A S np P := by
  have bf : ∀ {a b : ℕ}, Nat.beq a b = false → a ≠ b := fun h e => by rw [Eq.mpr Nat.beq_eq e] at h; exact Bool.noConfusion h
  have lt : ∀ {a b : ℕ}, Nat.blt a b = true → a < b := fun h => Eq.mp Nat.blt_eq h
  have same : ∀ {p q}, p < 15 → q < 15 → dig r p = dig r q → P p = P q := fun hp hq e => by rw [(hF.eq _ hp).2, e, ← (hF.eq _ hq).2]
  cases e with
  | loop p =>
    simp only [fin, Bool.and_eq_true] at h
    exact absurd (hF.at (lt h.1) (lt h.1) h.2) (G.loopless.irrefl _)
  | mis p q =>
    simp only [fin, Bool.and_eq_true, Nat.beq_eq] at h
    exact absurd (same (lt h.1.1.1) (lt h.1.1.2) h.1.2) (F.mis (lt h.1.1.1) (lt h.1.1.2) h.2)
  | shr p p' q q' =>
    simp only [fin, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
    exact (F.share p (lt h1) p' (lt h2) q (lt h3) q' (lt h4) h5 (bf h8) h6 (bf h7) (same (lt h1) (lt h3) h9) (same (lt h2) (lt h4) h10)).elim
  | ref l f =>
    simp only [fin, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨R, k1, k2⟩ := homS_sound h3 hF
    have := ih l (lt h1) _ ⟨by rw [h2]; exact F.ren R k1, k2⟩
    rw [h2] at this
    exact Concl.ren R this

theorem run_sound (F : Five G A np P) (ih : ∀ l < i, ∀ P : ℕ → W, Holds G A S l P → Concl G A S (S.get l).1 P) (st : List Quad) {e : End} (r m : ℕ)
    (hF : Facts G r m P) (h : run S i np st e r m = true) : Concl G A S np P := by
  induction st generalizing r m with
  | nil => exact fin_sound F hF ih h
  | cons q st ih2 =>
    obtain ⟨a, b, c, d⟩ := q
    simp only [run, isCycle, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h10⟩ := h
    have lt : ∀ {a b : ℕ}, Nat.blt a b = true → a < b := fun h => Eq.mp Nat.blt_eq h
    have hbd : P b ≠ P d := by
      rw [Bool.or_eq_true] at h9
      rcases h9 with h9 | h9
      · exact (hF.at (lt h2) (lt h4) h9).ne
      · exact F.mis (lt h2) (lt h4) h9
    have hac : P a = P c := by
      by_contra hac
      exact F.nosq _ _ _ _ hac hbd (hF.at (lt h1) (lt h2) h5) (hF.at (lt h3) (lt h2) h6).symm (hF.at (lt h3) (lt h4) h7) (hF.at (lt h1) (lt h4) h8).symm
    exact ih2 _ _ (hF.merge (lt h1) (lt h3) hac) h10

theorem nodeOK_sound (F : Five G A np P) (hF : Facts G r m P) (ih : ∀ l < i, ∀ P : ℕ → W, Holds G A S l P → Concl G A S (S.get l).1 P) {N : Node}
    (h : nodeOK S i np r m N = true) : Concl G A S np P := by
  have lt : ∀ {a b : ℕ}, Nat.blt a b = true → a < b := fun h => Eq.mp Nat.blt_eq h
  cases N with
  | asg t0 t1 t2 t3 t4 ch =>
    simp only [nodeOK, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, hc⟩ := h
    have T : ∀ {i t}, i < 5 → tp np i t = true → t < 15 ∧ t / 3 = i ∧ P t ∈ A := fun {i t} hi h => by
      simp only [tp, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h
      have ht : t < 15 := by omega
      refine ⟨ht, h.1, ?_⟩
      by_contra hn
      have := (F.av t ht).2 hn
      rw [h.2] at this; exact Bool.noConfusion this
    have T0 := T (by norm_num) h0
    have T1 := T (by norm_num) h1
    have T2 := T (by norm_num) h2
    have T3 := T (by norm_num) h3
    have T4 := T (by norm_num) h4
    -- a joined pair ends the search
    have pr : ∀ (L : List (ℕ × ℕ)) (ch : List (List Quad × End)), asgOK S i np r m L ch = true →
        ∀ q ∈ L, q.1 < 15 → q.2 < 15 → G.Adj (P q.1) (P q.2) → Concl G A S np P := by
      intro L
      induction L with
      | nil => intro _ _ q hq; simp at hq
      | cons q L ihL =>
        intro ch hch q' hq' l1 l2 ha
        cases ch with
        | nil => simp [asgOK] at hch
        | cons x ch =>
          obtain ⟨a, b⟩ := q
          obtain ⟨st, e⟩ := x
          simp only [asgOK, Bool.and_eq_true] at hch
          rcases List.mem_cons.1 hq' with rfl | hq'
          · exact run_sound F ih st _ _ (hF.set l1 l2 ha) hch.1
          · exact ihL ch hch.2 q' hq' l1 l2 ha
    have pr := pr _ ch hc
    by_cases ho : Concl G A S np P
    · exact ho
    have no : ∀ q ∈ [(t0, t1), (t0, t2), (t0, t3), (t0, t4), (t1, t2), (t1, t3), (t1, t4), (t2, t3), (t2, t4), (t3, t4)], q.1 < 15 → q.2 < 15 →
      ¬G.Adj (P q.1) (P q.2) := fun q hq l1 l2 ha => ho (pr q hq l1 l2 ha)
    refine Or.inl ⟨{P t0, P t1, P t2, P t3, P t4}, ?_, ?_, ?_⟩
    · rintro x (rfl | rfl | rfl | rfl | rfl)
      exacts [T0.2.2, T1.2.2, T2.2.2, T3.2.2, T4.2.2]
    · have n01 := no (t0, t1) (by simp) T0.1 T1.1
      have n02 := no (t0, t2) (by simp) T0.1 T2.1
      have n03 := no (t0, t3) (by simp) T0.1 T3.1
      have n04 := no (t0, t4) (by simp) T0.1 T4.1
      have n12 := no (t1, t2) (by simp) T1.1 T2.1
      have n13 := no (t1, t3) (by simp) T1.1 T3.1
      have n14 := no (t1, t4) (by simp) T1.1 T4.1
      have n23 := no (t2, t3) (by simp) T2.1 T3.1
      have n24 := no (t2, t4) (by simp) T2.1 T4.1
      have n34 := no (t3, t4) (by simp) T3.1 T4.1
      rintro x (rfl | rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl | rfl) h <;>
        first
          | exact G.loopless.irrefl _ h
          | exact n01 h
          | exact n02 h
          | exact n03 h
          | exact n04 h
          | exact n12 h
          | exact n13 h
          | exact n14 h
          | exact n23 h
          | exact n24 h
          | exact n34 h
          | exact n01 h.symm
          | exact n02 h.symm
          | exact n03 h.symm
          | exact n04 h.symm
          | exact n12 h.symm
          | exact n13 h.symm
          | exact n14 h.symm
          | exact n23 h.symm
          | exact n24 h.symm
          | exact n34 h.symm
    · intro i hi
      interval_cases i
      exacts [⟨t0, T0.1, T0.2.1, by simp⟩, ⟨t1, T1.1, T1.2.1, by simp⟩, ⟨t2, T2.1, T2.2.1, by simp⟩, ⟨t3, T3.1, T3.2.1, by simp⟩, ⟨t4, T4.1, T4.2.1, by simp⟩]
  | spl a b c d c1 c2 =>
    obtain ⟨s1, e1⟩ := c1
    obtain ⟨s2, e2⟩ := c2
    simp only [nodeOK, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
    by_cases hac : P a = P c
    · exact run_sound F ih s1 _ _ (hF.merge (lt h1) (lt h3) hac) h9
    by_cases hbd : P b = P d
    · exact run_sound F ih s2 _ _ (hF.merge (lt h2) (lt h4) hbd) h10
    exact (F.nosq _ _ _ _ hac hbd (hF.at (lt h1) (lt h2) h5) (hF.at (lt h3) (lt h2) h6).symm (hF.at (lt h3) (lt h4) h7) (hF.at (lt h1) (lt h4) h8).symm).elim

theorem nodesOK_sound {j : ℕ} {L : List Node} (h : nodesOK S j L = true) (ih : ∀ l < j, ∀ P : ℕ → W, Holds G A S l P → Concl G A S (S.get l).1 P) :
    ∀ l < j + L.length, ∀ P : ℕ → W, Holds G A S l P → Concl G A S (S.get l).1 P := by
  induction L generalizing j with
  | nil => simpa using ih
  | cons N L ihL =>
    rw [nodesOK, Bool.and_eq_true] at h
    have step : ∀ l < j + 1, ∀ P : ℕ → W, Holds G A S l P → Concl G A S (S.get l).1 P := by
      intro l hl P hP
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h' | rfl
      · exact ih l h' P hP
      · have h1 := h.1
        rw [Bool.and_eq_true] at h1
        exact nodeOK_sound hP.1 hP.2 ih h1.2
    have := ihL h.2 step
    rw [List.length_cons]
    intro l hl; exact this l (by omega)

end sound

end TwoTerminals
