import EightPairs.Main
import EightPairs.ExampleData

/-! # Controls: the cases of the search exist, one of them refuted here, and a condition that cannot be left out -/

open OneCut

namespace EightPairs.Examples

/-! ### Graphs from tables -/

def tab (X : List ℕ) (i j : ℕ) : Bool := (X.getD i 0).testBit j

/-- The graph on `k` vertices, numbers `o`, `o + 1`, ... of the table. -/
def gr (X : List ℕ) (k o : ℕ) : SimpleGraph (Fin k) where
  Adj i j := i ≠ j ∧ (tab X (o + i) (o + j) = true ∨ tab X (o + j) (o + i) = true)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (X : List ℕ) (k o : ℕ) : DecidableRel (gr X k o).Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

instance {N P : Type} [DecidableEq N] (R : SimpleGraph N) (G : SimpleGraph P) (h : P → N) [DecidableRel R.Adj] [DecidableRel G.Adj] :
    DecidableRel (joined R G h).Adj := fun p q =>
  match p, q with
  | .inl a, .inl b => inferInstanceAs (Decidable (R.Adj a b))
  | .inr v, .inr w => inferInstanceAs (Decidable (G.Adj v w))
  | .inl a, .inr v => inferInstanceAs (Decidable (h v = a))
  | .inr v, .inl a => inferInstanceAs (Decidable (h v = a))

instance {W : Type} (X : SimpleGraph W) [DecidableRel X.Adj] (x y z : W) : Decidable (Zero X x y z) := inferInstanceAs (Decidable (_ ∨ _))

def fn (l : List ℕ) (n k : ℕ) [NeZero n] (v : Fin k) : Fin n := Fin.ofNat n (l.getD v 0)

/-- Row `v` of the outside graph, bits `0` to `15`. -/
def row (X : List ℕ) (n v : ℕ) : ℕ := X.getD (n + v) 0 / 2 ^ n

/-! ### No independent choice -/

/-- Every choice of one element from each list meets a neighbour of an earlier one (or a forbidden bit of `ban`). -/
def noHit (r : ℕ → ℕ) : List (List ℕ) → ℕ → Bool
  | [], _ => false
  | s :: l, ban => s.all fun a => ban.testBit a || noHit r l (ban ||| r a)

theorem noHit_sound {r : ℕ → ℕ} {T : Set ℕ} (iT : ∀ a ∈ T, ∀ b ∈ T, (r a).testBit b = false) :
    ∀ (L : List (List ℕ)) (ban : ℕ), noHit r L ban = true → (∀ a ∈ T, ban.testBit a = false) → ¬∀ s ∈ L, ∃ a ∈ s, a ∈ T
  | [], _, h, _, _ => by simp [noHit] at h
  | s :: l, ban, h, hb, H => by
    obtain ⟨a, ha, haT⟩ := H s List.mem_cons_self
    have h1 := List.all_eq_true.1 h a ha
    rw [hb a haT, Bool.false_or] at h1
    exact noHit_sound iT l _ h1 (fun b hbT => by rw [Nat.testBit_or, hb b hbT, iT a haT b hbT]; rfl) fun s hs => H s (List.mem_cons_of_mem _ hs)

/-- The pairs with other normals than `s`, `t`. -/
def pairsBut (H M : List ℕ) (s t : ℕ) : List (List ℕ) :=
  ((List.range 16).filter fun v => H.getD v 0 != s && H.getD v 0 != t).map fun v => [v, M.getD v 0]

/-- The triangles of the first `n` vertices. -/
def tris (X : List ℕ) (n : ℕ) : List (List ℕ) :=
  (List.range n).flatMap fun a => ((List.range n).filter fun b => tab X a b && b.blt a).flatMap fun b =>
    ((List.range n).filter fun c => tab X a c && tab X b c && c.blt b).map fun c => [a, b, c]

/-- What is computed for one table: `good` = `Case`, without the condition on two different normals if `near`. -/
structure Computed (X H M C : List ℕ) (n : ℕ) [NeZero n] : Prop where
  tri : ∀ a b : Fin 16, (gr X 16 n).Adj a b → ∀ c, (gr X 16 n).Adj b c → ¬(gr X 16 n).Adj c a
  adj : ∀ v, (gr X 16 n).Adj v (fn M 16 16 v)
  inv : ∀ v, fn M 16 16 (fn M 16 16 v) = v
  normal : ∀ v, fn H n 16 (fn M 16 16 v) = fn H n 16 v
  square : ∀ a b, (joined (gr X n 0) (gr X 16 n) (fn H n 16)).Adj a b → ∀ c, (joined (gr X n 0) (gr X 16 n) (fn H n 16)).Adj b c → a ≠ c →
    ∀ d, (joined (gr X n 0) (gr X 16 n) (fn H n 16)).Adj c d → b ≠ d → ¬(joined (gr X n 0) (gr X 16 n) (fn H n 16)).Adj d a
  degree : ∀ p, 3 ≤ (Finset.univ.filter fun q => (joined (gr X n 0) (gr X 16 n) (fn H n 16)).Adj p q).card
  bases : 3 ≤ (((tris X n).take 3).map fun l => (l.map (Fin.ofNat n)).toFinset).toFinset.card
  bases' : ∀ l ∈ (tris X n).take 3, ∃ a b c : Fin n, (gr X n 0).Adj a b ∧ (gr X n 0).Adj a c ∧ (gr X n 0).Adj b c ∧
    (l.map (Fin.ofNat n)).toFinset = {a, b, c}
  terminal : ∀ a, (∃ b, (gr X n 0).Adj a b ∧ ∃ c, (gr X n 0).Adj a c ∧ (gr X n 0).Adj b c) ∨ ∃ v, fn H n 16 v = a
  one : ∀ a : Fin n, tab C a a = true ∧ (∀ b : Fin n, tab C a b = true → ∀ c : Fin n, tab C a c = true → ¬(gr X n 0).Adj b c) ∧
    ∀ b c : Fin n, (gr X n 0).Adj b c → ∀ d : Fin n, (gr X n 0).Adj b d → (gr X n 0).Adj c d →
      tab C a b = true ∨ tab C a c = true ∨ tab C a d = true

/-- Computed for one pair of normals: no independent representatives, or never both 1. -/
def unserved (X H M : List ℕ) (n v w : ℕ) : Bool := noHit (row X n) (pairsBut H M (H.getD v 0) (H.getD w 0)) 0
def unpaired (X H : List ℕ) (n v w : ℕ) : Bool := noHit (fun a => X.getD a 0) ([H.getD v 0] :: [H.getD w 0] :: tris X n) 0

section
variable {X H M C : List ℕ} {n : ℕ} [NeZero n]

theorem unserved_sound (rows : ∀ v w : Fin 16, (row X n v).testBit w = true → (gr X 16 n).Adj v w) (small : ∀ v : Fin 16, M.getD v 0 < 16)
    (inj : ∀ v w : Fin 16, H.getD v 0 ≠ H.getD w 0 → fn H n 16 v ≠ fn H n 16 w) {s t : Fin 16} (hs : unserved X H M n s t = true) :
    ¬Served (gr X 16 n) (fn M 16 16) (fn H n 16) (fn H n 16 s) (fn H n 16 t) := by
  rintro ⟨T, iT, hT⟩
  refine noHit_sound (T := {a | ∃ h : a < 16, (⟨a, h⟩ : Fin 16) ∈ T}) ?_ _ _ hs (fun _ _ => Nat.zero_testBit _) fun l hl => ?_
  · rintro a ⟨ha, h1⟩ b ⟨hb, h2⟩
    exact Bool.eq_false_iff.2 fun h => iT _ h1 _ h2 (rows ⟨a, ha⟩ ⟨b, hb⟩ h)
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hl
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hv
    have h1 := List.mem_range.1 h1
    simp only [Bool.and_eq_true, bne_iff_ne] at h2
    have em : fn M 16 16 ⟨v, h1⟩ = ⟨M.getD v 0, small ⟨v, h1⟩⟩ := Fin.ext (Nat.mod_eq_of_lt (small ⟨v, h1⟩))
    rcases hT ⟨v, h1⟩ (inj ⟨v, h1⟩ s h2.1) (inj ⟨v, h1⟩ t h2.2) with h | h
    · exact ⟨v, by simp, h1, h⟩
    · exact ⟨M.getD v 0, by simp, small ⟨v, h1⟩, em ▸ h⟩

theorem unpaired_sound (rows : ∀ a b : Fin n, (X.getD a 0).testBit b = true → (gr X n 0).Adj a b) (small : ∀ v : Fin 16, H.getD v 0 < n)
    (tri : ∀ l ∈ tris X n, ∃ a b c : Fin n, l = [a.1, b.1, c.1] ∧ (gr X n 0).Adj a b ∧ (gr X n 0).Adj a c ∧ (gr X n 0).Adj b c)
    {v w : Fin 16} (hs : unpaired X H n v w = true) {c : Set (Fin n)} (hc : Colours (gr X n 0) c) : ¬(fn H n 16 v ∈ c ∧ fn H n 16 w ∈ c) := by
  rintro ⟨h1, h2⟩
  have em : ∀ v : Fin 16, fn H n 16 v = ⟨H.getD v 0, small v⟩ := fun v => Fin.ext (Nat.mod_eq_of_lt (small v))
  refine noHit_sound (T := {a | ∃ h : a < n, (⟨a, h⟩ : Fin n) ∈ c}) ?_ _ _ hs (fun _ _ => Nat.zero_testBit _) fun l hl => ?_
  · rintro a ⟨ha, h1⟩ b ⟨hb, h2⟩
    exact Bool.eq_false_iff.2 fun h => hc.indep _ h1 _ h2 (rows ⟨a, ha⟩ ⟨b, hb⟩ h)
  · rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨_, by simp, small v, em v ▸ h1⟩
    rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨_, by simp, small w, em w ▸ h2⟩
    obtain ⟨p, q, r, rfl, a1, a2, a3⟩ := tri l hl
    rcases hc.hits p q r a1 a2 a3 with h | h | h
    exacts [⟨p, by simp, p.2, h⟩, ⟨q, by simp, q.2, h⟩, ⟨r, by simp, r.2, h⟩]

theorem Computed.noSq (D : Computed X H M C n) : NoSquare (joined (gr X n 0) (gr X 16 n) (fn H n 16)) :=
  fun a b c d h1 h2 h3 h4 h5 => D.square a b h3 c h4 h1 d h5 h2

theorem Computed.deg (D : Computed X H M C n) (p) : 3 ≤ {q | (joined (gr X n 0) (gr X 16 n) (fn H n 16)).Adj p q}.ncard := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]; exact D.degree p

theorem Computed.three (D : Computed X H M C n) : 3 ≤ {t : Finset (Fin n) | (gr X n 0).IsNClique 3 t}.ncard := by
  refine D.bases.trans ?_
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun t ht => ?_) (Set.toFinite _)
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (Finset.mem_coe.1 ht))
  obtain ⟨a, b, c, h1, h2, h3, e⟩ := D.bases' l hl
  exact SimpleGraph.is3Clique_iff.2 ⟨a, b, c, h1, h2, h3, e⟩

theorem Computed.term (D : Computed X H M C n) (a) : InTriangle (gr X n 0) a ∨ ∃ v, fn H n 16 v = a :=
  (D.terminal a).imp_left fun ⟨b, h1, c, h2, h3⟩ => ⟨b, c, h1, h2, h3⟩

theorem Computed.ones (D : Computed X H M C n) (a : Fin n) : ∃ c, Colours (gr X n 0) c ∧ a ∈ c :=
  ⟨{b | tab C a b = true}, ⟨fun b hb c hc => (D.one a).2.1 b hb c hc, fun b c d h1 h2 h3 => (D.one a).2.2 b c h1 d h2 h3⟩, (D.one a).1⟩

/-- All conditions of `Case` but `blocked`. -/
theorem Computed.case (D : Computed X H M C n)
    (hb : ∀ c, Colours (gr X n 0) c → ∀ v w, fn H n 16 v ∈ c → fn H n 16 w ∈ c → ¬Served (gr X 16 n) (fn M 16 16) (fn H n 16) (fn H n 16 v) (fn H n 16 w)) :
    Case (gr X n 0) (gr X 16 n) (fn M 16 16) (fn H n 16) where
  tri := fun a b c h1 h2 => D.tri a b h1 c h2
  adj := D.adj
  inv := D.inv
  normal := D.normal
  square := D.noSq
  degree := D.deg
  bases := D.three
  terminal := D.term
  one := D.ones
  blocked := hb

end

/-! ### A case of the search -/

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
theorem good_computed : Computed goodX goodH goodM goodC 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem good_rows : (∀ v w : Fin 16, (row goodX 12 v).testBit w = true → (gr goodX 16 12).Adj v w) ∧ (∀ v : Fin 16, goodM.getD v 0 < 16) ∧
    (∀ v w : Fin 16, goodH.getD v 0 ≠ goodH.getD w 0 → fn goodH 12 16 v ≠ fn goodH 12 16 w) ∧
    (∀ a b : Fin 12, (goodX.getD a 0).testBit b = true → (gr goodX 12 0).Adj a b) ∧ (∀ v : Fin 16, goodH.getD v 0 < 12) ∧
    (∀ l ∈ tris goodX 12, ∃ a b c : Fin 12, l = [a.1, b.1, c.1] ∧ (gr goodX 12 0).Adj a b ∧ (gr goodX 12 0).Adj a c ∧ (gr goodX 12 0).Adj b c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem good_blocked : ∀ v w : Fin 16, unserved goodX goodH goodM 12 v w = true ∨ unpaired goodX goodH 12 v w = true := by decide +kernel

/-- The order of the first generator, computed. -/
theorem good_order : InOrder (gr goodX 16 12) := by
  have key : ∀ i : Fin 16, (Finset.univ.filter fun u => u ≤ i ∧ (gr goodX 16 12).Adj i u).card ≤ 3 ∧ ∀ j ≤ i,
      (Finset.univ.filter fun u => u ≤ i ∧ (gr goodX 16 12).Adj i u).card ≤ (Finset.univ.filter fun u => u ≤ i ∧ (gr goodX 16 12).Adj j u).card := by
    decide +kernel
  intro i
  simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  exact key i

/-- **The search has cases**: `NoSigns` is not empty talk.  Twelve known rays and sixteen outside (one of the twelve graphs with 28 rays in the
table of section 4). -/
theorem good_case : InOrder (gr goodX 16 12) ∧ Built (core (gr goodX 12 0)) ∧
    Case (gr goodX 12 0) (gr goodX 16 12) (fn goodM 16 16) (fn goodH 12 16) := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := good_rows
  have D := good_computed.case fun c hc v w hv hw hs => by
    rcases good_blocked v w with h | h
    · exact unserved_sound r1 r2 r3 h hs
    · exact unpaired_sound r4 r5 r6 h hc ⟨hv, hw⟩
  exact ⟨good_order, built_core D.known_part.1, D⟩

set_option synthInstance.maxHeartbeats 200000 in
/-- **This case is refuted by five equations**, all of them between known rays. -/
theorem good_refuted : ¬SignsFit (joined (gr goodX 12 0) (gr goodX 16 12) (fn goodH 12 16)) := by
  rintro ⟨s, sy, H⟩
  have e1 := (H (.inl 1) (.inl 0) (.inl 2) (.inl 11) (.inl 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e2 := (H (.inl 1) (.inl 0) (.inl 2) (.inl 11) (.inl 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e3 := (((H (.inl 6) (.inl 5) (.inl 1) (.inl 9) (.inl 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).1 (by decide +kernel)).2 (by decide +kernel)).2
  have e4 := (H (.inl 6) (.inl 1) (.inl 5) (.inl 9) (.inl 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e5 := (((H (.inl 7) (.inl 8) (.inl 3) (.inl 6) (.inl 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).1 (by decide +kernel)).2 (by decide +kernel)).2
  rw [sy (.inl 7) (.inl 0)] at e1
  rw [sy (.inl 9) (.inl 0)] at e2 e3
  rw [sy (.inl 7) (.inl 6)] at e4
  rw [sy (.inl 6) (.inl 0)] at e5
  revert e1 e2 e3 e4 e5
  generalize s (.inl 11) (.inl 1) = b1
  generalize s (.inl 7) (.inl 1) = b2
  generalize s (.inl 11) (.inl 0) = b3
  generalize s (.inl 0) (.inl 7) = b4
  generalize s (.inl 9) (.inl 1) = b5
  generalize s (.inl 0) (.inl 9) = b6
  generalize s (.inl 9) (.inl 6) = b7
  generalize s (.inl 0) (.inl 6) = b8
  generalize s (.inl 6) (.inl 7) = b9
  revert b1 b2 b3 b4 b5 b6 b7 b8 b9
  decide +kernel

/-! ### The condition on two normals is needed -/

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
theorem near_computed : Computed nearX nearH nearM nearC 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem near_rows : (∀ v w : Fin 16, (row nearX 8 v).testBit w = true → (gr nearX 16 8).Adj v w) ∧ (∀ v : Fin 16, nearM.getD v 0 < 16) ∧
    (∀ v w : Fin 16, nearH.getD v 0 ≠ nearH.getD w 0 → fn nearH 8 16 v ≠ fn nearH 8 16 w) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem near_class : ∀ v : Fin 16, unserved nearX nearH nearM 8 v v = true := by decide +kernel

/-- Number of a vertex in the table. -/
def idx (n k : ℕ) : Fin n ⊕ Fin k → ℕ
  | .inl a => a
  | .inr v => n + v

/-- The conditions of `SignsFit`, computed. -/
def fits (X S : List ℕ) (N : ℕ) : Bool :=
  let z := fun x y a => tab X x a || tab X y a
  let r := List.range N
  r.all fun a => r.all fun b => !tab X a b || r.all fun c => !(tab X a c && tab X b c) ||
    r.all fun x => (x.beq a || x.beq b || x.beq c) || r.all fun y => (y.beq a || y.beq b || y.beq c || x.beq y) || !z x y c ||
      ((!z x y b || (if tab X x y then z x y a else !z x y a && ((tab S x a ^^ tab S y a) == tab S x y))) &&
        (z x y a || z x y b || !tab X x y || ((tab S x a ^^ tab S y a) != (tab S x b ^^ tab S y b))))

theorem near_fits : fits nearX nearS 24 = true := by decide +kernel

theorem fits_sound {W : Type} {G : SimpleGraph W} {X S : List ℕ} {N : ℕ} {f : W → ℕ} (hf : Function.Injective f) (lt : ∀ p, f p < N)
    (J : ∀ p q, G.Adj p q ↔ tab X (f p) (f q) = true) (sy : ∀ p q, tab S (f p) (f q) = tab S (f q) (f p)) (h : fits X S N = true) : SignsFit G := by
  refine ⟨fun p q => tab S (f p) (f q), sy, fun a b c x y ab ac bc xa xb xc ya yb yc xy hc => ?_⟩
  have m : ∀ p, f p ∈ List.range N := fun p => List.mem_range.2 (lt p)
  have ne : ∀ {p q}, p ≠ q → (f p).beq (f q) = false := fun h => Bool.eq_false_iff.2 fun e => h (hf (Nat.eq_of_beq_eq_true e))
  have z : ∀ p, Zero G x y p ↔ (tab X (f x) (f p) || tab X (f y) (f p)) = true := fun p => by rw [Zero, J, J, Bool.or_eq_true]
  have h := List.all_eq_true.1 (List.all_eq_true.1 h _ (m a)) _ (m b)
  rw [(J a b).1 ab, Bool.not_true, Bool.false_or] at h
  have h := List.all_eq_true.1 h _ (m c)
  rw [(J a c).1 ac, (J b c).1 bc, Bool.and_true, Bool.not_true, Bool.false_or] at h
  have h := List.all_eq_true.1 h _ (m x)
  rw [ne xa, ne xb, ne xc, Bool.or_false, Bool.or_false, Bool.false_or] at h
  have h := List.all_eq_true.1 h _ (m y)
  dsimp only at h
  rw [ne ya, ne yb, ne yc, ne xy, (z c).1 hc] at h
  rw [z a, z b, J x y]; dsimp only
  revert h
  generalize (tab X (f x) (f a) || tab X (f y) (f a)) = p
  generalize (tab X (f x) (f b) || tab X (f y) (f b)) = q
  generalize tab X (f x) (f y) = r
  generalize (tab S (f x) (f a) ^^ tab S (f y) (f a)) = t
  generalize (tab S (f x) (f b) ^^ tab S (f y) (f b)) = u
  generalize tab S (f x) (f y) = v
  cases p <;> cases q <;> cases r <;> cases t <;> cases u <;> cases v <;> decide

/-- **The condition on two different normals cannot be left out**: eight known rays and sixteen outside, all conditions of a case except that
the condition `blocked` is only asked for one normal at a time; signs that fit do exist. -/
theorem two_normals_needed : ∃ (R : SimpleGraph (Fin 8)) (G : SimpleGraph (Fin 16)) (mu : Fin 16 → Fin 16) (h : Fin 16 → Fin 8),
    (∀ a b c, G.Adj a b → G.Adj b c → ¬G.Adj c a) ∧ (∀ v, G.Adj v (mu v) ∧ mu (mu v) = v ∧ h (mu v) = h v) ∧
    NoSquare (joined R G h) ∧ (∀ p, 3 ≤ {q | (joined R G h).Adj p q}.ncard) ∧ 3 ≤ {t : Finset (Fin 8) | R.IsNClique 3 t}.ncard ∧
    (∀ a, InTriangle R a ∨ ∃ v, h v = a) ∧ (∀ a, ∃ c, Colours R c ∧ a ∈ c) ∧ (∀ v, ¬Served G mu h (h v) (h v)) ∧ SignsFit (joined R G h) := by
  have D := near_computed
  obtain ⟨r1, r2, r3⟩ := near_rows
  refine ⟨gr nearX 8 0, gr nearX 16 8, fn nearM 16 16, fn nearH 8 16, fun a b c h1 h2 => D.tri a b h1 c h2, fun v => ⟨D.adj v, D.inv v, D.normal v⟩,
    D.noSq, D.deg, D.three, D.term, D.ones, fun v => unserved_sound r1 r2 r3 (near_class v),
    fits_sound (f := idx 8 16) (N := 24) ?_ ?_ ?_ ?_ near_fits⟩
  · have : ∀ p q : Fin 8 ⊕ Fin 16, idx 8 16 p = idx 8 16 q → p = q := by decide +kernel
    exact fun p q => this p q
  all_goals decide +kernel

end EightPairs.Examples
