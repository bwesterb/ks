import EndPrices.General
import BowTies.System36

/-!
# Controls

Two graphs on 29 vertices whose triangles are three loose ones and four bow-ties (found by a local
search, `find.py`, `find2.py`):

* `with_rule`: no ring of four and (1) for every extra pair, with 35 extra pairs.  So the hypotheses of
  `bowties_graph` can be met, and by counting alone the bound 38 cannot be brought below 35.
* `without_rule`: no ring of four, but not (1), with 39 extra pairs.  So the bound 38 needs (1), which
  comes from "no colouring" (rule 2: at least four bases are left).
* `general_36`: the form for any numbers of bases per ray, in a known system on 36 rays.
-/

namespace EndPrices.Examples

open Classical TriangleRules EndPrices
open SharedWinner (basesAt Shared)
open ThreeLoose (numExtra)

/-- Bit `j` of row `i`: the vertices `i` and `j` are joined. -/
def adjB (rows : List ℕ) (i j : Fin 29) : Bool := (rows.getD i.val 0).testBit j.val

/-- Joined, without a common neighbour. -/
def partB (rows : List ℕ) (v u : Fin 29) : Bool :=
  adjB rows v u && (List.finRange 29).all fun w => !(adjB rows v w && adjB rows u w)

/-- Three loose triangles and four bow-ties. -/
def tris : List (Fin 29 × Fin 29 × Fin 29) :=
  [(0, 1, 2), (3, 4, 5), (6, 7, 8), (9, 10, 11), (9, 12, 13), (14, 15, 16), (14, 17, 18),
   (19, 20, 21), (19, 22, 23), (24, 25, 26), (24, 27, 28)]

def set3 (t : Fin 29 × Fin 29 × Fin 29) : Finset (Fin 29) := {t.1, t.2.1, t.2.2}

/-- The four centres. -/
def centre (v : Fin 29) : Bool := v == 9 || v == 14 || v == 19 || v == 24

/-- What the kernel checks of a table of rows. -/
structure Good (rows : List ℕ) : Prop where
  symm : ∀ i j, adjB rows i j = adjB rows j i
  irrefl : ∀ i, adjB rows i i = false
  square : ∀ a b, a ≠ b → ∀ c, adjB rows a c = true → adjB rows b c = true →
    ∀ d, adjB rows a d = true → adjB rows b d = true → c = d
  tri : ∀ a b, adjB rows a b = true → ∀ c, adjB rows a c = true → adjB rows b c = true →
    set3 (a, b, c) ∈ tris.map set3
  tris_ok : ∀ t ∈ tris, adjB rows t.1 t.2.1 = true ∧ adjB rows t.1 t.2.2 = true ∧
    adjB rows t.2.1 t.2.2 = true

/-- All numbers below 29. -/
def fins : List (Fin 29) := List.finRange 29

def squareB (rows : List ℕ) : Bool :=
  fins.all fun a => fins.all fun c => !adjB rows a c || fins.all fun d => d == c || !adjB rows a d ||
    fins.all fun b => b == a || !(adjB rows b c && adjB rows b d)

def triB (rows : List ℕ) : Bool :=
  fins.all fun a => fins.all fun b => !adjB rows a b || fins.all fun c =>
    !(adjB rows a c && adjB rows b c) || (tris.map set3).contains (set3 (a, b, c))

theorem good_of {rows : List ℕ} (h1 : (fins.all fun i => fins.all fun j => adjB rows i j == adjB rows j i) = true)
    (h2 : (fins.all fun i => !adjB rows i i) = true) (h3 : squareB rows = true) (h4 : triB rows = true)
    (h5 : (tris.all fun t => adjB rows t.1 t.2.1 && adjB rows t.1 t.2.2 && adjB rows t.2.1 t.2.2) = true) :
    Good rows := by
  have F : ∀ {p : Fin 29 → Bool}, fins.all p = true → ∀ i, p i = true := fun h i =>
    List.all_eq_true.1 h i (List.mem_finRange i)
  refine ⟨fun i j => by simpa using F (F h1 i) j, fun i => by simpa using F h2 i, ?_, ?_, ?_⟩
  · intro a b hab c ac bc d ad bd
    have := F (F h3 a) c
    rw [ac] at this
    have := F (p := fun d => d == c || !adjB rows a d ||
      fins.all fun b => b == a || !(adjB rows b c && adjB rows b d)) (by simpa using this) d
    rw [ad] at this
    by_contra hcd
    have hdc : (d == c) = false := by simpa using fun e => hcd (Eq.symm e)
    rw [hdc] at this
    have := F (p := fun b => b == a || !(adjB rows b c && adjB rows b d)) (by simpa using this) b
    rw [bc, bd] at this
    simp at this
    exact hab this.symm
  · intro a b ab c ac bc
    have := F (F h4 a) b
    rw [ab] at this
    have := F (p := fun c => !(adjB rows a c && adjB rows b c) || (tris.map set3).contains (set3 (a, b, c)))
      (by simpa using this) c
    rw [ac, bc] at this
    simpa using this
  · intro t ht
    have := List.all_eq_true.1 h5 t ht
    simpa [and_assoc] using this

/-- The graph of a table. -/
def graph (rows : List ℕ) (h : Good rows) : SimpleGraph (Fin 29) where
  Adj i j := adjB rows i j = true
  symm := ⟨fun i j e => by rw [h.symm]; exact e⟩
  loopless := ⟨fun i e => by rw [h.irrefl] at e; exact absurd e (by simp)⟩

theorem num_ok : ∀ v : Fin 29, ((tris.map set3).toFinset.filter (v ∈ ·)).card = if centre v then 2 else 1 := by
  intro v
  have h1 : (tris.map set3).Nodup := by decide +kernel
  have h2 : ∀ v : Fin 29, ((tris.map set3).filter fun t => decide (v ∈ t)).length =
      if centre v then 2 else 1 := by decide +kernel
  rw [← h2 v, ← List.toFinset_card_of_nodup (h1.filter _), List.toFinset_filter]
  congr 1
  ext t
  simp

theorem dd_ok : ∀ t ∈ tris.map set3, (t.filter fun u => centre u = true).card ≤ 1 := by
  have h : (tris.all fun t => decide (((set3 t).filter fun u => centre u = true).card ≤ 1)) = true := by
    decide +kernel
  intro t ht
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
  simpa using List.all_eq_true.1 h p hp

section
variable {rows : List ℕ} (h : Good rows)

theorem noSquare : NoSquare (graph rows h) := fun a b c d hab hcd ac ad bc bd =>
  hcd (h.square a b hab c ac bc d ad bd)

theorem partner_eq (v u : Fin 29) : Partner (graph rows h) v u ↔ partB rows v u = true := by
  unfold Partner partB graph
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.not_eq_true', Bool.and_eq_false_iff, not_exists, not_and, Bool.not_eq_true]
  refine and_congr_right fun _ => forall_congr' fun w => ?_
  cases adjB rows v w <;> cases adjB rows u w <;> simp

theorem bases_eq : bases (graph rows h) = (tris.map set3).toFinset := by
  ext t
  rw [mem_bases, List.mem_toFinset]
  constructor
  · intro ht
    obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
    exact h.tri a b h1 c h2 h3
  · intro ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
    obtain ⟨h1, h2, h3⟩ := h.tris_ok p hp
    exact SimpleGraph.is3Clique_iff.2 ⟨p.1, p.2.1, p.2.2, h1, h2, h3, rfl⟩

theorem card_bases : (bases (graph rows h)).card = 11 := by
  rw [bases_eq]
  exact (by decide +kernel : (tris.map set3).toFinset.card = 11)

theorem numBases_eq' (v : Fin 29) : numBases (graph rows h) v = if centre v then 2 else 1 := by
  have e : numBases (graph rows h) v = ((tris.map set3).toFinset.filter (v ∈ ·)).card := by
    unfold numBases basesAt
    rw [bases_eq]
    congr!
  rw [e]
  exact num_ok v

theorem shared_eq (v : Fin 29) : IsShared (graph rows h) v ↔ centre v = true := by
  have := numBases_eq' h v
  unfold numBases at this
  unfold IsShared Shared
  rw [this]
  cases centre v <;> simp

theorem flat : Flat (graph rows h) := by
  intro v
  rw [numBases_eq']
  cases centre v <;> simp

/-- `m`, `q`, `z` and `k` from the table. -/
def mB (rows : List ℕ) (v : Fin 29) : ℕ := (Finset.univ.filter fun u => partB rows v u = true).card
def kB (rows : List ℕ) (v : Fin 29) : ℕ :=
  (Finset.univ.filter fun u => (adjB rows v u && !partB rows v u && centre u) = true).card + mB rows v +
    (Finset.univ.filter fun u => (partB rows v u && centre u) = true).card

theorem mm_eq (v : Fin 29) : mm (graph rows h) v = mB rows v := by
  unfold mm partners mB
  congr 1
  ext u
  simp [partner_eq]

theorem kk_eq (v : Fin 29) : kk (graph rows h) v = kB rows v := by
  unfold kk kB
  rw [mm_eq]
  congr 1
  · congr 1
    unfold zz mates
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, partner_eq, shared_eq, Bool.and_eq_true,
      Bool.not_eq_true', Bool.not_eq_true]
    rfl
  · unfold qq partners
    congr 1
    ext u
    simp [partner_eq, shared_eq]

theorem numExtra_eq : 2 * numExtra (graph rows h) = ∑ v, mB rows v := by
  rw [← sum_mm]
  exact Finset.sum_congr rfl fun v _ => mm_eq h v

theorem dd_one : ∀ t ∈ bases (graph rows h), dd (graph rows h) t ≤ 1 := by
  intro t ht
  rw [bases_eq, List.mem_toFinset] at ht
  have : dd (graph rows h) t = (t.filter fun u => centre u = true).card := by
    unfold dd
    congr 1
    ext u
    simp [shared_eq]
  rw [this]
  exact dd_ok t ht

end

/-- 35 extra pairs, with (1). -/
def rows35 : List ℕ := [67108942, 266245, 272631811, 24625, 34078760, 134220056, 8454529, 33817920, 1052896, 16792576, 526976, 132644, 41730, 2101768, 4685832, 33640448, 270581824, 67389440, 134365314, 15729680, 69730560, 1646592, 8929284, 21495872, 511705600, 83918992, 51511297, 285474848, 151060484]

/-- 39 extra pairs, without (1). -/
def rows39 : List ℕ := [136445958, 8454213, 33556499, 8527920, 268468268, 2098264, 4514, 134252864, 34209984, 4209664, 16796192, 1050244, 67379776, 134287880, 492544, 71385232, 1105922, 278793, 268587008, 15728896, 271124480, 68681761, 8946176, 21495818, 511706112, 83886340, 52465664, 285220993, 152305680]

theorem good35 : Good rows35 := good_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

theorem good39 : Good rows39 := good_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

/-- **The hypotheses can be met**, with 35 extra pairs. -/
theorem with_rule : ∃ G : SimpleGraph (Fin 29), NoSquare G ∧ Flat G ∧ (bases G).card = 11 ∧
    (∀ t ∈ bases G, dd G t ≤ 1) ∧
    (∀ v u, Partner G v u → kk G v + kk G u + 4 ≤ (bases G).card) ∧ numExtra G = 35 := by
  refine ⟨graph rows35 good35, noSquare _, flat _, card_bases _, dd_one _, ?_, ?_⟩
  · intro v u hvu
    rw [partner_eq] at hvu
    rw [kk_eq, kk_eq, card_bases]
    revert v u
    decide +kernel
  · have h1 := numExtra_eq good35
    have h2 : ∑ v, mB rows35 v = 70 := by decide +kernel
    omega

/-- **Without (1) the bound 38 is false**: 39 extra pairs. -/
theorem without_rule : ∃ G : SimpleGraph (Fin 29), NoSquare G ∧ Flat G ∧ (bases G).card = 11 ∧
    (∀ t ∈ bases G, dd G t ≤ 1) ∧ numExtra G = 39 := by
  refine ⟨graph rows39 good39, noSquare _, flat _, card_bases _, dd_one _, ?_⟩
  have h1 := numExtra_eq good39
  have h2 : ∑ v, mB rows39 v = 78 := by decide +kernel
  omega

/-- **The general form holds in a real system**, the 36 rays of `BowTies/System36.lean`, where some rays lie
in three and four bases. -/
theorem general_36 (v u : Fin 36) (h : Partner (orthGraph BowTies.Examples.x36) v u) :
    ∑ w ∈ (orthGraph BowTies.Examples.x36).neighborFinset v, numBases (orthGraph BowTies.Examples.x36) w +
      ∑ w ∈ (orthGraph BowTies.Examples.x36).neighborFinset u, numBases (orthGraph BowTies.Examples.x36) w
      + 4 ≤ (bases (orthGraph BowTies.Examples.x36)).card +
        2 * numBases (orthGraph BowTies.Examples.x36) v + 2 * numBases (orthGraph BowTies.Examples.x36) u :=
  pair_any BowTies.Examples.isKS36.embedding BowTies.Examples.isKS36.uncol h

end EndPrices.Examples
