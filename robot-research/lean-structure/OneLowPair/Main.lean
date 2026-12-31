import OneLowPair.Core
import DirectedContacts.Pairs
import TwoThreefold.Main

/-!
# At most one low pair around a threefold ray: main theorems (math-model 056ab, and 056ac section 3)

One computer result is left as a hypothesis in every theorem: `LastPattern.EightBound` (057k).  The versions for "a ray-critical family of 29 or 30 rays" need
`TwoHighStars.AtMostOne` (056v) too.  057e, 027c, 024d, 051l, Rule B and the table of 056aa are theorems of other libraries.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate ActivePairs
open BowTies (IsRays)

namespace OneLowPair

variable {V : Type} [Fintype V] {x : V → E} {o u v : V} {F F' : Finset V}

local notation "G" => orthGraph x

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Setting
variable (S : Setting x o)
include S

lemma slim_of_low (hF : F ∈ lowPairs x o (off x o)) : Slim x o F := by
  obtain ⟨h1, u, hu, iu, du⟩ := Finset.mem_filter.1 hF
  have au := (act_inner S.hx (ne_of_off ((mem_pairs S.hx).1 h1).1 hu)).1 iu
  refine ⟨h1, u, hu, au, du ▸ Finset.card_le_card fun s hs => ?_⟩
  have l := (outer_contact S.hx S.around.covered h1 hu au hs).1
  exact Finset.mem_filter.2 ⟨linked_rays (linked_symm l), l⟩

/-- **The theorem of 056ab**: at most one low pair context.  (Any number `n ≤ 30` of rays.) -/
theorem one_low (H : LastPattern.EightBound) : (lowPairs x o (off x o)).card ≤ 1 := by
  by_contra h
  obtain ⟨F₁, h1, F₂, h2, n⟩ := Finset.one_lt_card.1 (not_le.1 h)
  have t := table_twelve S.around S.twelve S.three (M := {F₁, F₂}) (by simp [Finset.insert_subset_iff, h1, h2]) (by rw [Finset.card_pair n]; norm_num)
  rw [Finset.card_pair n] at t
  exact S.core H (S.slim_of_low h1) (S.slim_of_low h2) n t

/-- **Every active ray of a pair context has at least one contact**, also a directed one; the directed contact degree is the number of side rays. -/
theorem directed_eq (hF : F ∈ pairs x o (off x o)) (hu : u ∈ F) (au : Act G o u) :
    DirectedContacts.dirDeg x o (off x o) F u = (outer x F u).card ∧ 1 ≤ (outer x F u).card := by
  obtain ⟨Fo, h, hh, oh⟩ := (mem_pairs S.hx).1 hF
  have Fb := (mem_off.1 Fo).1
  have iu := (act_inner S.hx au.1).2 au
  have key : DirectedContacts.dirDeg x o (off x o) F u = (outer x F u).card := by
    unfold DirectedContacts.dirDeg
    congr 1; ext s
    constructor
    · intro hs
      obtain ⟨-, h1, h2, C, hC, d, sC⟩ := Finset.mem_filter.1 hs
      have sF : s ∉ F := fun q => Finset.disjoint_left.1 d q sC
      refine mem_outer.2 ⟨(adj_iff S.hx).2 h2, sF, ?_⟩
      rintro ⟨⟨t, ht, ut, st⟩, m⟩
      have := Finset.card_le_one.1 (show ((bases G).filter fun t => s ∈ t).card ≤ 1 from m.le) t (Finset.mem_filter.2 ⟨ht, st⟩) C
        (Finset.mem_filter.2 ⟨(mem_off.1 hC).1, sC⟩)
      exact Finset.disjoint_left.1 d hu (this ▸ ut)
    · intro hs
      obtain ⟨l, C, hC, d, sC⟩ := outer_contact S.hx S.around.covered hF hu au hs
      have as := ((linked_iff S.hx).1 l).2.2.1
      exact Finset.mem_filter.2 ⟨linked_rays (linked_symm l), (act_inner S.hx as.1).2 as, (mem_outer.1 hs).1.2, C, hC, d, sC⟩
  exact ⟨key, key ▸ DirectedContacts.one_le_of_nine (cut S.hx) off_base (off_forces S.ks o) S.nine.le Fo hu iu⟩

/-- **056ac, section 3**: the same with the directed contact degree. -/
theorem one_dirLow (H : LastPattern.EightBound) : (DirectedContacts.dirLow x o (off x o)).card ≤ 1 := by
  by_contra h
  obtain ⟨F₁, h1, F₂, h2, n⟩ := Finset.one_lt_card.1 (not_le.1 h)
  have t := DirectedContacts.table_directed (cut S.hx) off_base (off_forces S.ks o) S.nine (M := {F₁, F₂})
    (by simp [Finset.insert_subset_iff, h1, h2]) (by rw [Finset.card_pair n]; norm_num)
  rw [Finset.card_pair n] at t
  have slim : ∀ {F}, F ∈ DirectedContacts.dirLow x o (off x o) → Slim x o F := fun {F} hF => by
    obtain ⟨h1, u, hu, iu, du⟩ := Finset.mem_filter.1 hF
    have au := (act_inner S.hx (ne_of_off ((mem_pairs S.hx).1 h1).1 hu)).1 iu
    exact ⟨h1, u, hu, au, by rw [← (S.directed_eq h1 hu au).1, du]⟩
  exact S.core H (slim h1) (slim h2) n t

/-- **The directed form without contacts**: of two different pair contexts and any choice of an active ray in each, one of the two rays has at least two
side rays: extra neighbours, or ordinary mates outside its pair context.  Contains `one_low`. -/
theorem two_side_rays (H : LastPattern.EightBound) (hF : F ∈ pairs x o (off x o)) (hF' : F' ∈ pairs x o (off x o)) (n : F ≠ F') (hu : u ∈ F)
    (hv : v ∈ F') (au : Act G o u) (av : Act G o v) : 2 ≤ (outer x F u).card ∨ 2 ≤ (outer x F' v).card := by
  by_contra hc
  push Not at hc
  have low : ∀ {F u}, F ∈ pairs x o (off x o) → u ∈ F → Act G o u → (outer x F u).card < 2 → F ∈ DirectedContacts.dirLow x o (off x o) :=
    fun {F u} hF hu au c => by
      obtain ⟨h1, h2⟩ := S.directed_eq hF hu au
      exact Finset.mem_filter.2 ⟨hF, u, hu, (act_inner S.hx au.1).2 au, by omega⟩
  exact n (Finset.card_le_one.1 (S.one_dirLow H) _ (low hF hu au hc.1) _ (low hF' hv av hc.2))

/-- **"In particular"**: of two different pair contexts and any choice of an active ray in each, at least one ray has two contacts. -/
theorem two_contacts (H : LastPattern.EightBound) (hF : F ∈ pairs x o (off x o)) (hF' : F' ∈ pairs x o (off x o)) (n : F ≠ F') (hu : u ∈ F)
    (hv : v ∈ F') (au : Act G o u) (av : Act G o v) : 2 ≤ deg x o (off x o) u ∨ 2 ≤ deg x o (off x o) v := by
  have key : ∀ {F u}, F ∈ pairs x o (off x o) → u ∈ F → Act G o u → (outer x F u).card ≤ deg x o (off x o) u := fun hF hu au =>
    Finset.card_le_card fun s hs => by
      have l := (outer_contact S.hx S.around.covered hF hu au hs).1
      exact Finset.mem_filter.2 ⟨linked_rays (linked_symm l), l⟩
  exact (S.two_side_rays H hF hF' n hu hv au av).imp (fun h => h.trans (key hF hu au)) fun h => h.trans (key hF' hv av)

omit S in
/-- **At a private active ray all contacts are extra neighbours**, and so are all side rays. -/
theorem private_contacts (hx : IsRays x) (m : mul G u = 1) (hF : F ∈ bases G) (hu : u ∈ F) :
    deg x o (off x o) u ≤ extraDeg G u ∧ (outer x F u).card = extraDeg G u := by
  have only : ∀ {t s}, t ∈ bases G → u ∈ t → s ∈ t → s ∈ F := fun {t s} ht ut st =>
    Finset.card_le_one.1 (show ((bases G).filter fun t => u ∈ t).card ≤ 1 from m.le) t (Finset.mem_filter.2 ⟨ht, ut⟩) F
      (Finset.mem_filter.2 ⟨hF, hu⟩) ▸ st
  constructor
  · refine Finset.card_le_card fun s hs => ?_
    obtain ⟨-, l⟩ := Finset.mem_filter.1 hs
    obtain ⟨a, -, -, A, hA, B, hB, -, -, uA, sB, d⟩ := (linked_iff hx).1 l
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, a, ?_⟩
    rintro ⟨t, ht, ut, st⟩
    have : t = A := Finset.card_le_one.1 (show ((bases G).filter fun t => u ∈ t).card ≤ 1 from m.le) t (Finset.mem_filter.2 ⟨ht, ut⟩) A
      (Finset.mem_filter.2 ⟨hA, uA⟩)
    exact Finset.disjoint_left.1 d (this ▸ st) sB
  · unfold extraDeg
    congr 1; ext s
    rw [mem_outer, Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ _, h.1, fun ⟨t, ht, ut, st⟩ => h.2.1 (only ht ut st)⟩,
      fun ⟨_, h1, h2⟩ => ⟨h1, fun q => h2 ⟨F, hF, hu, q⟩, fun q => h2 q.1⟩⟩

end Setting

/-! ### In the words of the text -/

/-- The situation of the text from 056v: a ray-critical uncolourable family of 29 or 30 rays with exactly twelve bases, a ray `o` in three of them and the two
further hypotheses. -/
theorem setting_of (A : TwoHighStars.AtMostOne) (h : Twelve x) (h29 : 29 ≤ Fintype.card V) (h3 : mul G o = 3)
    (mates : ∀ y, (G).Adj o y → mul G y = 2 → Together G o y)
    (single : ∀ t ∈ bases G, o ∈ t → ∀ y ∈ t, ∀ z ∈ t, mul G y = 2 → mul G z = 2 → y = z) : Setting x o := by
  refine ⟨⟨h.ks, h.one_le, fun v n => ?_⟩, fun y _ _ => h.critical y, h.order, h.twelve, h3, mates, single⟩
  have a := h.le_three v
  by_contra k
  exact n (Finset.card_le_one.1 (A x h h29) v (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩) o (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩))

/-- **The theorem of 056ab in the words of the text**, with both degrees. -/
theorem one_low_pair (A : TwoHighStars.AtMostOne) (H : LastPattern.EightBound) (h : Twelve x) (h29 : 29 ≤ Fintype.card V) (h3 : mul G o = 3)
    (mates : ∀ y, (G).Adj o y → mul G y = 2 → Together G o y)
    (single : ∀ t ∈ bases G, o ∈ t → ∀ y ∈ t, ∀ z ∈ t, mul G y = 2 → mul G z = 2 → y = z) :
    (lowPairs x o (off x o)).card ≤ 1 ∧ (DirectedContacts.dirLow x o (off x o)).card ≤ 1 :=
  ⟨(setting_of A h h29 h3 mates single).one_low H, (setting_of A h h29 h3 mates single).one_dirLow H⟩

end OneLowPair
