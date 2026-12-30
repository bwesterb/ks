import OddCycles.Branch

/-!
# Section 5 of 045b: at most two odd rings

The text suppresses the vertices of degree two of the graph of bases and finds a subdivided `K₄`.  Here: three different odd rings
give each ray a type in `{0,1}³` (on which of the three rings it lies).  For each of the seven non-zero linear functions the rays
with value 1 form an even subgraph, so there are at least five of them (`five`); with at most ten rays only two patterns of the
numbers of rays per type remain (`numbers`).  One is the subdivided `K₄`, obstruction A of 022 (`caseA`); the other one,
three-regular but for one vertex, contains a ring of four right angles (`caseB`).
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace OddCycles

open TwoAverages

/-- Types: on which of the three rings. -/
abbrev Q := Bool × Bool × Bool

def add (s t : Q) : Q := (s.1 ^^ t.1, s.2.1 ^^ t.2.1, s.2.2 ^^ t.2.2)
def o : Q := (false, false, false)

section
variable {V : Type} {x : V → E} {T : Finset (Finset V)}

lemma repeated {v : V} (h : (linked T v).card = 2) : ∀ A, ∃ B ∈ T, B ≠ A ∧ v ∈ B := by
  intro A
  obtain ⟨B, hB, ne⟩ := Finset.exists_mem_ne (show 1 < (linked T v).card by omega) A
  exact ⟨B, (Finset.mem_filter.1 hB).1, ne, (Finset.mem_filter.1 hB).2.1⟩

/-- A base linked at `v` is linked at each other repeated ray of it. -/
lemma linked_move {v u : V} {A : Finset V} (h2 : (linked T v).card = 2) (hA : A ∈ linked T v) (hu : u ∈ A) : A ∈ linked T u := by
  by_cases h : v = u
  · exact h ▸ hA
  · obtain ⟨h1, h3, -⟩ := Finset.mem_filter.1 hA
    exact Finset.mem_filter.2 ⟨h1, hu, v, h3, h, repeated h2 A⟩

/-- The rays with their types: every ray of non-zero type is in two linked bases, and the types of a linked base add up to 0. -/
structure Net (T : Finset (Finset V)) (U : Finset V) (q : V → Q) : Prop where
  mem : ∀ v, v ∈ U ↔ q v ≠ o
  two : ∀ v ∈ U, (linked T v).card = 2
  par : ∀ v ∈ U, ∀ A ∈ linked T v, ∀ u ∈ A, ∀ w ∈ A, v ≠ u → v ≠ w → u ≠ w → add (q v) (add (q u) (q w)) = o

/-- Renaming the types. -/
lemma Net.map {U : Finset V} {q : V → Q} (h : Net T U q) (m : Q → Q) (h0 : ∀ s, m s = o ↔ s = o)
    (ha : ∀ s t, m (add s t) = add (m s) (m t)) : Net T U (m ∘ q) where
  mem v := by rw [h.mem, Function.comp, ne_eq, ne_eq, h0]
  two := h.two
  par v hv A hA u hu w hw h1 h2 h3 := by
    simp only [Function.comp]
    rw [← ha, ← ha, h.par v hv A hA u hu w hw h1 h2 h3]
    exact (h0 o).2 rfl

/-- The number of rays of type `s`. -/
noncomputable def num (U : Finset V) (q : V → Q) (s : Q) : ℕ := (U.filter fun v => q v = s).card

section
variable (hx : BowTies.IsRays x) (hT : Turns.Bases x T)
include hx hT

lemma share_two {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) {u w : V} (ne : u ≠ w) (h1 : u ∈ A) (h2 : w ∈ A) (h3 : u ∈ B)
    (h4 : w ∈ B) : A = B := same_base (clique hT) (separate_of_rays hx hT) hA hB ne h1 h2 h3 h4

/-- **Girth five.** -/
lemma five {S : Finset V} (ne : S.Nonempty) (h : ∀ v ∈ S, (linked T v).card = 2 ∧ ∀ A ∈ linked T v, ∃ w ∈ A, w ≠ v ∧ w ∈ S) :
    5 ≤ S.card := by
  have sep := separate_of_rays hx hT
  have mT : ∀ {A v}, A ∈ linked T v → A ∈ T ∧ v ∈ A := fun h => ⟨(Finset.mem_filter.1 h).1, (Finset.mem_filter.1 h).2.1⟩
  have adj : ∀ {A u w}, A ∈ T → u ∈ A → w ∈ A → u ≠ w → (orthGraph x).Adj u w := fun hA h1 h2 n => (hT _ hA).isClique h1 h2 n
  obtain ⟨a, ha⟩ := ne
  obtain ⟨B₁, B₂, n12, e⟩ := Finset.card_eq_two.1 (h a ha).1
  have hB₁ : B₁ ∈ linked T a := by rw [e]; simp
  have hB₂ : B₂ ∈ linked T a := by rw [e]; simp
  obtain ⟨b, b1, ba, bS⟩ := (h a ha).2 B₁ hB₁
  obtain ⟨c, c1, ca, cS⟩ := (h a ha).2 B₂ hB₂
  obtain ⟨T1, a1⟩ := mT hB₁
  obtain ⟨T2, a2⟩ := mT hB₂
  obtain ⟨B₃, hB₃, n3⟩ := Finset.exists_mem_ne (show 1 < (linked T b).card by rw [(h b bS).1]; norm_num) B₁
  obtain ⟨B₄, hB₄, n4⟩ := Finset.exists_mem_ne (show 1 < (linked T c).card by rw [(h c cS).1]; norm_num) B₂
  obtain ⟨T3, b3⟩ := mT hB₃
  obtain ⟨T4, c4⟩ := mT hB₄
  obtain ⟨d, d3, db, dS⟩ := (h b bS).2 B₃ hB₃
  obtain ⟨e', e4, ec, eS⟩ := (h c cS).2 B₄ hB₄
  have bc : b ≠ c := fun q => n12 (share_two hx hT T1 T2 ba.symm a1 b1 a2 (q ▸ c1))
  have da : d ≠ a := fun q => n3 (share_two hx hT T3 T1 ba b3 (q ▸ d3) b1 a1)
  have ea : e' ≠ a := fun q => n4 (share_two hx hT T4 T2 ca c4 (q ▸ e4) c1 a2)
  have dc : d ≠ c := fun q => n3.symm (no_three (clique hT) sep T1 T3 T2 ba.symm bc ca.symm a1 b1 b3 (q ▸ d3) c1 a2)
  have eb : e' ≠ b := fun q => n4.symm (no_three (clique hT) sep T2 T4 T1 ca.symm bc.symm ba.symm a2 c1 c4 (q ▸ e4) b1 a1)
  have de : d ≠ e' := fun q =>
    BowTies.no_ring_of_four hx (a := a) (b := b) (c := d) (d := c) da.symm bc (adj T1 a1 b1 ba.symm).2 (adj T3 b3 d3 db.symm).2
      (adj T4 (q ▸ e4) c4 dc).2 (adj T2 c1 a2 ca).2
  have : ({a, b, c, d, e'} : Finset V) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
  refine le_trans (le_of_eq ?_) (Finset.card_le_card this)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simpa using de
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨dc.symm, ec.symm⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨bc, db.symm, eb.symm⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ba.symm, ca.symm, da.symm, ea.symm⟩

variable {U : Finset V} {q : V → Q} (hN : Net T U q)
include hN

omit hx in
/-- The two other rays of a linked base. -/
lemma Net.base {v : V} (hv : v ∈ U) {A : Finset V} (hA : A ∈ linked T v) :
    ∃ u w, A = {v, u, w} ∧ v ≠ u ∧ v ≠ w ∧ u ≠ w ∧ add (q v) (add (q u) (q w)) = o := by
  obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hA
  have c2 : (A.erase v).card = 2 := by rw [Finset.card_erase_of_mem h2, (hT A h1).card_eq]
  obtain ⟨u, w, uw, e⟩ := Finset.card_eq_two.1 c2
  have hu : u ∈ A.erase v := by rw [e]; simp
  have hw : w ∈ A.erase v := by rw [e]; simp
  obtain ⟨uv, hu⟩ := Finset.mem_erase.1 hu
  obtain ⟨wv, hw⟩ := Finset.mem_erase.1 hw
  exact ⟨u, w, by rw [← e, Finset.insert_erase h2], uv.symm, wv.symm, uw, hN.par v hv A hA u hu w hw uv.symm wv.symm uw⟩

/-- Each linear function has the value 1 on no or on at least five rays. -/
lemma Net.count (φ : Q → Bool) (h0 : φ o = false) (ha : ∀ s t, φ (add s t) = (φ s ^^ φ t))
    (ne : (U.filter fun v => φ (q v) = true).card ≠ 0) : 5 ≤ (U.filter fun v => φ (q v) = true).card := by
  refine five hx hT (Finset.card_pos.1 (Nat.pos_of_ne_zero ne)) fun v hv => ?_
  obtain ⟨hv, h1⟩ := Finset.mem_filter.1 hv
  refine ⟨hN.two v hv, fun A hA => ?_⟩
  obtain ⟨u, w, e, vu, vw, uw, s⟩ := hN.base hT hv hA
  have s := congrArg φ s
  rw [ha, ha, h0, h1] at s
  have mU : ∀ {z}, φ (q z) = true → z ∈ U := fun {z} hz => (hN.mem z).2 fun h => by rw [h, h0] at hz; exact Bool.noConfusion hz
  by_cases hu : φ (q u) = true
  · exact ⟨u, by rw [e]; simp, vu.symm, Finset.mem_filter.2 ⟨mU hu, hu⟩⟩
  · have hw : φ (q w) = true := by
      rw [Bool.not_eq_true] at hu
      rw [hu] at s
      revert s; cases φ (q w) <;> simp
    exact ⟨w, by rw [e]; simp, vw.symm, Finset.mem_filter.2 ⟨mU hw, hw⟩⟩

omit hx hT hN in
lemma num_one {s : Q} (h : num U q s = 1) : ∃ v ∈ U, q v = s ∧ ∀ w, w ∈ U → q w = s → w = v := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h
  have : v ∈ U.filter fun v => q v = s := by rw [hv]; simp
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 this
  exact ⟨v, h1, h2, fun w hw e => Finset.mem_singleton.1 (hv ▸ Finset.mem_filter.2 ⟨hw, e⟩)⟩

omit hx hT in
lemma Net.only {s : Q} (hs : s ≠ o) (h : num U q s = 1) {v w : V} (hv : q v = s) (hw : q w = s) : v = w := by
  obtain ⟨u, -, -, hu⟩ := num_one h
  rw [hu v ((hN.mem v).2 (hv ▸ hs)) hv, hu w ((hN.mem w).2 (hw ▸ hs)) hw]

omit hx hT in
lemma Net.pair {s : Q} (hs : s ≠ o) (h : num U q s = 2) {v w z : V} (hv : q v = s) (hw : q w = s) (hz : q z = s) (vw : v ≠ w) :
    z = v ∨ z = w := by
  have m : ∀ {z}, q z = s → z ∈ U.filter fun v => q v = s := fun hz => Finset.mem_filter.2 ⟨(hN.mem _).2 (hz ▸ hs), hz⟩
  have e : ({v, w} : Finset V) = U.filter fun v => q v = s := Finset.eq_of_subset_of_card_le (by
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact m hv
    · rw [Finset.mem_singleton.1 hy]; exact m hw) (by rw [Finset.card_pair vw]; exact h.le)
  have := m hz
  rw [← e] at this
  simpa using this

omit hx hT in
lemma Net.other {s : Q} (hs : s ≠ o) (h : num U q s = 2) {v : V} (hv : q v = s) : ∃ w, w ≠ v ∧ q w = s := by
  obtain ⟨w, hw, ne⟩ := Finset.exists_mem_ne (show 1 < (U.filter fun v => q v = s).card by unfold num at h; omega) v
  exact ⟨w, ne, (Finset.mem_filter.1 hw).2⟩

/-- Two rays of the same type `s`, one in `P` and one in `R`, are orthogonal if the only linked bases with rays of this type are
`P`, `R`, and bases that contain both. -/
lemma Net.bridge {s : Q} (hs : s ≠ o) (h : num U q s = 2) {P R : Finset V} {p r : V} (hp : q p = s) (hr : q r = s) (pP : p ∈ P)
    (rR : r ∈ R) (oP : ∀ z ∈ P, q z = s → z = p) (oR : ∀ z ∈ R, q z = s → z = r)
    (H : ∀ v, q v = s → ∀ A ∈ linked T v, A = P ∨ A = R ∨ ∃ w ∈ A, w ≠ v ∧ q w = s) : p ≠ r ∧ (orthGraph x).Adj p r := by
  have mU : ∀ {z}, q z = s → z ∈ U := fun hz => (hN.mem _).2 (hz ▸ hs)
  have pr : p ≠ r := by
    intro e
    obtain ⟨w, wp, hw⟩ := hN.other hs h hp
    obtain ⟨A, B, AB, eL⟩ := Finset.card_eq_two.1 (hN.two w (mU hw))
    have key : ∀ A ∈ linked T w, A ∈ T ∧ w ∈ A ∧ p ∈ A := by
      intro A hA
      obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hA
      refine ⟨h1, h2, ?_⟩
      rcases H w hw A hA with rfl | rfl | ⟨z, hz, ne, qz⟩
      · exact absurd (oP w h2 hw) wp
      · exact absurd ((oR w h2 hw).trans e.symm) wp
      · rcases hN.pair hs h hp hw qz wp.symm with rfl | rfl
        · exact hz
        · exact absurd rfl ne
    obtain ⟨a1, a2, a3⟩ := key A (by rw [eL]; simp)
    obtain ⟨b1, b2, b3⟩ := key B (by rw [eL]; simp)
    exact AB (share_two hx hT a1 b1 wp a2 a3 b2 b3)
  refine ⟨pr, ?_⟩
  obtain ⟨N, hN', ne⟩ := Finset.exists_mem_ne (show 1 < (linked T p).card by rw [hN.two p (mU hp)]; norm_num) P
  obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hN'
  rcases H p hp N hN' with rfl | rfl | ⟨z, hz, zp, qz⟩
  · exact absurd rfl ne
  · exact absurd (oR p h2 hp) pr
  · rcases hN.pair hs h hp hr qz pr with rfl | rfl
    · exact absurd rfl zp
    · exact (hT N h1).isClique h2 hz zp.symm

omit hx in
/-- A linked base at the ray `v` of a type `s` that occurs once: two rays of non-zero types with sum `s`. -/
lemma Net.star {s : Q} (hs : s ≠ o) (h : num U q s = 1) {v : V} (hv : q v = s) {A : Finset V} (hA : A ∈ linked T v) :
    ∃ u w, A = {v, u, w} ∧ v ≠ u ∧ v ≠ w ∧ u ≠ w ∧ q u ≠ o ∧ q w ≠ o ∧ add s (add (q u) (q w)) = o := by
  obtain ⟨u, w, e, vu, vw, uw, sm⟩ := hN.base hT ((hN.mem v).2 (hv ▸ hs)) hA
  have z : ∀ s t : Q, add s (add o t) = o → t = s := by decide
  have z' : ∀ s t : Q, add s (add t o) = o → t = s := by decide
  refine ⟨u, w, e, vu, vw, uw, fun h0 => ?_, fun h0 => ?_, hv ▸ sm⟩
  · rw [h0] at sm; exact vw (hN.only hs h hv ((z _ _ sm).trans hv))
  · rw [h0] at sm; exact vu (hN.only hs h hv ((z' _ _ sm).trans hv))

end
end

end OddCycles
