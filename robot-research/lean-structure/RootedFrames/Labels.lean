import RootedFrames.Statement

/-!
# Facts about labels, without geometry

READ THIS.  For any graph with labels such that joined vertices have possible labels (`May`), and any list `T` of triangles: `triple_or_side`, `triple_word`, `side_word`, `on_axis`: what the bases look like;
`repair`: without a colouring every octant is omitted for every plane; `unlisted`: if no listed base consists of three axes, every octant is omitted by an interior triple; `strongest`: a list that passes the repair
test cannot be coloured by any rule that looks only at the labels; `count`, `three_triples`, `four_triples`: how many interior triples there must be.
-/

open TriangleRules SixResidual TwoThreefold

namespace RootedFrames

open Place

set_option maxRecDepth 100000
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 200000

section
variable {V : Type} {lab : V → Place} {G : SimpleGraph V} {T : Finset (Finset V)}

theorem sel_free : ∀ q i a b, Sel q i a = true → Sel q i b = true → May a b = false := by decide +kernel

/-- Three possible labels that the selection misses: no axis, only the plane `i`, not the octant `q`. -/
theorem sel_hits : ∀ a b, May a b = true → ∀ c, May a c = true → May b c = true → ∀ q i, Sel q i a = false → Sel q i b = false → Sel q i c = false →
    (∀ j, a ≠ axis j) ∧ (∀ j s, a = plane j s → j = i) ∧ a ≠ inner q := by decide +kernel

theorem may_symm : ∀ a b, May a b = May b a := by decide +kernel

theorem three_of {t : Finset V} (ht : G.IsNClique 3 t) {v : V} (hv : v ∈ t) : ∃ u w, u ∈ t ∧ w ∈ t ∧ v ≠ u ∧ v ≠ w ∧ u ≠ w ∧ ∀ z ∈ t, z = v ∨ z = u ∨ z = w := by
  classical
  obtain ⟨u, w, uw, e⟩ := Finset.card_eq_two.1 (show (t.erase v).card = 2 by rw [Finset.card_erase_of_mem hv, ht.2])
  obtain ⟨a, b⟩ := Finset.mem_erase.1 (show u ∈ t.erase v by simp [e])
  obtain ⟨c, d⟩ := Finset.mem_erase.1 (show w ∈ t.erase v by simp [e])
  refine ⟨u, w, b, d, a.symm, c.symm, uw, fun z hz => ?_⟩
  by_cases h : z = v
  · exact Or.inl h
  · have : z ∈ t.erase v := Finset.mem_erase.2 ⟨h, hz⟩
    rw [e] at this; simpa using Or.inr this

variable (hm : ∀ v w, G.Adj v w → May (lab v) (lab w) = true)
include hm

/-- **The repair test**, for any list of bases: without a colouring every octant is omitted, for every plane, by a listed interior triple or side in this plane. -/
theorem repair (hT : ∀ t ∈ T, G.IsNClique 3 t) (hU : GraphUncolourable G T) (q : Fin 4) (i : Fin 3) : ∃ t ∈ T, Omits lab q i t := by
  obtain ⟨t, ht, m⟩ := hU {v | Sel q i (lab v) = true} fun v hv w hw a => by
    have := sel_free q i _ _ hv hw; rw [hm v w a] at this; cases this
  have key : ∀ v ∈ t, (∀ j, lab v ≠ axis j) ∧ (∀ j s, lab v = plane j s → j = i) ∧ lab v ≠ inner q := fun v hv => by
    obtain ⟨u, w, hu, hw, vu, vw, uw, -⟩ := three_of (hT t ht) hv
    have f : ∀ z ∈ t, Sel q i (lab z) = false := fun z hz => by have := m z hz; simpa using this
    exact sel_hits _ _ (hm v u ((hT t ht).1 hv hu vu)) _ (hm v w ((hT t ht).1 hv hw vw)) (hm u w ((hT t ht).1 hu hw uw)) q i (f v hv) (f u hu) (f w hw)
  exact ⟨t, ht, fun v hv => (key v hv).1, fun v hv => (key v hv).2.1, fun v hv => (key v hv).2.2⟩

omit hm in
theorem closed_free : ∀ q a b, Clo q a = true → Clo q b = true → May a b = false := by decide +kernel
omit hm in
theorem closed_hits : ∀ a b, May a b = true → ∀ c, May a c = true → May b c = true → ∀ q, Clo q a = false → Clo q b = false →
    Clo q c = false → ((∃ j, a = axis j) ∧ (∃ j, b = axis j) ∧ ∃ j, c = axis j) ∨ ((∃ r, a = inner r) ∧ a ≠ inner q) := by decide +kernel

/-- **The frame is not a listed base**: then without a colouring every octant is omitted by a listed interior triple. -/
theorem unlisted (hT : ∀ t ∈ T, G.IsNClique 3 t) (hU : GraphUncolourable G T) (hF : ∀ t ∈ T, ∃ v ∈ t, ∀ j, lab v ≠ axis j) (q : Fin 4) : ∃ t ∈ T, Triple lab t ∧ ∀ v ∈ t, lab v ≠ inner q := by
  obtain ⟨t, ht, m⟩ := hU {v | Clo q (lab v) = true} fun v hv w hw a => by
    have := closed_free q _ _ hv hw; rw [hm v w a] at this; cases this
  have key : ∀ v ∈ t, (∃ r, lab v = inner r) ∧ lab v ≠ inner q := fun v hv => by
    obtain ⟨u, w, hu, hw, vu, vw, uw, all⟩ := three_of (hT t ht) hv
    rcases closed_hits _ _ (hm v u ((hT t ht).1 hv hu vu)) _ (hm v w ((hT t ht).1 hv hw vw)) (hm u w ((hT t ht).1 hu hw uw)) q (by simpa using m v hv) (by simpa using m u hu) (by simpa using m w hw) with ⟨⟨a, ha⟩, ⟨b, hb⟩, c, hc⟩ | h
    · obtain ⟨z, hz, n⟩ := hF t ht
      rcases all z hz with rfl | rfl | rfl
      exacts [absurd ha (n a), absurd hb (n b), absurd hc (n c)]
    · exact h
  exact ⟨t, ht, fun v hv => (key v hv).1, fun v hv => (key v hv).2⟩

/-! ### What the bases look like -/

omit hm in
theorem off_cases : ∀ a b c, May a b = true → May a c = true → May b c = true → (∀ j, a ≠ axis j) → (∀ j, b ≠ axis j) → (∀ j, c ≠ axis j) →
    ((∃ q, a = inner q) ∧ (∃ q, b = inner q) ∧ ∃ q, c = inner q) ∨ (∃ i s, a = plane i s) ∨ (∃ i s, b = plane i s) ∨ ∃ i s, c = plane i s := by decide +kernel

/-- **A base without an axis is an interior triple or a side.** -/
theorem triple_or_side {t : Finset V} (ht : G.IsNClique 3 t) (off : ∀ v ∈ t, ∀ j, lab v ≠ axis j) : Triple lab t ∨ ∃ i, Side lab i t := by
  by_cases h : ∃ v ∈ t, ∃ i s, lab v = plane i s
  · obtain ⟨v, hv, i, s, e⟩ := h; exact Or.inr ⟨i, off, v, hv, s, e⟩
  · refine Or.inl fun v hv => ?_
    rcases e : lab v with j | ⟨j, s⟩ | q
    exacts [absurd e (off v hv j), absurd ⟨v, hv, j, s, e⟩ h, ⟨q, rfl⟩]

omit hm in
theorem fourth : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → ∃ q, ∀ r, (r = a ∨ r = b ∨ r = c) ↔ r ≠ q := by decide

/-- **An interior triple**: three rays in three different octants; exactly one octant is omitted. -/
theorem triple_word {t : Finset V} (ht : G.IsNClique 3 t) (h : Triple lab t) : (∀ v ∈ t, ∀ w ∈ t, v ≠ w → lab v ≠ lab w) ∧ ∃ q, ∀ r, (∃ v ∈ t, lab v = inner r) ↔ r ≠ q := by
  have d : ∀ v ∈ t, ∀ w ∈ t, v ≠ w → lab v ≠ lab w := fun v hv w hw n e => by
    have := hm v w (ht.1 hv hw n); obtain ⟨q, hq⟩ := h v hv; rw [← e, hq] at this; simp [May] at this
  obtain ⟨v, hv⟩ : t.Nonempty := Finset.card_pos.1 (by rw [ht.2]; decide)
  obtain ⟨u, w, hu, hw, vu, vw, uw, all⟩ := three_of ht hv
  obtain ⟨a, ha⟩ := h v hv; obtain ⟨b, hb⟩ := h u hu; obtain ⟨c, hc⟩ := h w hw
  obtain ⟨q, hq⟩ := fourth a b c (fun e => d v hv u hu vu (by rw [ha, hb, e])) (fun e => d v hv w hw vw (by rw [ha, hc, e])) (fun e => d u hu w hw uw (by rw [hb, hc, e]))
  refine ⟨d, q, fun r => (Iff.trans ?_ (hq r))⟩
  constructor
  · rintro ⟨z, hz, e⟩
    rcases all z hz with rfl | rfl | rfl
    · rw [ha] at e; injection e with e; exact Or.inl e.symm
    · rw [hb] at e; injection e with e; exact Or.inr (Or.inl e.symm)
    · rw [hc] at e; injection e with e; exact Or.inr (Or.inr e.symm)
  · rintro (rfl | rfl | rfl)
    exacts [⟨v, hv, ha⟩, ⟨u, hu, hb⟩, ⟨w, hw, hc⟩]

omit hm in
theorem side_cases : ∀ i s b c, May (plane i s) b = true → May (plane i s) c = true → May b c = true → (∀ j, b ≠ axis j) → (∀ j, c ≠ axis j) →
    ∃ q r, b = inner q ∧ c = inner r ∧ ∀ p, (p = q ∨ p = r) ↔ pos p i = s := by decide +kernel

/-- **A side**: one normal in the plane, and two interior rays, in the two octants given by the sign of the normal. -/
theorem side_word {t : Finset V} (ht : G.IsNClique 3 t) {i : Fin 3} (h : Side lab i t) :
    ∃ v ∈ t, ∃ s, lab v = plane i s ∧ (∀ w ∈ t, w ≠ v → ∃ q, lab w = inner q) ∧ ∀ r, (∃ w ∈ t, lab w = inner r) ↔ pos r i = s := by
  obtain ⟨off, v, hv, s, e⟩ := h
  obtain ⟨u, w, hu, hw, vu, vw, uw, all⟩ := three_of ht hv
  obtain ⟨q, r, h1, h2, h3⟩ := side_cases i s _ _ (e ▸ hm v u (ht.1 hv hu vu)) (e ▸ hm v w (ht.1 hv hw vw)) (hm u w (ht.1 hu hw uw)) (off u hu) (off w hw)
  refine ⟨v, hv, s, e, fun z hz n => ?_, fun p => Iff.trans ?_ (h3 p)⟩
  · rcases all z hz with rfl | rfl | rfl
    exacts [absurd rfl n, ⟨q, h1⟩, ⟨r, h2⟩]
  · constructor
    · rintro ⟨z, hz, k⟩
      rcases all z hz with rfl | rfl | rfl
      · rw [e] at k; cases k
      · rw [h1] at k; injection k with k; exact Or.inl k.symm
      · rw [h2] at k; injection k with k; exact Or.inr k.symm
    · rintro (rfl | rfl)
      exacts [⟨u, hu, h1⟩, ⟨w, hw, h2⟩]

omit hm in
theorem axis_cases : ∀ i b c, May (axis i) b = true → May (axis i) c = true → May b c = true → ((∃ j, b = axis j) ∧ ∃ j, c = axis j) ∨ ∃ s, b = plane i s ∧ c = plane i (!s) := by decide +kernel

/-- **A base with an axis**: three axes, or one axis and two rays of its plane with opposite signs. -/
theorem on_axis {t : Finset V} (ht : G.IsNClique 3 t) {v : V} (hv : v ∈ t) {i : Fin 3} (e : lab v = axis i) :
    (∀ w ∈ t, ∃ j, lab w = axis j) ∨ ∃ u ∈ t, ∃ w ∈ t, ∃ s, u ≠ w ∧ lab u = plane i s ∧ lab w = plane i (!s) := by
  obtain ⟨u, w, hu, hw, vu, vw, uw, all⟩ := three_of ht hv
  rcases axis_cases i _ _ (e ▸ hm v u (ht.1 hv hu vu)) (e ▸ hm v w (ht.1 hv hw vw)) (hm u w (ht.1 hu hw uw)) with ⟨h1, h2⟩ | ⟨s, h1, h2⟩
  · refine Or.inl fun z hz => ?_
    rcases all z hz with rfl | rfl | rfl
    exacts [⟨i, e⟩, h1, h2]
  · exact Or.inr ⟨u, hu, w, hw, s, uw, h1, h2⟩

/-! ### How many interior triples -/

/-- **The count**: one interior triple for each octant that, for some plane, no side of this plane omits. -/
theorem count (hT : ∀ t ∈ T, G.IsNClique 3 t) (hR : ∀ q i, ∃ t ∈ T, Omits lab q i t) (Q : Finset (Fin 4)) (hQ : ∀ q ∈ Q, ∃ i, ∀ t ∈ T, Side lab i t → ∃ v ∈ t, lab v = inner q) :
    ∃ S ⊆ T, S.card = Q.card ∧ ∀ t ∈ S, Triple lab t := by
  classical
  have h : ∀ q : Fin 4, ∃ t, q ∈ Q → t ∈ T ∧ Triple lab t ∧ ∀ v ∈ t, lab v ≠ inner q := fun q => by
    by_cases hq : q ∈ Q
    swap
    · exact ⟨∅, fun h => absurd h hq⟩
    obtain ⟨i, hi⟩ := hQ q hq
    obtain ⟨t, ht, o, p, n⟩ := hR q i
    refine ⟨t, fun _ => ⟨ht, ?_, n⟩⟩
    rcases triple_or_side hm (hT t ht) o with h | ⟨j, h⟩
    · exact h
    · obtain ⟨v, hv, s, e⟩ := h.2
      obtain rfl := p v hv j s e
      obtain ⟨w, hw, k⟩ := hi t ht h
      exact absurd k (n w hw)
  choose f hf using h
  refine ⟨Q.image f, fun t ht => ?_, Finset.card_image_of_injOn fun q hq r hr e => ?_, fun t ht => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ht; exact (hf q hq).1
  · obtain ⟨p, hp⟩ := (triple_word hm (hT _ (hf q hq).1) (hf q hq).2.1).2
    have a : q = p := by by_contra n; obtain ⟨v, hv, k⟩ := (hp q).2 n; exact (hf q hq).2.2 v hv k
    have b : r = p := by by_contra n; obtain ⟨v, hv, k⟩ := (hp r).2 n; exact (hf r hr).2.2 v (by rw [← show f q = f r from e]; exact hv) k
    rw [a, b]
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ht; exact (hf q hq).2.1

/-- **No side in some plane**: at least four interior triples. -/
theorem four_triples (hT : ∀ t ∈ T, G.IsNClique 3 t) (hR : ∀ q i, ∃ t ∈ T, Omits lab q i t) {i : Fin 3} (h : ∀ t ∈ T, ¬Side lab i t) : ∃ S ⊆ T, S.card = 4 ∧ ∀ t ∈ S, Triple lab t :=
  count hm hT hR Finset.univ fun _ _ => ⟨i, fun t ht s => absurd s (h t ht)⟩

/-- All sides in the plane `i` have a normal of the sign `s` (for instance: they have only one normal). -/
def OneSign (lab : V → Place) (T : Finset (Finset V)) (i : Fin 3) (s : Bool) : Prop := ∀ t ∈ T, Side lab i t → ∃ v ∈ t, lab v = plane i s

theorem oneSign_hits (hT : ∀ t ∈ T, G.IsNClique 3 t) {i : Fin 3} {s : Bool} (h : OneSign lab T i s) {q : Fin 4} (hq : pos q i = s) : ∀ t ∈ T, Side lab i t → ∃ v ∈ t, lab v = inner q := fun t ht hs => by
  obtain ⟨v, hv, r, e, k, w⟩ := side_word hm (hT t ht) hs
  obtain ⟨u, hu, e'⟩ := h t ht hs
  have : u = v := by by_contra n; obtain ⟨q, hq⟩ := k u hu n; rw [e'] at hq; cases hq
  subst this
  rw [e] at e'; injection e' with _ e'
  exact (w q).2 (hq.trans e'.symm)

/-- **One plane whose sides have normals of one sign only**: at least two interior triples. -/
theorem two_triples (hT : ∀ t ∈ T, G.IsNClique 3 t) (hR : ∀ q i, ∃ t ∈ T, Omits lab q i t) {i : Fin 3} {s : Bool} (h : OneSign lab T i s) : ∃ S ⊆ T, S.card = 2 ∧ ∀ t ∈ S, Triple lab t := by
  obtain ⟨S, a, b, c⟩ := count hm hT hR (Finset.univ.filter fun q => pos q i = s) fun q hq => ⟨i, oneSign_hits hm hT h (Finset.mem_filter.1 hq).2⟩
  have : ∀ i s, (Finset.univ.filter fun q => pos q i = s).card = 2 := by decide
  exact ⟨S, a, b.trans (this i s), c⟩

/-- **Two such planes**: at least three interior triples (087, end of section 2). -/
theorem three_triples (hT : ∀ t ∈ T, G.IsNClique 3 t) (hR : ∀ q i, ∃ t ∈ T, Omits lab q i t) {i j : Fin 3} (ij : i ≠ j) {s r : Bool} (h : OneSign lab T i s) (h' : OneSign lab T j r) :
    ∃ S ⊆ T, S.card = 3 ∧ ∀ t ∈ S, Triple lab t := by
  obtain ⟨S, a, b, c⟩ := count hm hT hR (Finset.univ.filter fun q => pos q i = s ∨ pos q j = r) fun q hq => by
    rcases (Finset.mem_filter.1 hq).2 with e | e
    exacts [⟨i, oneSign_hits hm hT h e⟩, ⟨j, oneSign_hits hm hT h' e⟩]
  have : ∀ i j, i ≠ j → ∀ s r, (Finset.univ.filter fun q => pos q i = s ∨ pos q j = r).card = 3 := by decide
  exact ⟨S, a, b.trans (this i j ij s r), c⟩

/-! ### The test -/

omit hm in
theorem avoid_iff : ∀ q i a, Avoid q i a = true ↔ (∀ j, a ≠ axis j) ∧ (∀ j s, a = plane j s → j = i) ∧ a ≠ inner q := by decide +kernel
omit hm in
theorem isAxis_iff : ∀ a, isAxis a = true ↔ ∃ j, a = axis j := by decide +kernel
omit hm in
theorem isPlane_iff : ∀ i a, isPlane i a = true ↔ ∃ s, a = plane i s := by decide +kernel
omit hm in
theorem isInner_iff : ∀ a, isInner a = true ↔ ∃ q, a = inner q := by decide +kernel

omit hm in
theorem trio_forall [DecidableEq V] {P : V → Prop} {t : V × V × V} : (∀ v ∈ trio t, P v) ↔ P t.1 ∧ P t.2.1 ∧ P t.2.2 := by simp [trio]
omit hm in
theorem trio_exists [DecidableEq V] {P : V → Prop} {t : V × V × V} : (∃ v ∈ trio t, P v) ↔ P t.1 ∨ P t.2.1 ∨ P t.2.2 := by simp [trio]
omit hm in
theorem mem_basesOf [DecidableEq V] {L : List (V × V × V)} {t : Finset V} : t ∈ basesOf L ↔ ∃ u ∈ L, trio u = t := by simp [basesOf]

omit hm in
theorem sideB_iff [DecidableEq V] {i : Fin 3} {t : V × V × V} : sideB lab i t = true ↔ Side lab i (trio t) := by
  have n : ∀ a, (!isAxis a) = true ↔ ∀ j, a ≠ axis j := by decide +kernel
  unfold Side sideB
  rw [trio_forall, trio_exists]
  simp only [Bool.and_eq_true, Bool.or_eq_true, n, isPlane_iff, and_assoc, or_assoc]

omit hm in
theorem commonB_iff [DecidableEq V] {t u : V × V × V} : commonB lab t u = true ↔ ∃ v ∈ trio t, v ∈ trio u ∧ ∃ q, lab v = inner q := by
  have m : ∀ v, v ∈ trio u ↔ v = u.1 ∨ v = u.2.1 ∨ v = u.2.2 := fun v => by simp [trio]
  rw [trio_exists]
  simp only [commonB, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true, isInner_iff, beq_iff_eq, m, or_assoc]
  simp only [and_comm]

omit hm in
/-- **The program decides the four conditions**, for triples of three different numbers. -/
theorem passes_iff [Fintype V] [DecidableEq V] {F : Fin 3 → V} {L : List (V × V × V)} (hL : ∀ t ∈ L, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) : passes lab F L = true ↔ Form lab F (basesOf L) := by
  have all3 : ∀ {P : Fin 3 → Bool}, ([0, 1, 2].all P = true ↔ ∀ i, P i = true) := fun {P} => by simp [Fin.forall_fin_succ]
  have all4 : ∀ {P : Fin 4 → Bool}, ([0, 1, 2, 3].all P = true ↔ ∀ i, P i = true) := fun {P} => by simp [Fin.forall_fin_succ]
  have h2 : (L.all fun t => May (lab t.1) (lab t.2.1) && May (lab t.1) (lab t.2.2) && May (lab t.2.1) (lab t.2.2)) = true ↔
      ∀ t ∈ basesOf L, ∀ v ∈ t, ∀ w ∈ t, v ≠ w → May (lab v) (lab w) = true := by
    simp only [List.all_eq_true, Bool.and_eq_true]
    constructor
    · intro h t ht
      obtain ⟨u, hu, rfl⟩ := mem_basesOf.1 ht
      obtain ⟨⟨a, b⟩, c⟩ := h u hu
      have a' := may_symm _ _ ▸ a; have b' := may_symm _ _ ▸ b; have c' := may_symm _ _ ▸ c
      simp only [trio_forall]
      exact ⟨⟨fun n => absurd rfl n, fun _ => a, fun _ => b⟩, ⟨fun _ => a', fun n => absurd rfl n, fun _ => c⟩, fun _ => b', fun _ => c', fun n => absurd rfl n⟩
    · intro h u hu
      have := h _ (mem_basesOf.2 ⟨u, hu, rfl⟩)
      simp only [trio_forall] at this
      obtain ⟨n1, n2, n3⟩ := hL u hu
      exact ⟨⟨this.1.2.1 n1, this.1.2.2 n2⟩, this.2.1.2.2 n3⟩
  have h3 : (L.all fun t => L.all fun u => [0, 1, 2].all fun i => !(sideB lab i t && sideB lab i u && commonB lab t u) || decide (trio t = trio u)) = true ↔
      ∀ t ∈ basesOf L, ∀ t' ∈ basesOf L, ∀ i, Side lab i t → Side lab i t' → (∃ v ∈ t, v ∈ t' ∧ ∃ q, lab v = inner q) → t = t' := by
    have k : ∀ i t u, (!(sideB lab i t && sideB lab i u && commonB lab t u) || decide (trio t = trio u)) = true ↔
        (Side lab i (trio t) → Side lab i (trio u) → (∃ v ∈ trio t, v ∈ trio u ∧ ∃ q, lab v = inner q) → trio t = trio u) := fun i t u => by
      rw [← sideB_iff, ← sideB_iff, ← commonB_iff]
      cases sideB lab i t <;> cases sideB lab i u <;> cases commonB lab t u <;> simp
    simp only [List.all_eq_true (l := L), all3, k]
    constructor
    · intro h t ht t' ht'
      obtain ⟨u, hu, rfl⟩ := mem_basesOf.1 ht; obtain ⟨u', hu', rfl⟩ := mem_basesOf.1 ht'
      exact h u hu u' hu'
    · exact fun h u hu u' hu' => h _ (mem_basesOf.2 ⟨u, hu, rfl⟩) _ (mem_basesOf.2 ⟨u', hu', rfl⟩)
  have h4 : ([0, 1, 2, 3].all fun q => [0, 1, 2].all fun i => L.any fun t => Avoid q i (lab t.1) && Avoid q i (lab t.2.1) && Avoid q i (lab t.2.2)) = true ↔ ∀ q i, ∃ t ∈ basesOf L, Omits lab q i t := by
    have k : ∀ q i t, (Avoid q i (lab t.1) && Avoid q i (lab t.2.1) && Avoid q i (lab t.2.2)) = true ↔ Omits lab q i (trio t) := fun q i t => by
      unfold Omits; simp only [trio_forall, Bool.and_eq_true, avoid_iff]; tauto
    simp only [all3, all4, List.any_eq_true, k]
    refine forall_congr' fun q => forall_congr' fun i => ⟨fun ⟨t, ht, o⟩ => ⟨_, mem_basesOf.2 ⟨t, ht, rfl⟩, o⟩, fun ⟨t, ht, o⟩ => ?_⟩
    obtain ⟨u, hu, rfl⟩ := mem_basesOf.1 ht; exact ⟨u, hu, o⟩
  unfold passes
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, h2, h3, h4, decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨⟨a, b⟩, c⟩, d⟩⟩

omit hm

/-! ### No rule by labels alone does better -/

theorem octant_of : ∀ i j : Fin 3, i ≠ j → ∀ s r, ∃ q, s ≠ pos q i ∧ r ≠ pos q j := by decide

/-- A set of labels, no two possible for a right angle, with the axis `i`, is part of one of the selections of the repair test. -/
theorem in_sel {S : Set Place} (hS : ∀ a ∈ S, ∀ b ∈ S, May a b = false) {i : Fin 3} (hi : axis i ∈ S) : ∃ q, ∀ a ∈ S, Sel q i a = true := by
  have ax : ∀ j, axis j ∈ S → j = i := fun j hj => by have := hS _ hj _ hi; simpa [May] using this
  have pl : ∀ j s, plane j s ∈ S → j ≠ i := fun j s hj e => by have := hS _ hi _ hj; simp [May, e] at this
  by_cases h : ∃ q, inner q ∈ S
  · obtain ⟨q, hq⟩ := h
    refine ⟨q, fun a ha => ?_⟩
    rcases a with j | ⟨j, s⟩ | r
    · simpa [Sel] using ax j ha
    · have := hS _ hq _ ha; have n := pl j s ha
      simp only [May, decide_eq_false_iff_not] at this
      simp only [Sel, decide_eq_true_eq]; exact ⟨n, fun e => this e.symm⟩
    · have := hS _ ha _ hq; simpa [May, Sel] using this
  · -- in each of the two other planes one sign
    have one : ∀ j, ∃ s, ∀ r, plane j r ∈ S → r = s := fun j => by
      by_cases k : ∃ s, plane j s ∈ S
      · obtain ⟨s, hs⟩ := k; exact ⟨s, fun r hr => by have := hS _ hr _ hs; simpa [May] using this⟩
      · exact ⟨true, fun r hr => absurd ⟨r, hr⟩ k⟩
    choose f hf using one
    obtain ⟨j, k, jk, hj⟩ : ∃ j k : Fin 3, j ≠ k ∧ ∀ l, l ≠ i → l = j ∨ l = k := by clear * -; revert i; decide
    obtain ⟨q, q1, q2⟩ := octant_of j k jk (f j) (f k)
    refine ⟨q, fun a ha => ?_⟩
    rcases a with l | ⟨l, s⟩ | r
    · simpa [Sel] using ax l ha
    · have n := pl l s ha
      simp only [Sel, decide_eq_true_eq]
      refine ⟨n, ?_⟩
      rw [hf l s ha]
      rcases hj l n with rfl | rfl
      exacts [q1, q2]
    · exact absurd ⟨r, ha⟩ h

theorem omits_sel : ∀ q i a, (∀ j, a ≠ axis j) → (∀ j s, a = plane j s → j = i) → a ≠ inner q → Sel q i a = false := by decide +kernel

/-- **The repair test is the strongest test that looks only at the labels**: if the list passes it and contains the frame, every set of labels, no two of them possible for a right angle, misses some listed base. -/
theorem strongest (hR : ∀ q i, ∃ t ∈ T, Omits lab q i t) (hF : ∃ t ∈ T, ∀ v ∈ t, ∃ j, lab v = axis j) (S : Set Place) (hS : ∀ a ∈ S, ∀ b ∈ S, May a b = false) : ∃ t ∈ T, ∀ v ∈ t, lab v ∉ S := by
  by_cases h : ∃ i, axis i ∈ S
  · obtain ⟨i, hi⟩ := h
    obtain ⟨q, hq⟩ := in_sel hS hi
    obtain ⟨t, ht, a, b, c⟩ := hR q i
    refine ⟨t, ht, fun v hv m => ?_⟩
    have := hq _ m; rw [omits_sel q i _ (a v hv) (b v hv) (c v hv)] at this; cases this
  · obtain ⟨t, ht, a⟩ := hF
    refine ⟨t, ht, fun v hv m => h ?_⟩
    obtain ⟨j, hj⟩ := a v hv; exact ⟨j, hj ▸ m⟩

end

end RootedFrames
