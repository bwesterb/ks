import TwoThreefold.Graph

/-!
# The table of forms (math-model 056n, sections 1 and 2)

Everything here is proved from `Form` alone, without geometry: the list of initial graphs in `high_frame.py` rests on it.

* `Form.count`: `N = 11 + a + m` and `p = 32 - N - δ`, with `1 ≤ g ≤ 4`, `14 ≤ m ≤ 18`, `26 ≤ N`;
* `Form.side_words`, `Form.triple_words`: the octant words of the seven remaining bases;
* `Form.blocked_octant`: an octant in all interior triples is missed by a side of every label;
* `Form.one_normal`, `Form.one_side`: which coincidences are possible.
-/

open Classical
open SixResidual (times pos)

namespace TwoThreefold

open Place

variable {V : Type} [Fintype V] {G : SimpleGraph V} {place : V → Place} {p : Fin 3 → V} {l : Fin 3 → V → ℝ}

/-! ### Any frame that is a base -/

namespace Placed
variable (P : Placed G place p l)
include P

lemma sq : NoSquare G := P.square

lemma axis_place (i : Fin 3) : place (p i) = axis i := (P.axis_iff i _).2 rfl

lemma inj : Function.Injective p := fun i j h => by
  have := P.axis_place i; rw [h, P.axis_place j] at this; cases this; rfl

lemma axes_adj {i j : Fin 3} (h : i ≠ j) : G.Adj (p i) (p j) := (P.axis_adj i _).2 (Or.inl ⟨j, h.symm, rfl⟩)

lemma of_plane {v : V} {i : Fin 3} {s : Bool} (h : place v = plane i s) : G.Adj (p i) v := (P.axis_adj i v).2 (Or.inr ⟨s, h⟩)

/-- The frame is a base. -/
lemma frame_base : Finset.univ.image p ∈ bases G := by
  refine mem_bases.2 ⟨fun v hv w hw hvw => ?_, by rw [Finset.card_image_of_injective _ P.inj]; rfl⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hw
  exact P.axes_adj fun h => hvw (by rw [h])

/-- A base through the axis `i` other than the frame: its two other rays are plane rays with opposite signs. -/
lemma wing {t : Finset V} (ht : t ∈ bases G) (htB : t ≠ Finset.univ.image p) {i : Fin 3} (hi : p i ∈ t) {v : V} (hv : v ∈ t)
    (hvi : v ≠ p i) : ∃ s, place v = plane i s := by
  rcases (P.axis_adj i v).1 ((mem_bases.1 ht).1 _ hi v hv hvi.symm) with ⟨j, hj, rfl⟩ | h
  · exact absurd (base_eq P.sq ht P.frame_base hvi hv hi (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))) htB
  · exact h

/-- A base with an interior ray contains no axis. -/
lemma no_axis {t : Finset V} (ht : t ∈ bases G) {v : V} {q : Fin 4} (hv : v ∈ t) (hq : place v = inner q) (i : Fin 3) : p i ∉ t := by
  intro hi
  have ne : p i ≠ v := by rintro rfl; rw [P.axis_place] at hq; cases hq
  rcases (P.axis_adj i v).1 ((mem_bases.1 ht).1 _ hi v hv ne) with ⟨j, -, rfl⟩ | ⟨s, h⟩
  · rw [P.axis_place] at hq; cases hq
  · rw [h] at hq; cases hq

/-- A base without an axis has at most one plane ray. -/
lemma one_plane {t : Finset V} (ht : t ∈ bases G) (hax : ∀ j, p j ∉ t) {v w : V} {i j : Fin 3} {s s' : Bool} (hv : v ∈ t) (hw : w ∈ t)
    (h1 : place v = plane i s) (h2 : place w = plane j s') : v = w := by
  by_contra hvw
  obtain ⟨rfl, -⟩ := P.plane_adj v w i j s s' ((mem_bases.1 ht).1 v hv w hw hvw) h1 h2
  exact hax i (close P.sq ht hv hw hvw (P.of_plane h1) (P.of_plane h2))

/-- **An interior ray has at most one neighbour in every plane.** -/
theorem one_normal {u h h' : V} {i : Fin 3} {q : Fin 4} {s s' : Bool} (hu : place u = inner q) (h1 : place h = plane i s)
    (h2 : place h' = plane i s') (a1 : G.Adj u h) (a2 : G.Adj u h') : h = h' := by
  by_contra hne
  exact P.square u h (p i) h' (by rintro rfl; rw [P.axis_place] at hu; cases hu) hne a1 (P.of_plane h1).symm (P.of_plane h2) a2.symm

/-- **An interior ray is in at most one side of each label.** -/
theorem one_side {u : V} {i : Fin 3} {q : Fin 4} (hu : place u = inner q) {t t' : Finset V} (ht : t ∈ sides G place p i)
    (ht' : t' ∈ sides G place p i) (h1 : u ∈ t) (h2 : u ∈ t') : t = t' := by
  obtain ⟨tb, -, h, hh, s, hs⟩ := Finset.mem_filter.1 ht
  obtain ⟨tb', -, h', hh', s', hs'⟩ := Finset.mem_filter.1 ht'
  have ne : ∀ {h s}, place h = plane i s → u ≠ h := by rintro h s hs rfl; rw [hu] at hs; cases hs
  obtain rfl := P.one_normal hu hs hs' ((mem_bases.1 tb).1 u h1 h hh (ne hs)) ((mem_bases.1 tb').1 u h2 h' hh' (ne hs'))
  exact base_eq P.sq tb tb' (ne hs) h1 hh h2 hh'

/-- **The word of a side**: with the plane ray `h` of sign `s` it has one ray in each of the two octants of sign `s`. -/
theorem side_words {t : Finset V} {i : Fin 3} (ht : t ∈ sides G place p i) {h : V} {s : Bool} (hh : h ∈ t) (hs : place h = plane i s) (q : Fin 4) :
    (∃ v ∈ t, place v = inner q) ↔ pos q i = s := by
  obtain ⟨tb, hax, -⟩ := Finset.mem_filter.1 ht
  constructor
  · rintro ⟨v, hv, hq⟩
    exact P.normal_adj h v i s q ((mem_bases.1 tb).1 h hh v hv (by rintro rfl; rw [hs] at hq; cases hq)) hs hq
  · intro hq
    -- the two other rays are interior, in different octants of the sign `s`
    have inn : ∀ v ∈ t, v ≠ h → ∃ q', place v = inner q' ∧ pos q' i = s := by
      intro v hv hvh
      rcases hp : place v with j | ⟨j, s'⟩ | q'
      · exact absurd ((P.axis_iff j v).1 hp ▸ hv) (hax j)
      · exact absurd (P.one_plane tb hax hv hh hp hs) hvh
      · exact ⟨q', rfl, P.normal_adj h v i s q' ((mem_bases.1 tb).1 h hh v hv hvh.symm) hs hp⟩
    obtain ⟨v, hv, vh, -⟩ := third tb h h
    obtain ⟨w, hw, wh, wv⟩ := third tb h v
    obtain ⟨a, ha, sa⟩ := inn v hv vh
    obtain ⟨b, hb, sb⟩ := inn w hw wh
    have ab := P.inner_adj v w a b ((mem_bases.1 tb).1 v hv w hw wv.symm) ha hb
    have : q = a ∨ q = b := by
      rw [← hq] at sa sb
      clear * - sa sb ab; revert q a b i; decide
    rcases this with rfl | rfl
    exacts [⟨v, hv, ha⟩, ⟨w, hw, hb⟩]

/-- **The word of an interior triple**: exactly one octant is absent. -/
theorem triple_words {t : Finset V} (ht : t ∈ bases G) (hin : ∀ v ∈ t, ∃ q, place v = inner q) :
    ∃ m : Fin 4, ∀ q, (∃ v ∈ t, place v = inner q) ↔ q ≠ m := by
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := Finset.card_eq_three.1 (mem_bases.1 ht).2
  have adj := (mem_bases.1 ht).1
  obtain ⟨i, hi⟩ := hin a (by simp)
  obtain ⟨j, hj⟩ := hin b (by simp)
  obtain ⟨k, hk⟩ := hin c (by simp)
  have ij := P.inner_adj a b i j (adj a (by simp) b (by simp) ab) hi hj
  have ik := P.inner_adj a c i k (adj a (by simp) c (by simp) ac) hi hk
  have jk := P.inner_adj b c j k (adj b (by simp) c (by simp) bc) hj hk
  obtain ⟨m, hm⟩ : ∃ m : Fin 4, ∀ q, (q = i ∨ q = j ∨ q = k) ↔ q ≠ m := by clear * - ij ik jk; revert i j k; decide
  refine ⟨m, fun q => ?_⟩
  rw [← hm q]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, hi, hj, hk, inner.injEq]
  exact or_congr eq_comm (or_congr eq_comm eq_comm)

/-- **The sign test of 056 in this setting**: if every interior triple has a ray in the octant `q`, then for every label some side
has no ray in `q`. -/
theorem blocked_octant (hU : TriangleRules.GraphUncolourable G (bases G)) {q : Fin 4}
    (hq : ∀ t ∈ bases G, (∀ v ∈ t, ∃ q', place v = inner q') → ∃ v ∈ t, place v = inner q) (i : Fin 3) :
    ∃ t ∈ sides G place p i, ∀ v ∈ t, place v ≠ inner q := by
  by_contra hno
  push Not at hno
  obtain ⟨t, ht, miss⟩ := hU {v | place v = inner q ∨ v = p i ∨ ∃ j, j ≠ i ∧ place v = plane j (!pos q j)} (by
    have ax : ∀ v, (place v = inner q ∨ v = p i ∨ ∃ j, j ≠ i ∧ place v = plane j (!pos q j)) → ¬G.Adj (p i) v := by
      intro v hv a
      rcases (P.axis_adj i v).1 a with ⟨j, hj, rfl⟩ | ⟨s, hs⟩
      · rcases hv with h | h | ⟨k, -, h⟩
        · rw [P.axis_place] at h; cases h
        · exact hj (P.inj h)
        · rw [P.axis_place] at h; cases h
      · rcases hv with h | h | ⟨k, hk, h⟩
        · rw [hs] at h; cases h
        · rw [h, P.axis_place] at hs; cases hs
        · rw [hs] at h; cases h; exact hk rfl
    have np : ∀ {v w : V} {j : Fin 3}, place v = inner q → place w = plane j (!pos q j) → ¬G.Adj w v := fun hv hw a => by
      have := P.normal_adj _ _ _ _ _ a hw hv; simp at this
    rintro v hv w hw a
    rcases hv with hv | rfl | ⟨j, hj, hv⟩
    · rcases hw with hw | rfl | ⟨k, hk, hw⟩
      · exact P.inner_adj v w q q a hv hw rfl
      · exact ax v (Or.inl hv) a.symm
      · exact np hv hw a.symm
    · exact ax w hw a
    · rcases hw with hw | rfl | ⟨k, hk, hw⟩
      · exact np hw hv a
      · exact ax v (Or.inr (Or.inr ⟨j, hj, hv⟩)) a.symm
      · obtain ⟨rfl, h⟩ := P.plane_adj v w j k _ _ a hv hw; exact h rfl)
  have mi : p i ∉ t := fun h => miss _ h (Or.inr (Or.inl rfl))
  by_cases hax : ∃ j, p j ∈ t
  · obtain ⟨j, hj⟩ := hax
    have hji : j ≠ i := by rintro rfl; exact mi hj
    have tB : t ≠ Finset.univ.image p := by rintro rfl; exact mi (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    obtain ⟨v, hv, v1, -⟩ := third ht (p j) (p j)
    obtain ⟨w, hw, w1, w2⟩ := third ht (p j) v
    obtain ⟨s, hs⟩ := P.wing ht tB hj hv v1
    obtain ⟨s', hs'⟩ := P.wing ht tB hj hw w1
    have ss := (P.plane_adj v w j j s s' ((mem_bases.1 ht).1 v hv w hw w2.symm) hs hs').2
    have : s = !pos q j ∨ s' = !pos q j := by clear * - ss; revert ss; cases s <;> cases s' <;> cases pos q j <;> simp
    rcases this with rfl | rfl
    exacts [miss v hv (Or.inr (Or.inr ⟨j, hji, hs⟩)), miss w hw (Or.inr (Or.inr ⟨j, hji, hs'⟩))]
  push Not at hax
  by_cases hin : ∀ v ∈ t, ∃ q', place v = inner q'
  · obtain ⟨v, hv, h⟩ := hq t ht hin; exact miss v hv (Or.inl h)
  push Not at hin
  obtain ⟨h, hh, hn⟩ := hin
  rcases hp : place h with j | ⟨j, s⟩ | q'
  · exact hax j ((P.axis_iff j h).1 hp ▸ hh)
  · have ts : t ∈ sides G place p j := Finset.mem_filter.2 ⟨ht, hax, h, hh, s, hp⟩
    by_cases hs : pos q j = s
    · obtain ⟨v, hv, h⟩ := (P.side_words ts hh hp q).2 hs; exact miss v hv (Or.inl h)
    · by_cases hji : j = i
      · subst hji; obtain ⟨v, hv, h⟩ := hno t ts; exact miss v hv (Or.inl h)
      · exact miss h hh (Or.inr (Or.inr ⟨j, hji, by rw [hp]; congr 1; revert hs; cases s <;> cases pos q j <;> simp⟩))
  · exact hn q' hp

end Placed
end TwoThreefold
