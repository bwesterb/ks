import TwoTerminals.Main
import TwoTerminals.FiveMain

/-!
# Controls
-/

open scoped InnerProductSpace LinearAlgebra.Projectivization
open TriangleRules Exchange Cutting
open SevenApart (NoSquare)

namespace TwoTerminals.Examples

/-! ### Five bases and `|cos| = 3/5`: 0.69 cannot be replaced by a number below 0.6 -/

open Classical in
/-- The line through `(a, b, c)`. -/
noncomputable def l (a b c : ℝ) : Line :=
  if h : vr a b c ≠ 0 then Projectivization.mk ℝ (vr a b c) h else (Projectivization.mk ℝ (vr 1 0 0) fun h => by
    have := vr_inner 1 0 0 1 0 0; rw [h, inner_zero_left] at this; norm_num at this)

theorem nz {a b c : ℝ} (h : a * a + b * b + c * c ≠ 0) : vr a b c ≠ 0 := fun h' => h (by rw [← vr_inner, h', inner_zero_left])

theorem orth {a b c a' b' c' : ℝ} (h : a * a' + b * b' + c * c' = 0) (h1 : a * a + b * b + c * c ≠ 0) (h2 : a' * a' + b' * b' + c' * c' ≠ 0) :
    ⟪vecOf (l a b c), vecOf (l a' b' c')⟫_ℝ = 0 := by
  unfold l
  rw [dite_eq_left (nz h1), dite_eq_left (nz h2)]
  exact rep_orth _ _ (by rw [vr_inner, h])

theorem absCos_l {a b c a' b' c' p : ℝ} (hp : 0 ≤ p) (h1 : a * a + b * b + c * c ≠ 0) (h2 : a' * a' + b' * b' + c' * c' ≠ 0)
    (h : (a * a' + b * b' + c * c') ^ 2 = p ^ 2 * ((a * a + b * b + c * c) * (a' * a' + b' * b' + c' * c'))) :
    absCos (vecOf (l a b c)) (vecOf (l a' b' c')) = p := by
  unfold l
  rw [dite_eq_left (nz h1), dite_eq_left (nz h2)]
  obtain ⟨r, r0, hr⟩ := rep_mk _ (nz h1)
  obtain ⟨s, s0, hs⟩ := rep_mk _ (nz h2)
  rw [hr, hs, absCos, ← Real.sqrt_sq hp]
  congr 1
  unfold ThreeSquares.cosSq
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [real_inner_smul_left, real_inner_smul_right, vr_inner]
  rw [div_eq_iff (by positivity)]
  linear_combination r ^ 2 * s ^ 2 * h

open Classical in
theorem base {a b c a' b' c' a'' b'' c'' : ℝ} (h1 : a * a + b * b + c * c ≠ 0) (h2 : a' * a' + b' * b' + c' * c' ≠ 0)
    (h3 : a'' * a'' + b'' * b'' + c'' * c'' ≠ 0) (h : a * a' + b * b' + c * c' = 0) (h' : a * a'' + b * b'' + c * c'' = 0)
    (h'' : a' * a'' + b' * b'' + c' * c'' = 0) : IsBase vecOf {l a b c, l a' b' c', l a'' b'' c''} := by
  have o1 := orth h h1 h2
  have o2 := orth h' h1 h3
  have o3 := orth h'' h2 h3
  exact SimpleGraph.is3Clique_iff.2 ⟨_, _, _, ⟨ne_of_orth o1, o1⟩, ⟨ne_of_orth o2, o2⟩, ⟨ne_of_orth o3, o3⟩, rfl⟩

/-- **`|cos| = 3/5` with five bases does not extend**: `(0,1,2)` and `(0,1,-2)`. -/
theorem three_fifths : Attained 5 (3 / 5) := by
  classical
  refine ⟨l 0 1 2, l 0 1 (-2), {{l 1 (-2) (-2), l 2 (-1) 2, l 2 2 (-1)}, {l 0 1 (-1), l 0 1 1, l 1 0 0}, {l 1 0 1, l 1 1 (-1), l 1 (-2) (-1)},
    {l 1 0 (-1), l 1 1 1, l 1 (-2) 1}, {l 1 (-1) 1, l 1 0 (-1), l 1 2 1}}, ?_, ?_, Finset.card_le_five,
    absCos_l (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  · intro h
    have := absCos_l (a := 0) (b := 1) (c := 2) (a' := 0) (b' := 1) (c' := -2) (p := 3 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← h, absCos_l (p := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)] at this
    norm_num at this
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> exact base (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rintro ⟨c, c1, ca, cb, h⟩
    have no : ∀ {a b c' a' b' d : ℝ}, l a b c' ∈ c → l a' b' d ∈ c → a * a' + b * b' + c' * d = 0 → a * a + b * b + c' * c' ≠ 0 →
        a' * a' + b' * b' + d * d ≠ 0 → False := fun h1 h2 h3 h4 h5 => c1 _ h1 _ h2 (ne_of_orth (orth h3 h4 h5)) (orth h3 h4 h5)
    have g : ∀ {p q r : Line}, (∃ y ∈ ({p, q, r} : Finset Line), y ∈ c) → p ∈ c ∨ q ∈ c ∨ r ∈ c := by
      rintro p q r ⟨y, hy, hc⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      exacts [Or.inl hc, Or.inr (Or.inl hc), Or.inr (Or.inr hc)]
    have h1 := g (h _ (Finset.mem_insert_self _ _))
    have h2 := g (h _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have h3 := g (h _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
    have h4 := g (h _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))
    have h5 := g (h _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))))
    have h1 := h1.imp_right fun h1 => h1.resolve_right fun k => no ca k (by norm_num) (by norm_num) (by norm_num)
    have h2 := h2.imp_right fun h2 => h2.resolve_right fun k => no ca k (by norm_num) (by norm_num) (by norm_num)
    have h3 := h3.imp_right fun h3 => h3.resolve_right fun k => no cb k (by norm_num) (by norm_num) (by norm_num)
    have h4 := h4.imp_right fun h4 => h4.resolve_right fun k => no ca k (by norm_num) (by norm_num) (by norm_num)
    have h5 := h5.imp_right fun h5 => h5.resolve_right fun k => no cb k (by norm_num) (by norm_num) (by norm_num)
    rcases h4 with h4 | h4
    · rcases h3 with h3 | h3
      · exact no h3 h4 (by norm_num) (by norm_num) (by norm_num)
      · rcases h2 with h2 | h2
        · rcases h1 with h1 | h1
          · exact no h1 h2 (by norm_num) (by norm_num) (by norm_num)
          · exact no h1 h4 (by norm_num) (by norm_num) (by norm_num)
        · exact no h2 h3 (by norm_num) (by norm_num) (by norm_num)
    · rcases h2 with h2 | h2
      · exact no h2 h4 (by norm_num) (by norm_num) (by norm_num)
      · rcases h5 with h5 | h5
        · exact no h2 h5 (by norm_num) (by norm_num) (by norm_num)
        · exact no h4 h5 (by norm_num) (by norm_num) (by norm_num)

/-- No bound below `3/5` is enough for five bases. -/
theorem not_below {p : ℝ} (hp : p < 3 / 5) : ¬∀ (V : Type) (x : V → E) (F : Finset (Finset V)) (a b : V), IsRays x → (∀ t ∈ F, IsBase x t) →
    F.card ≤ 5 → a ≠ b → p < absCos (x a) (x b) → Extends x a b F := fun h => by
  obtain ⟨a, b, F, h1, h2, h3, h4, h5⟩ := three_fifths
  exact h5 (h Line vecOf F a b isRays_all h2 h3 h1 (by rw [h4]; exact hp))

/-- The hypotheses of `five_bases` can be met, with `(0,0,1)`, `(0,3,4)` and the coordinate axes (`|cos| = 4/5`). -/
theorem hypotheses_met : ∃ (a b : Line) (F : Finset (Finset Line)), F.Nonempty ∧ (∀ t ∈ F, IsBase vecOf t) ∧ F.card ≤ 5 ∧ a ≠ b ∧
    69 / 100 ≤ absCos (vecOf a) (vecOf b) ∧ Extends vecOf a b F := by
  classical
  have hF : ∀ t ∈ ({{l 1 0 0, l 0 1 0, l 0 0 1}} : Finset (Finset Line)), IsBase vecOf t := by
    intro t ht
    rw [Finset.mem_singleton] at ht; subst ht
    exact base (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : absCos (vecOf (l 0 0 1)) (vecOf (l 0 3 4)) = 4 / 5 := absCos_l (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ne : l 0 0 1 ≠ l 0 3 4 := fun h => by
    rw [← h, absCos_l (p := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)] at e
    norm_num at e
  exact ⟨_, _, _, Finset.singleton_nonempty _, hF, by simp, ne, by rw [e]; norm_num,
    five_bases isRays_all hF (by simp) ne (by rw [e]; norm_num)⟩

/-! ### Three reduced triples are too many -/

/-- The last pattern, with a third point (12, 13, 14) for each of its three pairs. -/
def edges : List (Fin 15 × Fin 15) := [(0, 1), (0, 12), (1, 12), (2, 3), (2, 13), (3, 13), (4, 5), (4, 14), (5, 14), (6, 7), (6, 8), (7, 8), (9, 10),
  (9, 11), (10, 11), (0, 2), (0, 6), (1, 4), (1, 9), (2, 10), (3, 5), (3, 7), (4, 8), (5, 11)]

def H : SimpleGraph (Fin 15) where
  Adj a b := (edges.contains (a, b) || edges.contains (b, a)) = true
  symm := ⟨fun a b h => by rw [Bool.or_comm]; exact h⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel H.Adj := fun a b => inferInstanceAs (Decidable ((edges.contains (a, b) || edges.contains (b, a)) = true))

theorem noSquare_H : NoSquare H := by
  have : ∀ a b, H.Adj a b → ∀ c, a ≠ c → H.Adj b c → ∀ d, b ≠ d → H.Adj c d → ¬H.Adj d a := by decide +kernel
  exact fun a b c d h1 h2 h3 h4 h5 => this a b h3 c h1 h4 d h2 h5

def tri5 : Finset (Finset (Fin 15)) := {{0, 1, 12}, {2, 3, 13}, {4, 5, 14}, {6, 7, 8}, {9, 10, 11}}

theorem tri5_two : ∀ t ∈ tri5, ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ a < 12 ∧ b < 12 := by
  intro t ht
  simp only [tri5, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  exacts [⟨0, by simp, 1, by simp, by decide⟩, ⟨2, by simp, 3, by simp, by decide⟩, ⟨4, by simp, 5, by simp, by decide⟩,
    ⟨6, by simp, 7, by simp, by decide⟩, ⟨9, by simp, 10, by simp, by decide⟩]

theorem tri5_clique : ∀ t ∈ tri5, H.IsNClique 3 t := by
  intro t ht
  simp only [tri5, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    exact SimpleGraph.is3Clique_iff.2 ⟨_, _, _, by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

theorem tri5_mem : {0, 1, 12} ∈ tri5 ∧ {2, 3, 13} ∈ tri5 ∧ {4, 5, 14} ∈ tri5 ∧ {6, 7, 8} ∈ tri5 ∧ {9, 10, 11} ∈ tri5 := by simp [tri5]

theorem tri5_card : tri5.card = 5 := by decide +kernel

theorem tri5_three : (tri5.filter fun t => ∃ a ∈ t, ¬a < 12).card = 3 := by decide +kernel

theorem tri5_hit : ∀ a ∈ ({0, 1, 12} : Finset (Fin 15)), a < 12 → ∀ b ∈ ({2, 3, 13} : Finset (Fin 15)), b < 12 →
    ∀ d ∈ ({4, 5, 14} : Finset (Fin 15)), d < 12 → ∀ e ∈ ({6, 7, 8} : Finset (Fin 15)), ∀ f ∈ ({9, 10, 11} : Finset (Fin 15)),
      H.Adj a b ∨ H.Adj a d ∨ H.Adj a e ∨ H.Adj a f ∨ H.Adj b d ∨ H.Adj b e ∨ H.Adj b f ∨ H.Adj d e ∨ H.Adj d f ∨ H.Adj e f := by decide +kernel

theorem card_filter_iff {α : Type} (F : Finset α) {p q : α → Prop} {_ : DecidablePred p} {_ : DecidablePred q} (h : ∀ t, p t ↔ q t) :
    (F.filter p).card = (F.filter q).card := by
  congr 1; ext t; rw [Finset.mem_filter, Finset.mem_filter, h]

attribute [local irreducible] tri5 in
open Classical in
/-- `two_reduced` is false with three reduced triples: a graph without 4-cycles and five triangles, three of them with a point that is not
available, without an independent set of available points that meets them all. -/
theorem three_reduced_fail : ∃ (G : SimpleGraph (Fin 15)) (F : Finset (Finset (Fin 15))) (A : Set (Fin 15)), NoSquare G ∧
    (∀ t ∈ F, G.IsNClique 3 t) ∧ F.card = 5 ∧ (∀ t ∈ F, ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ a ∈ A ∧ b ∈ A) ∧ {t ∈ F | ∃ a ∈ t, a ∉ A}.card = 3 ∧
      ¬∃ c : Set (Fin 15), c ⊆ A ∧ (∀ a ∈ c, ∀ b ∈ c, ¬G.Adj a b) ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c := by
  refine ⟨H, tri5, {a | a < 12}, noSquare_H, ?_, tri5_card, ?_, ?_, ?_⟩
  · exact tri5_clique
  · exact tri5_two
  · refine Eq.trans ?_ tri5_three
    apply card_filter_iff
    intro t
    simp only [Set.mem_ofPred_eq]
  · rintro ⟨c, c1, c2, c3⟩
    obtain ⟨a, ha, ca⟩ := c3 _ tri5_mem.1
    obtain ⟨b, hb, cb⟩ := c3 _ tri5_mem.2.1
    obtain ⟨d, hd, cd⟩ := c3 _ tri5_mem.2.2.1
    obtain ⟨e, he, ce⟩ := c3 _ tri5_mem.2.2.2.1
    obtain ⟨f, hf, cf⟩ := c3 _ tri5_mem.2.2.2.2
    rcases tri5_hit a ha (c1 ca) b hb (c1 cb) d hd (c1 cd) e he f hf with h | h | h | h | h | h | h | h | h | h
    exacts [c2 _ ca _ cb h, c2 _ ca _ cd h, c2 _ ca _ ce h, c2 _ ca _ cf h, c2 _ cb _ cd h, c2 _ cb _ ce h, c2 _ cb _ cf h, c2 _ cd _ ce h,
      c2 _ cd _ cf h, c2 _ ce _ cf h]

end TwoTerminals.Examples
