import NoFourTies.Main
import NoFourTies.Certificate
import AtMost37.Examples

/-!
# Controls

* `sign_needed`: a graph that satisfies every hypothesis of the finite statement, has 34 extra pairs, no
  colouring and no strict cycle, but a sign contradiction (seven equations).  So the hypotheses can be met, there
  are graphs without a colouring, and the sign test cannot be left out (found by `num/fc3.cpp`).
* `trivial_rules`: the sign equations of a graph with an embedding do have a solution (one base, one more ray).
-/

namespace NoFourTies.Examples

open Classical TriangleRules EndPrices EndPrices.Examples AtMost37 AtMost37.Examples
open ThreeLoose (numExtra)

def rows34 : List ℕ := [67109382, 8454405, 269746179, 16496, 68159528, 276828184, 532872, 16810304, 133314, 31745, 17304064, 1808, 33563168, 134222400, 492040, 1130624, 33603586, 136593664, 4341764, 15729728, 2654228, 35258368, 76283904, 4718626, 503317632, 86052864, 54525969, 285351936, 150994980]

/-- Digit `29 - u` of number `v`: a height of `u` around `v` that every arrow raises. -/
def heights : List ℕ := [99996867667979997998979988767, 99969988768997976667889679699, 99979977877998977879787797787, 96699978899799679799886976989, 59999966996555597798676687666, 79999987997778799889889897787, 68878899996676689666799796697, 78877899979988978779987978999, 86769999969588866675797959697, 78899996699999697979668798967, 65596569969978967885976957869, 99986769569978659998999757967, 69996557667899599997896976877, 97597568768799969796999968859, 99978869869779999996799768767, 96579976897697599697685796989, 87898996676999699979768996766, 95576578697997569997867765859, 98799877877999798999777898799, 78998979897877779899999979999, 96576879859969768755999696596, 87878797977999977787998997877, 99777997877989977877989998777, 97898779979899789787899997798, 78978997897877799897999999999, 79578556975768786779655559969, 78897869796986797679666769997, 69686799987787788699986967999, 89798779789879797999878779899]

def ht (v u : Fin 29) : ℕ := heights.getD v.val 0 / 10 ^ (28 - u.val) % 10

def cert34 : List (Eqn (Fin 29)) := [.four 10 11 9 24 4 9, .four 6 7 3 8 8 24, .four 14 17 3 9 8 27, .base 5 12 24 27 28, .base 27 24 9 12 13, .four 10 11 9 24 4 8, .base 5 3 24 27 28]

theorem good34 : Good rows34 := good_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

theorem fits34 : Fits rows34 := by unfold Fits; decide +kernel

theorem layout34 : Layout (graph rows34 good34) places := by
  refine ⟨noSquare _, fits34.1, fits_only _ fits34, fits_ties _ fits34, ?_⟩
  intro v u hvu
  rw [partner_eq] at hvu
  rw [EndPrices.Examples.kk_eq, EndPrices.Examples.kk_eq]
  revert v u
  decide +kernel

theorem extra34 : numExtra (graph rows34 good34) = 34 := by
  have h1 := numExtra_eq good34
  have h2 : ∑ v, mB rows34 v = 68 := by decide +kernel
  omega

theorem sign34 : SignContradiction (graph rows34 good34) :=
  Eqn.contradiction_of_check (adj := adjB rows34) (fun _ _ h => h) (L := cert34) (by decide +kernel)

theorem up34 : ∀ v a, adjB rows34 a v = true → ∀ y, adjB rows34 a y = true → v ≠ y → ∀ w, adjB rows34 a w = true →
    adjB rows34 y w = true → v ≠ w → ∀ u, adjB rows34 u y = true → u ≠ w → ht v u < ht v w := by decide +kernel

theorem noStrict34 : ¬StrictCycle (graph rows34 good34) := by
  rintro ⟨v, u, h⟩
  have key : ∀ w, Relation.TransGen (StrictOrder.Arrow (graph rows34 good34) v) u w → ht v u < ht v w := by
    have one : ∀ {p q}, StrictOrder.Arrow (graph rows34 good34) v p q → ht v p < ht v q := by
      rintro p q ⟨hne, y, py, vy, vq, a, av, ay, aq, yq⟩
      exact up34 v a av y ay vy q aq yq vq p py hne
    intro w h
    induction h with
    | single h => exact one h
    | tail _ h ih => exact ih.trans (one h)
  exact lt_irrefl _ (key u h)

/-- The ways to put 1s in bow-tie `i`: the centre, or one wing of each base. -/
def tieC : Fin 4 → List (List (Fin 29))
  | 0 => [[9], [10, 12], [10, 13], [11, 12], [11, 13]]
  | 1 => [[14], [15, 17], [15, 18], [16, 17], [16, 18]]
  | 2 => [[19], [20, 22], [20, 23], [21, 22], [21, 23]]
  | 3 => [[24], [25, 27], [25, 28], [26, 27], [26, 28]]

/-- Two joined members. -/
def clash (l : List (Fin 29)) : Bool := l.any fun a => l.any fun b => adjB rows34 a b

theorem allClash : ∀ a ∈ tieC 0, ∀ b ∈ tieC 1, clash (a ++ b) = false → ∀ c ∈ tieC 2, clash (a ++ b ++ c) = false →
    ∀ d ∈ tieC 3, ∀ p ∈ ([0, 1, 2] : List (Fin 29)), ∀ q ∈ ([3, 4, 5] : List (Fin 29)),
      ∀ r ∈ ([6, 7, 8] : List (Fin 29)), clash (a ++ b ++ c ++ d ++ [p, q, r]) = true := by decide +kernel

theorem noColouring34 : ¬Colourable (graph rows34 good34) := by
  rintro ⟨c, h1, h2⟩
  have nc : ∀ l : List (Fin 29), (∀ a ∈ l, a ∈ c) → clash l = false := by
    intro l hl
    by_contra h
    obtain ⟨a, ha, h⟩ := List.any_eq_true.1 (Bool.eq_true_of_not_eq_false h)
    obtain ⟨b, hb, h⟩ := List.any_eq_true.1 h
    exact h1 a (hl a ha) b (hl b hb) h
  have tie : ∀ i, ∃ l ∈ tieC i, ∀ a ∈ l, a ∈ c := by
    have key : ∀ z a b p q : Fin 29, (z ∈ c ∨ a ∈ c ∨ b ∈ c) → (z ∈ c ∨ p ∈ c ∨ q ∈ c) →
        ∃ l ∈ [[z], [a, p], [a, q], [b, p], [b, q]], ∀ a ∈ l, a ∈ c := by
      intro z a b p q h h'
      rcases h with h | h | h <;> rcases h' with h' | h' | h' <;> simp [*]
    intro i
    fin_cases i
    · exact key 9 10 11 12 13 (h2 _ _ _ (by decide +kernel : adjB rows34 9 10 = true) (by decide +kernel : adjB rows34 9 11 = true) (by decide +kernel : adjB rows34 10 11 = true))
        (h2 _ _ _ (by decide +kernel : adjB rows34 9 12 = true) (by decide +kernel : adjB rows34 9 13 = true) (by decide +kernel : adjB rows34 12 13 = true))
    · exact key 14 15 16 17 18 (h2 _ _ _ (by decide +kernel : adjB rows34 14 15 = true) (by decide +kernel : adjB rows34 14 16 = true) (by decide +kernel : adjB rows34 15 16 = true))
        (h2 _ _ _ (by decide +kernel : adjB rows34 14 17 = true) (by decide +kernel : adjB rows34 14 18 = true) (by decide +kernel : adjB rows34 17 18 = true))
    · exact key 19 20 21 22 23 (h2 _ _ _ (by decide +kernel : adjB rows34 19 20 = true) (by decide +kernel : adjB rows34 19 21 = true) (by decide +kernel : adjB rows34 20 21 = true))
        (h2 _ _ _ (by decide +kernel : adjB rows34 19 22 = true) (by decide +kernel : adjB rows34 19 23 = true) (by decide +kernel : adjB rows34 22 23 = true))
    · exact key 24 25 26 27 28 (h2 _ _ _ (by decide +kernel : adjB rows34 24 25 = true) (by decide +kernel : adjB rows34 24 26 = true) (by decide +kernel : adjB rows34 25 26 = true))
        (h2 _ _ _ (by decide +kernel : adjB rows34 24 27 = true) (by decide +kernel : adjB rows34 24 28 = true) (by decide +kernel : adjB rows34 27 28 = true))
  have loose : ∀ a b d : Fin 29, adjB rows34 a b = true → adjB rows34 a d = true → adjB rows34 b d = true →
      ∃ p ∈ [a, b, d], p ∈ c := by
    intro a b d h h' h''
    rcases h2 a b d h h' h'' with h | h | h
    exacts [⟨a, by simp, h⟩, ⟨b, by simp, h⟩, ⟨d, by simp, h⟩]
  obtain ⟨a, ha, ka⟩ := tie 0
  obtain ⟨b, hb, kb⟩ := tie 1
  obtain ⟨e, he, ke⟩ := tie 2
  obtain ⟨d, hd, kd⟩ := tie 3
  obtain ⟨p, hp, kp⟩ := loose 0 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨q, hq, kq⟩ := loose 3 4 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨r, hr, kr⟩ := loose 6 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have k2 : ∀ v ∈ a ++ b, v ∈ c := fun v hv => (List.mem_append.1 hv).elim (ka v) (kb v)
  have k3 : ∀ v ∈ a ++ b ++ e, v ∈ c := fun v hv => (List.mem_append.1 hv).elim (k2 v) (ke v)
  have k4 : ∀ v ∈ a ++ b ++ e ++ d, v ∈ c := fun v hv => (List.mem_append.1 hv).elim (k3 v) (kd v)
  have k5 : ∀ v ∈ a ++ b ++ e ++ d ++ [p, q, r], v ∈ c := fun v hv => (List.mem_append.1 hv).elim (k4 v) (by
    intro hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> assumption)
  have := allClash a ha b hb (nc _ k2) e he (nc _ k3) d hd p hp q hq r hr
  rw [nc _ k5] at this
  exact absurd this (by decide)

/-- **The sign test cannot be left out** of the finite statement, already with 34 extra pairs. -/
theorem sign_needed : ∃ (G : SimpleGraph (Fin 29)) (e : P ≃ Fin 29), Layout G e ∧ numExtra G = 34 ∧
    ¬Colourable G ∧ ¬StrictCycle G ∧ SignContradiction G :=
  ⟨_, _, layout34, extra34, noColouring34, noStrict34, sign34⟩

/-- **An embedded graph never has a sign contradiction.** -/
theorem trivial_rules {V : Type} (G : SimpleGraph V) (x : V → E) (hx : IsEmbedding G x) : ∃ σ, SignRules G σ := by
  by_contra h
  exact signTest G h ⟨x, hx⟩

end NoFourTies.Examples
