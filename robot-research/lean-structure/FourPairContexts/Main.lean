import FourPairContexts.Shapes

/-!
# Four pair contexts with one ordinary mate at 29 rays: main theorems (math-model 056bf)

* `table` (`Table.lean`): section 1.  `cut_full`, `cut_slot` (`ActiveProblem/LocalCuts.lean`), `cut_two`, `no_triple` (`Shapes.lean`): section 2.
* `exists_form`: a system with `k(X) = 4` gives a form with the rules of 056bf on one of the four shapes; no hypothesis.
* `at_most_two_extra`: the theorem.  Hypotheses: the search `FourSearch`, and the earlier results `AtMostOne` (056v), `NoExtraThreeTwo` (056z).
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate HeightSupports ActiveProblem
open TwoHighStars (AtMostOne)

namespace FourPairContexts

variable {V : Type} [Fintype V] {x : V → E} {o y : V}

local notation "𝔾" => orthGraph x

/-- The matching shape (5,7): one loose row; the fork (4,10) and the star (1,9): a row of three ordinary labels. -/
def matching : Fin 9 → Fin 3 → Fin 23 :=
  ![![0, 2, 3], ![0, 4, 5], ![1, 6, 7], ![1, 8, 9], ![10, 11, 12], ![13, 15, 16], ![13, 17, 18], ![14, 19, 20], ![14, 21, 22]]
def fork : Fin 9 → Fin 3 → Fin 23 :=
  ![![0, 1, 2], ![0, 3, 4], ![1, 5, 6], ![2, 7, 8], ![3, 9, 10], ![11, 12, 13], ![14, 15, 16], ![17, 18, 19], ![20, 21, 22]]
def star : Fin 9 → Fin 3 → Fin 23 :=
  ![![0, 3, 4], ![1, 5, 6], ![2, 7, 8], ![0, 1, 2], ![9, 10, 11], ![12, 13, 14], ![12, 15, 16], ![17, 18, 19], ![20, 21, 22]]

/-- The seven shapes with four ordinary rays: the four of the search and these three. -/
theorem seven : ∀ T ∈ connectedFour ++ splitFour, T ∈ fourShapes ∨ T = matching ∨ T = fork ∨ T = star := by
  intro T hT
  simp only [connectedFour, splitFour, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hT
  simp only [fourShapes, List.mem_cons, List.not_mem_nil, or_false]
  unfold matching fork star
  tauto

lemma matching_loose : ∀ i : Fin 9, (∀ j, cnt matching (matching i j) ≠ 2) → i = 4 := by decide +kernel
lemma fork_row : ∀ j, cnt fork (fork 0 j) = 2 := by decide +kernel
lemma star_row : ∀ j, cnt star (star 3 j) = 2 := by decide +kernel

lemma row_mem {m : ℕ} (T : Fin 9 → Fin 3 → Fin m) (i : Fin 9) : Finset.univ.image (T i) ∈ triples T := Finset.mem_image.2 ⟨i, Finset.mem_univ _, by congr!⟩

/-- **Sections 1 to 3 by hand**: a system with `k(X) = 4` gives a form with four slots and the rules of 056bf on one of the four shapes. -/
theorem exists_form (C : Case x o y) : ∃ T ∈ fourShapes, ∃ P F b, P.card = 4 ∧ Form (triples T) P F ∧ Contexts (triples T) P F b := by
  have S := C.setting
  obtain ⟨T, hT, ι, N⟩ := names_four S (four_ordinary C)
  obtain ⟨F, hF, H⟩ := N.form S
  obtain ⟨b, -, K⟩ := contexts C N hF
  have c : (Names.slots x o ι).card = 4 := (N.card_slots S).trans C.four
  have tri : ∀ i, (∀ j, cnt T (T i j) = 2) → False := fun i h => by
    obtain ⟨u, hu, n⟩ := no_triple C N H.toRules K (row_mem T i)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
    exact n ((times_cnt S N _).trans (h j))
  rcases seven T hT with h | rfl | rfl | rfl
  · exact ⟨T, h, _, F, b, c, H, K⟩
  · exfalso
    -- two slots in loose triples: both in the only loose triple
    obtain ⟨h, h1, h', h1', n, e, e'⟩ := two_loose K c
    have key : ∀ h ∈ Names.slots x o ι, qL (triples matching) h = 0 → ∃ j, matching 4 j = h := fun h hh e => by
      obtain ⟨s, hs, hm⟩ := N.cover h
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hm
      have : i = 4 := matching_loose i fun k hk => by
        rw [← times_cnt S N] at hk
        have h3 := H.slots h hh
        by_cases kh : matching i k = h
        · rw [kh] at hk; omega
        · refine absurd e (Finset.card_pos.2 ⟨matching i k, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨Ne.symm kh, _, hs, hm, ?_⟩, hk⟩⟩).ne'
          exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩
      subst this
      exact ⟨j, hj⟩
    obtain ⟨j, rfl⟩ := key h h1 e
    obtain ⟨j', rfl⟩ := key h' h1' e'
    have m := N.mates_adj (a := matching 4 j) (b := matching 4 j') ⟨n, _, row_mem matching 4, Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩,
      Finset.mem_image.2 ⟨j', Finset.mem_univ _, rfl⟩⟩
    exact S.apart _ _ (Names.mem_slots.1 h1) (Names.mem_slots.1 h1') (by rw [← N.times_eq]; exact N.times_pos _) (by rw [← N.times_eq]; exact N.times_pos _) m.1
  · exact (tri 0 fork_row).elim
  · exact (tri 3 star_row).elim

/-- With one ordinary neighbour `Y`, a mate: `k(X)` = (number of extra neighbours) + 1. -/
theorem load_eq_extra (h : IsKS x) (hy : Mate 𝔾 o y) (y2 : mul 𝔾 y = 2) (only : ∀ u, (𝔾).Adj o u → u ≠ y → mul 𝔾 u = 1) :
    load 𝔾 o = extraDeg 𝔾 o + 1 := by
  have hx := (QuadrantSwitches.ks_cannotBeZero h o).1
  rw [← slots_eq_load hx]; exact slots_count hx hy y2 only

/-- **The theorem of 056bf.**  A ray-critical uncolourable family of 29 different rays with exactly twelve bases (all right angles and all bases count).  If a ray
`X` in three bases has exactly one mate `Y` in two bases, then `X` has at most two extra neighbours; equivalently `k(X) ≤ 3`. -/
theorem at_most_two_extra (A : AtMostOne) (Z : NoExtraThreeTwo) (H : FourSearch) (h : Twelve x) (h29 : Fintype.card V = 29) (h3 : mul 𝔾 o = 3)
    (hy : Mate 𝔾 o y) (y2 : mul 𝔾 y = 2) (only : ∀ u, Mate 𝔾 o u → u ≠ y → mul 𝔾 u ≠ 2) : extraDeg 𝔾 o ≤ 2 ∧ load 𝔾 o ≤ 3 := by
  have lo := low A h h29.ge h3
  have only' : ∀ u, (𝔾).Adj o u → u ≠ y → mul 𝔾 u = 1 := fun u ou n => (lo u ou.ne').resolve_right fun u2 => by
    by_cases t : Together 𝔾 o u
    · exact only u ⟨ou, t⟩ n u2
    · exact Z x h h29.ge o u ⟨ou, t⟩ h3 u2
  have e := load_eq_extra h.ks hy y2 only'
  have b := load_bound h.ks h.order o
  rw [h3, h.twelve] at b
  have key : load 𝔾 o ≠ 4 := fun h4 => by
    obtain ⟨T, hT, P, F, b, c, H1, H2⟩ := exists_form ⟨h, h29, h3, lo, hy, y2, only', h4⟩
    exact H T hT P F b c H1 H2
  omega

/-- The same with the inputs of 056v written out. -/
theorem at_most_two_extra' (I : TwoHighStars.Interiors 15) (S₇ : SevenApart30.SevenSearch) (S : TwoThreefold.HighSearch) (T : ThreeStars.CentreTable)
    (D : TwoHighStars.DoubleSearch) (Z : NoExtraThreeTwo) (H : FourSearch) (h : Twelve x) (h29 : Fintype.card V = 29) (h3 : mul 𝔾 o = 3)
    (hy : Mate 𝔾 o y) (y2 : mul 𝔾 y = 2) (only : ∀ u, Mate 𝔾 o u → u ≠ y → mul 𝔾 u ≠ 2) : extraDeg 𝔾 o ≤ 2 ∧ load 𝔾 o ≤ 3 :=
  at_most_two_extra (TwoHighStars.atMostOne I S₇ S T D) Z H h h29 h3 hy y2 only

end FourPairContexts
