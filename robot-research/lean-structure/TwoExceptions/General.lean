import TwoExceptions.Main

/-!
# Any number of rays and bases

* `Search N T m₀`: no configuration with at most `N` vertices, at most `T` triangles and at least `m₀` vertices in `O`.  `search_large`: `LargeSearch` is `Search 30 14 15`.
* `ShortSearch`, `search_short`: an equivalent form of `LargeSearch` without the tests that follow from the rest.
* `reduction`: for every `N`, `T`, `m₀` with `2 T ≤ m₀ + 14` a search excludes `m ≥ m₀`; no other result is used.
* `shared_any_order`: any size, no signs, no search: if some ray of the missed base lies in two bases, then `S` reaches everything or leaves out at least eight rays.
* `config` (`Real.lean`), `Sides.third_label`, `Sides.active`, `Sides.count_bases` (graphs): any size already.
-/

open TriangleRules OneCut OneFailure
open SevenPairs (reached)

namespace TwoExceptions

open UnreachedComponent

/-- **No configuration** with at most `N` vertices, at most `T` triangles, and at least `m₀` vertices in `O`. -/
def Search (N T m₀ : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S O : Set V) (F : Fin 3 → V) (μ β : V → V), Fintype.card V ≤ N → (triangles G).ncard ≤ T →
    Config G S O F μ β → Selectable G S O F β → ¬m₀ ≤ O.ncard

theorem search_large : LargeSearch ↔ Search 30 14 15 := Iff.rfl

/-- **The search in its shortest form**: no graph with at most thirty vertices and at most fourteen triangles, *without a colouring*, with the two sides of section 1, at least four
vertices in `S` and eight in `R`, multiplicities at most `T - 9`, every member of `S` selectable, solvable sign equations, and at least fifteen vertices in `O`. -/
def ShortSearch : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S O : Set V) (F : Fin 3 → V) (μ β : V → V), Fintype.card V ≤ 30 → (triangles G).ncard ≤ 14 →
    Sides G S O F μ β → (¬∃ c, ColoursOn G Set.univ c) → 4 ≤ S.ncard → 8 ≤ Oᶜ.ncard → (∀ v, mult G v + 9 ≤ (triangles G).ncard) → Selectable G S O F β → SignsFit G S → ¬15 ≤ O.ncard

/-- The loss tests of section 2 and the blocked rows of section 3 follow from the rest. -/
theorem search_short : LargeSearch ↔ ShortSearch :=
  ⟨fun L V _ G S O F μ β h1 h2 C h3 h4 h5 h6 h7 h8 =>
    L V G S O F μ β h1 h2 ⟨⟨C, h4, h5, h6, C.lost (C.blocked_iff.2 h3), C.active (C.blocked_iff.2 h3), C.blocked_iff.2 h3⟩, h8⟩ h7,
   fun L V _ G S O F μ β h1 h2 C h3 => L V G S O F μ β h1 h2 C.toSides (C.toSides.blocked_iff.1 C.blocked) C.four C.eight C.mult h3 C.signs⟩

variable {V : Type} [Fintype V] {x : V → E} {S : Set V} {F : Fin 3 → V}

/-- **The reduction to graphs at any order.**  `S` with one ray of `F` generates (at most thirty rays: 064; assumed here). -/
theorem reduction {N T m₀ : ℕ} (hs : 2 * T ≤ m₀ + 14) (L : Search N T m₀) (hx : RayCritical x) (hn : Fintype.card V ≤ N) (hT : (Cutting.bases x).card ≤ T)
    (h : IsOneFailure (orthGraph x) S F) (hpos : IslandField.Positive x S) {i : Fin 3} (gen : reached x (insert (F i) S) = Set.univ) :
    reached x S = Set.univ ∨ (outside x S).ncard < m₀ := by
  refine (obstacle hx.ks h (inBase_of_critical hx) gen).imp_right fun o => ?_
  by_contra hm
  have h8 := side_eight hx h o
  exact L V (orthGraph x) S (outside x S) F (mu x S) (blk x S) hn (by rw [triangles_card]; exact hT) (config hx h o hpos) (selectable hx h o (Or.inl (by omega))) (by omega)

/-- **Any number of rays and bases, no signs, no search**: seven or fewer rays left out means one of the two forms, in both the rays of `F` are private. -/
theorem private_any_order (hx : RayCritical x) (h : IsOneFailure (orthGraph x) S F) {i : Fin 3} (gen : reached x (insert (F i) S) = Set.univ) :
    reached x S = Set.univ ∨ JustF x S F ∨ (Pentagon x S F ∧ (∀ i, mult (orthGraph x) (F i) = 1) ∧
      ∃ i j, i ≠ j ∧ {w | (orthGraph x).Adj (F i) w}.ncard = 3 ∧ {w | (orthGraph x).Adj (F j) w}.ncard = 3) ∨ 8 ≤ (outside x S).ncard := by
  refine (obstacle hx.ks h (inBase_of_critical hx) gen).imp_right fun o => ?_
  rcases small_any_order hx h o with e | ⟨e, p⟩ | e
  · exact Or.inl (justF hx h o e)
  · exact Or.inr (Or.inl ⟨p, pentagon_axes hx h o e (tests_general (fun k => absurd k (by omega)) (fun k => absurd k (by omega)) hx h o fun k => absurd k (by omega))⟩)
  · exact Or.inr (Or.inr e)

/-- **One shared ray in the missed base, at any order**: everything is reached, or at least eight rays are left out. -/
theorem shared_any_order (hx : RayCritical x) (h : IsOneFailure (orthGraph x) S F) {i : Fin 3} (gen : reached x (insert (F i) S) = Set.univ)
    (hs : ∃ i, 2 ≤ mult (orthGraph x) (F i)) : reached x S = Set.univ ∨ 8 ≤ (outside x S).ncard := by
  obtain ⟨i, hi⟩ := hs
  rcases private_any_order hx h gen with e | e | e | e
  · exact Or.inl e
  · have := e.2.1 i; omega
  · have := e.2.1 i; omega
  · exact Or.inr e

end TwoExceptions
