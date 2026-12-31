import UnreachedComponent.General
import OneFailure.Examples

/-!
# Controls

* `case_three`: the case `O = F` occurs, in the ray-critical system of 36 rays of `OneFailure.Obstacle36`; the search-free theorem of `General.lean` applies to it.
* `ck_generates`: 66 selections of Conway and Kochen (31 rays): `O` is empty.
* `pentagon_passes`: the graph of the seven-ray case has a matching as in section 1 and passes **all** tests; the case cannot be removed by the enumeration.
* `ten_passes`: the graph with ten vertices passes all tests: without section 4 (directions and signs) the theorem does not follow.
* `axis_test_needed`: a graph with six vertices that has the matching but fails the axis test: without "an available axis forces its blocker" six vertices are possible.
-/

open TriangleRules OneFailure SevenPairs

namespace UnreachedComponent.Examples

/-- **The case `m = 3` occurs.** -/
theorem case_three : OneCut.RayCritical CriticalFields.start36 ∧ OnlyF CriticalFields.start36 Obstacle36.S36 Obstacle36.F36 := by
  obtain ⟨c, h, -, -, e, o⟩ := Obstacle36.obstacle_occurs
  refine ⟨c, onlyF c h o ?_⟩
  unfold outside; rw [e]; exact axes_card h

/-- Conway and Kochen: every selection reaches everything. -/
theorem ck_generates {S : Set (Fin 31)} {F : Fin 3 → Fin 31} (h : IsOneFailure (orthGraph Exchange.Examples.ck) S F) : outside Exchange.Examples.ck S = ∅ := by
  unfold outside; rw [ConwayKochen.alone h, Set.compl_univ]

/-! ### Graphs from lists -/

/-- The graph on `m` numbers with the edges `L`. -/
def gr (m : ℕ) (L : List (ℕ × ℕ)) : SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧ ((i.1, j.1) ∈ L ∨ (j.1, i.1) ∈ L)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (m : ℕ) (L : List (ℕ × ℕ)) : DecidableRel (gr m L).Adj := fun i j => inferInstanceAs (Decidable (i ≠ j ∧ ((i.1, j.1) ∈ L ∨ (j.1, i.1) ∈ L)))

def ax (m : ℕ) : Set (Fin m) := {v | v.1 < 3}

theorem outer_gr {m : ℕ} {L : List (ℕ × ℕ)} {μ : Fin m → Fin m}
    (h1 : ∀ a b : Fin m, a.1 < 3 → b.1 < 3 → a ≠ b → (gr m L).Adj a b)
    (h2 : ∀ a b : Fin m, (gr m L).Adj a b → ∀ c, (gr m L).Adj a c → (gr m L).Adj b c → a.1 < 3)
    (h3 : ∀ a c : Fin m, a ≠ c → ∀ b, (gr m L).Adj a b → (gr m L).Adj b c → ∀ d, b ≠ d → (gr m L).Adj c d → ¬(gr m L).Adj d a)
    (h4 : ∀ v, μ (μ v) = v ∧ (μ v ≠ v → (gr m L).Adj v (μ v)) ∧ (¬v.1 < 3 → μ v ≠ v) ∧ (v.1 < 3 → (μ v).1 < 3 → μ v = v))
    (h5 : ∀ v n, ∃ u, u ≠ n ∧ (gr m L).Adj v u) : Outer (gr m L) Set.univ (ax m) μ where
  axes := Set.subset_univ _
  base a ha b hb n := h1 a b ha hb n
  tri a _ b _ c _ k1 k2 k3 := h2 a b k1 c k2 k3
  square a _ b _ c _ d _ n1 n2 k1 k2 k3 := h3 a c n1 b k1 k2 d n2 k3
  maps _ _ := Set.mem_univ _
  inv v _ := (h4 v).1
  adj v _ := (h4 v).2.1
  mate v _ := (h4 v).2.2.1
  axis v := (h4 v).2.2.2
  degree v _ n := by obtain ⟨u, k⟩ := h5 v n; exact ⟨u, Set.mem_univ _, k⟩

/-- An axis is not available, decided on all sets of numbers. -/
theorem shut_gr {m : ℕ} {L : List (ℕ × ℕ)} {μ : Fin m → Fin m} {a : Fin m}
    (h : ∀ T : Finset (Fin m), a ∈ T → (∀ v ∈ T, ∀ w ∈ T, ¬(gr m L).Adj v w) → ∃ v, μ v ≠ v ∧ v ∉ T ∧ μ v ∉ T) : Shut (gr m L) Set.univ μ a := by
  classical
  intro T _ ind ha
  obtain ⟨v, k⟩ := h T.toFinite.toFinset (by simpa using ha) (by simpa using ind)
  exact ⟨v, Set.mem_univ _, by simpa using k⟩

theorem three_ax {m : ℕ} (h : 3 ≤ m) : (ax m).ncard = 3 := by
  have : ax m = Set.range (Fin.castLE h) := by
    ext v; constructor
    · intro hv; exact ⟨⟨v.1, hv⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact i.2
  rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ (Fin.castLE_injective h), Set.ncard_univ]; simp

theorem card_univ (m : ℕ) : (Set.univ : Set (Fin m)).ncard = m := by rw [Set.ncard_univ]; simp

/-! ### Seven -/

def mu7 : Fin 7 → Fin 7 := ![0, 1, 2, 4, 3, 6, 5]

/-- **The pentagon passes everything**; two of its axes are available. -/
theorem pentagon_passes : Tests (gr 7 pentagon) Set.univ (ax 7) mu7 ∧ Exactly (gr 7 pentagon) Set.univ (ax 7) 7 pentagon := by
  have ou : Outer (gr 7 pentagon) Set.univ (ax 7) mu7 := outer_gr (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s0 : Shut (gr 7 pentagon) Set.univ mu7 0 := shut_gr (by decide +kernel)
  have c7 := card_univ 7
  refine ⟨⟨ou, Set.toFinite _, three_ax (by norm_num), fun h => ?_, ?_, fun _ => ⟨0, by simp [ax], s0⟩, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩, ?_⟩
  · omega
  · have : ∀ a : Fin 7, a.1 < 3 → mu7 a = a := by decide
    exact fun a ha n => absurd (this a ha) n
  iterate 5 omega
  refine ⟨fun i => if h : i < 7 then ⟨i, h⟩ else 0, ⟨fun _ _ => Set.mem_univ _, fun i hi j hj e => ?_, fun v _ => ⟨v.1, v.2, by simp⟩⟩, ?_, fun i hi j hj => ?_⟩
  · have hi : i < 7 := hi; have hj : j < 7 := hj
    simpa [hi, hj] using e
  · ext v; constructor
    · rintro ⟨i, hi, rfl⟩
      have hi : i < 3 := hi
      have : i < 7 := by omega
      simpa [this, ax] using hi
    · intro hv; exact ⟨v.1, hv, by simp⟩
  · have key : ∀ i j : Fin 7, (gr 7 pentagon).Adj i j ↔ ((i.1, j.1) ∈ pentagon ∨ (j.1, i.1) ∈ pentagon) := by decide +kernel
    simpa [hi, hj] using key ⟨i, hi⟩ ⟨j, hj⟩

/-! ### Ten -/

def mu10 : Fin 10 → Fin 10 := ![3, 1, 2, 0, 5, 4, 7, 6, 9, 8]

/-- **The graph with ten vertices passes everything** (four pairs, so the type test says nothing): only directions exclude it. -/
theorem ten_passes : Tests (gr 10 graph10) Set.univ (ax 10) mu10 := by
  have ou : Outer (gr 10 graph10) Set.univ (ax 10) mu10 := outer_gr (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s : ∀ a ∈ ax 10, Shut (gr 10 graph10) Set.univ mu10 a := by
    have k : ∀ a : Fin 10, a.1 < 3 → a = 0 ∨ a = 1 ∨ a = 2 := by decide
    intro a ha
    rcases k a ha with rfl | rfl | rfl <;> exact shut_gr (by decide +kernel)
  have c10 := card_univ 10
  refine ⟨ou, Set.toFinite _, three_ax (by norm_num), fun _ => s, fun a ha _ => s a ha, fun _ => ⟨0, by simp [ax], s 0 (by simp [ax])⟩, fun _ h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have e : {v : Fin 10 | v ∈ Set.univ ∧ mu10 v ≠ v} = ((Finset.univ.filter fun v => mu10 v ≠ v : Finset (Fin 10)) : Set (Fin 10)) := by ext v; simp
    rw [e, Set.ncard_coe_finset] at h
    exact absurd h (by decide +kernel)
  iterate 4 omega

/-! ### Six -/

/-- `F` with a path of three vertices from one axis to another. -/
def path6 : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2), (0, 3), (3, 4), (4, 5), (1, 5)]
def mu6 : Fin 6 → Fin 6 := ![3, 1, 2, 0, 5, 4]

/-- **The matching alone allows six vertices**; the axis test does not (`small_any_order`). -/
theorem axis_test_needed : Outer (gr 6 path6) Set.univ (ax 6) mu6 ∧ ¬Tests (gr 6 path6) Set.univ (ax 6) mu6 := by
  refine ⟨outer_gr (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), fun T => ?_⟩
  have := card_univ 6
  rcases exhaust T (by omega) with k | ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ <;> omega

end UnreachedComponent.Examples
