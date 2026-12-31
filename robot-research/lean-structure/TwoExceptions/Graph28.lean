import TwoExceptions.Numbers
import OneFailure.Check

/-!
# Control: without the signs the search statement is false

A graph on 28 vertices with twelve triangles, eleven vertices in `R` and seventeen in `O`, that has every property of `LargeSearch` except the sign equations.  It is a leaf of the
search of 064e run without any sign test (list of the program check M263).  All by kernel computation on bit patterns.
-/

open OneFailure OneFailure.Check PathsGenerate.Checker

namespace TwoExceptions.Graph28

open UnreachedComponent

set_option maxRecDepth 100000

def nb (i : ℕ) : ℕ := [542, 18469, 1283, 81, 36873, 194, 204968, 1632, 786436, 15728769, 251658372, 21262338, 1091600, 6208, 69208066, 8458256, 19038272, 71893056, 134744320,
  33947904, 35656192, 1131008, 8522240, 138445312, 33623040, 18351104, 134366208, 75760640].getD i 0

theorem symm_ok : ∀ i j : Fin 28, (nb i).testBit j = true → (nb j).testBit i = true := by decide +kernel
theorem irr_ok : ∀ i : Fin 28, (nb i).testBit i = false := by decide +kernel

/-- The graph. -/
def G : SimpleGraph (Fin 28) where
  Adj i j := (nb i).testBit j = true
  symm := ⟨fun i j => symm_ok i j⟩
  loopless := ⟨fun i h => by rw [irr_ok i] at h; exact absurd h (by decide)⟩

instance : DecidableRel G.Adj := fun i j => inferInstanceAs (Decidable ((nb i).testBit j = true))

def tris : List (Tri 28) := [(0, 1, 2), (0, 3, 4), (1, 11, 14), (4, 12, 15), (5, 6, 7), (6, 16, 17), (8, 18, 19), (9, 20, 21), (9, 22, 23), (10, 24, 25), (10, 26, 27), (11, 12, 13)]
/-- The rays 1, 4, 6, 8, 9, 10. -/
def S : Set (Fin 28) := bits 28 1874
def F : Fin 3 → Fin 28 := ![11, 12, 13]
def O : Set (Fin 28) := {v | 11 ≤ v.1}
def μ : Fin 28 → Fin 28 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 13, 11, 12, 17, 16, 19, 18, 21, 20, 23, 22, 25, 24, 27, 26]
def β : Fin 28 → Fin 28 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 6, 1, 4, 6, 6, 8, 8, 9, 9, 9, 9, 10, 10, 10, 10]
/-- The next vertex on the way to 11 inside `O`. -/
def next : Fin 28 → Fin 28 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 11, 11, 11, 12, 24, 22, 11, 18, 12, 14, 11, 22, 11, 24, 14, 18]
def three : Fin 28 → Tri 28 := ![(1, 2, 3), (0, 2, 5), (0, 1, 8), (0, 4, 6), (0, 3, 12), (1, 6, 7), (3, 5, 7), (5, 6, 9), (2, 18, 19), (0, 7, 20), (2, 7, 24), (1, 12, 13), (4, 11, 13),
  (6, 11, 12), (1, 11, 21), (4, 12, 16), (6, 15, 17), (6, 16, 19), (8, 11, 19), (8, 17, 18), (9, 12, 21), (9, 14, 16), (9, 11, 17), (9, 15, 22), (10, 11, 16), (10, 19, 20),
  (10, 14, 17), (10, 18, 23)]

instance : DecidablePred (· ∈ S) := fun v => inferInstanceAs (Decidable (Nat.testBit 1874 v = true))
instance : DecidablePred (· ∈ O) := fun v => inferInstanceAs (Decidable (11 ≤ v.1))

theorem model : Model G nb tris where
  adj _ _ := Iff.rfl
  small := by decide +kernel
  base := by
    have k : (tris.all fun t => (nb t.1).testBit t.2.1 && ((nb t.1).testBit t.2.2 && (nb t.2.1).testBit t.2.2)) = true := by decide +kernel
    intro t ht
    have := List.all_eq_true.1 k t ht
    rw [Bool.and_eq_true, Bool.and_eq_true] at this
    exact this
  all := by decide +kernel

theorem one : IsOneFailure G S F := valid_sound model (t₀ := (11, 12, 13)) (by decide +kernel) (by decide +kernel)

theorem square : SevenApart.NoSquare G := by
  have k : ∀ a c : Fin 28, a ≠ c → two (Nat.land (nb a) (nb c)) = false := by decide +kernel
  intro a b c d hac hbd h1 h2 h3 h4
  have q : ∀ i, (Nat.land (nb a) (nb c)).testBit i = true ↔ (nb a).testBit i = true ∧ (nb c).testBit i = true := fun i => by
    show (nb a &&& nb c).testBit i = true ↔ _
    rw [Nat.testBit_and, Bool.and_eq_true]
  exact hbd (Fin.ext (not_two_iff.1 (k a c hac) b d ((q b).2 ⟨h1, symm_ok _ _ h2⟩) ((q d).2 ⟨symm_ok _ _ h4, h3⟩)))

theorem range_F : ∀ v, v ∈ Set.range F ↔ v = 11 ∨ v = 12 ∨ v = 13 := fun v => by simp [F]; tauto

theorem outer : Outer G O (Set.range F) μ where
  axes v hv := by rcases (range_F v).1 hv with rfl | rfl | rfl <;> decide
  base := by
    have k : ∀ a b : Fin 28, (a = 11 ∨ a = 12 ∨ a = 13) → (b = 11 ∨ b = 12 ∨ b = 13) → a ≠ b → G.Adj a b := by decide +kernel
    exact fun a ha b hb => k a b ((range_F a).1 ha) ((range_F b).1 hb)
  tri a ha b hb c hc h1 h2 h3 := by
    obtain ⟨t, ht, e⟩ := model.all a b h1 c h2 h3
    have k : (tris.all fun t => decide ((∀ v ∈ tset t, 11 ≤ v.1) → ∀ v ∈ tset t, v = 11 ∨ v = 12 ∨ v = 13)) = true := by decide +kernel
    refine (range_F a).2 (of_decide_eq_true (List.all_eq_true.1 k t ht) (fun v hv => ?_) a (e ▸ (by simp)))
    rw [← e] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [ha, hb, hc]
  square a _ b _ c _ d _ := square a b c d
  maps := by decide +kernel
  inv := by decide +kernel
  adj := by decide +kernel
  mate := by
    have k : ∀ v ∈ O, ¬(v = 11 ∨ v = 12 ∨ v = 13) → μ v ≠ v := by decide +kernel
    exact fun v hv h => k v hv fun h' => h ((range_F v).2 h')
  axis := by
    have k : ∀ v, (v = 11 ∨ v = 12 ∨ v = 13) → (μ v = 11 ∨ μ v = 12 ∨ μ v = 13) → μ v = v := by decide +kernel
    exact fun v h1 h2 => k v ((range_F v).1 h1) ((range_F _).1 h2)
  degree := by
    have k : ∀ v ∈ O, ∃ u ∈ O, ∃ w ∈ O, u ≠ w ∧ G.Adj v u ∧ G.Adj v w := by decide +kernel
    intro v hv n
    obtain ⟨u, hu, w, hw, ne, a, b⟩ := k v hv
    by_cases e : u = n
    · exact ⟨w, hw, fun e' => ne (e.trans e'.symm), b⟩
    · exact ⟨u, hu, e, a⟩

theorem conn : (G.induce O).Preconnected := by
  have h11 : (11 : Fin 28) ∈ O := by decide
  have k : ∀ v ∈ O, next v ∈ O ∧ (next v = v ∨ G.Adj v (next v)) ∧ next (next v) = 11 := by decide +kernel
  have st : ∀ v (hv : v ∈ O), (G.induce O).Reachable ⟨v, hv⟩ ⟨next v, (k v hv).1⟩ := fun v hv => by
    rcases (k v hv).2.1 with e | a
    · have : (⟨next v, (k v hv).1⟩ : O) = ⟨v, hv⟩ := Subtype.ext e
      rw [this]
    · exact SimpleGraph.Adj.reachable a
  have go : ∀ v (hv : v ∈ O), (G.induce O).Reachable ⟨v, hv⟩ ⟨11, h11⟩ := fun v hv => by
    have := (st v hv).trans (st _ (k v hv).1)
    have e : (⟨next (next v), (k _ (k v hv).1).1⟩ : O) = ⟨11, h11⟩ := Subtype.ext (k v hv).2.2
    rwa [e] at this
  exact fun a b => (go a.1 a.2).trans (go b.1 b.2).symm

theorem label_ok : ∀ v ∈ O, β v ∈ S ∧ β v ∉ O ∧ G.Adj v (β v) ∧ ∀ r ∉ O, G.Adj v r → r = β v := by
  have k : ∀ v : Fin 28, 11 ≤ v.1 → Nat.testBit 1874 (β v).1 = true ∧ (β v).1 < 11 ∧ (nb v).testBit (β v) = true ∧ ∀ r : Fin 28, r.1 < 11 → (nb v).testBit r = true → r = β v := by
    decide +kernel
  intro v hv
  obtain ⟨h1, h2, h3, h4⟩ := k v hv
  exact ⟨h1, not_le.2 h2, h3, fun r hr => h4 r (not_le.1 hr)⟩

theorem sides : Sides G S O F μ β where
  one := one
  square := square
  inBase := by
    have k : ∀ v, ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b := by decide +kernel
    exact k
  degree := by
    have k : ∀ v, G.Adj v (three v).1 ∧ G.Adj v (three v).2.1 ∧ G.Adj v (three v).2.2 ∧ (three v).1 ≠ (three v).2.1 ∧ (three v).1 ≠ (three v).2.2 ∧ (three v).2.1 ≠ (three v).2.2 := by
      decide +kernel
    intro v a b
    obtain ⟨h1, h2, h3, n1, n2, n3⟩ := k v
    by_contra hno
    push Not at hno
    have e1 := hno _ h1; have e2 := hno _ h2; have e3 := hno _ h3
    by_cases c1 : (three v).1 = a
    · exact n3 ((e2 fun c => n1 (c1.trans c.symm)).trans (e3 fun c => n2 (c1.trans c.symm)).symm)
    · have c := e1 c1
      by_cases c2 : (three v).2.1 = a
      · exact n2 (c.trans (e3 fun c => n3 (c2.trans c.symm)).symm)
      · exact n1 (c.trans (e2 c2).symm)
  outer := outer
  conn := conn
  label := label_ok
  mate := by decide +kernel
  sel := by decide +kernel
  axes_ne := by decide +kernel
  axes_in := by
    have k : ∀ i, ∃ y z, y ∉ O ∧ z ∉ O ∧ G.Adj (β (F i)) y ∧ G.Adj (β (F i)) z ∧ G.Adj y z := by decide +kernel
    exact k
  loose := by
    have k : ∀ r ∉ O, (∃ y, y ∉ O ∧ ∃ z, z ∉ O ∧ G.Adj r y ∧ G.Adj r z ∧ G.Adj y z) ∨ (r ∈ S ∧ ∃ v ∈ O, ¬(v = 11 ∨ v = 12 ∨ v = 13) ∧ ¬(μ v = 11 ∨ μ v = 12 ∨ μ v = 13) ∧ β v = r) := by
      decide +kernel
    intro r hr hno
    rcases k r hr with ⟨y, hy, z, hz, hb⟩ | ⟨h1, v, h2, h3, h4, h5⟩
    · exact absurd hb (hno y z hy hz)
    · exact ⟨h1, v, h2, fun h => h3 ((range_F v).1 h), fun h => h4 ((range_F _).1 h), h5⟩

/-- **The graph has no colouring.** -/
theorem uncolourable : ¬∃ c, ColoursOn G Set.univ c := by
  rintro ⟨c, hc⟩
  have r : run nb (fun _ _ => false) tris 0 0 = true := by decide +kernel
  obtain ⟨_, _, h, -⟩ := run_sound model hc.indep tris 0 0 (fun t ht => by
    rcases hc.meets _ trivial _ trivial _ trivial (model.base t ht) with k | k | k
    exacts [⟨_, k, by simp [tset]⟩, ⟨_, k, by simp [tset]⟩, ⟨_, k, by simp [tset]⟩]) (fun v hv => by simp [bits] at hv) (fun v _ => Nat.zero_testBit _) r
  exact absurd h (by decide)

theorem triangles_eq : triangles G = ↑((tris.map tset).toFinset) := by
  ext t
  rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
  constructor
  · intro ht
    obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
    obtain ⟨t, ht, e⟩ := model.all a b h1 c h2 h3
    exact ⟨t, ht, e.symm⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨h1, h2, h3⟩ := model.base t ht
    exact SimpleGraph.is3Clique_iff.2 ⟨_, _, _, h1, h2, h3, rfl⟩

theorem twelve : (triangles G).ncard = 12 := by rw [triangles_eq, Set.ncard_coe_finset]; decide +kernel

theorem mult_eq (v : Fin 28) : mult G v = ((tris.map tset).toFinset.filter (v ∈ ·)).card := by
  rw [mult, ← Set.ncard_coe_finset]
  congr 1; ext t
  have : G.IsNClique 3 t ↔ t ∈ (tris.map tset).toFinset := by
    rw [← Finset.mem_coe, ← triangles_eq]; rfl
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, this]

theorem R_eq : Oᶜ = bits 28 2047 := by
  ext v
  have : ∀ v : Fin 28, v ∉ O ↔ Nat.testBit 2047 v = true := by decide +kernel
  exact this v

/-- **Every premise of `LargeSearch` except the signs.** -/
theorem unsigned : Unsigned G S O F μ β := by
  have B : Blocked G O F μ β := sides.blocked_iff.2 uncolourable
  refine ⟨sides, ?_, ?_, fun v => ?_, sides.lost B, sides.active B, B⟩
  · rw [S, ncard_bits]; decide +kernel
  · rw [R_eq, ncard_bits]; decide +kernel
  · have : ∀ v : Fin 28, ((tris.map tset).toFinset.filter (v ∈ ·)).card ≤ 2 := by decide +kernel
    have := this v
    rw [mult_eq, twelve]; omega

theorem selectable : Selectable G S O F β := by
  have pick : ∀ s ∈ S, ∃ p ∈ ([138, 52, 65, 289, 556, 1057] : List ℕ), Nat.testBit p s.1 = true ∧ (∃ i, Nat.testBit p (β (F i)).1 = false) ∧ (∀ v : Fin 28, Nat.testBit p v = true → v ∉ O) ∧
      (∀ v w : Fin 28, Nat.testBit p v = true → Nat.testBit p w = true → ¬G.Adj v w) ∧ (tris.all fun t => decide ((∀ v ∈ tset t, v ∉ O) → ∃ v ∈ tset t, Nat.testBit p v.1 = true)) = true := by decide +kernel
  intro s hs
  obtain ⟨p, -, h1, ⟨i, h2⟩, h3, h4, h5⟩ := pick s hs
  refine ⟨bits 28 p, ⟨h3, fun a ha b hb => h4 a b ha hb, fun a ha b hb d hd t => ?_⟩, h1, i, fun k => ?_⟩
  · obtain ⟨t', ht', e⟩ := model.all a b t.1 d t.2.1 t.2.2
    obtain ⟨v, hv, k⟩ := of_decide_eq_true (List.all_eq_true.1 h5 t' ht') fun v hv => by
      rw [← e] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      exacts [ha, hb, hd]
    rw [← e] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [Or.inl k, Or.inr (Or.inl k), Or.inr (Or.inr k)]
  · have k : Nat.testBit p (β (F i)).1 = true := k
    rw [h2] at k; exact absurd k (by decide)

theorem seventeen : O.ncard = 17 := by
  have h := Set.ncard_add_ncard_compl O
  rw [R_eq, ncard_bits, Nat.card_eq_fintype_card, Fintype.card_fin, show (Finset.univ.filter fun v : Fin 28 => Nat.testBit 2047 v = true).card = 11 by decide +kernel] at h
  omega

/-- **The sign equations cannot be left out of `LargeSearch`.** -/
theorem signs_needed : ¬∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S O : Set V) (F : Fin 3 → V) (μ β : V → V), Fintype.card V ≤ 30 → (triangles G).ncard ≤ 14 →
    Unsigned G S O F μ β → Selectable G S O F β → ¬15 ≤ O.ncard := fun h =>
  h (Fin 28) G S O F μ β (by simp) (by rw [twelve]; norm_num) unsigned selectable (by rw [seventeen]; norm_num)

/-- With the signs: what `LargeSearch` says about this graph. -/
theorem no_signs (L : LargeSearch) : ¬SignsFit G S := fun h =>
  L (Fin 28) G S O F μ β (by simp) (by rw [twelve]; norm_num) ⟨unsigned, h⟩ selectable (by rw [seventeen]; norm_num)

end TwoExceptions.Graph28
