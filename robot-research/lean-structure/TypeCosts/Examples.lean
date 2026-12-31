import TypeCosts.Main
import TypeCosts.Table57c
import TypeCosts.SixMain

/-!
# Controls

That the hypotheses can be met is shown by `minima`, `sharp_one`, `sharp_two`, `sharp_three` and the `row…` theorems.  Here: what fails without a
hypothesis, and that the hypotheses of 057b are met at every overlap in `[√8/3, 1)`.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open SevenApart (NoSquare)

namespace TypeCosts

/-- Four points, all joined except 2 and 3. -/
def K4e : SimpleGraph (Fin 4) where
  Adj a b := a ≠ b ∧ ¬(a = 2 ∧ b = 3) ∧ ¬(a = 3 ∧ b = 2)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel K4e.Adj := fun a b => inferInstanceAs (Decidable (a ≠ b ∧ ¬(a = 2 ∧ b = 3) ∧ ¬(a = 3 ∧ b = 2)))

/-- **Without "no 4-cycle" two triples force equality** (so `equality_six` and `implication` need it): 0, 1, 2 and 0, 1, 3. -/
theorem two_without_noSquare : ¬NoSquare K4e ∧ (∀ t ∈ ({{0, 1, 2}, {0, 1, 3}} : Finset (Finset (Fin 4))), K4e.IsNClique 3 t) ∧
    HasType K4e {{0, 1, 2}, {0, 1, 3}} 2 3 {(false, false), (true, true)} := by
  have hF : ∀ t ∈ ({{0, 1, 2}, {0, 1, 3}} : Finset (Finset (Fin 4))), K4e.IsNClique 3 t := by decide
  have key : ∀ c : Set (Fin 4), Colours K4e {{0, 1, 2}, {0, 1, 3}} c → ((2 : Fin 4) ∈ c ↔ (3 : Fin 4) ∈ c) := by
    intro c hc
    have m1 := hc.meets {0, 1, 2} (by decide)
    have m2 := hc.meets {0, 1, 3} (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left] at m1 m2
    have a02 := fun h h' => hc.indep 0 h 2 h' (by decide)
    have a12 := fun h h' => hc.indep 1 h 2 h' (by decide)
    have a03 := fun h h' => hc.indep 0 h 3 h' (by decide)
    have a13 := fun h h' => hc.indep 1 h 3 h' (by decide)
    tauto
  have c1 : Colours K4e {{0, 1, 2}, {0, 1, 3}} {0} := ⟨by rintro _ rfl _ rfl; decide, by
    intro t ht; exact ⟨0, by revert t; decide, rfl⟩⟩
  have c2 : Colours K4e {{0, 1, 2}, {0, 1, 3}} {2, 3} := ⟨by rintro _ (rfl | rfl) _ (rfl | rfl) <;> decide, by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    exacts [⟨2, by decide, Or.inl rfl⟩, ⟨3, by decide, Or.inr rfl⟩]⟩
  have ty : HasType K4e {{0, 1, 2}, {0, 1, 3}} 2 3 {(false, false), (true, true)} := by
    intro p q
    constructor
    · rintro ⟨c, hc, h1, h2⟩
      have := key c hc
      cases p <;> cases q <;> simp_all
    · intro h
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, c1, by simp, by simp⟩
      · exact ⟨_, c2, by simp, by simp⟩
  refine ⟨fun hG => ?_, hF, ty⟩
  have := equality_six hG hF (x := 2) (y := 3) (by decide) ((ty _ _).not.2 (by decide)) (fun ⟨c, hc, h1, h2⟩ => (ty false true).not.2 (by decide) ⟨c, hc, h2, h1⟩)
    ⟨_, c2, Or.inl rfl⟩
  revert this; decide

/-- **At a right angle no base is needed** to forbid 1, 1: the hypothesis `⟪x u, x v⟫ ≠ 0` of the first row is needed. -/
theorem none_at_right_angle {V : Type} {x : V → E} {u v : V} (h : (orthGraph x).Adj u v) : ¬Occurs (orthGraph x) ∅ u v true true := no_oneOne h

/-- For one ray named twice no base is needed: `u ≠ v` is needed. -/
theorem none_for_equal {W : Type} (G : SimpleGraph W) (u : W) : ¬Occurs G ∅ u u true false ∧ ¬Occurs G ∅ u u false true :=
  ⟨fun ⟨_, _, h1, h2⟩ => by simp_all, fun ⟨_, _, h1, h2⟩ => by simp_all⟩

/-- **Pattern 7 forces equality** in every graph: the converse of `six_bases`. -/
theorem seventh_forces {W : Type} {G : SimpleGraph W} {F : Finset (Finset W)} {u v : W} {φ : ℕ → W} (hs : Shows G F u v seventh φ)
    (hF : ∀ t ∈ F, G.IsNClique 3 t) : ¬Occurs G F u v true false ∧ ¬Occurs G F u v false true := by
  classical
  have base : ∀ s ∈ seventh.triples, ({φ s.1, φ s.2.1, φ s.2.2} : Finset W) ∈ F := fun s h => (hs.list _).2 ⟨s, h, fun w => by simp⟩
  have key : ∀ c, Colours G F c → (φ 1 ∈ c ↔ φ 3 ∈ c) := by
    intro c hc
    have one : ∀ s ∈ seventh.triples, φ s.1 ∈ c ∨ φ s.2.1 ∈ c ∨ φ s.2.2 ∈ c := fun s h => by
      have := hc.meets _ (base s h); simpa using this
    have two : ∀ s ∈ seventh.triples, s.1 < 17 ∧ s.2.1 < 17 ∧ s.2.2 < 17 ∧ s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1 ≠ s.2.2 := by decide
    have ne : ∀ i j, i < 17 → j < 17 → i ≠ j → φ i ≠ φ j := fun i j hi hj h e => h (hs.inj i j hi hj e)
    have three : ∀ s ∈ seventh.triples, ¬(φ s.1 ∈ c ∧ φ s.2.1 ∈ c) ∧ ¬(φ s.1 ∈ c ∧ φ s.2.2 ∈ c) := fun s h => by
      obtain ⟨l1, l2, l3, n1, n2, n3⟩ := two s h
      have cl := (hF _ (base s h)).isClique
      exact ⟨fun k => hc.indep _ k.1 _ k.2 (cl (by simp) (by simp) (ne _ _ l1 l2 n1)), fun k => hc.indep _ k.1 _ k.2 (cl (by simp) (by simp) (ne _ _ l1 l3 n2))⟩
    have far : ∀ e ∈ seventh.added, ¬(φ e.1 ∈ c ∧ φ e.2 ∈ c) := fun e he k => hc.indep _ k.1 _ k.2 (hs.adj e he)
    have o1 := one (0, 1, 2) (by decide); have o2 := one (0, 3, 4) (by decide); have o3 := one (5, 6, 7) (by decide)
    have o4 := one (8, 9, 10) (by decide); have o5 := one (11, 12, 13) (by decide); have o6 := one (14, 15, 16) (by decide)
    have t1 := three (0, 1, 2) (by decide); have t2 := three (0, 3, 4) (by decide)
    have f1 := far (1, 5) (by decide); have f2 := far (1, 8) (by decide); have f3 := far (2, 11) (by decide); have f4 := far (2, 14) (by decide)
    have f5 := far (3, 12) (by decide); have f6 := far (3, 15) (by decide); have f7 := far (4, 6) (by decide); have f8 := far (4, 9) (by decide)
    have f9 := far (7, 10) (by decide); have f10 := far (13, 16) (by decide)
    simp only at o1 o2 o3 o4 o5 o6 t1 t2 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
    constructor
    · intro h1
      have a4 : φ 4 ∉ c := fun k => f9 ⟨(o3.resolve_left fun q => f1 ⟨h1, q⟩).resolve_left fun q => f7 ⟨k, q⟩,
        (o4.resolve_left fun q => f2 ⟨h1, q⟩).resolve_left fun q => f8 ⟨k, q⟩⟩
      exact (o2.resolve_left fun k => t1.1 ⟨k, h1⟩).resolve_right a4
    · intro h3
      have a2 : φ 2 ∉ c := fun k => f10 ⟨(o5.resolve_left fun q => f3 ⟨k, q⟩).resolve_left fun q => f5 ⟨h3, q⟩,
        (o6.resolve_left fun q => f4 ⟨k, q⟩).resolve_left fun q => f6 ⟨h3, q⟩⟩
      exact (o1.resolve_left fun k => t2.1 ⟨k, h3⟩).resolve_right a2
  constructor <;> rintro ⟨c, hc, h1, h2⟩ <;> have := key c hc <;> rcases hs.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

/-- **057b as an equivalence**, for six bases of rays and two different rays. -/
theorem six_bases_iff (h9 : NinePatterns) {V : Type} {x : V → E} {F : Finset (Finset V)} {u v : V} (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t)
    (h6 : F.card = 6) (hne : u ≠ v) :
    (¬Occurs (orthGraph x) F u v true false ∧ ¬Occurs (orthGraph x) F u v false true) ↔ ∃ φ, Shows (orthGraph x) F u v seventh φ :=
  ⟨fun h => (six_bases h9 hx hF h6 hne h.1 h.2).2, fun ⟨_, h⟩ => seventh_forces h hF⟩

/-- **The hypotheses of 057b are met** at every overlap in `[√8/3, 1)`; by `row_three` at no other. -/
theorem six_met {p : ℝ} (h0 : √8 / 3 ≤ p) (h1 : p < 1) : ∃ (x : Fin 17 → E) (F : Finset (Finset (Fin 17))) (u v : Fin 17), IsRays x ∧
    (∀ t ∈ F, IsBase x t) ∧ F.card = 6 ∧ u ≠ v ∧ ¬Occurs (orthGraph x) F u v true false ∧ ¬Occurs (orthGraph x) F u v false true ∧
    overlap (x u) (x v) = p := by
  obtain ⟨x, F, u, v, h, o⟩ := sharp_three h0 h1
  exact ⟨x, F, u, v, h.isRays, h.base, h.bases, h.ne, h.type.not (by decide), h.type.not (by decide), o⟩

end TypeCosts
