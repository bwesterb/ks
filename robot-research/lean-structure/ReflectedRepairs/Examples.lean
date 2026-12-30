import ReflectedRepairs.Main
import FlatBudget.Examples

/-!
# Controls

* `hypotheses_met`: the hypotheses of (1) and (2) can be met (the places of the 31 rays of Conway and Kochen).
* `critical_met`: so can those of (3), with ray criticality (a smallest uncolourable part of the same list).
* `uncolourable_needed`: (1) is false for one base, which has a colouring.
* `critical_needed`: (3) is false without ray criticality (add many bases that touch nothing).
* `pattern_29_13`, `pattern_29_14`: the bound (3) for two graphs of bases of the table (29 rays, 13 and 14 bases).
-/

namespace ReflectedRepairs.Examples

open Classical TriangleRules
open NoFourfold (Covered Shared through Extra)
open FlatBudget (Flat Linear extraGraph numExtra numPairs numShared flat_of_disjoint)
open EndpointCaps (imbalance)
open Exchange.Examples TakeOver.Examples PatternRule
open TakeOver (Position)

/-- The hypotheses of (1) and (2). -/
theorem hypotheses_met : ∃ (V : Type) (_ : Fintype V) (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)),
    Position G x ∧ (∀ t ∈ T, G.IsNClique 3 t) ∧ Linear T ∧ Flat T ∧ GraphUncolourable G T := by
  obtain ⟨V, i, x, G, T, h1, h2, h3, h4, h5, -⟩ := FlatBudget.Examples.budget_met
  exact ⟨V, i, x, G, T, h1, h2, h3, h4, h5⟩

/-- The hypotheses of (3). -/
theorem critical_met : ∃ (V : Type) (_ : Fintype V) (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)),
    Position G x ∧ (∀ t ∈ T, G.IsNClique 3 t) ∧ Linear T ∧ Flat T ∧ GraphUncolourable G T ∧ RayCritical G T := by
  obtain ⟨V, i, x, G, T, h1, h2, h3, h4, h5⟩ := hypotheses_met
  obtain ⟨S, hS, min⟩ := Finset.exists_min_image (T.powerset.filter fun S => GraphUncolourable G S) Finset.card
    ⟨T, by simp [h5]⟩
  obtain ⟨hST, uS⟩ := Finset.mem_filter.1 hS
  rw [Finset.mem_powerset] at hST
  refine ⟨V, i, x, G, S, h1, fun t ht => h2 t (hST ht), fun s hs t ht => h3 s (hST hs) t (hST ht), fun v => ?_, uS, ?_⟩
  · exact (Finset.card_le_card (Finset.filter_subset_filter _ hST)).trans (h4 v)
  · rintro v ⟨t0, ht0, hv⟩
    have small : ¬GraphUncolourable G (S.filter fun t => v ∉ t) := fun h => by
      have := min _ (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ((Finset.filter_subset _ _).trans hST), h⟩)
      have lt : (S.filter fun t => v ∉ t).card < S.card :=
        Finset.card_lt_card (Finset.filter_ssubset.2 ⟨t0, ht0, not_not.2 hv⟩)
      omega
    unfold GraphUncolourable at small
    push Not at small
    obtain ⟨c, c1, c2⟩ := small
    exact ⟨c, fun a ha b hb _ _ => c1 a ha b hb, fun t ht hvt => c2 t (Finset.mem_filter.2 ⟨ht, hvt⟩)⟩

/-- One base: all hypotheses except "no colouring", and (1) is false. -/
theorem uncolourable_needed : ∃ (x : Fin 3 → E) (G : SimpleGraph (Fin 3)) (T : Finset (Finset (Fin 3))),
    Position G x ∧ (∀ t ∈ T, G.IsNClique 3 t) ∧ Linear T ∧ Flat T ∧
    ¬10 ^ 7 + 71000 * pOne G T + 129284 * surplus G T + 13 * cen T 0 0 + 7 * cen T 1 0 + 10992 * cen T 1 1 +
      39710 * imbalance T ≤ 311048 * numExtra G T + 231628 * numPairs T + 158840 * numShared T := by
  obtain ⟨x, G, T, h1, h2, h3, h4, h5⟩ := FlatBudget.Examples.budget_uncolourable_needed
  exact ⟨x, G, T, h1, h2, h3, h4, fun h => h5 (by omega)⟩

/-! ### Without criticality -/

attribute [-instance] instDecidableEqSum

section Add
variable {V : Type} (N : ℕ)

/-- `G` and `N` triangles. -/
def addG (G : SimpleGraph V) : SimpleGraph (V ⊕ (Fin N × Fin 3)) where
  Adj
    | .inl a, .inl b => G.Adj a b
    | .inr p, .inr q => p.1 = q.1 ∧ p.2 ≠ q.2
    | _, _ => False
  symm := ⟨by
    rintro (a | p) (b | q) h
    exacts [G.adj_symm h, h, h, ⟨h.1.symm, h.2.symm⟩]⟩
  loopless := ⟨by
    rintro (a | p) h
    exacts [G.loopless.irrefl a h, h.2 rfl]⟩

def old (t : Finset V) : Finset (V ⊕ (Fin N × Fin 3)) := t.map ⟨Sum.inl, Sum.inl_injective⟩
def tri (V : Type) {N : ℕ} (k : Fin N) : Finset (V ⊕ (Fin N × Fin 3)) :=
  Finset.univ.map ⟨fun i => Sum.inr (k, i), fun i j h => by simpa using h⟩

noncomputable def addT (T : Finset (Finset V)) : Finset (Finset (V ⊕ (Fin N × Fin 3))) :=
  T.image (old N) ∪ Finset.univ.image (tri V)

variable {N}
@[simp] lemma inl_old {t : Finset V} {v : V} : (Sum.inl v : V ⊕ (Fin N × Fin 3)) ∈ old N t ↔ v ∈ t := by simp [old]
@[simp] lemma inr_old {t : Finset V} {q : Fin N × Fin 3} : (Sum.inr q : V ⊕ (Fin N × Fin 3)) ∉ old N t := by simp [old]
@[simp] lemma inl_tri {k : Fin N} {v : V} : (Sum.inl v : V ⊕ (Fin N × Fin 3)) ∉ tri V k := by simp [tri]
@[simp] lemma inr_tri {k : Fin N} {q : Fin N × Fin 3} : (Sum.inr q : V ⊕ (Fin N × Fin 3)) ∈ tri V k ↔ q.1 = k := by
  obtain ⟨l, i⟩ := q
  unfold tri; rw [Finset.mem_map]
  constructor
  · rintro ⟨j, -, h⟩; exact (congrArg Prod.fst (Sum.inr_injective h)).symm
  · rintro rfl; exact ⟨i, Finset.mem_univ _, rfl⟩

lemma mem_addT {T : Finset (Finset V)} {s : Finset (V ⊕ (Fin N × Fin 3))} :
    s ∈ addT N T ↔ (∃ t ∈ T, old N t = s) ∨ ∃ k, tri V k = s := by simp [addT]

lemma new_base {T : Finset (Finset V)} {s : Finset (V ⊕ (Fin N × Fin 3))} (hs : s ∈ addT N T) {q : Fin N × Fin 3}
    (h : Sum.inr q ∈ s) : s = tri V q.1 := by
  rcases mem_addT.1 hs with ⟨t, -, rfl⟩ | ⟨k, rfl⟩
  · simp at h
  · rw [inr_tri] at h; rw [h]

lemma new_private {T : Finset (Finset V)} (q : Fin N × Fin 3) : ¬Shared (addT N T) (Sum.inr q) := by
  rintro ⟨s, hs, t, ht, hst, h1, h2⟩
  exact hst ((new_base hs h1).trans (new_base ht h2).symm)

/-- (3) is false without ray criticality. -/
theorem critical_needed : ∃ (V : Type) (_ : Fintype V) (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)),
    Position G x ∧ (∀ t ∈ T, G.IsNClique 3 t) ∧ Linear T ∧ Flat T ∧ GraphUncolourable G T ∧
    ¬((10 ^ 7 + 2 * 71000 * (priv T).card : ℝ) ≤ 2 * (155524 + 71000) * numExtra G T + kk 71000 0 0 * cen T 0 0 +
      kk 71000 1 0 * cen T 1 0 + kk 71000 1 1 * cen T 1 1 + kk 71000 2 0 * cen T 2 0 + kk 71000 2 1 * cen T 2 1 +
      kk 71000 2 2 * cen T 2 2) := by
  obtain ⟨V, i, x, G, T, h1, h2, h3, h4, h5⟩ := hypotheses_met
  set c := Fintype.card V with hc
  set N := 100 * (c ^ 2 + c) with hN
  refine ⟨V ⊕ (Fin N × Fin 3), inferInstance, Sum.elim x fun q => ax q.2, addG N G, addT N T, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (v | q)
    exacts [h1.ne_zero v, ax_ne q.2]
  · rintro (v | q) (w | q') h
    exacts [h1.orth v w h, h.elim, h.elim, ax_orthonormal.2 h.2]
  · intro s hs
    rcases mem_addT.1 hs with ⟨t, ht, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨?_, by rw [old, Finset.card_map]; exact (h2 t ht).2⟩
      rintro (v | q) hv (w | q') hw hne
      · exact (h2 t ht).1 (inl_old.1 hv) (inl_old.1 hw) (fun e => hne (by rw [e]))
      · exact absurd hw inr_old
      · exact absurd hv inr_old
      · exact absurd hv inr_old
    · refine ⟨?_, by rw [tri, Finset.card_map]; simp⟩
      rintro (v | q) hv (w | q') hw hne
      · exact absurd hv inl_tri
      · exact absurd hv inl_tri
      · exact absurd hw inl_tri
      · have a := inr_tri.1 hv
        have b := inr_tri.1 hw
        exact ⟨a.trans b.symm, fun e => hne (by rw [Prod.ext (a.trans b.symm) e])⟩
  · intro s hs t ht hst
    rcases mem_addT.1 hs with ⟨s', hs', rfl⟩ | ⟨k, rfl⟩ <;> rcases mem_addT.1 ht with ⟨t', ht', rfl⟩ | ⟨l, rfl⟩
    · rw [old, old, ← Finset.map_inter, Finset.card_map]
      exact h3 s' hs' t' ht' fun e => hst (by rw [e])
    all_goals
      refine le_trans (le_of_eq (Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem ?_))) zero_le_one
      rintro (v | q) hq <;> rw [Finset.mem_inter] at hq <;> obtain ⟨a, b⟩ := hq
      first
        | exact absurd a inl_tri
        | exact absurd b inl_tri
      first
        | exact absurd a inr_old
        | exact absurd b inr_old
        | exact hst (by rw [← inr_tri.1 a, ← inr_tri.1 b])
  · rintro (v | q)
    · have : through (addT N T) (Sum.inl v) ⊆ (through T v).image (old N) := fun s hs => by
        obtain ⟨a, b⟩ := Finset.mem_filter.1 hs
        rcases mem_addT.1 a with ⟨t, ht, rfl⟩ | ⟨k, rfl⟩
        · exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨ht, inl_old.1 b⟩)
        · exact absurd b inl_tri
      exact (Finset.card_le_card this).trans (Finset.card_image_le.trans (h4 v))
    · have : through (addT N T) (Sum.inr q) ⊆ {tri V q.1} := fun s hs => by
        obtain ⟨a, b⟩ := Finset.mem_filter.1 hs
        exact Finset.mem_singleton.2 (new_base a b)
      exact (Finset.card_le_card this).trans (by simp)
  · intro S hS
    obtain ⟨t, ht, h⟩ := h5 (Sum.inl ⁻¹' S) fun a ha b hb => hS _ ha _ hb
    refine ⟨old N t, mem_addT.2 (Or.inl ⟨t, ht, rfl⟩), ?_⟩
    rintro (v | q) hv
    exacts [h v (inl_old.1 hv), absurd hv inr_old]
  · have e1 : numExtra (addG N G) (addT N T) ≤ c ^ 2 := by
      have : (extraGraph (addG N G) (addT N T)).edgeFinset ⊆
          (Finset.univ : Finset (V × V)).image fun p => s(Sum.inl p.1, Sum.inl p.2) := by
        intro e he
        induction e with
        | h a b =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
          obtain ⟨⟨ad, no⟩, -, -⟩ := he
          rcases a with a | p <;> rcases b with b | q
          · exact Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, rfl⟩
          · exact ad.elim
          · exact ad.elim
          · exact absurd (inr_tri.2 ad.1.symm) (no _ (mem_addT.2 (Or.inr ⟨p.1, rfl⟩)) (inr_tri.2 rfl))
      refine (Finset.card_le_card this).trans (Finset.card_image_le.trans (le_of_eq ?_))
      rw [Finset.card_univ, Fintype.card_prod, ← hc]; ring
    have e2 : ∀ a b, cen (addT N T) a b ≤ c := fun a b => by
      have : (Finset.univ.filter fun v => OfType (addT N T) v a b) ⊆ (Finset.univ : Finset V).image Sum.inl := by
        rintro (v | q) hv
        · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        · obtain ⟨-, s, t, hst, e, -⟩ := Finset.mem_filter.1 hv
          have ms : s ∈ through (addT N T) (Sum.inr q) := by rw [e]; simp
          have mt : t ∈ through (addT N T) (Sum.inr q) := by rw [e]; simp
          exact absurd ⟨s, (Finset.mem_filter.1 ms).1, t, (Finset.mem_filter.1 mt).1, hst, (Finset.mem_filter.1 ms).2,
            (Finset.mem_filter.1 mt).2⟩ (new_private q)
      exact (Finset.card_le_card this).trans (Finset.card_image_le.trans (le_of_eq (by rw [Finset.card_univ])))
    have e3 : N * 3 ≤ (priv (addT N T)).card := by
      have : (Finset.univ : Finset (Fin N × Fin 3)).map ⟨Sum.inr, Sum.inr_injective⟩ ⊆ priv (addT N T) := by
        intro v hv
        obtain ⟨q, -, rfl⟩ := Finset.mem_map.1 hv
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨tri V q.1, mem_addT.2 (Or.inr ⟨q.1, rfl⟩), inr_tri.2 rfl⟩, new_private q⟩
      have := Finset.card_le_card this
      rwa [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
    have k : ∀ a b, (cen (addT N T) a b : ℝ) ≤ c := fun a b => by exact_mod_cast e2 a b
    have e1 : (numExtra (addG N G) (addT N T) : ℝ) ≤ c ^ 2 := by exact_mod_cast e1
    have e3 : (300 * (c ^ 2 + c) : ℝ) ≤ (priv (addT N T)).card := by
      have : 300 * (c ^ 2 + c) ≤ (priv (addT N T)).card := by omega
      exact_mod_cast this
    have k0 : kk 71000 0 0 = 16827 := by norm_num [kk]
    have k1 : kk 71000 1 0 = 155976 := by norm_num [kk]
    have k2 : kk 71000 1 1 = 311048 := by norm_num [kk]
    have k3 : kk 71000 2 0 = 311048 := by norm_num [kk]
    have k4 : kk 71000 2 1 = 466572 := by norm_num [kk]
    have k5 : kk 71000 2 2 = 622096 := by norm_num [kk]
    have := k 0 0
    have := k 1 0
    have := k 1 1
    have := k 2 0
    have := k 2 1
    have := k 2 2
    have c0 : (0:ℝ) ≤ c := Nat.cast_nonneg _
    rw [k0, k1, k2, k3, k4, k5]
    intro h
    have := sq_nonneg (c:ℝ)
    linarith

end Add

/-! ### Two graphs of bases from the table -/

section Pattern
variable {V : Type} [Fintype V] {x : V → E} {G : SimpleGraph V} {T : Finset (Finset V)}

/-- 29 rays in 13 bases, 19 of them private, three centres of type 00 and seven of type 11: at least 24 extra pairs
(029b gives 22). -/
theorem pattern_29_13 (h1 : Position G x) (h2 : ∀ t ∈ T, G.IsNClique 3 t) (h3 : Linear T) (h4 : Flat T) (h5 : GraphUncolourable G T)
    (h6 : RayCritical G T) (p : (priv T).card = 19) (c0 : cen T 0 0 = 3) (c1 : cen T 1 0 = 0) (c2 : cen T 1 1 = 7)
    (c3 : cen T 2 0 = 0) (c4 : cen T 2 1 = 0) (c5 : cen T 2 2 = 0) : 24 ≤ numExtra G T := by
  have := critical_theorem x G T h1 h2 h3 h4 h5 h6 71000 (by norm_num) le_rfl
  rw [p, c0, c1, c2, c3, c4, c5] at this
  norm_num [kk] at this
  by_contra h
  have : (numExtra G T : ℝ) ≤ 23 := by exact_mod_cast (by omega : numExtra G T ≤ 23)
  linarith

/-- 29 rays in 14 bases, 16 of them private, thirteen centres of type 11: at least 19 extra pairs (029b gives 16). -/
theorem pattern_29_14 (h1 : Position G x) (h2 : ∀ t ∈ T, G.IsNClique 3 t) (h3 : Linear T) (h4 : Flat T) (h5 : GraphUncolourable G T)
    (h6 : RayCritical G T) (p : (priv T).card = 16) (c0 : cen T 0 0 = 0) (c1 : cen T 1 0 = 0) (c2 : cen T 1 1 = 13)
    (c3 : cen T 2 0 = 0) (c4 : cen T 2 1 = 0) (c5 : cen T 2 2 = 0) : 19 ≤ numExtra G T := by
  have := critical_theorem x G T h1 h2 h3 h4 h5 h6 71000 (by norm_num) le_rfl
  rw [p, c0, c1, c2, c3, c4, c5] at this
  norm_num [kk] at this
  by_contra h
  have : (numExtra G T : ℝ) ≤ 18 := by exact_mod_cast (by omega : numExtra G T ≤ 18)
  linarith

end Pattern

end ReflectedRepairs.Examples
