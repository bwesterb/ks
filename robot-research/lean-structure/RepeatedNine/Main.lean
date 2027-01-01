import RepeatedNine.Occur
import RepeatedNine.Closures
import RepeatedNine.Exceptional

/-!
# Nine bases with 31 linked pairs and a repeated contact: main theorems (056bp41)

READ THIS.
* No hypothesis: `main_reductions`, `main_sources` (section 1), `exceptional_rigid`, `exceptional_exists` (section 5), `main_moves` (the free pairs of the four graphs turn).
* From the two runs of the programs (`MatchingSearch`, `PathSearch`): `main_classified`, `main_gaps`; with 056bp38 also `main_disjoint`.
* From `Realised` (coordinates printed by the program): `main_occur`.
* From `Factors` and `FurtherTriangles`: `main_rigid`.
-/

open scoped InnerProductSpace
open Classical TriangleRules SevenAndThree StrongLinks NineContacts ExtremeEights Finset

namespace RepeatedNine

theorem main_reductions : Reductions := reductions
theorem main_sources : TwoSources := twoSources

/-- **The list.** -/
theorem main_classified (H1 : MatchingSearch) (H2 : PathSearch) : Classified := fun V x e h lt => by
  obtain ⟨g, hg, k⟩ := twoSources V x e h
  have lt' : (contacts x fun i => e (g i)).card < 31 := by rw [contacts_order hg]; exact lt
  obtain ⟨m, q, a, b, c⟩ : Listed x fun i => e (g i) := k.elim (H1 V x _ (h.order hg) lt') (H2 V x _ (h.order hg) lt')
  exact ⟨m, q, a, by rw [← b, old_order hg], by rw [← c, contacts_order hg]⟩

/-- **`E` is 14 or 18 to 29.** -/
theorem main_gaps (H1 : MatchingSearch) (H2 : PathSearch) : Gaps := fun V x e h lt => by
  obtain ⟨m, -, -, -, c⟩ := main_classified H1 H2 V x e h lt
  rw [c]; exact number_range m

/-- **All 823 graphs.** -/
theorem main_disjoint (H1 : MatchingSearch) (H2 : PathSearch) (H3 : ExtremeEights.NineGraphs) : WithDisjoint := fun V x e h => by
  have le := (reductions V x e h).2.2.2.1
  rcases le.eq_or_lt with k | k
  · exact Or.inl ⟨k, H3 V x e h.bases k fun i => (h.bases.sub (Fin.succAbove_right_injective (p := i))).contacts_le.trans (h.eight i)⟩
  · exact Or.inr (main_classified H1 H2 V x e h k)

/-- **Every graph occurs.** -/
theorem main_occur (H : Realised) : AllOccur := fun m => by
  obtain ⟨V, x, q, r, g⟩ : ∃ (V : Type) (x : V → E) (q : Fin (size m) → V), RealRays x ∧ IsGraph x m q := by
    by_cases k : m = exceptional
    · subst k; exact exceptional_exists
    · exact H m k
  obtain ⟨e, h1, h2, h3⟩ := nine_of r g
  exact ⟨V, x, q, e, g, h1, h2, h3⟩

/-- The rays that are reached by common normals. -/
theorem upTo (F : Factors) (m : Graph) (h1 : m ∉ proper) (h2 : m ≠ exceptional) (P : Set (Fin (size m)))
    (hP : ∀ i ∈ P, Closed (fun a b : Fin (size m) => joined m a b = true) (Set.range fun j : Fin 6 => (⟨seedAt m j, (seed_all m).1 j⟩ : Fin (size m))) i) : UpToConjugacy m P := by
  obtain ⟨f, A, B, irr, par⟩ := F m h1 h2
  obtain ⟨G, c, hc⟩ := upTo_of_factor (H := fun a b : Fin (size m) => joined m a b = true) (v := fun j : Fin 6 => (⟨seedAt m j, (seed_all m).1 j⟩ : Fin (size m))) (fun i j k => (seed_all m).2.1 i j (congrArg Fin.val k))
    (seed_all m).2.2 (A := A) (B := B) irr
  refine ⟨f, ⟨irr⟩, G, c, fun V x q r g => ?_⟩
  obtain ⟨σ, X, C, Fr, o⟩ := hc (fun i => x (q i)) ⟨fun v => r.1 _, fun v w n => r.2 _ _ (g.inj.ne n)⟩ (fun i j k => (g.angle i j).2 k) fun X C s t Fr o => par V x q r g X C s t Fr fun i v hv => by
    obtain rfl : v = ⟨seedAt m i, (seed_all m).1 i⟩ := Fin.ext hv
    exact o i
  exact ⟨σ, X, C, Fr, fun i => o i (hP i i.2)⟩

/-- **Rigid up to conjugation**, but for the loose rays of the four graphs. -/
theorem main_rigid (F : Factors) (T : FurtherTriangles) : Rigid := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · by_cases h1 : m ∈ proper
    · exact T m h1
    by_cases h2 : m = exceptional
    · subst h2; exact exceptional_rigid
    exact upTo F m h1 h2 _ fun i _ => (order_all m h1 h2 i).resolve_right fun k => hm k.1
  · have no : ∀ m ∈ free, m ∉ proper ∧ m ≠ exceptional := by decide +kernel
    obtain ⟨h1, h2⟩ := no m hm
    exact upTo F m h1 h2 _ fun i hi => (order_all m h1 h2 i).resolve_right fun k => hi ((loose_iff m hm i).2 k.2)

/-- **The four others move.** -/
theorem main_moves : Moves := fun m hm => by
  obtain ⟨p, hp⟩ := free_data m hm
  refine ⟨p, fun a ha => ?_⟩
  obtain ⟨b, lb, ab, pa, pb, ja, ja', jb', w, wa, wb, wp⟩ := hp a ((loose_iff m hm a).1 ha)
  refine ⟨b, (loose_iff m hm b).2 lb, ab, ja, fun V x q r g => ?_⟩
  have hy : RealRays fun i => x (q i) := ⟨fun v => r.1 _, fun v w n => r.2 _ _ (g.inj.ne n)⟩
  obtain ⟨t1, t2⟩ := turn (y := fun i => x (q i)) (a := a) (b := b) (p := p) hy ab ((g.angle a b).2 ((ja b).2 (Or.inl rfl))) (fun i _ ib => (g.angle i a).trans ((ja' i).trans (or_iff_right ib)))
    (fun i ia _ => (g.angle i b).trans ((jb' i).trans (or_iff_right ia))) pa pb
  refine ⟨w, turned (fun i => x (q i)) a b, wa, wb, turned_zero, fun t i ia ib => turned_other ia ib t, t1.subset fun t ht k => ht ⟨k.1, ⟨Function.injective_id, fun i j => (k.2 i j).trans (g.angle i j)⟩⟩, t2 w wa wb wp⟩

end RepeatedNine
