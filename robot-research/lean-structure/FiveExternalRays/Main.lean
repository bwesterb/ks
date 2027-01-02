import EightAtTwentyThree.Main

/-!
# Five external rays at weight nineteen; weight twenty-six (math-model 107zw): READ THIS
-/

open scoped InnerProductSpace
open Classical
open Finset

namespace FiveExternalRays

open TriangleRules (E)
open FifteenOff (Indep)
open WeightedCircle (nbrs)
open OneDoubledRay (common)
open ThreeMarks (ne_of_orth)
open WeightTwentyThree EightAtTwentyThree

/-- **The five-ray lemma** (small exact check of section 2), as it is stated: to one of the two systems of 073e add five different rays `y 0, …, y 4`, each with independent
neighbours in the system, no two with a common neighbour there, the right angles among the five a matching.  Then an independent six of the system and three of the five
go together. -/
def FiveRays : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (w : V → ℕ), BowTies.IsRays x → (Is x w G16 W16 16 ∨ Is x w G19 W19 19) →
  ∀ y : Fin 5 → E, BowTies.IsRays y → (∀ i v, ∀ r : ℝ, x v ≠ r • y i) →
    (∀ i a b, ⟪y i, x a⟫_ℝ = 0 → ⟪y i, x b⟫_ℝ = 0 → ⟪x a, x b⟫_ℝ ≠ 0) →
    (∀ i j, i ≠ j → ∀ a, ⟪y i, x a⟫_ℝ = 0 → ⟪y j, x a⟫_ℝ ≠ 0) →
    (∀ i j k, ⟪y i, y j⟫_ℝ = 0 → ⟪y i, y k⟫_ℝ = 0 → j = k) →
    ∃ S, Indep x S ∧ 6 ≤ ∑ v ∈ S, w v ∧ ∃ L : Finset (Fin 5), #L = 3 ∧ (∀ i ∈ L, ∀ j ∈ L, i ≠ j → ⟪y i, y j⟫_ℝ ≠ 0) ∧ ∀ i ∈ L, ∀ v ∈ S, ⟪y i, x v⟫_ℝ ≠ 0

variable {V : Type} [Fintype V] {x : V → E} {w : V → ℕ}

/-- The system apart from `v` and its neighbours. -/
abbrev sub (x : V → E) (v : V) : rest x v → E := fun u => x u

theorem edge_any (hx : BowTies.IsRays x) (I : Is x w G16 W16 16 ∨ Is x w G19 W19 19) {u v : V} (o : ⟪x u, x v⟫_ℝ = 0) : w u = tau x u ∨ w v = tau x v :=
  I.elim (fun I => edge_covered hx ok16 I o) fun I => edge_covered hx ok19 I o

/-- **The neighbours of a neighbour `a` of `v`** in the rest are independent. -/
theorem label_free (hx : BowTies.IsRays x) (wt : ∀ v, tau x v ≤ w v) {v : V} (I : Is (sub x v) (fun u => w u) G16 W16 16 ∨ Is (sub x v) (fun u => w u) G19 W19 19)
    {a : V} (ha : a ∈ nbrs x v) (p r : rest x v) (op : ⟪x a, x p⟫_ℝ = 0) (or : ⟪x a, x r⟫_ℝ = 0) : ⟪x p, x r⟫_ℝ ≠ 0 := by
  intro o
  have hy : BowTies.IsRays (sub x v) := ⟨fun u => hx.1 u, fun u u' n => hx.2 u u' fun e => n (Subtype.ext e)⟩
  have aP : ∀ u : rest x v, u.1 ≠ a := fun u e => (mem_rest.1 u.2).2 (by rw [e]; exact mem_nbrs.1 ha)
  have more : ∀ {p r : rest x v}, ⟪x a, x p⟫_ℝ = 0 → ⟪x a, x r⟫_ℝ = 0 → ⟪x p, x r⟫_ℝ = 0 → tau (sub x v) p < tau x p := by
    intro p r op or o
    have B : RotatingSectors.IsB x {a, p.1, r.1} := base3 hx op or o
    unfold tau
    rw [← card_map ⟨fun t : Finset (rest x v) => t.map (Function.Embedding.subtype fun u => u ∈ rest x v), map_injective _⟩]
    refine card_lt_card ((ssubset_iff_of_subset fun t ht => ?_).2 ⟨{a, p.1, r.1}, mem_filter.2 ⟨mem_univ _, B, by simp⟩, fun h => ?_⟩)
    · obtain ⟨t, h, rfl⟩ := mem_map.1 ht
      simp only [mem_filter, mem_univ, true_and] at h
      exact mem_filter.2 ⟨mem_univ _, base_map h.1, mem_map.2 ⟨p, h.2, rfl⟩⟩
    · obtain ⟨t, -, e⟩ := mem_map.1 h
      have : a ∈ t.map (Function.Embedding.subtype fun u => u ∈ rest x v) := by
        change _ = _ at e
        simp only [Function.Embedding.coeFn_mk] at e
        rw [e]; simp
      obtain ⟨u, -, e⟩ := mem_map.1 this
      exact aP u e
  rcases edge_any hy I (u := p) (v := r) o with h | h
  · have := more op or o; have := wt p; have h' : w p = tau (sub x v) p := h; omega
  · have := more or op (by rw [real_inner_comm]; exact o); have := wt r; have h' : w r = tau (sub x v) r := h; omega

/-- Two different neighbours of `v` have no common neighbour in the rest. -/
theorem label_apart (hx : BowTies.IsRays x) {v a b : V} (ha : a ∈ nbrs x v) (hb : b ∈ nbrs x v) (ab : a ≠ b) (p : rest x v) (h : ⟪x a, x p⟫_ℝ = 0) : ⟪x b, x p⟫_ℝ ≠ 0 := fun h' =>
  (mem_rest.1 p.2).1 (common hx ab h (by rw [real_inner_comm]; exact mem_nbrs.1 ha) h' (by rw [real_inner_comm]; exact mem_nbrs.1 hb))

/-- An independent set of the rest together with compatible neighbours of `v`. -/
theorem join {v : V} {S : Finset (rest x v)} (iS : Indep (sub x v) S) {L : Finset V} (hL : L ⊆ nbrs x v) (iL : Indep x L) (c : ∀ a ∈ L, ∀ u ∈ S, ⟪x a, x u⟫_ℝ ≠ 0) :
    ∃ S', Indep x S' ∧ ∑ u ∈ S', w u = ∑ a ∈ L, w a + ∑ u ∈ S, w u.1 := by
  have d : Disjoint L (S.map (Function.Embedding.subtype fun u => u ∈ rest x v)) := disjoint_left.2 fun a h h' => by
    obtain ⟨u, -, rfl⟩ := mem_map.1 h'; exact (mem_rest.1 u.2).2 (mem_nbrs.1 (hL h))
  refine ⟨L ∪ S.map (Function.Embedding.subtype fun u => u ∈ rest x v), fun a ha b hb ab => ?_, by rw [sum_union d, sum_map]; rfl⟩
  rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
  · exact iL a ha b hb ab
  · obtain ⟨u, hu, rfl⟩ := mem_map.1 hb; exact c a ha u hu
  · obtain ⟨u, hu, rfl⟩ := mem_map.1 ha; rw [real_inner_comm]; exact c b hb u hu
  · obtain ⟨a, ha1, rfl⟩ := mem_map.1 ha
    obtain ⟨b, hb1, rfl⟩ := mem_map.1 hb
    exact iS a ha1 b hb1 fun e => ab (by rw [e])

/-- **Two compatible labels** (or one, `a = b`) fit an independent six. -/
theorem two_labels (hx : BowTies.IsRays x) (wt : ∀ v, tau x v ≤ w v) {v : V} (I : Is (sub x v) (fun u => w u) G16 W16 16 ∨ Is (sub x v) (fun u => w u) G19 W19 19)
    {L : Finset V} (hL : L ⊆ nbrs x v) (iL : Indep x L) (c : #L ≤ 2) : ∃ S', Indep x S' ∧ ∑ a ∈ L, w a + 6 ≤ ∑ u ∈ S', w u := by
  have lo : ∀ a ∈ nbrs x v, ∀ p ∈ univ.filter (fun u : rest x v => ⟪x a, x u⟫_ℝ = 0), ∀ r ∈ univ.filter (fun u : rest x v => ⟪x a, x u⟫_ℝ = 0), p ≠ r →
      ⟪sub x v p, sub x v r⟫_ℝ ≠ 0 ∧ ∀ c, ⟪sub x v p, sub x v c⟫_ℝ = 0 → ⟪sub x v r, sub x v c⟫_ℝ ≠ 0 := by
    intro a ha p hp r hr pr
    have op := (mem_filter.1 hp).2
    have or := (mem_filter.1 hr).2
    refine ⟨label_free hx wt I ha p r op or, fun c o1 o2 => (mem_rest.1 c.2).2 ?_⟩
    rw [show c.1 = a from common hx (fun e => pr (Subtype.ext e)) o1 (by rw [real_inner_comm]; exact op) o2 (by rw [real_inner_comm]; exact or)]
    exact mem_nbrs.1 ha
  obtain ⟨a, b, ab⟩ : ∃ a b, L ⊆ {a, b} := by
    by_cases h0 : #L = 0
    · exact ⟨v, v, by rw [card_eq_zero.1 h0]; exact empty_subset _⟩
    by_cases h1 : #L = 1
    · obtain ⟨a, e⟩ := card_eq_one.1 h1; exact ⟨a, a, by rw [e]; simp⟩
    · obtain ⟨a, b, -, e⟩ := card_eq_two.1 (by omega : #L = 2); exact ⟨a, b, by rw [e]⟩
  let N : V → Finset (rest x v) := fun a => if a ∈ nbrs x v then univ.filter (fun u : rest x v => ⟪x a, x u⟫_ℝ = 0) else ∅
  have lN : ∀ a, ∀ p ∈ N a, ∀ r ∈ N a, p ≠ r → ⟪sub x v p, sub x v r⟫_ℝ ≠ 0 ∧ ∀ c, ⟪sub x v p, sub x v c⟫_ℝ = 0 → ⟪sub x v r, sub x v c⟫_ℝ ≠ 0 := by
    intro a
    by_cases h : a ∈ nbrs x v
    · simp only [N, ite_eq_left h]; exact lo a h
    · simp only [N, ite_eq_right h]; intro p hp; exact absurd hp (notMem_empty _)
  obtain ⟨S, iS, d1, d2, h6⟩ : ∃ S, Indep (sub x v) S ∧ Disjoint S (N a) ∧ Disjoint S (N b) ∧ 6 ≤ ∑ u ∈ S, w u.1 :=
    I.elim (fun I => six_avoids ok16 I (lN a) (lN b)) fun I => six_avoids ok19 I (lN a) (lN b)
  obtain ⟨S', i', e⟩ := join (w := w) iS hL iL fun c hc u hu o => by
    have m : u ∈ N c := by simp only [N, ite_eq_left (hL hc)]; exact mem_filter.2 ⟨mem_univ _, o⟩
    rcases mem_insert.1 (ab hc) with h | h
    · exact disjoint_left.1 d1 hu (h ▸ m)
    · exact disjoint_left.1 d2 hu (mem_singleton.1 h ▸ m)
  exact ⟨S', i', by omega⟩

/-- **The theorem.**  Weight 26 without an independent nine: `q ≥ 2 w + 2` where `w ≥ 2`, and `q ≥ 3` everywhere. -/
theorem twenty_six_sharp (H : Nineteen) (N : NoHeavy) (U : UnitRun) (D : DoubledRun) (R : FiveRays) (hx : BowTies.IsRays x) (w1 : ∀ v, 1 ≤ w v) (wt : ∀ v, tau x v ≤ w v)
    (hW : ∑ v, w v = 26) (no : ∀ S, Indep x S → ∑ v ∈ S, w v ≤ 8) (v : V) : (2 ≤ w v → 2 * w v + 2 ≤ q x w v) ∧ 3 ≤ q x w v := by
  obtain ⟨lo, hi⟩ := twenty_six H N U D hx w1 wt hW no v
  refine ⟨fun w2 => ?_, by have := w1 v; omega⟩
  by_contra k
  have v2 : w v = 2 := by by_contra h; exact k (hi (by omega))
  have q5 : q x w v = 5 := by omega
  have nv : v ∉ nbrs x v := fun h => ne_of_orth hx (mem_nbrs.1 h) rfl
  have s19 : ∑ u : rest x v, w u.1 = 19 := by
    have := sum_sdiff (f := w) (subset_univ (insert v (nbrs x v)))
    rw [sum_insert nv, hW] at this
    have e : ∑ u : rest x v, w u.1 = ∑ u ∈ rest x v, w u := sum_coe_sort _ w
    rw [e]; unfold rest; unfold q at q5; omega
  have hy : BowTies.IsRays (sub x v) := ⟨fun u => hx.1 u, fun u u' n => hx.2 u u' fun e => n (Subtype.ext e)⟩
  rcases H _ (sub x v) (fun u => w u) hy (fun u => w1 u) (fun u => (tau_sub x _ u).trans (wt u)) (by omega) with ⟨S, iS, hS⟩ | ⟨-, I⟩
  · obtain ⟨S', i', e⟩ := adjoin (w := w) v iS
    have := no S' i'
    have hS : ∑ u : rest x v, w u.1 ≤ 3 * ∑ u ∈ S, w u.1 := hS
    omega
  -- labels of weight at most two
  have l2 : ∀ a ∈ nbrs x v, w a ≤ 2 := fun a ha => by
    obtain ⟨S', i', e⟩ := two_labels hx wt I (L := {a}) (singleton_subset_iff.2 ha) (fun b hb c hc bc => absurd ((mem_singleton.1 hb).trans (mem_singleton.1 hc).symm) bc) (by simp)
    have := no S' i'; rw [sum_singleton] at e; omega
  have mat : ∀ a b c, a ∈ nbrs x v → b ∈ nbrs x v → c ∈ nbrs x v → ⟪x a, x b⟫_ℝ = 0 → ⟪x a, x c⟫_ℝ = 0 → b = c := fun a b c ha hb hc h1 h2 => by
    exact common hx (ne_of_orth hx (mem_nbrs.1 ha)) (mem_nbrs.1 hb) (mem_nbrs.1 hc) h1 h2
  have l1 : ∀ a ∈ nbrs x v, w a = 1 := fun a ha => by
    by_contra ne
    have a2 : w a = 2 := by have := l2 a ha; have := w1 a; omega
    have rem : ∑ u ∈ (nbrs x v).erase a, w u = 3 := by have := add_sum_erase _ w ha; unfold q at q5; omega
    have c2 : 2 ≤ #((nbrs x v).erase a) := by
      have := sum_le_card_nsmul _ w 2 fun u (hu : u ∈ (nbrs x v).erase a) => l2 u (mem_erase.1 hu).2
      rw [rem, smul_eq_mul] at this; omega
    obtain ⟨b, hb, c, hc, bc⟩ := one_lt_card.1 c2
    obtain ⟨d, hd, o⟩ : ∃ d ∈ (nbrs x v).erase a, ⟪x a, x d⟫_ℝ ≠ 0 := by
      by_contra k
      push Not at k
      exact bc (mat a b c ha (mem_erase.1 hb).2 (mem_erase.1 hc).2 (k b hb) (k c hc))
    obtain ⟨da, dn⟩ := mem_erase.1 hd
    obtain ⟨S', i', e⟩ := two_labels hx wt I (L := {a, d}) (by intro u hu; rcases mem_insert.1 hu with h | h; exacts [h ▸ ha, mem_singleton.1 h ▸ dn]) (by
      intro p hp r hr pr
      simp only [mem_insert, mem_singleton] at hp hr
      rcases hp with rfl | rfl <;> rcases hr with rfl | rfl
      · exact absurd rfl pr
      · exact o
      · rw [real_inner_comm]; exact o
      · exact absurd rfl pr) card_le_two
    have := no S' i'; rw [sum_pair da.symm] at e; have := w1 d; omega
  have c5 : #(nbrs x v) = 5 := by unfold q at q5; rw [sum_congr rfl l1] at q5; simpa using q5
  let f : Fin 5 ↪ V := ((nbrs x v).equivFinOfCardEq c5).symm.toEmbedding.trans (Function.Embedding.subtype fun u => u ∈ nbrs x v)
  have fm : ∀ i, f i ∈ nbrs x v := fun i => (((nbrs x v).equivFinOfCardEq c5).symm i).2
  obtain ⟨S, iS, h6, L, cL, iL, com⟩ := R _ (sub x v) (fun u => w u) hy I (fun i => x (f i)) ⟨fun i => hx.1 _, fun i j ij => hx.2 _ _ fun e => ij (f.injective e)⟩
    (fun i u => hx.2 (f i) u.1 fun e => (mem_rest.1 u.2).2 (e ▸ mem_nbrs.1 (fm i))) (fun i p r h1 h2 => label_free hx wt I (fm i) p r h1 h2)
    (fun i j ij p h => label_apart hx (fm i) (fm j) (fun e => ij (f.injective e)) p h) (fun i j k h1 h2 => f.injective (mat _ _ _ (fm i) (fm j) (fm k) h1 h2))
  obtain ⟨S', i', e⟩ := join (w := w) iS (L := L.map f) (fun a ha => by obtain ⟨i, -, rfl⟩ := mem_map.1 ha; exact fm i) (fun a ha b hb ab => by
    obtain ⟨i, hi, rfl⟩ := mem_map.1 ha
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hb
    exact iL i hi j hj fun e => ab (by rw [e])) (fun a ha u hu => by obtain ⟨i, hi, rfl⟩ := mem_map.1 ha; exact com i hi u hu)
  have := no S' i'
  rw [sum_map, sum_congr rfl fun i _ => l1 _ (fm i)] at e
  have h6 : 6 ≤ ∑ u ∈ S, w u.1 := h6
  simp at e; omega

end FiveExternalRays
