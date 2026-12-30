import FrameForest.Space
import FrameForest.Average
import FrameForest.Sparse
import FlatFits.Main

/-!
# The bases of a flat system of rays as a graph (for math-model 033b)

`H x = baseGraph (bases (orthGraph x))`: vertices = bases, edges = shared rays.
-/

open scoped InnerProductSpace
open Classical TriangleRules
open NoFourfold (through)
open FlatBudget (sharedIn numShared numPairs)

namespace FrameForest

variable {V : Type} [Fintype V] {x : V → E}

/-- The bases of the system. -/
abbrev Bs (x : V → E) := {t // t ∈ bases (orthGraph x)}

noncomputable instance (priority := high) : DecidableEq (Bs x) := fun _ _ => Classical.propDecidable _

/-- The graph of bases. -/
noncomputable abbrev H (x : V → E) : SimpleGraph (Bs x) := FlatFits.baseGraph (bases (orthGraph x))

lemma isBase {t : Finset V} (ht : t ∈ bases (orthGraph x)) : (orthGraph x).IsNClique 3 t := mem_bases.1 ht

lemma places (hx : BowTies.IsRays x) : FlatFits.Places x (bases (orthGraph x)) where
  ne_zero := hx.ne_zero
  not_parallel := hx.not_parallel
  bases _ ht := ⟨(isBase ht).card_eq, fun v _ => hx.ne_zero v, fun _ hv _ hw hvw =>
    ((isBase ht).isClique hv hw hvw).2⟩

omit [Fintype V] in
lemma embedding (hx : BowTies.IsRays x) : IsEmbedding (orthGraph x) x :=
  ⟨hx.ne_zero, hx.not_parallel, fun _ _ h => h.2⟩

lemma flat_of (hF : ∀ v, k (orthGraph x) v ≤ 2) : FlatFits.Flat (bases (orthGraph x)) := by
  intro v s hs t ht u hu vs vt vu
  by_contra h
  push Not at h
  have : ({s, t, u} : Finset (Finset V)) ⊆ {t ∈ bases (orthGraph x) | v ∈ t} := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp [*]
  have := (Finset.card_le_card this).trans (hF v)
  rw [Finset.card_eq_three.2 ⟨s, t, u, h.1, h.2.1, h.2.2, rfl⟩] at this
  omega

lemma adj_iff {s t : Bs x} : (H x).Adj s t ↔ s ≠ t ∧ ∃ v, v ∈ s.1 ∧ v ∈ t.1 := Iff.rfl

/-- The degree of a base = the number of its shared rays. -/
theorem degree_H (hx : BowTies.IsRays x) (hF : ∀ v, k (orthGraph x) v ≤ 2) (t : Bs x) :
    (H x).degree t = (sharedIn (bases (orthGraph x)) t.1).card := by
  have hS := noSquare hx
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h1 : ∀ s ∈ (H x).neighborFinset t, ∃ v, v ∈ t.1 ∧ v ∈ s.1 := fun s hs => by
    rw [SimpleGraph.mem_neighborFinset] at hs; exact hs.2
  choose f hf1 hf2 using h1
  refine Finset.card_bij f (fun s hs => ?_) (fun s hs s' hs' e => ?_) (fun v hv => ?_)
  · rw [SimpleGraph.mem_neighborFinset] at hs
    refine Finset.mem_filter.2 ⟨hf1 s (by simpa using hs), t.1, t.2, s.1, s.2, fun e => hs.1 (Subtype.ext e),
      hf1 _ _, hf2 _ _⟩
  · have a1 := hs; have a2 := hs'
    rw [SimpleGraph.mem_neighborFinset] at a1 a2
    rcases flat_of hF (f s hs) t.1 t.2 s.1 s.2 s'.1 s'.2 (hf1 _ _) (hf2 _ _) (e ▸ hf2 _ _) with h | h | h
    · exact absurd (Subtype.ext h) a1.1
    · exact absurd (Subtype.ext h) a2.1
    · exact Subtype.ext h
  · obtain ⟨hv, a, ha, c, hc, hac, va, vc⟩ := Finset.mem_filter.1 hv
    have : ∃ s : Bs x, s ≠ t ∧ v ∈ s.1 := by
      by_cases h : a = t.1
      · exact ⟨⟨c, hc⟩, fun e => hac (h.trans (congrArg Subtype.val e).symm), vc⟩
      · exact ⟨⟨a, ha⟩, fun e => h (congrArg Subtype.val e), va⟩
    obtain ⟨s, hst, hvs⟩ := this
    have hs : s ∈ (H x).neighborFinset t := by
      rw [SimpleGraph.mem_neighborFinset]; exact ⟨hst.symm, v, hv, hvs⟩
    refine ⟨s, hs, ?_⟩
    by_contra h
    exact hst (Subtype.ext (base_eq hS s.2 t.2 h (hf2 s hs) hvs (hf1 s hs) hv))

lemma sum_bases (f : Finset V → ℤ) : ∑ t : Bs x, f t.1 = ∑ t ∈ bases (orthGraph x), f t :=
  Finset.sum_coe_sort (bases (orthGraph x)) f

lemma sum_basesN (f : Finset V → ℕ) : ∑ t : Bs x, f t.1 = ∑ t ∈ bases (orthGraph x), f t :=
  Finset.sum_coe_sort (bases (orthGraph x)) f

lemma edges_H (hx : BowTies.IsRays x) (hF : ∀ v, k (orthGraph x) v ≤ 2) :
    (H x).edgeFinset.card = numShared (bases (orthGraph x)) := by
  have h1 := (H x).sum_degrees_eq_twice_card_edges
  rw [Finset.sum_congr rfl fun t _ => degree_H hx hF t, sum_basesN fun t => (sharedIn _ t).card,
    FlatBudget.sum_sharedIn hF] at h1
  omega

/-- `n + w = 3 T`. -/
theorem count_rays (hx : BowTies.IsRays x) (hF : ∀ v, k (orthGraph x) v ≤ 2)
    (hc : ∀ v, ∃ t ∈ bases (orthGraph x), v ∈ t) :
    Fintype.card V + (H x).edgeFinset.card = 3 * (bases (orthGraph x)).card := by
  rw [edges_H hx hF, ← FlatBudget.card_union (fun t ht => isBase ht) hF]
  congr 1
  rw [show (bases (orthGraph x)).biUnion id = Finset.univ by ext v; simpa using hc v, Finset.card_univ]

omit [Fintype V] in
lemma pairs_eq (d : ℕ) : (2 * d.choose 2 : ℤ) = d * d - d := by
  have : 2 * d.choose 2 = d * (d - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
  rcases d with _ | d
  · simp
  · have h : (2 * (d + 1).choose 2 : ℤ) = ((d + 1) * d : ℕ) := by exact_mod_cast this
    rw [h]; push_cast; ring

lemma ext_card (hc : ∀ v, ∃ t ∈ bases (orthGraph x), v ∈ t) (v : V) :
    (FlatBudget.ext (orthGraph x) (bases (orthGraph x)) v).card = m (orthGraph x) v := by
  rw [m]; congr 1; ext u
  rw [FlatBudget.mem_ext, extra, Finset.mem_filter, and_iff_right (Finset.mem_univ u)]
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩
    exact ⟨h1, fun w hw => h2 _ (tri_mem_bases h1 hw.1 hw.2) (by simp) (by simp)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, fun t ht hv hu => ?_⟩, hc v, hc u⟩
    obtain ⟨a, c, h3, h4, h5, rfl⟩ := tri_mem (isBase ht) hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact (orthGraph x).loopless.irrefl _ h1
    · exact h2 c ⟨h4, h5⟩
    · exact h2 a ⟨h3, h5.symm⟩

/-- `∑ D(B) = ∑ k m + 2 w`. -/
theorem sum_D (hF : ∀ v, k (orthGraph x) v ≤ 2) :
    ∑ t ∈ bases (orthGraph x), D (orthGraph x) t =
      ∑ v, k (orthGraph x) v * m (orthGraph x) v + 2 * numShared (bases (orthGraph x)) := by
  have h1 : ∑ t ∈ bases (orthGraph x), D (orthGraph x) t =
      ∑ v, k (orthGraph x) v * (m (orthGraph x) v + (k (orthGraph x) v - 1)) := by
    simp only [D, k, ← smul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  rw [h1, numShared, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h2 := hF v
  have h3 : NoFourfold.Shared (bases (orthGraph x)) v ↔ 2 ≤ k (orthGraph x) v := FlatBudget.shared_iff
  simp only [h3]
  generalize k (orthGraph x) v = c at *
  interval_cases c <;> simp; ring

/-- **Inequality (1) of math-model 033b**, with savings `s`; `d t` is the number of shared rays of the
base `t`, so that `∑ (d² - 2 d) = 2 (W - w)`. -/
theorem inequality_one (hx : BowTies.IsRays x) (hF : ∀ v, k (orthGraph x) v ≤ 2)
    (hc : ∀ v, ∃ t ∈ bases (orthGraph x), v ∈ t)
    (hG : GraphUncolourable (orthGraph x) (bases (orthGraph x))) (s : V → ℕ)
    (hs : ∀ v, PatternRule.dir.real (FlatBudget.Lo (orthGraph x) (bases (orthGraph x)) x v) ≤
      (155524 * (k (orthGraph x) v * m (orthGraph x) v + zs (bases (orthGraph x)) v) - s v) / 10 ^ 7) :
    10 ^ 7 + ∑ v, (s v : ℤ) ≤ 155524 * (∑ t : Bs x, (D (orthGraph x) t.1 : ℤ) +
      ∑ t : Bs x, (((H x).degree t : ℤ) * (H x).degree t - 2 * (H x).degree t)) := by
  have h1 := average (FlatBudget.pos_of (embedding hx)) (fun t ht => isBase ht) hG s (fun v => by
    rw [ext_card hc]; exact hs v)
  simp only [ext_card hc] at h1
  have h2 := sum_D hF
  have h3 : (2 * numPairs (bases (orthGraph x)) : ℤ) - 2 * numShared (bases (orthGraph x)) =
      ∑ t : Bs x, (((H x).degree t : ℤ) * (H x).degree t - 2 * (H x).degree t) := by
    have e1 : (2 * numShared (bases (orthGraph x)) : ℤ) = ∑ t : Bs x, ((H x).degree t : ℤ) := by
      rw [← edges_H hx hF]; exact_mod_cast ((H x).sum_degrees_eq_twice_card_edges).symm
    have e2 : (2 * numPairs (bases (orthGraph x)) : ℤ) =
        ∑ t : Bs x, (((H x).degree t : ℤ) * (H x).degree t - (H x).degree t) := by
      rw [numPairs, Nat.cast_sum, Finset.mul_sum, ← sum_bases fun t => 2 * (((sharedIn _ t).card.choose 2 : ℕ) : ℤ)]
      exact Finset.sum_congr rfl fun t _ => by rw [degree_H hx hF, pairs_eq]
    rw [e1, e2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have h4 : (∑ t : Bs x, (D (orthGraph x) t.1 : ℤ)) =
      ∑ v, (k (orthGraph x) v * m (orthGraph x) v : ℤ) + 2 * numShared (bases (orthGraph x)) := by
    rw [sum_bases fun t => (D (orthGraph x) t : ℤ)]; exact_mod_cast h2
  have h5 : (10 ^ 7 + ∑ v, (s v : ℤ)) ≤
      155524 * (∑ v, (k (orthGraph x) v * m (orthGraph x) v : ℤ) + 2 * numPairs (bases (orthGraph x))) := by
    exact_mod_cast h1
  rw [h4, ← h3]; linarith

/-! ### What it means to be stuck -/

/-- The members of a set of bases, as vertices of `H x`. -/
noncomputable def mem (C : Finset (Finset V)) : Finset (Bs x) := {t | t.1 ∈ C}

lemma mem_mem {C : Finset (Finset V)} {t : Bs x} : t ∈ mem C ↔ t.1 ∈ C := by simp [mem]

variable {b : Fin 3 → V} {C : Finset (Finset V)}

/-- **A stuck set has more shared rays than bases**, and every member has two neighbours in it.  This
uses the forest. -/
theorem stuck_core (hx : BowTies.IsRays x) (hb : IsFrame (orthGraph x) b) (h : Stuck (orthGraph x) b C) :
    (∀ t ∈ mem (x := x) C, 2 ≤ inside (H x) (mem C) t) ∧
      (mem (x := x) C).card + 1 ≤ e (H x) (mem C) := by
  have hS := noSquare hx
  have T : ∀ {t}, t ∈ C → t ∈ bases (orthGraph x) := fun ht => (Finset.mem_filter.1 (h.sub ht)).1
  -- each interior ray of `t` gives a neighbour
  have key : ∀ t ∈ mem (x := x) C, {v ∈ t.1 | Inner (orthGraph x) b v}.card ≤ inside (H x) (mem C) t := by
    intro t ht
    have h1 : ∀ v ∈ ({v ∈ t.1 | Inner (orthGraph x) b v} : Finset V), ∃ s : Bs x, s.1 ∈ C ∧ s ≠ t ∧ v ∈ s.1 := by
      intro v hv
      obtain ⟨hv, hi⟩ := Finset.mem_filter.1 hv
      obtain ⟨s, hs, hst, hvs⟩ := h.twice t.1 (mem_mem.1 ht) v hv hi
      exact ⟨⟨s, T hs⟩, hs, fun e => hst (congrArg Subtype.val e), hvs⟩
    choose f hf1 hf2 hf3 using h1
    refine Finset.card_le_card_of_injOn (fun v => if hv : v ∈ ({v ∈ t.1 | Inner (orthGraph x) b v} : Finset V)
      then f v hv else t) (fun v hv => ?_) (fun v hv w hw e => ?_)
    · have hv' := Finset.mem_coe.1 hv
      simp only [dite_eq_left hv']
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_mem.2 (hf1 v hv'), (hf2 v hv').symm, v,
        (Finset.mem_filter.1 hv').1, hf3 v hv'⟩)
    · have hv' := Finset.mem_coe.1 hv
      have hw' := Finset.mem_coe.1 hw
      simp only [dite_eq_left hv', dite_eq_left hw'] at e
      by_contra hvw
      exact hf2 v hv' (Subtype.ext (base_eq hS (f v hv').2 t.2 hvw (hf3 v hv') (e ▸ hf3 w hw')
        (Finset.mem_filter.1 hv').1 (Finset.mem_filter.1 hw').1))
  have split : ∀ t ∈ mem (x := x) C, {v ∈ t.1 | Inner (orthGraph x) b v}.card +
      {v ∈ t.1 | ¬Inner (orthGraph x) b v}.card = 3 := fun t _ => by
    rw [Finset.card_filter_add_card_filter_not, (isBase t.2).card_eq]
  have two : ∀ t ∈ mem (x := x) C, 2 ≤ inside (H x) (mem C) t := by
    intro t ht
    have h1 : {v ∈ t.1 | ¬Inner (orthGraph x) b v}.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro v hv w hw
      obtain ⟨hv, hi⟩ := Finset.mem_filter.1 hv
      obtain ⟨hw, hj⟩ := Finset.mem_filter.1 hw
      by_contra hvw
      exact hj ((residual_shape hb hS (h.sub (mem_mem.1 ht)) v hv hi).2 w hw (Ne.symm hvw))
    have := key t ht; have := split t ht; omega
  refine ⟨two, ?_⟩
  by_contra hc
  have h1 := sum_inside (H := H x) (mem C)
  have all2 : ∀ t ∈ mem (x := x) C, inside (H x) (mem C) t = 2 := by
    by_contra hn
    push Not at hn
    obtain ⟨t, ht, hn⟩ := hn
    have : ∑ _t ∈ mem (x := x) C, 2 < ∑ t ∈ mem (x := x) C, inside (H x) (mem C) t :=
      Finset.sum_lt_sum two ⟨t, ht, lt_of_le_of_ne (two t ht) (Ne.symm hn)⟩
    rw [Finset.sum_const, smul_eq_mul, h1] at this; omega
  -- so every member has a ray in a coordinate plane, and we find a finite set without ends
  have side : ∀ t ∈ C, ∀ v ∈ t, Inner (orthGraph x) b v → ∃ w ∈ t, (sideEdges (orthGraph x) b).Adj v w := by
    intro t ht v hv hi
    have ht' : (⟨t, T ht⟩ : Bs x) ∈ mem (x := x) C := mem_mem.2 ht
    have a1 := key _ ht'; have a2 := split _ ht'; rw [all2 _ ht'] at a1
    obtain ⟨g, hg⟩ := Finset.card_pos.1 (show 0 < {v ∈ t | ¬Inner (orthGraph x) b v}.card by
      simp only at a1 a2; omega)
    obtain ⟨hg, hgi⟩ := Finset.mem_filter.1 hg
    have gv : v ≠ g := by rintro rfl; exact hgi hi
    obtain ⟨w, h1, h2, h3⟩ : ∃ w ∈ t, w ≠ v ∧ w ≠ g := by
      by_contra hn; push Not at hn
      have := Finset.card_le_card (show t ⊆ {v, g} from fun w hw => by
        by_cases e : w = v
        · simp [e]
        · simp [hn w hw e])
      rw [(isBase (T ht)).card_eq] at this
      have := Finset.card_le_two (a := v) (b := g); omega
    have cl := (isBase (T ht)).isClique
    exact ⟨w, h1, hi, (residual_shape hb hS (h.sub ht) g hg hgi).2 w h1 h3, cl hv h1 h2.symm, g, hgi,
      cl hv hg gv, cl h1 hg h3⟩
  refine no_core_real hx hb ((C.biUnion id).filter (Inner (orthGraph x) b)) ?_ ?_
  · obtain ⟨t, ht⟩ := h.ne
    have ht' : (⟨t, T ht⟩ : Bs x) ∈ mem (x := x) C := mem_mem.2 ht
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < t.card by rw [(isBase (T ht)).card_eq]; norm_num)
    have mt : ∀ v ∈ t, v ∈ C.biUnion id := fun v hv => Finset.mem_biUnion.2 ⟨t, ht, hv⟩
    have hvi := hne (mt v hv)
    obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (show 1 < t.card by rw [(isBase (T ht)).card_eq]; norm_num) v
    exact hne (mt w hw) ((residual_shape hb hS (h.sub ht) v hv hvi).2 w hw hwv)
  · intro v hv
    obtain ⟨hv, hi⟩ := Finset.mem_filter.1 hv
    obtain ⟨t, ht, hvt⟩ := Finset.mem_biUnion.1 hv
    obtain ⟨s, hs, hst, hvs⟩ := h.twice t ht v hvt hi
    obtain ⟨w, hw, e1⟩ := side t ht v hvt hi
    obtain ⟨w', hw', e2⟩ := side s hs v hvs hi
    refine ⟨w, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨t, ht, hw⟩, e1.2.1⟩, w',
      Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨s, hs, hw'⟩, e2.2.1⟩, ?_, e1, e2⟩
    rintro rfl
    exact hst (base_eq hS (T hs) (T ht) e1.2.2.1.ne hvs hw' hvt hw)

end FrameForest
