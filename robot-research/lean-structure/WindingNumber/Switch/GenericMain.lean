/- Copied from the library SwitchCycles (M175, math-model 051m); only the namespace and the imports are changed. -/
import WindingNumber.Switch.Generic
import WindingNumber.Switch.Exact
import QuadrantSwitches.Main
import Mathlib.GroupTheory.CosetCover

/-! Section 5: the statements for a generic pole. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches
set_option linter.unusedSectionVars false

namespace WindingNumber

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E} {G : SimpleGraph V}

/-- A pole that is perpendicular to none of finitely many nonzero vectors exists. -/
theorem exists_pole (hx : ∀ u, x u ≠ 0) : ∃ p : E, ∀ u, ⟪p, x u⟫_ℝ ≠ 0 := by
  let s : Finset (Submodule ℝ E) := Finset.univ.image fun u => (ℝ ∙ x u)ᗮ
  have ht : ⊤ ∉ s := by
    intro h
    obtain ⟨u, -, hu⟩ := Finset.mem_image.1 h
    have : x u ∈ (ℝ ∙ x u)ᗮ := by rw [hu]; trivial
    exact hx u (inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_right.1 this))
  have := Subspace.biUnion_ne_univ_of_top_notMem ht
  obtain ⟨p, hp⟩ := (Set.ne_univ_iff_exists_notMem _).1 this
  refine ⟨p, fun u h => hp ?_⟩
  refine Set.mem_iUnion₂.2 ⟨(ℝ ∙ x u)ᗮ, Finset.mem_image_of_mem _ (Finset.mem_univ u), ?_⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.2 h

theorem sum_count_length (C : List V) : ∑ u, C.count u = C.length := by
  have := sum_count (fun _ => (1 : ℤ)) (id : V → V) C
  simp only [List.map_id, mul_one] at this
  have h : (C.map fun _ => (1 : ℤ)).sum = C.length := by simp
  rw [h] at this
  exact_mod_cast this

/-- **Section 5, (4) and (5).**  For an uncolourable list `T` of bases and **every** pole perpendicular to no ray there is a
list of simple rings of perpendicular rays such that
* every ray `u` is visited at least as often as it occurs in the list `T`,
* the price of every ring is a whole number `k ≥ 1`, and `4 ∣ m + k` for its length `m`,
* the prices add up to at most `T - 4`,
* the numbers `(m - 3k) / 4` are whole and add up to at least 3. -/
theorem generic_rings (hg : Generic x G T p) (X : Axes p a b) : ∃ L : List (List V),
    (∀ u, times T u ≤ (L.map fun C => C.count u).sum) ∧
    (∀ C ∈ L, IsRing G C ∧ ∃ k : ℤ, ringPrice x p a b C = k ∧ 1 ≤ k ∧ (4 : ℤ) ∣ C.length + k) ∧
    (L.map (ringPrice x p a b)).sum ≤ T.card - 4 ∧
    3 ≤ (L.map fun C => ((C.length : ℝ) - 3 * ringPrice x p a b C) / 4).sum := by
  obtain ⟨L, h1, h2, h3⟩ := rings_cover hg X
  refine ⟨L, h2, fun C hC => ⟨h1 C hC, ?_⟩, by linarith, ?_⟩
  · obtain ⟨k1, k2, k3⟩ := ring_price hg.orth hg.ne_zero X hg.pole (h1 C hC)
    exact ⟨_, k1, k2, k3⟩
  · have e1 : 3 * T.card ≤ (L.map List.length).sum := by
      have h := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => h2 u
      rw [sum_times_univ, Finset.sum_congr rfl fun t ht => (hg.bases t ht).2, Finset.sum_const, smul_eq_mul] at h
      have e : ∀ L : List (List V), ∑ u, (L.map fun C => C.count u).sum = (L.map List.length).sum := by
        intro L; induction L with
        | nil => simp
        | cons C L ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, sum_count_length, ih]
      rw [e] at h; linarith
    have e2 : (L.map fun C => ((C.length : ℝ) - 3 * ringPrice x p a b C) / 4).sum =
        (((L.map List.length).sum : ℕ) - 3 * (L.map (ringPrice x p a b)).sum) / 4 := by
      clear h1 h2 h3 e1
      induction L with
      | nil => simp
      | cons C L ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; ring
    rw [e2]
    have e3 : (3 * T.card : ℝ) ≤ ((L.map List.length).sum : ℕ) := by exact_mod_cast e1
    linarith

/-- **For every generic pole there is a long ring**: length `m ≥ 3k + 4`, price `k ≥ 1`; so at least seven rays. -/
theorem long_ring (hg : Generic x G T p) (X : Axes p a b) :
    ∃ (C : List V) (k : ℕ), IsRing G C ∧ ringPrice x p a b C = k ∧ 1 ≤ k ∧ 3 * k + 4 ≤ C.length := by
  obtain ⟨L, -, h2, -, h4⟩ := generic_rings hg X
  by_contra! hc
  have : (L.map fun C => ((C.length : ℝ) - 3 * ringPrice x p a b C) / 4).sum ≤ (L.map fun _ => (0 : ℝ)).sum := by
    refine List.sum_le_sum fun C hC => ?_
    obtain ⟨hr, k, k1, k2, k3⟩ := h2 C hC
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by linarith : 0 ≤ k)
    have := hc C n hr (by rw [k1]; simp) (by exact_mod_cast k2)
    have : (C.length : ℤ) ≤ 3 * n := by omega
    have : (C.length : ℝ) ≤ 3 * n := by exact_mod_cast this
    rw [k1]; push_cast; linarith
  rw [List.sum_map_zero] at this
  linarith

/-- The same for a Kochen-Specker system: all right angles, all bases, every pole perpendicular to no ray; and such poles exist. -/
theorem ks_generic (h : IsKS x) (hp : ∀ u, ⟪p, x u⟫_ℝ ≠ 0) : Generic x (orthGraph x) (allBases x) p := by
  refine ⟨fun u w h => h.2, allBases_bases x, fun c hc => ?_, hp⟩
  obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, n1, n2, n3⟩ := h.uncolourable c fun v hv w hw n e => hc v hv w hw ⟨n, e⟩
  refine ⟨{u, v, w}, tri_of_adj ⟨uv, o1⟩ ⟨uw, o2⟩ ⟨vw, o3⟩, fun z hz => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> assumption

/-- **The exact dual statement.**  Here the list `T` may have colourings.  If every cover of the ray multiplicities by simple cycles
(with return loops of cost one) costs more than `T - 4`, then the colours of the rays, shifted by `h u + extra u`, give an
explicit colouring: the rays that end at colour `i` are pairwise not joined and meet every base of `T`. -/
theorem generic_witness (orth : ∀ u w, G.Adj u w → ⟪x u, x w⟫_ℝ = 0) (bases : ∀ t ∈ T, G.IsNClique 3 t) (hp : p ≠ 0)
    (pole : ∀ u, ⟪p, x u⟫_ℝ ≠ 0) (X : Axes p a b)
    (big : ∀ L : List (List (Arrow (id : V → V) G.Adj ⊕ V)), IsCover (src from') (tgt to') (times T) L →
      (T.card : ℤ) - 4 < totalCost (price (stepCost (colour x p a b))) L) :
    ∃ (h z : V → ℤ) (i : ZMod 4), IsDual (from' (grp := (id : V → V)) (adj := G.Adj)) to' (stepCost (colour x p a b)) h z ∧
      ∃ c : Set V, c = {u | colour x p a b u - ((h u + extra id (shifted id (colour x p a b) h) T z i u : ℤ) : ZMod 4) = i} ∧
        (∀ u ∈ c, ∀ w ∈ c, ¬G.Adj u w) ∧ ∀ t ∈ T, ∃ u ∈ t, u ∈ c := by
  have e : demand (id : V → V) (colour x p a b) T = times T := funext fun u => demand_id (by norm_num) _ T u
  have pr : ProperOn G.Adj (colour x p a b) := by
    intro u w h e
    have k := edgePrice_eq hp X (pole u) (pole w) (orth u w h)
    have k' := edgePrice_eq hp X (pole w) (pole u) (orth w u h.symm)
    have e : quadrant p a b (x u) = quadrant p a b (x w) := e
    rw [e, sub_self] at k k'
    have := k.2.1; have := k'.2.1
    rw [k.1] at *; rw [k'.1] at *; simp at *; linarith
  have c4 : ∑ t ∈ T, (t.card : ℤ) = 3 * T.card := by
    rw [Finset.sum_congr rfl fun t ht => by rw [(bases t ht).2], Finset.sum_const, nsmul_eq_mul]; push_cast; ring
  obtain ⟨h, z, i, h1, h2, h3⟩ := witness (grp := (id : V → V)) (adj := G.Adj) (k := colour x p a b) (T := T) (fun u w h => h.symm)
    (fun t ht u hu w hw n => (bases t ht).1 hu hw n) pr (fun L hL => by
      rw [e] at hL
      have := big L hL
      rw [c4]; push_cast; linarith)
  exact ⟨h, z, i, h1, _, rfl, fun u hu w hw a => h2 u w a (hu.trans hw.symm), h3⟩

end WindingNumber
