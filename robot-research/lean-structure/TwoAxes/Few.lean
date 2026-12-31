import TwoAxes.Degree

/-! # A bound that does not depend on the degrees of `a` and `b`: `4` times the number of components of `R`

Not in the text.  The degree of the equation counts the rays of `C` on the two paths from an edge to a triangle.  A path can
be chosen that meets at most two rays of `C` between two components of `R`. -/

open scoped InnerProductSpace
open TriangleRules CosineField RealEmbeddings LocalAngles BowTies OneSide OneCut

namespace TwoAxes

variable {V : Type} {x : V → E} {v a b : V}

section graph
variable {W : Type*} {G : SimpleGraph W} {k : W → ℕ} {r : W}

/-- The least weight of a walk to `r`. -/
noncomputable def dist (G : SimpleGraph W) (k : W → ℕ) (r p : W) : ℕ := sInf {n | Chain G k r p n}

theorem dist_le {p : W} {n : ℕ} (h : Chain G k r p n) : dist G k r p ≤ n := Nat.sInf_le h

theorem dist_mem {p : W} {n : ℕ} (h : Chain G k r p n) : Chain G k r p (dist G k r p) := Nat.sInf_mem (s := {n | Chain G k r p n}) ⟨n, h⟩

theorem dist_step {p q : W} {n : ℕ} (h : Chain G k r p n) (e : G.Adj q p) : dist G k r q ≤ dist G k r p + k q :=
  dist_le (.step (dist_mem h) e)

theorem exists_chain {p : W} (h : G.Reachable p r) : ∃ n, Chain G k r p n := by
  classical
  obtain ⟨w, hw⟩ := h.exists_isPath
  obtain ⟨n, hn, -⟩ := chain_of_path (k := k) w hw
  exact ⟨n, hn⟩

/-- Weights 0 and 1, every point of weight 1 has a neighbour of weight 0.  From a point of weight 0 at distance `> 0` there is
another one, nearer by one or two. -/
theorem nearer (k1 : ∀ p, k p ≤ 1) (nb : ∀ p, k p = 1 → ∃ q, G.Adj p q ∧ k q = 0) {p : W} {n : ℕ} (h : Chain G k r p n)
    (hn : n = dist G k r p) (kp : k p = 0) (pos : 0 < n) :
    ∃ q m, Chain G k r q m ∧ k q = 0 ∧ dist G k r q < n ∧ n ≤ dist G k r q + 2 := by
  induction h with
  | root => omega
  | @step p' p n' h' e ih =>
    have d1 := dist_step h' e
    have d2 := dist_le h'
    rcases Nat.eq_zero_or_pos (k p') with g | g
    · obtain ⟨q, m, h1, h2, h3, h4⟩ := ih (by omega) g (by omega)
      exact ⟨q, m, h1, h2, by omega, by omega⟩
    · have g : k p' = 1 := le_antisymm (k1 p') g
      -- `p'` has weight 1
      cases h' with
      | root => omega
      | @step p'' _ n'' h'' e' =>
        have d3 := dist_step h'' e'
        have d4 := dist_le h''
        rcases Nat.eq_zero_or_pos (k p'') with g' | g'
        · exact ⟨p'', _, h'', g', by omega, by omega⟩
        · obtain ⟨q, hq, kq⟩ := nb p'' (le_antisymm (k1 p'') g')
          have hq' : Chain G k r q (n'' + k q) := .step h'' hq.symm
          have d5 := dist_step h'' hq.symm
          have d6 := dist_step hq' hq
          have d7 := k1 p''
          exact ⟨q, _, hq', kq, by omega, by omega⟩

/-- `κ` constant along edges between points of weight 0: a point of weight 0 has distance at most `2 (number of classes - 1)`. -/
theorem dist_classes {κ : Type*} [Finite κ] (cl : W → κ) (k1 : ∀ p, k p ≤ 1) (nb : ∀ p, k p = 1 → ∃ q, G.Adj p q ∧ k q = 0)
    (hcl : ∀ p q n, Chain G k r p n → k p = 0 → k q = 0 → cl p = cl q → dist G k r p = dist G k r q) {p : W} {n : ℕ}
    (h : Chain G k r p n) (kp : k p = 0) : dist G k r p + 2 ≤ 2 * Nat.card κ := by
  classical
  have := Fintype.ofFinite κ
  -- the classes of the points of weight 0 at distance at most `N`
  let A : ℕ → Finset κ := fun N => Finset.univ.filter fun c => ∃ q m, Chain G k r q m ∧ k q = 0 ∧ cl q = c ∧ dist G k r q ≤ N
  have key : ∀ N p n, Chain G k r p n → k p = 0 → dist G k r p = N → N + 2 ≤ 2 * (A N).card := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro p n h kp e
      have inA : cl p ∈ A N := by simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨p, n, h, kp, rfl, e.le⟩
      rcases Nat.eq_zero_or_pos N with g | g
      · have := Finset.card_pos.2 ⟨_, inA⟩; omega
      · obtain ⟨q, m', h1, h2, h3, h4⟩ := nearer k1 nb (dist_mem h) rfl kp (by omega)
        rw [e] at h3 h4
        have ihq := ih _ h3 q m' h1 h2 rfl
        have ss : A (dist G k r q) ⊂ A N := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨fun c hc => ?_, fun eq => ?_⟩
          · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
            obtain ⟨s, l, i1, i2, i3, i4⟩ := hc
            exact ⟨s, l, i1, i2, i3, by omega⟩
          · rw [← eq] at inA
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at inA
            obtain ⟨s, l, i1, i2, i3, i4⟩ := inA
            have := hcl s p l i1 i2 kp i3
            omega
        have := Finset.card_lt_card ss
        omega
  refine (key _ p n h kp rfl).trans ?_
  have := Finset.card_le_univ (A (dist G k r p))
  rw [Nat.card_eq_fintype_card]; omega

end graph

/-- **`[P_v : K] ≤ 4ρ`**, `ρ` the number of components of `R`.  Not in the text. -/
theorem plane_over_inner_components [Fintype V] (hx : RayCritical x) (nc : NoCollision x) (hb : Base x v a b) :
    (innerField x v a b).relfinrank (planeField x v) ≤ 4 * Nat.card (insideGraph x v a b).ConnectedComponent := by
  classical
  have hr := hx.ks.isRays
  have h3 := three_of_critical hx
  obtain ⟨h, c, d, m, D, C⟩ := exists_chart hx.ks hb
  obtain ⟨r, u, w, R⟩ := exists_roots hr hb (component_triangle hx)
  set G := outside x v
  set k := wt x v a b
  set ρ := Nat.card (insideGraph x v a b).ConnectedComponent
  have : Finite (insideGraph x v a b).ConnectedComponent := Quot.finite _
  have k0 : ∀ p : active x v, k p = 0 ↔ p.1 ∈ inside x v a b := fun p => by
    simp only [k, wt]; split_ifs with g
    · simp only [false_iff]; exact g.2
    · simp only [true_iff]; exact (active_cases p.2).resolve_right g
  have k1 : ∀ p, k p ≤ 1 := fun p => by simp only [k, wt]; split_ifs <;> omega
  have nb : ∀ p, k p = 1 → ∃ q, G.Adj p q ∧ k q = 0 := fun p hp => by
    have : p.1 ∈ boundary x v a b := (active_cases p.2).resolve_left fun g => by have := (k0 p).2 g; omega
    obtain ⟨y, hy, o⟩ := boundary_neighbour hr hb h3 this
    exact ⟨⟨y, inside_active hb.va hy⟩, (outside_adj hr).2 o, (k0 _).2 hy⟩
  -- the class of an interior ray is its component
  obtain ⟨p₀, hp₀, -⟩ := exists_boundary hr hb h3
  obtain ⟨y₀, hy₀, -⟩ := boundary_neighbour hr hb h3 hp₀
  let cl : active x v → (insideGraph x v a b).ConnectedComponent := fun p =>
    (insideGraph x v a b).connectedComponentMk (if g : p.1 ∈ inside x v a b then ⟨p, g⟩ else ⟨y₀, hy₀⟩)
  have near : ∀ (s : active x v) (p q : inside x v a b), (insideGraph x v a b).Reachable p q → ∀ n,
      Chain G k s ⟨p, inside_active hb.va p.2⟩ n → (∃ n', Chain G k s ⟨q, inside_active hb.va q.2⟩ n') ∧
        dist G k s ⟨q, inside_active hb.va q.2⟩ ≤ dist G k s ⟨p, inside_active hb.va p.2⟩ := by
    intro s p q hpq n hn
    have rch := (SimpleGraph.reachable_iff_reflTransGen _ _).1 hpq
    induction rch with
    | refl => exact ⟨⟨n, hn⟩, le_rfl⟩
    | @tail q q' r' e ih =>
      obtain ⟨⟨n', hn'⟩, le⟩ := ih ((SimpleGraph.reachable_iff_reflTransGen _ _).2 r')
      have e' : G.Adj ⟨q', inside_active hb.va q'.2⟩ ⟨q, inside_active hb.va q.2⟩ := (outside_adj hr).2 (orth_symm e.2)
      have d1 := dist_step hn' e'
      have z := (k0 ⟨q', inside_active hb.va q'.2⟩).2 q'.2
      exact ⟨⟨_, .step hn' e'⟩, by omega⟩
  have hcl : ∀ s p q n, Chain G k s p n → k p = 0 → k q = 0 → cl p = cl q → dist G k s p = dist G k s q := by
    intro s p q n hn kp kq e
    have ip := (k0 p).1 kp
    have iq := (k0 q).1 kq
    simp only [cl, ip, iq, dite_true] at e
    have rch := SimpleGraph.ConnectedComponent.exact e
    obtain ⟨⟨n', hn'⟩, le⟩ := near s ⟨p, ip⟩ ⟨q, iq⟩ rch n hn
    exact le_antisymm (near s ⟨q, iq⟩ ⟨p, ip⟩ rch.symm n' hn').2 le
  have zero := fun s p n (hn : Chain G k s p n) (kp : k p = 0) => dist_classes cl k1 nb (hcl s) hn kp
  have bound : ∀ p, ∃ n ≤ k p + (2 * ρ - 2), Chain G k (r p) p n := fun p => by
    obtain ⟨n, hn⟩ := exists_chain (k := k) (R.reach p)
    refine ⟨_, ?_, dist_mem hn⟩
    rcases Nat.eq_zero_or_pos (k p) with g | g
    · have := zero _ _ _ hn g; omega
    · obtain ⟨q, e, kq⟩ := nb p (le_antisymm (k1 p) g)
      have hq : Chain G k (r p) q (n + k q) := .step hn e.symm
      have := zero _ _ _ hq kq
      have := dist_step hq e
      omega
  have ρ1 : 0 < ρ := Nat.card_pos_iff.2 ⟨⟨(insideGraph x v a b).connectedComponentMk ⟨y₀, hy₀⟩⟩, inferInstance⟩
  exact (degree_of_chains C hr hb h3 nc R bound (B := 4 * ρ) fun p q _ => by
    have := k1 p; have := k1 q
    have k3 := k1 (r p)
    show k p + (2 * ρ - 2) + (k q + (2 * ρ - 2)) + 2 * k (r p) ≤ 4 * ρ
    omega).2

/-- **`R` connected, with or without an odd cycle: `[F : K] ≤ 4`** at minimum size.  Not in the text. -/
theorem degree_four [Fintype V] (hx : RayCritical x) (nc : NoCollision x) (hb : Base x v a b)
    (hc : (insideGraph x v a b).Preconnected) :
    0 < (innerField x v a b).relfinrank (cosField x) ∧ (innerField x v a b).relfinrank (cosField x) ≤ 4 := by
  have hr := hx.ks.isRays
  rw [← plane_eq (above_of_critical hx v) (outside_connected hr hb (three_of_critical hx) hc)]
  refine ⟨(plane_over_inner hx nc hb).1, (plane_over_inner_components hx nc hb).trans ?_⟩
  have := hc.subsingleton_connectedComponent
  have : Nat.card (insideGraph x v a b).ConnectedComponent ≤ 1 := Finite.card_le_one_iff_subsingleton.2 this
  omega

end TwoAxes
