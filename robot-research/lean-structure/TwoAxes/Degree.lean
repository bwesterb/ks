import TwoAxes.Motion

/-! # The degree of `P_v` over `K` at minimum size (049g, section 3) -/

open scoped InnerProductSpace
open TriangleRules CosineField RealEmbeddings LocalAngles BowTies OneSide OneCut Polynomial

namespace TwoAxes

variable {V : Type} {x : V → E} {v a b : V} {h c d m : V → ℝ} {D : ℝ}

/-- 1 on `C`, 0 on `R`: the degree in `T` of the planar vector. -/
noncomputable def wt (x : V → E) (v a b : V) (p : active x v) : ℕ :=
  open Classical in if p.1 ∈ boundary x v a b then 1 else 0

/-- The planar vectors as polynomials in `T` over `K`. -/
noncomputable def vecP (C : Chart x v a b h c d m D) (w : V) : (innerField x v a b)[X] × (innerField x v a b)[X] :=
  open Classical in if Orth x b w then (1, X) else if Orth x a w then (-(Polynomial.C ⟨D, C.mem⟩ * X), 1) else
    if hw : w ∈ inside x v a b then (Polynomial.C ⟨m w * c w, C.mc w hw⟩, Polynomial.C ⟨m w * d w, C.md w hw⟩) else (0, 0)

/-- Minus the planar product, a polynomial in `T`. -/
noncomputable def prodP (C : Chart x v a b h c d m D) (p q : active x v) : (innerField x v a b)[X] :=
  -((vecP C p).1 * (vecP C q).1 + Polynomial.C ⟨D, C.mem⟩ * ((vecP C p).2 * (vecP C q).2))

theorem vecP_eval (C : Chart x v a b h c d m D) {w : V} (hw : w ∈ active x v) (T : ℝ) :
    aeval T (vecP C w).1 = (turned x a b c d m D 1 T w).1 ∧ aeval T (vecP C w).2 = (turned x a b c d m D 1 T w).2 := by
  unfold vecP turned
  split_ifs with h1 h2 h3
  · simp
  · simp only [map_neg, map_mul, aeval_C, aeval_X, map_one, and_true]; rfl
  · simp only [aeval_C]; exact ⟨rfl, rfl⟩
  · exact absurd ⟨hw.2, h2, h1⟩ h3

theorem prodP_eval (C : Chart x v a b h c d m D) (p q : active x v) (T : ℝ) :
    aeval T (prodP C p q) = -dotT x a b c d m D 1 T p q := by
  obtain ⟨p1, p2⟩ := vecP_eval C p.2 T
  obtain ⟨q1, q2⟩ := vecP_eval C q.2 T
  unfold prodP dotT
  rw [map_neg, map_add, map_mul, map_mul, map_mul, aeval_C, p1, p2, q1, q2]; rfl

theorem vecP_degree (C : Chart x v a b h c d m D) (p : active x v) :
    (vecP C p).1.natDegree ≤ wt x v a b p ∧ (vecP C p).2.natDegree ≤ wt x v a b p := by
  unfold vecP wt
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · exact ⟨by simp, natDegree_X_le⟩
  · exact absurd (mem_boundary.2 ⟨p.2, Or.inr h1⟩) h2
  · exact ⟨by rw [natDegree_neg]; exact (natDegree_C_mul_le _ _).trans natDegree_X_le, by simp⟩
  · exact absurd (mem_boundary.2 ⟨p.2, Or.inl h3⟩) h4
  · exact absurd h5 h6.2
  · simp
  · simp
  · simp

theorem prodP_degree (C : Chart x v a b h c d m D) (p q : active x v) :
    (prodP C p q).natDegree ≤ wt x v a b p + wt x v a b q := by
  obtain ⟨p1, p2⟩ := vecP_degree C p
  obtain ⟨q1, q2⟩ := vecP_degree C q
  unfold prodP
  rw [natDegree_neg]
  exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le_of_le p1 q1)
    ((natDegree_C_mul_le _ _).trans (natDegree_mul_le_of_le p2 q2)))

/-! ### A triangle in every component, at most its first ray in `C` -/

/-- **At most one ray of an active triangle is in `C`.** -/
theorem one_boundary (hr : IsRays x) (hb : Base x v a b) {p q r : V} (hp : p ∈ boundary x v a b) (hq : q ∈ boundary x v a b)
    (hr' : r ∈ active x v) (pq : Orth x p q) (pr : Orth x p r) (qr : Orth x q r) : False := by
  have ap := hp.1; have aq := hq.1
  rcases (mem_boundary.1 hp).2 with i | i <;> rcases (mem_boundary.1 hq).2 with j | j
  · exact hr'.2 (third_unique hr pq (orth_symm pr) (orth_symm qr) i j ▸ hb.va)
  · exact (hb.apart hr.ne_zero i j pq).elim ap.2 aq.2
  · exact (hb.symm.apart hr.ne_zero i j pq).elim ap.2 aq.2
  · exact hr'.2 (third_unique hr pq (orth_symm pr) (orth_symm qr) i j ▸ hb.vb)

/-- A triangle at each active ray `p`, the same one for the whole component. -/
structure Roots (x : V → E) (v a b : V) (r u w : active x v → active x v) : Prop where
  tri : ∀ p, (outside x v).Adj (r p) (u p) ∧ (outside x v).Adj (r p) (w p) ∧ (outside x v).Adj (u p) (w p)
  hu : ∀ p, (u p).1 ∈ inside x v a b
  hw : ∀ p, (w p).1 ∈ inside x v a b
  same : ∀ p q, (outside x v).Adj p q → r p = r q ∧ u p = u q ∧ w p = w q
  reach : ∀ p, (outside x v).Reachable p (r p)

theorem exists_roots (hr : IsRays x) (hb : Base x v a b) (ht : ∀ K : (outside x v).ConnectedComponent, HasTriangle x (part K)) :
    ∃ r u w, Roots x v a b r u w := by
  have ex : ∀ K : (outside x v).ConnectedComponent, ∃ r u w : active x v, Orth x r u ∧ Orth x r w ∧ Orth x u w ∧
      u.1 ∈ inside x v a b ∧ w.1 ∈ inside x v a b ∧ (outside x v).connectedComponentMk r = K := fun K => by
    obtain ⟨p, hp, q, hq, s, hs, pq, qs, ps⟩ := ht K
    obtain ⟨p1, p2⟩ := mem_part.1 hp; obtain ⟨q1, q2⟩ := mem_part.1 hq; obtain ⟨s1, s2⟩ := mem_part.1 hs
    rcases active_cases (a := a) (b := b) q1 with i | i
    · rcases active_cases (a := a) (b := b) s1 with j | j
      · exact ⟨⟨p, p1⟩, ⟨q, q1⟩, ⟨s, s1⟩, pq, ps, qs, i, j, p2⟩
      · have k := (active_cases (a := a) (b := b) p1).resolve_right fun k => one_boundary hr hb k j q1 ps pq (orth_symm qs)
        exact ⟨⟨s, s1⟩, ⟨p, p1⟩, ⟨q, q1⟩, orth_symm ps, orth_symm qs, pq, k, i, s2⟩
    · have k := (active_cases (a := a) (b := b) p1).resolve_right fun k => one_boundary hr hb k i s1 pq ps qs
      have j := (active_cases (a := a) (b := b) s1).resolve_right fun j => one_boundary hr hb i j p1 qs (orth_symm pq) (orth_symm ps)
      exact ⟨⟨q, q1⟩, ⟨p, p1⟩, ⟨s, s1⟩, orth_symm pq, qs, ps, k, j, q2⟩
  choose r u w h1 h2 h3 h4 h5 h6 using ex
  let κ : active x v → (outside x v).ConnectedComponent := (outside x v).connectedComponentMk
  refine ⟨fun p => r (κ p), fun p => u (κ p), fun p => w (κ p), fun p => ⟨(outside_adj hr).2 (h1 _), (outside_adj hr).2 (h2 _),
    (outside_adj hr).2 (h3 _)⟩, fun p => h4 _, fun p => h5 _, fun p q e => ?_, fun p => ?_⟩
  · have : κ p = κ q := SimpleGraph.ConnectedComponent.sound e.reachable
    simp only [this, and_self]
  · exact SimpleGraph.ConnectedComponent.exact (h6 (κ p)).symm

/-- **The degree bound for any choice of paths**: `β p` bounds the number of rays of `C` on a path from `p` to the triangle. -/
theorem degree_of_chains [Finite V] (C : Chart x v a b h c d m D) (hr : IsRays x) (hb : Base x v a b) (h3 : ThreeNeighbours x)
    (nc : NoCollision x) {r u w : active x v → active x v} (R : Roots x v a b r u w) {β : active x v → ℕ}
    (hβ : ∀ p, ∃ n ≤ β p, Chain (outside x v) (wt x v a b) (r p) p n) {B : ℕ}
    (hB : ∀ p q, (outside x v).Adj p q → β p + β q + 2 * wt x v a b (r p) ≤ B) :
    0 < (innerField x v a b).relfinrank (planeField x v) ∧ (innerField x v a b).relfinrank (planeField x v) ≤ B := by
  by_cases no : ∀ f : (innerField x v a b)[X], f.natDegree ≤ B → aeval (d a / c a) f = 0 → f = 0
  swap
  · push Not at no
    obtain ⟨f, fB, hf, f0⟩ := no
    exact degree_le (innerField_le hb.va) (fun L KL TL => C.planeField_le hr hb h3 KL TL) f0 fB hf
  exfalso
  have wt0 : ∀ p : active x v, p.1 ∈ inside x v a b → wt x v a b p = 0 := fun p hp => by
    unfold wt; rw [ite_eq_right fun g => g.2 hp]
  refine collision C hr hb ?_ (fun T nz neg => ?_) nc
  · obtain ⟨p, hp, -⟩ := exists_boundary hr hb h3
    obtain ⟨q, hq, o⟩ := boundary_neighbour hr hb h3 hp
    exact ⟨p, hp, q, hq, o⟩
  · obtain ⟨η, hη⟩ := heights_everywhere (G := outside x v) (k := wt x v a b) (g := prodP C) (fun p q _ => prodP_degree C p q)
      (T₀ := d a / c a) (H := fun p => scale x a b c d m p * h p) (fun p => C.height_ne hr hb p.2)
      (fun p q e => by rw [prodP_eval]; exact C.heights_mul hr hb p.2.1 q.2.1 ((outside_adj hr).1 e))
      R.tri (fun p => wt0 _ (R.hu p)) (fun p => wt0 _ (R.hw p)) R.same hβ hB no T
      (fun p q e => by rw [prodP_eval]; exact neg_ne_zero.2 (nz p p.2 q q.2 ((outside_adj hr).1 e)))
      (fun p q s e1 e2 e3 => by
        rw [prodP_eval, prodP_eval, prodP_eval]
        have := neg p p.2 q q.2 s s.2 ((outside_adj hr).1 e1) ((outside_adj hr).1 e2) ((outside_adj hr).1 e3)
        linarith)
    classical
    refine ⟨fun w => if hw : w ∈ active x v then η ⟨w, hw⟩ else 0, fun p hp q hq o => ?_⟩
    simp only [hp, hq, dite_true]
    rw [hη ⟨p, hp⟩ ⟨q, hq⟩ ((outside_adj hr).2 o), prodP_eval]

theorem sum_wt [Fintype V] [Fintype (active x v)] : ∑ p : active x v, wt x v a b p = (boundary x v a b).ncard := by
  classical
  unfold wt
  rw [Finset.sum_boole, Nat.cast_id, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext w
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
    exists_eq_right]
  exact ⟨fun ⟨_, k⟩ => k, fun k => ⟨k.1, k⟩⟩

/-- **(1)**: `[P_v : K] ≤ 2s`, `s = d(a) + d(b) - 4`. -/
theorem plane_over_inner [Fintype V] (hx : RayCritical x) (nc : NoCollision x) (hb : Base x v a b) :
    0 < (innerField x v a b).relfinrank (planeField x v) ∧
      (innerField x v a b).relfinrank (planeField x v) ≤ 2 * sides x a b := by
  classical
  have hr := hx.ks.isRays
  obtain ⟨h, c, d, m, D, C⟩ := exists_chart hx.ks hb
  obtain ⟨r, u, w, R⟩ := exists_roots hr hb (component_triangle hx)
  have : Fintype (active x v) := Fintype.ofFinite _
  have k := fun p => Finset.single_le_sum (f := wt x v a b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  refine degree_of_chains C hr hb (three_of_critical hx) nc R
    (β := fun p => ∑ q, wt x v a b q - wt x v a b (r p)) (fun p => ?_) (fun p q e => ?_)
  · obtain ⟨p', hp'⟩ := (R.reach p).exists_isPath
    obtain ⟨n, hn, le⟩ := chain_of_path (k := wt x v a b) p' hp'
    have := le Finset.univ fun q _ => Finset.mem_univ q
    exact ⟨n, by omega, hn⟩
  · have e1 := (R.same p q e).1
    have := k (r p)
    rw [← ncard_boundary hr hb, ← sum_wt, ← e1]; omega

end TwoAxes
