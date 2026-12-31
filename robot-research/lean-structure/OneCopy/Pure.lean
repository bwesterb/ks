import OneCopy.Reach
import OneCopy.Generated

/-! # Components with a base outside `Q`; the search reaches every component (049zzf, section 3) -/

open TriangleRules BowTies BalancedCuts
open scoped Classical

namespace OneCopy

variable {F M Q P : Finset Ray} {k B : ℕ} {a b : Ray → Ray} {s : State}

theorem Inside.cost_full (D : Division F M P a b k) (h : Inside M P a b s) (e : s.rays = M) : s.cost ≤ k := by
  have hu : s.used ⊆ P := fun p hp => ((h.used p).1 hp).1
  have eu : s.used = P := Finset.Subset.antisymm hu fun p hp => (h.used p).2 ⟨hp, by rw [e]; exact (D.base p hp).2.1⟩
  have := h.card
  have := D.card
  rw [e, eu] at *
  omega

/-- **At most one edge between two units.** -/
theorem edge_unique (D : Division F M P a b k) (hF : F ⊆ Q) (hd : Disjoint Q M) {x x' y y' : Ray} (hx : x ∈ M) (hy : y ∈ M) (h1 : Same P a b x x') (h2 : Same P a b y y') (hn : ¬Same P a b x y) (o : Orth rep x y)
    (o' : Orth rep x' y') : x = x' ∧ y = y' := by
  have out : ∀ {m}, m ∈ M → m ∉ Q := fun hm => Finset.disjoint_right.1 hd hm
  rcases h1 with rfl | ⟨p, h1⟩ <;> rcases h2 with rfl | ⟨q, h2⟩
  · exact ⟨rfl, rfl⟩
  · obtain ⟨B, -, -, qF⟩ := D.pr h2
    exact absurd (hF qF) (normal_eq (perp_ne B.2.2) o o' B.1 B.2.1 ▸ out hx)
  · obtain ⟨B, -, -, pF⟩ := D.pr h1
    exact absurd (hF pF) (normal_eq (perp_ne B.2.2) (orth_symm o) (orth_symm o') B.1 B.2.1 ▸ out hy)
  · exact (no_ring (fun e : x = y' => hn (Or.inr ⟨q, e ▸ h2.swap⟩)) (fun e : y = x' => hn (Or.inr ⟨p, e ▸ h1⟩)) o (D.pr h2).1.2.2 (orth_symm o') (orth_symm (D.pr h1).1.2.2)).elim

/-- The setting: a component with a base `x, y, z` outside `Q`, at most four units. -/
structure PureBase (Q F M P : Finset Ray) (a b : Ray → Ray) (k : ℕ) (x y z : Ray) : Prop where
  div : Division F M P a b k
  sub : F ⊆ Q
  closed : Closed Q
  disj : Disjoint Q M
  four : k ≤ 4
  covered : ∀ v ∈ M, Covered rep (Q ∪ M) v
  degree : ∀ v ∈ M, ¬LowDegree rep (Q ∪ M) v
  connected : Connected M
  generated : Generated Q M
  base : Base rep x y z
  mx : x ∈ M
  my : y ∈ M
  mz : z ∈ M

namespace PureBase

variable {x y z : Ray} (H : PureBase Q F M P a b k x y z)

/-- `v` is in one of the three units. -/
def Near (P : Finset Ray) (a b : Ray → Ray) (x y z v : Ray) : Prop := Same P a b x v ∨ Same P a b y v ∨ Same P a b z v

include H

theorem swap : PureBase Q F M P a b k x z y := { H with base := H.base.swap, my := H.mz, mz := H.my }
theorem rot : PureBase Q F M P a b k y x z := { H with base := H.base.rot, mx := H.my, my := H.mx }

theorem out {m : Ray} (hm : m ∈ M) : m ∉ Q := Finset.disjoint_right.1 H.disj hm

theorem ns : ¬Same P a b x y := by
  rintro (e | ⟨p, h⟩)
  · exact perp_ne H.base.1 e
  · obtain ⟨B, -, -, pF⟩ := H.div.pr h
    exact H.out H.mz (normal_eq (perp_ne H.base.1) (orth_symm H.base.2.1) (orth_symm H.base.2.2) B.1 B.2.1 ▸ H.sub pF)

theorem ns' : ¬Same P a b x z := H.swap.ns
theorem ns'' : ¬Same P a b y z := H.rot.swap.ns

/-- **There is at most one further unit.** -/
theorem one_outside {d e : Ray} (hd : d ∈ M) (he : e ∈ M) (nd : ¬Near P a b x y z d) (ne : ¬Near P a b x y z e) : Same P a b d e := by
  by_contra n
  simp only [Near, not_or] at nd ne
  obtain ⟨n1, n2, n3⟩ := id nd
  obtain ⟨n4, n5, n6⟩ := id ne
  have refl : ∀ v, Same P a b v v := fun v => Or.inl rfl
  have h1 := H.ns
  have h2 := H.ns'
  have h3 := H.ns''
  have sy : ∀ {u v}, ¬Same P a b u v → ¬Same P a b v u := fun h k => h k.symm
  have := H.div.count (T := {x, y, z, d, e}) (by intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl; exacts [H.mx, H.my, H.mz, hd, he]) (by
    intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd huv (by assumption) | exact absurd huv (sy (by assumption)) | exact absurd huv n)
  have ne' : ∀ {u v}, ¬Same P a b u v → u ≠ v := fun h k => h (Or.inl k)
  rw [Finset.card_insert_of_notMem (by simp [ne' h1, ne' h2, ne' nd.1, ne' ne.1]), Finset.card_insert_of_notMem (by simp [ne' h3, ne' nd.2.1, ne' ne.2.1]), Finset.card_insert_of_notMem (by simp [ne' nd.2.2, ne' ne.2.2]),
    Finset.card_pair (ne' n)] at this
  have := H.four
  omega

/-- With a further unit there are four. -/
theorem four_le {d : Ray} (hd : d ∈ M) (nd : ¬Near P a b x y z d) : 4 ≤ k := by
  simp only [Near, not_or] at nd
  obtain ⟨n1, n2, n3⟩ := id nd
  have h1 := H.ns
  have h2 := H.ns'
  have h3 := H.ns''
  have sy : ∀ {u v}, ¬Same P a b u v → ¬Same P a b v u := fun h k => h k.symm
  have := H.div.count (T := {x, y, z, d}) (by intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl | rfl | rfl; exacts [H.mx, H.my, H.mz, hd]) (by
    intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd huv (by assumption) | exact absurd huv (sy (by assumption)))
  have ne' : ∀ {u v}, ¬Same P a b u v → u ≠ v := fun h k => h (Or.inl k)
  rwa [Finset.card_insert_of_notMem (by simp [ne' h1, ne' h2, ne' nd.1]), Finset.card_insert_of_notMem (by simp [ne' h3, ne' nd.2.1]), Finset.card_pair (ne' nd.2.2)] at this

/-- **At most one of the rays has no neighbour in `Q`**: of `y` and `z` one has. -/
theorem supported : (∃ q ∈ Q, Orth rep q y) ∨ ∃ q ∈ Q, Orth rep q z := by
  by_contra n
  push Not at n
  obtain ⟨n1, n2⟩ := n
  have inM : ∀ {v w}, (∀ q ∈ Q, ¬Orth rep q v) → w ∈ Q ∪ M → Orth rep v w → w ∈ M := fun h hw o => (Finset.mem_union.1 hw).resolve_left fun k => h _ k (orth_symm o)
  -- a third neighbour of `y`, and of `z`, is in the fourth unit
  have key : ∀ {x y z}, PureBase Q F M P a b k x y z → (∀ q ∈ Q, ¬Orth rep q y) → ∃ w ∈ M, Orth rep y w ∧ w ≠ x ∧ ¬Near P a b x y z w := by
    intro x y z H n1
    obtain ⟨w, hw, o, w1, w2⟩ := third (H.degree y H.my) x z
    have wM := inM n1 hw o
    have pr : ∀ {p u v}, Pr P a b p u v → Orth rep y u → Orth rep y v → False := fun h o1 o2 => by
      obtain ⟨B, -, -, pF⟩ := H.div.pr h
      exact H.out H.my (normal_eq (perp_ne B.2.2) o1 o2 B.1 B.2.1 ▸ H.sub pF)
    refine ⟨w, wM, o, w1, ?_⟩
    rintro ((e | ⟨p, h⟩) | (e | ⟨p, h⟩) | (e | ⟨p, h⟩))
    · exact w1 e.symm
    · exact pr h (orth_symm H.base.1) o
    · exact perp_ne o e
    · exact n1 p (H.sub (H.div.pr h).2.2.2) (H.div.pr h).1.1
    · exact w2 e.symm
    · exact pr h H.base.2.2 o
  obtain ⟨w, wM, o, w1, nw⟩ := key H n1
  obtain ⟨w', wM', o', w1', nw'⟩ := key H.swap n2
  have nw'' : ¬Near P a b x y z w' := fun h => nw' (by rcases h with h | h | h; exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h)])
  rcases H.one_outside wM wM' nw nw'' with e | ⟨p, h⟩
  · exact w1 (normal_eq (perp_ne H.base.2.2) (orth_symm o) (orth_symm (e ▸ o')) H.base.1 H.base.2.1)
  · exact no_ring (fun e : y = w' => nw'' (Or.inr (Or.inl (Or.inl e)))) (fun e : w = z => nw (Or.inr (Or.inr (Or.inl e.symm)))) o (H.div.pr h).1.2.2 (orth_symm o') (orth_symm H.base.2.2)

/-- **A single ray that is the fourth unit has a mixed edge** to one of the three units. -/
theorem fourth_mixed {d : Ray} (hd : d ∈ M) (nd : ¬Near P a b x y z d) (hs : ∀ p v, ¬Pr P a b p d v) : ∃ w ∈ M, Near P a b x y z w ∧ Orth rep d w ∧ Mixed Q d w := by
  have near : ∀ {w}, w ∈ M → Orth rep d w → Near P a b x y z w := fun hw o => by
    by_contra n
    rcases H.one_outside hd hw nd n with e | ⟨p, h⟩
    exacts [perp_ne o e, hs p _ h]
  obtain ⟨u, hu, v, hv, B, nu⟩ := partner H.closed (H.out hd) (H.covered d hd)
  have uM := (Finset.mem_union.1 hu).resolve_left nu
  rcases Finset.mem_union.1 hv with vQ | vM
  · exact ⟨u, uM, near uM B.1, B.1, v, vQ, orth_symm B.2.1, orth_symm B.2.2⟩
  exfalso
  -- a second base outside `Q`: it has an edge between two of the three units
  have key : ∀ {x y z}, PureBase Q F M P a b k x y z → ¬Near P a b x y z d → Same P a b x u → Same P a b y v → False := fun H nd h1 h2 => by
    obtain ⟨rfl, rfl⟩ := edge_unique H.div H.sub H.disj H.mx H.my h1 h2 H.ns H.base.1 B.2.2
    exact nd (Or.inr (Or.inr (Or.inl (normal_eq (perp_ne H.base.1) (orth_symm H.base.2.1) (orth_symm H.base.2.2) B.1 B.2.1))))
  have uv : ∀ {r}, Same P a b r u → Same P a b r v → False := fun h1 h2 => by
    rcases H.div.same_trans h1.symm h2 with e | ⟨p, h⟩
    · exact perp_ne B.2.2 e
    · obtain ⟨B', -, -, pF⟩ := H.div.pr h
      exact H.out hd (normal_eq (perp_ne B.2.2) B.1 B.2.1 B'.1 B'.2.1 ▸ H.sub pF)
  simp only [Near, not_or] at nd
  obtain ⟨m1, m2, m3⟩ := nd
  have nn : ∀ {x y z}, ¬Same P a b x d → ¬Same P a b y d → ¬Same P a b z d → ¬Near P a b x y z d := fun h1 h2 h3 h => by rcases h with h | h | h; exacts [h1 h, h2 h, h3 h]
  rcases near uM B.1 with h1 | h1 | h1 <;> rcases near vM B.2.1 with h2 | h2 | h2
  · exact uv h1 h2
  · exact key H (nn m1 m2 m3) h1 h2
  · exact key H.swap (nn m1 m3 m2) h1 h2
  · exact key H.rot (nn m2 m1 m3) h1 h2
  · exact uv h1 h2
  · exact key H.rot.swap (nn m2 m3 m1) h1 h2
  · exact key H.swap.rot (nn m3 m1 m2) h1 h2
  · exact key H.rot.swap.rot (nn m3 m2 m1) h1 h2
  · exact uv h1 h2

/-- **The construction of the triangle** from `x`, and of the fourth unit. -/
theorem triangle (hB : k ≤ B) (hb : Begin Q F B s x) (hI : Inside M P a b s) (hx : x ∈ s.rays) (hy : y ∉ s.rays) (hz : z ∉ s.rays) (hc : 1 ≤ s.cost) : ∃ t, Visited Q F B t ∧ t.rays = M ∧ t.cost ≤ k := by
  have go : ∀ {y z}, PureBase Q F M P a b k x y z → y ∉ s.rays → z ∉ s.rays → (∃ q ∈ Q, Orth rep q y) → ∃ t, Visited Q F B t ∧ t.rays = M ∧ t.cost ≤ k := by
    intro y z H hy hz hs
    obtain ⟨o, t, A, ht, mt, ct, -⟩ := hI.follow H.div H.sub H.disj hx H.my hy H.base.1 (l := True) (Or.inr (Or.inr ⟨trivial, hs⟩))
    have zt : z ∉ t.rays := fun h => ((mt z).1 h).elim hz H.ns''
    obtain ⟨o', u, hu, Iu, mu, cu, -⟩ := ht.add H.div H.mz zt
    have T : Triangle Q F B u := ⟨s, x, y, z, o, o', t, hb, A, fun ⟨q, hq, o1, o2⟩ => H.out H.mz (normal_eq (perp_ne H.base.1) (orth_symm H.base.2.1) (orth_symm H.base.2.2) o1 o2 ▸ hq), orth_symm H.base.2.1, orth_symm H.base.2.2, hu⟩
    by_cases e : u.rays = M
    · exact ⟨u, .pure u T, e, Iu.cost_full H.div e⟩
    have xu : x ∈ u.rays := (mu x).2 (Or.inl ((mt x).2 (Or.inl hx)))
    have near : ∀ {v}, Near P a b x y z v → v ∈ u.rays := fun h => by
      rcases h with h | h | h
      exacts [Iu.whole x xu _ h, Iu.whole y ((mu y).2 (Or.inl ((mt y).2 (Or.inr (Or.inl rfl))))) _ h, Iu.whole z ((mu z).2 (Or.inr (Or.inl rfl))) _ h]
    obtain ⟨i, hi, d, hd, nd, oi⟩ := H.connected u.rays Iu.sub ⟨x, xu⟩ e
    have lt := Iu.cost_lt H.div hd nd
    have k4 := H.four
    have fin : ∀ {i}, i ∈ u.rays → Orth rep i d → (Mixed Q i d ∨ (∃ p v, Pr P a b p d v) ∨ False ∧ ∃ q ∈ Q, Orth rep q d) → ∃ t, Visited Q F B t ∧ t.rays = M ∧ t.cost ≤ k := fun {i} hi oi h => by
      obtain ⟨e', w, A', Iw, mw, cw, -⟩ := Iu.follow H.div H.sub H.disj hi hd nd oi (l := False) h
      have ew : w.rays = M := by
        by_contra n
        obtain ⟨v, hv, nv⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨Iw.sub, n⟩)
        have := Iw.cost_lt H.div hv nv
        omega
      exact ⟨w, .fourth u w i d e' T (by omega) hi A', ew, Iw.cost_full H.div ew⟩
    by_cases pr : ∃ p v, Pr P a b p d v
    · exact fin hi oi (Or.inr (Or.inl pr))
    · push Not at pr
      obtain ⟨w, -, nw, ow, mw⟩ := H.fourth_mixed hd (fun h => nd (near h)) pr
      exact fin (near nw) (orth_symm ow) (Or.inl mw.symm)
  rcases H.supported with h | h
  exacts [go H hy hz h, go H.swap hz hy h]

/-- The root is in the unit of `x`. -/
theorem root (hB : k ≤ B) {r : Ray} (hr : Same P a b x r) (h2 : ∃ u ∈ Q, ∃ v ∈ Q, u ≠ v ∧ Orth rep r u ∧ Orth rep r v) : ∃ t, Visited Q F B t ∧ t.rays = M ∧ t.cost ≤ k := by
  obtain ⟨o, s, S, I, mem, c, -⟩ := seed H.div H.disj (H.div.same_mem hr H.mx) h2
  have xs := (mem x).2 hr.symm
  exact H.triangle hB (.root r x o s S xs) I xs (fun h => H.ns (H.div.same_trans hr ((mem y).1 h))) (fun h => H.ns' (H.div.same_trans hr ((mem z).1 h))) (by omega)

/-- The root is the fourth unit; a move from it arrives at the unit of `x`. -/
theorem next (hB : k ≤ B) {r i v : Ray} {o : Option Ray} (S : Seed Q F r o s) (I : Inside M P a b s) (mem : ∀ y, y ∈ s.rays ↔ Same P a b r y) (rM : r ∈ M) (nr : ¬Near P a b x y z r) (c : s.cost = 1) (hi : i ∈ s.rays) (hv : v ∈ M)
    (hxv : Same P a b x v) (oi : Orth rep i v) (hs : Mixed Q i v ∨ (o ≠ none) ∧ ∃ q ∈ Q, Orth rep q v) (hm : o = none → Mixed Q i v) : ∃ t, Visited Q F B t ∧ t.rays = M ∧ t.cost ≤ k := by
  have no : ∀ {u}, Near P a b x y z u → u ∉ s.rays := fun h h' => by
    have := (mem _).1 h'
    exact nr (by rcases h with h | h | h; exacts [Or.inl (H.div.same_trans h this.symm), Or.inr (Or.inl (H.div.same_trans h this.symm)), Or.inr (Or.inr (H.div.same_trans h this.symm))])
  obtain ⟨o', t, A, ht, mt, ct, -⟩ := I.follow H.div H.sub H.disj hi hv (no (Or.inl hxv)) oi (l := o ≠ none) (hs.imp id Or.inr)
  have four := H.four_le rM nr
  have xt := (mt x).2 (Or.inr hxv.symm)
  exact H.triangle hB (.next r i v x o o' s t (by omega) S hi A hm xt (no (Or.inl (Or.inl rfl)))) ht xt
    (fun h => ((mt y).1 h).elim (no (Or.inr (Or.inl (Or.inl rfl)))) fun h => H.ns (H.div.same_trans hxv h)) (fun h => ((mt z).1 h).elim (no (Or.inr (Or.inr (Or.inl rfl)))) fun h => H.ns' (H.div.same_trans hxv h)) (by omega)

/-- **Every component with a base outside `Q` is reached.** -/
theorem reach (hB : k ≤ B) : ∃ t, Visited Q F B t ∧ t.rays = M ∧ t.cost ≤ k := by
  by_cases near : ∃ r, Near P a b x y z r ∧ ∃ u ∈ Q, ∃ v ∈ Q, u ≠ v ∧ Orth rep r u ∧ Orth rep r v
  · obtain ⟨r, hr, h2⟩ := near
    rcases hr with hr | hr | hr
    exacts [H.root hB hr h2, H.rot.root hB hr h2, H.swap.rot.root hB hr h2]
  obtain ⟨r, rM, u, hu, v, hv, uv, o1, o2⟩ := H.generated.first H.disj ⟨x, H.mx⟩
  have h2 : ∃ u ∈ Q, ∃ v ∈ Q, u ≠ v ∧ Orth rep r u ∧ Orth rep r v := ⟨u, hu, v, hv, uv, o1, o2⟩
  have nr : ¬Near P a b x y z r := fun h => near ⟨r, h, h2⟩
  have nr' : ¬Near P a b y x z r := fun h => nr (by rcases h with h | h | h; exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)])
  have nr'' : ¬Near P a b z x y r := fun h => nr (by rcases h with h | h | h; exacts [Or.inr (Or.inr h), Or.inl h, Or.inr (Or.inl h)])
  obtain ⟨o, s, S, I, mem, c, ho⟩ := seed H.div H.disj rM h2
  have fin : ∀ {i w}, i ∈ s.rays → w ∈ M → Near P a b x y z w → Orth rep i w → (Mixed Q i w ∨ (o ≠ none) ∧ ∃ q ∈ Q, Orth rep q w) → (o = none → Mixed Q i w) → ∃ t, Visited Q F B t ∧ t.rays = M ∧ t.cost ≤ k := by
    intro i w hi hw nw oi hs hm
    rcases nw with h | h | h
    exacts [H.next hB S I mem rM nr c hi hw h oi hs hm, H.rot.next hB S I mem rM nr' c hi hw h oi hs hm, H.swap.rot.next hB S I mem rM nr'' c hi hw h oi hs hm]
  rcases ho with ⟨rfl, ho⟩ | ⟨p, r', rfl, pr⟩
  · obtain ⟨w, wM, nw, ow, mw⟩ := H.fourth_mixed rM nr ho
    exact fin ((mem r).2 (Or.inl rfl)) wM nw ow (Or.inl mw) fun _ => mw
  · have xT : x ∉ (Q : Set Ray) ∪ s.rays := by
      rintro (h | h)
      exacts [H.out H.mx h, nr (Or.inl ((mem x).1 h).symm)]
    obtain ⟨m, mM, nm, e, he, f, hf, ef, oe, og⟩ := H.generated.step (T := (Q : Set Ray) ∪ s.rays) Set.subset_union_left H.mx xT
    have ms : m ∉ s.rays := fun h => nm (Or.inr h)
    have nw : Near P a b x y z m := by
      by_contra n
      exact ms ((mem m).2 (H.one_outside rM mM nr n))
    have two : ∀ {e f}, e ∈ s.rays → f ∈ s.rays → e ≠ f → Orth rep m e → Orth rep m f → False := fun he hf ef oe og => by
      rcases H.div.same_trans ((mem _).1 he).symm ((mem _).1 hf) with k | ⟨p, k⟩
      · exact ef k
      · obtain ⟨B', -, -, pF⟩ := H.div.pr k
        exact H.out mM (normal_eq (perp_ne B'.2.2) oe og B'.1 B'.2.1 ▸ H.sub pF)
    rcases he with he | he <;> rcases hf with hf | hf
    · exact absurd ⟨m, nw, e, he, f, hf, ef, oe, og⟩ near
    · exact fin hf mM nw (orth_symm og) (Or.inr ⟨by simp, e, he, orth_symm oe⟩) (by simp)
    · exact fin he mM nw (orth_symm oe) (Or.inr ⟨by simp, f, hf, orth_symm og⟩) (by simp)
    · exact (two he hf ef oe og).elim

end PureBase

/-- **The search reaches every component** of at most `k ≤ 4` units. -/
theorem visited (hQ : Closed Q) (hF : F ⊆ Q) (hk : k ≤ 4) (hB : k ≤ B) (C : Component Q F M k) : ∃ s, Visited Q F B s ∧ s.rays = M ∧ s.cost ≤ k := by
  obtain ⟨P, hP, a, b, h1, h2, h3⟩ := C.units
  have D : Division F M P a b k := ⟨hP, h1, h2, h3⟩
  have out : ∀ {m}, m ∈ M → m ∉ Q := fun hm => Finset.disjoint_right.1 C.outside hm
  by_cases p : ∃ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, Base rep x y z
  · obtain ⟨x, hx, y, hy, z, hz, B'⟩ := p
    exact PureBase.reach (x := x) (y := y) (z := z) ⟨D, hF, hQ, C.outside, hk, C.covered, C.degree, C.connected, C.generated, B', hx, hy, hz⟩ hB
  have hm : ∀ v ∈ M, HasMixed Q M v := fun v hv => by
    obtain ⟨u, hu, w, hw, B', nu⟩ := partner hQ (out hv) (C.covered v hv)
    have uM := (Finset.mem_union.1 hu).resolve_left nu
    have wQ := (Finset.mem_union.1 hw).resolve_right fun h => p ⟨v, hv, u, uM, w, h, B'⟩
    exact ⟨u, uM, B'.1, w, wQ, orth_symm B'.2.1, orth_symm B'.2.2⟩
  obtain ⟨r, rM, h2⟩ := C.generated.first C.outside C.nonempty
  obtain ⟨o, s, S, I, mem, c, ho⟩ := seed D C.outside rM h2
  have rs := (mem r).2 (Or.inl rfl)
  rcases ho with ⟨rfl, ho⟩ | ⟨p', r', rfl, -⟩
  · obtain ⟨w, wM, ow, mw⟩ := hm r rM
    have ws : w ∉ s.rays := fun h => by
      rcases (mem w).1 h with e | ⟨p, e⟩
      exacts [perp_ne ow e, ho p w e]
    obtain ⟨t, h, e⟩ := reach_mixed D hF C.outside C.connected hB (fun v hv _ => hm v hv) s {r} (.single r s S) I ⟨r, rs⟩ (Or.inr ⟨r, rfl, rs, w, wM, ws, ow, mw⟩)
    exact ⟨t, .mixed t h, e⟩
  · obtain ⟨t, h, e⟩ := reach_mixed D hF C.outside C.connected hB (fun v hv _ => hm v hv) s ∅ (.pair r p' s S) I ⟨r, rs⟩ (Or.inl rfl)
    exact ⟨t, .mixed t h, e⟩

/-- **From the program's output to all components.** -/
theorem component_search (hQ : Closed Q) (hF : F ⊆ Q) (h3 : 2 ≤ B) (h4 : B ≤ 4) (O : SearchOutput Q F B) : ComponentSearch Q F B := by
  have pos : ∀ {s : State}, s.rays.Nonempty → Visited Q F B s → s.cost ≠ 0 := by
    have put : ∀ {s t : State} {x o}, Put F s x o t → t.cost = s.cost + 1 := fun h => by cases h <;> rfl
    have adj : ∀ {s t : State} {i x o l}, Adjacent Q F s i l x o t → t.cost = s.cost + 1 := fun h => by cases h <;> exact put (by assumption)
    have tri : ∀ {s}, Triangle Q F B s → s.cost ≠ 0 := fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩ => by rw [put h]; omega
    have mx : ∀ {s w}, MixedAt Q F B s w → s.cost ≠ 0 := fun h => by
      cases h with
      | single x s S => rw [put S.2.2]; omega
      | pair x p s S => rw [put S.2.2]; omega
      | step s t w w' i x o _ _ _ _ A => rw [adj A]; omega
    intro s _ h
    cases h with
    | mixed s h => exact mx h
    | pure s h => exact tri h
    | fourth s t i x o _ _ _ A => rw [adj A]; omega
  have pass : ∀ {s : State} {M k}, Component Q F M k → s.rays = M → Passes Q s := fun C e => ⟨by rw [e]; exact C.covered, by rw [e]; exact C.degree⟩
  have none : ∀ M, ¬Component Q F M 1 := fun M C => by
    obtain ⟨s, h, e, c⟩ := visited hQ hF (by norm_num) (by omega : 1 ≤ B) C
    have := pos (e ▸ C.nonempty) h
    exact O.one s h (pass C e) (by omega)
  refine ⟨none, fun M C => ?_, fun M M' C C' => ?_⟩
  · obtain ⟨s, h, e, -⟩ := visited hQ hF h4 le_rfl C
    exact e ▸ O.extends_ s h (pass C e)
  · obtain ⟨s, h, e, c⟩ := visited hQ hF (by norm_num) h3 C
    obtain ⟨s', h', e', c'⟩ := visited hQ hF (by norm_num) h3 C'
    have p := pos (e ▸ C.nonempty) h
    have p' := pos (e' ▸ C'.nonempty) h'
    have o := O.one s h (pass C e)
    have o' := O.one s' h' (pass C' e')
    have := O.both s s' h (pass C e) (by omega) h' (pass C' e') (by omega)
    rwa [e, e'] at this

end OneCopy
