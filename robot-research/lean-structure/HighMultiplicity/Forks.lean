import HighMultiplicity.Sat
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The charge when a candidate can branch (046f, section 4), for a graph

`K` is a graph two-coloured by `c`; `r v` bounds the degree of `v` strictly if `v` is marked (`mk`).  `v` is private for `r v ≤ 1`, high for `r v ≥ 3`.
A *selection* takes exactly one end of each edge of `K` and all marked vertices.  `X` is any second graph.  If every selection contains an edge of `X`, then
the numbers `val` (twice the charges of the text) sum to at least 2.
-/

open Classical

namespace HighMultiplicity

section
variable {V : Type} [Fintype V]

/-- The number of neighbours in `K` that are not private. -/
noncomputable def company (K : SimpleGraph V) (r : V → ℕ) (v : V) : ℕ := (Finset.univ.filter fun w => K.Adj v w ∧ 2 ≤ r w).card

/-- What a vertex gets beyond its edges in `X`. -/
noncomputable def extraPay (K : SimpleGraph V) (r : V → ℕ) (mk : V → Prop) (v : V) : ℕ :=
  if 3 ≤ r v then company K r v else if r v = 2 ∧ mk v ∧ 1 ≤ company K r v then 1 else 0

/-- **Twice the charge of 046f.** -/
noncomputable def fork (K X : SimpleGraph V) (r : V → ℕ) (mk : V → Prop) (v : V) : ℕ :=
  if r v ≤ 1 ∧ ¬mk v then X.degree v - 1 else X.degree v + extraPay K r mk v

variable {K X : SimpleGraph V} {r : V → ℕ} {mk : V → Prop}

/-- A component has at most one vertex more than edges. -/
lemma tree_count (i : K.ConnectedComponent) :
    ∑ v with K.connectedComponentMk v = i, 2 ≤ ∑ v with K.connectedComponentMk v = i, K.degree v + 2 := by
  have h := i.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  have s := i.toSimpleGraph.sum_degrees_eq_twice_card_edges
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at h
  have le : ∀ v : i, i.toSimpleGraph.degree v ≤ K.degree v.1 := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Subtype.val (fun w hw => ?_) Subtype.val_injective.injOn
    have := (SimpleGraph.mem_neighborFinset _ _ _).1 (Finset.mem_coe.1 hw)
    exact Finset.mem_coe.2 ((SimpleGraph.mem_neighborFinset _ _ _).2 this)
  have e : ∀ f : V → ℕ, ∑ v with K.connectedComponentMk v = i, f v = ∑ v : i, f v.1 := fun f =>
    (Finset.sum_subtype _ (fun v => by rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ v)) _)
  rw [e, e]
  have t := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset i)) => le v
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
  omega

/-- If all neighbours of `v` have degree at most one, then the component is `v` with its neighbours. -/
lemma star {v : V} (h : ∀ w, K.Adj v w → K.degree w ≤ 1) {u : V} (e : K.connectedComponentMk u = K.connectedComponentMk v) :
    u = v ∨ K.Adj v u := by
  obtain ⟨w⟩ := (SimpleGraph.ConnectedComponent.exact e).symm
  have : ∀ {a b : V}, K.Walk a b → (a = v ∨ K.Adj v a) → (b = v ∨ K.Adj v b) := by
    intro a b w
    induction w with
    | nil => exact id
    | cons adj _ ih =>
      intro ha
      refine ih ?_
      rcases ha with rfl | ha
      · exact Or.inr adj
      · left
        have := h _ ha
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_le_one] at this
        exact this _ ((SimpleGraph.mem_neighborFinset _ _ _).2 adj) _ ((SimpleGraph.mem_neighborFinset _ _ _).2 ha.symm)
  exact this w (Or.inl rfl)

variable (dr : ∀ v, K.degree v ≤ r v) (dm : ∀ v, mk v → K.degree v < r v) {c : V → Bool} (hc : ∀ u v, K.Adj u v → c u ≠ c v)

lemma deg_pos {u v : V} (h : K.Adj u v) : 1 ≤ K.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.2 ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).2 h⟩

include dr in
/-- A vertex with a vertex of its component at distance at least two has a neighbour that is not private. -/
lemma company_pos {u v : V} (e : K.connectedComponentMk v = K.connectedComponentMk u) (n : v ≠ u) (na : ¬K.Adj u v) : 1 ≤ company K r u := by
  by_contra h
  have h := Finset.card_eq_zero.1 (Nat.lt_one_iff.1 (not_le.1 h))
  have : ∀ w, K.Adj u w → K.degree w ≤ 1 := fun w hw => (dr w).trans (by
    by_contra l
    exact Finset.notMem_empty w (h ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hw, by omega⟩))
  rcases star this e with h | h
  · exact n h
  · exact na h

lemma degree_of_company {u : V} (h : 1 ≤ company K r u) : 1 ≤ K.degree u := by
  obtain ⟨w, hw⟩ := Finset.card_pos.1 h; exact deg_pos (Finset.mem_filter.1 hw).2.1

include dm in
lemma pay_marked {u : V} (hu : mk u) (h : 1 ≤ company K r u) : 1 ≤ extraPay K r mk u := by
  have := dm u hu
  have := degree_of_company h
  unfold extraPay
  split_ifs with h1 h2
  · exact h
  · exact le_rfl
  · exact absurd ⟨by omega, hu, h⟩ h2

include dr in
/-- One high vertex: the other vertices that are not private neighbours of it miss at most `company` ends. -/
lemma fork_one_high {i : K.ConnectedComponent} {x : V} (hx : K.connectedComponentMk x = i) (h2 : ∀ v, K.connectedComponentMk v = i → v ≠ x → r v ≤ 2)
    {S : Finset V} (hS : ∀ v ∈ S, K.connectedComponentMk v = i ∧ v ≠ x ∧ ¬(K.Adj x v ∧ r v ≤ 1) ∧ K.degree v ≤ 1) : S.card ≤ company K r x := by
  have t := tree_count i
  set D := Finset.univ.filter fun v => K.connectedComponentMk v = i with hD
  have mD : ∀ v, v ∈ D ↔ K.connectedComponentMk v = i := fun v => by simp [hD]
  set P := Finset.univ.filter fun v => K.Adj x v ∧ r v ≤ 1 with hP
  have dx : K.degree x = company K r x + P.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, company, hP, ← Finset.card_union_of_disjoint]
    · congr 1; ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; rcases Nat.lt_or_ge 1 (r v) with l | l
        · exact Or.inl ⟨h, l⟩
        · exact Or.inr ⟨h, l⟩
      · rintro (h | h) <;> exact h.1
    · rw [Finset.disjoint_left]; intro v h1 h2
      have := (Finset.mem_filter.1 h1).2.2; have := (Finset.mem_filter.1 h2).2.2; omega
  have xP : x ∉ P := fun h => (Finset.mem_filter.1 h).2.1.ne rfl
  have xS : x ∉ S := fun h => (hS x h).2.1 rfl
  have key : ∀ v ∈ D, K.degree v + (if v ∈ S then 1 else 0) + (if v ∈ P then 1 else 0) + (if v = x then 2 else 0) ≤
      2 + if v = x then K.degree x else 0 := by
    intro v hv
    have hv := (mD v).1 hv
    by_cases vx : v = x
    · subst vx
      rw [ite_eq_right xS, ite_eq_right xP]; simp only [ite_true]; omega
    · rw [ite_eq_right vx, ite_eq_right vx]
      have := dr v
      by_cases vP : v ∈ P
      · have a := (Finset.mem_filter.1 vP).2
        rw [ite_eq_left vP, ite_eq_right fun h => (hS v h).2.2.1 a]; omega
      · rw [ite_eq_right vP]
        have := h2 v hv vx
        by_cases vS : v ∈ S
        · have := (hS v vS).2.2.2; rw [ite_eq_left vS]; omega
        · rw [ite_eq_right vS]; omega
  have sum := Finset.sum_le_sum key
  have cS : ∑ v ∈ D, (if v ∈ S then 1 else 0) = S.card := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 fun v hv => (mD v).2 (hS v hv).1, Finset.card_eq_sum_ones]
  have cP : ∑ v ∈ D, (if v ∈ P then 1 else 0) = P.card := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 fun v hv => (mD v).2 ?_, Finset.card_eq_sum_ones]
    rw [← hx]; exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (Finset.mem_filter.1 hv).2.1).symm
  have cx : ∀ n : ℕ, ∑ v ∈ D, (if v = x then n else 0) = n := fun n => by
    rw [Finset.sum_ite_eq', ite_eq_left ((mD x).2 hx)]
  simp only [Finset.sum_add_distrib, cS, cP, cx] at sum
  omega

include dr in
/-- No high vertex: at most two vertices of degree at most one. -/
lemma no_high {i : K.ConnectedComponent} (h2 : ∀ v, K.connectedComponentMk v = i → r v ≤ 2)
    {S : Finset V} (hS : ∀ v ∈ S, K.connectedComponentMk v = i ∧ K.degree v ≤ 1) : S.card ≤ 2 := by
  have t := tree_count i
  set D := Finset.univ.filter fun v => K.connectedComponentMk v = i with hD
  have mD : ∀ v, v ∈ D ↔ K.connectedComponentMk v = i := fun v => by simp [hD]
  have key : ∀ v ∈ D, K.degree v + (if v ∈ S then 1 else 0) ≤ 2 := by
    intro v hv
    have := h2 v ((mD v).1 hv); have := dr v
    by_cases vS : v ∈ S
    · have := (hS v vS).2; rw [ite_eq_left vS]; omega
    · rw [ite_eq_right vS]; omega
  have sum := Finset.sum_le_sum key
  have cS : ∑ v ∈ D, (if v ∈ S then 1 else 0) = S.card := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 fun v hv => (mD v).2 (hS v hv).1, Finset.card_eq_sum_ones]
  rw [Finset.sum_add_distrib, cS] at sum
  omega

/-- What a component gets. -/
noncomputable def gain (K : SimpleGraph V) (r : V → ℕ) (mk : V → Prop) (i : K.ConnectedComponent) : ℕ :=
  ∑ v with K.connectedComponentMk v = i, extraPay K r mk v

lemma gain_one {i : K.ConnectedComponent} {v : V} (hv : K.connectedComponentMk v = i) : extraPay K r mk v ≤ gain K r mk i :=
  Finset.single_le_sum (f := extraPay K r mk) (fun _ _ => Nat.zero_le _) (by simpa using hv)

lemma gain_two {i : K.ConnectedComponent} {u v : V} (hu : K.connectedComponentMk u = i) (hv : K.connectedComponentMk v = i) (n : u ≠ v) :
    extraPay K r mk u + extraPay K r mk v ≤ gain K r mk i := by
  rw [← Finset.sum_pair n]
  refine Finset.sum_le_sum_of_subset fun w hw => ?_
  rcases Finset.mem_insert.1 hw with rfl | hw
  · simpa using hu
  · rw [Finset.mem_singleton.1 hw]; simpa using hv

include dr in
lemma company_of {u v : V} (e : K.connectedComponentMk v = K.connectedComponentMk u) (n : v ≠ u) (h : 2 ≤ r v ∨ ¬K.Adj u v) : 1 ≤ company K r u := by
  by_cases a : K.Adj u v
  · exact Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, a, h.resolve_right (not_not.2 a)⟩⟩
  · exact company_pos dr e n a

include dr in
lemma two_high {i : K.ConnectedComponent} {x y : V} (hx : K.connectedComponentMk x = i) (hy : K.connectedComponentMk y = i) (n : x ≠ y)
    (rx : 3 ≤ r x) (ry : 3 ≤ r y) : 2 ≤ gain K r mk i := by
  have a := company_of dr (hy.trans hx.symm) n.symm (Or.inl (by omega))
  have b := company_of dr (hx.trans hy.symm) n (Or.inl (by omega))
  have := gain_two (r := r) (mk := mk) hx hy n
  unfold extraPay at this
  rw [ite_eq_left rx, ite_eq_left ry] at this
  omega

section Leaves
variable {i : K.ConnectedComponent} {S : Finset V} (hS : ∀ v ∈ S, K.connectedComponentMk v = i ∧ r v ≤ 1 ∧ ¬mk v)
  (hβ : ∀ β, (S.filter fun v => c v = β).card ≤ 2)
include dr hc hS hβ

/-- **Free component**: at most two private leaves are not paid for. -/
lemma pay_free : S.card ≤ 2 + gain K r mk i := by
  have split : ∀ β : Bool, S.card = (S.filter fun v => c v = β).card + (S.filter fun v => c v ≠ β).card := fun β => by
    rw [Finset.card_filter_add_card_filter_not]
  by_cases h : ∃ x, K.connectedComponentMk x = i ∧ 3 ≤ r x
  · obtain ⟨x, hx, rx⟩ := h
    by_cases h' : ∃ y, K.connectedComponentMk y = i ∧ y ≠ x ∧ 3 ≤ r y
    · obtain ⟨y, hy, yx, ry⟩ := h'
      have := two_high (mk := mk) dr hx hy yx.symm rx ry
      have e := split true
      have e2 : (S.filter fun v => c v ≠ true) = S.filter fun v => c v = false := by ext v; simp
      rw [e2] at e
      have := hβ true; have := hβ false; omega
    · push Not at h'
      have o := fork_one_high dr hx (fun v hv n => by have := h' v hv n; omega) (S := S.filter fun v => c v = c x) fun v hv => by
        obtain ⟨vS, cv⟩ := Finset.mem_filter.1 hv
        obtain ⟨a, b, -⟩ := hS v vS
        exact ⟨a, fun e => by subst e; omega, fun h => hc _ _ h.1 cv.symm, (dr v).trans b⟩
      have g := gain_one (r := r) (mk := mk) hx
      unfold extraPay at g; rw [ite_eq_left rx] at g
      have e := split (c x)
      have e2 : (S.filter fun v => c v ≠ c x) = S.filter fun v => c v = !c x := by ext v; cases c v <;> cases c x <;> simp
      rw [e2] at e
      have := hβ (!c x); omega
  · push Not at h
    have := no_high dr (i := i) (fun v hv => by have := h v hv; omega) (S := S) fun v hv => ⟨(hS v hv).1, (dr v).trans (hS v hv).2.1⟩
    omega

include dm in
/-- **Forced component**: all private leaves on the side of the mark are paid for. -/
lemma pay_forced {a : V} (ha : K.connectedComponentMk a = i) (ma : mk a) (side : ∀ v ∈ S, c v = c a) : S.card ≤ gain K r mk i := by
  rcases S.eq_empty_or_nonempty with e | ⟨l, hl⟩
  · rw [e]; exact Nat.zero_le _
  have aS : a ∉ S := fun h => (hS a h).2.2 ma
  have two : S.card ≤ 2 := by
    have := hβ (c a); rwa [Finset.filter_true_of_mem side] at this
  have ca : 1 ≤ company K r a := company_of dr ((hS l hl).1.trans ha.symm) (fun e => aS (e ▸ hl)) (Or.inr fun h => hc _ _ h (side l hl).symm)
  have pa := pay_marked dm ma ca
  have da := degree_of_company ca
  have ra := dm a ma
  by_cases h : ∃ x, K.connectedComponentMk x = i ∧ 3 ≤ r x
  · obtain ⟨x, hx, rx⟩ := h
    by_cases h' : ∃ y, K.connectedComponentMk y = i ∧ y ≠ x ∧ 3 ≤ r y
    · obtain ⟨y, hy, yx, ry⟩ := h'
      exact two.trans (two_high dr hx hy yx.symm rx ry)
    · push Not at h'
      have h2 : ∀ v, K.connectedComponentMk v = i → v ≠ x → r v ≤ 2 := fun v hv n => by have := h' v hv n; omega
      have ex : extraPay K r mk x = company K r x := by unfold extraPay; rw [ite_eq_left rx]
      by_cases cx : c x = c a
      · have o := fork_one_high dr hx h2 (S := S) fun v hv => by
          obtain ⟨a', b, -⟩ := hS v hv
          exact ⟨a', fun e => by subst e; omega, fun h => hc _ _ h.1 (cx.trans (side v hv).symm), (dr v).trans b⟩
        exact o.trans (ex ▸ gain_one hx)
      · have ax : a ≠ x := fun e => cx (by rw [e])
        have := gain_two (r := r) (mk := mk) ha hx ax
        have := company_of dr (ha.trans hx.symm) ax (Or.inl (by omega))
        omega
  · push Not at h
    have r2 : ∀ v, K.connectedComponentMk v = i → r v ≤ 2 := fun v hv => by have := h v hv; omega
    have := no_high dr r2 (S := insert a S) fun v hv => by
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact ⟨ha, by have := r2 v ha; omega⟩
      · exact ⟨(hS v hv).1, (dr v).trans (hS v hv).2.1⟩
    rw [Finset.card_insert_of_notMem aS] at this
    have := gain_one (r := r) (mk := mk) ha
    omega

end Leaves

/-! ### The theorem -/

include dr dm hc in
theorem forks (no : ∀ S : Set V, (∀ v, mk v → v ∈ S) → (∀ u v, K.Adj u v → (u ∈ S ↔ v ∉ S)) → ∃ u ∈ S, ∃ v ∈ S, X.Adj u v) :
    2 ≤ ∑ v, fork K X r mk v := by
  let κ := K.connectedComponentMk
  have pay_le : ∀ v, extraPay K r mk v ≤ fork K X r mk v := fun v => by
    unfold fork
    split_ifs with h
    · unfold extraPay; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact Nat.zero_le _
    · omega
  -- marked vertices of both colours in one component
  by_cases clash : ∃ u v, mk u ∧ mk v ∧ κ u = κ v ∧ c u ≠ c v
  · obtain ⟨u, v, hu, hv, e, n⟩ := clash
    have uv : u ≠ v := fun h => n (by rw [h])
    have co : ∀ {u v}, mk v → κ v = κ u → v ≠ u → 1 ≤ company K r u := fun {u v} hv e n => by
      refine company_of dr e n ?_
      by_cases a : K.Adj u v
      · left; have := deg_pos a.symm; have := dm v hv; omega
      · exact Or.inr a
    have a := (pay_marked dm hu (co hv e.symm uv.symm)).trans (pay_le u)
    have b := (pay_marked dm hv (co hu e uv)).trans (pay_le v)
    have := Finset.sum_le_sum_of_subset (f := fork K X r mk) (Finset.subset_univ {u, v})
    rw [Finset.sum_pair uv] at this
    omega
  push Not at clash
  let ord := Fintype.equivFin V
  let ε := {d : V × V // X.Adj d.1 d.2 ∧ ord d.1 < ord d.2}
  let ι := {v : V // mk v} ⊕ ε
  let p : ι → K.ConnectedComponent × Bool := Sum.elim (fun v => (κ v.1, c v.1)) fun d => (κ d.1.1, !c d.1.1)
  let q : ι → K.ConnectedComponent × Bool := Sum.elim (fun v => (κ v.1, c v.1)) fun d => (κ d.1.2, !c d.1.2)
  have un : ∀ s, ∃ e, ¬Sat p q s e := by
    intro s
    by_contra all
    push Not at all
    obtain ⟨u, hu, v, hv, uv⟩ := no {v | c v = s (κ v)} (fun v hv => by
        have := all (Sum.inl ⟨v, hv⟩)
        simp only [Sat, p, q, Sum.elim_inl, or_self] at this
        exact this.symm)
      (fun u v h => by
        have e : κ u = κ v := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h
        have := hc u v h
        simp only [Set.mem_ofPred_eq, e]
        revert this; generalize c u = p; generalize c v = q; generalize s (κ v) = r
        revert p q r; decide)
    have hu : c u = s (κ u) := hu
    have hv : c v = s (κ v) := hv
    have main : ∀ u v, c u = s (κ u) → c v = s (κ v) → X.Adj u v → ord u < ord v → False := by
      intro u v hu hv uv l
      have := all (Sum.inr ⟨(u, v), uv, l⟩)
      simp only [Sat, p, q, Sum.elim_inr, ← hu, ← hv] at this
      revert this; cases c u <;> cases c v <;> simp
    rcases lt_trichotomy (ord u) (ord v) with l | l | l
    · exact main u v hu hv uv l
    · exact uv.ne (ord.injective l)
    · exact main v u hv hu uv.symm l
  obtain ⟨F, more, lit, unit⟩ := facts un
  let M : Finset {v : V // mk v} := {v | Sum.inl v ∈ F}
  let D : Finset ε := {d | Sum.inr d ∈ F}
  have sumF : ∀ f : ι → ℕ, ∑ e ∈ F, f e = ∑ v ∈ M, f (Sum.inl v) + ∑ d ∈ D, f (Sum.inr d) := fun f => by
    have : F = M.disjSum D := by
      ext e
      rcases e with e | e
      · rw [Finset.inl_mem_disjSum]; exact ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, fun h => (Finset.mem_filter.1 h).2⟩
      · rw [Finset.inr_mem_disjSum]; exact ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, fun h => (Finset.mem_filter.1 h).2⟩
    rw [this, Finset.sum_disjSum]
  have cF : F.card = M.card + D.card := by
    have := sumF fun _ => 1
    simpa using this
  -- incidences
  let ρ : V → ℕ := fun v => (D.filter fun e => e.1.1 = v).card + (D.filter fun e => e.1.2 = v).card
  have sr : ∑ v, ρ v = 2 * D.card := by
    simp only [ρ, Finset.sum_add_distrib]
    rw [← Finset.card_eq_sum_card_fiberwise (s := D) (f := fun e : ε => e.1.1) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)),
      ← Finset.card_eq_sum_card_fiberwise (s := D) (f := fun e : ε => e.1.2) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    ring
  have rX : ∀ v, ρ v ≤ X.degree v := by
    intro v
    simp only [ρ]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_image_of_injOn (s := D.filter fun e => e.1.1 = v) (f := fun e : ε => e.1.2),
      ← Finset.card_image_of_injOn (s := D.filter fun e => e.1.2 = v) (f := fun e : ε => e.1.1), ← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun w hw => (SimpleGraph.mem_neighborFinset _ _ _).2 ?_
      rcases Finset.mem_union.1 hw with h | h
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 h
        rw [← (Finset.mem_filter.1 he).2]; exact e.2.1
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 h
        rw [← (Finset.mem_filter.1 he).2]; exact e.2.1.symm
    · rw [Finset.disjoint_left]
      intro w h1 h2
      obtain ⟨e, he, a⟩ := Finset.mem_image.1 h1
      obtain ⟨e', he', a'⟩ := Finset.mem_image.1 h2
      have l := e.2.2; have l' := e'.2.2
      rw [(Finset.mem_filter.1 he).2] at l; rw [(Finset.mem_filter.1 he').2] at l'
      have a : e.1.2 = w := a
      have a' : e'.1.1 = w := a'
      rw [a] at l; rw [a'] at l'
      exact lt_asymm l l'
    · intro e he e' he' a
      exact Subtype.ext (Prod.ext a ((Finset.mem_filter.1 he).2.trans (Finset.mem_filter.1 he').2.symm))
    · intro e he e' he' a
      exact Subtype.ext (Prod.ext ((Finset.mem_filter.1 he).2.trans (Finset.mem_filter.1 he').2.symm) a)
  have rpos : ∀ v, ρ v ≠ 0 → ∃ e ∈ D, e.1.1 = v ∨ e.1.2 = v := by
    intro v h
    simp only [ρ] at h
    by_cases h1 : (D.filter fun e => e.1.1 = v).card = 0
    · obtain ⟨e, he⟩ := Finset.card_pos.1 (show 0 < (D.filter fun e => e.1.2 = v).card by omega)
      exact ⟨e, (Finset.mem_filter.1 he).1, Or.inr (Finset.mem_filter.1 he).2⟩
    · obtain ⟨e, he⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h1)
      exact ⟨e, (Finset.mem_filter.1 he).1, Or.inl (Finset.mem_filter.1 he).2⟩
  -- at most two incidences on each side of a component
  have side2 : ∀ i β, ∑ v with κ v = i ∧ c v = β, ρ v ≤ 2 := by
    intro i β
    have l := lit (i, !β)
    rw [sumF] at l
    refine le_trans (le_of_eq ?_) ((Nat.le_add_left _ _).trans l)
    simp only [ρ, Finset.sum_add_distrib, p, q, Sum.elim_inr, Prod.mk.injEq, Bool.not_inj_iff]
    have : ∀ f : ε → V, ∑ v with κ v = i ∧ c v = β, (D.filter fun e => f e = v).card = ∑ d ∈ D, if κ (f d) = i ∧ c (f d) = β then 1 else 0 := fun f => by
      rw [← Finset.card_filter, Finset.card_eq_sum_card_fiberwise (s := D.filter fun d => κ (f d) = i ∧ c (f d) = β) (f := f)
        (t := Finset.univ.filter fun v => κ v = i ∧ c v = β)]
      · refine Finset.sum_congr rfl fun v hv => ?_
        congr 1; ext d
        simp only [Finset.mem_filter] at hv ⊢
        constructor
        · rintro ⟨a, rfl⟩; exact ⟨⟨a, hv.2⟩, rfl⟩
        · rintro ⟨⟨a, -⟩, b⟩; exact ⟨a, b⟩
      · intro d hd
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hd ⊢
        exact hd.2
    rw [this fun e => e.1.1, this fun e => e.1.2]
  let J := vars p q F
  let μ : K.ConnectedComponent → ℕ := fun i => (M.filter fun v => κ v.1 = i).card
  have sM : ∑ i, μ i = M.card :=
    (Finset.card_eq_sum_card_fiberwise (s := M) (f := fun v => κ v.1) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)).symm
  -- a component
  have comp : ∀ i, ∑ v with κ v = i, ρ v + 2 * μ i ≤ ∑ v with κ v = i, fork K X r mk v + if i ∈ J then 2 else 0 := by
    intro i
    set Q := Finset.univ.filter fun v => κ v = i ∧ (r v ≤ 1 ∧ ¬mk v) ∧ ρ v ≠ 0 with hQ
    have hS : ∀ v ∈ Q, K.connectedComponentMk v = i ∧ r v ≤ 1 ∧ ¬mk v := fun v hv => by
      have := (Finset.mem_filter.1 hv).2; exact ⟨this.1, this.2.1⟩
    have hβ : ∀ β, (Q.filter fun v => c v = β).card ≤ 2 := fun β => by
      refine le_trans ?_ (side2 i β)
      rw [Finset.card_eq_sum_ones]
      refine (Finset.sum_le_sum fun v hv => ?_).trans (Finset.sum_le_sum_of_subset (f := ρ) fun v hv => ?_)
      · exact Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 (Finset.mem_filter.1 hv).1).2.2.2
      · obtain ⟨a, b⟩ := Finset.mem_filter.1 hv
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 a).2.1, b⟩
    have base : ∑ v with κ v = i, ρ v + gain K r mk i ≤ ∑ v with κ v = i, fork K X r mk v + Q.card := by
      have : Q.card = ∑ v with κ v = i, if (r v ≤ 1 ∧ ¬mk v) ∧ ρ v ≠ 0 then 1 else 0 := by
        rw [← Finset.card_filter, Finset.filter_filter]
      rw [this, gain, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      have := rX v
      unfold fork
      by_cases h : r v ≤ 1 ∧ ¬mk v
      · have e : extraPay K r mk v = 0 := by unfold extraPay; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [ite_eq_left h, e]
        by_cases z : ρ v = 0
        · omega
        · rw [ite_eq_left ⟨h, z⟩]; omega
      · rw [ite_eq_right h]; omega
    by_cases m0 : M.filter (fun v => κ v.1 = i) = ∅
    · have μ0 : μ i = 0 := Finset.card_eq_zero.2 m0
      by_cases hi : i ∈ J
      · have := pay_free (mk := mk) dr hc hS hβ
        rw [ite_eq_left hi]; omega
      · have z : ∀ v, κ v = i → ρ v = 0 := fun v hv => by
          by_contra h
          obtain ⟨e, he, h⟩ := rpos v h
          refine hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, Sum.inr e, (Finset.mem_filter.1 he).2, ?_⟩)
          rcases h with h | h
          · exact Or.inl (by simp only [p, Sum.elim_inr, h, hv])
          · exact Or.inr (by simp only [q, Sum.elim_inr, h, hv])
        rw [Finset.sum_eq_zero fun v hv => z v (Finset.mem_filter.1 hv).2, μ0]; omega
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 m0
      obtain ⟨aM, ai⟩ := Finset.mem_filter.1 ha
      have aF : Sum.inl a ∈ F := (Finset.mem_filter.1 aM).2
      have only := unit _ aF rfl
      have μ1 : μ i ≤ 1 := Finset.card_le_one.2 (by
        have : ∀ b ∈ M.filter (fun v => κ v.1 = i), b = a := fun b hb => by
          obtain ⟨bM, bi⟩ := Finset.mem_filter.1 hb
          have e : κ b.1 = κ a.1 := bi.trans ai.symm
          exact Sum.inl_injective (only _ (Finset.mem_filter.1 bM).2 (Or.inl (by
            simp only [p, Sum.elim_inl, e, clash _ _ b.2 a.2 e])))
        intro b hb b' hb'; rw [this b hb, this b' hb'])
      have side : ∀ v ∈ Q, c v = c a.1 := fun v hv => by
        have h := (Finset.mem_filter.1 hv).2
        by_contra n
        have n : (!c v) = c a.1 := by revert n; cases c v <;> cases c a.1 <;> simp
        obtain ⟨e, he, h'⟩ := rpos v h.2.2
        have : Has p q (p (Sum.inl a)) (Sum.inr e) := by
          rcases h' with h' | h'
          · exact Or.inl (by simp only [p, Sum.elim_inr, Sum.elim_inl, h', n, h.1, ai])
          · exact Or.inr (by simp only [p, q, Sum.elim_inr, Sum.elim_inl, h', n, h.1, ai])
        exact Sum.inr_ne_inl (only _ (Finset.mem_filter.1 he).2 this)
      have hi : i ∈ J := Finset.mem_filter.2 ⟨Finset.mem_univ _, Sum.inl a, aF, Or.inl ai.symm⟩
      have := pay_forced dr dm hc hS hβ ai a.2 side
      rw [ite_eq_left hi]; omega
  have tot := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => comp i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_fiberwise (s := Finset.univ) (g := κ) (f := ρ),
    Finset.sum_fiberwise (s := Finset.univ) (g := κ) (f := fork K X r mk), sr, ← Finset.mul_sum, sM, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
    Finset.filter_mem_eq_inter, Finset.univ_inter] at tot
  change J.card + 1 ≤ F.card at more
  omega

end

end HighMultiplicity
