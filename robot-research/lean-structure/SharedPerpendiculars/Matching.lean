import SharedPerpendiculars.Statement
import NoSharedExtra.Odd

/-! # Section 2 for graphs: the greatest matching with pendant neighbours -/

open Classical Finset
open NoSharedExtra (Disj many_edges)
open PendantPairs (Pair)

namespace SharedPerpendiculars

variable {W : Type} [Fintype W] {Γ : SimpleGraph W} {g g' : W → W}

/-- A vertex of degree one has one neighbour. -/
theorem one_nbr {w v v' : W} (h : Γ.degree w = 1) (a : Γ.Adj v w) (b : Γ.Adj v' w) : v = v' := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
  exact card_le_one.1 h.le v (by simpa using a.symm) v' (by simpa using b.symm)

theorem mem_left {w : W} : w ∈ Left Γ g g' ↔ ∀ v, Γ.degree v = 3 → v ≠ w ∧ g v ≠ w ∧ g' v ≠ w := by
  simp only [Left, Set.mem_setOf_eq, not_exists, not_and, not_or]

section
variable (h : Pair Γ g g')
include h

/-- The deleted triples are disjoint: `n = 3 f` and the rest. -/
theorem card_left : Fintype.card (Left Γ g g') + 3 * #{v | Γ.degree v = 3} = Fintype.card W := by
  let T : W → Finset W := fun v => {v, g v, g' v}
  have e : (univ.filter fun w => w ∉ Left Γ g g') = (univ.filter fun v => Γ.degree v = 3).biUnion T := by
    ext w
    simp only [T, Left, mem_filter, mem_univ, true_and, mem_biUnion, mem_insert, mem_singleton, Set.mem_setOf_eq, not_not]
    exact exists_congr fun v => and_congr_right fun _ => by simp only [eq_comm]
  have c3 : ∀ v ∈ univ.filter (fun v => Γ.degree v = 3), #(T v) = 3 := fun v hv => by
    have hv := (mem_filter.1 hv).2
    exact card_eq_three.2 ⟨_, _, _, (h.one v hv).1.ne, (h.two v hv).1.ne, h.ne v hv, rfl⟩
  have dj : ∀ v ∈ univ.filter (fun v => Γ.degree v = 3), ∀ w ∈ univ.filter (fun v => Γ.degree v = 3), v ≠ w → Disjoint (T v) (T w) := fun v hv w hw n => by
    have hv := (mem_filter.1 hv).2; have hw := (mem_filter.1 hw).2
    have a1 := h.one v hv; have a2 := h.two v hv; have b1 := h.one w hw; have b2 := h.two w hw
    refine Finset.disjoint_left.2 fun z h1 h2 => ?_
    simp only [T, mem_insert, mem_singleton] at h1 h2
    have key : ∀ p q, Γ.Adj v p → Γ.degree p = 1 → Γ.Adj w q → z = p → z = q → False := fun p q k1 k2 k3 k4 k5 => n (one_nbr k2 k1 (by rw [← k4, k5]; exact k3))
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
    · exact n (h1.symm.trans h2)
    · rw [h1] at h2; rw [h2] at hv; omega
    · rw [h1] at h2; rw [h2] at hv; omega
    · rw [h1] at h2; rw [← h2] at hw; omega
    · exact key _ _ a1.1 a1.2 b1.1 h1 h2
    · exact key _ _ a1.1 a1.2 b2.1 h1 h2
    · rw [h1] at h2; rw [← h2] at hw; omega
    · exact key _ _ a2.1 a2.2 b1.1 h1 h2
    · exact key _ _ a2.1 a2.2 b2.1 h1 h2
  have c := card_filter_add_card_filter_not (s := (univ : Finset W)) (fun w => w ∈ Left Γ g g')
  rw [e, card_biUnion dj, sum_const_nat c3, card_univ] at c
  have : Fintype.card (Left Γ g g') = #(univ.filter fun w => w ∈ Left Γ g g') := Fintype.card_subtype _
  omega

/-- **One direction**: take a greatest matching of the rest and the first pendant edges. -/
theorem exists_matching (d3 : ∀ v, Γ.degree v ≤ 3) : ∃ P : Finset (W × W), (∀ e ∈ P, Γ.Adj e.1 e.2) ∧ Disj P ∧ 2 * #P + (#{v | Γ.degree v = 3} + odd Γ g g') = Fintype.card W := by
  have d2 : ∀ v, (Γ.induce (Left Γ g g')).degree v ≤ 2 := fun v => by
    have h1 : (Γ.induce (Left Γ g g')).degree v ≤ Γ.degree v.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine card_le_card_of_injOn Subtype.val (fun w hw => ?_) fun _ _ _ _ k => Subtype.ext k
      have hw : w ∈ (Γ.induce (Left Γ g g')).neighborFinset v := hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      show w.1 ∈ Γ.neighborFinset v.1
      rw [SimpleGraph.mem_neighborFinset]; exact hw
    have h2 : Γ.degree v.1 ≠ 3 := fun k => (mem_left.1 v.2 v.1 k).1 rfl
    have := d3 v.1; omega
  obtain ⟨P, hP, dP, cP⟩ := many_edges d2
  let A : Finset (W × W) := P.image fun e => (e.1.1, e.2.1)
  let B : Finset (W × W) := (univ.filter fun v => Γ.degree v = 3).image fun v => (v, g v)
  have cA : #A = #P := card_image_of_injective _ fun e f k => Prod.ext (Subtype.ext (congrArg Prod.fst k)) (Subtype.ext (congrArg Prod.snd k))
  have cB : #B = #{v | Γ.degree v = 3} := card_image_of_injective _ fun e f k => congrArg Prod.fst k
  have inA : ∀ e ∈ A, ∀ w, (w = e.1 ∨ w = e.2) → w ∈ Left Γ g g' := fun e he w hw => by
    obtain ⟨f, -, rfl⟩ := mem_image.1 he
    rcases hw with rfl | rfl; exacts [f.1.2, f.2.2]
  have inB : ∀ e ∈ B, ∀ w, (w = e.1 ∨ w = e.2) → w ∉ Left Γ g g' := fun e he w hw k => by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 he
    have := mem_left.1 k v (mem_filter.1 hv).2
    rcases hw with rfl | rfl; exacts [this.1 rfl, this.2.1 rfl]
  have dAB : Disjoint A B := Finset.disjoint_left.2 fun e h1 h2 => inB e h2 e.1 (Or.inl rfl) (inA e h1 e.1 (Or.inl rfl))
  refine ⟨A ∪ B, fun e he => ?_, fun e he f hf w h1 h2 => ?_, ?_⟩
  · rcases mem_union.1 he with he | he
    · obtain ⟨f, hf, rfl⟩ := mem_image.1 he; exact hP f hf
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 he; exact (h.one v (mem_filter.1 hv).2).1
  · rcases mem_union.1 he with he | he <;> rcases mem_union.1 hf with hf | hf
    · have wL := inA e he w h1
      obtain ⟨e', he', rfl⟩ := mem_image.1 he; obtain ⟨f', hf', rfl⟩ := mem_image.1 hf
      rw [dP e' he' f' hf' ⟨w, wL⟩ (h1.imp (fun k => Subtype.ext k) fun k => Subtype.ext k) (h2.imp (fun k => Subtype.ext k) fun k => Subtype.ext k)]
    · exact absurd (inA e he w h1) (inB f hf w h2)
    · exact absurd (inA f hf w h2) (inB e he w h1)
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 he; obtain ⟨v', hv', rfl⟩ := mem_image.1 hf
      have hv := (mem_filter.1 hv).2; have hv' := (mem_filter.1 hv').2
      have a := h.one v hv; have a' := h.one v' hv'
      have : v = v' := by
        simp only at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact h1.symm.trans h2
        · rw [h1] at h2; rw [h2] at hv; omega
        · rw [h1] at h2; rw [← h2] at hv'; omega
        · exact one_nbr a.2 a.1 (by rw [← h1, h2]; exact a'.1)
      rw [this]
  · have c := card_left h
    rw [card_union_of_disjoint dAB, cA, cB]
    unfold odd; omega

/-- **The other direction**: every matching leaves at least `f + o` vertices.  At every full vertex one of the two pendant neighbours stays; an odd component of the rest has a vertex that
stays, or one of its vertices goes to a full vertex, and then both pendant neighbours of that stay. -/
theorem matching_le {P : Finset (W × W)} (hP : ∀ e ∈ P, Γ.Adj e.1 e.2) (dP : Disj P) : 2 * #P + (#{v | Γ.degree v = 3} + odd Γ g g') ≤ Fintype.card W := by
  let cov : W → Prop := fun w => ∃ e ∈ P, w = e.1 ∨ w = e.2
  let mate : W → W → Prop := fun w z => ∃ e ∈ P, (w = e.1 ∧ z = e.2) ∨ (w = e.2 ∧ z = e.1)
  have mad : ∀ {w z}, mate w z → Γ.Adj w z := fun ⟨e, he, k⟩ => by rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hP e he, (hP e he).symm]
  have msy : ∀ {w z}, mate w z → mate z w := fun ⟨e, he, k⟩ => ⟨e, he, k.elim (fun k => Or.inr ⟨k.2, k.1⟩) fun k => Or.inl ⟨k.2, k.1⟩⟩
  have mco : ∀ {w z}, mate w z → cov w := fun ⟨e, he, k⟩ => ⟨e, he, k.imp And.left And.left⟩
  have mex : ∀ {w}, cov w → ∃ z, mate w z := fun ⟨e, he, k⟩ => by rcases k with k | k; exacts [⟨e.2, e, he, Or.inl ⟨k, rfl⟩⟩, ⟨e.1, e, he, Or.inr ⟨k, rfl⟩⟩]
  have mun : ∀ {w z z'}, mate w z → mate w z' → z = z' := by
    rintro w z z' ⟨e, he, k⟩ ⟨f, hf, k'⟩
    obtain rfl := dP e he f hf w (k.imp And.left And.left) (k'.imp And.left And.left)
    have ne := (hP e he).ne
    rcases k with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases k' with ⟨a', b'⟩ | ⟨a', b'⟩
    exacts [b.trans b'.symm, absurd (a.symm.trans a') ne, absurd (a'.symm.trans a) ne, b.trans b'.symm]
  let U : Finset W := univ.filter fun w => ¬cov w
  have mU : ∀ w, w ∈ U ↔ ¬cov w := fun w => by simp [U]
  have cU : 2 * #P + #U = Fintype.card W := by
    have e : (univ.filter fun w => cov w) = P.biUnion fun e => {e.1, e.2} := by ext w; simp [cov]
    have c := card_filter_add_card_filter_not (s := (univ : Finset W)) cov
    rw [e, card_biUnion fun e he f hf n => Finset.disjoint_left.2 fun w h1 h2 => n (dP e he f hf w (by simpa using h1) (by simpa using h2)),
      sum_const_nat fun e he => card_pair (hP e he).ne, card_univ] at c
    have c' : #P * 2 + #U = Fintype.card W := by convert c
    omega
  -- a pendant vertex can only go to its full vertex
  have p1 : ∀ v, Γ.degree v = 3 → cov (g v) → mate v (g v) := fun v hv k => by
    obtain ⟨z, hz⟩ := mex k
    have := one_nbr (h.one v hv).2 (h.one v hv).1 (mad hz).symm
    exact msy (this ▸ hz)
  have p2 : ∀ v, Γ.degree v = 3 → cov (g' v) → mate v (g' v) := fun v hv k => by
    obtain ⟨z, hz⟩ := mex k
    have := one_nbr (h.two v hv).2 (h.two v hv).1 (mad hz).symm
    exact msy (this ▸ hz)
  let φ : W → W := fun v => if cov (g v) then g' v else g v
  have φU : ∀ v, Γ.degree v = 3 → φ v ∈ U := fun v hv => by
    rw [mU]; simp only [φ]; split_ifs with k
    · exact fun k' => h.ne v hv (mun (p1 v hv k) (p2 v hv k'))
    · exact k
  have φg : ∀ v, φ v = g v ∨ φ v = g' v := fun v => by simp only [φ]; split_ifs; exacts [Or.inr rfl, Or.inl rfl]
  have pen : ∀ v v' p, Γ.degree v = 3 → Γ.degree v' = 3 → (p = g v ∨ p = g' v) → (p = g v' ∨ p = g' v') → v = v' := fun v v' p hv hv' a b => by
    have a1 : Γ.Adj v p ∧ Γ.degree p = 1 := by rcases a with rfl | rfl; exacts [h.one v hv, h.two v hv]
    have b1 : Γ.Adj v' p := by rcases b with rfl | rfl; exacts [(h.one v' hv').1, (h.two v' hv').1]
    exact one_nbr a1.2 a1.1 b1
  let O := {c : (Γ.induce (Left Γ g g')).ConnectedComponent // Nat.card c.supp % 2 = 1}
  -- what an odd component has
  have ex : ∀ c : O, ∃ u : Left Γ g g', (Γ.induce (Left Γ g g')).connectedComponentMk u = c.1 ∧ (¬cov u.1 ∨ ∃ v, Γ.degree v = 3 ∧ mate u.1 v) := fun c => by
    by_contra no
    push Not at no
    let Q : Finset (W × W) := P.filter fun e => ∃ h : e.1 ∈ Left Γ g g', (Γ.induce (Left Γ g g')).connectedComponentMk ⟨e.1, h⟩ = c.1
    have stay : ∀ (u : Left Γ g g') z, (Γ.induce (Left Γ g g')).connectedComponentMk u = c.1 → mate u.1 z → ∃ h : z ∈ Left Γ g g', (Γ.induce (Left Γ g g')).connectedComponentMk ⟨z, h⟩ = c.1 := fun u z hu m => by
      have zL : z ∈ Left Γ g g' := mem_left.2 fun v hv => by
        refine ⟨fun k => (no u hu).2 v hv (k ▸ m), fun k => ?_, fun k => ?_⟩
        · exact (mem_left.1 u.2 v hv).1 (one_nbr (h.one v hv).2 (h.one v hv).1 (k ▸ mad m))
        · exact (mem_left.1 u.2 v hv).1 (one_nbr (h.two v hv).2 (h.two v hv).1 (k ▸ mad m))
      refine ⟨zL, Eq.trans ?_ hu⟩
      exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (show (Γ.induce (Left Γ g g')).Adj u ⟨z, zL⟩ from mad m)).symm
    have e : (univ.filter fun w => ∃ h : w ∈ Left Γ g g', (Γ.induce (Left Γ g g')).connectedComponentMk ⟨w, h⟩ = c.1) = Q.biUnion fun e => {e.1, e.2} := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_insert, mem_singleton, Q]
      constructor
      · rintro ⟨wL, hw⟩
        have cw := (no ⟨w, wL⟩ hw).1
        obtain ⟨e, he, k⟩ := cw
        rcases k with rfl | rfl
        · exact ⟨e, ⟨he, wL, hw⟩, Or.inl rfl⟩
        · exact ⟨e, ⟨he, stay ⟨e.2, wL⟩ e.1 hw ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩⟩, Or.inr rfl⟩
      · rintro ⟨e, ⟨he, eL, hw⟩, rfl | rfl⟩
        · exact ⟨eL, hw⟩
        · exact stay ⟨e.1, eL⟩ e.2 hw ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
    have cc : Nat.card c.1.supp = #(univ.filter fun w => ∃ h : w ∈ Left Γ g g', (Γ.induce (Left Γ g g')).connectedComponentMk ⟨w, h⟩ = c.1) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine card_bij (fun w _ => w.1) (fun w hw => ?_) (fun _ _ _ _ k => Subtype.ext k) fun w hw => ?_
      · exact mem_filter.2 ⟨mem_univ _, w.2, (mem_filter.1 hw).2⟩
      · obtain ⟨-, wL, hw⟩ := mem_filter.1 hw
        exact ⟨⟨w, wL⟩, mem_filter.2 ⟨mem_univ _, hw⟩, rfl⟩
    have := c.2
    rw [cc, e, card_biUnion fun e he f hf n => Finset.disjoint_left.2 fun w h1 h2 => n (dP e (mem_filter.1 he).1 f (mem_filter.1 hf).1 w (by simpa using h1) (by simpa using h2)),
      sum_const_nat fun e he => card_pair (hP e (mem_filter.1 he).1).ne] at this
    omega
  have exχ : ∀ c : O, ∃ w ∈ U, (∃ k : w ∈ Left Γ g g', (Γ.induce (Left Γ g g')).connectedComponentMk ⟨w, k⟩ = c.1) ∨
      ∃ v, Γ.degree v = 3 ∧ w = g' v ∧ φ v = g v ∧ ∃ u : Left Γ g g', (Γ.induce (Left Γ g g')).connectedComponentMk u = c.1 ∧ mate v u.1 := fun c => by
    obtain ⟨u, hu, k | ⟨v, hv, m⟩⟩ := ex c
    · exact ⟨u.1, (mU _).2 k, Or.inl ⟨u.2, hu⟩⟩
    · have n1 : ¬cov (g v) := fun k => (mem_left.1 u.2 v hv).2.1 (mun (p1 v hv k) (msy m))
      have n2 : ¬cov (g' v) := fun k => (mem_left.1 u.2 v hv).2.2 (mun (p2 v hv k) (msy m))
      exact ⟨g' v, (mU _).2 n2, Or.inr ⟨v, hv, rfl, by simp only [φ]; rw [if_neg n1], u, hu, msy m⟩⟩
  choose χ χU χc using exχ
  have gone : ∀ v p, Γ.degree v = 3 → (p = g v ∨ p = g' v) → p ∉ Left Γ g g' := fun v p hv k q => by
    have := mem_left.1 q v hv
    rcases k with k | k; exacts [this.2.1 k.symm, this.2.2 k.symm]
  have χi : Function.Injective χ := fun c d k => by
    rcases χc c with ⟨a, ha⟩ | ⟨v, hv, e, -, u, hu, m⟩ <;> rcases χc d with ⟨b, hb⟩ | ⟨v', hv', e', -, u', hu', m'⟩
    · refine Subtype.ext (ha.symm.trans (Eq.trans ?_ hb)); congr 1; exact Subtype.ext k
    · exact absurd (k ▸ a) (gone v' _ hv' (Or.inr e'))
    · exact absurd (k.symm ▸ b) (gone v _ hv (Or.inr e))
    · obtain rfl := pen v v' _ hv hv' (Or.inr e) (Or.inr (k.trans e'))
      exact Subtype.ext (hu.symm.trans (Eq.trans (by congr 1; exact Subtype.ext (mun m m')) hu'))
  have φi : Set.InjOn φ (univ.filter fun v => Γ.degree v = 3 : Finset W) := fun v hv v' hv' k => by
    have hv := (mem_filter.1 (mem_coe.1 hv)).2; have hv' := (mem_filter.1 (mem_coe.1 hv')).2
    exact pen v v' _ hv hv' (φg v) (by rw [show φ v = φ v' from k]; exact φg v')
  have dj : Disjoint ((univ.filter fun v => Γ.degree v = 3).image φ) (univ.image χ) := Finset.disjoint_left.2 fun w h1 h2 => by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 h1
    obtain ⟨c, -, k⟩ := mem_image.1 h2
    have hv := (mem_filter.1 hv).2
    rcases χc c with ⟨a, -⟩ | ⟨v', hv', e, φv, -⟩
    · exact gone v _ hv (φg v) (k ▸ a)
    · obtain rfl := pen v v' _ hv hv' (φg v) (Or.inr (k.symm.trans e))
      exact h.ne v hv (φv.symm.trans (k.symm.trans e))
  have le := card_le_card (show (univ.filter fun v => Γ.degree v = 3).image φ ∪ univ.image χ ⊆ U from union_subset (fun w hw => by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hw; exact φU v (mem_filter.1 hv).2) fun w hw => by obtain ⟨c, -, rfl⟩ := mem_image.1 hw; exact χU c)
  rw [card_union_of_disjoint dj, card_image_of_injOn φi, card_image_of_injective _ χi, card_univ] at le
  have : odd Γ g g' = Fintype.card O := Nat.card_eq_fintype_card
  omega

end

end SharedPerpendiculars
