import BasisGraph.Place

/-! # The two reductions (section 2) -/

open Finset
open scoped Classical

namespace BasisGraph

variable {B R : Type*} [Fintype B] [Fintype R] {t : B → Finset R}

/-! ### Deleting loose bases -/

theorem label_step (three : ∀ b, #(t b) = 3) {T : Finset B} {b : B} (l : Loose t T b) {f : R → Fin 3} (h : Labelled t (T.erase b) f) : ∃ g, Labelled t T g := by
  obtain ⟨r, a, c, ra, rc, ac, tb, na, nc⟩ := loose_split three l
  obtain ⟨i, j, i1, j1, ij⟩ : ∃ i j : Fin 3, i ≠ f r ∧ j ≠ f r ∧ i ≠ j := by generalize f r = k; revert k; decide
  let g : R → Fin 3 := fun s => if s = a then i else if s = c then j else f s
  have gO : ∀ s, s ≠ a → s ≠ c → g s = f s := fun s h1 h2 => by simp [g, h1, h2]
  have ga : g a = i := by simp [g]
  have gc : g c = j := by simp [g, ac.symm]
  refine ⟨g, fun d hd => ?_⟩
  by_cases e : d = b
  · subst e; rw [tb]
    have gr := gO r ra rc
    intro x hx y hy k
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp only [gr, ga, gc] at k <;> first | rfl | exact absurd k (by tauto)
  · have hd' := mem_erase.2 ⟨e, hd⟩
    have k : ∀ s ∈ t d, g s = f s := fun s hs => gO s (fun e => na (e ▸ mem_cov.2 ⟨d, hd', hs⟩)) fun e => nc (e ▸ mem_cov.2 ⟨d, hd', hs⟩)
    intro x hx y hy q; rw [k x hx, k y hy] at q; exact h d hd' hx hy q

/-- **Peeling does not change whether there is a proper labelling with three labels.** -/
theorem peel_label (three : ∀ b, #(t b) = 3) {T T' : Finset B} (p : Peel t T T') : (∃ f, Labelled t T f) ↔ ∃ f, Labelled t T' f := by
  induction p with
  | refl => rfl
  | step b l _ ih => rw [← ih]; exact ⟨fun ⟨f, hf⟩ => ⟨f, fun d hd => hf d (mem_of_mem_erase hd)⟩, fun ⟨f, hf⟩ => label_step three l hf⟩

/-- **The change of `3T - N`**: one less if the base has an old ray, no change if it has none. -/
theorem step_c (three : ∀ b, #(t b) = 3) {T : Finset B} {b : B} (l : Loose t T b) :
    (#(cov t T) = #(cov t (T.erase b)) + 2 ∧ (∃ r ∈ t b, r ∈ cov t (T.erase b))) ∨ (#(cov t T) = #(cov t (T.erase b)) + 3 ∧ ∀ r ∈ t b, r ∉ cov t (T.erase b)) := by
  have u : cov t T = cov t (T.erase b) ∪ t b := by
    ext s; rw [mem_union, mem_cov, mem_cov]
    constructor
    · rintro ⟨d, hd, k⟩; by_cases e : d = b
      · exact Or.inr (e ▸ k)
      · exact Or.inl ⟨d, mem_erase.2 ⟨e, hd⟩, k⟩
    · rintro (⟨d, hd, k⟩ | k)
      · exact ⟨d, mem_of_mem_erase hd, k⟩
      · exact ⟨b, l.1, k⟩
  have c := card_union_add_card_inter (cov t (T.erase b)) (t b)
  have l2 := l.2
  have s := card_filter_add_card_filter_not (s := t b) (fun r => r ∈ cov t (T.erase b))
  have i : cov t (T.erase b) ∩ t b = {r ∈ t b | r ∈ cov t (T.erase b)} := by ext; simp [and_comm]
  rw [← u, i, three] at c
  rw [three] at s
  rcases Nat.eq_zero_or_pos (#{r ∈ t b | r ∈ cov t (T.erase b)}) with z | z
  · exact Or.inr ⟨by omega, fun r hr k => by rw [card_eq_zero] at z; exact notMem_empty r (z ▸ mem_filter.2 ⟨hr, k⟩)⟩
  · obtain ⟨r, hr⟩ := card_pos.1 z
    exact Or.inl ⟨by omega, r, (mem_filter.1 hr).1, (mem_filter.1 hr).2⟩

/-! ### The bipartite graph -/

/-- Every base has at most three shared rays, and one private ray for each that is missing. -/
theorem degrees (h : Str t) (b : B) : #{r ∈ t b | 2 ≤ #(star t r)} + #(priv t b) = 3 := by
  rw [priv_eq h, card_filter_add_card_filter_not, h.three]

/-- When no base can be deleted, every base has at least two shared rays. -/
theorem min_degree (h : Str t) {b : B} (n : ¬Loose t univ b) : 2 ≤ #{r ∈ t b | 2 ≤ #(star t r)} := by
  have e : ({r ∈ t b | r ∉ cov t (univ.erase b)} : Finset R) = priv t b := by
    ext r; simp only [priv, mem_filter, and_congr_right_iff]
    intro hr
    constructor
    · intro k; ext d; rw [mem_star, mem_singleton]
      exact ⟨fun hd => by by_contra c; exact k (mem_cov.2 ⟨d, mem_erase.2 ⟨c, mem_univ _⟩, hd⟩), fun e => e ▸ hr⟩
    · intro k c; obtain ⟨d, hd, q⟩ := mem_cov.1 c
      have := mem_star.2 q; rw [k, mem_singleton] at this; exact ne_of_mem_erase hd this
  have := degrees h b
  unfold Loose at n; rw [e] at n
  by_contra c; exact n ⟨mem_univ _, by omega⟩

theorem no_two (h : Str t) {a b : B} {r s : R} (ab : a ≠ b) (rs : r ≠ s) (h1 : r ∈ t a) (h2 : r ∈ t b) (h3 : s ∈ t b) (h4 : s ∈ t a) : False :=
  rs (h.once a b ab r s h1 h2 h4 h3)

theorem no_three (h : Str t) {a b c : B} {p q r : R} (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) (pq : p ≠ q) (pa : p ∈ t a) (pb : p ∈ t b) (qb : q ∈ t b) (qc : q ∈ t c)
    (rc : r ∈ t c) (ra : r ∈ t a) : False :=
  pq (h.once b c bc p q pb (triangle h ab bc ca pa pb qb qc rc ra) qb qc)

theorem no_four (h : Str t) {a b c d : B} {p q r s : R} (ab : a ≠ b) (bc : b ≠ c) (cd : c ≠ d) (da : d ≠ a) (ac : a ≠ c) (bd : b ≠ d) (pq : p ≠ q)
    (pa : p ∈ t a) (pb : p ∈ t b) (qb : q ∈ t b) (qc : q ∈ t c) (rc : r ∈ t c) (rd : r ∈ t d) (sd : s ∈ t d) (sa : s ∈ t a) : False := by
  obtain ⟨z, za, zb, zc, -⟩ := four h ⟨ab, p, pa, pb⟩ ⟨bc, q, qb, qc⟩ ⟨cd, r, rc, rd⟩ ⟨da, s, sd, sa⟩ ac bd
  exact pq ((h.once a b ab p z pa pb za zb).trans (h.once b c bc z q zb zc qb qc))

theorem inl_next {b : B} {y : B ⊕ {r : R // 2 ≤ #(star t r)}} (h : (Inc t).Adj (.inl b) y) : ∃ r, y = .inr r ∧ r.1 ∈ t b := by
  cases y with
  | inl c => exact h.elim
  | inr r => exact ⟨r, rfl, h⟩
theorem inr_next {r : {r : R // 2 ≤ #(star t r)}} {y : B ⊕ {r : R // 2 ≤ #(star t r)}} (h : (Inc t).Adj (.inr r) y) : ∃ b, y = .inl b ∧ r.1 ∈ t b := by
  cases y with
  | inl b => exact ⟨b, rfl, h⟩
  | inr r => exact h.elim

/-- **The girth of the bipartite graph of bases and shared rays is at least ten.** -/
theorem girth (h : Str t) : 10 ≤ (Inc t).egirth := by
  rw [SimpleGraph.le_egirth]
  intro v w hw
  by_contra k
  have len : w.length < 10 := by by_contra c; exact k (by exact_mod_cast not_lt.1 c)
  have l3 := hw.three_le_length
  have v0 : w.getVert 0 = v := w.getVert_zero
  have vn : w.getVert w.length = v := w.getVert_length
  have adj : ∀ i, i < w.length → (Inc t).Adj (w.getVert i) (w.getVert (i + 1)) := fun i hi => w.adj_getVert_succ hi
  have inj : ∀ i j, i < w.length → j < w.length → w.getVert i = w.getVert j → i = j := fun i j hi hj e =>
    hw.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega) (by simp only [Set.mem_ofPred_eq]; omega) e
  generalize w.length = n at *
  generalize w.getVert = f at *
  have even : ∀ i, i ≤ n → (f i).isLeft = (v.isLeft ^^ decide (i % 2 = 1)) := by
    intro i; induction i with
    | zero => intro _; rw [v0]; simp
    | succ i ih =>
      intro hi
      have a := adj i (by omega); have q := ih (by omega)
      have s : (f (i + 1)).isLeft = !(f i).isLeft := by
        cases e : f i with
        | inl b => rw [e] at a; obtain ⟨r, e', -⟩ := inl_next a; rw [e']; rfl
        | inr r => rw [e] at a; obtain ⟨b, e', -⟩ := inr_next a; rw [e']; rfl
      rw [s, q]
      rcases Nat.mod_two_eq_zero_or_one i with m | m
      · have : (i + 1) % 2 = 1 := by omega
        simp [m, this]
      · have : (i + 1) % 2 = 0 := by omega
        simp [m, this]
  have n2 : n % 2 = 0 := by
    have := even n le_rfl; rw [vn] at this
    by_contra c; have c : n % 2 = 1 := by omega
    rw [c] at this; cases v <;> simp at this
  have n0 : f n = f 0 := by rw [vn, v0]
  have cases3 : n = 4 ∨ n = 6 ∨ n = 8 := by omega
  rcases cases3 with rfl | rfl | rfl
  · have a0 := adj 0 (by omega); have a1 := adj 1 (by omega); have a2 := adj 2 (by omega); have a3 := adj 3 (by omega)
    have d1 := inj 0 2 (by omega) (by omega); have d2 := inj 1 3 (by omega) (by omega)
    rw [show 3 + 1 = 4 from rfl, n0] at a3
    norm_num at a0 a1 a2 d1 d2
    cases e0 : f 0 with
    | inl b0 =>
      rw [e0] at a0 a3 d1; obtain ⟨r1, e1, i1⟩ := inl_next a0
      rw [e1] at a1 d2; obtain ⟨b2, e2, i2⟩ := inr_next a1
      rw [e2] at a2 d1; obtain ⟨r3, e3, i3⟩ := inl_next a2
      rw [e3] at a3 d2
      exact no_two h (fun e => d1 (by rw [e])) (fun e => d2 (by rw [Subtype.ext e])) i1 i2 i3 a3
    | inr r0 =>
      rw [e0] at a0 a3 d1; obtain ⟨b1, e1, i1⟩ := inr_next a0
      rw [e1] at a1 d2; obtain ⟨r2, e2, i2⟩ := inl_next a1
      rw [e2] at a2 d1; obtain ⟨b3, e3, i3⟩ := inr_next a2
      rw [e3] at a3 d2
      exact no_two h (fun e => d2 (by rw [e])) (fun e => d1 (by rw [Subtype.ext e])) i1 a3 i3 i2
  · have a0 := adj 0 (by omega); have a1 := adj 1 (by omega); have a2 := adj 2 (by omega); have a3 := adj 3 (by omega); have a4 := adj 4 (by omega); have a5 := adj 5 (by omega)
    have d1 := inj 0 2 (by omega) (by omega); have d2 := inj 2 4 (by omega) (by omega); have d3 := inj 4 0 (by omega) (by omega)
    have d4 := inj 1 3 (by omega) (by omega); have d5 := inj 3 5 (by omega) (by omega); have d6 := inj 5 1 (by omega) (by omega)
    rw [show 5 + 1 = 6 from rfl, n0] at a5
    norm_num at a0 a1 a2 a3 a4 d1 d2 d3 d4 d5 d6
    cases e0 : f 0 with
    | inl b0 =>
      rw [e0] at a0 a5 d1 d3; obtain ⟨r1, e1, i1⟩ := inl_next a0
      rw [e1] at a1 d4; obtain ⟨b2, e2, i2⟩ := inr_next a1
      rw [e2] at a2 d1 d2; obtain ⟨r3, e3, i3⟩ := inl_next a2
      rw [e3] at a3 d4; obtain ⟨b4, e4, i4⟩ := inr_next a3
      rw [e4] at a4 d2 d3; obtain ⟨r5, e5, i5⟩ := inl_next a4
      rw [e5] at a5
      exact no_three h (fun e => d1 (by rw [e])) (fun e => d2 (by rw [e])) (fun e => d3 (by rw [e])) (fun e => d4 (by rw [Subtype.ext e])) i1 i2 i3 i4 i5 a5
    | inr r0 =>
      rw [e0] at a0 a5 d1; obtain ⟨b1, e1, i1⟩ := inr_next a0
      rw [e1] at a1 d4 d6; obtain ⟨r2, e2, i2⟩ := inl_next a1
      rw [e2] at a2 d1 d2; obtain ⟨b3, e3, i3⟩ := inr_next a2
      rw [e3] at a3 d4 d5; obtain ⟨r4, e4, i4⟩ := inl_next a3
      rw [e4] at a4 d2; obtain ⟨b5, e5, i5⟩ := inr_next a4
      rw [e5] at a5 d5 d6
      exact no_three h (fun e => d4 (by rw [e])) (fun e => d5 (by rw [e])) (fun e => d6 (by rw [e])) (fun e => d2 (by rw [Subtype.ext e])) i2 i3 i4 i5 a5 i1
  · have a0 := adj 0 (by omega); have a1 := adj 1 (by omega); have a2 := adj 2 (by omega); have a3 := adj 3 (by omega)
    have a4 := adj 4 (by omega); have a5 := adj 5 (by omega); have a6 := adj 6 (by omega); have a7 := adj 7 (by omega)
    have d1 := inj 0 2 (by omega) (by omega); have d2 := inj 2 4 (by omega) (by omega); have d3 := inj 4 6 (by omega) (by omega); have d4 := inj 6 0 (by omega) (by omega)
    have d5 := inj 0 4 (by omega) (by omega); have d6 := inj 2 6 (by omega) (by omega)
    have c1 := inj 1 3 (by omega) (by omega); have c2 := inj 3 5 (by omega) (by omega); have c3 := inj 5 7 (by omega) (by omega); have c4 := inj 7 1 (by omega) (by omega)
    have c5 := inj 1 5 (by omega) (by omega); have c6 := inj 3 7 (by omega) (by omega)
    rw [show 7 + 1 = 8 from rfl, n0] at a7
    norm_num at a0 a1 a2 a3 a4 a5 a6 d1 d2 d3 d4 d5 d6 c1 c2 c3 c4 c5 c6
    cases e0 : f 0 with
    | inl b0 =>
      rw [e0] at a0 a7 d1 d4 d5; obtain ⟨r1, e1, i1⟩ := inl_next a0
      rw [e1] at a1 c1; obtain ⟨b2, e2, i2⟩ := inr_next a1
      rw [e2] at a2 d1 d2 d6; obtain ⟨r3, e3, i3⟩ := inl_next a2
      rw [e3] at a3 c1; obtain ⟨b4, e4, i4⟩ := inr_next a3
      rw [e4] at a4 d2 d3 d5; obtain ⟨r5, e5, i5⟩ := inl_next a4
      rw [e5] at a5; obtain ⟨b6, e6, i6⟩ := inr_next a5
      rw [e6] at a6 d3 d4 d6; obtain ⟨r7, e7, i7⟩ := inl_next a6
      rw [e7] at a7
      exact no_four h (fun e => d1 (by rw [e])) (fun e => d2 (by rw [e])) (fun e => d3 (by rw [e])) (fun e => d4 (by rw [e])) (fun e => d5 (by rw [e])) (fun e => d6 (by rw [e]))
        (fun e => c1 (by rw [Subtype.ext e])) i1 i2 i3 i4 i5 i6 i7 a7
    | inr r0 =>
      rw [e0] at a0 a7; obtain ⟨b1, e1, i1⟩ := inr_next a0
      rw [e1] at a1 c1 c4 c5; obtain ⟨r2, e2, i2⟩ := inl_next a1
      rw [e2] at a2 d2; obtain ⟨b3, e3, i3⟩ := inr_next a2
      rw [e3] at a3 c1 c2 c6; obtain ⟨r4, e4, i4⟩ := inl_next a3
      rw [e4] at a4 d2; obtain ⟨b5, e5, i5⟩ := inr_next a4
      rw [e5] at a5 c2 c3 c5; obtain ⟨r6, e6, i6⟩ := inl_next a5
      rw [e6] at a6; obtain ⟨b7, e7, i7⟩ := inr_next a6
      rw [e7] at a7 c3 c4 c6
      exact no_four h (fun e => c1 (by rw [e])) (fun e => c2 (by rw [e])) (fun e => c3 (by rw [e])) (fun e => c4 (by rw [e])) (fun e => c5 (by rw [e])) (fun e => c6 (by rw [e]))
        (fun e => d2 (by rw [Subtype.ext e])) i2 i3 i4 i5 i6 i7 a7 i1

/-! ### The 3-core -/

/-- **A graph has a proper labelling with three labels exactly when its 3-core has one.** -/
theorem core_color {V : Type*} [Fintype V] (K : SimpleGraph V) : (∃ f : V → Fin 3, ∀ v w, K.Adj v w → f v ≠ f w) ↔ ∃ f : V → Fin 3, ∀ v ∈ core K, ∀ w ∈ core K, K.Adj v w → f v ≠ f w := by
  refine ⟨fun ⟨f, hf⟩ => ⟨f, fun v _ w _ => hf v w⟩, fun ⟨f, hf⟩ => ?_⟩
  have main : ∀ n, ∀ W : Finset V, #W = n → (∀ v ∈ core K, v ∈ W) → ∃ g : V → Fin 3, ∀ v ∈ W, ∀ w ∈ W, K.Adj v w → g v ≠ g w := by
    intro n; induction n with
    | zero => intro W c _; rw [card_eq_zero] at c; subst c; exact ⟨f, fun v hv => absurd hv (notMem_empty v)⟩
    | succ n ih =>
      intro W c sub
      by_cases e : ∀ v ∈ W, v ∈ core K
      · exact ⟨f, fun v hv w hw => hf v (e v hv) w (e w hw)⟩
      obtain ⟨v, hv, d⟩ : ∃ v ∈ W, #{z ∈ W | K.Adj v z} ≤ 2 := by
        by_contra k; push Not at k
        refine e fun v hv => ⟨(W : Set V), hv, fun w hw => ?_⟩
        obtain ⟨s, hs, c3⟩ := exists_subset_card_eq (show 3 ≤ _ from k w hw)
        exact ⟨s, c3, fun z hz => by have := mem_filter.1 (hs hz); exact ⟨this.1, this.2⟩⟩
      have nv : v ∉ core K := by
        rintro ⟨X, hX, k⟩
        obtain ⟨s, c3, hs⟩ := k v hX
        have : s ⊆ ({z ∈ W | K.Adj v z} : Finset V) := fun z hz => mem_filter.2 ⟨sub z ⟨X, (hs z hz).1, k⟩, (hs z hz).2⟩
        have := card_le_card this; omega
      obtain ⟨g, hg⟩ := ih (W.erase v) (by rw [card_erase_of_mem hv, c]; rfl) fun z hz => mem_erase.2 ⟨fun e => nv (e ▸ hz), sub z hz⟩
      obtain ⟨i, hi⟩ : ∃ i : Fin 3, i ∉ ({z ∈ W | K.Adj v z} : Finset V).image g := by
        by_contra k; push Not at k
        have := card_le_card (show (univ : Finset (Fin 3)) ⊆ _ from fun i _ => k i)
        have := this.trans card_image_le; rw [card_univ, Fintype.card_fin] at this; omega
      refine ⟨fun z => if z = v then i else g z, fun a ha b hb ab => ?_⟩
      by_cases av : a = v <;> by_cases bv : b = v
      · subst av; subst bv; exact absurd ab (K.loopless.irrefl _)
      · subst av; simp only [if_true, if_neg bv]
        exact fun e => hi (mem_image.2 ⟨b, mem_filter.2 ⟨hb, ab⟩, e.symm⟩)
      · subst bv; simp only [if_true, if_neg av]
        exact fun e => hi (mem_image.2 ⟨a, mem_filter.2 ⟨ha, ab.symm⟩, e⟩)
      · simp only [if_neg av, if_neg bv]; exact hg a (mem_erase.2 ⟨av, ha⟩) b (mem_erase.2 ⟨bv, hb⟩) ab
  obtain ⟨g, hg⟩ := main _ univ rfl fun v _ => mem_univ v
  exact ⟨g, fun v w => hg v (mem_univ v) w (mem_univ w)⟩

/-- A private ray is not in the 3-core of `G`. -/
theorem priv_core (h : Str t) {r : R} {b : B} (hr : r ∈ priv t b) : r ∉ core (G t) := by
  obtain ⟨rb, sr⟩ := mem_filter.1 hr
  rintro ⟨W, hW, k⟩
  obtain ⟨s, c3, hs⟩ := k r hW
  have : s ⊆ (t b).erase r := fun z hz => by
    obtain ⟨-, n, d, h1, h2⟩ := hs z hz
    have := mem_star.2 h1; rw [sr, mem_singleton] at this
    exact mem_erase.2 ⟨n.symm, this ▸ h2⟩
  have := card_le_card this; rw [card_erase_of_mem rb, h.three] at this; omega

end BasisGraph
