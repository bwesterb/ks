import RigidFifteen.PairGeo

/-! # No two disjoint small failures through 31 rays (math-model 049zzg, sections 2 and 3) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares
open SevenAndThree (RealRays NoSquare)

namespace RigidFifteen

variable {W : Type} {t : ℝ} {y : W → E} {U U' : E ≃ₗᵢ[ℝ] E} {f g : ℕ → W} {S S' : Finset W}

theorem loose_free (l : Fin 15) (hl : l.val ∈ looseL) (i : Fin 15) (li : l ≠ i) (o1 : form (ptB l) (ptB i) = 0) (j : Fin 15) (lj : l ≠ j) (o2 : form (ptB l) (ptB j) = 0) (ij : i ≠ j) : form (ptB i) (ptB j) ≠ 0 := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 loose_free' l hl) i (List.mem_range.2 i.2)) j (List.mem_range.2 j.2)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  exacts [absurd (Fin.ext h) li, absurd (Fin.ext h) lj, absurd (Fin.ext h) ij, absurd o1 h, absurd o2 h, h]

theorem loose_lt {l : ℕ} (h : l ∈ looseL) : l < 15 := (by decide : ∀ l ∈ looseL, l < 15) l h
theorem body_lt {l : ℕ} (h : l ∈ bodyL) : l < 13 := (by decide : ∀ l ∈ bodyL, l < 13) l h
theorem termB_lt {l m : ℕ} (hl : l ∈ looseL) (h : m ∈ termB l) : 15 ≤ m ∧ m < 30 := (by decide : ∀ l ∈ looseL, ∀ m ∈ termB l, 15 ≤ m ∧ m < 30) l hl m h
theorem termY_lt {l m : ℕ} (hl : l ∈ bodyL) (h : m ∈ termY l) : 13 ≤ m ∧ m < 25 := (by decide : ∀ l ∈ bodyL, ∀ m ∈ termY l, 13 ≤ m ∧ m < 25) l hl m h

theorem ne_fin {n i j : ℕ} {hi : i < n} {hj : j < n} (h : i ≠ j) : (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ := fun e => h (Fin.val_eq_of_eq e)

/-- A loose label of the fifteen with a base inside the two copies. -/
theorem candB (ht : IsRoot t) (hy : RealRays y) {n' N' : ℕ} {P' : ℕ → E} (le : n' ≤ N') (A : At y 15 (PB t) U f S) (A' : At y n' P' U' g S') (s' : Sys n' N' P') (d : Disjoint S S') {l : ℕ} (hl : l ∈ looseL) {a b : W}
    (ha : a ∈ S ∨ a ∈ S') (hb : b ∈ S ∨ b ∈ S') (h1 : (orthGraph y).Adj (f l) a) (h2 : (orthGraph y).Adj (f l) b) (h3 : (orthGraph y).Adj a b) :
    ∃ c ∈ cands termB n' N' l, c.1 = l ∧ c.2.1 < 30 ∧ c.2.2 < N' ∧ Same (U (PB t c.2.1)) (U' (P' c.2.2)) := by
  have l15 := loose_lt hl
  rcases coincide hy A A' (sysB ht) s' d l15 ha hb h1 h2 h3 (fun i hi j hj li lj ij o1 o2 o3 => loose_free ⟨l, l15⟩ hl ⟨i, hi⟩ (ne_fin li) ((perpB ht).1 o1) ⟨j, hj⟩ (ne_fin lj) ((perpB ht).1 o2) (ne_fin ij) ((perpB ht).1 o3)) with
    ⟨j, hj, lj, o, m, hm, m1, m2, q, hq, k⟩ | ⟨e, e1, e2, k⟩
  · have := termB_all ⟨l, l15⟩ hl ⟨j, hj⟩ (ne_fin lj) ((perpB ht).1 o) ⟨m, hm⟩ ((perpB ht).1 m1) ((perpB ht).1 m2)
    exact ⟨(l, m, q), List.mem_append_left _ (List.mem_flatMap.2 ⟨m, this, List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩⟩), rfl, hm, lt_of_lt_of_le hq le, k⟩
  · exact ⟨(l, l, e), List.mem_append_right _ (List.mem_map.2 ⟨e, List.mem_range'_1.2 ⟨e1, by omega⟩, rfl⟩), rfl, by show l < 30; omega, e2, k⟩

/-- A body diagonal with a base inside the two copies. -/
theorem candY (ht : IsRoot t) (hy : RealRays y) (A : At y 15 (PB t) U f S) (A' : At y 13 PY U' g S') (d : Disjoint S S') {l : ℕ} (hl : l ∈ bodyL) {a b : W}
    (ha : a ∈ S' ∨ a ∈ S) (hb : b ∈ S' ∨ b ∈ S) (h1 : (orthGraph y).Adj (g l) a) (h2 : (orthGraph y).Adj (g l) b) (h3 : (orthGraph y).Adj a b) :
    ∃ c ∈ candsY l, c.1 = l ∧ c.2.1 < 30 ∧ c.2.2 < 25 ∧ c.2.2 ∈ l :: termY l ∧ Same (U (PB t c.2.1)) (U' (PY c.2.2)) := by
  have l13 := body_lt hl
  rcases coincide hy A' A sysY (sysB ht) d.symm l13 ha hb h1 h2 h3 (fun i hi j hj li lj ij o1 o2 o3 => body_free ⟨l, l13⟩ hl ⟨i, hi⟩ (ne_fin li) (perpY.1 o1) ⟨j, hj⟩ (ne_fin lj) (perpY.1 o2) (ne_fin ij) (perpY.1 o3)) with
    ⟨j, hj, lj, o, m, hm, m1, m2, q, hq, k⟩ | ⟨e, e1, e2, k⟩
  · have := termY_all ⟨l, l13⟩ hl ⟨j, hj⟩ (ne_fin lj) (perpY.1 o) ⟨m, hm⟩ (perpY.1 m1) (perpY.1 m2)
    exact ⟨(l, q, m), List.mem_map.2 ⟨(l, m, q), List.mem_append_left _ (List.mem_flatMap.2 ⟨m, this, List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩⟩), rfl⟩, rfl, by show q < 30; omega, hm, List.mem_cons_of_mem _ this, k.symm⟩
  · exact ⟨(l, e, l), List.mem_map.2 ⟨(l, l, e), List.mem_append_right _ (List.mem_map.2 ⟨e, List.mem_range'_1.2 ⟨e1, by omega⟩, rfl⟩), rfl⟩, rfl, e2, by show l < 25; omega, List.mem_cons_self, k.symm⟩

open Classical in
/-- The rays of neither copy. -/
noncomputable def rest [Fintype W] (S S' : Finset W) : Finset W := Finset.univ \ (S ∪ S')

theorem mem_rest [Fintype W] {w : W} : w ∈ rest S S' ↔ w ∉ S ∧ w ∉ S' := by simp [rest]

theorem old_or [Fintype W] {w : W} (h : w ∉ rest S S') : w ∈ S ∨ w ∈ S' := by
  rw [mem_rest] at h; tauto

theorem At.card {n N : ℕ} {P : ℕ → E} (A : At y n P U f S) (s : Sys n N P) : S.card = n := by
  classical
  have : S = (Finset.range n).image f := by
    ext w; rw [Finset.mem_image]
    exact ⟨fun h => by obtain ⟨i, hi, e⟩ := A.surj w h; exact ⟨i, Finset.mem_range.2 hi, e⟩, by rintro ⟨i, hi, rfl⟩; exact A.mem i (Finset.mem_range.1 hi)⟩
  rw [this, Finset.card_image_of_injOn fun i hi j hj e => A.inj s (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) e, Finset.card_range]

theorem rest_card [Fintype W] (d : Disjoint S S') : (rest S S').card = Fintype.card W - (S.card + S'.card) := by
  classical
  rw [rest, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_union_of_disjoint d]

/-! ### Two cubic fifteens -/

/-- **049zzg, section 3: no family of at most 31 rays contains two disjoint copies of the rigid fifteen, if the six loose labels of ONE of them lie in bases.** -/
theorem no_two_fifteens [Fintype W] (ht : IsRoot t) (hy : RealRays y) (hn : Fintype.card W ≤ 31) (A : At y 15 (PB t) U f S) (A' : At y 15 (PB t) U' g S') (d : Disjoint S S')
    (cov : ∀ l ∈ looseL, InBase (orthGraph y) (f l)) : False := by
  classical
  have : Nonempty W := ⟨f 0⟩
  have sB := sysB ht
  have cN : (rest S S').card ≤ 1 := by rw [rest_card d, A.card sB, A'.card sB]; omega
  let nw : ℕ → Prop := fun l => ∃ n ∈ rest S S', (orthGraph y).Adj (f l) n
  have few : (looseL.filter fun l => decide (nw l)).length ≤ 2 := by
    by_contra k
    push Not at k
    have nd : (looseL.filter fun l => decide (nw l)).Nodup := List.Nodup.filter _ (by decide)
    have all : ∀ l ∈ looseL.filter fun l => decide (nw l), l < 15 ∧ nw l := fun l hl => by
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hl; exact ⟨loose_lt h1, by simpa using h2⟩
    rcases e : looseL.filter fun l => decide (nw l) with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
    · rw [e] at k; simp at k
    · rw [e] at k; simp at k
    · rw [e] at k; simp at k
    · rw [e] at nd all
      obtain ⟨a1, n, hn1, h1⟩ := all a (by simp)
      obtain ⟨b1, n', hn2, h2⟩ := all b (by simp)
      obtain ⟨c1, n'', hn3, h3⟩ := all c (by simp)
      obtain rfl := Finset.card_le_one.1 cN _ hn1 _ hn2
      obtain rfl := Finset.card_le_one.1 cN _ hn1 _ hn3
      simp only [List.nodup_cons, List.mem_cons, not_or] at nd
      exact A.two sB hy (mem_rest.1 hn1).1 a1 b1 c1 nd.1.1 nd.1.2.1 nd.2.1.1 h1.symm.2 h2.symm.2 h3.symm.2
  let sub := looseL.filter fun l => !decide (nw l)
  have len : 4 ≤ sub.length := by
    have := List.length_eq_length_filter_add (l := looseL) fun l => decide (nw l)
    have l6 : looseL.length = 6 := rfl
    change 4 ≤ (looseL.filter fun l => !decide (nw l)).length
    omega
  have C : ∀ l ∈ sub, ∃ c ∈ cands termB 15 30 l, c.1 = l ∧ c.2.1 < 30 ∧ c.2.2 < 30 ∧ Same (U (PB t c.2.1)) (U' (PB t c.2.2)) := fun l hl => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hl
    have h2 : ¬nw l := by simpa using h2
    obtain ⟨a, b, o1, o2, o3⟩ := cov l h1
    exact candB ht hy (by norm_num) A A' sB d h1 (old_or fun k => h2 ⟨a, k, o1⟩) (old_or fun k => h2 ⟨b, k, o2⟩) o1 o2 o3
  choose! c c1 c2 c3 c4 c5 using C
  have s4 : (sub.take 4).Sublist looseL := (List.take_sublist _ _).trans List.filter_sublist
  have := srch_sound c looseL 6 4 (cands termB 15 30) [] (sub.take 4) le_rfl s4 (by rw [List.length_take]; omega) (fun l hl => c1 l (List.mem_of_mem_take hl))
    (List.pairwise_of_forall_mem_list fun l hl l' hl' => by
      have m := List.mem_of_mem_take hl
      have m' := List.mem_of_mem_take hl'
      rw [compBB, beq_iff_eq]
      exact compat_BB ht (c3 l m) (c4 l m) (c3 l' m') (c4 l' m') ((c5 l m).compat (c5 l' m'))) searchBB
  exact absurd this (by simp)

/-! ### Yu–Oh and the cubic fifteen -/

theorem ncr_perp (ht : IsRoot t) (p q : Fin 3 → Z3) : ⟪vec t (ncr p q), vec t p⟫_ℝ = 0 ∧ ⟪vec t (ncr p q), vec t q⟫_ℝ = 0 := by
  constructor <;> rw [inner_vec ht] <;>
    simp only [form, ncr, crossZ, ev_add, ev_sub, ev_mul ht, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ev_t] <;> ring

theorem ncr_ne (ht : IsRoot t) {p q : Fin 3 → Z3} (p0 : vec t p ≠ 0) (np : ∀ r : ℝ, vec t q ≠ r • vec t p) : vec t (ncr p q) ≠ 0 := fun e => by
  have hc := cr_ne p0 np
  apply hc
  have z : ∀ k, ncr p q k = 0 := fun k => by
    by_contra k0
    exact vec_ne ht ⟨k, k0⟩ e
  have z0 := z 0
  have z1 := z 1
  have z2 := z 2
  simp only [ncr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at z0 z1 z2
  have tne : t ≠ 0 := ht.1.ne'
  have e0 := (ev_zero ht).2 z0
  have e1 := (ev_zero ht).2 z1
  have e2 := (ev_zero ht).2 z2
  rw [ev_mul ht, ev_t] at e0 e2
  have e0 := (mul_eq_zero.1 e0).resolve_left tne
  have e2 := (mul_eq_zero.1 e2).resolve_left tne
  simp only [crossZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ev_sub, ev_mul ht] at e0 e1 e2
  ext i; fin_cases i <;> simp [cr, vec]
  · linear_combination √t * e0
  · linear_combination e1
  · linear_combination √t * e2

/-- A squared cosine `w/36` is excluded by the check. -/
theorem nW_ne (ht : IsRoot t) {p q : Fin 3 → Z3} (p0 : vec t p ≠ 0) (q0 : vec t q ≠ 0) (h : nW p q = true) {k : ℕ} (hk : k ∈ wIds) : cosSq (vec t p) (vec t q) ≠ val t k := by
  intro e
  obtain ⟨w, hw, w1, w2⟩ := w_vals k hk
  have n := List.all_eq_true.1 h w hw
  simp only [bne_iff_ne] at n
  refine n ?_
  have k126 : k < 126 := (by decide : ∀ k ∈ wIds, k < 126) k hk
  have pp : (0 : ℝ) < (valN k).2 := by exact_mod_cast vals_pos ⟨k, k126⟩
  have v : ev t (valN k).1 = (valN k).1.1 := by simp [ev, w1]
  have w2 : (36 : ℝ) * (valN k).1.1 = w * (valN k).2 := by exact_mod_cast w2
  rw [cosSq_inner, val, v, div_eq_div_iff (mul_pos (pos_of_ne p0) (pos_of_ne q0)).ne' pp.ne'] at e
  simp only [inner_vec ht] at e
  rw [← sub_eq_zero, ← ev_zero ht, ev_sub, ev_sm, ev_sm, ev_mul ht, ev_mul ht]
  push_cast
  have : ((valN k).2 : ℝ) * (36 * (ev t (form p q) * ev t (form p q)) - w * (ev t (form p p) * ev t (form q q))) = 0 := by
    linear_combination 36 * e + (ev t (form p p) * ev t (form q q)) * w2
  exact (mul_eq_zero.1 this).resolve_left pp.ne'

theorem not8_ne (ht : IsRoot t) {i j k : ℕ} (hi : i < 30) (hj : j < 30) (hk : k < 30) (h : not8 i j k = true) : 9 * cosSq (PB t k) (PB t i) + 8 * cosSq (PB t k) (PB t j) ≠ 8 := by
  intro e
  have p1 := pos_of_ne ((sysB ht).ne i hi)
  have p2 := pos_of_ne ((sysB ht).ne j hj)
  have p3 := pos_of_ne ((sysB ht).ne k hk)
  simp only [not8, bne_iff_ne] at h
  refine h ?_
  rw [cosSq_inner, cosSq_inner] at e
  field_simp at e
  simp only [PB, inner_vec ht] at e p3
  rw [← sub_eq_zero, ← ev_zero ht]
  simp only [ev_sub, ev_add, ev_sm, ev_mul ht]
  push_cast
  linear_combination ev t (form (ptB k) (ptB k)) * e

set_option maxHeartbeats 1600000 in
/-- **049zzg, section 2: no family of at most 31 rays contains disjoint copies of Yu–Oh and the rigid fifteen, if the four body diagonals and the six loose labels lie in bases.** -/
theorem no_yu_oh_fifteen [Fintype W] (ht : IsRoot t) (hy : RealRays y) (hn : Fintype.card W ≤ 31) (A : At y 15 (PB t) U f S) (A' : At y 13 PY U' g S') (d : Disjoint S S')
    (cov : ∀ l ∈ looseL, InBase (orthGraph y) (f l)) (cov' : ∀ l ∈ bodyL, InBase (orthGraph y) (g l)) : False := by
  classical
  have : Nonempty W := ⟨f 0⟩
  have sB := sysB ht
  have cN : (rest S S').card ≤ 3 := by rw [rest_card d, A.card sB, A'.card sysY]; omega
  -- a further ray touches at most one body diagonal
  have oneY : ∀ n ∈ rest S S', ∀ v ∈ bodyL, ∀ v' ∈ bodyL, (orthGraph y).Adj (g v) n → (orthGraph y).Adj (g v') n → v = v' := fun n hn v hv v' hv' h h' => by
    by_contra k
    obtain ⟨m, m1, m2⟩ := two_bodies ⟨v, body_lt hv⟩ hv ⟨v', body_lt hv'⟩ hv' (ne_fin k)
    have m3 : (m : ℕ) < 13 := m.2
    obtain ⟨r, -, e⟩ := same_normal (hy.1 (g v)) (hy.2 _ _ fun e => k (A'.inj sysY (body_lt hv) (body_lt hv') e)) (hy.1 n) (hy.1 (g m)) h.symm.2 h'.symm.2
      ((A'.perp m3 (body_lt hv)).2 (perpY.2 m1)) ((A'.perp m3 (body_lt hv')).2 (perpY.2 m2))
    exact hy.2 (g m) n (fun e => (mem_rest.1 hn).2 (e ▸ A'.mem m m3)) r e
  let nY : ℕ → Prop := fun v => ∃ n ∈ rest S S', (orthGraph y).Adj (g v) n
  -- a body diagonal without a further ray
  have oldY : ∀ v ∈ bodyL, ¬nY v → ∃ c ∈ candsY v, c.1 = v ∧ c.2.1 < 30 ∧ c.2.2 < 25 ∧ c.2.2 ∈ v :: termY v ∧ Same (U (PB t c.2.1)) (U' (PY c.2.2)) := fun v hv h => by
    obtain ⟨a, b, o1, o2, o3⟩ := cov' v hv
    exact candY ht hy A A' d hv (old_or fun k => h ⟨a, k, o1⟩).symm (old_or fun k => h ⟨b, k, o2⟩).symm o1 o2 o3
  obtain ⟨y0, hy0, ny0⟩ : ∃ v ∈ bodyL, ¬nY v := by
    by_contra k
    push Not at k
    choose! x x1 x2 using k
    have : bodyL.toFinset.card ≤ (rest S S').card := Finset.card_le_card_of_injOn x (fun v hv => x1 v (List.mem_toFinset.1 hv)) fun v hv v' hv' e =>
      oneY _ (x1 v (List.mem_toFinset.1 hv)) v (List.mem_toFinset.1 hv) v' (List.mem_toFinset.1 hv') (x2 v (List.mem_toFinset.1 hv)) (by have := x2 v' (List.mem_toFinset.1 hv'); rwa [show x v' = x v from e.symm] at this)
    have c4 : bodyL.toFinset.card = 4 := by decide
    omega
  obtain ⟨c0, c0m, c01, c02, c03, c04, c05⟩ := oldY y0 hy0 ny0
  -- squared cosines with the point `c0`
  have inW : ∀ z ∈ bodyL, z ≠ y0 → ∀ m ∈ z :: termY z, ∃ k ∈ wIds, cosSq (PY c0.2.2) (PY m) = val t k := fun z hz n m hm => by
    have h := List.all_eq_true.1 (List.all_eq_true.1 wY y0 hy0) z hz
    rw [Bool.or_eq_true, beq_iff_eq] at h
    have h := List.all_eq_true.1 (List.all_eq_true.1 (h.resolve_left (Ne.symm n)) _ c04) m hm
    have m25 : m < 25 := by
      rcases List.mem_cons.1 hm with rfl | h
      · have := body_lt hz; omega
      · exact (termY_lt hz h).2
    exact ⟨_, by simpa using h, (cosY (t := t) c03 m25).2⟩
  -- every other body diagonal has a further ray
  have newY : ∀ z ∈ bodyL, z ≠ y0 → nY z := fun z hz n => by
    by_contra k
    obtain ⟨c, -, -, c2, c3, c4, c5⟩ := oldY z hz k
    obtain ⟨k, hk, e⟩ := inW z hz n _ c4
    rw [← c05.compat c5, (cosB ht c02 c2).2] at e
    have := val_inj ht (cosB ht c02 c2).1 ((by decide : ∀ k ∈ wIds, k < 126) k hk) e
    have h := List.all_eq_true.1 (List.all_eq_true.1 wB _ (List.mem_range.2 c02)) _ (List.mem_range.2 c2)
    rw [this] at h
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact h hk
  choose! x x1 x2 using newY
  let Z := bodyL.toFinset.erase y0
  have mZ : ∀ {z}, z ∈ Z ↔ z ∈ bodyL ∧ z ≠ y0 := fun {z} => by rw [Finset.mem_erase, List.mem_toFinset, and_comm]
  have cZ : Z.card = 3 := by rw [Finset.card_erase_of_mem (List.mem_toFinset.2 hy0)]; decide
  have xinj : Set.InjOn x (Z : Set ℕ) := fun v hv v' hv' e => by
    obtain ⟨a, b⟩ := mZ.1 hv
    obtain ⟨a', b'⟩ := mZ.1 hv'
    exact oneY _ (x1 v a b) v a v' a' (x2 v a b) (by have := x2 v' a' b'; rwa [show x v' = x v from e.symm] at this)
  have im : Z.image x = rest S S' := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun z hz => x1 z (mZ.1 hz).1 (mZ.1 hz).2) (by rw [Finset.card_image_of_injOn xinj, cZ]; exact cN)
  have cN3 : (rest S S').card = 3 := by rw [← im, Finset.card_image_of_injOn xinj, cZ]
  have onto : ∀ n ∈ rest S S', ∃ z, z ∈ bodyL ∧ z ≠ y0 ∧ x z = n := fun n hn => by
    rw [← im] at hn; obtain ⟨z, hz, e⟩ := Finset.mem_image.1 hn; exact ⟨z, (mZ.1 hz).1, (mZ.1 hz).2, e⟩
  have uniqY : ∀ z ∈ bodyL, z ≠ y0 → ∀ n ∈ rest S S', (orthGraph y).Adj (g z) n → n = x z := fun z hz nz n hn h => by
    obtain ⟨z', h1, h2, rfl⟩ := onto n hn
    rw [oneY _ hn z hz z' h1 h (x2 z' h1 h2)]
  -- the base of such a body diagonal has an old partner
  have baseY : ∀ z ∈ bodyL, z ≠ y0 → ∃ w, (w ∈ S ∨ w ∈ S') ∧ (orthGraph y).Adj (g z) w ∧ (orthGraph y).Adj (x z) w := fun z hz nz => by
    obtain ⟨a, b, o1, o2, o3⟩ := cov' z hz
    by_cases ka : a ∈ rest S S'
    · have ea := uniqY z hz nz a ka o1
      refine ⟨b, old_or fun kb => o3.1 (ea.trans (uniqY z hz nz b kb o2).symm), o2, ea ▸ o3⟩
    · by_cases kb : b ∈ rest S S'
      · have eb := uniqY z hz nz b kb o2
        exact ⟨a, old_or ka, o1, eb ▸ o3.symm⟩
      · obtain ⟨n, hn, hn'⟩ : nY z := ⟨x z, x1 z hz nz, x2 z hz nz⟩
        -- then `z` has a coincidence, which is excluded as before
        exfalso
        obtain ⟨c, -, -, c2, c3, c4, c5⟩ := candY ht hy A A' d hz (old_or ka).symm (old_or kb).symm o1 o2 o3
        obtain ⟨k, hk, e⟩ := inW z hz nz _ c4
        rw [← c05.compat c5, (cosB ht c02 c2).2] at e
        have := val_inj ht (cosB ht c02 c2).1 ((by decide : ∀ k ∈ wIds, k < 126) k hk) e
        have h := List.all_eq_true.1 (List.all_eq_true.1 wB _ (List.mem_range.2 c02)) _ (List.mem_range.2 c2)
        rw [this] at h
        simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
        exact h hk
  -- each further ray touches at most one member of the fifteen
  have oneB' : ∀ z ∈ bodyL, z ≠ y0 → ∀ a < 15, ∀ b < 15, a < b → (orthGraph y).Adj (f a) (x z) → (orthGraph y).Adj (f b) (x z) → False := fun z hz nz a ha b hb ab h1 h2 => by
    have hx := x1 z hz nz
    have xS := (mem_rest.1 hx).1
    have fab : f a ≠ f b := fun e => ab.ne (A.inj sB ha hb e)
    have ck := List.all_eq_true.1 (List.all_eq_true.1 check2 a (List.mem_range.2 ha)) b (List.mem_range.2 hb)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at ck
    rcases ck with (ck | ck) | ck
    · omega
    · obtain ⟨m, hm, ck⟩ := List.any_eq_true.1 ck
      simp only [Bool.and_eq_true, beq_iff_eq] at ck
      have hm := List.mem_range.1 hm
      obtain ⟨r, -, e⟩ := same_normal (hy.1 (f a)) (hy.2 _ _ fab) (hy.1 (x z)) (hy.1 (f m)) h1.symm.2 h2.symm.2 ((A.perp hm ha).2 ((perpB ht).2 ck.1)) ((A.perp hm hb).2 ((perpB ht).2 ck.2))
      exact hy.2 (f m) (x z) (fun e => xS (e ▸ A.mem m hm)) r e
    · -- the point `Q` of the first system on the ray `x z`
      have cc := List.all_eq_true.1 ck c0.2.1 (List.mem_range.2 c02)
      simp only [Bool.and_eq_true] at cc
      obtain ⟨⟨q1, q2⟩, q3⟩ := cc
      have pa : vec t (ptB a) = PB t a := rfl
      have pb : vec t (ptB b) = PB t b := rfl
      have Q0 := ncr_ne ht (p := ptB a) (q := ptB b) (sB.ne a (by omega)) (sB.par a ha b hb ab.ne)
      obtain ⟨n1, n2⟩ := ncr_perp ht (ptB a) (ptB b)
      have X : Same (y (x z)) (U (vec t (ncr (ptB a) (ptB b)))) := by
        refine same_normal (hy.1 (f a)) (hy.2 _ _ fab) (hy.1 _) (fun e => Q0 (U.injective (by rw [e, map_zero]))) h1.symm.2 h2.symm.2 ?_ ?_
        · rw [(A.same ha).perp', U.inner_map_map]; exact n1
        · rw [(A.same hb).perp', U.inner_map_map]; exact n2
      have fin : ∀ {q : Fin 3 → Z3} {m : ℕ}, vec t q ≠ 0 → nW (ptB c0.2.1) q = true → m ∈ z :: termY z → Same (U (vec t q)) (U' (PY m)) → False := fun {q m} q0 hq hm s => by
        obtain ⟨k, hk, e⟩ := inW z hz nz m hm
        refine nW_ne ht (sB.ne _ c02) q0 hq hk ?_
        rw [← e]
        have := c05.cos s
        rwa [cos_map, cos_map] at this
      have G := A'.same (body_lt hz)
      obtain ⟨w, hw, w1, w2⟩ := baseY z hz nz
      rcases hw with hw | hw
      · -- the partner is `a` or `b`
        obtain ⟨q, hq, rfl⟩ := A.surj w hw
        have two : ∀ e < 15, (e = a ∨ e = b) → (orthGraph y).Adj (x z) (f e) → (orthGraph y).Adj (g z) (f e) → nW (ptB c0.2.1) (ncr (ncr (ptB a) (ptB b)) (ptB e)) = true → False := fun e he hab r1 r2 hW => by
          obtain ⟨n3, n4⟩ := ncr_perp ht (ncr (ptB a) (ptB b)) (ptB e)
          have np : ∀ r : ℝ, vec t (ptB e) ≠ r • vec t (ncr (ptB a) (ptB b)) := fun r k => by
            have o : ⟪vec t (ncr (ptB a) (ptB b)), vec t (ptB e)⟫_ℝ = 0 := by rcases hab with rfl | rfl <;> assumption
            have o' : ⟪vec t (ptB e), vec t (ptB e)⟫_ℝ = 0 := by nth_rewrite 1 [k]; rw [real_inner_smul_left, o, mul_zero]
            exact sB.ne e (by omega) (inner_self_eq_zero.1 o')
          have q0 := ncr_ne ht Q0 np
          refine fin q0 hW List.mem_cons_self (Same.trans ?_ G)
          refine same_normal (hy.1 (x z)) (hy.2 _ _ r1.1) (fun e => q0 (U.injective (by rw [e, map_zero]))) (hy.1 _) ?_ ?_ (x2 z hz nz).2 r2.2
          · rw [X.perp', U.inner_map_map]; exact n3
          · rw [(A.same he).perp', U.inner_map_map]; exact n4
        by_cases qa : q = a
        · subst qa; exact two q hq (Or.inl rfl) w2 w1 q2
        by_cases qb : q = b
        · subst qb; exact two q hq (Or.inr rfl) w2 w1 q3
        exact A.two sB hy xS hq ha hb qa qb ab.ne w2.2 h1.symm.2 h2.symm.2
      · -- the partner is in the thirteen: `x z` is a terminal there
        obtain ⟨p, hp, rfl⟩ := A'.surj w hw
        have zp : z ≠ p := fun e => w1.1 (congrArg g e)
        have o := (A'.perp (body_lt hz) hp).1 w1.2
        obtain ⟨m, hm, m1, m2⟩ := sysY.th z (body_lt hz) p hp zp o
        have hT := termY_all ⟨z, body_lt hz⟩ hz ⟨p, hp⟩ (ne_fin zp) (perpY.1 o) ⟨m, hm⟩ (perpY.1 m1) (perpY.1 m2)
        refine fin Q0 q1 (List.mem_cons_of_mem _ hT) (X.symm.trans ?_)
        refine same_normal (hy.1 (g z)) (hy.2 _ _ w1.1) (hy.1 _) (fun e => sysY.ne m hm (U'.injective (by rw [e, map_zero]))) (x2 z hz nz).symm.2 w2.2 ?_ ?_
        · rw [G.perp', U'.inner_map_map]; exact m1
        · rw [(A'.same hp).perp', U'.inner_map_map]; exact m2
  have oneB : ∀ n ∈ rest S S', ∀ a < 15, ∀ b < 15, (orthGraph y).Adj (f a) n → (orthGraph y).Adj (f b) n → a = b := fun n hn a ha b hb h1 h2 => by
    obtain ⟨z, hz, nz, rfl⟩ := onto n hn
    rcases lt_trichotomy a b with k | k | k
    exacts [(oneB' z hz nz a ha b hb k h1 h2).elim, k, (oneB' z hz nz b hb a ha k h2 h1).elim]
  -- the loose labels served by old bases
  let nB : ℕ → Prop := fun l => ∃ n ∈ rest S S', (orthGraph y).Adj (f l) n
  let sub := looseL.filter fun l => !decide (nB l)
  let R := looseL.toFinset.filter nB
  have cR : R.card ≤ 3 := by
    have : ∀ l ∈ R, ∃ n ∈ rest S S', (orthGraph y).Adj (f l) n := fun l hl => (Finset.mem_filter.1 hl).2
    choose! u u1 u2 using this
    have lt : ∀ l ∈ R, l < 15 := fun l hl => loose_lt (List.mem_toFinset.1 (Finset.mem_filter.1 hl).1)
    exact (Finset.card_le_card_of_injOn u u1 fun l hl l' hl' e => oneB _ (u1 l hl) l (lt l hl) l' (lt l' hl') (u2 l hl) (by have := u2 l' hl'; rwa [show u l' = u l from e.symm] at this)).trans cN
  have len : sub.length + R.card = 6 := by
    have h1 := List.length_eq_length_filter_add (l := looseL) fun l => decide (nB l)
    have h2 : R = (looseL.filter fun l => decide (nB l)).toFinset := by ext l; simp [R]
    have h3 : R.card = (looseL.filter fun l => decide (nB l)).length := by rw [h2, List.toFinset_card_of_nodup (List.Nodup.filter _ (by decide))]
    have l6 : looseL.length = 6 := rfl
    change (looseL.filter fun l => !decide (nB l)).length + _ = 6
    omega
  have C : ∀ l ∈ sub, ∃ c ∈ cands termB 13 25 l, c.1 = l ∧ c.2.1 < 30 ∧ c.2.2 < 25 ∧ Same (U (PB t c.2.1)) (U' (PY c.2.2)) := fun l hl => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hl
    have h2 : ¬nB l := by simpa using h2
    obtain ⟨a, b, o1, o2, o3⟩ := cov l h1
    exact candB ht hy (by norm_num) A A' sysY d h1 (old_or fun k => h2 ⟨a, k, o1⟩) (old_or fun k => h2 ⟨b, k, o2⟩) o1 o2 o3
  choose! c c1 c2 c3 c4 c5 using C
  have S0 := List.all_eq_true.1 (List.all_eq_true.1 searchBY y0 hy0) c0 c0m
  rw [Bool.and_eq_true] at S0
  have run : ∀ (k : ℕ) (ok : List Cand → Bool), k ≤ sub.length → srch compBY ok 6 k (looseL.map fun l => (cands termB 13 25 l).filter (compBY c0)) [] = true → ok (((sub.take k).map c).reverse ++ []) = true := fun k ok hk h => by
    refine srch_sound c looseL 6 k (fun l => (cands termB 13 25 l).filter (compBY c0)) [] (sub.take k) le_rfl ((List.take_sublist _ _).trans List.filter_sublist) (by rw [List.length_take]; omega) (fun l hl => ?_) ?_ h
    · have m := List.mem_of_mem_take hl
      refine List.mem_filter.2 ⟨c1 l m, ?_⟩
      rw [compBY, beq_iff_eq]
      exact compat_BY ht c02 c03 (c3 l m) (c4 l m) (c05.compat (c5 l m))
    · refine List.pairwise_of_forall_mem_list fun l hl l' hl' => ?_
      have m := List.mem_of_mem_take hl
      have m' := List.mem_of_mem_take hl'
      rw [compBY, beq_iff_eq]
      exact compat_BY ht (c3 l m) (c4 l m) (c3 l' m') (c4 l' m') ((c5 l m).compat (c5 l' m'))
  have le3 : sub.length ≤ 3 := by
    by_contra k
    exact absurd (run 4 _ (by omega) S0.2) (by simp)
  have s3 : sub.length = 3 := by omega
  have R3 : R.card = 3 := by omega
  have ok := run 3 _ (by omega) S0.1
  rw [List.take_of_length_le (by omega), List.append_nil, okBY, List.any_eq_true] at ok
  obtain ⟨cj, cjm, ok⟩ := ok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ := ok
  rw [c01] at k1 k3 k4
  obtain ⟨lj, hlj, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 cjm)
  set φ := (c lj).2.2 with hφ
  -- the other body diagonal at the face diagonal `φ`
  obtain ⟨z, hz, zy, zφ, z1, z2⟩ := other_body ⟨y0, body_lt hy0⟩ hy0 ⟨φ, k2⟩ (ne_fin k3) k4
  have nz : (z : ℕ) ≠ y0 := fun e => zy (Fin.ext e)
  have hz13 : (z : ℕ) < 13 := z.2
  -- the label served by the further ray of `z`
  obtain ⟨k, hk, hkx, kuniq⟩ : ∃ k ∈ R, (orthGraph y).Adj (f k) (x z) ∧ ∀ n ∈ rest S S', (orthGraph y).Adj (f k) n → n = x z := by
    have : ∀ l ∈ R, ∃ n ∈ rest S S', (orthGraph y).Adj (f l) n := fun l hl => (Finset.mem_filter.1 hl).2
    choose! u u1 u2 using this
    have lt : ∀ l ∈ R, l < 15 := fun l hl => loose_lt (List.mem_toFinset.1 (Finset.mem_filter.1 hl).1)
    have inj : Set.InjOn u (R : Set ℕ) := fun l hl l' hl' e => oneB _ (u1 l hl) l (lt l hl) l' (lt l' hl') (u2 l hl) (by have := u2 l' hl'; rwa [show u l' = u l from e.symm] at this)
    have im : R.image u = rest S S' := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 u1) (by rw [Finset.card_image_of_injOn inj, R3]; exact cN)
    have on : ∀ n ∈ rest S S', ∃ l ∈ R, u l = n := fun n hn => by rw [← im] at hn; exact Finset.mem_image.1 hn
    obtain ⟨k, hk, e⟩ := on _ (x1 z hz nz)
    refine ⟨k, hk, e ▸ u2 k hk, fun n hn h => ?_⟩
    obtain ⟨k', hk', e'⟩ := on n hn
    have := oneB n hn k (lt k hk) k' (lt k' hk') h (e' ▸ u2 k' hk')
    rw [← e', ← this, e]
  have kL : k ∈ looseL := List.mem_toFinset.1 (Finset.mem_filter.1 hk).1
  have k15 := loose_lt kL
  have xz := x1 z hz nz
  -- so `z` and `k` are at a right angle
  have fg : ∀ {i j}, i < 15 → j < 13 → f i ≠ g j := fun {i j} hi hj e => Finset.disjoint_left.1 d (A.mem i hi) (e ▸ A'.mem j hj)
  have zk : ⟪y (f k), y (g z)⟫_ℝ = 0 := by
    obtain ⟨w', hw', o1, o2⟩ : ∃ w', (w' ∈ S ∨ w' ∈ S') ∧ (orthGraph y).Adj (f k) w' ∧ (orthGraph y).Adj (x z) w' := by
      obtain ⟨a, b, o1, o2, o3⟩ := cov k kL
      by_cases ka : a ∈ rest S S'
      · have ea := kuniq a ka o1
        exact ⟨b, old_or fun kb => o3.1 (ea.trans (kuniq b kb o2).symm), o2, ea ▸ o3⟩
      · by_cases kb : b ∈ rest S S'
        · have eb := kuniq b kb o2
          exact ⟨a, old_or ka, o1, eb ▸ o3.symm⟩
        · -- otherwise the label would be served by an old base: a fourth coincidence
          exfalso
          obtain ⟨c', c1', c2', c3', c4', c5'⟩ := candB ht hy (by norm_num) A A' sysY d kL (old_or ka) (old_or kb) o1 o2 o3
          let sub4 := looseL.filter fun l => !decide (nB l) || l == k
          let cc : ℕ → Cand := fun l => if l = k then c' else c l
          have P4 : ∀ l ∈ sub4, cc l ∈ cands termB 13 25 l ∧ (cc l).2.1 < 30 ∧ (cc l).2.2 < 25 ∧ Same (U (PB t (cc l).2.1)) (U' (PY (cc l).2.2)) := fun l hl => by
            obtain ⟨h1, h2⟩ := List.mem_filter.1 hl
            by_cases e : l = k
            · subst e; simp only [cc, ite_true]; exact ⟨c1', c3', c4', c5'⟩
            · have m : l ∈ sub := List.mem_filter.2 ⟨h1, by simpa [e] using h2⟩
              simp only [cc, e, ite_false]; exact ⟨c1 l m, c3 l m, c4 l m, c5 l m⟩
          have len4 : 4 ≤ sub4.length := by
            have e : (insert k sub.toFinset) ⊆ sub4.toFinset := fun l hl => by
              rw [List.mem_toFinset]
              rcases Finset.mem_insert.1 hl with rfl | hl
              · exact List.mem_filter.2 ⟨kL, by simp⟩
              · obtain ⟨h1, h2⟩ := List.mem_filter.1 (List.mem_toFinset.1 hl)
                exact List.mem_filter.2 ⟨h1, by rw [h2]; rfl⟩
            have kn : k ∉ sub.toFinset := fun h => by
              have := (List.mem_filter.1 (List.mem_toFinset.1 h)).2
              have nk : nB k := (Finset.mem_filter.1 hk).2
              simp [nk] at this
            have h := Finset.card_le_card e
            rw [Finset.card_insert_of_notMem kn, List.toFinset_card_of_nodup (List.Nodup.filter _ (by decide)), List.toFinset_card_of_nodup (List.Nodup.filter _ (by decide))] at h
            change sub.length + 1 ≤ sub4.length at h
            omega
          have := srch_sound cc looseL 6 4 (fun l => (cands termB 13 25 l).filter (compBY c0)) [] (sub4.take 4) le_rfl ((List.take_sublist _ _).trans List.filter_sublist) (by rw [List.length_take]; omega) (fun l hl => by
              obtain ⟨p1, p2, p3, p4⟩ := P4 l (List.mem_of_mem_take hl)
              refine List.mem_filter.2 ⟨p1, ?_⟩
              rw [compBY, beq_iff_eq]
              exact compat_BY ht c02 c03 p2 p3 (c05.compat p4))
            (List.pairwise_of_forall_mem_list fun l hl l' hl' => by
              obtain ⟨p1, p2, p3, p4⟩ := P4 l (List.mem_of_mem_take hl)
              obtain ⟨q1, q2, q3, q4⟩ := P4 l' (List.mem_of_mem_take hl')
              rw [compBY, beq_iff_eq]
              exact compat_BY ht p2 p3 q2 q3 (p4.compat q4)) S0.2
          exact absurd this (by simp)
    obtain ⟨w, hw, w1, w2⟩ := baseY z hz nz
    rcases hw with hw | hw
    · obtain ⟨q, hq, rfl⟩ := A.surj w hw
      rw [oneB _ xz k k15 q hq hkx w2.symm]; exact w1.symm.2
    · obtain ⟨p, hp, rfl⟩ := A'.surj w hw
      rcases hw' with hw' | hw'
      · obtain ⟨q, hq, rfl⟩ := A.surj w' hw'
        exact absurd (congrArg f (oneB _ xz k k15 q hq hkx o2.symm)) o1.1
      · obtain ⟨p', hp', rfl⟩ := A'.surj w' hw'
        by_cases e1 : p' = z
        · rw [← e1]; exact o1.2
        by_cases e2 : p' = p
        · -- then `z` and `k` would be the same ray
          exfalso
          subst e2
          obtain ⟨r, -, e⟩ := same_normal (hy.1 (x z)) (hy.2 _ _ w2.1) (hy.1 (g z)) (hy.1 (f k)) (x2 z hz nz).2 w1.2 hkx.2 o1.2
          exact hy.2 (f k) (g z) (fg k15 hz13) r e
        have zp : (z : ℕ) ≠ p := fun e => w1.1 (congrArg g e)
        exact (A'.two sysY hy (mem_rest.1 xz).2 hz13 hp hp' zp (Ne.symm e1) (Ne.symm e2) (x2 z hz nz).symm.2 w2.2 o2.2).elim
  -- check 3
  have y13 := body_lt hy0
  have path := path_formula (hy.1 (f k)) (hy.1 (g z)) (hy.1 (g φ)) (hy.1 (g y0)) zk ((A'.perp hz13 k2).2 (perpY.2 z1)) ((A'.perp k2 y13).2 (perpY.2 k4))
  have Sk := A.same k15
  have Sy : Same (y (g y0)) (U (PB t c0.2.1)) := (A'.same y13).trans (by have := c05.symm; rwa [k1] at this)
  have Sφ : Same (y (g φ)) (U (PB t (c lj).2.1)) := (A'.same k2).trans (c5 lj hlj).symm
  rw [Sk.cos Sy, Sk.cos Sφ, cos_map, cos_map, (A'.same hz13).cos (A'.same y13), cos_map] at path
  have ninth : cosSq (PY z) (PY y0) = 1 / 9 := by
    have q1 := pos_of_ne (sysY.ne z (by omega))
    have q2 := pos_of_ne (sysY.ne y0 (by omega))
    have e : (9 : ℝ) * ((dotZ (ptY z) (ptY y0) : ℝ) * dotZ (ptY z) (ptY y0)) = (dotZ (ptY z) (ptY z) : ℝ) * dotZ (ptY y0) (ptY y0) := by exact_mod_cast z2
    rw [cosSq_inner, div_eq_div_iff (mul_pos q1 q2).ne' (by norm_num)]
    simp only [PY, inner_rv']; linarith
  rw [ninth] at path
  have h := List.all_eq_true.1 k5 k kL
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨d', hd, e⟩ := List.any_eq_true.1 h
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hd)
    have e : (c l).1 = k := by simpa using e
    rw [c2 l hl] at e
    subst e
    have := (List.mem_filter.1 hl).2
    have nk : nB l := (Finset.mem_filter.1 hk).2
    simp [nk] at this
  · exact not8_ne ht c02 (c3 lj hlj) (by omega) h (by linarith)

end RigidFifteen
