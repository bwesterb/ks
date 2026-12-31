import SevenAndThree.Statement

/-!
# Averages over all sublists of `m` bases (056bp39, section 1), for any graph without four-cycles

READ THIS.  `T` triangles `B i` of a graph without four-cycles, all different.  `links G B s`: the edges between two disjoint triangles of the sublist `s`, each counted once.
* `averaging`, formula (1): if every sublist of `m` triangles has at most `c` such edges, then `∑ w ≤ c C(T, m)` over all edges, `w = C(T,m) - C(T-a,m) - C(T-d,m) + C(T-a-d,m)`, where `a` and `d` are the
  numbers of triangles at the two ends, without the common one.
* `simple_bound`: `E + q (T-m)/(T-2) ≤ c T(T-1)/(m(m-1))`, with `E` the number of edges for the whole list and `q` the number of those with at least two witnesses.
Nothing is assumed about the plane or space; `m`, `c`, `T` are arbitrary.
-/

open Finset SevenAndThree

namespace ExtremeEights

/-! ### Counting sublists -/

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sublists of size `m`. -/
abbrev subs (ι : Type*) [Fintype ι] (m : ℕ) : Finset (Finset ι) := powersetCard m univ

theorem card_miss (m : ℕ) (A : Finset ι) : ((subs ι m).filter fun s => Disjoint s A).card = (Fintype.card ι - A.card).choose m := by
  have : (subs ι m).filter (fun s => Disjoint s A) = powersetCard m Aᶜ := by
    ext s; rw [mem_filter, mem_powersetCard, mem_powersetCard, subset_compl_iff_disjoint_right]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨subset_univ _, h.2⟩, h.1⟩⟩
  rw [this, card_powersetCard, card_compl]

/-- **Inclusion-exclusion**: the sublists of size `m` that meet both `A` and `D`. -/
theorem card_meet (m : ℕ) {A D : Finset ι} (dis : Disjoint A D) :
    (((subs ι m).filter fun s => ¬Disjoint s A ∧ ¬Disjoint s D).card : ℤ) =
      (Fintype.card ι).choose m - (Fintype.card ι - A.card).choose m - (Fintype.card ι - D.card).choose m + (Fintype.card ι - A.card - D.card).choose m := by
  have h0 : (subs ι m).card = (Fintype.card ι).choose m := by rw [card_powersetCard, card_univ]
  have h1 := card_miss m A
  have h2 := card_miss m D
  have h3 := card_miss m (A ∪ D)
  rw [card_union_of_disjoint dis, ← Nat.sub_sub] at h3
  have e1 := card_filter_add_card_filter_not (s := subs ι m) fun s => ¬Disjoint s A ∧ ¬Disjoint s D
  have e2 : (subs ι m).filter (fun s => ¬(¬Disjoint s A ∧ ¬Disjoint s D)) = (subs ι m).filter (fun s => Disjoint s A) ∪ (subs ι m).filter (fun s => Disjoint s D) := by
    rw [← filter_or]; refine filter_congr fun s _ => ?_; tauto
  have e3 : (subs ι m).filter (fun s => Disjoint s (A ∪ D)) = (subs ι m).filter (fun s => Disjoint s A) ∩ (subs ι m).filter (fun s => Disjoint s D) := by
    rw [← filter_and]; refine filter_congr fun s _ => ?_; rw [disjoint_union_right]
  have e4 := card_union_add_card_inter ((subs ι m).filter fun s => Disjoint s A) ((subs ι m).filter fun s => Disjoint s D)
  rw [e2] at e1; rw [e3] at h3
  omega

theorem card_over (m : ℕ) (U : Finset ι) (h : U.card ≤ m) : ((subs ι m).filter fun s => U ⊆ s).card = (Fintype.card ι - U.card).choose (m - U.card) := by
  rw [← card_compl, ← card_powersetCard]
  refine card_nbij' (fun s => s \ U) (fun s => s ∪ U) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) fun s hs => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hs)
    refine mem_coe.2 (mem_powersetCard.2 ⟨?_, by rw [card_sdiff_of_subset h2, (mem_powersetCard.1 h1).2]⟩)
    rw [subset_compl_iff_disjoint_right]; exact sdiff_disjoint
  · obtain ⟨h1, h2⟩ := mem_powersetCard.1 (mem_coe.1 hs)
    rw [subset_compl_iff_disjoint_right] at h1
    exact mem_coe.2 (mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, by rw [card_union_of_disjoint h1, h2]; omega⟩, subset_union_right⟩)
  · exact sdiff_union_of_subset (mem_filter.1 (mem_coe.1 hs)).2
  · have h1 := (mem_powersetCard.1 (mem_coe.1 hs)).1
    rw [subset_compl_iff_disjoint_right] at h1
    exact union_sdiff_cancel_right h1

theorem not_disjoint_of {s A : Finset ι} {i : ι} (h1 : i ∈ s) (h2 : i ∈ A) : ¬Disjoint s A := fun d => disjoint_left.1 d h1 h2

/-- One witness: at least `C(T-2, m-2)` sublists. -/
theorem meet_one {m : ℕ} (hm : 2 ≤ m) {A D : Finset ι} (dis : Disjoint A D) {i j : ι} (hi : i ∈ A) (hj : j ∈ D) :
    (Fintype.card ι - 2).choose (m - 2) ≤ ((subs ι m).filter fun s => ¬Disjoint s A ∧ ¬Disjoint s D).card := by
  have ij : i ≠ j := fun k => disjoint_left.1 dis hi (k ▸ hj)
  have := card_over m {i, j} (by rw [card_pair ij]; exact hm)
  rw [card_pair ij] at this; rw [← this]
  refine card_le_card fun s hs => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hs
  exact mem_filter.2 ⟨h1, not_disjoint_of (h2 (by simp)) hi, not_disjoint_of (h2 (by simp)) hj⟩

/-- Two witnesses with a common triangle `k`. -/
theorem meet_pair {m : ℕ} (hm : 3 ≤ m) {i j k : ι} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {P : Finset ι → Prop} [DecidablePred P] (h1 : ∀ s, i ∈ s → k ∈ s → P s) (h2 : ∀ s, j ∈ s → k ∈ s → P s) :
    2 * (Fintype.card ι - 2).choose (m - 2) ≤ ((subs ι m).filter P).card + (Fintype.card ι - 3).choose (m - 3) := by
  have a := card_over m {i, k} (by rw [card_pair ik]; omega)
  have b := card_over m {j, k} (by rw [card_pair jk]; omega)
  have t : ({i, j, k} : Finset ι).card = 3 := card_eq_three.2 ⟨i, j, k, ij, ik, jk, rfl⟩
  have c := card_over m {i, j, k} (by rw [t]; exact hm)
  rw [card_pair ik] at a; rw [card_pair jk] at b; rw [t] at c
  have e := card_union_add_card_inter ((subs ι m).filter fun s => ({i, k} : Finset ι) ⊆ s) ((subs ι m).filter fun s => ({j, k} : Finset ι) ⊆ s)
  have i1 : (subs ι m).filter (fun s => ({i, k} : Finset ι) ⊆ s) ∩ (subs ι m).filter (fun s => ({j, k} : Finset ι) ⊆ s) = (subs ι m).filter fun s => ({i, j, k} : Finset ι) ⊆ s := by
    rw [← filter_and]; refine filter_congr fun s _ => ?_; simp only [insert_subset_iff, singleton_subset_iff]; tauto
  have u1 : ((subs ι m).filter (fun s => ({i, k} : Finset ι) ⊆ s) ∪ (subs ι m).filter (fun s => ({j, k} : Finset ι) ⊆ s)).card ≤ ((subs ι m).filter P).card := by
    refine card_le_card fun s hs => ?_
    rw [← filter_or, mem_filter] at hs
    refine mem_filter.2 ⟨hs.1, hs.2.elim (fun h => h1 s (h (by simp)) (h (by simp))) fun h => h2 s (h (by simp)) (h (by simp))⟩
  rw [i1] at e; omega

/-- Two witnesses: at least `2 C(T-2, m-2) - C(T-3, m-3)` sublists. -/
theorem meet_two {m : ℕ} (hm : 3 ≤ m) {A D : Finset ι} (dis : Disjoint A D) {i j i' j' : ι} (hi : i ∈ A) (hj : j ∈ D) (hi' : i' ∈ A) (hj' : j' ∈ D) (ne : (i, j) ≠ (i', j')) :
    2 * (Fintype.card ι - 2).choose (m - 2) ≤ ((subs ι m).filter fun s => ¬Disjoint s A ∧ ¬Disjoint s D).card + (Fintype.card ι - 3).choose (m - 3) := by
  have ad : ∀ {i j}, i ∈ A → j ∈ D → i ≠ j := fun hi hj k => disjoint_left.1 dis hi (k ▸ hj)
  by_cases h : i = i'
  · have jj : j ≠ j' := fun k => ne (by rw [h, k])
    exact meet_pair hm jj (ad hi hj).symm (ad hi hj').symm (fun s a b => ⟨not_disjoint_of b hi, not_disjoint_of a hj⟩) fun s a b => ⟨not_disjoint_of b hi, not_disjoint_of a hj'⟩
  · exact meet_pair hm h (ad hi hj) (ad hi' hj) (fun s a b => ⟨not_disjoint_of a hi, not_disjoint_of b hj⟩) fun s a b => ⟨not_disjoint_of a hi', not_disjoint_of b hj⟩

end

/-! ### Triangles without four-cycles -/

section
open Classical
variable {V : Type*} [Fintype V] {ι : Type*} [Fintype ι]

/-- **The edges between two disjoint triangles of the sublist `s`**, each counted once. -/
noncomputable def links (G : SimpleGraph V) (B : ι → Finset V) (s : Finset ι) : Finset (Sym2 V) :=
  univ.filter fun p => ∃ v w, p = s(v, w) ∧ G.Adj v w ∧ ∃ i ∈ s, ∃ j ∈ s, Disjoint (B i) (B j) ∧ v ∈ B i ∧ w ∈ B j

/-- Those with at least two witnesses: two different pairs of disjoint triangles. -/
noncomputable def doubled (G : SimpleGraph V) (B : ι → Finset V) : Finset (Sym2 V) :=
  univ.filter fun p => ∃ v w, p = s(v, w) ∧ G.Adj v w ∧ ∃ i j i' j', (i, j) ≠ (i', j') ∧ (Disjoint (B i) (B j) ∧ v ∈ B i ∧ w ∈ B j) ∧ Disjoint (B i') (B j') ∧ v ∈ B i' ∧ w ∈ B j'

/-- `r(v)`: the number of listed triangles at `v`. -/
noncomputable def times (B : ι → Finset V) (v : V) : ℕ := (univ.filter fun i => v ∈ B i).card

/-- `b`: 1 if `v` and `w` are in a common listed triangle, otherwise 0. -/
noncomputable def common (B : ι → Finset V) (v w : V) : ℕ := if ∃ i, v ∈ B i ∧ w ∈ B i then 1 else 0

/-- `w(a, d) = C(T,m) - C(T-a,m) - C(T-d,m) + C(T-a-d,m)`. -/
def wt (T m a d : ℕ) : ℤ := (T.choose m : ℤ) - (T - a).choose m - (T - d).choose m + (T - a - d).choose m

theorem wt_comm (T m a d : ℕ) : wt T m a d = wt T m d a := by unfold wt; rw [Nat.sub_right_comm]; ring

/-- The weight of a pair of vertices. -/
noncomputable def weight (B : ι → Finset V) (m : ℕ) (v w : V) : ℤ := wt (Fintype.card ι) m (times B v - common B v w) (times B w - common B v w)

theorem common_comm (B : ι → Finset V) (v w : V) : common B v w = common B w v := by unfold common; simp only [and_comm]

theorem weight_comm (B : ι → Finset V) (m : ℕ) (v w : V) : weight B m v w = weight B m w v := by unfold weight; rw [wt_comm, common_comm]

/-- The triangles at `v` without `w`. -/
noncomputable def only (B : ι → Finset V) (v w : V) : Finset ι := univ.filter fun i => v ∈ B i ∧ w ∉ B i

variable {G : SimpleGraph V} {B : ι → Finset V}

/-- The definition of `links` as a condition. -/
theorem mem_links_iff {s : Finset ι} {p : Sym2 V} :
    p ∈ links G B s ↔ ∃ v w, p = s(v, w) ∧ G.Adj v w ∧ ∃ i ∈ s, ∃ j ∈ s, Disjoint (B i) (B j) ∧ v ∈ B i ∧ w ∈ B j := by
  rw [links, mem_filter]; exact and_iff_right (mem_univ _)

theorem only_disjoint (v w : V) : Disjoint (only B v w) (only B w v) := disjoint_left.2 fun _ h1 h2 => (mem_filter.1 h1).2.2 (mem_filter.1 h2).2.1

/-- A triangle on `v`, `w` has one possible third vertex. -/
theorem same_base (sq : NoSquare G) (hB : ∀ i, G.IsNClique 3 (B i)) (inj : Function.Injective B) {v w : V} (a : G.Adj v w) {i j : ι} (hi : v ∈ B i ∧ w ∈ B i) (hj : v ∈ B j ∧ w ∈ B j) : i = j := by
  have third : ∀ i, v ∈ B i ∧ w ∈ B i → ∃ z, G.Adj v z ∧ G.Adj w z ∧ B i = {v, w, z} := fun i hi => by
    have c : (((B i).erase v).erase w).card = 1 := by rw [card_erase_of_mem (mem_erase.2 ⟨a.ne', hi.2⟩), card_erase_of_mem hi.1, (hB i).card_eq]
    obtain ⟨z, hz⟩ := card_eq_one.1 c
    have mz : z ∈ ((B i).erase v).erase w := hz ▸ mem_singleton_self z
    obtain ⟨zw, h⟩ := mem_erase.1 mz; obtain ⟨zv, h⟩ := mem_erase.1 h
    refine ⟨z, (hB i).isClique hi.1 h zv.symm, (hB i).isClique hi.2 h zw.symm, ?_⟩
    rw [← insert_erase hi.1, ← insert_erase (mem_erase.2 ⟨a.ne', hi.2⟩), hz]
  obtain ⟨z, h1, h2, e⟩ := third i hi; obtain ⟨z', h1', h2', e'⟩ := third j hj
  exact inj (by rw [e, e', sq v w z z' a.ne h1 h2 h1' h2'])

/-- `a = r(v) - b`. -/
theorem only_card (sq : NoSquare G) (hB : ∀ i, G.IsNClique 3 (B i)) (inj : Function.Injective B) {v w : V} (a : G.Adj v w) : (only B v w).card = times B v - common B v w := by
  have s := card_filter_add_card_filter_not (s := univ.filter fun i => v ∈ B i) fun i => w ∈ B i
  rw [filter_filter, filter_filter] at s
  have c : (univ.filter fun i => v ∈ B i ∧ w ∈ B i).card = common B v w := by
    unfold common; split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact card_eq_one.2 ⟨i, by ext j; rw [mem_filter, mem_singleton]; exact ⟨fun h => same_base sq hB inj a h.2 hi, fun h => h ▸ ⟨mem_univ _, hi⟩⟩⟩
    · rw [card_eq_zero, filter_eq_empty_iff]; exact fun i _ k => h ⟨i, k⟩
  unfold only times; omega

/-- Triangles on `v` and on `w`, not both on the edge, are disjoint: a common third vertex would put both on the edge. -/
theorem disjoint_of (sq : NoSquare G) (hB : ∀ i, G.IsNClique 3 (B i)) {v w : V} (a : G.Adj v w) {i j : ι} (hi : i ∈ only B v w) (hj : j ∈ only B w v) : Disjoint (B i) (B j) := by
  obtain ⟨-, vi, wi⟩ := mem_filter.1 hi; obtain ⟨-, wj, vj⟩ := mem_filter.1 hj
  refine disjoint_left.2 fun z z1 z2 => ?_
  have zv : v ≠ z := fun k => vj (k ▸ z2)
  have zw : w ≠ z := fun k => wi (k ▸ z1)
  have vz := (hB i).isClique vi z1 zv; have wz := (hB j).isClique wj z2 zw
  -- the third vertex of `B i` is `w`
  have c : (((B i).erase v).erase z).card = 1 := by rw [card_erase_of_mem (mem_erase.2 ⟨zv.symm, z1⟩), card_erase_of_mem vi, (hB i).card_eq]
  obtain ⟨u, hu⟩ := card_eq_one.1 c
  have mu : u ∈ ((B i).erase v).erase z := hu ▸ mem_singleton_self u
  obtain ⟨uz, h⟩ := mem_erase.1 mu; obtain ⟨uv, h⟩ := mem_erase.1 h
  exact wi ((sq v z u w zv ((hB i).isClique vi h uv.symm) ((hB i).isClique z1 h uz.symm) a wz.symm) ▸ h)

/-- **When an edge is counted**: a triangle of the sublist at each end, not on the edge. -/
theorem mem_links (sq : NoSquare G) (hB : ∀ i, G.IsNClique 3 (B i)) {v w : V} (a : G.Adj v w) (s : Finset ι) : s(v, w) ∈ links G B s ↔ ¬Disjoint s (only B v w) ∧ ¬Disjoint s (only B w v) := by
  have go : ∀ {v w : V}, (∃ i ∈ s, ∃ j ∈ s, Disjoint (B i) (B j) ∧ v ∈ B i ∧ w ∈ B j) → ¬Disjoint s (only B v w) ∧ ¬Disjoint s (only B w v) := fun ⟨i, hi, j, hj, d, vi, wj⟩ =>
    ⟨not_disjoint_of hi (mem_filter.2 ⟨mem_univ _, vi, fun k => disjoint_left.1 d k wj⟩), not_disjoint_of hj (mem_filter.2 ⟨mem_univ _, wj, disjoint_left.1 d vi⟩)⟩
  unfold links; rw [mem_filter]
  constructor
  · rintro ⟨-, v', w', e, -, h⟩
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact go h
    · exact (go h).symm
  · rintro ⟨h1, h2⟩
    obtain ⟨i, i1, i2⟩ := not_disjoint_iff.1 h1; obtain ⟨j, j1, j2⟩ := not_disjoint_iff.1 h2
    exact ⟨mem_univ _, v, w, rfl, a, i, i1, j, j1, disjoint_of sq hB a i2 j2, (mem_filter.1 i2).2.1, (mem_filter.1 j2).2.1⟩

/-- **When an edge is counted in the whole list** (056bp39, lines 49 to 51): both ends covered, and if the edge is in a listed triangle, both ends in at least two. -/
theorem mem_links_univ (sq : NoSquare G) (hB : ∀ i, G.IsNClique 3 (B i)) (inj : Function.Injective B) {v w : V} (a : G.Adj v w) : s(v, w) ∈ links G B univ ↔ common B v w < times B v ∧ common B v w < times B w := by
  rw [mem_links sq hB a, disjoint_iff_inter_eq_empty, disjoint_iff_inter_eq_empty, univ_inter, univ_inter, ← ne_eq, ← ne_eq, ← nonempty_iff_ne_empty, ← nonempty_iff_ne_empty, ← card_pos, ← card_pos, only_card sq hB inj a,
    only_card sq hB inj a.symm, common_comm B w v]
  omega

/-- The number of sublists in which an edge is counted is its weight. -/
theorem card_counted (sq : NoSquare G) (hB : ∀ i, G.IsNClique 3 (B i)) (inj : Function.Injective B) (m : ℕ) {v w : V} (a : G.Adj v w) : (((subs ι m).filter fun s => s(v, w) ∈ links G B s).card : ℤ) = weight B m v w := by
  rw [filter_congr fun s _ => mem_links sq hB a s, card_meet m (only_disjoint v w), only_card sq hB inj a, only_card sq hB inj a.symm, common_comm B w v]; rfl

/-- The sum over the sublists, by edges. -/
theorem double_count (m : ℕ) : ∑ s ∈ subs ι m, (links G B s).card = ∑ p ∈ G.edgeFinset, ((subs ι m).filter fun s => p ∈ links G B s).card := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← card_filter]
  congr 1; ext p; rw [mem_filter, SimpleGraph.mem_edgeFinset]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  obtain ⟨-, v, w, rfl, a, -⟩ := mem_filter.1 h
  exact a

/-- **056bp39, formula (1), for any `m` and `c`.** -/
theorem averaging (sq : NoSquare G) (hB : ∀ i, G.IsNClique 3 (B i)) (inj : Function.Injective B) {m c : ℕ} (h : ∀ s : Finset ι, s.card = m → (links G B s).card ≤ c) :
    ∑ p ∈ G.edgeFinset, Sym2.lift ⟨weight B m, weight_comm B m⟩ p ≤ c * (Fintype.card ι).choose m := by
  have d := double_count (G := G) (B := B) m
  have u : ∑ s ∈ subs ι m, (links G B s).card ≤ (subs ι m).card * c := sum_le_card_nsmul _ _ _ fun s hs => h s (mem_powersetCard.1 hs).2
  rw [card_powersetCard, card_univ] at u
  have e : ((∑ p ∈ G.edgeFinset, ((subs ι m).filter fun s => p ∈ links G B s).card : ℕ) : ℤ) = ∑ p ∈ G.edgeFinset, Sym2.lift ⟨weight B m, weight_comm B m⟩ p := by
    rw [Nat.cast_sum]; refine sum_congr rfl fun p hp => ?_
    induction p with
    | h v w => rw [Sym2.lift_mk]; exact card_counted sq hB inj m (SimpleGraph.mem_edgeFinset.1 hp)
  rw [← e, ← d]
  calc ((∑ s ∈ subs ι m, (links G B s).card : ℕ) : ℤ) ≤ (((Fintype.card ι).choose m * c : ℕ) : ℤ) := by exact_mod_cast u
    _ = _ := by push_cast; ring

/-- The simple bound with binomial coefficients. -/
theorem simple_choose (sq : NoSquare G) (hB : ∀ i, G.IsNClique 3 (B i)) {m c : ℕ} (hm : 3 ≤ m) (h : ∀ s : Finset ι, s.card = m → (links G B s).card ≤ c) :
    (links G B univ).card * (Fintype.card ι - 2).choose (m - 2) + (doubled G B).card * (Fintype.card ι - 2).choose (m - 2) ≤ c * (Fintype.card ι).choose m + (doubled G B).card * (Fintype.card ι - 3).choose (m - 3) := by
  set C2 := (Fintype.card ι - 2).choose (m - 2); set C3 := (Fintype.card ι - 3).choose (m - 3)
  have d := double_count (G := G) (B := B) m
  have u : ∑ s ∈ subs ι m, (links G B s).card ≤ (subs ι m).card * c := sum_le_card_nsmul _ _ _ fun s hs => h s (mem_powersetCard.1 hs).2
  rw [card_powersetCard, card_univ, d] at u
  have sub : doubled G B ⊆ links G B univ := fun p hp => by
    obtain ⟨-, v, w, e, a, i, j, i', j', -, h1, -⟩ := mem_filter.1 hp
    exact mem_filter.2 ⟨mem_univ _, v, w, e, a, i, mem_univ _, j, mem_univ _, h1⟩
  have sub' : links G B univ ⊆ G.edgeFinset := fun p hp => by
    obtain ⟨-, v, w, rfl, a, -⟩ := mem_filter.1 hp; exact SimpleGraph.mem_edgeFinset.2 a
  let k : Sym2 V → ℕ := fun p => ((subs ι m).filter fun s => p ∈ links G B s).card
  have k1 : ∀ p ∈ links G B univ, C2 ≤ k p := fun p hp => by
    obtain ⟨-, v, w, rfl, a, i, -, j, -, d, vi, wj⟩ := mem_filter.1 hp
    change C2 ≤ (filter _ _).card
    rw [filter_congr fun s _ => mem_links sq hB a s]
    exact meet_one (by omega) (only_disjoint v w) (mem_filter.2 ⟨mem_univ i, vi, fun q => disjoint_left.1 d q wj⟩) (mem_filter.2 ⟨mem_univ j, wj, disjoint_left.1 d vi⟩)
  have k2 : ∀ p ∈ doubled G B, 2 * C2 ≤ k p + C3 := fun p hp => by
    obtain ⟨-, v, w, rfl, a, i, j, i', j', ne, ⟨d, vi, wj⟩, d', vi', wj'⟩ := mem_filter.1 hp
    change 2 * C2 ≤ (filter _ _).card + C3
    rw [filter_congr fun s _ => mem_links sq hB a s]
    exact meet_two hm (only_disjoint v w) (mem_filter.2 ⟨mem_univ i, vi, fun q => disjoint_left.1 d q wj⟩) (mem_filter.2 ⟨mem_univ j, wj, disjoint_left.1 d vi⟩)
      (mem_filter.2 ⟨mem_univ i', vi', fun q => disjoint_left.1 d' q wj'⟩) (mem_filter.2 ⟨mem_univ j', wj', disjoint_left.1 d' vi'⟩) ne
  have s1 : ∑ p ∈ links G B univ, k p ≤ ∑ p ∈ G.edgeFinset, k p := sum_le_sum_of_subset sub'
  have s2 := sum_sdiff (f := k) sub
  have s3 : ((links G B univ) \ doubled G B).card * C2 ≤ ∑ p ∈ (links G B univ) \ doubled G B, k p := by
    rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ fun p hp => k1 p (mem_sdiff.1 hp).1
  have s4 : (doubled G B).card * (2 * C2) ≤ ∑ p ∈ doubled G B, k p + (doubled G B).card * C3 := by
    rw [← smul_eq_mul, ← smul_eq_mul (_ : ℕ) C3, ← sum_const, ← sum_const, ← sum_add_distrib]; exact sum_le_sum k2
  have s5 := card_sdiff_add_card_eq_card sub
  have s6 : (links G B univ).card * C2 = ((links G B univ) \ doubled G B).card * C2 + (doubled G B).card * C2 := by rw [← s5]; ring
  have u : ∑ p ∈ G.edgeFinset, k p ≤ (Fintype.card ι).choose m * c := u
  have : (doubled G B).card * (2 * C2) = (doubled G B).card * C2 + (doubled G B).card * C2 := by ring
  have : c * (Fintype.card ι).choose m = (Fintype.card ι).choose m * c := by ring
  omega

/-- **The simple bound of 056bp39, for any `3 ≤ m ≤ T` and `c`**: `E + q (T-m)/(T-2) ≤ c T(T-1)/(m(m-1))`. -/
theorem simple_bound (sq : NoSquare G) (hB : ∀ i, G.IsNClique 3 (B i)) {m c : ℕ} (hm : 3 ≤ m) (hT : m ≤ Fintype.card ι) (h : ∀ s : Finset ι, s.card = m → (links G B s).card ≤ c) :
    ((links G B univ).card : ℚ) + (doubled G B).card * ((Fintype.card ι - m) / (Fintype.card ι - 2)) ≤ c * (Fintype.card ι * (Fintype.card ι - 1)) / (m * (m - 1)) := by
  have key := simple_choose sq hB hm h
  generalize (links G B univ).card = L at *; generalize (doubled G B).card = q at *
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨T, hT'⟩ := Nat.exists_eq_add_of_le' (hm.trans hT)
  rw [hT'] at key hT ⊢
  have r1 : T + 3 - 2 = T + 1 := by omega
  have r2 : m + 3 - 2 = m + 1 := by omega
  simp only [r1, r2, Nat.add_sub_cancel] at key
  have c1 : ((T + 1).choose (m + 1) : ℚ) * (m + 1) = (T + 1) * T.choose m := by exact_mod_cast (Nat.add_one_mul_choose_eq T m).symm
  have c2 : ((T + 2).choose (m + 2) : ℚ) * (m + 2) = (T + 2) * (T + 1).choose (m + 1) := by exact_mod_cast (Nat.add_one_mul_choose_eq (T + 1) (m + 1)).symm
  have c3 : ((T + 3).choose (m + 3) : ℚ) * (m + 3) = (T + 3) * (T + 2).choose (m + 2) := by exact_mod_cast (Nat.add_one_mul_choose_eq (T + 2) (m + 2)).symm
  have key : (L * (T + 1).choose (m + 1) + q * (T + 1).choose (m + 1) : ℚ) ≤ c * (T + 3).choose (m + 3) + q * T.choose m := by exact_mod_cast key
  have pos : (0 : ℚ) < (T + 1).choose (m + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have T1 : (0 : ℚ) < T + 1 := by positivity
  have m2 : (0 : ℚ) < (m + 2) * (m + 3) := by positivity
  have e3 : ((T.choose m : ℕ) : ℚ) = (T + 1).choose (m + 1) * ((m + 1) / (T + 1)) := by field_simp; linear_combination -c1
  have e4 : (((T + 3).choose (m + 3) : ℕ) : ℚ) = (T + 1).choose (m + 1) * ((T + 3) * (T + 2) / ((m + 2) * (m + 3))) := by
    field_simp; linear_combination (m + 2 : ℚ) * c3 + (T + 3 : ℚ) * c2
  rw [e3, e4] at key
  have key : (L + q - q * ((m + 1) / (T + 1)) : ℚ) ≤ c * ((T + 3) * (T + 2) / ((m + 2) * (m + 3))) := by
    refine le_of_mul_le_mul_right ?_ pos; linear_combination key
  have t1 : ((T + 3 : ℕ) : ℚ) - 2 = T + 1 := by push_cast; ring
  have : ((L : ℚ) + q * ((((T + 3 : ℕ) : ℚ) - ((m + 3 : ℕ) : ℚ)) / (((T + 3 : ℕ) : ℚ) - 2))) = L + q - q * ((m + 1) / (T + 1)) := by
    rw [t1]; push_cast; field_simp; ring
  rw [this]; refine key.trans (le_of_eq ?_)
  have m1 : ((m + 3 : ℕ) : ℚ) - 1 = m + 2 := by push_cast; ring
  have t2 : ((T + 3 : ℕ) : ℚ) - 1 = T + 2 := by push_cast; ring
  rw [m1, t2]; push_cast; field_simp

end

end ExtremeEights
