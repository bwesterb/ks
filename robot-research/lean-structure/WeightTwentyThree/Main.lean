import WeightTwentyThree.Graph
import ThreeMarks.Main

/-!
# Weight twenty-three forces flatness (math-model 107zr): READ THIS

Rays with positive integer weights `w`; `tau x v`: the number of all bases through `v`; `q v`: the sum of the weights of the neighbours.
-/

open scoped InnerProductSpace
open Classical
open Finset

namespace WeightTwentyThree

open TriangleRules (E)
open FifteenOff (Indep)
open RotatingSectors (IsB)
open WeightedCircle (nbrs)
open LayersOfWeight
open OneDoubledRay (common gain)
open ThreeMarks (ne_of_orth)

variable {V : Type} [Fintype V] {x : V → E} {w : V → ℕ}

/-- The number of bases through `v`. -/
noncomputable def tau (x : V → E) (v : V) : ℕ := #{t | IsB x t ∧ v ∈ t}

/-- The sum of the weights of the neighbours. -/
noncomputable def q (x : V → E) (w : V → ℕ) (v : V) : ℕ := ∑ y ∈ nbrs x v, w y

/-- **The system is the graph `g` with the weights `W`**, and every weight is the number of bases through the ray, or one if there is none. -/
def Is (x : V → E) (w : V → ℕ) (g W : List ℕ) (n : ℕ) : Prop :=
  ∃ e : V ≃ Fin n, (∀ u v, ⟪x u, x v⟫_ℝ = 0 ↔ adj g (e u) (e v) = true) ∧ ∀ v, w v = W.getD (e v) 0 ∧ w v = max 1 (tau x v)

/-- **073e, as it is stated there** (computer-assisted): through weight 21 an independent set of a third of the weight, but for two systems of weight nineteen. -/
def Nineteen : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (w : V → ℕ), BowTies.IsRays x → (∀ v, 1 ≤ w v) → (∀ v, tau x v ≤ w v) → ∑ v, w v ≤ 21 →
  (∃ S, Indep x S ∧ ∑ v, w v ≤ 3 * ∑ v ∈ S, w v) ∨ ∑ v, w v = 19 ∧ (Is x w G16 W16 16 ∨ Is x w G19 W19 19)

/-! ### Section 1, weight twenty -/

theorem quad {a b : ℕ} (h : 336 * (a : ℤ) ≤ 11 * (b : ℤ) ^ 2 + 529 * b - 250) (h1 : 0 < b) (h2 : b ≤ 20) : 4 * a ≤ 9 * b := by
  have c : (b : ℤ) ≤ 20 := by exact_mod_cast h2
  have d : (1 : ℤ) ≤ b := by exact_mod_cast h1
  have : 4 * (a : ℤ) ≤ 9 * b := by nlinarith
  exact_mod_cast this

omit [Fintype V] in
theorem few (hx : BowTies.IsRays x) (P : Finset V) (c : #P ≤ 20) : 4 * edges x P ≤ 9 * #P := by
  rcases Nat.eq_zero_or_pos #P with k | k
  · have := edges_pairs x P; rw [k] at this ⊢; omega
  · exact quad (edges_le hx P k) k c

/-- **Part 1**, without a computer: weight twenty gives seven, for any weights. -/
theorem twenty (hx : BowTies.IsRays x) (w : V → ℕ) (hW : ∑ v, w v = 20) : ∃ S, Indep x S ∧ 7 ≤ ∑ v ∈ S, w v := by
  have hN : ∀ v, w v ≤ 20 := fun v => by rw [← hW]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)
  obtain ⟨S, iS, hS⟩ := layer_bound hx.1 w (by omega) hN
  refine ⟨S, iS, ?_⟩
  have t := layers_total hN
  rw [hW] at t
  have le : ∑ j ∈ range 20, 4 * edges x (layer w j) ≤ ∑ j ∈ range 20, 9 * #(layer w j) := by
    refine sum_le_sum fun j hj => ?_
    have c : #(layer w j) ≤ 20 := by rw [← t]; exact single_le_sum (f := fun j => #(layer w j)) (fun _ _ => Nat.zero_le _) hj
    exact few hx _ c
  rw [← mul_sum, ← mul_sum, t] at le
  rw [hW] at hS
  generalize ∑ j ∈ range 20, edges x (layer w j) = m at le hS
  have a := OneDoubledRay.p92
  have b : pp (9 / 2) ≤ pp ((2 * m : ℕ) / (20 : ℕ)) := by
    refine pp_anti (Set.mem_Ici.2 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (Set.mem_Ici.2 (by norm_num)) ?_
    rw [div_le_iff₀ (by norm_num)]
    have : (m : ℝ) ≤ 45 := by exact_mod_cast (by omega : m ≤ 45)
    push_cast; linarith
  have : (6 : ℝ) < ((∑ v ∈ S, w v : ℕ) : ℝ) := by
    push_cast at hS b ⊢
    linarith
  exact_mod_cast this

theorem twenty_up (hx : BowTies.IsRays x) (w : V → ℕ) (hW : 20 ≤ ∑ v, w v) : ∃ S, Indep x S ∧ 7 ≤ ∑ v ∈ S, w v := by
  obtain ⟨w', h1, h2⟩ := reduce 20 w hW
  obtain ⟨S, iS, h⟩ := twenty hx w' h2
  exact ⟨S, iS, h.trans (sum_le_sum fun v _ => h1 v)⟩

/-! ### The system of part 2 -/

/-- Weight 23, `w ≥ τ`, no independent set of weight eight. -/
structure Flat (x : V → E) (w : V → ℕ) : Prop where
  rays : BowTies.IsRays x
  pos : ∀ v, 1 ≤ w v
  bases : ∀ v, tau x v ≤ w v
  total : ∑ v, w v = 23
  seven : ∀ S, Indep x S → ∑ v ∈ S, w v ≤ 7

/-- **The search of section 2**: no such system with the two local bounds and greatest weight three, four or five. -/
def NoHeavy : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (w : V → ℕ), Flat x w → (∀ v, 3 ≤ #(nbrs x v)) → (∀ v, 2 * w v + 2 ≤ q x w v) →
  ∀ o, (∀ v, w v ≤ w o) → w o ≠ 3 ∧ w o ≠ 4 ∧ w o ≠ 5

theorem mem_nbrs {u v : V} : u ∈ nbrs x v ↔ ⟪x v, x u⟫_ℝ = 0 := by unfold nbrs; simp

/-- **The degree is at least three.** -/
theorem Flat.degree (F : Flat x w) (v : V) : 3 ≤ #(nbrs x v) := by
  by_contra k
  have nv : v ∉ nbrs x v := fun h => ne_of_orth F.rays (mem_nbrs.1 h) rfl
  let N := insert v (nbrs x v)
  have cN : #N ≤ 3 := by rw [card_insert_of_notMem nv]; omega
  let w' : V → ℕ := fun u => if u ∈ N then w u - 1 else w u
  have sw : ∑ u, w u = ∑ u, w' u + #N := by
    have : ∀ u, w u = w' u + if u ∈ N then 1 else 0 := fun u => by
      have := F.pos u
      simp only [w']; split_ifs <;> omega
    rw [sum_congr rfl fun u _ => this u, sum_add_distrib, sum_boole, filter_mem_eq_inter, univ_inter]; rfl
  obtain ⟨S, iS, hS⟩ := twenty_up F.rays w' (by have := F.total; omega)
  have le : ∀ u, w' u ≤ w u := fun u => by simp only [w']; split_ifs <;> omega
  by_cases h : ∃ u ∈ S, u ∈ N
  · obtain ⟨u, uS, uN⟩ := h
    have : ∑ u ∈ S, w' u < ∑ u ∈ S, w u := sum_lt_sum (fun u _ => le u) ⟨u, uS, by have := F.pos u; simp only [w']; rw [ite_eq_left uN]; omega⟩
    have := F.seven S iS
    omega
  · push Not at h
    have vS : v ∉ S := fun hv => h v hv (mem_insert_self _ _)
    have no : ∀ u ∈ S, ⟪x v, x u⟫_ℝ ≠ 0 := fun u hu o => h u hu (mem_insert_of_mem (mem_nbrs.2 o))
    have := F.seven (insert v S) (by
      intro a ha b hb ab
      rcases mem_insert.1 ha with e | ha' <;> rcases mem_insert.1 hb with e' | hb'
      · exact absurd (e.trans e'.symm) ab
      · rw [e]; exact no b hb'
      · rw [e', real_inner_comm]; exact no a ha'
      · exact iS a ha' b hb' ab)
    rw [sum_insert vS] at this
    have := F.pos v
    have := sum_le_sum fun u (_ : u ∈ S) => le u
    omega

/-- The rays that are neither `v` nor its neighbours. -/
noncomputable def rest (x : V → E) (v : V) : Finset V := univ \ insert v (nbrs x v)

theorem mem_rest {u v : V} : u ∈ rest x v ↔ u ≠ v ∧ ⟪x v, x u⟫_ℝ ≠ 0 := by unfold rest; simp [mem_nbrs]

theorem Flat.split (F : Flat x w) (v : V) : ∑ u ∈ rest x v, w u + w v + q x w v = 23 := by
  have nv : v ∉ nbrs x v := fun h => ne_of_orth F.rays (mem_nbrs.1 h) rfl
  have := sum_sdiff (f := w) (subset_univ (insert v (nbrs x v)))
  rw [sum_insert nv, F.total] at this
  unfold rest q; omega

theorem base_map {P : Finset V} {t : Finset P} (B : IsB (fun u : P => x u) t) : IsB x (t.map (Function.Embedding.subtype fun v => v ∈ P)) := by
  refine ⟨by rw [card_map]; exact B.1, fun a ha b hb ab => ?_⟩
  obtain ⟨a, ha', rfl⟩ := mem_map.1 ha
  obtain ⟨b, hb', rfl⟩ := mem_map.1 hb
  exact B.2 a ha' b hb' fun e => ab (by rw [e])

/-- Fewer bases on fewer rays. -/
theorem tau_sub (x : V → E) (P : Finset V) (v : P) : tau (fun u : P => x u) v ≤ tau x v := by
  unfold tau
  rw [← card_map ⟨fun t : Finset P => t.map (Function.Embedding.subtype fun v => v ∈ P), map_injective _⟩]
  refine card_le_card fun t ht => ?_
  obtain ⟨t, h, rfl⟩ := mem_map.1 ht
  simp only [mem_filter, mem_univ, true_and] at h
  obtain ⟨B, vt⟩ := h
  exact mem_filter.2 ⟨mem_univ _, base_map B, mem_map.2 ⟨v, vt, rfl⟩⟩

/-- An independent set of `rest` and the ray itself. -/
theorem Flat.adjoin (F : Flat x w) (v : V) {S : Finset (rest x v)} (iS : Indep (fun u : rest x v => x u) S) : ∑ u ∈ S, w u + w v ≤ 7 := by
  let S' := S.map (Function.Embedding.subtype fun u => u ∈ rest x v)
  have vS : v ∉ S' := fun h => by obtain ⟨u, -, e⟩ := mem_map.1 h; exact (mem_rest.1 u.2).1 e
  have := F.seven (insert v S') (by
    intro a ha b hb ab
    rcases mem_insert.1 ha with rfl | ha <;> rcases mem_insert.1 hb with rfl | hb
    · exact absurd rfl ab
    · obtain ⟨u, -, rfl⟩ := mem_map.1 hb; exact (mem_rest.1 u.2).2
    · obtain ⟨u, -, rfl⟩ := mem_map.1 ha; rw [real_inner_comm]; exact (mem_rest.1 u.2).2
    · obtain ⟨a, ha', rfl⟩ := mem_map.1 ha
      obtain ⟨b, hb', rfl⟩ := mem_map.1 hb
      exact iS a ha' b hb' fun e => ab (by rw [e]))
  rw [sum_insert vS, sum_map] at this
  simp only [Function.Embedding.subtype_apply] at this
  omega

/-- Three rays at right angles. -/
theorem base3 (hx : BowTies.IsRays x) {a b c : V} (h1 : ⟪x a, x b⟫_ℝ = 0) (h2 : ⟪x a, x c⟫_ℝ = 0) (h3 : ⟪x b, x c⟫_ℝ = 0) : IsB x {a, b, c} := by
  refine ⟨card_eq_three.2 ⟨_, _, _, ne_of_orth hx h1, ne_of_orth hx h2, ne_of_orth hx h3, rfl⟩, ?_⟩
  intro u hu v hv uv
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | exact absurd rfl uv | assumption | (rw [real_inner_comm]; assumption)

/-! ### The intermediate fact -/

/-- **The intermediate fact**: two sets of rays of an exceptional system, each without right angles and without common neighbours, are avoided by an independent set of
weight six. -/
theorem six_avoids {g W L : List ℕ} {n : ℕ} (O : Ok g W L n) (I : Is x w g W n) {A B : Finset V}
    (hA : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0 ∧ ∀ c, ⟪x a, x c⟫_ℝ = 0 → ⟪x b, x c⟫_ℝ ≠ 0)
    (hB : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0 ∧ ∀ c, ⟪x a, x c⟫_ℝ = 0 → ⟪x b, x c⟫_ℝ ≠ 0) :
    ∃ S, Indep x S ∧ Disjoint S A ∧ Disjoint S B ∧ 6 ≤ ∑ v ∈ S, w v := by
  obtain ⟨e, he, hw⟩ := I
  -- the binary number of a set
  have code : ∀ A : Finset V, ∃ m : ℕ, ∀ c, m.testBit c = true ↔ ∃ h : c < n, e.symm ⟨c, h⟩ ∈ A := fun A => by
    refine ⟨Nat.ofBits fun i : Fin n => decide (e.symm i ∈ A), fun c => ?_⟩
    by_cases h : c < n
    · rw [Nat.testBit_ofBits_lt _ _ h]; simp [h]
    · rw [Nat.testBit_ofBits_ge _ _ (not_lt.1 h)]; simp [h]
  have ad : ∀ i j : Fin n, adj g i j = true ↔ ⟪x (e.symm i), x (e.symm j)⟫_ℝ = 0 := fun i j => by rw [he]; simp
  have loose : ∀ {A : Finset V} {m : ℕ}, (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0 ∧ ∀ c, ⟪x a, x c⟫_ℝ = 0 → ⟪x b, x c⟫_ℝ ≠ 0) →
      (∀ c, m.testBit c = true ↔ ∃ h : c < n, e.symm ⟨c, h⟩ ∈ A) → Loose g n m := by
    intro A m hA hm
    refine ⟨fun a h => ((hm a).1 h).1, fun a b ha hb ab => ?_, fun a b c ha hb ab ac => ?_⟩
    · obtain ⟨a1, a2⟩ := (hm a).1 ha
      obtain ⟨b1, b2⟩ := (hm b).1 hb
      by_contra k
      exact (hA _ a2 _ b2 fun h => ab (by simpa using h)).1 ((ad ⟨a, a1⟩ ⟨b, b1⟩).1 (by simpa using k))
    · obtain ⟨a1, a2⟩ := (hm a).1 ha
      obtain ⟨b1, b2⟩ := (hm b).1 hb
      have c1 := O.lt ac
      by_contra k
      exact (hA _ a2 _ b2 fun h => ab (by simpa using h)).2 _ ((ad ⟨a, a1⟩ ⟨c, c1⟩).1 ac) ((ad ⟨b, b1⟩ ⟨c, c1⟩).1 (by simpa using k))
  obtain ⟨m, hm⟩ := code A
  obtain ⟨m', hm'⟩ := code B
  obtain ⟨s, s1, s2, s3⟩ := O.six (loose hA hm) (loose hB hm')
  refine ⟨univ.filter fun v => s.testBit (e v) = true, fun a ha b hb ab o => ?_, disjoint_left.2 fun v hv k => ?_, disjoint_left.2 fun v hv k => ?_, ?_⟩
  · have := s1 (e a) (e b) (mem_filter.1 ha).2 (mem_filter.1 hb).2 (e a).2
    rw [(he a b).1 o] at this; exact Bool.noConfusion this
  · have := (s3 _ (mem_filter.1 hv).2).1
    rw [(hm _).2 ⟨(e v).2, by simpa using k⟩] at this; exact Bool.noConfusion this
  · have := (s3 _ (mem_filter.1 hv).2).2
    rw [(hm' _).2 ⟨(e v).2, by simpa using k⟩] at this; exact Bool.noConfusion this
  · rw [sum_filter, ← Equiv.sum_comp e.symm]
    refine s2.trans (le_of_eq (sum_congr rfl fun i _ => ?_))
    rw [(hw (e.symm i)).1]; simp

/-- In an exceptional system, one end of a right angle lies in a base. -/
theorem edge_covered {g W L : List ℕ} {n : ℕ} (hx : BowTies.IsRays x) (O : Ok g W L n) (I : Is x w g W n) {u v : V} (o : ⟪x u, x v⟫_ℝ = 0) : w u = tau x u ∨ w v = tau x v := by
  obtain ⟨e, he, hw⟩ := I
  obtain ⟨c, d, hc, hd, h1, h2⟩ := O.edge (e u).2 (e v).2 ((he u v).1 o)
  have key : ∀ v : V, adj g (e v) c = true → adj g (e v) d = true → w v = tau x v := fun v a b => by
    have o1 : ⟪x v, x (e.symm ⟨c, hc⟩)⟫_ℝ = 0 := (he _ _).2 (by simpa using a)
    have o2 : ⟪x v, x (e.symm ⟨d, hd⟩)⟫_ℝ = 0 := (he _ _).2 (by simpa using b)
    have o3 : ⟪x (e.symm ⟨c, hc⟩), x (e.symm ⟨d, hd⟩)⟫_ℝ = 0 := (he _ _).2 (by simpa using h1)
    have : 0 < tau x v := card_pos.2 ⟨{v, e.symm ⟨c, hc⟩, e.symm ⟨d, hd⟩}, mem_filter.2 ⟨mem_univ _, base3 hx o1 o2 o3, by simp⟩⟩
    have := (hw v).2; omega
  rcases h2 with h | h
  · exact Or.inl (key u h.1 h.2)
  · exact Or.inr (key v h.1 h.2)

/-! ### The bound on the neighbours -/

/-- Six in any exceptional system. -/
theorem six_any {g W L : List ℕ} {n : ℕ} (O : Ok g W L n) (I : Is x w g W n) : ∃ S, Indep x S ∧ 6 ≤ ∑ v ∈ S, w v := by
  obtain ⟨S, iS, -, -, h⟩ := six_avoids O I (A := ∅) (B := ∅) (by simp) (by simp)
  exact ⟨S, iS, h⟩

/-- **`q ≥ 2 w + 2`.** -/
theorem Flat.local (H : Nineteen) (F : Flat x w) (v : V) : 2 * w v + 2 ≤ q x w v := by
  by_contra k
  have sp := F.split v
  have dg := F.degree v
  have qd : #(nbrs x v) ≤ q x w v := by rw [card_eq_sum_ones]; exact sum_le_sum fun u _ => F.pos u
  let P := rest x v
  let y : P → E := fun u => x u
  have hy : BowTies.IsRays y := ⟨fun u => F.rays.1 u, fun u u' n => F.rays.2 u u' fun e => n (Subtype.ext e)⟩
  have sP : ∑ u : P, w u = ∑ u ∈ rest x v, w u := sum_coe_sort P w
  have pv := F.pos v
  have ty : ∀ u : P, tau y u ≤ w u := fun u => (tau_sub x P u).trans (F.bases u)
  by_cases big : 22 ≤ ∑ u : P, w u
  · omega
  rcases H P y (fun u => w u) hy (fun u => F.pos u) ty (by omega) with ⟨S, iS, hS⟩ | ⟨h19, I⟩
  · have a : (∑ u ∈ S, w u.1) + w v ≤ 7 := F.adjoin v iS
    have b : ∑ u : P, w u.1 ≤ 3 * ∑ u ∈ S, w u.1 := hS
    omega
  have noL : ∀ {g W L : List ℕ} {n : ℕ}, Ok g W L n → Is y (fun u : P => w u) g W n → False := by
    intro g W L n O I
    obtain ⟨S, iS, hS⟩ := six_any O I
    have a : (∑ u ∈ S, w u.1) + w v ≤ 7 := F.adjoin v iS
    have hS : 6 ≤ ∑ u ∈ S, w u.1 := hS
    have h19 : ∑ u : P, w u.1 = 19 := h19
    have w1 : w v = 1 := by omega
    have q3 : q x w v = 3 := by omega
    have c3 : #(nbrs x v) = 3 := by omega
    have w1' : ∀ u ∈ nbrs x v, w u = 1 := fun u hu => by
      by_contra ne
      have : ∑ u ∈ nbrs x v, 1 < ∑ u ∈ nbrs x v, w u := sum_lt_sum (fun u _ => F.pos u) ⟨u, hu, by have := F.pos u; omega⟩
      have e : ∑ u ∈ nbrs x v, 1 = #(nbrs x v) := by simp
      unfold q at q3; omega
    -- two neighbours that are not at a right angle
    obtain ⟨a, b, a1, b1, ab, nab⟩ : ∃ a b, a ∈ nbrs x v ∧ b ∈ nbrs x v ∧ a ≠ b ∧ ⟪x a, x b⟫_ℝ ≠ 0 := by
      obtain ⟨a, b, c, ab, ac, bc, e⟩ := card_eq_three.1 c3
      have a1 : a ∈ nbrs x v := by rw [e]; simp
      have b1 : b ∈ nbrs x v := by rw [e]; simp
      have c1 : c ∈ nbrs x v := by rw [e]; simp
      by_cases o : ⟪x a, x b⟫_ℝ = 0
      · refine ⟨a, c, a1, c1, ac, fun o' => bc ?_⟩
        exact common F.rays (ne_of_orth F.rays (mem_nbrs.1 a1)) (mem_nbrs.1 b1) (mem_nbrs.1 c1) o o'
      · exact ⟨a, b, a1, b1, ab, o⟩
    -- the neighbours of `a` in the rest
    have lo : ∀ a ∈ nbrs x v, ∀ p ∈ univ.filter (fun u : P => ⟪x a, x u⟫_ℝ = 0), ∀ r ∈ univ.filter (fun u : P => ⟪x a, x u⟫_ℝ = 0), p ≠ r →
        ⟪y p, y r⟫_ℝ ≠ 0 ∧ ∀ c, ⟪y p, y c⟫_ℝ = 0 → ⟪y r, y c⟫_ℝ ≠ 0 := by
      intro a ha p hp r hr pr
      have op := (mem_filter.1 hp).2
      have or := (mem_filter.1 hr).2
      have aP : ∀ u : P, u.1 ≠ a := fun u e => (mem_rest.1 u.2).2 (by rw [e]; exact mem_nbrs.1 ha)
      refine ⟨fun o => ?_, fun c o1 o2 => ?_⟩
      · -- a base outside the system
        have more : ∀ {p r : P}, ⟪x a, x p⟫_ℝ = 0 → ⟪x a, x r⟫_ℝ = 0 → ⟪x p, x r⟫_ℝ = 0 → tau y p < tau x p := by
          intro p r op or o
          have B : IsB x {a, p.1, r.1} := base3 F.rays op or o
          unfold tau
          rw [← card_map ⟨fun t : Finset P => t.map (Function.Embedding.subtype fun v => v ∈ P), map_injective _⟩]
          refine card_lt_card ((ssubset_iff_of_subset fun t ht => ?_).2 ⟨{a, p.1, r.1}, mem_filter.2 ⟨mem_univ _, B, by simp⟩, fun h => ?_⟩)
          · obtain ⟨t, h, rfl⟩ := mem_map.1 ht
            simp only [mem_filter, mem_univ, true_and] at h
            exact mem_filter.2 ⟨mem_univ _, base_map h.1, mem_map.2 ⟨p, h.2, rfl⟩⟩
          · obtain ⟨t, -, e⟩ := mem_map.1 h
            have : a ∈ t.map (Function.Embedding.subtype fun v => v ∈ P) := by
              change _ = _ at e
              simp only [Function.Embedding.coeFn_mk] at e
              rw [e]; simp
            obtain ⟨u, -, e⟩ := mem_map.1 this
            exact aP u e
        rcases edge_covered hy O I o with h | h
        · have := more op or o; have := F.bases p; have h' : w p = tau y p := h; omega
        · have := more or op (by rw [real_inner_comm]; exact o); have := F.bases r; have h' : w r = tau y r := h; omega
      · exact aP c (common F.rays (fun e => pr (Subtype.ext e)) o1 (by rw [real_inner_comm]; exact op) o2 (by rw [real_inner_comm]; exact or))
    obtain ⟨S, iS, d1, d2, h6⟩ := six_avoids O I (lo a a1) (lo b b1)
    let S' := S.map (Function.Embedding.subtype fun u => u ∈ P)
    have nS : ∀ c ∈ nbrs x v, c ∉ S' := fun c hc h => by
      obtain ⟨u, -, e⟩ := mem_map.1 h
      have e : u.1 = c := e
      exact (mem_rest.1 u.2).2 (by rw [e]; exact mem_nbrs.1 hc)
    have oa : ∀ u ∈ S', ⟪x a, x u⟫_ℝ ≠ 0 ∧ ⟪x b, x u⟫_ℝ ≠ 0 := fun u hu => by
      obtain ⟨u, h, rfl⟩ := mem_map.1 hu
      exact ⟨fun o => disjoint_left.1 d1 h (mem_filter.2 ⟨mem_univ _, o⟩), fun o => disjoint_left.1 d2 h (mem_filter.2 ⟨mem_univ _, o⟩)⟩
    have bS : b ∉ S' := nS b b1
    have aS : a ∉ insert b S' := fun h => (mem_insert.1 h).elim ab (nS a a1)
    have sym : ∀ {c d : V}, ⟪x c, x d⟫_ℝ ≠ 0 → ⟪x d, x c⟫_ℝ ≠ 0 := fun h => by rwa [real_inner_comm]
    have := F.seven (insert a (insert b S')) (by
      intro c hc d hd cd
      rcases mem_insert.1 hc with e | hc' <;> rcases mem_insert.1 hd with e' | hd'
      · exact absurd (e.trans e'.symm) cd
      · rw [e]; rcases mem_insert.1 hd' with e' | hd'
        · rw [e']; exact nab
        · exact (oa d hd').1
      · rw [e']; rcases mem_insert.1 hc' with e | hc'
        · rw [e]; exact sym nab
        · exact sym (oa c hc').1
      · rcases mem_insert.1 hc' with e | hc' <;> rcases mem_insert.1 hd' with e' | hd'
        · exact absurd (e.trans e'.symm) cd
        · rw [e]; exact (oa d hd').2
        · rw [e']; exact sym (oa c hc').2
        · obtain ⟨c, hc1, rfl⟩ := mem_map.1 hc'
          obtain ⟨d, hd1, rfl⟩ := mem_map.1 hd'
          exact iS c hc1 d hd1 fun e => cd (by rw [e]))
    rw [sum_insert aS, sum_insert bS, sum_map, w1' a a1, w1' b b1] at this
    simp only [Function.Embedding.subtype_apply] at this
    omega
  rcases I with I | I
  · exact noL ok16 I
  · exact noL ok19 I

/-! ### Section 2 -/

/-- At least four rays are not neighbours. -/
theorem Flat.four (F : Flat x w) (v : V) : 4 ≤ #(rest x v) := by
  have hx := F.rays
  have hvv : ∀ {u v : V}, ⟪x u, x v⟫_ℝ = 0 → u ≠ v := fun h => ne_of_orth hx h
  have sym : ∀ {c d : V}, ⟪x c, x d⟫_ℝ = 0 → ⟪x d, x c⟫_ℝ = 0 := fun h => by rwa [real_inner_comm]
  -- the neighbours of a neighbour, in the rest and not
  let N := nbrs x v
  let f : V → Finset V := fun u => (nbrs x u) ∩ rest x v
  have one : ∀ u ∈ N, #((nbrs x u) ∩ N) ≤ 1 := fun u hu => card_le_one.2 fun a ha b hb => by
    obtain ⟨a1, a2⟩ := mem_inter.1 ha
    obtain ⟨b1, b2⟩ := mem_inter.1 hb
    exact common hx (hvv (mem_nbrs.1 hu)) (mem_nbrs.1 a2) (mem_nbrs.1 b2) (mem_nbrs.1 a1) (mem_nbrs.1 b1)
  have cf : ∀ u ∈ N, 3 ≤ #(f u) + #((nbrs x u) ∩ N) + 1 := fun u hu => by
    have : nbrs x u ⊆ f u ∪ ((nbrs x u) ∩ N) ∪ {v} := fun y hy => by
      by_cases e : y = v
      · simp [e]
      · by_cases o : ⟪x v, x y⟫_ℝ = 0
        · exact mem_union_left _ (mem_union_right _ (mem_inter.2 ⟨hy, mem_nbrs.2 o⟩))
        · exact mem_union_left _ (mem_union_left _ (mem_inter.2 ⟨hy, mem_rest.2 ⟨e, o⟩⟩))
    have a := (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    rw [card_singleton] at a
    exact (F.degree u).trans a
  have dis : (↑N : Set V).PairwiseDisjoint f := fun a ha b hb ab => disjoint_left.2 fun y h1 h2 => by
    obtain ⟨y1, y2⟩ := mem_inter.1 h1
    obtain ⟨y3, -⟩ := mem_inter.1 h2
    exact ab (common hx (mem_rest.1 y2).1.symm (mem_nbrs.1 ha) (mem_nbrs.1 hb) (sym (mem_nbrs.1 y1)) (sym (mem_nbrs.1 y3)))
  have sub : N.biUnion f ⊆ rest x v := biUnion_subset.2 fun u _ => inter_subset_right
  have le := card_le_card sub
  rw [card_biUnion dis] at le
  have l1 : ∀ u ∈ N, 1 ≤ #(f u) := fun u hu => by have := one u hu; have := cf u hu; omega
  have l2 := sum_le_sum l1
  have e : ∑ u ∈ N, 1 = #N := by simp
  have dg := F.degree v
  by_contra k
  have c3 : #N = 3 := by change 3 ≤ #N at dg; omega
  have f1 : ∀ u ∈ N, #(f u) = 1 := fun u hu => by
    by_contra ne
    have : ∑ u ∈ N, 1 < ∑ u ∈ N, #(f u) := sum_lt_sum l1 ⟨u, hu, by have := l1 u hu; omega⟩
    omega
  -- three neighbours, each with a mate among them
  obtain ⟨a, b, c, ab, ac, bc, e⟩ := card_eq_three.1 c3
  have mate : ∀ u ∈ N, ∃ m ∈ N, ⟪x u, x m⟫_ℝ = 0 := fun u hu => by
    have : 0 < #((nbrs x u) ∩ N) := by have := cf u hu; have := f1 u hu; omega
    obtain ⟨m, hm⟩ := card_pos.1 this
    exact ⟨m, (mem_inter.1 hm).2, mem_nbrs.1 (mem_inter.1 hm).1⟩
  have uni : ∀ u ∈ N, ∀ m ∈ N, ∀ m' ∈ N, ⟪x u, x m⟫_ℝ = 0 → ⟪x u, x m'⟫_ℝ = 0 → m = m' := fun u hu m hm m' hm' o o' =>
    card_le_one.1 (one u hu) m (mem_inter.2 ⟨mem_nbrs.2 o, hm⟩) m' (mem_inter.2 ⟨mem_nbrs.2 o', hm'⟩)
  have aN : a ∈ N := by rw [e]; simp
  have bN : b ∈ N := by rw [e]; simp
  have cN : c ∈ N := by rw [e]; simp
  have mem : ∀ m ∈ N, m = a ∨ m = b ∨ m = c := fun m hm => by rw [e] at hm; simpa using hm
  obtain ⟨m, mN, om⟩ := mate a aN
  rcases mem m mN with rfl | rfl | rfl
  · exact hvv om rfl
  · obtain ⟨m', mN', om'⟩ := mate c cN
    rcases mem m' mN' with rfl | rfl | rfl
    · exact bc (uni m' aN m bN c cN om (sym om'))
    · exact ac (uni m' bN a aN c cN (sym om) (sym om'))
    · exact hvv om' rfl
  · obtain ⟨m', mN', om'⟩ := mate b bN
    rcases mem m' mN' with rfl | rfl | rfl
    · exact bc (uni m' aN b bN m cN (sym om') om)
    · exact hvv om' rfl
    · exact ab (uni m' cN a aN b bN (sym om) (sym om'))

/-- **The theorem, part 2.**  All weights are one or two; every degree is at least three; `q ≥ 2 w + 2`; the rays apart from a ray of weight two and its neighbours have
weight at most fifteen; without weights two every degree is at least four. -/
theorem flat (H : Nineteen) (N : NoHeavy) (F : Flat x w) :
    (∀ v, w v = 1 ∨ w v = 2) ∧ (∀ v, 3 ≤ #(nbrs x v)) ∧ (∀ v, 2 * w v + 2 ≤ q x w v) ∧ (∀ v, w v = 2 → ∑ u ∈ rest x v, w u ≤ 15) ∧
      ((∀ v, w v = 1) → ∀ v, 4 ≤ #(nbrs x v)) := by
  have lo := F.local H
  refine ⟨?_, F.degree, lo, fun v h => by have := F.split v; have := lo v; omega, fun h v => ?_⟩
  · haveI : Nonempty V := by
      by_contra k
      rw [not_nonempty_iff] at k
      have := F.total; simp at this
    obtain ⟨o, ho⟩ := Finite.exists_max w
    have no := N V x w F F.degree lo o ho
    have sp := F.split o
    have l := lo o
    have f4 := F.four o
    have c : #(rest x o) ≤ ∑ u ∈ rest x o, w u := by rw [card_eq_sum_ones]; exact sum_le_sum fun u _ => F.pos u
    intro v
    have := ho v
    have := F.pos v
    omega
  · have := lo v
    have e : q x w v = #(nbrs x v) := by unfold q; rw [sum_congr rfl fun u _ => h u]; simp
    have := h v
    omega

end WeightTwentyThree
