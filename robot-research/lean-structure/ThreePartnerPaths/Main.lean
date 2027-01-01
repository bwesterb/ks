import OddCycleMoves.Main
import OddCycleMoves.Rays

/-! # At most three paths of partners through thirteen bases (math-model 107h) -/

open scoped Classical
open SimpleGraph Finset
open TriangleRules (E IsKS orthGraph)
open TwoThreefold (bases)
open OddCycleMoves

namespace ThreePartnerPaths

/-- The number of marks, and the number of paths (the components of the graph of marks and common edges), for `K = G - D`. -/
noncomputable def marks {V : Type} [Fintype V] (G : SimpleGraph V) (D : Finset V) : ℕ := #{v | Mark (rem G D) v}
noncomputable def paths {V : Type} [Fintype V] (G : SimpleGraph V) (D : Finset V) : ℕ := Fintype.card (moves (rem G D)).ConnectedComponent

/-- **The graphs of sections 1 and 2**: `K = G - D` is not bipartite, has a mark, and its marks and common edges form paths (no cycle). -/
structure Cut {V : Type} [Fintype V] (G : SimpleGraph V) (D : Finset V) : Prop where
  odd : ¬Two (rem G D)
  mark : ∃ v, Mark (rem G D) v
  acyclic : (moves (rem G D)).IsAcyclic
  deg : ∀ v, (moves (rem G D)).degree v ≤ 2

/-- **One row for an exact transversal**, `b = 0`: no uncolourable system of at most 30 covered rays has `T` bases and a `D` meeting every base once such that `K = G - D` has `k` vertices,
`ℓ` marks, all in at least two bases, and exactly four paths. -/
def RowExact (T ℓ k : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → (∀ v, ∃ t ∈ bases (orthGraph x), v ∈ t) → Fintype.card V ≤ 30 → #(bases (orthGraph x)) = T → ∀ D : Finset V,
    Exact (bases (orthGraph x)) D → Cut (orthGraph x) D → (∀ v, Mark (rem (orthGraph x) D) v → 2 ≤ mul (bases (orthGraph x)) v) →
    #(univ \ D) = k → marks (orthGraph x) D = ℓ → paths (orthGraph x) D ≠ 4

/-- **One row with one base met twice**, `b = 1`: every ray is in at most two bases, `C` has no right angle inside and `D = C ∪ {y}` meets one base twice and every other once. -/
def RowTwice (T ℓ k : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → (∀ v, ∃ t ∈ bases (orthGraph x), v ∈ t) → Fintype.card V ≤ 30 → #(bases (orthGraph x)) = T → Flat (bases (orthGraph x)) →
    ∀ (y : V) (C : Finset V), y ∉ C → (∀ a ∈ C, ∀ b ∈ C, ¬(orthGraph x).Adj a b) → (∃ t ∈ bases (orthGraph x), #(t ∩ insert y C) = 2 ∧ ∀ s ∈ bases (orthGraph x), s ≠ t → #(s ∩ insert y C) = 1) →
    Cut (orthGraph x) (insert y C) → (∀ v, Mark (rem (orthGraph x) (insert y C)) v → mul (bases (orthGraph x)) v = 2) →
    #(univ \ insert y C) = k → marks (orthGraph x) (insert y C) = ℓ → paths (orthGraph x) (insert y C) ≠ 4

/-- **The run of 107h**: the seven rows of the first table of section 3, each with every completion excluded (section 5). -/
structure Run : Prop where
  a : RowExact 12 4 20
  b : RowExact 13 4 20
  c : RowExact 13 4 21
  d : RowExact 13 4 22
  e : RowExact 13 5 21
  f : RowTwice 13 4 20
  g : RowTwice 13 4 21

variable {V : Type} [Fintype V] {x : V → E}

/-- **The counting of section 1**: with at most thirteen bases only the seven rows have four paths, and none has more. -/
theorem rows {T b ℓ g k : ℕ} (hT : T ≤ 13) (hb : b ≤ 1) (gl : g ≤ ℓ) (lo : ℓ + 4 * g ≤ k) (hi : k + ℓ + b ≤ 2 * T) (g4 : 4 ≤ g) :
    g = 4 ∧ ((b = 0 ∧ T = 12 ∧ ℓ = 4 ∧ k = 20) ∨ (b = 0 ∧ T = 13 ∧ ℓ = 4 ∧ k = 20) ∨ (b = 0 ∧ T = 13 ∧ ℓ = 4 ∧ k = 21) ∨ (b = 0 ∧ T = 13 ∧ ℓ = 4 ∧ k = 22) ∨
      (b = 0 ∧ T = 13 ∧ ℓ = 5 ∧ k = 21) ∨ (b = 1 ∧ T = 13 ∧ ℓ = 4 ∧ k = 20) ∨ (b = 1 ∧ T = 13 ∧ ℓ = 4 ∧ k = 21)) := by omega

/-- **The conclusion**: an odd cycle, or at most three paths. -/
def CycleOrThree (K : SimpleGraph V) : Prop :=
  (∃ n f, Ring K n f ∧ (∀ v, Mark K v ↔ ∃ i < n, f i = v) ∧ ∀ v w, Common K v w ↔ ∃ i < n, s(f i, f (i + 1)) = s(v, w)) ∨
  ((moves K).IsAcyclic ∧ (∀ v, (moves K).degree v ≤ 2) ∧ Fintype.card (moves K).ConnectedComponent ≤ 3)

/-! ### Counting for any multiplicities -/

section sys
variable {G : SimpleGraph V} {B : Finset (Finset V)}

theorem girth_of (S : Sys G B) {D : Finset V} (meets : ∀ t ∈ B, 1 ≤ #(t ∩ D)) : Girth (rem G D) where
  tri a b c h1 h2 h3 := by
    obtain ⟨t, ht, a1, b1, c1⟩ := S.all a b c h1.1 h2.1 h3.1
    obtain ⟨r, hr⟩ := card_pos.1 (meets t ht)
    have hr := mem_inter.1 hr
    have e := eq_of_subset_of_card_le (s := {a, b, c}) (t := t) (fun z hz => by
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption) (by rw [(S.clique t ht).1, card_eq_three.2 ⟨a, b, c, h1.1.ne, h3.1.ne, h2.1.ne, rfl⟩])
    have q := hr.1
    rw [← e] at q
    simp only [mem_insert, mem_singleton] at q
    rcases q with rfl | rfl | rfl
    exacts [h1.2.1 hr.2, h1.2.2 hr.2, h2.2.2 hr.2]
  sq a b c d h1 h2 k1 k2 k3 k4 := S.sq a b c d h1 h2 k1.1 k2.1 k3.1 k4.1

/-- `|K| + ℓ ≤ 2 T - b`, if the marks are in at least two bases. -/
theorem count_of (S : Sys G B) {D : Finset V} {b : ℕ} (odd : ¬Two (rem G D)) (two : ∀ v, Mark (rem G D) v → 2 ≤ mul B v) (total : ∑ t ∈ B, #(t ∩ D) = #B + b) :
    #(univ \ D) + #{v | Mark (rem G D) v} + b ≤ 2 * #B := by
  have e : ∑ v ∈ univ \ D, mul B v + (#B + b) = 3 * #B := by
    rw [OddCycleMoves.sum_mul, ← total, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun t ht => ?_
    rw [show t ∩ (univ \ D) = t \ D by ext; simp, card_sdiff_add_card_inter, (S.clique t ht).1]
  have le : ∑ v ∈ univ \ D, (1 + if Mark (rem G D) v then 1 else 0) ≤ ∑ v ∈ univ \ D, mul B v := by
    refine sum_le_sum fun v _ => ?_
    split_ifs with m
    · exact two v m
    · obtain ⟨t, ht, vt⟩ := S.covered v
      exact card_pos.2 ⟨t, mem_filter.2 ⟨ht, vt⟩⟩
  rw [sum_add_distrib, ← card_eq_sum_ones, ← card_filter] at le
  have : (univ \ D).filter (fun v => Mark (rem G D) v) = (univ.filter fun v => Mark (rem G D) v) := by
    ext v; simp only [mem_filter, mem_sdiff, mem_univ, true_and, and_iff_right_iff_imp]; exact fun m => m.notMem odd
  rw [this] at le
  omega

/-- **107g with its choice kept**: with `b = 1` the set `D` meets one base twice and every other once. -/
theorem choice (S : Sys G B) (fl : Flat B) (h : ∃ x y c, x ≠ y ∧ Proper G {x, y} c) :
    ∃ x y c j b, x ≠ y ∧ Proper G {x, y} c ∧ b ≤ 1 ∧ (b = 0 → Exact B (insert x (cls {x, y} c j))) ∧ Partner G x (cls {x, y} c j) y ∧ (b = 1 → Good G B (insert x (cls {x, y} c j)) 1) := by
  have sw : ∀ x y : V, ({x, y} : Finset V) = {y, x} := fun x y => pair_comm x y
  have my : ∀ x y c j, x ≠ y → Proper G {x, y} c → Partner G x (cls {x, y} c j) y := fun x y c j xy p => ⟨xy.symm, notMem_cls (by simp), c, j, p, rfl⟩
  by_cases no : ∀ x y c, x ≠ y → Proper G {x, y} c → ∀ h ∈ ({x, y} : Finset V), ∀ j, ¬Exact B (insert h (cls {x, y} c j))
  · obtain ⟨x, y, c, xy, p⟩ := h
    have sh := shared_holes S fl xy p (no x y c xy p)
    have f := S.failures p
    rw [sum_pair xy, sh.1, sh.2, Fin.sum_univ_three] at f
    have f0 := S.fails p 0; have f1 := S.fails p 1; have f2 := S.fails p 2
    obtain ⟨j, hj⟩ : ∃ j, #(bad B {x, y} c j) = 1 := by
      by_contra k
      push Not at k
      have := k 0; have := k 1; have := k 2; omega
    obtain ⟨t₀, e⟩ := card_eq_one.1 hj
    have m0 := mem_filter.1 (e ▸ mem_singleton_self t₀ : t₀ ∈ bad B {x, y} c j)
    -- a base without a hole has all three labels
    have hole : x ∈ t₀ ∨ y ∈ t₀ := by
      by_contra k
      rw [not_or] at k
      have inj : #(t₀.image c) = 3 := by
        rw [card_image_of_injOn fun r hr s hs q => ?_, (S.clique t₀ m0.1).1]
        by_contra n
        have nh : ∀ r ∈ t₀, r ∉ ({x, y} : Finset V) := fun r hr q => by
          simp only [mem_insert, mem_singleton] at q
          rcases q with rfl | rfl
          exacts [k.1 hr, k.2 hr]
        exact p r s (nh r hr) (nh s hs) ((S.clique t₀ m0.1).2 r hr s hs n) q
      have all : t₀.image c = univ := eq_univ_of_card _ (by rw [inj, Fintype.card_fin])
      obtain ⟨r, hr, q⟩ := mem_image.1 (all ▸ mem_univ j)
      refine m0.2 r hr (fun z => ?_) q
      simp only [mem_insert, mem_singleton] at z
      rcases z with rfl | rfl
      exacts [k.1 hr, k.2 hr]
    rcases hole with h0 | h0
    · exact ⟨x, y, c, j, 1, xy, p, le_rfl, fun q => absurd q one_ne_zero, my x y c j xy p, fun _ => case_two S fl no xy p e h0⟩
    · rw [sw x y] at p e
      exact ⟨y, x, c, j, 1, xy.symm, p, le_rfl, fun q => absurd q one_ne_zero, my y x c j xy.symm p, fun _ => case_two S fl no xy.symm p e h0⟩
  · push Not at no
    obtain ⟨x, y, c, xy, p, h, hh, j, e⟩ := no
    simp only [mem_insert, mem_singleton] at hh
    rcases hh with rfl | rfl
    · exact ⟨h, y, c, j, 0, xy, p, zero_le_one, fun _ => e, my h y c j xy p, fun q => absurd q zero_ne_one⟩
    · rw [sw x h] at p e
      exact ⟨h, x, c, j, 0, xy.symm, p, zero_le_one, fun _ => e, my h x c j xy.symm p, fun q => absurd q zero_ne_one⟩

/-- If the numbers in the bases are at least one and add up to one more than the number of bases, one of them is two. -/
theorem one_twice {D : Finset V} (meets : ∀ t ∈ B, 1 ≤ #(t ∩ D)) (total : ∑ t ∈ B, #(t ∩ D) = #B + 1) : ∃ t ∈ B, #(t ∩ D) = 2 ∧ ∀ s ∈ B, s ≠ t → #(s ∩ D) = 1 := by
  obtain ⟨t, ht, n⟩ : ∃ t ∈ B, #(t ∩ D) ≠ 1 := by
    by_contra k
    push Not at k
    rw [sum_congr rfl k, sum_const, smul_eq_mul, mul_one] at total; omega
  have e := add_sum_erase B (fun t => #(t ∩ D)) ht
  have l : ∀ s ∈ B.erase t, 1 ≤ #(s ∩ D) := fun s hs => meets s (mem_erase.1 hs).2
  have l1 := card_nsmul_le_sum _ _ _ l
  have c := card_erase_add_one ht
  have mt := meets t ht
  simp only [smul_eq_mul, mul_one] at l1
  refine ⟨t, ht, by omega, fun s hs st => ?_⟩
  have hs' := mem_erase.2 ⟨st, hs⟩
  have e2 := add_sum_erase (B.erase t) (fun t => #(t ∩ D)) hs'
  have l2 := card_nsmul_le_sum ((B.erase t).erase s) (fun t => #(t ∩ D)) 1 fun r hr => l r (mem_erase.1 hr).2
  have c2 := card_erase_add_one hs'
  have ms := meets s hs
  simp only [smul_eq_mul, mul_one] at l2
  omega

theorem paths_le_marks (D : Finset V) : paths G D ≤ marks G D := by
  unfold paths marks
  rw [← Fintype.card_subtype]
  exact Fintype.card_le_of_surjective (moves (rem G D)).connectedComponentMk fun c => c.ind fun v => ⟨v, rfl⟩

end sys

/-! ### The theorems -/

/-- **The general version**: any exact transversal `D`, any multiplicities, at most thirteen bases, at most 30 covered rays.  If some vertex meets every odd cycle of `K = G - D` (that is,
the deletion of some vertex makes `K` bipartite), then the vertices and edges in every odd cycle form an odd cycle or at most three paths. -/
theorem exact (R : Run) (h : IsKS x) (cov : ∀ v, ∃ t ∈ bases (orthGraph x), v ∈ t) (h30 : Fintype.card V ≤ 30) (hT : #(bases (orthGraph x)) ≤ 13) {D : Finset V}
    (e : Exact (bases (orthGraph x)) D) (m : ∃ v, Mark (rem (orthGraph x) D) v) : CycleOrThree (rem (orthGraph x) D) := by
  have S := sys_of_rays h cov
  have sh := fun v (m : Mark (rem (orthGraph x) D) v) => e.shared S m
  have tot : ∑ t ∈ bases (orthGraph x), #(t ∩ D) = #(bases (orthGraph x)) + 0 := by rw [sum_congr rfl e, sum_const, smul_eq_mul, mul_one, add_zero]
  have c := count_of S (e.not_two S) sh tot
  rcases shape_le (girth_of S fun t ht => (e t ht).ge) (e.not_two S) m (univ \ D) (fun v w a => mem_sdiff.2 ⟨mem_univ _, a.2.1⟩) with ⟨h1, -⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl h1
  refine Or.inr ⟨h1, h2, ?_⟩
  by_contra n
  have pm := paths_le_marks (G := orthGraph x) D
  have cut : Cut (orthGraph x) D := ⟨e.not_two S, m, h1, h2⟩
  obtain ⟨g, r⟩ := rows (T := #(bases (orthGraph x))) (b := 0) (ℓ := marks (orthGraph x) D) (g := paths (orthGraph x) D) (k := #(univ \ D)) hT (by omega) pm h3 c (not_le.1 n)
  rcases r with ⟨-, r1, r2, r3⟩ | ⟨-, r1, r2, r3⟩ | ⟨-, r1, r2, r3⟩ | ⟨-, r1, r2, r3⟩ | ⟨-, r1, r2, r3⟩ | ⟨r0, -⟩ | ⟨r0, -⟩
  · exact R.a x h cov h30 r1 D e cut sh r3 r2 g
  · exact R.b x h cov h30 r1 D e cut sh r3 r2 g
  · exact R.c x h cov h30 r1 D e cut sh r3 r2 g
  · exact R.d x h cov h30 r1 D e cut sh r3 r2 g
  · exact R.e x h cov h30 r1 D e cut sh r3 r2 g
  · omega
  · omega

/-- **The second case of 107g**: `D = C ∪ {y}` meets one base twice. -/
theorem twice (R : Run) (h : IsKS x) (cov : ∀ v, ∃ t ∈ bases (orthGraph x), v ∈ t) (h30 : Fintype.card V ≤ 30) (hT : #(bases (orthGraph x)) ≤ 13) (fl : Flat (bases (orthGraph x))) {y : V}
    {C : Finset V} (yC : y ∉ C) (iC : ∀ a ∈ C, ∀ b ∈ C, ¬(orthGraph x).Adj a b) (g : Good (orthGraph x) (bases (orthGraph x)) (insert y C) 1)
    (m : ∃ v, Mark (rem (orthGraph x) (insert y C)) v) : CycleOrThree (rem (orthGraph x) (insert y C)) := by
  have S := sys_of_rays h cov
  have c := g.count S
  rcases shape_le (g.girth S) g.odd m (univ \ insert y C) (fun v w a => mem_sdiff.2 ⟨mem_univ _, a.2.1⟩) with ⟨h1, -⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl h1
  refine Or.inr ⟨h1, h2, ?_⟩
  by_contra n
  have pm := paths_le_marks (G := orthGraph x) (insert y C)
  have cut : Cut (orthGraph x) (insert y C) := ⟨g.odd, m, h1, h2⟩
  have o := one_twice g.meets g.total
  obtain ⟨g4, r⟩ := rows (T := #(bases (orthGraph x))) (b := 1) (ℓ := marks (orthGraph x) (insert y C)) (g := paths (orthGraph x) (insert y C)) (k := #(univ \ insert y C)) hT le_rfl pm h3 c
    (not_le.1 n)
  rcases r with ⟨r0, -⟩ | ⟨r0, -⟩ | ⟨r0, -⟩ | ⟨r0, -⟩ | ⟨r0, -⟩ | ⟨-, r1, r2, r3⟩ | ⟨-, r1, r2, r3⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact R.f x h cov h30 r1 fl y C yC iC o cut g.two r3 r2 g4
  · exact R.g x h cov h30 r1 fl y C yC iC o cut g.two r3 r2 g4

/-- A graph with more vertices than components has an edge. -/
theorem edge_of {L : Type} [Fintype L] (M : SimpleGraph L) (h : Fintype.card M.ConnectedComponent < Fintype.card L) : ∃ a b, M.Adj a b := by
  by_contra k
  push Not at k
  refine absurd (Fintype.card_le_of_injective M.connectedComponentMk fun a b e => ?_) (not_le.2 h)
  obtain ⟨p⟩ := ConnectedComponent.exact e
  cases p with
  | nil => rfl
  | cons a _ => exact absurd a (k _ _)

/-- **The theorem of 107h.**  At most 30 rays, all covered, at most thirteen bases, every ray in at most two bases, and a proper labelling off two holes.  Then there are such a labelling, a
hole `y` and a class `C` of it, an exact transversal `C ∪ {y}` if 107g gives one, for which the possible second holes (`partner_iff`) and the direct moves keeping `C` (`move_iff`) form an
odd cycle or at most three paths.  With four or more such holes there is a move, and it is on a base. -/
theorem three_paths (R : Run) (h : IsKS x) (cov : ∀ v, ∃ t ∈ bases (orthGraph x), v ∈ t) (h30 : Fintype.card V ≤ 30) (hT : #(bases (orthGraph x)) ≤ 13) (fl : Flat (bases (orthGraph x)))
    (two : ∃ u w c, u ≠ w ∧ Proper (orthGraph x) {u, w} c) :
    ∃ y z c j, y ≠ z ∧ Proper (orthGraph x) {y, z} c ∧
      (∀ v, Partner (orthGraph x) y (cls {y, z} c j) v ↔ Mark (rem (orthGraph x) (insert y (cls {y, z} c j))) v) ∧
      (∀ v w, MoveTo (orthGraph x) y (cls {y, z} c j) v w ↔ Common (rem (orthGraph x) (insert y (cls {y, z} c j))) v w) ∧
      CycleOrThree (rem (orthGraph x) (insert y (cls {y, z} c j))) ∧
      (4 ≤ #{v | Partner (orthGraph x) y (cls {y, z} c j) v} → ∃ v w, MoveTo (orthGraph x) y (cls {y, z} c j) v w ∧ ∃ t ∈ bases (orthGraph x), v ∈ t ∧ w ∈ t) := by
  have S := sys_of_rays h cov
  obtain ⟨y, z, c, j, b, yz, p, hb, h0, pa, h1⟩ := choice S fl two
  refine ⟨y, z, c, j, yz, p, ?_⟩
  set C := cls {y, z} c j with hC
  have yC : y ∉ C := notMem_cls (by simp)
  have iC : ∀ a ∈ C, ∀ b ∈ C, ¬(orthGraph x).Adj a b := fun a ha b hb k => by
    have ha := (mem_filter.1 ha).2; have hb := (mem_filter.1 hb).2
    exact p a b ha.1 hb.1 k (ha.2.trans hb.2.symm)
  have odd : ¬Two (rem (orthGraph x) (insert y C)) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with e | e
    exacts [(h0 e).not_two S, (h1 e).odd]
  have opp : ∀ v, Mark (rem (orthGraph x) (insert y C)) v → Opposite (orthGraph x) (bases (orthGraph x)) (insert y C) v := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with e | e
    exacts [fun v m => (h0 e).opposite S m, (h1 e).opp]
  have P := fun v => partner_iff (v := v) iC yC odd
  have M := fun v w => move_iff (v := v) (w := w) iC yC odd
  have mz : ∃ v, Mark (rem (orthGraph x) (insert y C)) v := ⟨z, (P z).1 pa⟩
  have con : CycleOrThree (rem (orthGraph x) (insert y C)) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with e | e
    exacts [exact R h cov h30 hT (h0 e) mz, twice R h cov h30 hT fl yC iC (h1 e) mz]
  refine ⟨P, M, con, fun four => ?_⟩
  obtain ⟨v, w, hvw⟩ : ∃ v w, Common (rem (orthGraph x) (insert y C)) v w := by
    simp only [P] at four
    rcases con with ⟨n, f, r, m1, m2⟩ | ⟨-, -, g⟩
    · obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < #{v | Mark (rem (orthGraph x) (insert y C)) v})
      obtain ⟨i, hi, -⟩ := (m1 v).1 (mem_filter.1 hv).2
      exact ⟨f i, f (i + 1), (m2 _ _).2 ⟨i, hi, rfl⟩⟩
    · rw [← Fintype.card_subtype] at four
      obtain ⟨a, b, k⟩ := edge_of (moves (rem (orthGraph x) (insert y C))) (lt_of_lt_of_le (Nat.lt_succ_of_le (by convert g)) four)
      exact ⟨a, b, k⟩
  exact ⟨v, w, (M v w).2 hvw, (opp v hvw.mark).common S (hvw.mark.notMem odd) hvw⟩

end ThreePartnerPaths
