import OneDoubledRay.Halves

/-!
# The comparisons at mixed ends (math-model 107zo, section 3)

`K` the covered rays of weight one, each with its split ring.  At the position of a neighbour `y` a ray `v` has two gaps: after it (`false`) and before it (`true`).
-/

open scoped InnerProductSpace
open Classical
open Finset

namespace OneDoubledRay

open TriangleRules (E)
open WeightedCircle EdgeAdditions

variable {V : Type} [Fintype V] {x : V → E} {K : Finset V} {b c : V → E} {ψ : V → ℕ → ℝ} {σ : V → ℕ → V} {n k : V → ℕ} {pos : V → V → ℕ}

/-- The gap of `v` at its neighbour at the position `p`. -/
def side (n p : ℕ) (s : Bool) : ℕ := if s then (p + n - 1) % n else p

/-- The positions of the neighbours. -/
def Pos (x : V → E) (K : Finset V) (σ : V → ℕ → V) (n : V → ℕ) (pos : V → V → ℕ) : Prop := ∀ v ∈ K, ∀ y, ⟪x v, x y⟫_ℝ = 0 → pos v y < n v ∧ σ v (pos v y) = y

/-- The gap `(v, y, s)`, its label, its charge. -/
def idx (n : V → ℕ) (pos : V → V → ℕ) (v y : V) (s : Bool) : ℕ := side (n v) (pos v y) s
def lb (n k : V → ℕ) (v : V) (i : ℕ) : Bool := label (n v) (k v) i
noncomputable def ch (ψ : V → ℕ → ℝ) (n k : V → ℕ) (v : V) (i : ℕ) : ℝ := charge (gap ψ v i) (target (lb n k v i))

abbrev Quad (V : Type) := V × V × Bool × Bool

/-- All pairs of gaps at the two ends of an edge inside `K`. -/
noncomputable def edgesK (x : V → E) (K : Finset V) : Finset (Quad V) := {q | q.1 ∈ K ∧ q.2.1 ∈ K ∧ ⟪x q.1, x q.2.1⟫_ℝ = 0}
noncomputable def diff (x : V → E) (K : Finset V) (n k : V → ℕ) (pos : V → V → ℕ) : Finset (Quad V) :=
  (edgesK x K).filter fun q => lb n k q.1 (idx n pos q.1 q.2.1 q.2.2.1) ≠ lb n k q.2.1 (idx n pos q.2.1 q.1 q.2.2.2)
noncomputable def good (x : V → E) (K : Finset V) (n k : V → ℕ) (pos : V → V → ℕ) : Finset (Quad V) :=
  (edgesK x K).filter fun q => lb n k q.1 (idx n pos q.1 q.2.1 q.2.2.1) = true ∧ lb n k q.2.1 (idx n pos q.2.1 q.1 q.2.2.2) = false

def swap (q : Quad V) : Quad V := (q.2.1, q.1, q.2.2.2, q.2.2.1)

/-- Every pair of different labels is counted from both ends. -/
theorem sum_diff (F : Quad V → ℝ) : ∑ q ∈ diff x K n k pos, F q = ∑ q ∈ good x K n k pos, (F q + F (swap q)) := by
  have e : diff x K n k pos = good x K n k pos ∪ (good x K n k pos).image swap := by
    ext q
    simp only [diff, good, edgesK, mem_union, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      cases h5 : lb n k q.1 (idx n pos q.1 q.2.1 q.2.2.1)
      · refine Or.inr ⟨swap q, ⟨⟨h2, h1, by rw [real_inner_comm]; exact h3⟩, ?_, h5⟩, rfl⟩
        rw [h5] at h4
        cases h6 : lb n k q.2.1 (idx n pos q.2.1 q.1 q.2.2.2)
        · exact absurd h6.symm h4
        · exact h6
      · refine Or.inl ⟨⟨h1, h2, h3⟩, rfl, ?_⟩
        rw [h5] at h4
        cases h6 : lb n k q.2.1 (idx n pos q.2.1 q.1 q.2.2.2)
        · rfl
        · exact absurd h6.symm h4
    · rintro (⟨h1, h2, h3⟩ | ⟨r, ⟨⟨h1, h1', h1''⟩, h2, h3⟩, rfl⟩)
      · exact ⟨h1, by rw [h2, h3]; decide⟩
      · refine ⟨⟨h1', h1, by rw [real_inner_comm]; exact h1''⟩, ?_⟩
        simp only [swap]; rw [h2, h3]; decide
  have inv : ∀ q : Quad V, swap (swap q) = q := fun q => rfl
  have inj : Function.Injective (swap : Quad V → Quad V) := fun a b h => by rw [← inv a, h, inv]
  have dis : Disjoint (good x K n k pos) ((good x K n k pos).image swap) := disjoint_left.2 fun q h1 h2 => by
    obtain ⟨r, hr, rfl⟩ := mem_image.1 h2
    have a := (mem_filter.1 h1).2.1
    have b := (mem_filter.1 hr).2.2
    simp only [swap] at a
    rw [b] at a; exact Bool.noConfusion a
  rw [e, sum_union dis, sum_image fun a _ b _ h => inj h, sum_add_distrib]

/-- The two gaps at every neighbour: every gap twice. -/
theorem sum_sides (R : ∀ v ∈ K, Ring x v (b v) (c v) (ψ v) (σ v) (n v)) (P : Pos x K σ n pos) {v : V} (hv : v ∈ K) (g : ℕ → ℝ) :
    ∑ y ∈ nbrs x v, (g (idx n pos v y false) + g (idx n pos v y true)) = 2 * ∑ i ∈ range (n v), g i := by
  have np := (R v hv).pos
  have h : ∑ y ∈ nbrs x v, (g (idx n pos v y false) + g (idx n pos v y true)) = ∑ p ∈ range (n v), (g p + g ((p + n v - 1) % n v)) := by
    refine sum_bij' (fun y _ => pos v y) (fun p _ => σ v p) ?_ ?_ ?_ ?_ ?_
    · intro y hy; exact mem_range.2 (P v hv y (mem_filter.1 hy).2).1
    · intro p hp
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have C := (R v hv).corner p false
      have nz : x v ≠ 0 := fun h => by have := C.frame.na; rw [h] at this; simp at this
      exact (orth_of_corner nz C).1
    · intro y hy; exact (P v hv y (mem_filter.1 hy).2).2
    · intro p hp
      have C := (R v hv).corner p false
      have nz : x v ≠ 0 := fun h => by have := C.frame.na; rw [h] at this; simp at this
      have q := P v hv (σ v p) (orth_of_corner nz C).1
      exact (R v hv).inj _ q.1 _ (mem_range.1 hp) q.2
    · intro y hy; rfl
  rw [h, sum_add_distrib]
  have s := shift_sum (f := fun i => g (i % n v)) (n := n v) (fun j => by simp) (n v - 1)
  have e1 : ∑ m ∈ range (n v), g ((n v - 1 + m) % n v) = ∑ p ∈ range (n v), g ((p + n v - 1) % n v) := sum_congr rfl fun p _ => by congr 2; omega
  have e2 : ∑ m ∈ range (n v), g (m % n v) = ∑ p ∈ range (n v), g p := sum_congr rfl fun p hp => by rw [Nat.mod_eq_of_lt (mem_range.1 hp)]
  rw [e1, e2] at s
  rw [s]; ring

theorem ch_nonneg (R : ∀ v ∈ K, Ring x v (b v) (c v) (ψ v) (σ v) (n v)) {v : V} (hv : v ∈ K) (i : ℕ) : 0 ≤ ch ψ n k v i := by
  have hπ := Real.pi_pos
  have g := gap_mem (R v hv) i
  refine charge_nonneg g.1 g.2 ?_ ?_ <;> unfold target <;> split_ifs <;> linarith

/-- **No gap is charged more than four times.** -/
theorem charges (R : ∀ v ∈ K, Ring x v (b v) (c v) (ψ v) (σ v) (n v)) (P : Pos x K σ n pos) :
    ∑ q ∈ good x K n k pos, (ch ψ n k q.1 (idx n pos q.1 q.2.1 q.2.2.1) + ch ψ n k q.2.1 (idx n pos q.2.1 q.1 q.2.2.2)) ≤ 4 * ∑ v ∈ K, ∑ i ∈ range (n v), ch ψ n k v i := by
  have h := sum_diff (x := x) (K := K) (n := n) (k := k) (pos := pos) fun q => ch ψ n k q.1 (idx n pos q.1 q.2.1 q.2.2.1)
  simp only [swap] at h
  rw [← h]
  have big : diff x K n k pos ⊆ ((K.sigma fun v => nbrs x v) ×ˢ (univ : Finset (Bool × Bool))).image (fun q => ((q.1.1, q.1.2, q.2.1, q.2.2) : Quad V)) := fun q hq => by
    obtain ⟨h1, h2, h3⟩ := (mem_filter.1 (mem_filter.1 hq).1).2
    exact mem_image.2 ⟨(⟨q.1, q.2.1⟩, q.2.2), mem_product.2 ⟨mem_sigma.2 ⟨h1, mem_filter.2 ⟨mem_univ _, h3⟩⟩, mem_univ _⟩, rfl⟩
  refine (sum_le_sum_of_subset_of_nonneg big fun q hq _ => ?_).trans ?_
  · obtain ⟨r, hr, rfl⟩ := mem_image.1 hq
    exact ch_nonneg R (mem_sigma.1 (mem_product.1 hr).1).1 _
  rw [sum_image (by
    rintro ⟨⟨a, a'⟩, a'', a'''⟩ _ ⟨⟨b, b'⟩, b'', b'''⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl)]
  rw [sum_product, sum_sigma, mul_sum]
  refine sum_le_sum fun v hv => ?_
  have s := sum_sides R P hv (ch ψ n k v)
  have e : ∀ y : V, ∑ r : Bool × Bool, ch ψ n k v (idx n pos v y r.1) = 2 * (ch ψ n k v (idx n pos v y false) + ch ψ n k v (idx n pos v y true)) := fun y => by
    rw [Fintype.sum_prod_type]; simp; ring
  simp only [e]
  rw [← mul_sum, s]; linarith

/-- **Two different comparisons at each mixed end, each counted at two ends at most.** -/
theorem mixed (M : Finset (V × V)) (hM : ∀ p ∈ M, p.1 ∈ K ∧ p.2 ∈ K ∧ ⟪x p.1, x p.2⟫_ℝ = 0 ∧
    lb n k p.1 (idx n pos p.1 p.2 false) ≠ lb n k p.1 (idx n pos p.1 p.2 true)) : #M ≤ #(good x K n k pos) := by
  have h := sum_diff (x := x) (K := K) (n := n) (k := k) (pos := pos) fun _ => (1:ℝ)
  have h1 : (#(diff x K n k pos) : ℝ) = 2 * #(good x K n k pos) := by
    rw [sum_const, sum_const] at h; simp only [nsmul_eq_mul, mul_one] at h; linarith
  have bo : ∀ a b c d : Bool, a ≠ b → #(univ.filter fun r : Bool × Bool => (if r.1 then b else a) ≠ (if r.2 then d else c)) = 2 := by decide
  have sub : ((M ×ˢ (univ : Finset (Bool × Bool))).filter (fun r => lb n k r.1.1 (idx n pos r.1.1 r.1.2 r.2.1) ≠ lb n k r.1.2 (idx n pos r.1.2 r.1.1 r.2.2))).image
      (fun r => ((r.1.1, r.1.2, r.2.1, r.2.2) : Quad V)) ⊆ diff x K n k pos := fun q hq => by
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hq
    obtain ⟨h1, h2⟩ := mem_filter.1 hr
    have m := hM _ (mem_product.1 h1).1
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, m.1, m.2.1, m.2.2.1⟩, h2⟩
  have le := card_le_card sub
  rw [card_image_of_injective _ (by
    rintro ⟨⟨a, a'⟩, a'', a'''⟩ ⟨⟨b, b'⟩, b'', b'''⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl), card_filter, sum_product] at le
  have each : ∀ p ∈ M, (∑ r : Bool × Bool, if lb n k p.1 (idx n pos p.1 p.2 r.1) ≠ lb n k p.2 (idx n pos p.2 p.1 r.2) then 1 else 0) = 2 := fun p hp => by
    rw [← bo _ _ (lb n k p.2 (idx n pos p.2 p.1 false)) (lb n k p.2 (idx n pos p.2 p.1 true)) (hM p hp).2.2.2, card_filter]
    refine sum_congr rfl fun r _ => ?_
    obtain ⟨r1, r2⟩ := r
    cases r1 <;> cases r2 <;> simp
  simp only at le
  rw [sum_congr rfl each, sum_const, smul_eq_mul] at le
  have h2 : (#M * 2 : ℕ) ≤ 2 * #(good x K n k pos) := le.trans (by exact_mod_cast h1.le)
  omega

end OneDoubledRay
