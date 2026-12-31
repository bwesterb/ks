import LowMates.Sizes
import LowMates.Pairs

/-! # Whole-number rays with masks: a small program for the kernel, proved sound -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut OneSide ClosedNeighbourhood

namespace LowMates.Kernel

/-- The vector `(a, b, c)`. -/
noncomputable def vec (p : ℤ × ℤ × ℤ) : E := !₂[(p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)]

def dot (p q : ℤ × ℤ × ℤ) : ℤ := p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2

theorem inner_vec (p q : ℤ × ℤ × ℤ) : ⟪vec p, vec q⟫_ℝ = (dot p q : ℝ) := by
  simp only [vec, dot, PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

/-- The rays of a list. -/
noncomputable def ray (n : ℕ) (v : List (ℤ × ℤ × ℤ)) (i : Fin n) : E := vec (v.getD i (0, 0, 0))

/-- Different lines, by whole numbers: `(p·p)(q·q) ≠ (p·q)²`, and `p·p ≠ 0`. -/
def raysOK (n : ℕ) (v : List (ℤ × ℤ × ℤ)) : Bool := (List.range n).all fun i => (dot (v.getD i (0, 0, 0)) (v.getD i (0, 0, 0)) != 0) &&
  (List.range n).all fun j => i == j || dot (v.getD i (0, 0, 0)) (v.getD i (0, 0, 0)) * dot (v.getD j (0, 0, 0)) (v.getD j (0, 0, 0)) !=
    dot (v.getD i (0, 0, 0)) (v.getD j (0, 0, 0)) ^ 2

theorem rays_of {n : ℕ} {v : List (ℤ × ℤ × ℤ)} (h : raysOK n v = true) : IsRays (ray n v) := by
  simp only [raysOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
  refine ⟨fun i e => (h i i.2).1 ?_, fun i j hij r e => ?_⟩
  · have := inner_vec (v.getD i (0, 0, 0)) (v.getD i (0, 0, 0))
    rw [show vec (v.getD i (0, 0, 0)) = 0 from e, inner_zero_left] at this
    exact_mod_cast this.symm
  · refine ((h i i.2).2 j j.2).resolve_left (fun e => hij (Fin.ext e)) ?_
    have e : vec (v.getD j (0, 0, 0)) = r • vec (v.getD i (0, 0, 0)) := e
    have h1 := inner_vec (v.getD i (0, 0, 0)) (v.getD j (0, 0, 0))
    have h2 := inner_vec (v.getD j (0, 0, 0)) (v.getD j (0, 0, 0))
    have h3 := inner_vec (v.getD i (0, 0, 0)) (v.getD i (0, 0, 0))
    rw [e, real_inner_smul_right, h3] at h1
    rw [e, real_inner_smul_right, real_inner_smul_left, h3] at h2
    have : (dot (v.getD i (0, 0, 0)) (v.getD i (0, 0, 0)) : ℝ) * dot (v.getD j (0, 0, 0)) (v.getD j (0, 0, 0)) =
        (dot (v.getD i (0, 0, 0)) (v.getD j (0, 0, 0)) : ℝ) ^ 2 := by rw [← h1, ← h2]; ring
    exact_mod_cast this

/-- The masks are the right angles. -/
def nbOK (n : ℕ) (v : List (ℤ × ℤ × ℤ)) (nb : List ℕ) : Bool := (List.range n).all fun i => (List.range n).all fun j =>
  (nb.getD i 0).testBit j == (dot (v.getD i (0, 0, 0)) (v.getD j (0, 0, 0)) == 0)

section
variable {n : ℕ} {v : List (ℤ × ℤ × ℤ)} {nb : List ℕ}

theorem orth_of (h : nbOK n v nb = true) (i j : Fin n) : Orth (ray n v) i j ↔ (nb.getD i 0).testBit j = true := by
  simp only [nbOK, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  rw [h i i.2 j j.2, beq_iff_eq, Orth, ray, ray, inner_vec]
  exact Int.cast_eq_zero

/-- The rays of a number. -/
def bits (n S : ℕ) : Set (Fin n) := {i | S.testBit i = true}

/-- `S` is a colouring of the rays without `w` (of all rays for `w = n`). -/
def colOK (n : ℕ) (nb : List ℕ) (w S : ℕ) : Bool := !S.testBit w && (List.range n).all fun a =>
  (!S.testBit a || (List.range n).all fun b => !(S.testBit b && (nb.getD a 0).testBit b)) &&
  (a == w || (List.range n).all fun b => b == w || !(nb.getD a 0).testBit b || (List.range n).all fun d => d == w ||
    !((nb.getD a 0).testBit d && (nb.getD b 0).testBit d) || (S.testBit a || (S.testBit b || S.testBit d)))

theorem col_of (h : nbOK n v nb = true) {w S : ℕ} (hS : colOK n nb w S = true) :
    IsColouring (ray n v) {i : Fin n | (i : ℕ) ≠ w} (bits n S) := by
  simp only [colOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff] at hS
  obtain ⟨h0, h1⟩ := hS
  refine col_mk (fun i hi e => ?_) (fun a ha b hb o => ?_) fun a b d ha hb hd ab ad bd => ?_
  · have hi : S.testBit i = true := hi
    rw [e, h0] at hi; exact absurd hi (by decide)
  · have ha : S.testBit a = true := ha
    have hb : S.testBit b = true := hb
    rw [orth_of h] at o
    rcases (h1 a a.2).1 with k | k
    · rw [ha] at k; exact absurd k (by decide)
    · rcases k b b.2 with k | k
      · rw [hb] at k; exact absurd k (by decide)
      · rw [o] at k; exact absurd k (by decide)
  · rw [orth_of h] at ab ad bd
    have k := ((h1 a a.2).2.resolve_left ha b b.2).resolve_left (by
      rintro (k | k)
      · exact hb k
      · rw [ab] at k; exact absurd k (by decide)) d d.2
    exact k.resolve_left (by
      rintro (k | k | k)
      · exact hd k
      · rw [ad] at k; exact absurd k (by decide)
      · rw [bd] at k; exact absurd k (by decide))

/-- Every colouring that contains `S` contains `u`: try the three rays of each base in turn. -/
def forces (nb : List ℕ) (u : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → Bool
  | [], S => S.testBit u
  | t :: ts, S => if S.testBit t.1 || (S.testBit t.2.1 || S.testBit t.2.2) then forces nb u ts S else
      (S &&& nb.getD t.1 0 != 0 || forces nb u ts (S ||| 2 ^ t.1)) && ((S &&& nb.getD t.2.1 0 != 0 || forces nb u ts (S ||| 2 ^ t.2.1)) &&
        (S &&& nb.getD t.2.2 0 != 0 || forces nb u ts (S ||| 2 ^ t.2.2)))

/-- The listed triples are bases. -/
def trOK (n : ℕ) (nb : List ℕ) (tr : List (ℕ × ℕ × ℕ)) : Bool := tr.all fun t => (decide (t.1 < n) && (decide (t.2.1 < n) && decide (t.2.2 < n))) &&
  ((nb.getD t.1 0).testBit t.2.1 && ((nb.getD t.1 0).testBit t.2.2 && (nb.getD t.2.1 0).testBit t.2.2))

theorem forces_sound (hx : IsRays (ray n v)) (h : nbOK n v nb = true) {u : ℕ} {c : Set (Fin n)}
    (hc : IsColouring (ray n v) Set.univ c) : ∀ (tr : List (ℕ × ℕ × ℕ)) (S : ℕ), trOK n nb tr = true → forces nb u tr S = true →
      (∀ i, S.testBit i = true → ∃ h : i < n, (⟨i, h⟩ : Fin n) ∈ c) → ∃ h : u < n, (⟨u, h⟩ : Fin n) ∈ c
  | [], S, _, hf, hS => hS u hf
  | t :: ts, S, ht, hf, hS => by
    simp only [trOK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨l1, l2, l3⟩, o1, o2, o3⟩, ht⟩ := ht
    have ih := fun S => forces_sound (u := u) hx h hc ts S ht
    have step : ∀ i (hi : i < n), (⟨i, hi⟩ : Fin n) ∈ c → (S &&& nb.getD i 0 != 0 || forces nb u ts (S ||| 2 ^ i)) = true →
        ∃ h : u < n, (⟨u, h⟩ : Fin n) ∈ c := by
      intro i hi hic hs
      rw [Bool.or_eq_true, bne_iff_ne] at hs
      rcases hs with hs | hs
      · obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero hs
        rw [Nat.testBit_and, Bool.and_eq_true] at hj
        obtain ⟨jn, jc⟩ := hS j hj.1
        exact absurd ((orth_of h ⟨i, hi⟩ ⟨j, jn⟩).2 hj.2) (col_indep hx hc hic jc)
      · refine ih _ hs fun j hj => ?_
        rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hj
        rcases hj with hj | rfl
        exacts [hS j hj, ⟨hi, hic⟩]
    unfold forces at hf
    split_ifs at hf with k
    · exact ih S hf hS
    · simp only [Bool.and_eq_true] at hf
      rcases col_hit hc (Set.mem_univ ⟨t.1, l1⟩) (Set.mem_univ ⟨t.2.1, l2⟩) (Set.mem_univ ⟨t.2.2, l3⟩) ((orth_of h _ _).2 o1)
        ((orth_of h _ _).2 o2) ((orth_of h _ _).2 o3) with k | k | k
      exacts [step _ _ k hf.1, step _ _ k hf.2.1, step _ _ k hf.2.2]

theorem alwaysOne_of (hx : IsRays (ray n v)) (h : nbOK n v nb = true) {tr : List (ℕ × ℕ × ℕ)} (ht : trOK n nb tr = true) (u : Fin n)
    (hf : forces nb u tr 0 = true) : ForcedOne.AlwaysOne (ray n v) u := fun c hc =>
  (forces_sound hx h hc tr 0 ht hf fun i hi => by simp at hi).2

/-- The degree. -/
theorem degree_of (h : nbOK n v nb = true) (i : Fin n) :
    (horizontal (ray n v) i).ncard = (Finset.univ.filter fun j : Fin n => (nb.getD i 0).testBit j = true).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext j
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  exact orth_of h i j

end

end LowMates.Kernel
