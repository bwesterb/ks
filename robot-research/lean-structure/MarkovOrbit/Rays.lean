import MarkovOrbit.Numbers
import MarkovOrbit.Check
import EqualProducts.Main
/-! Section 2: the 133 rays and the right angles between them; every ray at a right angle to one of the rays 3-84 is among them. -/
open EqualProducts
namespace MarkovOrbit

/-- Coordinate `i` of ray `n`, plus 32. -/
def raw (n i : Nat) : Nat := Nat.land (Nat.shiftRight tvT (Nat.add (Nat.mul 18 n) (Nat.mul 6 i))) 63
/-- Ray `n` of the 133 in whole numbers. -/
def tv (n : Nat) (i : Fin 3) : ℤ := (raw n i.val : ℤ) - 32

/-- `v` is on the line of ray `n`. -/
def On (v : R3) (n : Nat) : Prop := n < 133 ∧ ∃ r : ℝ, r ≠ 0 ∧ ∀ i, v i = r * tv n i

/-- Rays `n` and `m` are at a right angle, in natural numbers. -/
def od (n m : Nat) : Bool :=
  Nat.beq (Nat.add (Nat.add (Nat.mul (raw n 0) (raw m 0)) (Nat.add (Nat.mul (raw n 1) (raw m 1)) (Nat.mul (raw n 2) (raw m 2)))) 3072)
    (Nat.mul 32 (Nat.add (Nat.add (raw n 0) (Nat.add (raw n 1) (raw n 2))) (Nat.add (raw m 0) (Nat.add (raw m 1) (raw m 2)))))

theorem od_zdot (n m : Nat) : od n m = true ↔ zdot (tv n) (tv m) = 0 := by
  unfold od zdot tv
  rw [Nat.beq_eq]
  show (raw n 0 * raw m 0 + (raw n 1 * raw m 1 + raw n 2 * raw m 2)) + 3072 =
    32 * ((raw n 0 + (raw n 1 + raw n 2)) + (raw m 0 + (raw m 1 + raw m 2))) ↔ _
  rw [← Nat.cast_inj (R := ℤ)]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  push_cast
  constructor <;> intro h <;> linarith

theorem od_comm (n m : Nat) : od n m = od m n := by
  rw [Bool.eq_iff_iff, od_zdot, od_zdot]; unfold zdot; constructor <;> intro h <;> linarith

theorem dot_cast {v w : R3} {p q : Fin 3 → ℤ} {r s : ℝ} (hv : ∀ i, v i = r * p i) (hw : ∀ i, w i = s * q i) :
    dot v w = r * s * (zdot p q : ℤ) := by
  unfold dot zdot; simp only [hv, hw]; push_cast; ring

theorem On.od {v w : R3} {n m : Nat} (hv : On v n) (hw : On w m) : od n m = true ↔ dot v w = 0 := by
  obtain ⟨-, r, hr, e⟩ := hv; obtain ⟨-, s, hs, f⟩ := hw
  rw [od_zdot, dot_cast e f]; simp [hr, hs]

instance (i j k : Fin 3) : Decidable (D i j k) := by unfold D; infer_instance

theorem two_zero : ∀ n ∈ List.range 133, ∀ i j k : Fin 3, D i j k → 3 ≤ n → ¬(tv n i = 0 ∧ tv n j = 0) := by
  decide +kernel
theorem axis_tv : ∀ i j : Fin 3, tv i.val j = if j = i then 1 else 0 := by decide +kernel
theorem tv_ne : ∀ n ∈ List.range 133, ∃ i, tv n i ≠ 0 := by decide +kernel

theorem On.zero {v : R3} {n : Nat} (h : On v n) (i : Fin 3) : v i = 0 ↔ tv n i = 0 := by
  obtain ⟨-, r, hr, e⟩ := h; rw [e]; simp [hr]

theorem On.ne {v : R3} {n : Nat} (h : On v n) : v ≠ 0 := by
  obtain ⟨i, hi⟩ := tv_ne n (List.mem_range.2 h.1)
  exact fun e => hi ((h.zero i).1 (congrFun e i))

theorem uniq_table : all 133 (fun n => all n fun m => Bool.not
    (cond (decide (tv n 0 * tv m 1 = tv n 1 * tv m 0)) (cond (decide (tv n 0 * tv m 2 = tv n 2 * tv m 0))
      (decide (tv n 1 * tv m 2 = tv n 2 * tv m 1)) false) false)) = true := by decide +kernel

theorem On.uniq {v : R3} {n m : Nat} (h : On v n) (h' : On v m) : n = m := by
  have key : ∀ {n m}, On v n → On v m → ¬m < n := by
    intro n m h h' hl
    have t := all_iff (all_iff uniq_table n h.1) m hl
    obtain ⟨-, r, hr, e⟩ := h; obtain ⟨-, s, hs, f⟩ := h'
    have c : ∀ i j, tv n i * tv m j = tv n j * tv m i := by
      intro i j
      have : (tv n i : ℝ) * tv m j = tv n j * tv m i := by
        apply mul_left_cancel₀ (mul_ne_zero hr hs)
        have a := e i; have b := e j; have c := f i; have d := f j
        rw [a] at c; rw [b] at d
        linear_combination (s * tv m j) * c - (s * tv m i) * d
      exact_mod_cast this
    rw [decide_eq_true (c 0 1), decide_eq_true (c 0 2), decide_eq_true (c 1 2)] at t
    exact absurd t (by decide)
  have a := key h h'; have b := key h' h; omega

/-! ### Interior rays -/

/-- **An interior ray of the orbit**: proportional to a signed Markov triple. -/
def Mk (v : R3) : Prop := ∃ (m : Fin 3 → ℤ) (t : ℝ), MT m ∧ t ≠ 0 ∧ ∀ i, v i = t * m i

theorem low_on : ∀ x ∈ low, ∀ s : Fin 3 → Bool, ∃ n ∈ List.range 133, 9 ≤ n ∧
    ((tv n 0 = bif s 0 then -(x.1 : ℤ) else (x.1 : ℤ)) ∧ (tv n 1 = bif s 1 then -(x.2.1 : ℤ) else (x.2.1 : ℤ)) ∧ (tv n 2 = bif s 2 then -(x.2.2 : ℤ) else (x.2.2 : ℤ)) ∨
      (-tv n 0 = bif s 0 then -(x.1 : ℤ) else (x.1 : ℤ)) ∧ (-tv n 1 = bif s 1 then -(x.2.1 : ℤ) else (x.2.1 : ℤ)) ∧ (-tv n 2 = bif s 2 then -(x.2.2 : ℤ) else (x.2.2 : ℤ))) := by
  decide +kernel

theorem on_of_low {v : R3} {m : Fin 3 → ℤ} {t : ℝ} (ht : t ≠ 0) (e : ∀ i, v i = t * m i)
    (h : ((m 0).natAbs, (m 1).natAbs, (m 2).natAbs) ∈ low) : ∃ n, On v n := by
  obtain ⟨n, hn, -, H⟩ := low_on _ h fun i => decide (m i < 0)
  have sg : ∀ i, (bif decide (m i < 0) then -((m i).natAbs : ℤ) else ((m i).natAbs : ℤ)) = m i := by
    intro i; by_cases q : m i < 0
    · simp [q, abs_of_neg q]
    · simp [q, abs_of_nonneg (not_lt.1 q)]
  rw [sg, sg, sg] at H
  refine ⟨n, List.mem_range.1 hn, ?_⟩
  rcases H with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact ⟨t, ht, fun i => by rw [e]; fin_cases i <;> simp [a, b, c]⟩
  · refine ⟨-t, neg_ne_zero.2 ht, fun i => ?_⟩
    rw [e]; fin_cases i <;> simp <;> [rw [← a]; rw [← b]; rw [← c]] <;> push_cast <;> ring

/-! ### Section 2: the neighbours of the rays 3-84 -/

theorem shapes : ∀ n ∈ List.range 85, 3 ≤ n → (∃ i j k : Fin 3, D i j k ∧ tv n i = 0 ∧ tv n j ≠ 0 ∧ tv n k ≠ 0 ∧
    |tv n j| ≤ 10 ∧ |tv n k| ≤ 10) ∨ (n < 61 ∧ (|tv n 0|, |tv n 1|, |tv n 2|) ∈ small) := by decide +kernel

theorem normals : ∀ n ∈ List.range 85, 3 ≤ n → ∀ i j k : Fin 3, D i j k → tv n j ≠ 0 → tv n k ≠ 0 →
    ∃ m ∈ List.range 85, tv m i = 0 ∧ tv m j ≠ 0 ∧ tv m j * tv n j + tv m k * tv n k = 0 := by decide +kernel

theorem on_axis {v : R3} {i : Fin 3} (h : Ax i v) : On v i.val := by
  refine ⟨by omega, v i, h.1, fun j => ?_⟩
  rw [axis_tv]
  by_cases q : j = i
  · simp [q]
  · simp [q, h.2 j q]

/-- **Section 2, the main incidence**: a ray at a right angle to one of the rays 3-84 is one of the 133; if it is not interior it is
one of the first 85. -/
theorem neighbour {u v : R3} {n : Nat} (hu : On u n) (n3 : 3 ≤ n) (n85 : n < 85) (hv : v ≠ 0) (hi : In v → Mk v)
    (e : dot u v = 0) : ∃ m, On v m ∧ (¬In v → m < 85) := by
  have hn : n ∈ List.range 85 := List.mem_range.2 n85
  rcases kinds hv with ⟨i, k⟩ | ⟨i, k⟩ | k
  · exact ⟨i.val, on_axis k, fun _ => by omega⟩
  · obtain ⟨j, l, d⟩ := ex_D i
    have vj := k.2 j d.1.symm; have vl := k.2 l d.2.1.symm
    obtain ⟨-, r, hr, f⟩ := hu
    rw [d.dot, k.1, f, f, f] at e
    have e : (tv n j : ℝ) * v j + tv n l * v l = 0 := by
      apply mul_left_cancel₀ hr; linear_combination e
    have tz := two_zero n (List.mem_range.2 (by omega))
    have nj : tv n j ≠ 0 := fun q => by
      rw [q] at e
      have : (tv n l : ℝ) = 0 := (mul_eq_zero.1 (by simpa using e)).resolve_right vl
      exact tz j l i d.r1 n3 ⟨q, by exact_mod_cast this⟩
    have nl : tv n l ≠ 0 := fun q => by
      rw [q] at e
      have : (tv n j : ℝ) = 0 := (mul_eq_zero.1 (by simpa using e)).resolve_right vj
      exact tz j l i d.r1 n3 ⟨by exact_mod_cast this, q⟩
    obtain ⟨m, hm, m0, mj, me⟩ := normals n hn n3 i j l d nj nl
    have m85 := List.mem_range.1 hm
    have mj' : (tv m j : ℝ) ≠ 0 := by exact_mod_cast mj
    have me' : (tv m j : ℝ) * tv n j + tv m l * tv n l = 0 := by exact_mod_cast me
    refine ⟨m, ⟨by omega, v j / tv m j, div_ne_zero vj mj', fun a => ?_⟩, fun _ => m85⟩
    rcases d.cov a with rfl | rfl | rfl
    · rw [m0, k.1]; simp
    · field_simp
    · rw [div_mul_eq_mul_div, eq_div_iff mj']
      have nl' : (tv n a : ℝ) ≠ 0 := by exact_mod_cast nl
      apply mul_left_cancel₀ nl'
      linear_combination tv m j * e - v j * me'
  · obtain ⟨m, t, hm, ht, f⟩ := hi k
    obtain ⟨-, r, hr, g⟩ := hu
    rw [dot_cast g f] at e
    have e : zdot (tv n) m = 0 := by
      have := (mul_eq_zero.1 e).resolve_left (mul_ne_zero hr ht); exact_mod_cast this
    have b : ∃ i j, i ≠ j ∧ |m i| ≤ 10 ∧ |m j| ≤ 10 := by
      rcases shapes n hn n3 with ⟨i, j, l, d, h0, h1, h2, h3, h4⟩ | ⟨-, h⟩
      · exact hm.plane_neighbour d h0 h1 h2 h3 h4 e
      · exact hm.neighbour h e
    obtain ⟨q, hq⟩ := on_of_low ht f (hm.low b)
    exact ⟨q, hq, fun no => absurd k no⟩

/-! ### Dominant coordinates -/

/-- Coordinate `k` is dominant. -/
def Do (k : Fin 3) (v : R3) : Prop := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * v k ^ 2

theorem dom_table : ∀ k : Fin 3, ∀ n ∈ List.range 133, bit (ent domT 133 m133 k.val) n =
    decide (tv n 0 ^ 2 + tv n 1 ^ 2 + tv n 2 ^ 2 < 2 * tv n k ^ 2) := by decide +kernel

theorem On.dom {v : R3} {n : Nat} (h : On v n) (k : Fin 3) : bit (ent domT 133 m133 k.val) n = true ↔ Do k v := by
  rw [dom_table k n (List.mem_range.2 h.1), decide_eq_true_iff]
  obtain ⟨-, r, hr, e⟩ := h
  unfold Do; simp only [e]
  have : 0 < r ^ 2 := by positivity
  rw [← Int.cast_lt (R := ℝ)]; push_cast
  constructor <;> intro h
  · nlinarith
  · by_contra q; push Not at q; nlinarith

theorem Do.D {k i j : Fin 3} (d : D k i j) {v : R3} : Do k v ↔ v i ^ 2 + v j ^ 2 < v k ^ 2 := by
  unfold Do; revert d; unfold EqualProducts.D
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp <;> constructor <;> intro h <;> linarith

/-- Two rays with the same dominant coordinate are not at a right angle. -/
theorem Do.not_orth {k : Fin 3} {v w : R3} (h : Do k v) (h' : Do k w) : dot v w ≠ 0 := by
  obtain ⟨i, j, d⟩ := ex_D k
  rw [Do.D d] at h h'; rw [d.dot]
  intro e
  have cs : (v i * w i + v j * w j) ^ 2 ≤ (v i ^ 2 + v j ^ 2) * (w i ^ 2 + w j ^ 2) := by nlinarith [sq_nonneg (v i * w j - v j * w i)]
  have q : (v k * w k) ^ 2 = (v i * w i + v j * w j) ^ 2 := by
    rw [show v k * w k = -(v i * w i + v j * w j) by linarith]; ring
  have : (v i ^ 2 + v j ^ 2) * (w i ^ 2 + w j ^ 2) < v k ^ 2 * w k ^ 2 := by
    have a := sq_nonneg (v i); have b := sq_nonneg (v j); have c := sq_nonneg (w i); have d := sq_nonneg (w j)
    exact mul_lt_mul'' h h' (by positivity) (by positivity)
  nlinarith

theorem diagonals : ∀ i j k : Fin 3, D i j k → ∀ s : Bool, ∃ n ∈ List.range 9, tv n i = 0 ∧ tv n j ≠ 0 ∧
    tv n k = bif s then tv n j else -tv n j := by decide +kernel
theorem roots : ∀ s t : Bool, ∃ n ∈ List.range 37, tv n 0 ≠ 0 ∧ (tv n 1 = bif s then tv n 0 else -tv n 0) ∧
    (tv n 2 = bif t then tv n 0 else -tv n 0) := by decide +kernel

/-- **Every ray outside `V` has a dominant coordinate.** -/
theorem exists_dom {v : R3} (hv : v ≠ 0) (hi : In v → Mk v) (h : ∀ n, On v n → 37 ≤ n) : ∃ k, Do k v := by
  rcases kinds hv with ⟨i, k⟩ | ⟨i, k⟩ | k
  · exact absurd (h _ (on_axis k)) (by omega)
  · obtain ⟨j, l, d⟩ := ex_D i
    rcases lt_trichotomy (v j ^ 2) (v l ^ 2) with q | q | q
    · exact ⟨l, (Do.D d.r2).2 (by rw [k.1]; simpa using q)⟩
    · exfalso
      have vj := k.2 j d.1.symm
      obtain ⟨s, hs⟩ : ∃ s : Bool, v l = bif s then v j else -v j := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 q with e | e
        · exact ⟨true, e.symm⟩
        · exact ⟨false, by simp [e]⟩
      obtain ⟨n, hn, n0, nj, nl⟩ := diagonals i j l d s
      have nj' : (tv n j : ℝ) ≠ 0 := by exact_mod_cast nj
      have := h n ⟨by have := List.mem_range.1 hn; omega, v j / tv n j, div_ne_zero vj nj', fun a => by
        rcases d.cov a with rfl | rfl | rfl
        · rw [n0, k.1]; simp
        · field_simp
        · rw [nl, hs]; cases s <;> simp <;> field_simp⟩
      have := List.mem_range.1 hn; omega
    · exact ⟨j, (Do.D d.r1.s).2 (by rw [k.1]; simpa using q)⟩
  · obtain ⟨m, t, hm, ht, f⟩ := hi k
    rcases hm.dominant with one | ⟨i, j, l, d, q⟩
    · exfalso
      have m0 := hm.ne 0
      have key : ∀ i, ∃ s : Bool, m i = bif s then m 0 else -m 0 := by
        intro i
        rcases abs_eq_abs.1 ((one i).trans (one 0).symm) with e | e
        exacts [⟨true, e⟩, ⟨false, e⟩]
      obtain ⟨s, hs⟩ := key 1; obtain ⟨s', hs'⟩ := key 2
      obtain ⟨n, hn, n0, n1, n2⟩ := roots s s'
      have n0' : (tv n 0 : ℝ) ≠ 0 := by exact_mod_cast n0
      have := h n ⟨by have := List.mem_range.1 hn; omega, v 0 / tv n 0, div_ne_zero (k 0) n0', fun a => by
        rw [f a, f 0]
        fin_cases a
        · simp only [Fin.zero_eta]; field_simp
        · simp only [Fin.mk_one]; rw [hs, n1]; cases s <;> simp <;> field_simp
        · simp only [Fin.reduceFinMk]; rw [hs', n2]; cases s' <;> simp <;> field_simp⟩
      have := List.mem_range.1 hn; omega
    · refine ⟨l, (Do.D d.r2).2 ?_⟩
      rw [f, f, f]
      have : 0 < t ^ 2 := by positivity
      have q' : (m i : ℝ) ^ 2 + m j ^ 2 < m l ^ 2 := by exact_mod_cast q
      nlinarith

end MarkovOrbit
