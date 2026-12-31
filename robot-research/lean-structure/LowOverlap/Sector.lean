import LowOverlap.Gap
import VirtualContact.Bounds
import WeightedWinners.Statement

/-!
# Winning and losing between the two mates

`QL a b c K τ`: `a` is stronger than its mates `b`, `c`, and weaker than one of the lines at the azimuths `τ k`, `k ∈ K`.
`tri_le`: the measure of "stronger than the lines at `l` and `r`, weaker than the one at `u` between them".
`quarter`: the bound for all the lines in one quarter, by taking them away one after the other.
-/

open MeasureTheory Set Real
open scoped InnerProductSpace

namespace LowOverlap

open TriangleRules (E)
open Polygon Mates
open NoFourfold (Win)
open ReflectedRepairs (mass mass_mono mass_union mass_nonneg)
open HighMultiplicity (mass_union_eq)
open PatternRule (dir_real)

variable {a b c : E}

/-- Not weaker than the lines at `l` and `r`, weaker than the line at `u`. -/
def Tri (a b c : E) (l u r : ℝ) : Set E :=
  {p | (⟪p, at' b c l⟫_ℝ ^ 2 ≤ ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, at' b c r⟫_ℝ ^ 2 ≤ ⟪p, a⟫_ℝ ^ 2) ∧ ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c u⟫_ℝ ^ 2}

lemma tie_zero {v : E} (h : ⟪a, v⟫_ℝ = 0) (ha : ‖a‖ = 1) : mass {p | ⟪p, v⟫_ℝ ^ 2 = ⟪p, a⟫_ℝ ^ 2} = 0 := by
  have aa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have n1 : a - v ≠ 0 := fun h' => by
    have : ⟪a, a - v⟫_ℝ = 0 := by rw [h', inner_zero_right]
    rw [inner_sub_right, aa, h] at this; norm_num at this
  have n2 : a + v ≠ 0 := fun h' => by
    have : ⟪a, a + v⟫_ℝ = 0 := by rw [h', inner_zero_right]
    rw [inner_add_right, aa, h] at this; norm_num at this
  have s : {p | ⟪p, v⟫_ℝ ^ 2 = ⟪p, a⟫_ℝ ^ 2} ⊆ {p : E | ⟪p, a - v⟫_ℝ = 0} ∪ {p | ⟪p, a + v⟫_ℝ = 0} := fun p hp => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hp with h | h
    · left; show ⟪p, a - v⟫_ℝ = 0; rw [inner_sub_right, h, sub_self]
    · right; show ⟪p, a + v⟫_ℝ = 0; rw [inner_add_right, h, add_neg_cancel]
  have := (mass_mono s).trans (mass_union _ _)
  rw [VirtualContact.plane_zero n1, VirtualContact.plane_zero n2, add_zero] at this
  exact le_antisymm this (mass_nonneg _)

/-- Two and three angles, continued. -/
noncomputable def ang2 (l r : ℝ) : ℕ → ℝ
  | 0 => l
  | 1 => r
  | n + 2 => l + π + n
noncomputable def ang3 (l u r : ℝ) : ℕ → ℝ
  | 0 => l
  | 1 => u
  | 2 => r
  | n + 3 => l + π + n

theorem tri_le (h : Frame a b c) {l u r : ℝ} (h1 : l ≤ u) (h2 : u ≤ r) (h3 : r < l + π) :
    mass (Tri a b c l u r) ≤ 10 ^ 7 * (F (u - l) + F (r - u) - F (r - l)) := by
  have orth : ∀ t, ⟪a, at' b c t⟫_ℝ = 0 := fun t => (h.turn t).ab
  rcases h1.eq_or_lt with rfl | h1
  · have : Tri a b c l l r = ∅ := eq_empty_of_forall_notMem fun p hp => absurd hp.2 (not_lt.2 hp.1.1)
    rw [this, sub_self, F_zero]; simp [ReflectedRepairs.mass]
  rcases h2.eq_or_lt with rfl | h2
  · have : Tri a b c l u u = ∅ := eq_empty_of_forall_notMem fun p hp => absurd hp.2 (not_lt.2 hp.1.2)
    rw [this, sub_self, F_zero]; simp [ReflectedRepairs.mass]
  have p2 := polygon_eq h (n := 2) le_rfl (θ := ang2 l r) (strictMono_nat_of_lt_succ fun n => by
    match n with
    | 0 => exact h1.trans h2
    | 1 => simpa [ang2] using h3
    | n + 2 => simp only [ang2]; push_cast; linarith) (by simp [ang2])
  have p3 := polygon_eq h (n := 3) (by norm_num) (θ := ang3 l u r) (strictMono_nat_of_lt_succ fun n => by
    match n with
    | 0 => exact h1
    | 1 => exact h2
    | 2 => simpa [ang3] using h3
    | n + 3 => simp only [ang3]; push_cast; linarith) (by simp [ang3])
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ang2, ang3, Nat.cast_zero, add_zero] at p2 p3
  set P2 := Poly a fun i : Fin 2 => at' b c (ang2 l r i)
  set P3 := Poly a fun i : Fin 3 => at' b c (ang3 l u r i)
  have m3 : MeasurableSet P3 := measurable_Poly _ _
  have dis : Disjoint (Tri a b c l u r) P3 := disjoint_left.2 fun p hp hq => absurd hp.2 (not_lt.2 (le_of_lt (hq 1)))
  have s : Tri a b c l u r ∪ P3 ⊆ P2 ∪ ({p | ⟪p, at' b c l⟫_ℝ ^ 2 = ⟪p, a⟫_ℝ ^ 2} ∪ {p | ⟪p, at' b c r⟫_ℝ ^ 2 = ⟪p, a⟫_ℝ ^ 2}) := by
    rintro p (hp | hp)
    · rcases hp.1.1.eq_or_lt with e | e
      · exact Or.inr (Or.inl e)
      rcases hp.1.2.eq_or_lt with e' | e'
      · exact Or.inr (Or.inr e')
      refine Or.inl fun i => ?_
      fin_cases i
      · exact e
      · exact e'
    · refine Or.inl fun i => ?_
      fin_cases i
      · exact hp 0
      · exact hp 2
  have m := (mass_mono s).trans ((mass_union _ _).trans (add_le_add_right (mass_union _ _) _))
  rw [mass_union_eq dis m3, tie_zero (orth _) h.na, tie_zero (orth _) h.na] at m
  have e2 : mass P2 = 10 ^ 7 * (f (r - l) + f (l + π - r)) := by unfold ReflectedRepairs.mass; rw [dir_real]; exact congrArg (10 ^ 7 * ·) p2
  have e3 : mass P3 = 10 ^ 7 * (f (u - l) + f (r - u) + f (l + π - r)) := by unfold ReflectedRepairs.mass; rw [dir_real]; exact congrArg (10 ^ 7 * ·) p3
  rw [e2, e3] at m
  have : F (u - l) + F (r - u) - F (r - l) = f (r - l) - f (u - l) - f (r - u) := by unfold F; ring
  rw [this]; linarith

/-- Wins against the mates, and loses to a line of `K`. -/
def QL {κ : Type} (a b c : E) (K : Finset κ) (τ : κ → ℝ) : Set E := {p | p ∈ Win a b c ∧ ∃ k ∈ K, ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c (τ k)⟫_ℝ ^ 2}

lemma at_zero : at' b c 0 = b := by simp [at']
lemma at_half : at' b c (π / 2) = c := by simp [at']

/-- The three kinds of inequalities for one quarter, with the weight `s` of the penalties. -/
structure Pr (s B1 B2 I : ℝ) : Prop where
  one : ∀ t, 0 ≤ t → t ≤ π / 2 → 10 ^ 7 * (F t + F (π / 2 - t) - 1 / 3) + s * cc t ≤ B1
  two : ∀ t r, 0 ≤ t → t ≤ π / 4 → 0 ≤ r → r ≤ π / 4 → 10 ^ 7 * (F t + F (π / 2 - r - t) + F r - 1 / 3) + s * (cc t + cc r) ≤ B2
  inc : ∀ t g, 0 ≤ t → 0 ≤ g → t + g ≤ π / 4 → 10 ^ 7 * (F t + F g - F (t + g)) + s * cc t ≤ I
  le : B1 + I ≤ B2

/-- The bound for `n` lines in one quarter. -/
noncomputable def capQ (B1 B2 I : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else if n = 1 then B1 else B2 + (n - 2 : ℕ) * I

variable {κ : Type} [DecidableEq κ] {s B1 B2 I : ℝ} {τ : κ → ℝ}

lemma ql_erase (h : Frame a b c) {K : Finset κ} {k l : κ} (hk : k ∈ K) (hl : l ∈ K) (hkl : l ≠ k) (h0 : 0 ≤ τ k) (h1 : τ k ≤ τ l) (h2 : τ l ≤ π / 2) :
    mass (QL a b c K τ) ≤ mass (QL a b c (K.erase k) τ) + 10 ^ 7 * (F (τ k) + F (τ l - τ k) - F (τ l)) := by
  have t := tri_le h h0 h1 (by linarith [pi_pos])
  rw [sub_zero, sub_zero] at t
  refine (mass_mono ?_).trans ((mass_union _ _).trans (add_le_add_right t _))
  rintro p ⟨w, j, hj, lj⟩
  by_cases hh : ∃ i ∈ K.erase k, ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c (τ i)⟫_ℝ ^ 2
  · exact Or.inl ⟨w, hh⟩
  push Not at hh
  have : j = k := by by_contra hn; exact absurd lj (not_lt.2 (hh j (Finset.mem_erase.2 ⟨hn, hj⟩)))
  subst this
  exact Or.inr ⟨⟨by rw [at_zero]; exact w.1.le, hh l (Finset.mem_erase.2 ⟨hkl, hl⟩)⟩, lj⟩

lemma ql_erase' (h : Frame a b c) {K : Finset κ} {k l : κ} (hk : k ∈ K) (hl : l ∈ K) (hkl : k ≠ l) (h0 : 0 ≤ τ k) (h1 : τ k ≤ τ l) (h2 : τ l ≤ π / 2) :
    mass (QL a b c K τ) ≤ mass (QL a b c (K.erase l) τ) + 10 ^ 7 * (F (τ l - τ k) + F (π / 2 - τ l) - F (π / 2 - τ k)) := by
  have t := tri_le h h1 h2 (by linarith [pi_pos])
  refine (mass_mono ?_).trans ((mass_union _ _).trans (add_le_add_right t _))
  rintro p ⟨w, j, hj, lj⟩
  by_cases hh : ∃ i ∈ K.erase l, ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c (τ i)⟫_ℝ ^ 2
  · exact Or.inl ⟨w, hh⟩
  push Not at hh
  have : j = l := by by_contra hn; exact absurd lj (not_lt.2 (hh j (Finset.mem_erase.2 ⟨hn, hj⟩)))
  subst this
  exact Or.inr ⟨⟨hh k (Finset.mem_erase.2 ⟨hkl, hk⟩), by rw [at_half]; exact w.2.le⟩, lj⟩

lemma ql_one (h : Frame a b c) {k : κ} (h0 : 0 ≤ τ k) (h2 : τ k ≤ π / 2) :
    mass (QL a b c {k} τ) ≤ 10 ^ 7 * (F (τ k) + F (π / 2 - τ k) - 1 / 3) := by
  have t := tri_le h h0 h2 (by linarith [pi_pos])
  rw [sub_zero, sub_zero, F_half] at t
  refine (mass_mono ?_).trans t
  rintro p ⟨w, j, hj, lj⟩
  rw [Finset.mem_singleton] at hj; subst hj
  exact ⟨⟨by rw [at_zero]; exact w.1.le, by rw [at_half]; exact w.2.le⟩, lj⟩

lemma ql_empty : mass (QL a b c (∅ : Finset κ) τ) = 0 := by
  have : QL a b c (∅ : Finset κ) τ = ∅ := eq_empty_of_forall_notMem fun p hp => by obtain ⟨-, k, hk, -⟩ := hp; simp at hk
  rw [this]; simp [ReflectedRepairs.mass]

/-- Two lines in the same half: one of them costs at most `I`. -/
lemma drop (P : Pr s B1 B2 I) (h : Frame a b c) {K : Finset κ} (hτ : ∀ k ∈ K, 0 ≤ τ k ∧ τ k ≤ π / 2) {k l : κ} (hk : k ∈ K) (hl : l ∈ K) (hkl : k ≠ l)
    (hh : (τ k ≤ π / 4 ∧ τ l ≤ π / 4) ∨ (π / 4 ≤ τ k ∧ π / 4 ≤ τ l)) :
    ∃ j ∈ K, mass (QL a b c K τ) + s * cc (τ j) ≤ mass (QL a b c (K.erase j) τ) + I := by
  wlog hle : τ k ≤ τ l generalizing k l
  · exact this hl hk hkl.symm (by tauto) (le_of_not_ge hle)
  have := (hτ k hk).1; have := (hτ l hl).2
  rcases hh with ⟨_, h2⟩ | ⟨h1, _⟩
  · refine ⟨k, hk, ?_⟩
    have a1 := ql_erase h hk hl hkl.symm (hτ k hk).1 hle (hτ l hl).2
    have a2 := P.inc (τ k) (τ l - τ k) (hτ k hk).1 (by linarith) (by linarith)
    rw [show τ k + (τ l - τ k) = τ l by ring] at a2; linarith
  · refine ⟨l, hl, ?_⟩
    have a1 := ql_erase' h hk hl hkl (hτ k hk).1 hle (hτ l hl).2
    have a2 := P.inc (π / 2 - τ l) (τ l - τ k) (by linarith) (by linarith) (by linarith)
    rw [show π / 2 - τ l + (τ l - τ k) = π / 2 - τ k by ring, cc_flip] at a2; linarith

/-- **One quarter.** -/
theorem quarter (P : Pr s B1 B2 I) (h : Frame a b c) : ∀ (n : ℕ) (K : Finset κ), K.card = n → (∀ k ∈ K, 0 ≤ τ k ∧ τ k ≤ π / 2) →
    mass (QL a b c K τ) + s * ∑ k ∈ K, cc (τ k) ≤ capQ B1 B2 I n := by
  intro n
  induction n with
  | zero => intro K hK _; rw [Finset.card_eq_zero.1 hK, ql_empty]; simp [capQ]
  | succ n ih =>
    intro K hK hτ
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨k, rfl⟩ := Finset.card_eq_one.1 hK
      obtain ⟨a0, a1⟩ := hτ k (by simp)
      have := P.one (τ k) a0 a1
      have := ql_one h a0 a1
      simp only [Finset.sum_singleton, capQ]; norm_num; linarith
    -- two in one half, or two lines in different halves
    by_cases hh : ∃ k ∈ K, ∃ l ∈ K, k ≠ l ∧ ((τ k ≤ π / 4 ∧ τ l ≤ π / 4) ∨ (π / 4 ≤ τ k ∧ π / 4 ≤ τ l))
    · obtain ⟨k, hk, l, hl, hkl, hh⟩ := hh
      obtain ⟨j, hj, hle⟩ := drop P h hτ hk hl hkl hh
      have := ih (K.erase j) (by rw [Finset.card_erase_of_mem hj, hK]; rfl) fun k hk => hτ k (Finset.mem_of_mem_erase hk)
      rw [← Finset.add_sum_erase K _ hj]
      have e : capQ B1 B2 I n + I ≤ capQ B1 B2 I (n + 1) := by
        have := P.le
        unfold capQ
        rcases Nat.lt_or_ge n 2 with h2 | h2
        · obtain rfl : n = 1 := by omega
          norm_num; linarith
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show n + 1 - 2 = (n - 2) + 1 by omega]
          push_cast; linarith
      linarith
    · push Not at hh
      have c2 : n + 1 = 2 := by
        by_contra hne
        have h3 := Finset.card_filter_add_card_filter_not (s := K) (fun k => τ k ≤ π / 4)
        have a1 : (K.filter fun k => τ k ≤ π / 4).card ≤ 1 := Finset.card_le_one.2 fun k hk l hl => by
          by_contra hn
          obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hk
          obtain ⟨l1, l2⟩ := Finset.mem_filter.1 hl
          exact absurd l2 (not_le.2 ((hh k k1 l l1 hn).1 k2))
        have a2 : (K.filter fun k => ¬τ k ≤ π / 4).card ≤ 1 := Finset.card_le_one.2 fun k hk l hl => by
          by_contra hn
          obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hk
          obtain ⟨l1, l2⟩ := Finset.mem_filter.1 hl
          exact absurd ((hh k k1 l l1 hn).2 (not_le.1 k2).le) (not_lt.2 (not_le.1 l2).le)
        omega
      rw [c2] at hK ⊢
      obtain ⟨k, l, hkl, rfl⟩ := Finset.card_eq_two.1 hK
      wlog hle : τ k ≤ τ l generalizing k l
      · rw [Finset.pair_comm]
        exact this l k hkl.symm (by rw [Finset.pair_comm]; exact hK) (by rw [Finset.pair_comm]; exact hτ) (by rw [Finset.pair_comm]; exact hh) (le_of_not_ge hle)
      obtain ⟨k0, k1⟩ := hτ k (by simp)
      obtain ⟨l0, l1⟩ := hτ l (by simp)
      have hx := hh k (by simp) l (by simp) hkl
      have kq : τ k ≤ π / 4 := by by_contra hn; have := hx.2 (not_le.1 hn).le; linarith [not_le.1 hn]
      have lq := hx.1 kq
      have a1 := ql_erase h (K := {k, l}) (τ := τ) (by simp) (by simp) hkl.symm k0 hle l1
      rw [Finset.erase_insert (by simpa using hkl)] at a1
      have a2 := ql_one h l0 l1
      have a3 := P.two (τ k) (π / 2 - τ l) k0 kq (by linarith) (by linarith)
      rw [show π / 2 - (π / 2 - τ l) - τ k = τ l - τ k by ring, cc_flip] at a3
      rw [Finset.sum_pair hkl]
      unfold capQ; norm_num
      linarith

end LowOverlap
