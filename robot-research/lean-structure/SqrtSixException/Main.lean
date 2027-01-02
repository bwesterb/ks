import SqrtSixException.Statement

/-! # The eighteen rays over the field of the square root of six (math-model 107za): main theorem

READ THIS.  `example18`.  No hypothesis. -/

open scoped InnerProductSpace
open Finset TriangleRules OrdinaryPairsExtend

namespace SqrtSixException

/-- The value of a pair. -/
noncomputable def val (p : ℤ × ℤ) : ℝ := p.1 + p.2 * t

/-- The product of two pairs, with `t² = 4t + 2`. -/
def mu (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 * q.1 + 2 * (p.2 * q.2), p.1 * q.2 + p.2 * q.1 + 4 * (p.2 * q.2))

theorem t_sq : t * t = 4 * t + 2 := by
  have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  unfold t; nlinarith

theorem val_mu (p q : ℤ × ℤ) : val (mu p q) = val p * val q := by
  unfold val mu; push_cast
  have : (p.1 + p.2 * t) * (q.1 + q.2 * t) = p.1 * q.1 + (p.1 * q.2 + p.2 * q.1) * t + p.2 * q.2 * (t * t) := by ring
  rw [this, t_sq]; ring

theorem val_add (p q : ℤ × ℤ) : val (p + q) = val p + val q := by unfold val; simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring

theorem val_sub (p q : ℤ × ℤ) : val (p - q) = val p - val q := by unfold val; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast; ring

theorem t_irr : Irrational t := by
  have sq : ¬IsSquare 6 := by
    rintro ⟨r, hr⟩
    have : r ≤ 2 := by nlinarith
    interval_cases r <;> omega
  have h : Irrational (Real.sqrt ((6 : ℕ) : ℝ)) := irrational_sqrt_natCast_iff.2 sq
  have := h.natCast_add 2
  simpa [t] using this

theorem val_zero {p : ℤ × ℤ} : val p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have q : p.2 = 0 := by
      by_contra k
      have i := (t_irr.intCast_mul k).intCast_add p.1
      exact i ⟨0, by unfold val at h; rw [h]; simp⟩
    unfold val at h; rw [q] at h; simp at h
    exact Prod.ext h q
  · rintro rfl; simp [val]

/-- The vectors. -/
noncomputable def X (a : Fin 18) : E := WithLp.toLp 2 fun i => val (vec a i)

def dot (a b : Fin 18) : ℤ × ℤ := mu (vec a 0) (vec b 0) + mu (vec a 1) (vec b 1) + mu (vec a 2) (vec b 2)

theorem inner_X (a b : Fin 18) : ⟪X a, X b⟫_ℝ = val (dot a b) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [X, dot, val_add, val_mu, RCLike.inner_apply, conj_trivial]; ring

def minor (a b : Fin 18) (i j : Fin 3) : ℤ × ℤ := mu (vec b i) (vec a j) - mu (vec b j) (vec a i)

theorem dots : ∀ a b : Fin 18, a < b → (dot a b = 0 ↔ (a, b) ∈ contacts) := by decide +kernel

theorem minors : ∀ a b : Fin 18, a ≠ b → minor a b 0 1 ≠ 0 ∨ minor a b 0 2 ≠ 0 ∨ minor a b 1 2 ≠ 0 := by decide +kernel

theorem nonzero : ∀ a : Fin 18, vec a 0 ≠ 0 ∨ vec a 1 ≠ 0 ∨ vec a 2 ≠ 0 := by decide +kernel

theorem rays : BowTies.IsRays X := by
  refine ⟨fun a h => ?_, fun a b n r h => ?_⟩
  · have : ∀ i, vec a i = 0 := fun i => val_zero.1 (by have := congrFun (congrArg WithLp.ofLp h) i; simpa [X] using this)
    rcases nonzero a with k | k | k <;> exact k (this _)
  · have c : ∀ i, val (vec b i) = r * val (vec a i) := fun i => by have := congrFun (congrArg WithLp.ofLp h) i; simpa [X] using this
    have : ∀ i j, minor a b i j = 0 := fun i j => val_zero.1 (by unfold minor; rw [val_sub, val_mu, val_mu, c i, c j]; ring)
    rcases minors a b n with k | k | k <;> exact k (this _ _)

theorem adj {a b : Fin 18} (ab : a < b) : (orthGraph X).Adj a b ↔ (a, b) ∈ contacts := by
  rw [← dots a b ab, ← val_zero, ← inner_X]
  exact ⟨fun h => h.2, fun h => ⟨ab.ne, h⟩⟩

/-! ### The greatest number of lists -/

/-- The neighbours of each ray, as bits. -/
def nb : Fin 18 → ℕ := ![133376, 9476, 65602, 10384, 32840, 132288, 52, 808, 643, 20864, 6178, 5129, 19968, 147466, 143872, 196624, 163844, 122913]

theorem nb_spec : ∀ a b : Fin 18, (nb a).testBit b = (decide ((a, b) ∈ contacts) || decide ((b, a) ∈ contacts)) := by decide +kernel

/-- The lists, as bits. -/
def lb : List ℕ := [1, 6, 24, 96, 20992, 896, 7168, 155648, 229376]

def met (m : ℕ) : ℕ := lb.countP fun l => l &&& m != 0

/-- The search: go through `l`, take or leave each ray. -/
def best : List (Fin 18) → ℕ → ℕ
  | [], m => met m
  | a :: l, m => if nb a &&& m == 0 then max (best l (m ||| 2 ^ a.val)) (best l m) else best l m

theorem and_ne {k m n : ℕ} (h1 : k.testBit n = true) (h2 : m.testBit n = true) : k &&& m ≠ 0 := fun e => by
  have := congrArg (fun z => z.testBit n) e
  simp [Nat.testBit_and, h1, h2] at this

theorem lb_spec : lb = (List.finRange 9).map fun j => ∑ v ∈ lists j, 2 ^ v.val := by decide +kernel

theorem lb_bit : ∀ (j : Fin 9) (v : Fin 18), v ∈ lists j → (∑ v ∈ lists j, 2 ^ v.val).testBit v = true := by decide +kernel

theorem met_le (I : Finset (Fin 18)) (m : ℕ) (h : ∀ v ∈ I, m.testBit v = true) : #{j | ∃ v ∈ lists j, v ∈ I} ≤ met m := by
  have e : met m = #{j : Fin 9 | ((∑ v ∈ lists j, 2 ^ v.val) &&& m != 0) = true} := by
    unfold met; rw [lb_spec, List.countP_map, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange 9).filter _)]
    congr 1; ext j; simp
  rw [e]
  refine card_le_card fun j hj => ?_
  obtain ⟨v, a, b⟩ := (mem_filter.1 hj).2
  exact mem_filter.2 ⟨mem_univ _, by simpa using and_ne (lb_bit j v a) (h v b)⟩

theorem best_le (I : Finset (Fin 18)) (ind : ∀ a ∈ I, ∀ b ∈ I, (nb a).testBit b = false) : ∀ l m, (∀ n, m.testBit n = true → ∃ v ∈ I, v.val = n) → (∀ v ∈ I, v ∈ l ∨ m.testBit v = true) → #{j | ∃ v ∈ lists j, v ∈ I} ≤ best l m := by
  intro l
  induction l with
  | nil => intro m _ h2; exact met_le I m fun v hv => (h2 v hv).resolve_left (by simp)
  | cons a l ih =>
    intro m h1 h2
    unfold best
    by_cases aI : a ∈ I
    · have z : nb a &&& m = 0 := Nat.eq_of_testBit_eq fun n => by
        rw [Nat.testBit_and, Nat.zero_testBit]
        cases q : m.testBit n
        · simp
        · obtain ⟨v, hv, e⟩ := h1 n q; rw [← e, ind a aI v hv]; rfl
      rw [z]
      refine le_trans (ih (m ||| 2 ^ a.val) (fun n hn => ?_) fun v hv => ?_) (le_max_left _ _)
      · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at hn
        rcases hn with e | e; exacts [h1 n e, ⟨a, aI, by simpa using e⟩]
      · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow]
        rcases h2 v hv with e | e
        · rcases List.mem_cons.1 e with e | e; exacts [Or.inr (Or.inr (by simp [e])), Or.inl e]
        · exact Or.inr (Or.inl e)
    · have i := ih m h1 fun v hv => by
        rcases h2 v hv with e | e
        · rcases List.mem_cons.1 e with e | e; exacts [absurd (e ▸ hv) aI, Or.inl e]
        · exact Or.inr e
      split_ifs; exacts [i.trans (le_max_right _ _), i]

theorem seven : best (List.finRange 18) 0 = 7 := by decide +kernel

/-- **The exception exists.** -/
theorem example18 : Example := by
  refine ⟨X, rays, fun a b => adj, fun I h => ?_, {0, 1, 3, 5, 9, 15}, fun a ha b hb k => ?_, by decide +kernel⟩
  · rw [← seven]
    refine best_le I (fun a ha b hb => ?_) _ _ (fun n hn => by simp at hn) fun v _ => Or.inl (List.mem_finRange v)
    have n := h a ha b hb
    have irr : ∀ a : Fin 18, (nb a).testBit a = false := by decide +kernel
    have anti : ∀ a b : Fin 18, a < b → (b, a) ∉ contacts := by decide +kernel
    rcases lt_trichotomy a b with k | k | k
    · rw [adj k] at n; rw [nb_spec]; simp [n, anti a b k]
    · rw [k]; exact irr b
    · have n := h b hb a ha; rw [adj k] at n; rw [nb_spec]; simp [n, anti b a k]
  · have d : ∀ a ∈ ({0, 1, 3, 5, 9, 15} : Finset (Fin 18)), ∀ b ∈ ({0, 1, 3, 5, 9, 15} : Finset (Fin 18)), (a, b) ∉ contacts := by decide +kernel
    rcases lt_trichotomy a b with q | q | q
    · exact d a ha b hb ((adj q).1 k)
    · exact k.ne q
    · exact d b hb a ha ((adj q).1 k.symm)

end SqrtSixException
