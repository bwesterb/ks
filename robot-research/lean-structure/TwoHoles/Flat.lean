import TwoHoles.Runs29
import TwoHoles.Runs30
import TwoHoles.Sound
import TwoHoles.High

/-!
# The second check, part 2: the program is right

`flat_rows`: what `second` leaves over for sums over a finite set of rays.
-/

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace TwoHoles.Check
variable {V : Type}

lemma dist_sound {lim : ℕ} {k : ℕ → ℕ → ℕ → Bool} {t : V → ℕ × ℕ × ℕ} : ∀ (l : List (ℕ × ℕ × ℕ)) (S : Finset V) (pen P M : ℕ),
    dist lim k l S.card pen P M = true → (∀ v ∈ S, t v ∈ l) → pen + ∑ v ∈ S, (t v).2.1 ≤ lim →
      k (pen + ∑ v ∈ S, (t v).2.1) (P + ∑ v ∈ S, (t v).2.2) (M + ∑ v ∈ S, (t v).1) = true
  | [], S, pen, P, M => fun h hS _ => by
    have : S = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun v hv => by simpa using hS v hv
    subst this
    simpa [dist] using h
  | (e, q, c) :: l, S, pen, P, M => fun h hS hl => by
    have sp := fun f : V → ℕ => Finset.sum_filter_add_sum_filter_not S (fun v => t v = (e, q, c)) f
    have cd := Finset.card_filter_add_card_filter_not (s := S) (fun v => t v = (e, q, c))
    set A := S.filter fun v => t v = (e, q, c)
    set R := S.filter fun v => ¬t v = (e, q, c)
    have hA : ∀ v ∈ A, t v = (e, q, c) := fun v hv => (Finset.mem_filter.1 hv).2
    have s1 : ∑ v ∈ A, (t v).2.1 = A.card * q := by rw [Finset.sum_congr rfl fun v hv => by rw [hA v hv]]; simp
    have s2 : ∑ v ∈ A, (t v).2.2 = A.card * c := by rw [Finset.sum_congr rfl fun v hv => by rw [hA v hv]]; simp
    have s3 : ∑ v ∈ A, (t v).1 = A.card * e := by rw [Finset.sum_congr rfl fun v hv => by rw [hA v hv]]; simp
    rw [← sp, s1, ← sp, s2, ← sp, s3, ← add_assoc, ← add_assoc, ← add_assoc]
    rw [← sp, s1] at hl
    unfold dist at h
    have h := allB_spec _ _ _ h A.card (Nat.zero_le _) (by omega)
    beta_reduce at h
    rw [seq_eq, seq_eq, seq_eq] at h
    have nb : Nat.blt lim (pen + A.card * q) = false := by
      rw [← Bool.not_eq_true, Nat.blt_eq]; omega
    rw [nb, Bool.false_or, show S.card - A.card = R.card by omega] at h
    refine dist_sound l R _ _ _ h (fun v hv => ?_) (by omega)
    have := hS v (Finset.mem_filter.1 hv).1
    rcases List.mem_cons.1 this with h1 | h1
    · exact absurd h1 (Finset.mem_filter.1 hv).2
    · exact h1

/-- More extra neighbours and fewer private rays with only one: both averages stay true. -/
lemma en_mono {p w : ℕ} {cyc : Bool} {P M d j d' j' : ℕ} (h : enB p w cyc P M d j = true) (hd : d ≤ d') (hj : j' ≤ j) : enB p w cyc P M d' j' = true := by
  unfold enB at *
  rw [Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, Nat.ble_eq] at *
  refine ⟨by omega, h.2.imp id fun h => by omega⟩

/-- What is left over. -/
def Left (big : Bool) (a b c con S M M0 j : ℕ) : Prop :=
  shape big a b c = true ∧ ((big = true ∧ con = 1) ∨ S ≤ cond big 6 4) ∧ (j = 0 ∨ (j = 1 ∧ big = true ∧ con = 1 ∧ M = 4 ∧ M0 = 0))

lemma leaf_sound {big : Bool} {p a b c con B M0 pen P M d j : ℕ} (h : leaf big p a b c con B M0 pen P M = true) (hB : 14 * d + pen ≤ B) (hj : 2 * p ≤ d + j)
    (par : (d + M) % 2 = 0) (en : enB p (2 * b + 6 * c) (Nat.ble 7 (b + c)) P M d j = true) : Left big a b c con (B - pen - 14 * d) M M0 j := by
  unfold leaf at h
  rw [seq_eq, seq_eq, seq_eq] at h
  set D := B - pen
  set ds := D / 14 - (D / 14 + M) % 2 with eds
  have dle : d ≤ ds := by omega
  cases hlt : Nat.blt ds (2 * p) with
  | true =>
    rw [hlt, cond_true] at h
    rw [Nat.blt_eq] at hlt
    rw [en_mono en dle (by omega)] at h; simp at h
  | false =>
    rw [hlt, cond_false] at h
    rw [← Bool.not_eq_true, Nat.blt_eq] at hlt
    rw [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have d2 : 2 * p ≤ d := by
      by_contra hd
      rw [en_mono en (by omega : d ≤ 2 * p - 1) (by omega : 1 ≤ j)] at h1; simp at h1
    rw [en_mono en dle (Nat.zero_le j), Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true] at h2
    obtain ⟨⟨h2, h3⟩, h4⟩ := h2
    refine ⟨h2, ?_, ?_⟩
    · rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true] at h3
      rcases h3 with (h3 | h3) | h3
      · exact .inl ⟨h3.1, Nat.eq_of_beq_eq_true h3.2⟩
      · right; rw [Nat.blt_eq] at h3; cases big <;> simp only [cond_true, cond_false] at h3 ⊢ <;> omega
      · right
        by_contra hn
        have : d ≤ (D - cond big 7 5) / 14 := by cases big <;> simp only [cond_true, cond_false] at hn ⊢ <;> omega
        rw [en_mono en this (Nat.zero_le j)] at h3; simp at h3
    · rcases Nat.eq_zero_or_pos j with e | e
      · exact .inl e
      right
      rw [en_mono en dle e, Bool.not_true, Bool.false_or] at h4
      simp only [Bool.and_eq_true] at h4
      obtain ⟨⟨⟨⟨h5, h6⟩, h7⟩, h8⟩, h9⟩ := h4
      refine ⟨?_, h5, Nat.eq_of_beq_eq_true h6, Nat.eq_of_beq_eq_true h7, Nat.eq_of_beq_eq_true h8⟩
      by_contra hn
      rw [en_mono en dle (by omega : 2 ≤ j)] at h9; simp at h9

end TwoHoles.Check

namespace TwoHoles
open Check TriangleRules OddHoles
open ReflectedRepairs (RayCritical)
variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E}

/-- The largest value of `sl2 2 b c e`, negated. -/
def negTop : ℕ → ℕ → ℕ
  | 0, 0 => 94
  | 1, 0 => 97
  | 2, 0 => 70
  | 0, 1 => 68
  | 1, 1 => 69
  | _, _ => 68

/-- The row of a type. -/
def rowOf : ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, 0 => row00
  | 1, 0 => row10
  | 2, 0 => row20
  | 0, 1 => row01
  | 1, 1 => row11
  | _, _ => row02

/-- The entry of a ray: `e`, what is missing in the slack, twice the price. -/
def entry (b c e : ℕ) : ℕ × ℕ × ℕ := (e, (-(negTop b c : ℤ) - sl2 2 b c e).toNat, prN 2 b c e)

lemma entry_ok : ∀ b ∈ List.range 3, ∀ c ∈ List.range 3, ∀ e ∈ List.range 6, b + c ≤ 2 → b + 2 * c + e ≤ 5 → 1 ≤ b + 2 * c + e → (b + 2 * c = 1 → 1 ≤ e) →
    entry b c e ∈ rowOf b c ∧ sl2 2 b c e + negTop b c ≤ 0 := by decide +kernel

/-- The shared rays of one type. -/
noncomputable def cls (G : SimpleGraph V) (b c : ℕ) : Finset V := {v ∈ sh G | c2 G v = b ∧ cc G v = c}

lemma sum_cls {M : Type*} [AddCommMonoid M] (hle : ∀ v ∈ sh G, c2 G v + cc G v ≤ 2) (f : V → M) :
    ∑ v ∈ sh G, f v = ∑ v ∈ cls G 0 2, f v + ∑ v ∈ cls G 0 0, f v + ∑ v ∈ cls G 1 0, f v + ∑ v ∈ cls G 2 0, f v + ∑ v ∈ cls G 0 1, f v + ∑ v ∈ cls G 1 1, f v := by
  unfold cls
  simp only [Finset.sum_filter]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v hv => ?_
  have := hle v hv
  have h1 : c2 G v ≤ 2 := by omega
  have h2 : cc G v ≤ 2 := by omega
  interval_cases c2 G v <;> interval_cases cc G v <;> first | omega | simp

section Rays
variable (h : IsKS x) (hc : RayCritical (orthGraph x) (bases (orthGraph x))) (cov : ∀ v, 1 ≤ r (orthGraph x) v) (h12 : (bases (orthGraph x)).card = 12)
include h hc cov h12

/-- `d + M` is even: twice the number of extra pairs. -/
lemma parity : (dd (orthGraph x) + ∑ v ∈ sh (orthGraph x), ex (orthGraph x) v) % 2 = 0 := by
  have := ReflectedRepairs.sum_ex (G := orthGraph x) (T := bases (orthGraph x))
  rw [dd_eq h hc cov] at this
  have e : (Finset.univ.filter (NoFourfold.Shared (bases (orthGraph x)))) = sh (orthGraph x) := by ext v; simp [sh, qq_shared]
  rw [e, Finset.sum_congr rfl fun v _ => by rw [ex_same cov]] at this
  have : dd (orthGraph x) + ∑ v ∈ sh (orthGraph x), ex (orthGraph x) v = 2 * FlatBudget.numExtra (orthGraph x) (bases (orthGraph x)) := by exact_mod_cast this
  omega

/-- **The check is right.** -/
theorem flat_rows (two : ∀ v, r (orthGraph x) v ≤ 2) (nr : ∀ c, ¬Ring (orthGraph x) c) {big : Bool} {H p K : ℕ}
    (run : ∀ a b, a + b ≤ H → Check.second big H p K a b = true) (eH : (sh (orthGraph x)).card = H) (ep : np (orthGraph x) = p)
    (eK : 2 * (540 + 6 * Fintype.card V) = K + 10 * p)
    (six : 4 * ({v ∈ sh (orthGraph x) | c2 (orthGraph x) v + cc (orthGraph x) v = 2} : Finset V).card ^ 2 ≤
      (numQ (orthGraph x) 2 + numQ (orthGraph x) 3) ^ 2 * (numQ (orthGraph x) 2 + numQ (orthGraph x) 3 - 1))
    (six' : 4 * ({v ∈ sh (orthGraph x) | cc (orthGraph x) v = 2} : Finset V).card ^ 2 ≤ numQ (orthGraph x) 3 ^ 2 * (numQ (orthGraph x) 3 - 1))
    (five : ¬(numQ (orthGraph x) 2 + numQ (orthGraph x) 3 = 5 ∧ ({v ∈ sh (orthGraph x) | c2 (orthGraph x) v + cc (orthGraph x) v = 2} : Finset V).card = 5)) :
    ∃ S : ℕ, 2 * (rhs4 (orthGraph x) - 36) = S ∧ Left big (2 * H - 2 * numQ (orthGraph x) 2 - 3 * numQ (orthGraph x) 3) (numQ (orthGraph x) 2) (numQ (orthGraph x) 3)
      ({v ∈ sh (orthGraph x) | cc (orthGraph x) v = 2} : Finset V).card S (∑ v ∈ sh (orthGraph x), ex (orthGraph x) v)
      (∑ v ∈ sh (orthGraph x) with cc (orthGraph x) v = 2, ex (orthGraph x) v) (jo (orthGraph x)) := by
  have h4 := noFourCycle (ks_rays h)
  have r2 : ∀ v ∈ sh (orthGraph x), r (orthGraph x) v = 2 := fun v hv => le_antisymm (two v) (Finset.mem_filter.1 hv).2
  have ty : ∀ v ∈ sh (orthGraph x), c2 (orthGraph x) v + cc (orthGraph x) v ≤ 2 ∧ c2 (orthGraph x) v + 2 * cc (orthGraph x) v + ex (orthGraph x) v ≤ 5 ∧ 1 ≤ c2 (orthGraph x) v + 2 * cc (orthGraph x) v + ex (orthGraph x) v ∧ (c2 (orthGraph x) v + 2 * cc (orthGraph x) v = 1 → 1 ≤ ex (orthGraph x) v) := fun v hv => by
    obtain ⟨f1, f2, f3, f4, f5⟩ := type_facts h hc cov h12 (Finset.mem_filter.1 hv).2
    have e := r2 v hv
    rw [e] at f1 f3
    exact ⟨f1, by have := f3 rfl; omega, f4, f5 e⟩
  have hle : ∀ v ∈ sh (orthGraph x), c2 (orthGraph x) v + cc (orthGraph x) v ≤ 2 := fun v hv => (ty v hv).1
  have ent : ∀ v ∈ sh (orthGraph x), entry (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v) ∈ rowOf (c2 (orthGraph x) v) (cc (orthGraph x) v) ∧ sl2 2 (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v) + negTop (c2 (orthGraph x) v) (cc (orthGraph x) v) ≤ 0 := fun v hv => by
    obtain ⟨g1, g2, g3, g4⟩ := ty v hv
    exact entry_ok _ (List.mem_range.2 (by omega)) _ (List.mem_range.2 (by omega)) _ (List.mem_range.2 (by omega)) g1 g2 g3 g4
  let t : V → ℕ × ℕ × ℕ := fun v => entry (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v)
  have mem : ∀ b c, ∀ v ∈ cls (orthGraph x) b c, t v ∈ rowOf b c := fun b c v hv => by
    obtain ⟨hv, e1, e2⟩ := Finset.mem_filter.1 hv
    have := (ent v hv).1
    rw [e1, e2] at this; change entry (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v) ∈ _; rw [e1, e2]; exact this
  -- the numbers
  have cH := sum_cls hle fun _ => 1
  have cX := sum_cls hle fun v => c2 (orthGraph x) v
  have cY := sum_cls hle fun v => cc (orthGraph x) v
  have cN := sum_cls hle fun v => negTop (c2 (orthGraph x) v) (cc (orthGraph x) v)
  have const : ∀ b c (f : ℕ → ℕ → ℕ), ∑ v ∈ cls (orthGraph x) b c, f (c2 (orthGraph x) v) (cc (orthGraph x) v) = f b c * (cls (orthGraph x) b c).card := fun b c f => by
    rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.1 hv).2.1, (Finset.mem_filter.1 hv).2.2], Finset.sum_const, smul_eq_mul, mul_comm]
  simp only [← Finset.card_eq_sum_ones] at cH
  rw [sum_c2 h4, const 0 2 fun a _ => a, const 0 0 fun a _ => a, const 1 0 fun a _ => a, const 2 0 fun a _ => a, const 0 1 fun a _ => a, const 1 1 fun a _ => a] at cX
  rw [sum_cc', const 0 2 fun _ a => a, const 0 0 fun _ a => a, const 1 0 fun _ a => a, const 2 0 fun _ a => a, const 0 1 fun _ a => a, const 1 1 fun _ a => a] at cY
  rw [const 0 2 negTop, const 0 0 negTop, const 1 0 negTop, const 2 0 negTop, const 0 1 negTop, const 1 1 negTop] at cN
  have in2 : ({v ∈ sh (orthGraph x) | c2 (orthGraph x) v + cc (orthGraph x) v = 2} : Finset V).card = (cls (orthGraph x) 2 0).card + (cls (orthGraph x) 1 1).card + (cls (orthGraph x) 0 2).card := by
    have := sum_cls hle fun v => if c2 (orthGraph x) v + cc (orthGraph x) v = 2 then 1 else 0
    rw [← Finset.card_filter, const 0 2 fun a b => if a + b = 2 then 1 else 0, const 0 0 fun a b => if a + b = 2 then 1 else 0,
      const 1 0 fun a b => if a + b = 2 then 1 else 0, const 2 0 fun a b => if a + b = 2 then 1 else 0, const 0 1 fun a b => if a + b = 2 then 1 else 0,
      const 1 1 fun a b => if a + b = 2 then 1 else 0] at this
    simp at this; omega
  have in3 : ({v ∈ sh (orthGraph x) | cc (orthGraph x) v = 2} : Finset V) = cls (orthGraph x) 0 2 := by
    ext v; simp only [cls, Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by have := hle v h1; omega, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3⟩⟩
  have t12 : numQ (orthGraph x) 1 + numQ (orthGraph x) 2 + numQ (orthGraph x) 3 ≤ 12 := by
    rw [← h12]
    unfold numQ
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ => by split_ifs <;> omega
  have hh := sum_sh_card' (G := orthGraph x) cov two
  rw [in3] at six' ⊢
  rw [in2] at six five
  -- the sums
  have sP := sum_cls hle fun v => (t v).2.1
  have sC := sum_cls hle fun v => (t v).2.2
  have sM := sum_cls hle fun v => (t v).1
  have pC : ∑ v ∈ sh (orthGraph x), prN (r (orthGraph x) v) (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v) = ∑ v ∈ sh (orthGraph x), (t v).2.2 := Finset.sum_congr rfl fun v hv => by rw [r2 v hv]; rfl
  have pD : ∑ v ∈ sh (orthGraph x), (17 * prN (r (orthGraph x) v) (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v) + 16 * cdN (r (orthGraph x) v) (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v)) =
      17 * ∑ v ∈ sh (orthGraph x), (t v).2.2 + 16 * (446582 * ∑ v ∈ sh (orthGraph x), (t v).1 + 122963 * (2 * numQ (orthGraph x) 2 + 6 * numQ (orthGraph x) 3)) := by
    have : 2 * numQ (orthGraph x) 2 + 6 * numQ (orthGraph x) 3 = ∑ v ∈ sh (orthGraph x), (c2 (orthGraph x) v + 2 * cc (orthGraph x) v) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_c2 h4, sum_cc']; ring
    rw [this]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [r2 v hv]; unfold cdN; rw [if_pos rfl]; change 17 * prN 2 _ _ _ + _ = 17 * prN 2 _ _ _ + 16 * (446582 * ex (orthGraph x) v + _); ring
  have pS : ∑ v ∈ sh (orthGraph x), sl2 (r (orthGraph x) v) (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v) = -((∑ v ∈ sh (orthGraph x), negTop (c2 (orthGraph x) v) (cc (orthGraph x) v) : ℕ) : ℤ) - ((∑ v ∈ sh (orthGraph x), (t v).2.1 : ℕ) : ℤ) := by
    push_cast
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have := (ent v hv).2
    rw [r2 v hv]
    change _ = _ - (((-(negTop (c2 (orthGraph x) v) (cc (orthGraph x) v) : ℤ) - sl2 2 (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v)).toNat : ℕ) : ℤ)
    rw [Int.toNat_of_nonneg (by linarith)]; ring
  have S0 := slack_sum h4 cov h12
  rw [pS] at S0
  have S1 : (0:ℤ) ≤ rhs4 (orthGraph x) - 36 := by
    have := (four_ineq h4 nr cov (unc h)).1.trans (four_ineq h4 nr cov (unc h)).2
    rw [h12] at this; push_cast at this; linarith
  have sur := surplus_eq h hc cov
  have pp : p ≤ dd (orthGraph x) := by
    rw [← ep]; unfold np dd; rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun v hv => priv_pos h hc cov (Finset.mem_filter.1 hv).2
  have eM : ∑ v ∈ sh (orthGraph x), (t v).1 = ∑ v ∈ sh (orthGraph x), ex (orthGraph x) v := rfl
  -- run
  have R := run (cls (orthGraph x) 0 2).card (cls (orthGraph x) 0 0).card (by omega)
  unfold Check.second at R
  have R := allB_spec _ _ _ R (cls (orthGraph x) 1 0).card (Nat.zero_le _) (by omega)
  have R := allB_spec _ _ _ R (cls (orthGraph x) 2 0).card (Nat.zero_le _) (by omega)
  have R := allB_spec _ _ _ R (cls (orthGraph x) 0 1).card (Nat.zero_le _) (by omega)
  rw [show H - (cls (orthGraph x) 0 2).card - (cls (orthGraph x) 0 0).card - (cls (orthGraph x) 1 0).card - (cls (orthGraph x) 2 0).card - (cls (orthGraph x) 0 1).card = (cls (orthGraph x) 1 1).card by omega] at R
  have eb : ((cls (orthGraph x) 1 0).card + 2 * (cls (orthGraph x) 2 0).card + (cls (orthGraph x) 1 1).card) / 2 = numQ (orthGraph x) 2 := by omega
  have ec : ((cls (orthGraph x) 0 1).card + (cls (orthGraph x) 1 1).card + 2 * (cls (orthGraph x) 0 2).card) / 3 = numQ (orthGraph x) 3 := by omega
  have ok : okB H (cls (orthGraph x) 0 2).card (cls (orthGraph x) 0 0).card (cls (orthGraph x) 1 0).card (cls (orthGraph x) 2 0).card (cls (orthGraph x) 0 1).card (cls (orthGraph x) 1 1).card = true := by
    unfold okB
    rw [seq_eq, seq_eq, eb, ec]
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Bool.not_eq_true', ← Bool.not_eq_true]
    exact ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, six⟩, six'⟩, five⟩
  unfold prof at R
  rw [ok, Bool.not_true, Bool.false_or, seq_eq, seq_eq, seq_eq, seq_eq, seq_eq, eb, ec] at R
  rw [show negTop 0 2 = 68 from rfl, show negTop 0 0 = 94 from rfl, show negTop 1 0 = 97 from rfl, show negTop 2 0 = 70 from rfl,
    show negTop 0 1 = 68 from rfl, show negTop 1 1 = 69 from rfl] at cN
  set neg := 68 * (cls (orthGraph x) 0 2).card + 94 * (cls (orthGraph x) 0 0).card + 97 * (cls (orthGraph x) 1 0).card + 70 * (cls (orthGraph x) 2 0).card + 68 * (cls (orthGraph x) 0 1).card + 69 * (cls (orthGraph x) 1 1).card with hneg
  rw [cN] at S0
  have bal : 14 * dd (orthGraph x) + ∑ v ∈ sh (orthGraph x), (t v).2.1 + neg ≤ K := by omega
  have g0 := dist_sound (t := t) _ _ _ _ _ R (mem 0 2) (by omega)
  have g1 := dist_sound (t := t) _ _ _ _ _ g0 (mem 0 0) (by omega)
  have g2 := dist_sound (t := t) _ _ _ _ _ g1 (mem 1 0) (by omega)
  have g3 := dist_sound (t := t) _ _ _ _ _ g2 (mem 2 0) (by omega)
  have g4 := dist_sound (t := t) _ _ _ _ _ g3 (mem 0 1) (by omega)
  have g5 := dist_sound (t := t) _ _ _ _ _ g4 (mem 1 1) (by omega)
  simp only [zero_add] at g5
  rw [← sP, ← sC, ← sM] at g5
  have par := parity h hc cov h12
  have en : enB p (2 * numQ (orthGraph x) 2 + 6 * numQ (orthGraph x) 3) (Nat.ble 7 (numQ (orthGraph x) 2 + numQ (orthGraph x) 3)) (∑ v ∈ sh (orthGraph x), (t v).2.2) (∑ v ∈ sh (orthGraph x), (t v).1) (dd (orthGraph x)) (jo (orthGraph x)) = true := by
    unfold enB
    rw [Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq]
    have e1 := energy_one h hc cov
    rw [pC, ep] at e1
    refine ⟨by omega, ?_⟩
    rcases Nat.lt_or_ge (numQ (orthGraph x) 2 + numQ (orthGraph x) 3) 7 with hb | hb
    · right
      have e2 := energy_two h hc cov (rings_none h4 nr (.inr (by omega)))
      rw [pD, ep] at e2
      omega
    · exact .inl hb
  have L := leaf_sound g5 (d := dd (orthGraph x)) (j := jo (orthGraph x)) (by omega) (by omega) par en
  refine ⟨_, ?_, L⟩
  omega

end Rays

end TwoHoles
