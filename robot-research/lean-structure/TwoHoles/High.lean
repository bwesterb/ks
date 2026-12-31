import TwoHoles.Energy

/-!
# The second check, part 1: a ray in three or more bases

(4) of 052e and the two averages are sums over the shared rays.  For each `n` and each number `h` of shared rays a combination of them with whole
coefficients is negative at every type of ray, so no list of types of a whole system is needed.  (The text enumerates all lists.)
-/

open Classical TriangleRules OddHoles
open ReflectedRepairs (RayCritical)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace TwoHoles
variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E}

/-- Twice the part of a shared ray in the slack of (4): `r` bases, `b` with two and `c` with three shared rays, `e` extra neighbours. -/
def sl2 (r b c e : ℕ) : ℤ :=
  2 * (-7 * r ^ 2 + (2 * r + e) * r ^ 2 - 5 * ((r - 1) * (2 * r + e)) - 6 * ((r - 1) * e) - 8 * e - 4 * ((r - 2) * (b + 2 * c)) -
    max 0 ((b + 2 * c + e : ℤ) - 2) * max 0 ((b + 2 * c + e : ℤ) - 3) + if c ≠ 0 then (b + 2 * c + e : ℤ) + 2 * r - (if c = 1 then 4 else 0) else 0) -
    3 * b - 8 * c

lemma sum_c2 (h4 : NoFourCycle G) : ∑ v ∈ sh G, c2 G v = 2 * numQ G 2 := by
  have a := sum_zz h4
  have b := sum_cc' (G := G)
  have : ∑ v ∈ sh G, zz G v = ∑ v ∈ sh G, c2 G v + 2 * ∑ v ∈ sh G, cc G v := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v hv => (zz_val h4 (Finset.mem_filter.1 hv).2).1
  omega

lemma sum_shared_priv (cov : ∀ v, 1 ≤ r G v) (g : V → ℤ) : ∑ v, g v = ∑ v with r G v = 1, g v + ∑ v ∈ sh G, g v := by
  have : sh G = Finset.univ.filter fun v => ¬r G v = 1 := by
    ext v; have := cov v; simp only [sh, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [this, Finset.sum_filter_add_sum_filter_not]

/-- The slack of (4) as a sum over the shared rays. -/
lemma slack_sum (h4 : NoFourCycle G) (cov : ∀ v, 1 ≤ r G v) (h12 : (bases G).card = 12) :
    2 * (rhs4 G - 36) = 2 * (540 + 6 * Fintype.card V - 5 * np G) - 14 * dd G + ∑ v ∈ sh G, sl2 (r G v) (c2 G v) (cc G v) (ex G v) := by
  have k0e : ∀ v ∈ sh G, (k0 G v : ℤ) = c2 G v + 2 * cc G v + ex G v := fun v hv => by
    unfold k0; rw [(zz_val h4 (Finset.mem_filter.1 hv).2).1]; push_cast; ring
  have ze : ∀ v ∈ sh G, (zz G v : ℤ) = c2 G v + 2 * cc G v := fun v hv => by
    rw [(zz_val h4 (Finset.mem_filter.1 hv).2).1]; push_cast; ring
  have c2s : ∑ v ∈ sh G, (c2 G v : ℤ) = 2 * numQ G 2 := by exact_mod_cast sum_c2 h4
  have ccs : ∑ v ∈ sh G, (cc G v : ℤ) = 3 * numQ G 3 := by exact_mod_cast sum_cc' (G := G)
  have pr1 : ∑ v with r G v = 1, (r G v : ℤ) ^ 2 = np G := by
    rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.1 hv).2]]; simp [np]
  have pr2 : ∑ v with r G v = 1, (2 * r G v + ex G v : ℤ) * (r G v : ℤ) ^ 2 = 2 * np G + dd G := by
    rw [Finset.sum_congr rfl fun v hv => show (2 * r G v + ex G v : ℤ) * (r G v : ℤ) ^ 2 = 2 + ex G v by rw [(Finset.mem_filter.1 hv).2]; push_cast; ring,
      Finset.sum_add_distrib]
    simp [np, dd, mul_comm]
  have pr3 : ∑ v with r G v = 1, (ex G v : ℤ) = dd G := by simp [dd]
  have P : ∑ v ∈ sh G with cc G v ≠ 0, ((k0 G v : ℤ) + 2 * r G v - if cc G v = 1 then 4 else 0) =
      ∑ v ∈ sh G, if cc G v ≠ 0 then (c2 G v + 2 * cc G v + ex G v : ℤ) + 2 * r G v - (if cc G v = 1 then 4 else 0) else 0 := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun v hv => by rw [k0e v hv]
  have L : ∑ v ∈ sh G, max 0 ((k0 G v : ℤ) - 2) * max 0 ((k0 G v : ℤ) - 3) =
      ∑ v ∈ sh G, max 0 ((c2 G v + 2 * cc G v + ex G v : ℤ) - 2) * max 0 ((c2 G v + 2 * cc G v + ex G v : ℤ) - 3) :=
    Finset.sum_congr rfl fun v hv => by rw [k0e v hv]
  have W : ∑ v ∈ sh G, ((r G v : ℤ) - 2) * zz G v = ∑ v ∈ sh G, ((r G v : ℤ) - 2) * (c2 G v + 2 * cc G v) :=
    Finset.sum_congr rfl fun v hv => by rw [ze v hv]
  unfold rhs4
  simp only
  rw [P, L, W, h12, sum_shared_priv cov fun v => (r G v : ℤ) ^ 2, sum_shared_priv cov fun v => (2 * r G v + ex G v : ℤ) * (r G v : ℤ) ^ 2,
    sum_shared_priv cov fun v => (ex G v : ℤ), pr1, pr2, pr3]
  have S : ∑ v ∈ sh G, sl2 (r G v) (c2 G v) (cc G v) (ex G v) = 2 * (-7 * ∑ v ∈ sh G, (r G v : ℤ) ^ 2 + ∑ v ∈ sh G, (2 * r G v + ex G v : ℤ) * (r G v : ℤ) ^ 2 -
      5 * ∑ v ∈ sh G, ((r G v : ℤ) - 1) * (2 * r G v + ex G v) - 6 * ∑ v ∈ sh G, ((r G v : ℤ) - 1) * ex G v - 8 * ∑ v ∈ sh G, (ex G v : ℤ) -
      4 * ∑ v ∈ sh G, ((r G v : ℤ) - 2) * (c2 G v + 2 * cc G v) -
      ∑ v ∈ sh G, max 0 ((c2 G v + 2 * cc G v + ex G v : ℤ) - 2) * max 0 ((c2 G v + 2 * cc G v + ex G v : ℤ) - 3) +
      ∑ v ∈ sh G, if cc G v ≠ 0 then (c2 G v + 2 * cc G v + ex G v : ℤ) + 2 * r G v - (if cc G v = 1 then 4 else 0) else 0) -
      3 * ∑ v ∈ sh G, (c2 G v : ℤ) - 8 * ∑ v ∈ sh G, (cc G v : ℤ) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold sl2; split_ifs <;> ring
  rw [S, c2s, ccs]
  push_cast
  ring

/-! ### The certificates -/

/-- `s, a, b, δ, ε, γ, μ, ν`: coefficients of the slack, of (1), of (2), of `d + j ≥ 2p`, of `∑ (z² - 2c) ≤ h (h-1)`, of "a ray in three bases", of
`∑ (r - 1) = 36 - n` and of the number of shared rays. -/
def certs : List (ℕ × ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := [(29, 1, 0, 0, 0, 0, 0, 1000000000000, -1000000000000, 7000000000000),
  (29, 2, 1000000000000, 253063167, 100657, 402340, 18605864100422, 0, -36768504901760, 234345760613664),
  (29, 3, 1000000000000, 52973730, 1570210, 3094600, 6946076493935, 42848707160669, -13583696951996, -569262968335),
  (29, 4, 1000000000000, 34769783, 1703909, 28660, 4235464889375, 26634055434263, -16423705811535, -9692605974766),
  (29, 5, 1000000000000, 16565914, 1837607, 14780, 3697009557652, 32720061289815, -15155287536516, -23268641925108),
  (29, 6, 1000000000000, 16565914, 1837607, 14780, 3697009557652, 32720061289815, -15155287536516, -23268641925108),
  (30, 1, 1000000000000, 266768292, 0, 35840, 6587309451220, 0, -56525419207317, 362384412529098),
  (30, 2, 1000000000000, 70639567, 1440464, 11840, 17255267218640, 55973055066332, -8537289115993, -5481555001217),
  (30, 3, 1000000000000, 34769783, 1703909, 28660, 5528418811867, 38270640736691, -13837797966551, -14864421664734),
  (30, 4, 1000000000000, 16565914, 1837607, 14780, 3697009557652, 32720061289815, -15155287536516, -23268641925108),
  (30, 5, 1000000000000, 16565914, 1837607, 14780, 3697009557652, 32720061289815, -15155287536516, -23268641925108)]

/-- The combination at one type. -/
def at1 (s a b ep ga mu : ℤ) (r p q e : ℕ) : ℤ :=
  s * sl2 r p q e + a * prN r p q e + b * (17 * prN r p q e + 16 * cdN r p q e) - ep * ((p + 2 * q) ^ 2 - 2 * q) + (if 2 < r then ga else 0) - mu * (r - 1)

/-- One certificate is good. -/
def good : ℕ × ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ → Bool
  | (n, h, s, a, b, de, ep, ga, mu, nu) =>
    decide (0 ≤ s) && decide (0 ≤ a) && decide (0 ≤ b) && decide (0 ≤ de) && decide (0 ≤ ep) && decide (0 ≤ ga) &&
    decide (de + 52480 * a + 7145500 * b ≤ 14 * s) && decide (de ≤ 400568 * a + 2541000 * b) &&
    decide (s * (2 * (540 + 6 * n - 5 * (n - h))) + a * (517136 * (n - h) - 2 * 10 ^ 7) + b * (254000 * (n - h) - 50 * 10 ^ 7) - 2 * (n - h) * de +
      ep * (h * (h - 1)) - ga + mu * (36 - n) + nu * h < 0) &&
    (List.range 7).all fun r => (List.range 9).all fun p => (List.range 9).all fun q => (List.range 7).all fun e =>
      !(decide (p + q ≤ r + 2)) || !(decide (p + 2 * q + e + (r + 2) + 4 ≤ 12)) || !(decide (2 < r + 2) || decide (p + 2 * q + e + (r + 2) + 5 ≤ 12)) ||
      !(decide (1 ≤ p + 2 * q + e)) || !(decide (2 < r + 2) || !(decide (p + 2 * q = 1)) || decide (1 ≤ e)) ||
      decide (at1 s a b ep ga mu (r + 2) p q e ≤ nu)

set_option maxRecDepth 100000 in
lemma certs_good : ∀ t ∈ certs, good t = true := by decide +kernel

lemma certs_all : ∀ n ∈ [29, 30], ∀ h ∈ List.range (36 - n), 1 ≤ h → ∃ t ∈ certs, t.1 = n ∧ t.2.1 = h := by decide +kernel

section Rays
variable (h : IsKS x) (hc : RayCritical (orthGraph x) (bases (orthGraph x))) (cov : ∀ v, 1 ≤ r (orthGraph x) v) (h12 : (bases (orthGraph x)).card = 12)
include h hc cov h12

/-- What is known about the type of a shared ray. -/
lemma type_facts {v : V} (hv : 2 ≤ r (orthGraph x) v) :
    c2 (orthGraph x) v + cc (orthGraph x) v ≤ r (orthGraph x) v ∧
    c2 (orthGraph x) v + 2 * cc (orthGraph x) v + ex (orthGraph x) v + r (orthGraph x) v + 4 ≤ 12 ∧
    (r (orthGraph x) v = 2 → c2 (orthGraph x) v + 2 * cc (orthGraph x) v + ex (orthGraph x) v + r (orthGraph x) v + 5 ≤ 12) ∧
    1 ≤ c2 (orthGraph x) v + 2 * cc (orthGraph x) v + ex (orthGraph x) v ∧
    (r (orthGraph x) v = 2 → c2 (orthGraph x) v + 2 * cc (orthGraph x) v = 1 → 1 ≤ ex (orthGraph x) v) := by
  have h4 := noFourCycle (ks_rays h)
  obtain ⟨z, le⟩ := zz_val h4 hv
  have k := k0_le h4 cov v
  unfold k0 at k
  have f := four h v
  rw [h12] at f
  refine ⟨le, by omega, fun h2 => ?_, ?_, fun h2 h1 => active_of h4 (unc h) hc v h2 (by omega)⟩
  · have := five h h2.le; omega
  · by_contra hn
    have := zero_pos h4 (unc h) hc cov (v := v) (by omega)
    omega

lemma np_sh : np (orthGraph x) + (sh (orthGraph x)).card = Fintype.card V := by
  have := sum_shared_priv cov fun _ => 1
  simp only [Finset.sum_const, mul_one, nsmul_eq_mul, Finset.card_univ] at this
  unfold np; exact_mod_cast this.symm

lemma sum_mult : ∑ v ∈ sh (orthGraph x), ((r (orthGraph x) v : ℤ) - 1) + Fintype.card V = 36 := by
  have := sum_rZ (G := orthGraph x)
  rw [h12, sum_shared_priv cov fun v => (r (orthGraph x) v : ℤ), Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.1 hv).2]] at this
  have e := np_sh h hc cov h12
  push_cast at this
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_one] at this ⊢
  unfold np at e
  have : ((({v | r (orthGraph x) v = 1} : Finset V).card : ℤ)) + (sh (orthGraph x)).card = Fintype.card V := by exact_mod_cast e
  linarith

/-- **Every ray lies in at most two bases** if there is no pentagon. -/
theorem flat (hn : Fintype.card V = 29 ∨ Fintype.card V = 30) (nr : ∀ c, ¬Ring (orthGraph x) c) (v : V) : r (orthGraph x) v ≤ 2 := by
  by_contra hv
  have hvs : v ∈ sh (orthGraph x) := Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
  have h4 := noFourCycle (ks_rays h)
  have sm := sum_mult h hc cov h12
  have np1 := np_sh h hc cov h12
  -- the number of shared rays
  have hh : (sh (orthGraph x)).card + Fintype.card V < 36 := by
    have : ((sh (orthGraph x)).card : ℤ) < ∑ v ∈ sh (orthGraph x), ((r (orthGraph x) v : ℤ) - 1) := by
      rw [Finset.card_eq_sum_ones]; push_cast
      refine Finset.sum_lt_sum (fun u hu => ?_) ⟨v, hvs, by omega⟩
      have := (Finset.mem_filter.1 hu).2; omega
    omega
  have h1 : 1 ≤ (sh (orthGraph x)).card := Finset.card_pos.2 ⟨v, hvs⟩
  obtain ⟨⟨n, k, s, a, b, de, ep, ga, mu, nu⟩, ht, en, ek⟩ := certs_all (Fintype.card V) (by rcases hn with e | e <;> simp [e]) (sh (orthGraph x)).card
    (List.mem_range.2 (by omega)) h1
  have g := certs_good _ ht
  simp only at en ek
  subst en ek
  unfold good at g
  simp only [Bool.and_eq_true, decide_eq_true_eq] at g
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨s0, a0⟩, b0⟩, de0⟩, ep0⟩, ga0⟩, cd⟩, cj⟩, const⟩, tab⟩ := g
  -- the type of each ray
  have each : ∀ u ∈ sh (orthGraph x), at1 s a b ep ga mu (r (orthGraph x) u) (c2 (orthGraph x) u) (cc (orthGraph x) u) (ex (orthGraph x) u) ≤ nu := fun u hu => by
    have hu := (Finset.mem_filter.1 hu).2
    obtain ⟨f1, f2, f3, f4, f5⟩ := type_facts h hc cov h12 hu
    obtain ⟨m, em⟩ := Nat.exists_eq_add_of_le' hu
    rw [em] at f1 f2 f3 f5 ⊢
    have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 tab m (List.mem_range.2 (by omega))) (c2 (orthGraph x) u)
      (List.mem_range.2 (by omega))) (cc (orthGraph x) u) (List.mem_range.2 (by omega))) (ex (orthGraph x) u) (List.mem_range.2 (by omega))
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Bool.or_eq_false_iff] at this
    rcases this with ((((q | q) | q) | q) | q) | q
    · exact absurd f1 q
    · exact absurd f2 q
    · exact absurd (f3 (by omega)) q.2
    · exact absurd f4 q
    · have := f5 (by omega) (by have := q.1.2; simpa using this); exact absurd this q.2
    · exact q
  have total := Finset.sum_le_sum each
  rw [Finset.sum_const, nsmul_eq_mul] at total
  -- the inequalities
  have E0 := slack_sum h4 cov h12
  have E0' : (0:ℤ) ≤ rhs4 (orthGraph x) - 36 := by
    have := (four_ineq h4 nr cov (unc h)).1.trans (four_ineq h4 nr cov (unc h)).2
    rw [h12] at this; push_cast at this; linarith
  have E1 : (2 * 10 ^ 7 + 258568 * (dd (orthGraph x) + jo (orthGraph x)) + 142000 * jo (orthGraph x) : ℤ) ≤ 311048 * dd (orthGraph x) +
    517136 * np (orthGraph x) + ∑ v ∈ sh (orthGraph x), (prN (r (orthGraph x) v) (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v) : ℤ) := by
    exact_mod_cast energy_one h hc cov
  have E2 : (50 * 10 ^ 7 + 127000 * (dd (orthGraph x) + jo (orthGraph x)) + 2414000 * jo (orthGraph x) : ℤ) ≤ 7272500 * dd (orthGraph x) +
    254000 * np (orthGraph x) + ∑ v ∈ sh (orthGraph x), (17 * prN (r (orthGraph x) v) (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v) +
      16 * cdN (r (orthGraph x) v) (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v) : ℤ) := by
    exact_mod_cast energy_two h hc cov (rings_none h4 nr (.inl (by omega)))
  have E3 : (2 * np (orthGraph x) : ℤ) ≤ dd (orthGraph x) + jo (orthGraph x) := by
    exact_mod_cast (by have := surplus_eq h hc cov; omega : 2 * np (orthGraph x) ≤ dd (orthGraph x) + jo (orthGraph x))
  have E4 : ∑ v ∈ sh (orthGraph x), (((c2 (orthGraph x) v : ℤ) + 2 * cc (orthGraph x) v) ^ 2 - 2 * cc (orthGraph x) v) ≤
      ((sh (orthGraph x)).card : ℤ) * (((sh (orthGraph x)).card : ℤ) - 1) := by
    have m := HighMultiplicity.mate_count x (orthGraph x) (bases (orthGraph x)) (embedding h) fun t ht => mem_bases.1 ht
    have e : (Finset.univ.filter (NoFourfold.Shared (bases (orthGraph x)))) = sh (orthGraph x) := by ext v; simp [sh, qq_shared]
    have e3 : HighMultiplicity.bases (bases (orthGraph x)) 3 = numQ (orthGraph x) 3 := by
      unfold HighMultiplicity.bases numQ; congr 1; ext t; rw [Finset.mem_filter, Finset.mem_filter, qq_sharedIn]
    unfold HighMultiplicity.numSh at m
    rw [e, e3] at m
    have z : ∀ v ∈ sh (orthGraph x), HighMultiplicity.zz (bases (orthGraph x)) v ^ 2 = (c2 (orthGraph x) v + 2 * cc (orthGraph x) v) ^ 2 := fun v hv => by
      have ty := HighMultiplicity.type_of (T := bases (orthGraph x)) (fun t ht => mem_bases.1 ht) ((qq_shared v).2 (Finset.mem_filter.1 hv).2)
      rw [occ_two, occ_three] at ty; rw [ty.1]
    rw [Finset.sum_congr rfl z] at m
    have m' : (∑ v ∈ sh (orthGraph x), ((c2 (orthGraph x) v : ℤ) + 2 * cc (orthGraph x) v) ^ 2) ≤
        ((sh (orthGraph x)).card : ℤ) * (((sh (orthGraph x)).card : ℤ) - 1) + 6 * (numQ (orthGraph x) 3 : ℤ) := by
      have := (Nat.cast_le (α := ℤ)).2 m
      push_cast [Nat.cast_sub h1] at this; exact this
    have ccs : ∑ v ∈ sh (orthGraph x), (cc (orthGraph x) v : ℤ) = 3 * numQ (orthGraph x) 3 := by exact_mod_cast sum_cc' (G := orthGraph x)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ccs]; linarith
  have E5 : (1:ℤ) ≤ ∑ v ∈ sh (orthGraph x), if 2 < r (orthGraph x) v then (1:ℤ) else 0 := by
    have := Finset.single_le_sum (f := fun v => if 2 < r (orthGraph x) v then (1:ℤ) else 0) (fun u _ => by split_ifs <;> norm_num) hvs
    rw [if_pos (by omega)] at this; exact this
  have split : ∑ u ∈ sh (orthGraph x), at1 s a b ep ga mu (r (orthGraph x) u) (c2 (orthGraph x) u) (cc (orthGraph x) u) (ex (orthGraph x) u) =
      s * ∑ v ∈ sh (orthGraph x), sl2 (r (orthGraph x) v) (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v) +
      a * ∑ v ∈ sh (orthGraph x), (prN (r (orthGraph x) v) (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v) : ℤ) +
      b * ∑ v ∈ sh (orthGraph x), (17 * prN (r (orthGraph x) v) (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v) +
        16 * cdN (r (orthGraph x) v) (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v) : ℤ) -
      ep * ∑ v ∈ sh (orthGraph x), (((c2 (orthGraph x) v : ℤ) + 2 * cc (orthGraph x) v) ^ 2 - 2 * cc (orthGraph x) v) +
      ga * (∑ v ∈ sh (orthGraph x), if 2 < r (orthGraph x) v then (1:ℤ) else 0) - mu * ∑ v ∈ sh (orthGraph x), ((r (orthGraph x) v : ℤ) - 1) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold at1; split_ifs <;> ring
  rw [split] at total
  have npz : (np (orthGraph x) : ℤ) = Fintype.card V - (sh (orthGraph x)).card := by have : (np (orthGraph x) : ℤ) + (sh (orthGraph x)).card = Fintype.card V := by exact_mod_cast np1
                                                                                     linarith
  have d0 : (0:ℤ) ≤ dd (orthGraph x) := Int.natCast_nonneg _
  have j0 : (0:ℤ) ≤ jo (orthGraph x) := Int.natCast_nonneg _
  generalize ∑ v ∈ sh (orthGraph x), sl2 (r (orthGraph x) v) (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v) = S0 at *
  generalize ∑ v ∈ sh (orthGraph x), (prN (r (orthGraph x) v) (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v) : ℤ) = S1 at *
  generalize ∑ v ∈ sh (orthGraph x), (17 * prN (r (orthGraph x) v) (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v) +
        16 * cdN (r (orthGraph x) v) (c2 (orthGraph x) v) (cc (orthGraph x) v) (ex (orthGraph x) v) : ℤ) = S2 at *
  generalize ∑ v ∈ sh (orthGraph x), (((c2 (orthGraph x) v : ℤ) + 2 * cc (orthGraph x) v) ^ 2 - 2 * cc (orthGraph x) v) = S3 at *
  generalize (∑ v ∈ sh (orthGraph x), if 2 < r (orthGraph x) v then (1:ℤ) else 0) = S4 at *
  generalize ∑ v ∈ sh (orthGraph x), ((r (orthGraph x) v : ℤ) - 1) = S5 at *
  generalize (dd (orthGraph x) : ℤ) = d at *
  generalize (jo (orthGraph x) : ℤ) = j at *
  generalize ((sh (orthGraph x)).card : ℤ) = k at *
  generalize (Fintype.card V : ℤ) = n at *
  rw [npz] at E0 E1 E2 E3
  have S5e : S5 = 36 - n := by linarith
  subst S5e
  have F0 := mul_nonneg s0 E0'
  have F1 := mul_le_mul_of_nonneg_left E1 a0
  have F2 := mul_le_mul_of_nonneg_left E2 b0
  have F3 := mul_le_mul_of_nonneg_left E3 de0
  have F4 := mul_le_mul_of_nonneg_left E4 ep0
  have F5 := mul_le_mul_of_nonneg_left E5 ga0
  have F6 := mul_le_mul_of_nonneg_right cd d0
  have F7 := mul_le_mul_of_nonneg_right cj j0
  have F8 : s * (2 * (rhs4 (orthGraph x) - 36)) = s * (2 * (540 + 6 * n - 5 * (n - k)) - 14 * d + S0) := by rw [E0]
  linarith

end Rays

end TwoHoles
