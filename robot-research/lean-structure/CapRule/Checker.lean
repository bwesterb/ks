import CapRule.Areas
import PatternRule.Checker

/-!
# A checker for certificates of the cap rule

Whole numbers only.  `Capped pk ph s` is a finite computation about the graph6 string `s`: it names a
ray `v` and charges `c/q` on bases of the graph, and follows a decision tree that starts with "`v` is
in `D`, its neighbours are not"; a branch is closed when the charges that are certainly paid reach
`q`.  The price of the charges, with `pk/10⁷` for one neighbour and `ph/10⁷` for two, must be less than
`0.29289 < c`.  `no_rays_of`: if `pk/10⁷`, `ph/10⁷` bound true numbers, the graph has no position,
not even with repeated lines.  Rows, trees and `run` are those of `PatternRule/Checker.lean`.
-/

open scoped InnerProductSpace Classical

namespace CapRule

open TriangleRules StarBases PatternRule

/-- Upper bound for the cost of a row, times `10⁷ q`. -/
def price (pk ph : ℕ) (r : Row) : ℕ :=
  r.c * (bif Nat.beq r.k 0 then 1213300 else bif Nat.beq r.k 1 then pk else ph)

/-- `v`: the ray; `n`, `len`, `bits`: the graph6 string as numbers; `nb`: the neighbours of each ray. -/
def check (pk ph : ℕ) (s : String) (v n len bits q : ℕ) (rows : List Row) (nb tree : List ℕ) :
    Bool :=
  Nat.blt v n && Nat.beq (ThreeSquares.g6Order s) n && Nat.beq (ThreeSquares.g6Len s) len &&
  Nat.beq (ThreeSquares.g6Bits s) bits && Nat.beq nb.length n && okNb n len bits nb &&
  rows.all (Row.ok nb) && Nat.blt (rows.map (price pk ph)).sum (2928900 * q) &&
  run q (fun D X => bound D X rows) nb tree [(1 <<< v, nb.getD v 0)]

/-- A certificate exists. -/
def Capped (pk ph : ℕ) (s : String) : Prop :=
  ∃ v n len bits q rows nb tree, check pk ph s v n len bits q rows nb tree = true

lemma c_gt : 0.29289 < c := by rw [c_eq]; linarith [c45_lt]

section Sound
variable {N : ℕ} {G : SimpleGraph (Fin N)} {nb : List ℕ}

lemma charge_price (hN : 0 < N) {q : ℕ} (hq : 0 < q) (r : Row) {k h : ℝ} {pk ph : ℕ}
    (hk : k ≤ pk / 10000000) (hh : h ≤ ph / 10000000) :
    (r.charge hN q).c * num k h (r.charge hN q).seen ≤ (price pk ph r : ℝ) / (10000000 * q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have key : ∀ (A : ℝ) (m : ℕ), A ≤ m / 10000000 →
      (r.c : ℝ) / q * A ≤ ((r.c * m : ℕ) : ℝ) / (10000000 * q) := by
    intro A m h
    calc (r.c : ℝ) / q * A ≤ r.c / q * (m / 10000000) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by push_cast; field_simp
  unfold Row.charge price
  by_cases k0 : r.k = 0
  · simp only [k0, ite_true]; exact key g 1213300 (by have := g_bounds.2; norm_num; linarith)
  · by_cases k1 : r.k = 1
    · simp only [k1]; exact key k pk hk
    · have e0 : Nat.beq r.k 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact k0
      have e1 : Nat.beq r.k 1 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact k1
      simp only [k0, k1, ite_false, e0, e1, Bool.cond_false]
      exact key h ph hh

/-- A closed tree that starts at `v` proves the covering condition for the sets that contain `v`. -/
theorem covers_at (hN : 0 < N) (hG : Good G nb) {q : ℕ} (hq : 0 < q) (rows : List Row)
    (tree : List ℕ) (v : Fin N) (h1 : rows.all (Row.ok nb) = true)
    (h3 : run q (fun D X => bound D X rows) nb tree [(1 <<< v.val, nb.getD v 0)] = true)
    (D : Set (Fin N)) (hD : Indep G D) (hv : v ∈ D) :
    1 ≤ ∑ i : Fin rows.length, if (rows[i].charge hN q).Paid D then (rows[i].charge hN q).c else 0 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ok : ∀ i : Fin rows.length, rows[i].ok nb = true := fun i =>
    List.all_eq_true.1 h1 _ (List.getElem_mem _)
  have h := run_sound hG q (fun _ _ _ hF => bound_le hF rows) tree _ h3 _ _ List.mem_cons_self D hD
    ⟨fun i hi => by rw [testBit_shift _ i hi]; exact ⟨v.2, hv⟩, fun i hi => by
      obtain ⟨h1, h2, h3⟩ := hG v i hi
      rintro ⟨h4, h5⟩
      exact hD v hv _ h5 h3⟩
  simp only [charge_paid hN hG q (ok _)]
  have e : ∀ i : Fin rows.length, (if rows[i].paid D then (rows[i].charge hN q).c else 0) =
      (((if rows[i].paid D then rows[i].c else 0 : ℕ)) : ℝ) / q := by
    intro i; split_ifs <;> simp [Row.charge]
  rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_div, le_div_iff₀ hq', one_mul,
    ← Nat.cast_sum]
  have e2 := Fin.sum_univ_fun_getElem rows fun r => if r.paid D then r.c else 0
  rw [← e2] at h
  exact_mod_cast h

theorem cost_le (hN : 0 < N) {q : ℕ} (hq : 0 < q) (rows : List Row) {k h : ℝ} {pk ph : ℕ}
    (hk : k ≤ pk / 10000000) (hh : h ≤ ph / 10000000) :
    ∑ i : Fin rows.length, (rows[i].charge hN q).c * num k h (rows[i].charge hN q).seen ≤
      ((rows.map (price pk ph)).sum : ℝ) / (10000000 * q) := by
  refine (Finset.sum_le_sum fun i _ => charge_price hN hq rows[i] hk hh).trans_eq ?_
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have e2 := Fin.sum_univ_fun_getElem rows (price pk ph)
  rw [← e2]; rfl

end Sound

/-- **A valid certificate excludes the graph**, for all true numbers `k ≤ pk/10⁷`, `h ≤ ph/10⁷`. -/
theorem no_rays_of {k h : ℝ} (hn : Numbers k h) {pk ph : ℕ} (hk : k ≤ pk / 10000000)
    (hh : h ≤ ph / 10000000) {s : String} (H : Capped pk ph s) : ThreeSquares.NoRays s := by
  obtain ⟨v, n, len, bits, q, rows, nb, tree, H⟩ := H
  simp only [check, Bool.and_eq_true, Nat.beq_eq] at H
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := H
  have hG := good_of_okNb h1 h2 h3 h4 h5
  have hv : v < ThreeSquares.g6Order s := h1 ▸ blt_lt h0
  have hN : 0 < ThreeSquares.g6Order s := by omega
  have h7 := blt_lt h7
  have hq : 0 < q := by omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rintro ⟨x, hx, ho⟩
  have hr : ∀ i : Fin rows.length, (rows[i].charge hN q).Fits (ThreeSquares.g6Graph s) := fun i =>
    charge_fits hN hG q (List.all_eq_true.1 h6 _ (List.getElem_mem _))
  have a := cap_charges _ ⟨v, hv⟩ (fun i : Fin rows.length => rows[i].charge hN q) k h hn hr
    (covers_at hN hG hq rows tree ⟨v, hv⟩ h6 h8) ⟨x, hx, ho⟩
  have b := cost_le hN hq rows hk hh
  have d : ((rows.map (price pk ph)).sum : ℝ) / (10000000 * q) < 0.29289 := by
    rw [div_lt_iff₀ (by positivity)]
    have : ((rows.map (price pk ph)).sum : ℝ) < ((2928900 * q : ℕ) : ℝ) := by exact_mod_cast h7
    push_cast at this ⊢; linarith
  linarith [c_gt]

lemma kap_le : kap ≤ 0.05153 := by rw [kap_eq]; linarith [c45_lt]

/-- With `k = 0.05153` and `h = g/4 ≤ 0.0303325`. -/
theorem no_rays_quarter {s : String} : Capped 515300 303325 s → ThreeSquares.NoRays s :=
  no_rays_of numbers_lean (by have := kap_le; norm_num; linarith)
    (by have := g_bounds.2; norm_num; linarith)

/-- With `k = 0.05153` and `h = k/2`. -/
theorem no_rays_half {s : String} : Capped 515300 257650 s → ThreeSquares.NoRays s :=
  no_rays_of (numbers_half numbers_lean) (by have := kap_le; norm_num; linarith)
    (by have := kap_le; norm_num; linarith)

end CapRule
