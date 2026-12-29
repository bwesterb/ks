import PatternRule.ThreeAreas
import ThreeSquares.Statement

/-!
# A checker for certificates with three areas

Whole numbers only.  `Certified s` is a finite computation about the graph6 string `s`;
`no_rays`: it implies `ThreeSquares.NoRays s` (no nonzero vectors with these right angles, not even
with repeated lines).  Condition (∗) is not tested set by set: a decision tree is followed, and a
branch is closed as soon as the charges that are certainly paid reach the denominator `q`.
-/

open scoped InnerProductSpace Classical

namespace PatternRule

open TriangleRules StarBases

/-- A charge in whole numbers: `c / q` on the base `a, b, d`; `k = 0`: no neighbour, `k = 1`: `v`
is a neighbour of `a`, otherwise `v` is one of `a` and `w` one of `b`. -/
structure Row where
  c : ℕ
  a : ℕ
  b : ℕ
  d : ℕ
  k : ℕ
  v : ℕ
  w : ℕ

/-- The charge is certainly paid if all rays of `D` are 1 and all rays of `X` are 0. -/
def Row.sure (D X : ℕ) (r : Row) : Bool :=
  X.testBit r.a && (X.testBit r.b && (X.testBit r.d &&
    (Nat.beq r.k 0 || (D.testBit r.v && (Nat.beq r.k 1 || D.testBit r.w)))))

def bound (D X : ℕ) : List Row → ℕ
  | [] => 0
  | r :: rs => bif r.sure D X then r.c + bound D X rs else bound D X rs

/-- The decision tree, as a list in the order "node, branch `v = 1`, branch `v = 0`": `0` closes a
branch, `v + 1` splits at the ray `v`.  `B D X` is a lower bound for the sum.  `nb`: the neighbours of each ray as binary numbers. -/
def run (q : ℕ) (B : ℕ → ℕ → ℕ) (nb : List ℕ) : List ℕ → List (ℕ × ℕ) → Bool
  | [], st => st.isEmpty
  | _ :: _, [] => false
  | 0 :: ks, (D, X) :: st => Nat.ble q (B D X) && run q B nb ks st
  | (v + 1) :: ks, (D, X) :: st =>
    run q B nb ks ((D ||| 1 <<< v, X ||| nb.getD v 0) :: (D, X ||| 1 <<< v) :: st)

/-- `i`, `j` are joined, by the list `nb`. -/
def jn (nb : List ℕ) (i j : ℕ) : Bool := (nb.getD i 0).testBit j

def Row.ok (nb : List ℕ) (r : Row) : Bool :=
  jn nb r.a r.b && jn nb r.a r.d && jn nb r.b r.d &&
    (Nat.beq r.k 0 || (jn nb r.a r.v && (Nat.beq r.k 1 || jn nb r.b r.w)))

/-- Upper bounds for the three areas, times `10⁷`. -/
def Row.price (r : Row) : ℕ :=
  r.c * (bif Nat.beq r.k 0 then 1213300 else bif Nat.beq r.k 1 then 515300 else 303325)

/-- Every pair of the list `nb` is a pair of the graph6 string. -/
def okNb (n len bits : ℕ) (nb : List ℕ) : Bool :=
  (List.range n).all fun i => Nat.blt (nb.getD i 0) (2 ^ n) && (List.range n).all fun j =>
    !jn nb i j || (!Nat.beq i j && ThreeSquares.bitAt len bits (ThreeSquares.place (min i j) (max i j)))

def check (s : String) (n len bits q : ℕ) (rows : List Row) (nb tree : List ℕ) : Bool :=
  Nat.beq (ThreeSquares.g6Order s) n && Nat.beq (ThreeSquares.g6Len s) len &&
  Nat.beq (ThreeSquares.g6Bits s) bits && Nat.beq nb.length n && okNb n len bits nb &&
  rows.all (Row.ok nb) && Nat.blt (rows.map Row.price).sum (10000000 * q) &&
  run q (fun D X => bound D X rows) nb tree [(0, 0)]

/-- A certificate exists. -/
def Certified (s : String) : Prop :=
  ∃ n len bits q rows nb tree, check s n len bits q rows nb tree = true

/-! ### Soundness -/

section Sound
variable {N : ℕ} {G : SimpleGraph (Fin N)} {nb : List ℕ}

/-- The list `nb` describes pairs of `G`. -/
def Good (G : SimpleGraph (Fin N)) (nb : List ℕ) : Prop :=
  ∀ i j, jn nb i j = true → ∃ (hi : i < N) (hj : j < N), G.Adj ⟨i, hi⟩ ⟨j, hj⟩

/-- `i` is a member of `S`. -/
def In (S : Set (Fin N)) (i : ℕ) : Prop := ∃ h : i < N, (⟨i, h⟩ : Fin N) ∈ S

/-- The state `(D, X)` of the tree is right for `S`. -/
def Fit (S : Set (Fin N)) (D X : ℕ) : Prop :=
  (∀ i, D.testBit i = true → In S i) ∧ ∀ i, X.testBit i = true → ¬In S i

/-- The charge is paid at `S`. -/
def Row.paid (S : Set (Fin N)) (r : Row) : Prop :=
  ¬In S r.a ∧ ¬In S r.b ∧ ¬In S r.d ∧ (r.k = 0 ∨ (In S r.v ∧ (r.k = 1 ∨ In S r.w)))

lemma sure_paid {S : Set (Fin N)} {D X : ℕ} (h : Fit S D X) {r : Row} (hr : r.sure D X = true) :
    r.paid S := by
  simp only [Row.sure, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hr
  exact ⟨h.2 _ hr.1, h.2 _ hr.2.1, h.2 _ hr.2.2.1,
    hr.2.2.2.imp_right fun k => ⟨h.1 _ k.1, k.2.imp_right (h.1 _)⟩⟩

lemma bound_le {S : Set (Fin N)} {D X : ℕ} (h : Fit S D X) (rows : List Row) :
    bound D X rows ≤ (rows.map fun r => if r.paid S then r.c else 0).sum := by
  induction rows with
  | nil => simp [bound]
  | cons r rs ih =>
    rw [bound, List.map_cons, List.sum_cons]
    cases hr : r.sure D X with
    | true => rw [Bool.cond_true, ite_eq_left (sure_paid h hr)]; omega
    | false => rw [Bool.cond_false]; omega

lemma blt_lt {m n : ℕ} (h : Nat.blt m n = true) : m < n := by rwa [Nat.blt_eq] at h

lemma testBit_shift (v i : ℕ) : (1 <<< v).testBit i = true → i = v := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; intro h; exact (of_decide_eq_true h).symm

/-- If `B` is a lower bound for `F`, a closed tree proves `q ≤ F S` for every independent `S`. -/
theorem run_sound (hG : Good G nb) (q : ℕ) {B : ℕ → ℕ → ℕ} {F : Set (Fin N) → ℕ}
    (hB : ∀ S D X, Fit S D X → B D X ≤ F S) (tree : List ℕ) :
    ∀ st, run q B nb tree st = true → ∀ D X, (D, X) ∈ st → ∀ S, Indep G S → Fit S D X →
      q ≤ F S := by
  induction tree with
  | nil =>
    intro st h D X hm
    cases st with
    | nil => cases hm
    | cons _ _ => cases h
  | cons k ks ih =>
    intro st h D X hm S hS hF
    cases st with
    | nil => cases hm
    | cons t st =>
      obtain ⟨D', X'⟩ := t
      cases k with
      | zero =>
        rw [run, Bool.and_eq_true] at h
        rcases List.mem_cons.1 hm with e | hm
        · cases e; exact (Nat.le_of_ble_eq_true h.1).trans (hB _ _ _ hF)
        · exact ih st h.2 D X hm S hS hF
      | succ v =>
        rw [run] at h
        rcases List.mem_cons.1 hm with e | hm
        · cases e
          by_cases hv : In S v
          · refine ih _ h _ _ List.mem_cons_self S hS ⟨fun i hi => ?_, fun i hi => ?_⟩
            · rw [Nat.testBit_or, Bool.or_eq_true] at hi
              rcases hi with hi | hi
              · exact hF.1 i hi
              · rw [testBit_shift v i hi]; exact hv
            · rw [Nat.testBit_or, Bool.or_eq_true] at hi
              rcases hi with hi | hi
              · exact hF.2 i hi
              · obtain ⟨h1, h2, h3⟩ := hG v i hi
                rintro ⟨h4, h5⟩
                obtain ⟨h6, h7⟩ := hv
                exact hS _ h7 _ h5 h3
          · refine ih _ h _ _ (List.mem_cons_of_mem _ List.mem_cons_self) S hS
              ⟨hF.1, fun i hi => ?_⟩
            rw [Nat.testBit_or, Bool.or_eq_true] at hi
            rcases hi with hi | hi
            · exact hF.2 i hi
            · rw [testBit_shift v i hi]; exact hv
        · exact ih _ h _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) S hS hF

/-- The vertex with number `i` (the last one if `i` is too large). -/
def vx (hN : 0 < N) (i : ℕ) : Fin N := ⟨min i (N - 1), by omega⟩

lemma vx_mem (hN : 0 < N) (S : Set (Fin N)) {i : ℕ} (h : i < N) : vx hN i ∈ S ↔ In S i := by
  have : vx hN i = ⟨i, h⟩ := Fin.ext (by simp only [vx]; omega)
  rw [this]; exact ⟨fun k => ⟨h, k⟩, fun k => k.2⟩

lemma vx_adj (hN : 0 < N) (hG : Good G nb) {i j : ℕ} (h : jn nb i j = true) :
    G.Adj (vx hN i) (vx hN j) := by
  obtain ⟨h1, h2, h3⟩ := hG i j h
  have e1 : vx hN i = ⟨i, h1⟩ := Fin.ext (by simp only [vx]; omega)
  have e2 : vx hN j = ⟨j, h2⟩ := Fin.ext (by simp only [vx]; omega)
  rw [e1, e2]; exact h3

/-- The charge of a row. -/
noncomputable def Row.charge (hN : 0 < N) (q : ℕ) (r : Row) : Charge (Fin N) where
  c := r.c / q
  p := vx hN r.a
  q := vx hN r.b
  r := vx hN r.d
  seen := if r.k = 0 then .all else if r.k = 1 then .one (vx hN r.v) else
    .two (vx hN r.v) (vx hN r.w)

lemma Row.ok_iff {r : Row} : r.ok nb = true ↔ jn nb r.a r.b = true ∧ jn nb r.a r.d = true ∧
    jn nb r.b r.d = true ∧ (r.k = 0 ∨ (jn nb r.a r.v = true ∧ (r.k = 1 ∨ jn nb r.b r.w = true))) := by
  simp only [Row.ok, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, and_assoc]

lemma charge_fits (hN : 0 < N) (hG : Good G nb) (q : ℕ) {r : Row} (hr : r.ok nb = true) :
    (r.charge hN q).Fits G := by
  obtain ⟨h1, h2, h3, h4⟩ := Row.ok_iff.1 hr
  refine ⟨by unfold Row.charge; positivity, vx_adj hN hG h1, vx_adj hN hG h2, vx_adj hN hG h3, ?_⟩
  unfold Row.charge
  by_cases k0 : r.k = 0
  · simp [k0]
  · have h5 := h4.resolve_left k0
    by_cases k1 : r.k = 1
    · simp only [k1]; exact vx_adj hN hG h5.1
    · simp only [k0, k1, ite_false]
      exact ⟨vx_adj hN hG h5.1, vx_adj hN hG (h5.2.resolve_left k1)⟩

lemma charge_paid (hN : 0 < N) (hG : Good G nb) (q : ℕ) {r : Row} (hr : r.ok nb = true)
    (S : Set (Fin N)) : (r.charge hN q).Paid S ↔ r.paid S := by
  obtain ⟨h1, h2, h3, h4⟩ := Row.ok_iff.1 hr
  obtain ⟨a1, a2, -⟩ := hG _ _ h1
  obtain ⟨-, a3, -⟩ := hG _ _ h2
  unfold Row.charge Charge.Paid Row.paid
  simp only [vx_mem hN S a1, vx_mem hN S a2, vx_mem hN S a3]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  by_cases k0 : r.k = 0
  · simp [k0]
  · have h5 := h4.resolve_left k0
    obtain ⟨-, a4, -⟩ := hG _ _ h5.1
    by_cases k1 : r.k = 1
    · simp [k1, vx_mem hN S a4]
    · obtain ⟨-, a5, -⟩ := hG _ _ (h5.2.resolve_left k1)
      simp [k0, k1, vx_mem hN S a4, vx_mem hN S a5]

lemma charge_price (hN : 0 < N) {q : ℕ} (hq : 0 < q) (r : Row) :
    (r.charge hN q).c * (r.charge hN q).seen.area ≤ (r.price : ℝ) / (10000000 * q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hg := g_bounds.2
  have hk : kap ≤ 0.05153 := by have := c45_lt; rw [kap_eq]; linarith
  have key : ∀ (A : ℝ) (m : ℕ), A ≤ m / 10000000 →
      (r.c : ℝ) / q * A ≤ ((r.c * m : ℕ) : ℝ) / (10000000 * q) := by
    intro A m h
    calc (r.c : ℝ) / q * A ≤ r.c / q * (m / 10000000) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by push_cast; field_simp
  unfold Row.charge Row.price
  by_cases k0 : r.k = 0
  · simp only [k0, ite_true]; exact key g 1213300 (by norm_num; linarith)
  · by_cases k1 : r.k = 1
    · simp only [k1]; exact key kap 515300 (by norm_num; linarith)
    · have e0 : Nat.beq r.k 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact k0
      have e1 : Nat.beq r.k 1 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact k1
      simp only [k0, k1, ite_false, e0, e1, Bool.cond_false]
      exact key (g / 4) 303325 (by norm_num; linarith)

theorem sound (hN : 0 < N) (hG : Good G nb) (q : ℕ) (rows : List Row) (tree : List ℕ)
    (h1 : rows.all (Row.ok nb) = true) (h2 : (rows.map Row.price).sum < 10000000 * q)
    (h3 : run q (fun D X => bound D X rows) nb tree [(0, 0)] = true) : ¬∃ x : Fin N → E, IsPosition G x := by
  have hq : 0 < q := by omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ok : ∀ i : Fin rows.length, rows[i].ok nb = true := fun i =>
    List.all_eq_true.1 h1 _ (List.getElem_mem _)
  refine three_areas G (fun i : Fin rows.length => rows[i].charge hN q)
    (fun i => charge_fits hN hG q (ok i)) (fun D hD => ?_) ?_
  · have h := run_sound hG q (fun _ _ _ hF => bound_le hF rows) tree _ h3 0 0 List.mem_cons_self D hD
      ⟨fun i hi => by simp at hi, fun i hi => by simp at hi⟩
    simp only [charge_paid hN hG q (ok _)]
    have e : ∀ i : Fin rows.length, (if rows[i].paid D then (rows[i].charge hN q).c else 0) =
        (((if rows[i].paid D then rows[i].c else 0 : ℕ)) : ℝ) / q := by
      intro i; split_ifs <;> simp [Row.charge]
    rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_div, le_div_iff₀ hq', one_mul,
      ← Nat.cast_sum]
    have e2 := Fin.sum_univ_fun_getElem rows fun r => if r.paid D then r.c else 0
    rw [← e2] at h
    exact_mod_cast h
  · refine (Finset.sum_le_sum fun i _ => charge_price hN hq rows[i]).trans_lt ?_
    rw [← Finset.sum_div, div_lt_one (by positivity), ← Nat.cast_sum]
    have e2 := Fin.sum_univ_fun_getElem rows Row.price
    rw [← e2] at h2
    exact_mod_cast h2

end Sound

lemma good_of_okNb {s : String} {n len bits : ℕ} {nb : List ℕ} (h1 : ThreeSquares.g6Order s = n)
    (h2 : ThreeSquares.g6Len s = len) (h3 : ThreeSquares.g6Bits s = bits) (h4 : nb.length = n)
    (h5 : okNb n len bits nb = true) : Good (ThreeSquares.g6Graph s) nb := by
  intro i j hj
  have hi : i < n := by
    by_contra hi
    rw [jn, List.getD_eq_default _ _ (by omega)] at hj; simp at hj
  have k := List.all_eq_true.1 h5 i (List.mem_range.2 hi)
  rw [Bool.and_eq_true] at k
  have hjn : j < n := by
    by_contra hjn
    have : (nb.getD i 0) < 2 ^ j := (blt_lt k.1).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [jn, Nat.testBit_lt_two_pow this] at hj; cases hj
  have k2 := List.all_eq_true.1 k.2 j (List.mem_range.2 hjn)
  rw [hj] at k2
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at k2
  refine ⟨h1 ▸ hi, h1 ▸ hjn, fun e => ?_, ?_⟩
  · have : i = j := congrArg Fin.val e
    rw [this] at k2; simp at k2
  · rw [h2, h3]; exact k2.2

/-- **A valid certificate excludes the graph**, also with repeated lines. -/
theorem no_rays {s : String} (h : Certified s) : ThreeSquares.NoRays s := by
  obtain ⟨n, len, bits, q, rows, nb, tree, h⟩ := h
  simp only [check, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  have hG := good_of_okNb h1 h2 h3 h4 h5
  have hN : 0 < ThreeSquares.g6Order s := by
    by_contra h0
    have hr : rows = [] := by
      cases rows with
      | nil => rfl
      | cons r _ =>
        simp only [List.all_cons, Bool.and_eq_true] at h6
        obtain ⟨a, -⟩ := hG _ _ (Row.ok_iff.1 h6.1).1
        omega
    subst hr
    have h9 := run_sound hG q (fun _ _ _ hF => bound_le hF []) tree _ h8 0 0 List.mem_cons_self ∅ (fun v hv => hv.elim)
      ⟨fun i hi => by simp at hi, fun i hi => by simp at hi⟩
    have := blt_lt h7
    simp at h9 this
    omega
  rintro ⟨x, hx, ho⟩
  exact sound hN hG q rows tree h6 (blt_lt h7) h8 ⟨x, hx, ho⟩

end PatternRule
