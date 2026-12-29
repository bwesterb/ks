import PatternRule.Checker
import PatternRule.Pairs

/-!
# A checker for certificates with weights on pairs of angles

The certificates of `experiments/pattern-rule/certificates`: 19 to 38 terms, each a table of 16
whole numbers (over `q`) and a claimed bound `z` (over `2⁴⁰ q`) for its integral.
`covers_of_check`: condition (∗) holds.  `no_rays_of_areas`: if moreover the integrals keep the
bounds `z` (`Areas`), the graph has no position.  `Areas` is **not** proved here.
-/

open scoped InnerProductSpace Classical

namespace PatternRule

open TriangleRules StarBases

/-- A term in whole numbers.  `w₁`, `w₂`: 0 if there is no second neighbour, else its number + 1.
`tab`: the table, the entry at `(i, j, k, l)` has place `i + 2j + 4k + 8l`. -/
structure TRow where
  b₀ : ℕ
  b₁ : ℕ
  b₂ : ℕ
  a₁ : ℕ
  a₂ : ℕ
  v₁ : ℕ
  w₁ : ℕ
  v₂ : ℕ
  w₂ : ℕ
  tab : List ℕ
  z : ℕ

namespace TRow

def base (r : TRow) (i : ℕ) : ℕ := if i = 0 then r.b₀ else if i = 1 then r.b₁ else r.b₂

def get (r : TRow) (i j k l : Bool) : ℕ :=
  r.tab.getD (i.toNat + 2 * j.toNat + 4 * k.toNat + 8 * l.toNat) 0

/-- The least value of `f` that is possible at the ray `v`. -/
def opt (D X v : ℕ) (f : Bool → ℕ) : ℕ :=
  bif D.testBit v then f true else bif X.testBit v then f false else min (f true) (f false)

def optw (D X w : ℕ) (f : Bool → ℕ) : ℕ :=
  match w with
  | 0 => f false
  | v + 1 => opt D X v f

/-- Lower bound for the value of the term. -/
def low (D X : ℕ) (r : TRow) : ℕ :=
  bif X.testBit r.b₀ && (X.testBit r.b₁ && X.testBit r.b₂) then
    opt D X r.v₁ fun i => optw D X r.w₁ fun j => opt D X r.v₂ fun k => optw D X r.w₂ fun l =>
      r.get i j k l
  else 0

def bools : List Bool := [false, true]

def ok (nb : List ℕ) (r : TRow) : Bool :=
  jn nb r.b₀ r.b₁ && jn nb r.b₀ r.b₂ && jn nb r.b₁ r.b₂ &&
  Nat.blt r.a₁ 3 && Nat.blt r.a₂ 3 && jn nb (r.base r.a₁) r.v₁ && jn nb (r.base r.a₂) r.v₂ &&
  (match r.w₁ with
    | 0 => bools.all fun i => bools.all fun j => bools.all fun k => bools.all fun l =>
        Nat.beq (r.get i j k l) (r.get i false k l)
    | w + 1 => jn nb (r.base r.a₁) w && jn nb r.v₁ w) &&
  (match r.w₂ with
    | 0 => bools.all fun i => bools.all fun j => bools.all fun k => bools.all fun l =>
        Nat.beq (r.get i j k l) (r.get i j k false)
    | w + 1 => jn nb (r.base r.a₂) w && jn nb r.v₂ w)

end TRow

def lowSum (D X : ℕ) : List TRow → ℕ
  | [] => 0
  | r :: rs => r.low D X + lowSum D X rs

def checkT (s : String) (n len bits q : ℕ) (rows : List TRow) (nb tree : List ℕ) : Bool :=
  Nat.blt 0 n && Nat.beq (ThreeSquares.g6Order s) n && Nat.beq (ThreeSquares.g6Len s) len &&
  Nat.beq (ThreeSquares.g6Bits s) bits && Nat.beq nb.length n && okNb n len bits nb &&
  rows.all (TRow.ok nb) && Nat.blt (rows.map TRow.z).sum (2 ^ 40 * q) &&
  run q (fun D X => lowSum D X rows) nb tree [(0, 0)]

/-- **The part that is not proved**: the integral of every term keeps its bound `z`, for all pairs
of angles. -/
def Areas (q : ℕ) (rows : List TRow) : Prop :=
  ∀ r ∈ rows, ∀ s₁ ∈ Set.Icc 0 (Real.pi / 2),
    ∀ s₂ ∈ Set.Icc 0 (if r.a₁ = r.a₂ then Real.pi else Real.pi / 2),
      J (fun i j k l => (r.get i j k l : ℝ) / q) (Fin.ofNat 3 r.a₁) (Fin.ofNat 3 r.a₂) s₁ s₂ ≤
        (r.z : ℝ) / (2 ^ 40 * q)

section Sound
variable {N : ℕ} {G : SimpleGraph (Fin N)} {nb : List ℕ}

/-- The term of a row. -/
noncomputable def TRow.term (hN : 0 < N) (q : ℕ) (r : TRow) : Term (Fin N) where
  base i := vx hN (r.base i.val)
  a₁ := Fin.ofNat 3 r.a₁
  a₂ := Fin.ofNat 3 r.a₂
  v₁ := vx hN r.v₁
  w₁ := match r.w₁ with
    | 0 => none
    | w + 1 => some (vx hN w)
  v₂ := vx hN r.v₂
  w₂ := match r.w₂ with
    | 0 => none
    | w + 1 => some (vx hN w)
  ψ i j k l := (r.get i j k l : ℝ) / q

/-- The value of a row at `S`, in whole numbers. -/
noncomputable def TRow.val (S : Set (Fin N)) (r : TRow) : ℕ :=
  if ¬In S r.b₀ ∧ ¬In S r.b₁ ∧ ¬In S r.b₂ then
    r.get (decide (In S r.v₁)) (decide (r.w₁ ≠ 0 ∧ In S (r.w₁ - 1))) (decide (In S r.v₂))
      (decide (r.w₂ ≠ 0 ∧ In S (r.w₂ - 1)))
  else 0

lemma opt_le {S : Set (Fin N)} {D X : ℕ} (h : Fit S D X) (v : ℕ) (f : Bool → ℕ) :
    TRow.opt D X v f ≤ f (decide (In S v)) := by
  unfold TRow.opt
  cases hD : D.testBit v with
  | true => simp [h.1 v hD]
  | false =>
    cases hX : X.testBit v with
    | true => simp [h.2 v hX]
    | false =>
      simp only [Bool.cond_false]
      by_cases hv : In S v
      · simp [hv]
      · simp [hv]

lemma optw_le {S : Set (Fin N)} {D X : ℕ} (h : Fit S D X) (w : ℕ) (f : Bool → ℕ) :
    TRow.optw D X w f ≤ f (decide (w ≠ 0 ∧ In S (w - 1))) := by
  cases w with
  | zero => simp [TRow.optw]
  | succ v => simpa [TRow.optw] using opt_le h v f

lemma low_le {S : Set (Fin N)} {D X : ℕ} (h : Fit S D X) (r : TRow) : r.low D X ≤ r.val S := by
  unfold TRow.low
  cases hb : (X.testBit r.b₀ && (X.testBit r.b₁ && X.testBit r.b₂)) with
  | false => simp
  | true =>
    simp only [Bool.and_eq_true] at hb
    rw [Bool.cond_true, TRow.val, ite_eq_left ⟨h.2 _ hb.1, h.2 _ hb.2.1, h.2 _ hb.2.2⟩]
    exact (opt_le h _ _).trans ((optw_le h _ _).trans ((opt_le h _ _).trans (optw_le h _ _)))

lemma lowSum_le {S : Set (Fin N)} {D X : ℕ} (h : Fit S D X) (rows : List TRow) :
    lowSum D X rows ≤ (rows.map (TRow.val S)).sum := by
  induction rows with
  | nil => simp [lowSum]
  | cons r rs ih => rw [lowSum, List.map_cons, List.sum_cons]; exact Nat.add_le_add (low_le h r) ih

lemma all_bools {P : Bool → Bool} (h : TRow.bools.all P = true) : ∀ b, P b = true := by
  intro b; exact List.all_eq_true.1 h b (by cases b <;> simp [TRow.bools])

/-- What `ok` says. -/
lemma TRow.ok_iff {r : TRow} (h : r.ok nb = true) :
    (jn nb r.b₀ r.b₁ = true ∧ jn nb r.b₀ r.b₂ = true ∧ jn nb r.b₁ r.b₂ = true) ∧
    r.a₁ < 3 ∧ r.a₂ < 3 ∧ jn nb (r.base r.a₁) r.v₁ = true ∧ jn nb (r.base r.a₂) r.v₂ = true ∧
    (r.w₁ = 0 → ∀ i j k l, r.get i j k l = r.get i false k l) ∧
    (∀ w, r.w₁ = w + 1 → jn nb (r.base r.a₁) w = true ∧ jn nb r.v₁ w = true) ∧
    (r.w₂ = 0 → ∀ i j k l, r.get i j k l = r.get i j k false) ∧
    (∀ w, r.w₂ = w + 1 → jn nb (r.base r.a₂) w = true ∧ jn nb r.v₂ w = true) := by
  simp only [TRow.ok, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨⟨h1, h2, h3⟩, blt_lt h4, blt_lt h5, h6, h7, ?_, ?_, ?_, ?_⟩
  · intro e i j k l
    rw [e] at h8
    exact Nat.eq_of_beq_eq_true (all_bools (all_bools (all_bools (all_bools h8 i) j) k) l)
  · intro w e
    rw [e] at h8
    simpa using h8
  · intro e i j k l
    rw [e] at h9
    exact Nat.eq_of_beq_eq_true (all_bools (all_bools (all_bools (all_bools h9 i) j) k) l)
  · intro w e
    rw [e] at h9
    simpa using h9

lemma ofNat_val {a : ℕ} (h : a < 3) : (Fin.ofNat 3 a).val = a := Nat.mod_eq_of_lt h

lemma term_fits (hN : 0 < N) (hG : Good G nb) (q : ℕ) {r : TRow} (hr : r.ok nb = true) :
    (r.term hN q).Fits G := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7, h8, h9, h10, h11⟩ := TRow.ok_iff hr
  have A := fun {i j} => vx_adj (i := i) (j := j) hN hG
  constructor
  · intro i j hij
    unfold TRow.term TRow.base
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact A h1
      | exact A h2
      | exact A h3
      | exact (A h1).symm
      | exact (A h2).symm
      | exact (A h3).symm
  · simp only [TRow.term, ofNat_val h4]; exact A h6
  · intro w hw
    simp only [TRow.term, ofNat_val h4] at hw ⊢
    cases e : r.w₁ with
    | zero => rw [e] at hw; cases hw
    | succ v => rw [e] at hw; cases hw; exact ⟨A (h9 v e).1, A (h9 v e).2⟩
  · simp only [TRow.term, ofNat_val h5]; exact A h7
  · intro w hw
    simp only [TRow.term, ofNat_val h5] at hw ⊢
    cases e : r.w₂ with
    | zero => rw [e] at hw; cases hw
    | succ v => rw [e] at hw; cases hw; exact ⟨A (h11 v e).1, A (h11 v e).2⟩
  · intro hw i j k l
    simp only [TRow.term] at hw ⊢
    cases e : r.w₁ with
    | zero => rw [h8 e i j k l]
    | succ v => rw [e] at hw; cases hw
  · intro hw i j k l
    simp only [TRow.term] at hw ⊢
    cases e : r.w₂ with
    | zero => rw [h10 e i j k l]
    | succ v => rw [e] at hw; cases hw

lemma term_value (hN : 0 < N) (hG : Good G nb) (q : ℕ) {r : TRow} (hr : r.ok nb = true)
    (S : Set (Fin N)) : (r.term hN q).value S = (r.val S : ℝ) / q := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7, h8, h9, h10, h11⟩ := TRow.ok_iff hr
  have lt : ∀ {i j}, jn nb i j = true → i < N ∧ j < N := fun h => by
    obtain ⟨a, b, -⟩ := hG _ _ h; exact ⟨a, b⟩
  have M := fun {i} => vx_mem (i := i) hN S
  have e0 : (∀ i, (r.term hN q).base i ∉ S) ↔ ¬In S r.b₀ ∧ ¬In S r.b₁ ∧ ¬In S r.b₂ := by
    rw [← M (lt h1).1, ← M (lt h1).2, ← M (lt h2).2, Fin.forall_fin_succ, Fin.forall_fin_two]
    rfl
  have e1 : (∃ w, (r.term hN q).w₁ = some w ∧ w ∈ S) ↔ (r.w₁ ≠ 0 ∧ In S (r.w₁ - 1)) := by
    simp only [TRow.term]
    cases e : r.w₁ with
    | zero => simp
    | succ v => simp [M (lt (h9 v e).1).2]
  have e2 : (∃ w, (r.term hN q).w₂ = some w ∧ w ∈ S) ↔ (r.w₂ ≠ 0 ∧ In S (r.w₂ - 1)) := by
    simp only [TRow.term]
    cases e : r.w₂ with
    | zero => simp
    | succ v => simp [M (lt (h11 v e).1).2]
  have e3 : (r.term hN q).v₁ ∈ S ↔ In S r.v₁ := M (lt h6).2
  have e4 : (r.term hN q).v₂ ∈ S ↔ In S r.v₂ := M (lt h7).2
  unfold Term.value TRow.val
  simp only [e0, e1, e2, e3, e4]
  split_ifs
  · rfl
  · simp

end Sound

/-- What a valid certificate gives: a family of terms that fits the graph and satisfies (∗). -/
theorem covers_of_check {s : String} {n len bits q : ℕ} {rows : List TRow} {nb tree : List ℕ}
    (h : checkT s n len bits q rows nb tree = true) :
    ∃ hN : 0 < ThreeSquares.g6Order s,
      (∀ i : Fin rows.length, (rows[i].term hN q).Fits (ThreeSquares.g6Graph s)) ∧
      Covers (ThreeSquares.g6Graph s) (fun i : Fin rows.length => rows[i].term hN q) := by
  simp only [checkT, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  have hG := good_of_okNb h1 h2 h3 h4 h5
  have hN : 0 < ThreeSquares.g6Order s := h1 ▸ blt_lt h0
  have hq : 0 < q := by have := blt_lt h7; omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ok : ∀ i : Fin rows.length, rows[i].ok nb = true := fun i =>
    List.all_eq_true.1 h6 _ (List.getElem_mem _)
  refine ⟨hN, fun i => term_fits hN hG q (ok i), fun D hD => ?_⟩
  have h := run_sound hG q (fun _ _ _ hF => lowSum_le hF rows) tree _ h8 0 0 List.mem_cons_self D hD
    ⟨fun i hi => by simp at hi, fun i hi => by simp at hi⟩
  rw [Finset.sum_congr rfl fun i _ => term_value hN hG q (ok i) D, ← Finset.sum_div,
    le_div_iff₀ hq', one_mul, ← Nat.cast_sum]
  have e2 := Fin.sum_univ_fun_getElem rows (TRow.val D)
  rw [← e2] at h
  exact_mod_cast h

/-- **Conditional exclusion**: a valid certificate and its area bounds exclude the graph. -/
theorem no_rays_of_areas {s : String} {n len bits q : ℕ} {rows : List TRow} {nb tree : List ℕ}
    (h : checkT s n len bits q rows nb tree = true) (ha : Areas q rows) :
    ThreeSquares.NoRays s := by
  obtain ⟨hN, hf, hc⟩ := covers_of_check h
  simp only [checkT, Bool.and_eq_true] at h
  have h7 := blt_lt h.1.2
  have hq : 0 < q := by omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ok : ∀ i : Fin rows.length, rows[i].ok nb = true := fun i =>
    List.all_eq_true.1 h.1.1.2 _ (List.getElem_mem _)
  rintro ⟨x, hx, ho⟩
  refine certificate (ThreeSquares.g6Graph s) (fun i : Fin rows.length => rows[i].term hN q)
    (fun i => (rows[i].z : ℝ) / (2 ^ 40 * q)) hf hc ?_ (fun i s₁ h1 s₂ h2 => ?_) ⟨x, hx, ho⟩
  · rw [← Finset.sum_div, div_lt_one (by positivity), ← Nat.cast_sum]
    have e2 := Fin.sum_univ_fun_getElem rows TRow.z
    rw [← e2] at h7
    exact_mod_cast h7
  · refine ha rows[i] (List.getElem_mem _) s₁ h1 s₂ ?_
    obtain ⟨-, h4, h5, -⟩ := TRow.ok_iff (ok i)
    have e : ((rows[i].term hN q).a₁ = (rows[i].term hN q).a₂) ↔ rows[i].a₁ = rows[i].a₂ := by
      rw [Fin.ext_iff]; simp only [TRow.term, ofNat_val h4, ofNat_val h5]
    simpa only [e] using h2

end PatternRule
