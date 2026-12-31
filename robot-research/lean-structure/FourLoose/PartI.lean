import FourLoose.CaseII
import FourLoose.Need

/-!
# Part I: no loose base is over-determined

The table `TT` holds the possible rows of one base: for each selection `s` the set of slots that it forbids (bits `3 s, 3 s + 1, 3 s + 2` of `H`), and the same
as flags (`M`).  A tree `PT` proves that four rows of the table cannot leave all selections without a choice: at a leaf there are costs for each selection,
each of the four bases and each set of slots, such that a smallest forbidden set costs at least `w s`, a row costs at most `t i`, and `∑ t < ∑ w`.
-/

open scoped InnerProductSpace
open TriangleRules

namespace FourLoose

open Classical

/-- `cond`, written with the recursor: the kernel is faster with it. -/
local macro "cnd(" a:term ", " b:term ", " c:term ")" : term => `(Bool.rec (motive := fun _ => Bool) $c $b $a)

lemma cnd_and {a b : Bool} : cnd(a, b, false) = (a && b) := by cases a <;> rfl

/-- Rows, ordered by number. -/
inductive TT
  | nil
  | nd (l : TT) (i H M : ℕ) (r : TT)

/-- Keys with the number of a row above. -/
inductive LT
  | nil
  | nd (l : LT) (key i : ℕ) (r : LT)

def TT.all (p : ℕ → ℕ → Bool) : TT → Bool
  | .nil => true
  | .nd l _ H M r => p H M && l.all p && r.all p

/-- `TT.all`, by the recursor: faster. -/
noncomputable def TT.alr (p : ℕ → ℕ → Bool) (T : TT) : Bool := TT.rec true (fun _ _ H M _ a b => cnd(p H M, cnd(a, b, false), false)) T

lemma TT.alr_eq (p : ℕ → ℕ → Bool) : ∀ T : TT, T.alr p = T.all p
  | .nil => rfl
  | .nd l i H M r => by
    change cnd(p H M, cnd(l.alr p, r.alr p, false), false) = (p H M && l.all p && r.all p)
    rw [alr_eq p l, alr_eq p r, cnd_and, cnd_and, Bool.and_assoc]

def TT.Mem (H M : ℕ) : TT → Prop
  | .nil => False
  | .nd l _ H' M' r => (H = H' ∧ M = M') ∨ l.Mem H M ∨ r.Mem H M

/-- The row `n` is above `h`. -/
def TT.dom (n h : ℕ) : TT → Bool
  | .nil => false
  | .nd l i H _ r => if Nat.beq n i then Nat.beq (Nat.land h H) h else if Nat.blt n i then l.dom n h else r.dom n h

def LT.all (p : ℕ → ℕ → Bool) : LT → Bool
  | .nil => true
  | .nd l k i r => p k i && l.all p && r.all p

def LT.has (n : ℕ) : LT → Bool
  | .nil => false
  | .nd l k _ r => if Nat.beq n k then true else if Nat.blt n k then l.has n else r.has n

lemma TT.all_mem {p : ℕ → ℕ → Bool} {H M : ℕ} : ∀ {T : TT}, T.all p = true → T.Mem H M → p H M = true
  | .nil, _, h => h.elim
  | .nd l _ H' M' r, h, m => by
    simp only [TT.all, Bool.and_eq_true] at h
    rcases m with ⟨rfl, rfl⟩ | m | m
    exacts [h.1.1, all_mem h.1.2 m, all_mem h.2 m]

lemma TT.dom_mem {n h : ℕ} : ∀ {T : TT}, T.dom n h = true → ∃ H M, T.Mem H M ∧ Nat.land h H = h
  | .nil, h => by simp [TT.dom] at h
  | .nd l i H M r, h => by
    unfold TT.dom at h
    split_ifs at h
    · exact ⟨H, M, Or.inl ⟨rfl, rfl⟩, beqT.1 h⟩
    · obtain ⟨H, M, m, e⟩ := dom_mem h; exact ⟨H, M, Or.inr (Or.inl m), e⟩
    · obtain ⟨H, M, m, e⟩ := dom_mem h; exact ⟨H, M, Or.inr (Or.inr m), e⟩

lemma LT.has_all {p : ℕ → ℕ → Bool} {n : ℕ} : ∀ {T : LT}, T.all p = true → T.has n = true → ∃ i, p n i = true
  | .nil, _, h => by simp [LT.has] at h
  | .nd l k i r, h, m => by
    simp only [LT.all, Bool.and_eq_true] at h
    unfold LT.has at m
    split_ifs at m with e
    · exact ⟨i, beqT.1 e ▸ h.1.1⟩
    · exact has_all h.1.2 m
    · exact has_all h.2 m

/-! ### The tree -/

/-- A proof that four rows do not suffice. -/
inductive PT
  | leaf (n : ℕ)
  | node (s : ℕ) (kids : PT)
  | kid (c rest : PT)
  | fin

/-- The part of the mask `m` in the base `i`. -/
def pt (m i : ℕ) : ℕ := Nat.shiftRight m (3 * i) % 8

/-- The cost of the set `S` of slots for the selection `s`. -/
def cs (C s S : ℕ) : ℕ := cond (Nat.beq S 0) 0 (Nat.mod (Nat.shiftRight C (Nat.mul 20 (Nat.add (Nat.mul 7 s) (Nat.pred S)))) 1048576)

lemma cs_eq (C s S : ℕ) : cs C s S = if S = 0 then 0 else dig 20 C (7 * s + (S - 1)) := by
  unfold cs dig
  by_cases h : S = 0
  · subst h; rfl
  · rw [beqF.2 h, if_neg h, ← Nat.shiftRight_eq_div_pow]; rfl

/-- Costs grow with the set. -/
def monoB (C s : ℕ) : Bool := [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)].all fun q => Nat.ble (cs C s q.1) (cs C s q.2)

/-- The costs of the selections at a leaf. -/
def leafB (Ms : List ℕ) (C₀ C₁ C₂ C₃ : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | s, w :: ws => monoB C₀ s && monoB C₁ s && monoB C₂ s && monoB C₃ s &&
    Ms.all (fun m => Nat.ble w (cs C₀ s (pt m 0) + cs C₁ s (pt m 1) + cs C₂ s (pt m 2) + cs C₃ s (pt m 3))) && leafB Ms C₀ C₁ C₂ C₃ (s + 1) ws

/-- A row above `r` costs at most `t`. -/
noncomputable def rowT (r C t H M : ℕ) : Bool := cnd(Nat.beq (Nat.land H r) r, Nat.ble (Nat.mod (Nat.land C M) (nat_lit 1048575)) t, true)

/-- `digs`, by the recursor. -/
noncomputable def digR (A K : ℕ) : ℕ := Nat.rec 0 (fun s r => Nat.add r (Nat.mod (Nat.shiftRight A (Nat.mul 20 s)) 1048576)) K

lemma digR_eq (A : ℕ) : ∀ K, digR A K = digs A K
  | 0 => rfl
  | K + 1 => by
    change digR A K + (A >>> (20 * K)) % 1048576 = digs A K + dig 20 A K
    rw [digR_eq A K, dig, Nat.shiftRight_eq_div_pow]; norm_num

noncomputable def bnd (C K : ℕ) : Bool := Nat.blt C (Nat.pow 2 (Nat.mul 20 (Nat.mul 7 K))) && Nat.blt (digR C (Nat.mul 7 K)) 1048575

lemma bnd_ev {C K : ℕ} (h : bnd C K = true) : C < 2 ^ (20 * (7 * K)) ∧ digs C (7 * K) < 1048575 := by
  simp only [bnd, Bool.and_eq_true, Nat.blt_eq, digR_eq] at h; exact h

/-- The set `m` for the selection `s` is added to the demands. -/
def up (r m i s : ℕ) : ℕ := Nat.lor r (Nat.shiftLeft (pt m i) (3 * s))

lemma cons' {α : Type*} {p : α → Prop} {a : α} {l : List α} (h : p a) (t : ∀ x ∈ l, p x) : ∀ x ∈ a :: l, p x := List.forall_mem_cons.2 ⟨h, t⟩

lemma app' {α : Type*} {p : α → Prop} {l l' : List α} (h : ∀ x ∈ l, p x) (t : ∀ x ∈ l', p x) : ∀ x ∈ l ++ l', p x := List.forall_mem_append.2 ⟨h, t⟩

lemma nil' {α : Type*} {p : α → Prop} : ∀ x ∈ ([] : List α), p x := fun _ h => absurd h List.not_mem_nil

/-- The check of a leaf: weights `C`, `w`, bounds `t`, for rows above `R`. -/
noncomputable def leafOK (T : TT) (K : ℕ) (Ms : List ℕ) (C₀ C₁ C₂ C₃ : ℕ) (w : List ℕ) (t₀ t₁ t₂ t₃ R₀ R₁ R₂ R₃ : ℕ) : Bool :=
  Nat.beq w.length K && leafB Ms C₀ C₁ C₂ C₃ 0 w && bnd C₀ K && bnd C₁ K && bnd C₂ K && bnd C₃ K && Nat.blt (t₀ + t₁ + t₂ + t₃) w.sum &&
    T.alr fun H M => cnd(rowT R₀ C₀ t₀ H M, cnd(rowT R₁ C₁ t₁ H M, cnd(rowT R₂ C₂ t₂ H M, rowT R₃ C₃ t₃ H M, false), false), false)

/-- No row is above `R`. -/
noncomputable def noOK (T : TT) (R : ℕ) : Bool := T.alr fun H _ => cnd(Nat.beq (Nat.land H R) R, false, true)

/-- The leaf `n` of the list has these four sets. -/
def nthOK : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, _, _ => false
  | R :: _, 0, r₀, r₁, r₂, r₃ => Nat.beq R.1 r₀ && Nat.beq R.2.1 r₁ && Nat.beq R.2.2.1 r₂ && Nat.beq R.2.2.2 r₃
  | _ :: l, n + 1, r₀, r₁, r₂, r₃ => nthOK l n r₀ r₁ r₂ r₃

lemma nthOK_mem {r₀ r₁ r₂ r₃ : ℕ} : ∀ {l : List (ℕ × ℕ × ℕ × ℕ)} {n : ℕ}, nthOK l n r₀ r₁ r₂ r₃ = true → (r₀, r₁, r₂, r₃) ∈ l
  | [], _, h => by simp [nthOK] at h
  | (a, b, c, d) :: l, 0, h => by
    simp only [nthOK, Bool.and_eq_true, beqT] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
    exact List.mem_cons_self
  | _ :: l, n + 1, h => List.mem_cons_of_mem _ (nthOK_mem (l := l) (n := n) h)

/-- **The check of the tree.**  `r₀ … r₃`: the slots known to be forbidden; `some (l, s)`: one of the sets of `l` is forbidden for the selection `s`;
`lv`: the leaves, which have their own theorems. -/
def chk (K : ℕ) (Ms : List ℕ) (lv : List (ℕ × ℕ × ℕ × ℕ)) : PT → ℕ → ℕ → ℕ → ℕ → Option (List ℕ × ℕ) → Bool
  | .leaf n, r₀, r₁, r₂, r₃, none => nthOK lv n r₀ r₁ r₂ r₃
  | .node s kids, r₀, r₁, r₂, r₃, none => Nat.blt s K && chk K Ms lv kids r₀ r₁ r₂ r₃ (some (Ms, s))
  | .kid c rest, r₀, r₁, r₂, r₃, some (m :: l, s) => chk K Ms lv c (up r₀ m 0 s) (up r₁ m 1 s) (up r₂ m 2 s) (up r₃ m 3 s) none && chk K Ms lv rest r₀ r₁ r₂ r₃ (some (l, s))
  | .fin, _, _, _, _, some ([], _) => true
  | _, _, _, _, _, _ => false

/-- The flags for the sets of `H`. -/
noncomputable def mkM (K H : ℕ) : ℕ := Nat.rec 0 (fun s r => Nat.lor r (Nat.mul (Nat.min (Nat.mod (Nat.shiftRight H (Nat.mul 3 s)) 8) 1)
  (Nat.shiftLeft 1048575 (Nat.mul 20 (Nat.add (Nat.mul 7 s) (Nat.pred (Nat.mod (Nat.shiftRight H (Nat.mul 3 s)) 8))))))) K

/-- The flags of a row are right. -/
noncomputable def tabB (K H M : ℕ) : Bool := Nat.blt M (Nat.pow 2 (Nat.mul 20 (Nat.mul 7 K))) && Nat.beq M (mkM K H)

lemma flag_one (j : ℕ) : Flags 20 (1048575 <<< (20 * j)) ∧ (1048575 <<< (20 * j)).testBit (20 * j) = true := by
  have b : ∀ i, Nat.testBit 1048575 i = decide (i < 20) := fun i => by
    rw [show (1048575 : ℕ) = 2 ^ 20 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
  constructor
  · intro s i hi
    rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, b, b, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  · rw [Nat.testBit_shiftLeft, b]; simp

lemma mkM_ev (H : ℕ) : ∀ K, Flags 20 (mkM K H) ∧ ∀ s < K, H >>> (3 * s) % 8 = 0 ∨ Nat.testBit (mkM K H) (20 * (7 * s + (H >>> (3 * s) % 8 - 1))) = true
  | 0 => ⟨flags_zero 20, fun s hs => by omega⟩
  | K + 1 => by
    obtain ⟨h1, h2⟩ := mkM_ev H K
    have e : mkM (K + 1) H = mkM K H ||| (min (H >>> (3 * K) % 8) 1 * 1048575 <<< (20 * (7 * K + (H >>> (3 * K) % 8 - 1)))) := rfl
    obtain ⟨f1, f2⟩ := flag_one (7 * K + (H >>> (3 * K) % 8 - 1))
    have e' : ∀ S, S = 0 ∨ min S 1 = 1 := fun S => by omega
    rw [e]
    constructor
    · refine h1.or ?_
      rcases e' (H >>> (3 * K) % 8) with z | z
      · rw [z]; simpa using flags_zero 20
      · rw [z, one_mul]; exact f1
    · intro s hs
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h | rfl
      · exact (h2 s h).imp id fun h => by rw [Nat.testBit_or, h, Bool.true_or]
      · refine (e' (H >>> (3 * s) % 8)).imp id fun z => ?_
        rw [z, one_mul, Nat.testBit_or, f2, Bool.or_true]

lemma tabB_ev {K H M : ℕ} (h : tabB K H M = true) : M < 2 ^ (20 * (7 * K)) ∧ Flags 20 M ∧
    ∀ s < K, H >>> (3 * s) % 8 = 0 ∨ Nat.testBit M (20 * (7 * s + (H >>> (3 * s) % 8 - 1))) = true := by
  simp only [tabB, Bool.and_eq_true, Nat.blt_eq, beqT] at h
  obtain ⟨h1, h2⟩ := h
  have k := mkM_ev H K
  rw [← h2] at k
  exact ⟨h1, k⟩

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma shl_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl

lemma monoB_ev {C s : ℕ} (h : monoB C s = true) {S S' : ℕ} (hS : S < 8) (hS' : S' < 8) (e : S &&& S' = S) : cs C s S ≤ cs C s S' := by
  simp only [monoB, List.all_eq_true, List.forall_mem_cons, Nat.ble_eq, List.not_mem_nil, false_implies, implies_true, and_true] at h
  generalize cs C s = f at *
  interval_cases S <;> interval_cases S' <;> first | (exact absurd e (by decide)) | omega

lemma leafB_ev {Ms : List ℕ} {C₀ C₁ C₂ C₃ : ℕ} : ∀ {w : List ℕ} {s}, leafB Ms C₀ C₁ C₂ C₃ s w = true → ∀ i < w.length,
    (monoB C₀ (s + i) = true ∧ monoB C₁ (s + i) = true ∧ monoB C₂ (s + i) = true ∧ monoB C₃ (s + i) = true) ∧
      ∀ m ∈ Ms, w.getD i 0 ≤ cs C₀ (s + i) (pt m 0) + cs C₁ (s + i) (pt m 1) + cs C₂ (s + i) (pt m 2) + cs C₃ (s + i) (pt m 3)
  | [], _, _, i, hi => by simp at hi
  | w :: ws, s, h, i, hi => by
    simp only [leafB, Bool.and_eq_true] at h
    cases i with
    | zero =>
      refine ⟨⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2⟩, fun m hm => ?_⟩
      simpa using List.all_eq_true.1 h.1.2 m hm
    | succ i => rw [show s + (i + 1) = s + 1 + i by omega]; simpa using leafB_ev h.2 i (by simpa using hi)

lemma sum_seven (f : ℕ → ℕ) : ∀ K, ∑ d ∈ Finset.range (7 * K), f d = ∑ s ∈ Finset.range K, ∑ S ∈ Finset.range 7, f (7 * s + S)
  | 0 => by simp
  | K + 1 => by rw [show 7 * (K + 1) = 7 * K + 7 by ring, Finset.sum_range_add, sum_seven f K, Finset.sum_range_succ (fun s => ∑ S ∈ Finset.range 7, f (7 * s + S))]

/-- The cost of a row, as computed, is at least the sum over the selections. -/
lemma row_sum {C M H K : ℕ} (hC : bnd C K = true) (hT : tabB K H M = true) :
    ∑ s ∈ Finset.range K, cs C s (H >>> (3 * s) % 8) ≤ Nat.land C M % 1048575 := by
  have hC := bnd_ev hC
  obtain ⟨-, hf, hT⟩ := tabB_ev hT
  rw [land_eq, Nat.and_comm, part hf hC.1 hC.2, sum_seven]
  refine Finset.sum_le_sum fun s hs => ?_
  have b := hT s (Finset.mem_range.1 hs)
  have l8 : H >>> (3 * s) % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize H >>> (3 * s) % 8 = S at *
  rcases b with rfl | b
  · simp [cs_eq]
  · by_cases h0 : S = 0
    · subst h0; simp [cs_eq]
    · have e : cs C s S = if on 20 M (7 * s + (S - 1)) then dig 20 C (7 * s + (S - 1)) else 0 := by
        have b' : on 20 M (7 * s + (S - 1)) = true := b
        rw [b']; simp only [cs_eq, h0, if_false, if_true]
      rw [e]
      exact Finset.single_le_sum (f := fun S => if on 20 M (7 * s + S) then dig 20 C (7 * s + S) else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega : S - 1 < 7))

/-- The set `m` is forbidden for the selection `s` in the rows `H`. -/
def Sub (H : ℕ → ℕ) (m s : ℕ) : Prop := ∀ i < 4, pt m i &&& (H i >>> (3 * s) % 8) = pt m i

lemma up_sub {H : ℕ → ℕ} {r m s i : ℕ} (hi : i < 4) (h : r &&& H i = r) (hm : Sub H m s) : up r m i s &&& H i = up r m i s := by
  have k := hm i hi
  apply Nat.eq_of_testBit_eq
  intro p
  have h1 := congrArg (fun n => Nat.testBit n p) h
  have h2 := congrArg (fun n => Nat.testBit n (p - 3 * s)) k
  change ((r ||| pt m i <<< (3 * s)) &&& H i).testBit p = (r ||| pt m i <<< (3 * s)).testBit p
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight] at h1 h2 ⊢
  rw [show (8 : ℕ) = 2 ^ 3 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at h2
  by_cases c : p ≥ 3 * s
  · rw [show 3 * s + (p - 3 * s) = p by omega] at h2
    cases e1 : r.testBit p <;> cases e2 : (H i).testBit p <;> cases e3 : (pt m i).testBit (p - 3 * s) <;> simp_all
  · simp only [c, decide_false, Bool.false_and, Bool.or_false]; exact h1

/-- Four rows above `R` cannot block all selections. -/
def Ref (T : TT) (K : ℕ) (Ms : List ℕ) (R : ℕ × ℕ × ℕ × ℕ) : Prop :=
  T.all (tabB K) = true → ∀ H M : ℕ → ℕ, (∀ i < 4, T.Mem (H i) (M i)) → (∀ s < K, ∃ m ∈ Ms, Sub H m s) →
    R.1 &&& H 0 = R.1 → R.2.1 &&& H 1 = R.2.1 → R.2.2.1 &&& H 2 = R.2.2.1 → R.2.2.2 &&& H 3 = R.2.2.2 → False

/-- **The check of a leaf is right.** -/
theorem leaf_ref {T : TT} {K : ℕ} {Ms : List ℕ} {C₀ C₁ C₂ C₃ : ℕ} {w : List ℕ} {t₀ t₁ t₂ t₃ R₀ R₁ R₂ R₃ : ℕ}
    (h : leafOK T K Ms C₀ C₁ C₂ C₃ w t₀ t₁ t₂ t₃ R₀ R₁ R₂ R₃ = true) : Ref T K Ms (R₀, R₁, R₂, R₃) := by
  intro tab H M hm fail h0 h1 h2 h3
  have m0 := hm 0 (by norm_num); have m1 := hm 1 (by norm_num); have m2 := hm 2 (by norm_num); have m3 := hm 3 (by norm_num)
  simp only [leafOK, Bool.and_eq_true, beqT, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨lw, lf⟩, b0⟩, b1⟩, b2⟩, b3⟩, lt⟩, rows⟩ := h
  rw [TT.alr_eq] at rows
  have row : ∀ {i r C t}, T.Mem (H i) (M i) → r &&& H i = r → bnd C K = true → rowT r C t (H i) (M i) = true → ∑ s ∈ Finset.range K, cs C s (H i >>> (3 * s) % 8) ≤ t :=
    fun {i r C t} mm hr hb h => by
      refine (row_sum hb (TT.all_mem tab mm)).trans ?_
      have e : Nat.beq (Nat.land (H i) r) r = true := beqT.2 (by rw [land_eq, Nat.and_comm]; exact hr)
      rw [rowT, e] at h
      exact Nat.le_of_ble_eq_true h
  have k0 := TT.all_mem rows m0; have k1 := TT.all_mem rows m1; have k2 := TT.all_mem rows m2; have k3 := TT.all_mem rows m3
  have cc : ∀ {a b : Bool}, cnd(a, b, false) = true → a = true ∧ b = true := fun {a b} h => by rw [cnd_and, Bool.and_eq_true] at h; exact h
  have k0 := cc k0; have k1 := cc (cc k1).2; have k2 := cc (cc (cc k2).2).2; have k3 := (cc (cc (cc k3).2).2).2
  have s0 := row m0 h0 b0 k0.1; have s1 := row m1 h1 b1 k1.1; have s2 := row m2 h2 b2 k2.1; have s3 := row m3 h3 b3 k3
  have tot : ∑ s ∈ Finset.range K, w.getD s 0 ≤ ∑ s ∈ Finset.range K, (cs C₀ s (H 0 >>> (3 * s) % 8) + cs C₁ s (H 1 >>> (3 * s) % 8) + cs C₂ s (H 2 >>> (3 * s) % 8) +
      cs C₃ s (H 3 >>> (3 * s) % 8)) := by
    refine Finset.sum_le_sum fun s hs => ?_
    have hs := Finset.mem_range.1 hs
    obtain ⟨m, hm', sb⟩ := fail s hs
    obtain ⟨⟨q0, q1, q2, q3⟩, c⟩ := leafB_ev lf s (by omega)
    rw [zero_add] at q0 q1 q2 q3 c
    have p8 : ∀ i, pt m i < 8 := fun i => Nat.mod_lt _ (by norm_num)
    have n8 : ∀ i, H i >>> (3 * s) % 8 < 8 := fun i => Nat.mod_lt _ (by norm_num)
    exact (c m hm').trans (add_le_add (add_le_add (add_le_add (monoB_ev q0 (p8 0) (n8 0) (sb 0 (by norm_num))) (monoB_ev q1 (p8 1) (n8 1) (sb 1 (by norm_num))))
      (monoB_ev q2 (p8 2) (n8 2) (sb 2 (by norm_num)))) (monoB_ev q3 (p8 3) (n8 3) (sb 3 (by norm_num))))
  have ws : ∑ s ∈ Finset.range K, w.getD s 0 = w.sum := by
    rw [← lw]; clear * -
    induction w with
    | nil => rfl
    | cons a w ih => rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm]; simpa using ih
  rw [ws, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at tot
  omega

lemma no_mem {T : TT} {R H M : ℕ} (h : noOK T R = true) (m : T.Mem H M) (e : R &&& H = R) : False := by
  rw [noOK, TT.alr_eq] at h
  have k := TT.all_mem h m
  have c : Nat.beq (Nat.land H R) R = true := by rw [beqT, land_eq, Nat.and_comm, e]
  rw [c] at k; simp at k

variable {T : TT} {K : ℕ} {Ms : List ℕ} {R₀ R₁ R₂ R₃ : ℕ}

theorem no0 (h : noOK T R₀ = true) : Ref T K Ms (R₀, R₁, R₂, R₃) := fun _ _ _ hm _ h0 _ _ _ => no_mem h (hm 0 (by norm_num)) h0
theorem no1 (h : noOK T R₁ = true) : Ref T K Ms (R₀, R₁, R₂, R₃) := fun _ _ _ hm _ _ h0 _ _ => no_mem h (hm 1 (by norm_num)) h0
theorem no2 (h : noOK T R₂ = true) : Ref T K Ms (R₀, R₁, R₂, R₃) := fun _ _ _ hm _ _ _ h0 _ => no_mem h (hm 2 (by norm_num)) h0
theorem no3 (h : noOK T R₃ = true) : Ref T K Ms (R₀, R₁, R₂, R₃) := fun _ _ _ hm _ _ _ _ h0 => no_mem h (hm 3 (by norm_num)) h0

/-- **The check of the tree is right.** -/
theorem chk_sound {lv : List (ℕ × ℕ × ℕ × ℕ)} {H M : ℕ → ℕ} (tab : T.all (tabB K) = true) (hl : ∀ R ∈ lv, Ref T K Ms R) (hm : ∀ i < 4, T.Mem (H i) (M i))
    (fail : ∀ s < K, ∃ m ∈ Ms, Sub H m s) : ∀ (t : PT) (r₀ r₁ r₂ r₃ : ℕ) (o : Option (List ℕ × ℕ)), r₀ &&& H 0 = r₀ → r₁ &&& H 1 = r₁ → r₂ &&& H 2 = r₂ → r₃ &&& H 3 = r₃ →
    (∀ l s, o = some (l, s) → ∃ m ∈ l, Sub H m s) → chk K Ms lv t r₀ r₁ r₂ r₃ o = true → False := by
  intro t
  induction t with
  | leaf n =>
    intro r₀ r₁ r₂ r₃ o h0 h1 h2 h3 _ h
    cases o with
    | some o => simp [chk] at h
    | none => exact hl _ (nthOK_mem (by simpa only [chk] using h)) tab H M hm fail h0 h1 h2 h3
  | node s kids ih =>
    intro r₀ r₁ r₂ r₃ o h0 h1 h2 h3 _ h
    cases o with
    | some o => simp [chk] at h
    | none =>
      simp only [chk, Bool.and_eq_true, Nat.blt_eq] at h
      exact ih _ _ _ _ _ h0 h1 h2 h3 (fun l s' e => by cases e; exact fail s h.1) h.2
  | kid c rest ihc ihr =>
    intro r₀ r₁ r₂ r₃ o h0 h1 h2 h3 ho h
    match o with
    | none => simp [chk] at h
    | some ([], s) => simp [chk] at h
    | some (m :: l, s) =>
      simp only [chk, Bool.and_eq_true] at h
      obtain ⟨m', hm', sb⟩ := ho _ _ rfl
      rcases List.mem_cons.1 hm' with rfl | hm'
      · exact ihc _ _ _ _ none (up_sub (by norm_num) h0 sb) (up_sub (by norm_num) h1 sb) (up_sub (by norm_num) h2 sb) (up_sub (by norm_num) h3 sb) (fun _ _ e => by cases e) h.1
      · exact ihr _ _ _ _ _ h0 h1 h2 h3 (fun l' s' e => by cases e; exact ⟨m', hm', sb⟩) h.2
  | fin =>
    intro r₀ r₁ r₂ r₃ o _ _ _ _ ho h
    match o with
    | none => simp [chk] at h
    | some ([], s) => obtain ⟨m, hm, -⟩ := ho _ _ rfl; simp at hm
    | some (_ :: _, _) => simp [chk] at h

/-! ### The rows -/

/-- One key for three slots. -/
def key (k₀ k₁ k₂ : ℕ) : ℕ := Nat.lor k₀ (Nat.lor (Nat.shiftLeft k₁ 1) (Nat.shiftLeft k₂ 2))

/-- The row is in the table, for all orders of the slots. -/
def accT (l : LT) (a b c : ℕ) : Bool := l.has (key a b c) && l.has (key a c b) && l.has (key b a c) && l.has (key b c a) && l.has (key c a b) && l.has (key c b a)

/-- The common checks of the two halves of part I. -/
noncomputable def rowsB (S : ℕ → ℕ → Bool) (ref : ℕ → List ℕ → List ℕ → List ℕ → Bool) (R : List RD) (hits : List ℕ) (sel : List (List ℕ)) (T : TT) (l : LT) : Bool :=
  rdB 17 S R && ((List.range 17).all fun i => R.any fun r => Nat.beq r.idx i) && (R.all fun r => Nat.beq (hits.getD r.idx 0) r.hit) && accT l 0 0 0 &&
  T.alr (tabB sel.length) && l.all (fun k i => T.dom i k) && ((List.range sel.length).all fun s => (sel.getD s []).all fun i => Nat.testBit (hits.getD i 0) (3 * s)) &&
  go ref (accT l) R [] [] [] 0 0 0 0 0 0

/-- The trees of the 16 patterns, for one half of part I. -/
def AllTrees (T : TT) (K : ℕ) : Prop := ∀ k < 16, ∃ lv t, (∀ R ∈ lv, Ref T K (block k) R) ∧ chk K (block k) lv t 0 0 0 0 none = true

/-- **Part I**: four bases whose impossible rows are found by `ref`, and right trees for the 16 patterns: there is a selection. -/
theorem partI {X : ℕ → E} {y : Fin 4 → Fin 3 → E} {u : ℝ} {L : E ≃ₗ[ℝ] V3} (cfg : Config X y u L) {S : ℕ → ℕ → Bool} {ref : ℕ → List ℕ → List ℕ → List ℕ → Bool}
    {R : List RD} {hits : List ℕ} {sel : List (List ℕ)} {T : TT} {l : LT} (h : rowsB S ref R hits sel T l = true)
    (hS : ∀ i < 17, ∀ k < 17, S i k = true → ⟪X i, X k⟫_ℝ = 0)
    (hr : ∀ a, ∀ p q r : Fin 3, p ≠ q → p ≠ r → q ≠ r → ∀ i A B C, ref i A B C = true → (i < 17 ∧ con X (y a) p i) → (∀ m ∈ A, m < 17 ∧ con X (y a) p m) →
      (∀ m ∈ B, m < 17 ∧ con X (y a) q m) → (∀ m ∈ C, m < 17 ∧ con X (y a) r m) → False)
    (hsel : ∀ s ∈ sel, (∀ i ∈ s, i < 17) ∧ (∀ b ∈ tens, b.1 ∈ s ∨ b.2.1 ∈ s ∨ b.2.2 ∈ s) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪X i, X j⟫_ℝ ≠ 0)
    (trees : AllTrees T sel.length) : Concl X y := by
  by_contra hN
  simp only [rowsB, Bool.and_eq_true, TT.alr_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨rd, ix⟩, hh⟩, a0⟩, tab⟩, lab⟩, hs⟩, hg⟩ := h
  have four : Four (flat y) := by
    refine flat_four (fun a j => (cfg.off a).ne j) (fun a j b k n r e => ?_) fun a j k jk => (cfg.off a).orth j k jk
    by_cases ab : a = b
    · subst ab
      have jk : j ≠ k := fun h => n (by rw [h])
      have o := (cfg.off a).orth j k jk
      rw [e, inner_smul_right] at o
      rcases mul_eq_zero.1 o with h | h
      · exact (cfg.off a).ne k (by rw [e, h, zero_smul])
      · exact (cfg.off a).ne j (inner_self_eq_zero.1 h)
    · exact cfg.ap a b ab j k r e
  obtain ⟨g, k, hg', hk, hB⟩ := fail_block four
  -- the forbidden slots of a selection
  let sl : ℕ → List ℕ := fun s => sel.getD s []
  let B : ℕ → ℕ → Prop := fun s q => ∃ i ∈ sl s, ⟪X i, flat y q⟫_ℝ = 0
  have fl : ∀ s < sel.length, ∃ m ∈ block k, ∀ p, Nat.testBit m p = true → B s (g p) := fun s hs' => by
    refine hB _ ?_
    have ms : sl s ∈ sel := by simp only [sl]; rw [List.getD_eq_getElem _ _ hs']; exact List.getElem_mem _
    obtain ⟨e1, e2, e3⟩ := hsel _ ms
    intro a ha b hb c hc d hd
    by_contra no
    push Not at no
    obtain ⟨n0, n1, n2, n3, n4⟩ := no
    have sl4 : slot a = (0, ⟨a, ha⟩) ∧ slot (3 + b) = (1, ⟨b, hb⟩) ∧ slot (6 + c) = (2, ⟨c, hc⟩) ∧ slot (9 + d) = (3, ⟨d, hd⟩) := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp [slot] <;> omega
    obtain ⟨s0, s1, s2, s3⟩ := sl4
    let C : Fin 4 → Fin 3 := ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩]
    have all : ∀ i : Fin 4, ∃ p ∈ [a, 3 + b, 6 + c, 9 + d], slot p = (i, C i) ∧ p / 3 = i.1 ∧ ¬B s p := by
      intro i
      fin_cases i
      · exact ⟨a, by simp, s0, by simp; omega, n0⟩
      · exact ⟨3 + b, by simp, s1, by simp; omega, n1⟩
      · exact ⟨6 + c, by simp, s2, by simp; omega, n2⟩
      · exact ⟨9 + d, by simp, s3, by simp; omega, n3⟩
    refine hN ⟨sl s, C, e1, e2, e3, fun i hi a o => ?_, fun i j ij o => ?_⟩
    · obtain ⟨p, -, e, -, nb⟩ := all a
      exact nb ⟨i, hi, by unfold flat; rw [e]; exact o⟩
    · obtain ⟨p, hp, e, lp, -⟩ := all i
      obtain ⟨q, hq, e', lq, -⟩ := all j
      have o' : ⟪flat y p, flat y q⟫_ℝ = 0 := by unfold flat; rw [e, e']; exact o
      rcases lt_or_gt_of_ne ij with h | h
      · exact n4 p hp q hq (by rw [lp, lq]; exact h) o'
      · exact n4 q hq p hp (by rw [lp, lq]; exact h) (by rw [real_inner_comm]; exact o')
  -- the rows of the four bases in the new order
  have row : ∀ i < 4, ∃ H M, T.Mem H M ∧ ∀ s < sel.length, ∀ j < 3, B s (g (3 * i + j)) → Nat.testBit H (3 * s + j) = true := by
    intro i hi
    have g3 : ∀ j < 3, g (3 * i + j) < 12 := fun j hj => (hg' _ (by omega)).1
    have sb : ∀ j < 3, (slot (g (3 * i + j))).1 = (slot (g (3 * i + 0))).1 := fun j hj =>
      (slot_base (g3 j hj) (g3 0 (by omega))).2 (((hg' (3 * i + j) (by omega)).2 (3 * i + 0) (by omega)).2.1 (by omega))
    let a := (slot (g (3 * i + 0))).1
    let σ : ℕ → Fin 3 := fun j => (slot (g (3 * i + j))).2
    have σi : ∀ j < 3, ∀ m < 3, σ j = σ m → j = m := fun j hj m hm e => by
      have := ((hg' (3 * i + j) (by omega)).2 (3 * i + m) (by omega)).1 (slot_inj (g3 j hj) (g3 m hm) (Prod.ext ((sb j hj).trans (sb m hm).symm) e))
      omega
    have R' := real_of cfg.rays (cfg.off a) hS rd (hr a)
    obtain ⟨p, q, r, pq, pr, qr, k₀, k₁, k₂, ha, -, b₀, b₁, b₂⟩ := go_start (Q := fun _ => True) (hitOf := fun i => hits.getD i 0) R'
      (fun r hr => beqT.1 (List.all_eq_true.1 hh r hr)) trivial (fun _ _ _ _ => trivial) (fun j i h => by
        obtain ⟨r, hr, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 ix i (List.mem_range.2 h.1))
        exact ⟨r, hr, beqT.1 e⟩) a0 hg
    -- flags by slot
    let κ : Fin 3 → ℕ := fun j => if j = p then k₀ else if j = q then k₁ else k₂
    have κp : κ p = k₀ := by simp [κ]
    have κq : κ q = k₁ := by simp [κ, pq.symm]
    have κr : κ r = k₂ := by simp [κ, pr.symm, qr.symm]
    have or3 : ∀ j : Fin 3, j = p ∨ j = q ∨ j = r := by
      clear * - pq pr qr; revert pq pr qr; revert p q r; decide
    have fg : ∀ j : Fin 3, ∀ s < sel.length, (∃ i ∈ sl s, con X (y a) j i) → Nat.testBit (κ j) (3 * s) = true := by
      rintro j s hs' ⟨m, hm, c⟩
      have ms : sl s ∈ sel := by simp only [sl]; rw [List.getD_eq_getElem _ _ hs']; exact List.getElem_mem _
      have m17 := (hsel _ ms).1 m hm
      have b := List.all_eq_true.1 (List.all_eq_true.1 hs s (List.mem_range.2 hs')) m hm
      have : hits.getD m 0 &&& κ j = hits.getD m 0 := by
        rcases or3 j with rfl | rfl | rfl
        · rw [κp]; exact b₀ m ⟨m17, c⟩
        · rw [κq]; exact b₁ m ⟨m17, c⟩
        · rw [κr]; exact b₂ m ⟨m17, c⟩
      exact land_bit this b
    have inT : l.has (key (κ (σ 0)) (κ (σ 1)) (κ (σ 2))) = true := by
      simp only [accT, Bool.and_eq_true] at ha
      obtain ⟨⟨⟨⟨⟨x1, x2⟩, x3⟩, x4⟩, x5⟩, x6⟩ := ha
      have n01 : σ 0 ≠ σ 1 := fun e => by have := σi 0 (by omega) 1 (by omega) e; omega
      have n02 : σ 0 ≠ σ 2 := fun e => by have := σi 0 (by omega) 2 (by omega) e; omega
      have n12 : σ 1 ≠ σ 2 := fun e => by have := σi 1 (by omega) 2 (by omega) e; omega
      rcases or3 (σ 0) with e0 | e0 | e0 <;> rcases or3 (σ 1) with e1 | e1 | e1 <;> rcases or3 (σ 2) with e2 | e2 | e2 <;>
        first
        | exact absurd (e0.trans e1.symm) n01
        | exact absurd (e0.trans e2.symm) n02
        | exact absurd (e1.trans e2.symm) n12
        | (rw [e0, e1, e2, κp, κq, κr]; assumption)
    obtain ⟨n, hn⟩ := LT.has_all lab inT
    obtain ⟨H, M, mem, e⟩ := TT.dom_mem hn
    refine ⟨H, M, mem, fun s hs' j hj hb => ?_⟩
    have c : Nat.testBit (κ (σ j)) (3 * s) = true := by
      refine fg (σ j) s hs' ?_
      obtain ⟨m, hm, o⟩ := hb
      refine ⟨m, hm, ?_⟩
      unfold flat at o
      rw [sb j hj] at o; exact o
    refine land_bit e ?_
    change (κ (σ 0) ||| (κ (σ 1) <<< 1 ||| κ (σ 2) <<< 2)).testBit (3 * s + j) = true
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    interval_cases j
    · exact Or.inl c
    · exact Or.inr (Or.inl ⟨by omega, by simpa using c⟩)
    · exact Or.inr (Or.inr ⟨by omega, by simpa using c⟩)
  choose! H M h1 h2 using row
  obtain ⟨lv, t, hl, ht⟩ := trees k hk
  refine chk_sound tab hl h1 (fun s hs' => ?_) t 0 0 0 0 none (Nat.zero_and _) (Nat.zero_and _) (Nat.zero_and _) (Nat.zero_and _) (fun _ _ e => by cases e) ht
  obtain ⟨m, hm, b⟩ := fl s hs'
  refine ⟨m, hm, fun i hi => ?_⟩
  apply Nat.eq_of_testBit_eq
  intro j
  unfold pt
  rw [Nat.testBit_and, show (8 : ℕ) = 2 ^ 3 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, shr_eq, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases hj : j < 3
  · cases e : m.testBit (3 * i + j)
    · simp
    · simp [hj, h2 i hi s hs' j hj (b _ e)]
  · simp [hj]

end FourLoose
