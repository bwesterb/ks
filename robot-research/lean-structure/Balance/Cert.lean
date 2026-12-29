import Balance.Main

/-!
# A checked case tree, and the 33 integer rays

`Tree n` is a proof by cases about the colourings of `n` rays with whole coordinates.  At a `split`
one of the three rays of a base is 1; at a `clash` two orthogonal rays are 1; at a `bal` the rays
that are 1 on this branch carry whole weights with `∑ w v vᵀ = D·I`.  `Tree.ok` is evaluated by the
kernel (`decide`).  A tree that is `ok` proves: every colouring is balanced (`Tree.balanced`), and
one base for every `bal` leaf makes a KS system (`Tree.ks`).

The 33 rays: whole coordinates up to 2, squared length 1, 2, 5 or 9 (notebook 22, 28).
-/

open scoped InnerProductSpace

namespace Balance

open TriangleRules

inductive Tree (n : ℕ) where
  | split (a b c : Fin n) (ta tb tc : Tree n)
  | clash (u v : Fin n)
  | bal (D : ℕ) (w : List ℕ)

variable {n : ℕ}

def idot (a b : Fin 3 → ℤ) : ℤ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

/-- `∑ w v vᵀ = D·I`, `w` a list of whole weights. -/
def SumOk (R : Fin n → Fin 3 → ℤ) (D : ℕ) (w : List ℕ) : Prop :=
  ∀ i j, ∑ v : Fin n, (w.getD v 0 : ℤ) * (R v i * R v j) = if i = j then (D : ℤ) else 0

instance (R : Fin n → Fin 3 → ℤ) (D : ℕ) (w : List ℕ) : Decidable (SumOk R D w) := by
  unfold SumOk; infer_instance

/-- `l`: the rays that are 1 on this branch. -/
def Tree.ok (R : Fin n → Fin 3 → ℤ) : Tree n → List (Fin n) → Bool
  | .split a b c ta tb tc, l => decide (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ idot (R a) (R b) = 0 ∧
      idot (R a) (R c) = 0 ∧ idot (R b) (R c) = 0) &&
      (ta.ok R (a :: l) && (tb.ok R (b :: l) && tc.ok R (c :: l)))
  | .clash u v, l => decide (u ∈ l ∧ v ∈ l ∧ u ≠ v ∧ idot (R u) (R v) = 0)
  | .bal D w, l => decide (0 < D ∧ (∀ v : Fin n, w.getD v 0 = 0 ∨ v ∈ l) ∧ SumOk R D w)

/-- The number of `bal` leaves. -/
def Tree.leaves : Tree n → ℕ
  | .split _ _ _ ta tb tc => ta.leaves + tb.leaves + tc.leaves
  | .clash _ _ => 0
  | .bal _ _ => 1

/-- The vector with whole coordinates `a`. -/
noncomputable def toE (a : Fin 3 → ℤ) : E := WithLp.toLp 2 fun i => (a i : ℝ)

theorem inner_toE (a b : Fin 3 → ℤ) : ⟪toE a, toE b⟫_ℝ = (idot a b : ℤ) := by
  rw [inner3]; simp [toE, idot]

theorem balanced_of_sumOk {R : Fin n → Fin 3 → ℤ} {D : ℕ} {w : List ℕ} (hD : 0 < D)
    (h : SumOk R D w) {c : Set (Fin n)} (hc : ∀ v : Fin n, w.getD v 0 = 0 ∨ v ∈ c) :
    Balanced (fun v => toE (R v)) c := by
  refine ⟨fun v => (w.getD v 0 : ℝ) / D, fun v => by positivity, fun v hv => ?_, ?_⟩
  · have := (hc v).resolve_right hv; simp only [this]; simp
  · have hD' : (D : ℝ) ≠ 0 := by positivity
    ext i j
    have e := congrArg (Int.cast : ℤ → ℝ) (h i j)
    push_cast at e
    rw [Matrix.sum_apply]
    have : ∀ v : Fin n, ((((w.getD v 0 : ℕ) : ℝ) / D) • Matrix.vecMulVec (toE (R v)).ofLp
        (toE (R v)).ofLp) i j = ((w.getD v 0 : ℕ) : ℝ) * (R v i * R v j) / D := by
      intro v; simp [Matrix.vecMulVec_apply, toE]; ring
    rw [Finset.sum_congr rfl fun v _ => this v, ← Finset.sum_div, e, Matrix.one_apply]
    split_ifs <;> simp [hD']

/-- Soundness: every colouring in which the rays of `l` are 1 is balanced, and there is a list of
bases, one for each `bal` leaf, of which one hangs on every such colouring. -/
theorem Tree.sound {R : Fin n → Fin 3 → ℤ} (h0 : ∀ v, toE (R v) ≠ 0) :
    ∀ (t : Tree n) (l : List (Fin n)), t.ok R l = true →
      (∀ c, Colouring (fun v => toE (R v)) c → (∀ v ∈ l, v ∈ c) →
        Balanced (fun v => toE (R v)) c) ∧
      ∃ L : List (Fin 3 → E), L.length ≤ t.leaves ∧ (∀ b ∈ L, IsBase b) ∧
        ∀ c, Colouring (fun v => toE (R v)) c → (∀ v ∈ l, v ∈ c) →
          ∃ b ∈ L, HangsOn (fun v => toE (R v)) c b := by
  intro t
  induction t with
  | split a b c ta tb tc iha ihb ihc =>
    intro l h
    simp only [Tree.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hab, hac, hbc, o1, o2, o3⟩, ka, kb, kc⟩ := h
    obtain ⟨A1, LA, A2, A3, A4⟩ := iha _ ka
    obtain ⟨B1, LB, B2, B3, B4⟩ := ihb _ kb
    obtain ⟨C1, LC, C2, C3, C4⟩ := ihc _ kc
    have hm : ∀ d, Colouring (fun v => toE (R v)) d → a ∈ d ∨ b ∈ d ∨ c ∈ d := fun d hd =>
      hd.meets a b c hab hac hbc (by rw [inner_toE, o1]; simp) (by rw [inner_toE, o2]; simp)
        (by rw [inner_toE, o3]; simp)
    refine ⟨fun d hd hl => ?_, LA ++ (LB ++ LC), ?_, ?_, fun d hd hl => ?_⟩
    · rcases hm d hd with e | e | e
      · exact A1 d hd (List.forall_mem_cons.2 ⟨e, hl⟩)
      · exact B1 d hd (List.forall_mem_cons.2 ⟨e, hl⟩)
      · exact C1 d hd (List.forall_mem_cons.2 ⟨e, hl⟩)
    · simp only [List.length_append, Tree.leaves]; omega
    · intro f hf
      rcases List.mem_append.1 hf with hf | hf
      · exact A3 f hf
      rcases List.mem_append.1 hf with hf | hf
      · exact B3 f hf
      · exact C3 f hf
    · rcases hm d hd with e | e | e
      · obtain ⟨f, hf, hg⟩ := A4 d hd (List.forall_mem_cons.2 ⟨e, hl⟩)
        exact ⟨f, by simp [hf], hg⟩
      · obtain ⟨f, hf, hg⟩ := B4 d hd (List.forall_mem_cons.2 ⟨e, hl⟩)
        exact ⟨f, by simp [hf], hg⟩
      · obtain ⟨f, hf, hg⟩ := C4 d hd (List.forall_mem_cons.2 ⟨e, hl⟩)
        exact ⟨f, by simp [hf], hg⟩
  | clash u v =>
    intro l h
    simp only [Tree.ok, decide_eq_true_eq] at h
    obtain ⟨hu, hv, huv, o⟩ := h
    have no : ∀ d, Colouring (fun v => toE (R v)) d → (∀ v ∈ l, v ∈ d) → False := fun d hd hl =>
      hd.indep u (hl u hu) v (hl v hv) huv (by rw [inner_toE, o]; simp)
    exact ⟨fun d hd hl => (no d hd hl).elim, [], by simp, by simp,
      fun d hd hl => (no d hd hl).elim⟩
  | bal D w =>
    intro l h
    simp only [Tree.ok, decide_eq_true_eq] at h
    obtain ⟨hD, hw, hs⟩ := h
    refine ⟨fun d hd hl => balanced_of_sumOk hD hs fun v => (hw v).imp id (hl v), ?_⟩
    -- the base is made for the set of the rays in `l`, before a colouring is chosen
    by_cases hex : ∃ d, Colouring (fun v => toE (R v)) d ∧ ∀ v ∈ l, v ∈ d
    · obtain ⟨d, hd, hl⟩ := hex
      obtain ⟨W, w1, w2, w3⟩ := balanced_of_sumOk (c := {v | v ∈ l}) hD hs hw
      have hm : ∀ i, W i ≠ 0 → i ∈ l := fun i hi => by_contra fun e => hi (w2 i e)
      obtain ⟨i, j, k, hi, hj, hk, hneg⟩ := negative_triple_three _ W w1
        (fun i _ => h0 i) (fun i j hi hj hij => hd.indep i (hl i (hm i hi)) j (hl j (hm j hj)) hij)
        (gram_of_sum w3)
      obtain ⟨b, hb, h1, h2, h3⟩ := base_on_negative_triple _ _ _ hneg
      exact ⟨[b], by simp [Tree.leaves], by simpa using hb, fun e _ hel => ⟨b, by simp,
        i, hel i (hm i hi), j, hel j (hm j hj), k, hel k (hm k hk), h1, h2, h3⟩⟩
    · exact ⟨[], by simp, by simp, fun d hd hl => (hex ⟨d, hd, hl⟩).elim⟩

theorem Tree.balanced {R : Fin n → Fin 3 → ℤ} (h0 : ∀ v, toE (R v) ≠ 0) (t : Tree n)
    (h : t.ok R [] = true) (c : Set (Fin n)) (hc : Colouring (fun v => toE (R v)) c) :
    Balanced (fun v => toE (R v)) c :=
  (t.sound h0 [] h).1 c hc (by simp)

/-- One base for every `bal` leaf of the tree is enough. -/
theorem Tree.ks {R : Fin n → Fin 3 → ℤ} (hR : IsRays fun v => toE (R v)) (t : Tree n)
    (h : t.ok R [] = true) : ∃ k ≤ t.leaves, ∃ B : Fin k → Fin 3 → E, (∀ i, IsBase (B i)) ∧
      ∃ (W : Type) (_ : Fintype W) (y : W → E), ExtendsBy (fun v => toE (R v)) B y ∧ IsKS y ∧
        Fintype.card W ≤ n + 3 * k := by
  obtain ⟨-, L, h1, h2, h3⟩ := t.sound hR.ne_zero [] h
  refine ⟨L.length, h1, L.get, fun i => h2 _ (L.get_mem i), ?_⟩
  have := ks_of_family hR L.get (fun i => h2 _ (L.get_mem i)) fun c hc => by
    obtain ⟨b, hb, hh⟩ := h3 c hc (by simp)
    obtain ⟨i, rfl⟩ := List.get_of_mem hb
    exact ⟨i, hh⟩
  simpa using this

/-- Rays with whole coordinates: a test for `IsRays`. -/
theorem isRays_toE {R : Fin n → Fin 3 → ℤ} (h0 : ∀ v, idot (R v) (R v) ≠ 0)
    (h1 : ∀ v w, v ≠ w → idot (R v) (R w) ^ 2 ≠ idot (R v) (R v) * idot (R w) (R w)) :
    IsRays fun v => toE (R v) := by
  refine ⟨fun v e => h0 v ?_, fun v w hvw r e => h1 v w hvw ?_⟩
  · have := inner_toE (R v) (R v)
    rw [e, inner_zero_left] at this; exact_mod_cast this.symm
  · have a := inner_toE (R v) (R w)
    have b := inner_toE (R w) (R w)
    have c := inner_toE (R v) (R v)
    rw [e] at a b
    rw [real_inner_smul_right] at a b
    rw [real_inner_smul_left] at b
    have : ((idot (R v) (R w) : ℤ) : ℝ) ^ 2 = (idot (R v) (R v) : ℤ) * (idot (R w) (R w) : ℤ) := by
      rw [← a, ← b, ← c]; ring
    exact_mod_cast this

/-- The 33 integer rays. -/
def rays33 : Fin 33 → Fin 3 → ℤ :=
  ![![0, 0, 1], ![0, 1, -2], ![0, 1, -1], ![0, 1, 0], ![0, 1, 1], ![0, 1, 2], ![0, 2, -1], ![0, 
    2, 1], ![1, -2, -2], ![1, -2, 0], ![1, -2, 2], ![1, -1, 0], ![1, 0, -2], ![1, 0, -1], ![1, 0, 0], 
    ![1, 0, 1], ![1, 0, 2], ![1, 1, 0], ![1, 2, -2], ![1, 2, 0], ![1, 2, 2], ![2, -2, -1], ![2, -2, 
    1], ![2, -1, -2], ![2, -1, 0], ![2, -1, 2], ![2, 0, -1], ![2, 0, 1], ![2, 1, -2], ![2, 1, 0], 
    ![2, 1, 2], ![2, 2, -1], ![2, 2, 1]]
set_option maxRecDepth 100000 in
/-- 97 splits, 3 `bal` leaves; written by tools/tree33.py. -/
def tree33 : Tree 33 :=
  (.split 0 3 14 (.split 1 7 14 (.split 3 13 15 (.clash 3 0) (.split 18 21 30 (.split 2 4 14 
    (.split 3 12 27 (.clash 3 0) (.split 8 25 31 (.clash 8 2) (.clash 25 13) (.split 3 16 26 (.clash 
    3 0) (.clash 16 31) (.split 5 6 14 (.clash 5 31) (.split 10 23 32 (.clash 10 26) (.clash 23 6) 
    (.clash 32 1)) (.clash 14 0)))) (.clash 27 18)) (.clash 4 18) (.clash 14 0)) (.clash 21 1) 
    (.clash 30 13)) (.split 10 23 32 (.split 2 4 14 (.split 3 16 26 (.clash 3 0) (.split 8 25 31 
    (.clash 8 2) (.split 20 22 28 (.clash 20 2) (.split 3 12 27 (.clash 3 0) (.clash 12 22) (.split 5 
    6 14 (.clash 5 22) (.split 18 21 30 (.clash 18 27) (.clash 21 1) (.clash 30 6)) (.clash 14 0))) 
    (.clash 28 15)) (.clash 31 16)) (.clash 26 10)) (.clash 4 10) (.clash 14 0)) (.clash 23 15) 
    (.clash 32 1))) (.split 3 12 27 (.clash 3 0) (.split 20 22 28 (.split 2 4 14 (.clash 2 20) 
    (.split 3 16 26 (.clash 3 0) (.split 8 25 31 (.split 10 23 32 (.clash 10 4) (.split 3 13 15 
    (.clash 3 0) (.split 5 6 14 (.split 18 21 30 (.clash 18 4) (.clash 21 16) (.clash 30 13)) (.clash 
    6 23) (.clash 14 0)) (.clash 15 23)) (.clash 32 12)) (.clash 25 7) (.clash 31 16)) (.clash 26 
    20)) (.clash 14 0)) (.clash 22 12) (.clash 28 7)) (.split 8 25 31 (.clash 8 27) (.clash 25 7) 
    (.split 3 16 26 (.clash 3 0) (.clash 16 31) (.split 5 6 14 (.clash 5 31) (.split 10 23 32 (.clash 
    10 26) (.clash 23 6) (.split 18 21 30 (.clash 18 27) (.split 20 22 28 (.clash 20 26) (.bal 8 [4, 
    0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0]) 
    (.clash 28 7)) (.clash 30 6))) (.clash 14 0))))) (.clash 14 0)) (.split 0 9 29 (.clash 0 3) 
    (.split 2 4 14 (.split 20 22 28 (.clash 20 2) (.split 0 11 17 (.clash 0 3) (.split 5 6 14 (.clash 
    5 22) (.split 8 25 31 (.clash 8 2) (.split 0 19 24 (.clash 0 3) (.clash 19 25) (.split 1 7 14 
    (.split 10 23 32 (.split 18 21 30 (.clash 18 24) (.clash 21 1) (.clash 30 9)) (.clash 23 6) 
    (.clash 32 11)) (.clash 7 25) (.clash 14 3))) (.clash 31 11)) (.clash 14 3)) (.clash 17 22)) 
    (.clash 28 9)) (.split 18 21 30 (.clash 18 4) (.split 0 11 17 (.clash 0 3) (.split 1 7 14 (.clash 
    1 21) (.split 8 25 31 (.split 10 23 32 (.clash 10 4) (.split 0 19 24 (.clash 0 3) (.clash 19 23) 
    (.split 5 6 14 (.split 20 22 28 (.clash 20 24) (.clash 22 5) (.clash 28 9)) (.clash 6 23) (.clash 
    14 3))) (.clash 32 11)) (.clash 25 7) (.clash 31 11)) (.clash 14 3)) (.clash 17 21)) (.clash 30 
    9)) (.clash 14 3)) (.split 1 7 14 (.split 10 23 32 (.clash 10 29) (.split 0 19 24 (.clash 0 3) 
    (.clash 19 23) (.split 5 6 14 (.split 8 25 31 (.clash 8 29) (.split 18 21 30 (.clash 18 24) 
    (.clash 21 1) (.split 20 22 28 (.clash 20 24) (.clash 22 5) (.bal 16 [0, 0, 0, 10, 0, 2, 0, 0, 0, 
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0]))) (.clash 31 5)) (.clash 
    6 23) (.clash 14 3))) (.clash 32 1)) (.split 8 25 31 (.clash 8 29) (.clash 25 7) (.split 0 11 17 
    (.clash 0 3) (.clash 11 31) (.split 5 6 14 (.clash 5 31) (.split 10 23 32 (.clash 10 29) (.clash 
    23 6) (.split 18 21 30 (.split 0 19 24 (.clash 0 3) (.split 2 4 14 (.split 20 22 28 (.clash 20 2) 
    (.clash 22 17) (.clash 28 7)) (.clash 4 18) (.clash 14 3)) (.clash 24 18)) (.clash 21 17) (.clash 
    30 6))) (.clash 14 3)))) (.clash 14 3))) (.split 0 9 29 (.clash 0 14) (.split 3 12 27 (.clash 3 
    14) (.split 20 22 28 (.split 0 19 24 (.clash 0 14) (.split 3 16 26 (.clash 3 14) (.split 8 25 31 
    (.split 10 23 32 (.split 18 21 30 (.bal 16 [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 10, 0, 2, 
    0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (.clash 21 16) (.clash 30 9)) (.clash 23 19) 
    (.clash 32 12)) (.clash 25 19) (.clash 31 16)) (.clash 26 20)) (.clash 24 20)) (.clash 22 12) 
    (.clash 28 9)) (.split 18 21 30 (.clash 18 27) (.split 0 11 17 (.clash 0 14) (.split 3 16 26 
    (.clash 3 14) (.clash 16 21) (.split 8 25 31 (.clash 8 27) (.split 0 19 24 (.clash 0 14) (.clash 
    19 25) (.split 3 13 15 (.clash 3 14) (.clash 13 25) (.split 10 23 32 (.clash 10 26) (.clash 23 
    15) (.clash 32 11)))) (.clash 31 11))) (.clash 17 21)) (.clash 30 9))) (.split 3 13 15 (.clash 3 
    14) (.split 8 25 31 (.clash 8 29) (.clash 25 13) (.split 0 11 17 (.clash 0 14) (.clash 11 31) 
    (.split 3 16 26 (.clash 3 14) (.clash 16 31) (.split 18 21 30 (.split 0 19 24 (.clash 0 14) 
    (.split 3 12 27 (.clash 3 14) (.split 10 23 32 (.clash 10 29) (.clash 23 19) (.clash 32 12)) 
    (.clash 27 18)) (.clash 24 18)) (.clash 21 17) (.clash 30 13))))) (.split 10 23 32 (.clash 10 29) 
    (.clash 23 15) (.split 0 11 17 (.clash 0 14) (.clash 11 32) (.split 3 12 27 (.clash 3 14) (.clash 
    12 32) (.split 18 21 30 (.clash 18 27) (.clash 21 17) (.split 20 22 28 (.split 0 19 24 (.clash 0 
    14) (.split 3 16 26 (.clash 3 14) (.split 8 25 31 (.clash 8 29) (.clash 25 19) (.clash 31 16)) 
    (.clash 26 20)) (.clash 24 20)) (.clash 22 17) (.clash 28 15)))))))))

set_option maxRecDepth 100000 in
theorem tree33_ok : tree33.ok rays33 [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rays33_isRays : IsRays fun v => toE (rays33 v) :=
  isRays_toE (by decide +kernel) (by decide +kernel)

/-- One of the 12 colourings. -/
def one33 : Finset (Fin 33) := {0, 2, 6, 7, 13, 21, 22, 26, 27, 31, 32}

set_option maxRecDepth 100000 in
/-- The 33 rays have a colouring: the hypothesis "all colourings are balanced" is not empty. -/
theorem one33_colouring : Colouring (fun v => toE (rays33 v)) ↑one33 := by
  have h1 : ∀ v ∈ one33, ∀ w ∈ one33, v ≠ w → idot (rays33 v) (rays33 w) ≠ 0 := by decide +kernel
  have h2 : ∀ u v, u ≠ v → idot (rays33 u) (rays33 v) = 0 → ∀ w, u ≠ w → v ≠ w →
      idot (rays33 u) (rays33 w) = 0 → idot (rays33 v) (rays33 w) = 0 →
      u ∈ one33 ∨ v ∈ one33 ∨ w ∈ one33 := by decide +kernel
  constructor
  · intro v hv w hw hvw
    simp only [inner_toE]; exact_mod_cast h1 v hv w hw hvw
  · intro u v w huv huw hvw a b c
    simp only [inner_toE] at a b c
    exact h2 u v huv (by exact_mod_cast a) w huw hvw (by exact_mod_cast b) (by exact_mod_cast c)

/-- **Every colouring of the 33 integer rays is balanced.** -/
theorem balanced33 (c : Set (Fin 33)) (hc : Colouring (fun v => toE (rays33 v)) c) :
    Balanced (fun v => toE (rays33 v)) c :=
  tree33.balanced rays33_isRays.ne_zero tree33_ok c hc

/-- **At most three bases make a KS system on at most 42 rays from the 33 integer rays.** -/
theorem ks42 : ∃ k ≤ 3, ∃ B : Fin k → Fin 3 → E, (∀ i, IsBase (B i)) ∧
    ∃ (W : Type) (_ : Fintype W) (y : W → E), ExtendsBy (fun v => toE (rays33 v)) B y ∧ IsKS y ∧
      Fintype.card W ≤ 42 := by
  obtain ⟨k, hk, B, hB, W, i, y, h1, h2, h3⟩ := tree33.ks rays33_isRays tree33_ok
  have hk' : k ≤ 3 := hk
  exact ⟨k, hk', B, hB, W, i, y, h1, h2, by omega⟩

end Balance
