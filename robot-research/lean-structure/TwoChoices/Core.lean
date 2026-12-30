import TwoChoices.Walk
import TwoChoices.Estimate

/-!
# Two choices per clause: the general theorem

`V` indexes vectors of a real or complex inner product space of any dimension.  `A` is a symmetric
list of forbidden pairs, all of them orthogonal.  Every clause `i` offers two orthogonal options
`a i`, `b i`.  The *loss* of clause `i` at `p` is `1 - |p.a_i|² - |p.b_i|²`: the squared length of the
part of `p` orthogonal to both options (in dimension 3 the squared cosine of the omitted third ray).

`linear`: if no choice of options avoids all forbidden pairs, there are multiplicities `m i ≤ 2` and odd
lengths `r`, `s` with `r + s = 2 ∑ m i`, **the same for all `p`**, such that `F(r) + F(s) ≤ 2 ∑ m_i loss_i(p)`.
-/

open scoped InnerProductSpace
open Real Relation

namespace TwoChoices

variable {ι V : Type*}

/-- No set without a forbidden pair takes an option of every clause. -/
def Contradictory (A : V → V → Prop) (a b : ι → V) : Prop :=
  ∀ c : Set V, (∀ u ∈ c, ∀ w ∈ c, ¬A u w) → ∃ i, a i ∉ c ∧ b i ∉ c

/-- No set with `v` and without a forbidden pair takes an option of every clause. -/
def ForcesZero (A : V → V → Prop) (a b : ι → V) (v : V) : Prop :=
  ∀ c : Set V, (∀ u ∈ c, ∀ w ∈ c, ¬A u w) → v ∈ c → ∃ i, a i ∉ c ∧ b i ∉ c

theorem Contradictory.forces {A : V → V → Prop} {a b : ι → V} (h : Contradictory A a b) (v : V) :
    ForcesZero A a b v := fun c hc _ => h c hc

/-- Clause `i` is about the rays `u`, `w`. -/
def Clause (a b : ι → V) (i : ι) (u w : V) : Prop := (u = a i ∧ w = b i) ∨ (u = b i ∧ w = a i)

/-- The implications: `u` is 1 → `w` is 0 for a forbidden pair, `u` is 0 → `w` is 1 for the two options
of a clause. -/
def Step (A : V → V → Prop) (a b : ι → V) (l m : Lit V) : Prop :=
  (l.2 = true ∧ m.2 = false ∧ A l.1 m.1) ∨ (l.2 = false ∧ m.2 = true ∧ ∃ i, Clause a b i l.1 m.1)

variable {A : V → V → Prop} {a b : ι → V}

theorem step_opp (hA : ∀ u w, A u w → A w u) (l m : Lit V) (h : Step A a b l m) :
    Step A a b (opp m) (opp l) := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, i, h3⟩
  · exact Or.inl ⟨by simp [opp, h2], by simp [opp, h1], hA _ _ h3⟩
  · exact Or.inr ⟨by simp [opp, h2], by simp [opp, h1], i, h3.symm.imp And.symm And.symm⟩

/-- **The dichotomy** (math-model 003, variant): if the clauses force `v` to 0, then they contradict each
other or `v` implies `not v`. -/
theorem forces_cases (hA : ∀ u w, A u w → A w u) {v : V} (h : ForcesZero A a b v) :
    (∃ l, ReflTransGen (Step A a b) l (opp l) ∧ ReflTransGen (Step A a b) (opp l) l) ∨
      ReflTransGen (Step A a b) (v, true) (v, false) := by
  by_cases hv : ReflTransGen (Step A a b) (v, true) (v, false)
  · exact Or.inr hv
  have hR' : ∀ l m, ReflTransGen (Step A a b) l m → ReflTransGen (Step A a b) (opp m) (opp l) := by
    intro l m h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact .head (step_opp hA _ _ h) ih
  refine (complete_or_contradiction (step_opp hA) {m | ReflTransGen (Step A a b) (v, true) m}
    (fun l hl m hm => ReflTransGen.tail hl hm) (fun l hl hl' => hv ?_)).imp id ?_
  · exact ReflTransGen.trans hl' (by simpa [opp] using hR' _ _ hl)
  rintro ⟨S, hS, hcl, hcon, htot⟩
  exfalso
  obtain ⟨i, h1, h2⟩ := h {u | (u, true) ∈ S} (fun u hu w hw huw =>
    hcon _ hw (hcl _ hu (w, false) (Or.inl ⟨rfl, rfl, huw⟩))) (hS .refl)
  have h3 : ((a i, false) : Lit V) ∈ S := by simpa [opp] using (htot (a i, true)).resolve_left h1
  exact h2 (hcl _ h3 (b i, true) (Or.inr ⟨rfl, rfl, i, Or.inl ⟨rfl, rfl⟩⟩))

theorem contradictory_cases (hA : ∀ u w, A u w → A w u) (h : Contradictory A a b) :
    ∃ l, ReflTransGen (Step A a b) l (opp l) ∧ ReflTransGen (Step A a b) (opp l) l := by
  refine (complete_or_contradiction (step_opp hA) ∅ (by simp) (by simp)).resolve_right ?_
  rintro ⟨S, -, hcl, hcon, htot⟩
  obtain ⟨i, h1, h2⟩ := h {u | (u, true) ∈ S} (fun u hu w hw huw =>
    hcon _ hw (hcl _ hu (w, false) (Or.inl ⟨rfl, rfl, huw⟩)))
  have h3 : ((a i, false) : Lit V) ∈ S := by simpa [opp] using (htot (a i, true)).resolve_left h1
  exact h2 (hcl _ h3 (b i, true) (Or.inr ⟨rfl, rfl, i, Or.inl ⟨rfl, rfl⟩⟩))

/-! ### Which clause a step uses -/

open Classical in
/-- The clause used by a positive step (`none` for a negative step). -/
noncomputable def lab (a b : ι → V) (e : Lit V × Lit V) : Option ι :=
  if h : e.1.2 = false ∧ ∃ i, Clause a b i e.1.1 e.2.1 then some h.2.choose else none

/-- The clauses used by a walk, in order, with repetitions. -/
noncomputable def labels (a b : ι → V) (L : List (Lit V × Lit V)) : List ι := L.filterMap (lab a b)

theorem lab_neg {e : Lit V × Lit V} (h : e.1.2 = true) : lab a b e = none := by simp [lab, h]

theorem lab_pos {e : Lit V × Lit V} (h : e.1.2 = false) (hs : Step A a b e.1 e.2) :
    ∃ i, lab a b e = some i ∧ Clause a b i e.1.1 e.2.1 := by
  have : e.1.2 = false ∧ ∃ i, Clause a b i e.1.1 e.2.1 := by
    rcases hs with ⟨h1, -⟩ | ⟨-, -, h3⟩
    · simp [h] at h1
    · exact ⟨h, h3⟩
  exact ⟨_, dite_eq_left this, this.2.choose_spec⟩

theorem labels_append (L M : List (Lit V × Lit V)) :
    labels a b (L ++ M) = labels a b L ++ labels a b M := List.filterMap_append

theorem labels_cons_neg {e : Lit V × Lit V} (h : e.1.2 = true) (L) :
    labels a b (e :: L) = labels a b L := by simp [labels, lab_neg h]

theorem labels_cons_pos {e : Lit V × Lit V} {i} (h : lab a b e = some i) (L) :
    labels a b (e :: L) = i :: labels a b L := by simp [labels, h]

theorem labels_perm {L M : List (Lit V × Lit V)} (h : L.Perm M) : (labels a b L).Perm (labels a b M) :=
  h.filterMap _

/-- The length of a walk, from the number of positive steps. -/
theorem walk_length {s t : Lit V} {L} (h : IsWalk (Step A a b) s L t) :
    (L.length : ℤ) = 2 * (labels a b L).length + (if s.2 then 1 else 0) - (if t.2 then 1 else 0) := by
  induction L generalizing s with
  | nil => have h : s = t := h; subst h; simp [labels]
  | cons e L ih =>
    obtain ⟨rfl, h2, h3⟩ := h
    have := ih h3
    by_cases hs : e.1.2 = true
    · have ht : e.2.2 = false := by
        rcases h2 with ⟨-, h, -⟩ | ⟨h, -⟩
        · exact h
        · simp [hs] at h
      rw [labels_cons_neg hs, List.length_cons]
      simp only [hs, ht, ite_true] at this ⊢
      push_cast; simp at this ⊢; omega
    · have hs : e.1.2 = false := by simpa using hs
      have ht : e.2.2 = true := by
        rcases h2 with ⟨h, -⟩ | ⟨-, h, -⟩
        · simp [hs] at h
        · exact h
      obtain ⟨i, hi, -⟩ := lab_pos hs h2
      rw [labels_cons_pos hi, List.length_cons, List.length_cons]
      simp only [hs, ht, ite_true] at this ⊢
      push_cast; simp at this ⊢; omega

/-- **The two kinds of steps** (math-model 003, "Where the losses go"): along a walk the losses of all
steps are twice those of the positive steps, up to the values at the ends. -/
theorem walk_loss {s t : Lit V} {L} (h : IsWalk (Step A a b) s L t) (X : V → ℝ) :
    (L.map fun e => 1 - X e.1.1 - X e.2.1).sum =
      2 * ((labels a b L).map fun i => 1 - X (a i) - X (b i)).sum
        + (if t.2 then X t.1 else 1 - X t.1) - (if s.2 then X s.1 else 1 - X s.1) := by
  induction L generalizing s with
  | nil => have h : s = t := h; subst h; simp [labels]
  | cons e L ih =>
    obtain ⟨rfl, h2, h3⟩ := h
    rw [List.map_cons, List.sum_cons, ih h3]
    by_cases hs : e.1.2 = true
    · have ht : e.2.2 = false := by
        rcases h2 with ⟨-, h, -⟩ | ⟨h, -⟩
        · exact h
        · simp [hs] at h
      rw [labels_cons_neg hs]
      simp only [hs, ht, ite_true]; simp; ring
    · have hs : e.1.2 = false := by simpa using hs
      have ht : e.2.2 = true := by
        rcases h2 with ⟨h, -⟩ | ⟨-, h, -⟩
        · simp [hs] at h
        · exact h
      obtain ⟨i, hi, hc⟩ := lab_pos hs h2
      rw [labels_cons_pos hi, List.map_cons, List.sum_cons]
      simp only [hs, ht, ite_true]
      rcases hc with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rw [h5, h6] <;> simp <;> ring

/-- The steps of a walk, sorted: a sum over all steps is a sum over the clauses used plus a sum over the
negative steps. -/
theorem walk_split {s t : Lit V} {L} (h : IsWalk (Step A a b) s L t) (X : V → ℝ) (G : ℝ → ℝ) :
    (L.map fun e => G (1 - X e.1.1 - X e.2.1)).sum =
      ((labels a b L).map fun i => G (1 - X (a i) - X (b i))).sum
        + ((L.filter fun e => e.1.2).map fun e => G (1 - X e.1.1 - X e.2.1)).sum := by
  induction L generalizing s with
  | nil => simp [labels]
  | cons e L ih =>
    obtain ⟨rfl, h2, h3⟩ := h
    rw [List.map_cons, List.sum_cons, ih h3]
    by_cases hs : e.1.2 = true
    · rw [labels_cons_neg hs, List.filter_cons_of_pos (by simpa using hs), List.map_cons, List.sum_cons]; ring
    · have hs' : e.1.2 = false := by simpa using hs
      obtain ⟨i, hi, hc⟩ := lab_pos hs' h2
      rw [labels_cons_pos hi, List.filter_cons_of_neg (by simpa using hs), List.map_cons, List.sum_cons]
      rcases hc with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · rw [h5, h6]; ring
      · rw [h5, h6, sub_right_comm]; ring

open Classical in
theorem labels_count {s t : Lit V} {L} (h : IsWalk (Step A a b) s L t) (i : ι) :
    (labels a b L).count i ≤
      L.count ((a i, false), (b i, true)) + L.count ((b i, false), (a i, true)) := by
  induction L generalizing s with
  | nil => simp [labels]
  | cons e L ih =>
    obtain ⟨rfl, h2, h3⟩ := h
    have := ih h3
    by_cases hs : e.1.2 = true
    · rw [labels_cons_neg hs, List.count_cons, List.count_cons]; omega
    · have hs : e.1.2 = false := by simpa using hs
      have ht : e.2.2 = true := by
        rcases h2 with ⟨h, -⟩ | ⟨-, h, -⟩
        · simp [hs] at h
        · exact h
      obtain ⟨j, hj, hc⟩ := lab_pos hs h2
      rw [labels_cons_pos hj]
      by_cases hij : j = i
      · subst hij
        rw [List.count_cons_self]
        rcases hc with ⟨h5, h6⟩ | ⟨h5, h6⟩
        · have : e = ((a j, false), (b j, true)) := Prod.ext (Prod.ext h5 hs) (Prod.ext h6 ht)
          rw [this, List.count_cons_self, List.count_cons]; omega
        · have : e = ((b j, false), (a j, true)) := Prod.ext (Prod.ext h5 hs) (Prod.ext h6 ht)
          rw [this, List.count_cons_self, List.count_cons]; omega
      · rw [List.count_cons_of_ne hij, List.count_cons, List.count_cons]; omega

/-- A step joins two orthogonal rays. -/
theorem step_orth {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {x : V → H}
    (hA : ∀ u w, A u w → ⟪x u, x w⟫_𝕜 = 0) (hab : ∀ i, ⟪x (a i), x (b i)⟫_𝕜 = 0) {l m : Lit V}
    (h : Step A a b l m) : ⟪x l.1, x m.1⟫_𝕜 = 0 := by
  rcases h with ⟨-, -, h⟩ | ⟨-, -, i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact hA _ _ h
  · rw [h1, h2]; exact hab i
  · rw [h1, h2]; exact inner_eq_zero_symm.1 (hab i)

/-! ### Shortest contradictions as two odd walks -/

/-- A shortest contradiction: two walks `l → not l → l`, each clause used at most twice. -/
theorem exists_two_walks [DecidableEq ι] {l₀ : Lit V} (h1 : ReflTransGen (Step A a b) l₀ (opp l₀))
    (h2 : ReflTransGen (Step A a b) (opp l₀) l₀) :
    ∃ l P Q, IsWalk (Step A a b) l P (opp l) ∧ IsWalk (Step A a b) (opp l) Q l ∧
      ∀ i, (labels a b (P ++ Q)).count i ≤ 2 := by
  classical
  obtain ⟨L, hL⟩ := exists_shortest h1 h2
  obtain ⟨⟨s, l, hw, hl, hl'⟩, -⟩ := id hL
  obtain ⟨L', hp, hw'⟩ := hw.rotate hl
  have hL' := hL.perm hp hw'
  rw [← (hp.map Prod.fst).mem_iff] at hl'
  obtain ⟨P, Q, rfl, hP, hQ, -, -⟩ := hw'.cut hl'
  refine ⟨l, P, Q, hP, hQ, fun i => ?_⟩
  have := (labels_count hw' i).trans (hL'.clause_le_two (a i) (b i))
  convert this

theorem odd_of_walk {l : Lit V} {P} (h : IsWalk (Step A a b) l P (opp l)) : Odd P.length := by
  have := walk_length h
  rcases hl : l.2 <;> simp [opp, hl] at this
  · exact ⟨(labels a b P).length - 1, by omega⟩
  · exact ⟨(labels a b P).length, by omega⟩

theorem three_le_of_walk (hA : ∀ u, ¬A u u) (hab : ∀ i, a i ≠ b i) {l : Lit V} {P}
    (h : IsWalk (Step A a b) l P (opp l)) : 3 ≤ P.length := by
  obtain ⟨n, hn⟩ := odd_of_walk h
  by_contra! h3
  have h1 : P.length = 1 := by omega
  obtain ⟨e, rfl⟩ := List.length_eq_one_iff.1 h1
  obtain ⟨h4, h5, h6⟩ := h
  have h6 : e.2 = opp l := h6
  rw [h4, h6] at h5
  rcases h5 with ⟨-, -, h⟩ | ⟨-, -, i, ⟨h7, h8⟩ | ⟨h7, h8⟩⟩
  · exact hA _ h
  · exact hab i (h7.symm.trans h8)
  · exact hab i (h8.symm.trans h7)

theorem sum_labels [Fintype ι] [DecidableEq ι] (Λ : List ι) (g : ι → ℝ) :
    (Λ.map g).sum = ∑ i, (Λ.count i : ℝ) * g i := by
  rw [Finset.sum_list_map_count]
  simp only [nsmul_eq_mul]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  rw [List.count_eq_zero_of_not_mem (by simpa using hi)]; simp

theorem length_labels [Fintype ι] [DecidableEq ι] (Λ : List ι) : Λ.length = ∑ i, Λ.count i := by
  have := List.sum_toFinset_count_eq_length Λ
  rw [← this]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  exact List.count_eq_zero_of_not_mem (by simpa using hi)

/-! ### The theorems -/

section Main
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- What clause `i` loses at `p`. -/
noncomputable def clauseLoss (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (x : V → H) (a b : ι → V) (p : H) (i : ι) : ℝ :=
  1 - sq 𝕜 p (x (a i)) - sq 𝕜 p (x (b i))

/-- The hypotheses on the rays: the forbidden pairs are symmetric and orthogonal, no ray is forbidden
with itself, the two options of a clause are different and orthogonal. -/
structure Fits (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (x : V → H) (A : V → V → Prop) (a b : ι → V) : Prop where
  symm : ∀ u w, A u w → A w u
  irrefl : ∀ u, ¬A u u
  orth : ∀ u w, A u w → ⟪x u, x w⟫_𝕜 = 0
  ne : ∀ i, a i ≠ b i
  options : ∀ i, ⟪x (a i), x (b i)⟫_𝕜 = 0

variable {x : V → H}

theorem clauseLoss_nonneg (hx : Fits 𝕜 x A a b) {p : H} (hp : p ≠ 0) (i : ι) :
    0 ≤ clauseLoss 𝕜 x a b p i := edge_nonneg hp (hx.options i)

theorem walk_estimate (hx : Fits 𝕜 x A a b) {p : H} (hp : p ≠ 0) {l : Lit V} {P}
    (h : IsWalk (Step A a b) l P (opp l)) :
    oddLoss P.length ≤ (P.map fun e => 1 - sq 𝕜 p (x e.1.1) - sq 𝕜 p (x e.2.1)).sum := by
  obtain ⟨w, w0, w1, w2, w3⟩ := h.toFun
  rw [w3]
  exact oddWalk (odd_of_walk h) (three_le_of_walk hx.irrefl hx.ne h) hp (fun i => x (w i).1)
    (by simp only [w0, w1, opp_fst]) (fun i hi => step_orth hx.orth hx.options (w2 i hi))

variable [Fintype ι]

/-- **The linear inequality** (math-model 003), with multiplicities that do not depend on `p`. -/
theorem linear (hx : Fits 𝕜 x A a b) (h : Contradictory A a b) :
    ∃ (m : ι → ℕ) (r s : ℕ), (∀ i, m i ≤ 2) ∧ Odd r ∧ Odd s ∧ 3 ≤ r ∧ 3 ≤ s ∧ r + s = 2 * ∑ i, m i ∧
      ∀ p : H, p ≠ 0 → oddLoss r + oddLoss s ≤ 2 * ∑ i, (m i : ℝ) * clauseLoss 𝕜 x a b p i := by
  classical
  obtain ⟨l₀, h1, h2⟩ := contradictory_cases hx.symm h
  obtain ⟨l, P, Q, hP, hQ, hc⟩ := exists_two_walks h1 h2
  have hQ' : IsWalk (Step A a b) (opp l) Q (opp (opp l)) := by rwa [opp_opp]
  have hw : IsWalk (Step A a b) l (P ++ Q) l := isWalk_append.2 ⟨_, hP, hQ⟩
  refine ⟨fun i => (labels a b (P ++ Q)).count i, P.length, Q.length, hc, odd_of_walk hP, odd_of_walk hQ',
    three_le_of_walk hx.irrefl hx.ne hP, three_le_of_walk hx.irrefl hx.ne hQ', ?_, fun p hp => ?_⟩
  · have := walk_length hw
    rw [← length_labels]
    rw [List.length_append] at this; omega
  · refine (add_le_add (walk_estimate hx hp hP) (walk_estimate hx hp hQ')).trans (le_of_eq ?_)
    rw [← List.sum_append, ← List.map_append, walk_loss hw fun v => sq 𝕜 p (x v), sum_labels]
    unfold clauseLoss; ring

/-- **Two choices per clause** (math-model 003), general form. -/
theorem frame_bound (hx : Fits 𝕜 x A a b) (h : Contradictory A a b) :
    2 ≤ Fintype.card ι ∧ ∀ p : H, p ≠ 0 → frameBound (Fintype.card ι) ≤ ∑ i, clauseLoss 𝕜 x a b p i := by
  obtain ⟨m, r, s, hm, hr, hs, hr3, hs3, hrs, h⟩ := linear hx h
  have h1 : ∑ i, m i ≤ 2 * Fintype.card ι := by
    refine (Finset.sum_le_card_nsmul _ _ 2 fun i _ => hm i).trans (le_of_eq ?_)
    rw [Finset.card_univ, smul_eq_mul, mul_comm]
  refine ⟨by omega, fun p hp => ?_⟩
  have h2 := frameBound_le hr hs hr3 hs3 (T := Fintype.card ι) (by omega)
  have h3 : ∑ i, (m i : ℝ) * clauseLoss 𝕜 x a b p i ≤ 2 * ∑ i, clauseLoss 𝕜 x a b p i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm i) (clauseLoss_nonneg hx hp i)
  linarith [h p hp]

/-- If `v` implies `not v`, the losses at `v` add up to at least 1/2. -/
theorem half_le (hx : Fits 𝕜 x A a b) {v : V} (hv : x v ≠ 0)
    (h : ReflTransGen (Step A a b) (v, true) (v, false)) :
    1 / 2 ≤ ∑ i, clauseLoss 𝕜 x a b (x v) i := by
  classical
  obtain ⟨L, hL, hc⟩ := exists_short_path h
  have h1 := walk_loss hL fun u => sq 𝕜 (x v) (x u)
  have h1' := walk_split hL (fun u => sq 𝕜 (x v) (x u)) id
  have h0 : 0 ≤ ((L.filter fun e => e.1.2).map fun e =>
      id (1 - sq 𝕜 (x v) (x e.1.1) - sq 𝕜 (x v) (x e.2.1))).sum := by
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact edge_nonneg hv (step_orth hx.orth hx.options (hL.rel e (List.mem_filter.1 he).1))
  have h2 : ∀ i, (labels a b L).count i ≤ 2 := by
    intro i
    have a1 := labels_count hL i
    have a2 := (count_edge_le L ((a i, false), (b i, true))).trans (hc _)
    have a3 := (count_edge_le L ((b i, false), (a i, true))).trans (hc _)
    refine le_trans (le_of_eq ?_) (a1.trans (add_le_add a2 a3))
    congr!
  simp only [id] at h1' h0
  rw [h1', sum_labels (labels a b L)] at h1
  have h3 : ∑ i, ((labels a b L).count i : ℝ) * clauseLoss 𝕜 x a b (x v) i ≤ 2 * ∑ i, clauseLoss 𝕜 x a b (x v) i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast h2 i) (clauseLoss_nonneg hx hv i)
  simp only [sq_self hv, ite_true] at h1
  unfold clauseLoss at h3 ⊢
  simp at h1
  simp only [one_div]
  linarith

/-- **The variant for a forced 0** (math-model 003), general form: at `p = x v`. -/
theorem frame_bound_forced (hx : Fits 𝕜 x A a b) {v : V} (hv : x v ≠ 0) (h : ForcesZero A a b v) :
    1 / 2 ≤ ∑ i, clauseLoss 𝕜 x a b (x v) i ∨
      (2 ≤ Fintype.card ι ∧ frameBound (Fintype.card ι) ≤ ∑ i, clauseLoss 𝕜 x a b (x v) i) := by
  rcases forces_cases hx.symm h with ⟨l, h1, h2⟩ | h1
  · refine Or.inr ?_
    have : Contradictory A a b := by
      intro c hc
      by_contra! hn
      have key : ∀ l m, Step A a b l m → (l.2 = true ↔ l.1 ∈ c) → (m.2 = true ↔ m.1 ∈ c) := by
        rintro l m (⟨h1, h2, h3⟩ | ⟨h1, h2, i, h3⟩) hl
        · simp only [h2, Bool.false_eq_true, false_iff]
          exact fun hm => hc _ (hl.1 h1) _ hm h3
        · simp only [h2, true_iff]
          have hl' : l.1 ∉ c := fun h => by simp [h1] at hl; exact hl h
          rcases h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
          · rw [h5]; exact hn i (h4 ▸ hl')
          · rw [h5]; by_contra h; exact hl' (h4 ▸ hn i h)
      have key' : ∀ l m, ReflTransGen (Step A a b) l m → (l.2 = true ↔ l.1 ∈ c) → (m.2 = true ↔ m.1 ∈ c) := by
        intro l m h hl
        induction h with
        | refl => exact hl
        | tail _ h ih => exact key _ _ h ih
      by_cases hl : l.2 = true ↔ l.1 ∈ c
      · have := key' _ _ h1 hl
        rcases h : l.2 <;> simp [opp, h] at this hl <;> tauto
      · have hl' : (opp l).2 = true ↔ (opp l).1 ∈ c := by
          rcases h : l.2 <;> simp [opp, h] at hl ⊢ <;> tauto
        exact hl (key' _ _ h2 hl')
    exact ⟨(frame_bound hx this).1, (frame_bound hx this).2 _ hv⟩
  · exact Or.inl (half_le hx hv h1)

end Main

end TwoChoices
