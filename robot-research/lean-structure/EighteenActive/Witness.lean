import EighteenActive.Cert
import EighteenActive.Statement

/-! # From the certificates of one graph to its selection (math-model 030c)

"One selection for all placements of a representative", with every interval test replaced by a certificate
that the kernel runs. -/

open scoped InnerProductSpace
open TriangleRules FifteenActive SeventeenActive

namespace EighteenActive

/-! ### Right angles as one number -/

/-- One more right angle. -/
def put (M i j : ℕ) : ℕ := M ||| (1 <<< (32 * i + j) ||| 1 <<< (32 * j + i))

lemma edge_put {M i j a b : ℕ} (hi : i < 32) (hj : j < 32) (_ : a < 32) (hb : b < 32)
    (h : edge (put M i j) a b = true) : edge M a b = true ∨ a = i ∧ b = j ∨ a = j ∧ b = i := by
  rw [edge_eq] at h ⊢
  unfold put at h
  rw [Nat.testBit_or, Nat.testBit_or, Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow,
    Nat.testBit_two_pow] at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))

lemma Model.put {M i j : ℕ} {w : ℕ → E} (hw : Model M w) (hi : i < 32) (hj : j < 32)
    (h : ⟪w i, w j⟫_ℝ = 0) : Model (put M i j) w :=
  ⟨hw.ne, fun a ha b hb hab => by
    rcases edge_put hi hj ha hb hab with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hw.orth a ha b hb h1, h, symm0 h]⟩

/-- All pairs of labels below 17. -/
def pairs17 : List (ℕ × ℕ) := (List.range 17).flatMap fun i => (List.range 17).map fun j => (i, j)

lemma mem_pairs17 {i j : ℕ} (hi : i < 17) (hj : j < 17) : (i, j) ∈ pairs17 := by
  simp [pairs17, hi, hj]

/-- The right angles of a graph `g` of the list: rays 0 to 16, the third rays 17, 18, ... of the pairs
kept, and the state 29. -/
def base (g : Case) : ℕ :=
  (List.range g.k).foldl (fun M i => put (put (put M (17 + i) (2 * i)) (17 + i) (2 * i + 1)) (17 + i) 29)
    (pairs17.foldl (fun M q => bif bit g.rows q.1 q.2 then put M q.1 q.2 else M) 0)

lemma foldl_model {α : Type} {w : ℕ → E} (f : ℕ → α → ℕ) (l : List α)
    (h : ∀ a ∈ l, ∀ M, Model M w → Model (f M a) w) : ∀ M, Model M w → Model (l.foldl f M) w := by
  induction l with
  | nil => exact fun M hM => hM
  | cons a l ih =>
    exact fun M hM => ih (fun a' ha' => h a' (List.mem_cons_of_mem _ ha')) _ (h a List.mem_cons_self M hM)

/-! ### Rays, horizontal perpendiculars, third rays -/

/-- A line in a conflict: a ray of the graph; the horizontal perpendicular of a ray; the third ray of a
pair. -/
inductive Obj where
  | ray (a : ℕ)
  | hor (a : ℕ)
  | nor (b d : ℕ)

/-- The label: a third ray that is already there keeps its label, otherwise `s`. -/
def Obj.label (k s : ℕ) : Obj → ℕ
  | ray a => a
  | hor a => bif Nat.blt a (2 * k) then 17 + a / 2 else s
  | nor b d => bif Nat.blt b (2 * k) && Nat.blt d (2 * k) then 17 + b / 2 else s

/-- The right angles that the line brings. -/
def Obj.add (k s : ℕ) (M : ℕ) : Obj → ℕ
  | ray _ => M
  | hor a => put (put M s a) s 29
  | nor b d => bif Nat.blt b (2 * k) && Nat.blt d (2 * k) then M else
      put (put (put (put M b d) s b) s d) s 29

/-- The right angles when the two lines are at a right angle. -/
def meet (k M : ℕ) (o o' : Obj) : ℕ :=
  put (o'.add k 31 (o.add k 30 M)) (o.label k 30) (o'.label k 31)

/-! ### What is checked for one graph -/

/-- `b` and `d` lie in a common triangle of `g`. -/
def inTri (g : Case) (b d : ℕ) : Bool :=
  (List.range 17).any fun e => bit g.rows b e && bit g.rows d e

/-- The members of the selection in order. -/
def sel (g : Case) : List ℕ := (List.range 17).filter fun a => decide (a ∈ g.chosen)

/-- The pairs outside the selection. -/
def outer (g : Case) (P : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  P.filter fun q => !decide (q.1 ∈ g.chosen) && !decide (q.2 ∈ g.chosen)

/-- Pairs that do not span the state. -/
def need0 (g : Case) (P : List (ℕ × ℕ)) (M : ℕ) : List ℕ :=
  (pairs17.filter fun q => Nat.ble (2 * g.k) q.1 && Nat.blt q.1 q.2 && !P.contains q &&
    !inTri g q.1 q.2).map fun q => (Obj.nor q.1 q.2).add g.k 30 M
/-- Two rays of the selection. -/
def need1 (g : Case) (M : ℕ) : List ℕ :=
  (sel g).flatMap fun a => ((sel g).filter fun b => Nat.blt a b).map fun b => meet g.k M (.ray a) (.ray b)
/-- The horizontal perpendiculars of two rays of the selection. -/
def need2 (g : Case) (M : ℕ) : List ℕ :=
  (sel g).flatMap fun a => ((sel g).filter fun b => Nat.blt a b).map fun b => meet g.k M (.hor a) (.hor b)
/-- The third ray of a pair outside and a ray of the selection. -/
def need3 (g : Case) (P : List (ℕ × ℕ)) (M : ℕ) : List ℕ :=
  (sel g).flatMap fun a => (outer g P).map fun q => meet g.k M (.nor q.1 q.2) (.ray a)
/-- The third rays of two pairs outside. -/
def need4 (g : Case) (P : List (ℕ × ℕ)) (M : ℕ) : List ℕ :=
  (outer g P).flatMap fun q => ((outer g P).filter fun q' => Nat.blt q.1 q'.1 && !Nat.beq q.2 q'.1 &&
    !Nat.beq q.2 q'.2).map fun q' => meet g.k M (.nor q.1 q.2) (.nor q'.1 q'.2)

/-- The steps packed in one number, 96 bits each, at most 64 of them, before the steps `rest`. -/
def unpack (n : ℕ) (rest : List ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => rest)
    (fun _ ih m => bif Nat.beq m 0 then rest else Nat.mod m 79228162514264337593543950336 ::
      ih (Nat.div m 79228162514264337593543950336)) 64 n

/-- A certificate from its packed form.  (Nothing has to be proved about it: `run_sound` is about every
list.) -/
def steps (C : List ℕ) : List ℕ := List.rec (motive := fun _ => List ℕ) [] (fun n _ ih => unpack n ih) C

/-- One certificate for each entry. -/
def allRun : List ℕ → List (List ℕ) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | M :: Ms, C :: Cs => run M (steps C) 0 [] && allRun Ms Cs

/-- No vectors have the right angles of any number of the list. -/
def Ref (l : List ℕ) : Prop := ∀ M ∈ l, ∀ w, Model M w → False

lemma ref_run : ∀ {Ms : List ℕ} {Cs : List (List ℕ)}, allRun Ms Cs = true → Ref Ms
  | [], _, _, _, h => by cases h
  | _ :: _, [], h, _, _ => by simp [allRun] at h
  | M :: Ms, C :: Cs, h, M', hM => by
    simp only [allRun, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hM with rfl | hM
    · exact fun w hw => (dead_run h.1).no_model hw
    · exact ref_run h.2 M' hM

lemma ref_one {M : ℕ} (h : Dead M 0 []) : Ref [M] := fun M' hM w hw => by
  rw [List.mem_singleton] at hM; subst hM; exact h.no_model hw

lemma Ref.append {l l' : List ℕ} (h : Ref l) (h' : Ref l') : Ref (l ++ l') := fun M hM =>
  (List.mem_append.1 hM).elim (h M) (h' M)

/-- The list of conflicts is the list `l'` for which there are certificates. -/
lemma ref_list {l l' : List ℕ} (h : Ref l') (e : same l l' = true) : Ref l := same_eq e ▸ h

/-- The conditions without intervals.  `P`: the pairs that may span the state. -/
def small (g : Case) (P : List (ℕ × ℕ)) : Bool :=
  Nat.ble (2 * g.k) 17 &&
  ((List.range g.k).all fun i => bit g.rows (2 * i) (2 * i + 1) && P.contains (2 * i, 2 * i + 1)) &&
  (P.all fun q => Nat.blt q.1 q.2 && Nat.blt q.2 17 &&
    (Nat.ble (2 * g.k) q.2 || (Nat.beq (q.1 % 2) 0 && Nat.beq q.2 (q.1 + 1)))) &&
  pairs17.all fun q => !bit g.rows q.1 q.2 || decide (q.1 ∈ g.chosen) || decide (q.2 ∈ g.chosen) ||
    (List.range 17).all fun m => !bit g.rows q.1 m || !bit g.rows q.2 m || decide (m ∈ g.chosen)

/-! ### Soundness -/

/-- Two directions have a common perpendicular. -/
lemma exists_perp (a b : E) : ∃ u : E, u ≠ 0 ∧ ⟪u, a⟫_ℝ = 0 ∧ ⟪u, b⟫_ℝ = 0 := by
  have h1 : (Submodule.span ℝ {a, b})ᗮ ≠ ⊥ := by
    intro h2
    have h3 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {a, b})
    have h4 : Module.finrank ℝ (Submodule.span ℝ {a, b}) ≤ 2 := by
      classical
      have := finrank_span_finset_le_card (R := ℝ) ({a, b} : Finset E)
      rw [Finset.coe_pair] at this
      exact this.trans Finset.card_le_two
    rw [h2, finrank_bot, finrank_euclideanSpace] at h3
    simp at h3; omega
  obtain ⟨u, hu, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  exact ⟨u, h0, Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (by simp)) hu,
    Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (by simp)) hu⟩

/-- The vectors of the labels. -/
noncomputable def vec (z : ℕ → E) (p : E) (n : ℕ → E) (u u' : E) (i : ℕ) : E :=
  if i < 17 then z i else if i = 29 then p else if i = 30 then u else if i = 31 then u' else n i

section
variable {g : Case} {z : ℕ → E} {p : E}

/-- `u` is the line `o`, for a line that is not a ray of the graph. -/
def Obj.Is (z : ℕ → E) (p : E) : Obj → E → Prop
  | ray _, _ => True
  | hor a, u => ⟪u, z a⟫_ℝ = 0 ∧ ⟪u, p⟫_ℝ = 0
  | nor b d, u => ⟪z b, z d⟫_ℝ = 0 ∧ ⟪u, z b⟫_ℝ = 0 ∧ ⟪u, z d⟫_ℝ = 0 ∧ ⟪u, p⟫_ℝ = 0

/-- The direction of `o`. -/
def Obj.val (z : ℕ → E) : Obj → E → E
  | ray a, _ => z a
  | _, u => u

/-- The labels of `o` are rays of the graph; a pair of two kept rays is a pair kept. -/
def Obj.Ok (k : ℕ) : Obj → Prop
  | ray a => a < 17
  | hor a => a < 17
  | nor b d => b < 17 ∧ d < 17 ∧ (b < 2 * k → d < 2 * k → b % 2 = 0 ∧ d = b + 1)

/-- The third rays of the pairs kept. -/
structure Thirds (g : Case) (z : ℕ → E) (p : E) (n : ℕ → E) : Prop where
  ne : ∀ i, n i ≠ 0
  perp : ∀ i < g.k, ⟪n (17 + i), z (2 * i)⟫_ℝ = 0 ∧ ⟪n (17 + i), z (2 * i + 1)⟫_ℝ = 0 ∧
    ⟪n (17 + i), p⟫_ℝ = 0

variable {n : ℕ → E} {u u' : E}

lemma vec_ray {i : ℕ} (h : i < 17) : vec z p n u u' i = z i := by simp [vec, h]
lemma vec_29 : vec z p n u u' 29 = p := by simp [vec]
lemma vec_30 : vec z p n u u' 30 = u := by simp [vec]
lemma vec_31 : vec z p n u u' 31 = u' := by simp [vec]
lemma vec_n {i : ℕ} (h : i < 9) : vec z p n u u' (17 + i) = n (17 + i) := by
  unfold vec; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

lemma vec_ne (hP : Placement17 g z p) (hn : Thirds g z p n) (hu : u ≠ 0) (hu' : u' ≠ 0) (i : ℕ) :
    vec z p n u u' i ≠ 0 := by
  unfold vec; split_ifs with h1
  exacts [hP.ne_zero i h1, hP.state, hu, hu', hn.ne i]

lemma base_model (hP : Placement17 g z p) (hk : 2 * g.k ≤ 17) (hn : Thirds g z p n) (hu : u ≠ 0)
    (hu' : u' ≠ 0) : Model (base g) (vec z p n u u') := by
  refine foldl_model _ _ (fun i hi M hM => ?_) _ (foldl_model _ _ (fun q hq M hM => ?_) _
    ⟨vec_ne hP hn hu hu', fun i _ j _ h => by simp [edge_eq] at h⟩)
  · have hi := List.mem_range.1 hi
    obtain ⟨h1, h2, h3⟩ := hn.perp i hi
    refine ((hM.put (by omega) (by omega) ?_).put (by omega) (by omega) ?_).put (by omega) (by omega) ?_
    · rw [vec_n (by omega), vec_ray (by omega)]; exact h1
    · rw [vec_n (by omega), vec_ray (by omega)]; exact h2
    · rw [vec_n (by omega), vec_29]; exact h3
  · have hq : q.1 < 17 ∧ q.2 < 17 := by
      simp only [pairs17, List.mem_flatMap, List.mem_map, List.mem_range] at hq
      obtain ⟨i, hi, j, hj, rfl⟩ := hq; exact ⟨hi, hj⟩
    rw [cond_eq_ite]; split_ifs with h
    · refine hM.put (by omega) (by omega) ?_
      rw [vec_ray hq.1, vec_ray hq.2]; exact hP.orth _ hq.1 _ hq.2 h
    · exact hM

/-- A line in the plane at a right angle to `p` and to a ray is unique. -/
lemma hor_dir (hP : Placement17 g z p) {a : ℕ} (ha : a < 17) {v w : E} (hv : v ≠ 0) (hw : w ≠ 0)
    (h1 : ⟪v, z a⟫_ℝ = 0) (h2 : ⟪v, p⟫_ℝ = 0) (h3 : ⟪w, z a⟫_ℝ = 0) (h4 : ⟪w, p⟫_ℝ = 0) : Dir v w :=
  dir_perp' hP.state (hP.active a ha).2 hv hw h1 h2 h3 h4

lemma Thirds.at (hn : Thirds g z p n) {a : ℕ} (ha : a < 2 * g.k) :
    ⟪n (17 + a / 2), z a⟫_ℝ = 0 ∧ ⟪n (17 + a / 2), p⟫_ℝ = 0 := by
  obtain ⟨h1, h2, h3⟩ := hn.perp (a / 2) (by omega)
  rcases Nat.mod_two_eq_zero_or_one a with h | h
  · rw [show 2 * (a / 2) = a by omega] at h1; exact ⟨h1, h3⟩
  · rw [show 2 * (a / 2) + 1 = a by omega] at h2; exact ⟨h2, h3⟩

variable {s : ℕ}

/-- The right angles that a line brings are there. -/
lemma add_model (hs : s < 32) {o : Obj} (ho : o.Ok g.k)
    {v : E} (hv : vec z p n u u' s = v) (h : o.Is z p v) {M : ℕ} (hM : Model M (vec z p n u u')) :
    Model (o.add g.k s M) (vec z p n u u') := by
  cases o with
  | ray a => exact hM
  | hor a =>
    have ha : a < 17 := ho
    refine (hM.put hs (by omega) ?_).put hs (by norm_num) ?_
    · rw [hv, vec_ray ha]; exact h.1
    · rw [hv, vec_29]; exact h.2
  | nor b d =>
    obtain ⟨hb, hd, -⟩ := ho
    unfold Obj.add; dsimp only
    rw [cond_eq_ite]; split_ifs
    · exact hM
    · refine (((hM.put (by omega) (by omega) ?_).put hs (by omega) ?_).put hs (by omega) ?_).put hs (by norm_num) ?_
      · rw [vec_ray hb, vec_ray hd]; exact h.1
      · rw [hv, vec_ray hb]; exact h.2.1
      · rw [hv, vec_ray hd]; exact h.2.2.1
      · rw [hv, vec_29]; exact h.2.2.2

/-- The label of a line has its direction. -/
lemma label_dir (hP : Placement17 g z p) (hk : 2 * g.k ≤ 17) (hn : Thirds g z p n) {o : Obj}
    (ho : o.Ok g.k) {v : E} (hv : vec z p n u u' s = v) (hv0 : v ≠ 0) (h : o.Is z p v) :
    Dir (o.val z v) (vec z p n u u' (o.label g.k s)) := by
  cases o with
  | ray a => rw [show Obj.label g.k s (.ray a) = a from rfl, vec_ray ho]; exact Dir.refl _
  | hor a =>
    unfold Obj.label Obj.val; dsimp only
    rw [cond_eq_ite]; split_ifs with h1
    · have h1 : a < 2 * g.k := by simpa only [Nat.blt_eq] using h1
      rw [vec_n (by omega)]
      exact hor_dir hP ho hv0 (hn.ne _) h.1 h.2 (hn.at h1).1 (hn.at h1).2
    · rw [hv]; exact Dir.refl _
  | nor b d =>
    unfold Obj.label Obj.val; dsimp only
    rw [cond_eq_ite]; split_ifs with h1
    · have h1 : b < 2 * g.k ∧ d < 2 * g.k := by simpa only [Bool.and_eq_true, Nat.blt_eq] using h1
      rw [vec_n (by omega)]
      exact hor_dir hP ho.1 hv0 (hn.ne _) h.2.1 h.2.2.2 (hn.at h1.1).1 (hn.at h1.1).2
    · rw [hv]; exact Dir.refl _

lemma label_lt (hk : 2 * g.k ≤ 17) (hs : s < 32) {o : Obj} (ho : o.Ok g.k) : o.label g.k s < 32 := by
  cases o with
  | ray a => exact lt_trans ho (by norm_num)
  | hor a =>
    unfold Obj.label; dsimp only; rw [cond_eq_ite]; split_ifs with h1
    · have h1 : a < 2 * g.k := by simpa only [Nat.blt_eq] using h1
      omega
    · exact hs
  | nor b d =>
    unfold Obj.label; dsimp only; rw [cond_eq_ite]; split_ifs with h1
    · have h1 : b < 2 * g.k ∧ d < 2 * g.k := by simpa only [Bool.and_eq_true, Nat.blt_eq] using h1
      omega
    · exact hs

/-- **A certificate excludes a conflict.** -/
lemma no_meet (hP : Placement17 g z p) (hk : 2 * g.k ≤ 17) (hn : Thirds g z p n) {o o' : Obj}
    (ho : o.Ok g.k) (ho' : o'.Ok g.k) (h : ∀ w, Model (meet g.k (base g) o o') w → False)
    (hu : u ≠ 0) (hu' : u' ≠ 0) (h1 : o.Is z p u) (h2 : o'.Is z p u') :
    ⟪o.val z u, o'.val z u'⟫_ℝ ≠ 0 := fun h0 => by
  refine h _ ((add_model (by norm_num) ho' vec_31 h2 (add_model (by norm_num) ho vec_30 h1
    (base_model hP hk hn hu hu'))).put (label_lt hk (by norm_num) ho) (label_lt hk (by norm_num) ho') ?_)
  exact ((label_dir hP hk hn ho vec_30 hu h1).inner (label_dir hP hk hn ho' vec_31 hu' h2)).1 h0

/-- **The checks give the selection.**  `P`: the pairs that may span the state; `M`: the right angles;
`c0` to `c4`: the kinds of conflict, by certificates. -/
theorem selection_of {P : List (ℕ × ℕ)} {M : ℕ}
    (hM : Nat.beq M (base g) = true) (hsm : small g P = true) (c0 : Ref (need0 g P M))
    (c1 : Ref (need1 g M)) (c2 : Ref (need2 g M))
    (c3 : Ref (need3 g P M)) (c4 : Ref (need4 g P M)) (hP : Placement17 g z p) :
    Selection (fun i : Fin 17 => z i) p {i | (i : ℕ) ∈ g.chosen} := by
  obtain rfl : M = base g := by simpa only [Nat.beq_eq] using hM
  simp only [small, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, List.mem_range, Nat.blt_eq,
    Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem, Bool.not_eq_true', decide_eq_true_eq] at hsm
  obtain ⟨⟨⟨hk, hkept⟩, hPP⟩, hhit⟩ := hsm
  -- the third rays
  have ex : ∀ i, ∃ m : E, m ≠ 0 ∧ (i < g.k → ⟪m, z (2 * i)⟫_ℝ = 0 ∧ ⟪m, z (2 * i + 1)⟫_ℝ = 0 ∧ ⟪m, p⟫_ℝ = 0) := by
    intro i
    obtain ⟨m, h0, h1, h2⟩ := exists_perp (z (2 * i)) (z (2 * i + 1))
    refine ⟨m, h0, fun hi => ⟨h1, h2, ?_⟩⟩
    obtain ⟨r, s, e⟩ := Submodule.mem_span_pair.1 (hP.spans i hi)
    rw [← e, inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, h2]; simp
  choose m hm0 hm using ex
  have hn : Thirds g z p (fun i => m (i - 17)) :=
    ⟨fun i => hm0 _, fun i hi => by simpa using hm i hi⟩
  have sel_mem : ∀ {a}, a < 17 → a ∈ g.chosen → a ∈ sel g := fun h1 h2 => by simp [sel, h1, h2]
  -- which pairs may span the state
  have ordered : ∀ b < 17, ∀ d < 17, b < d → SpanPair z p b d → (b, d) ∈ P := by
    intro b hb d hd hbd hs
    obtain ⟨u, hu, ub, ud⟩ := exists_perp (z b) (z d)
    have up := hs.hor ub ud
    -- a kept ray spans the state with one other ray only
    have uniq : ∀ a c, a < 17 → c < 17 → ⟪z a, z c⟫_ℝ = 0 → ⟪u, z a⟫_ℝ = 0 → ⟪u, z c⟫_ℝ = 0 →
        ∀ i < g.k, ∀ a', a' < 17 → (a = 2 * i ∧ a' = 2 * i + 1 ∨ a = 2 * i + 1 ∧ a' = 2 * i) → c = a' := by
      intro a c ha hc hac ua uc i hi a' ha' hh
      obtain ⟨h1, h2, h3⟩ := hm i hi
      have ho := hP.orth _ (by omega) _ (by omega) (hkept i hi).1
      have q : ⟪z a, z a'⟫_ℝ = 0 ∧ ⟪m i, z a⟫_ℝ = 0 ∧ ⟪m i, z a'⟫_ℝ = 0 := by
        rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨ho, h1, h2⟩, ⟨symm0 ho, h2, h1⟩]
      have du : Dir u (m i) := hor_dir hP ha hu (hm0 i) ua up q.2.1 h3
      have dd : Dir (z c) (z a') := dir_perp (a := z a) (b := u) (hP.ne_zero a ha) hu (symm0 ua)
        (hP.ne_zero c hc) (hP.ne_zero a' ha') (symm0 hac) (symm0 uc) (symm0 q.1)
        ((du.inner (Dir.refl (z a'))).2 q.2.2 |> symm0)
      by_contra hne
      obtain ⟨r, -, e⟩ := dd
      exact hP.not_parallel a' ha' c hc (Ne.symm hne) r e
    by_cases hb2 : b < 2 * g.k
    · have hi : b / 2 < g.k := by omega
      rcases Nat.mod_two_eq_zero_or_one b with h | h
      · have := uniq b d hb hd hs.2.2.1 ub ud (b / 2) hi (b + 1) (by omega) (by omega)
        have h2 := (hkept (b / 2) hi).2
        rw [show 2 * (b / 2) = b by omega] at h2
        rw [this]; exact h2
      · have := uniq b d hb hd hs.2.2.1 ub ud (b / 2) hi (b - 1) (by omega) (by omega)
        omega
    · by_contra hnP
      by_cases ht : inTri g b d = true
      · simp only [inTri, List.any_eq_true, List.mem_range, Bool.and_eq_true] at ht
        obtain ⟨e, he, h1, h2⟩ := ht
        exact (hP.active e he).1 (hs.hor (symm0 (hP.orth _ hb _ he h1)) (symm0 (hP.orth _ hd _ he h2)))
      · have hC := c0 ((Obj.nor b d).add g.k 30 (base g)) (List.mem_map.2
          ⟨(b, d), List.mem_filter.2 ⟨mem_pairs17 hb hd, by
            simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Bool.not_eq_true', Bool.eq_false_iff,
              Ne, List.contains_iff_mem]
            exact ⟨⟨⟨by omega, hbd⟩, hnP⟩, ht⟩⟩, rfl⟩)
        exact hC _ (add_model (g := g) (o := .nor b d) (z := z) (p := p) (n := fun i => m (i - 17)) (u := u) (u' := u)
          (by norm_num) ⟨hb, hd, fun h => absurd h hb2⟩ vec_30 ⟨hs.2.2.1, ub, ud, up⟩
          (base_model hP hk hn hu hu))
  have outer_mem : ∀ {b d}, (b, d) ∈ P → b ∉ g.chosen → d ∉ g.chosen → (b, d) ∈ outer g P :=
    fun h1 h2 h3 => List.mem_filter.2 ⟨h1, by simp [h2, h3]⟩
  have okP : ∀ {b d}, (b, d) ∈ P → (Obj.nor b d).Ok g.k := fun {b d} h => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hPP _ h
    have h1 : b < d := h1
    have h2 : d < 17 := h2
    refine ⟨h1.trans h2, h2, fun _ h4 => ?_⟩
    rcases h3 with h3 | h3
    · have h3 : 2 * g.k ≤ d := h3
      omega
    · exact h3
  -- the pair in the order of the list, and the angles of its third ray
  have norm : ∀ b d : Fin 17, SpanPair (fun i : Fin 17 => z i) p b d → (b : ℕ) ∉ g.chosen →
      (d : ℕ) ∉ g.chosen → ∀ u : E, ⟪u, z b⟫_ℝ = 0 → ⟪u, z d⟫_ℝ = 0 →
      ∃ b' d' : ℕ, (b' = b ∧ d' = d ∨ b' = d ∧ d' = b) ∧ (b', d') ∈ outer g P ∧
        (Obj.nor b' d').Ok g.k ∧ (Obj.nor b' d').Is z p u := by
    intro b d hs hb hd u ub ud
    have hs' : SpanPair z p (b : ℕ) (d : ℕ) := hs
    rcases lt_trichotomy (b : ℕ) (d : ℕ) with h | h | h
    · have := ordered b b.2 d d.2 h hs'
      exact ⟨b, d, Or.inl ⟨rfl, rfl⟩, outer_mem this hb hd, okP this, hs'.2.2.1, ub, ud, hs'.hor ub ud⟩
    · exact absurd (h ▸ hs'.2.2.1 : ⟪z b, z b⟫_ℝ = 0) (inner_self_ne_zero.2 (hP.ne_zero b b.2))
    · have := ordered d d.2 b b.2 h hs'.symm
      exact ⟨d, b, Or.inr ⟨rfl, rfl⟩, outer_mem this hd hb, okP this, symm0 hs'.2.2.1, ud, ub, hs'.hor ub ud⟩
  refine ⟨fun a _ => hP.active a a.2, ?_, ?_, ?_, ?_, ?_⟩
  · rintro t ⟨h3, ho⟩ -
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h3
    have v : ∀ {i j : Fin 17}, i ≠ j → (i : ℕ) ≠ j := fun h e => h (Fin.ext e)
    obtain ⟨h1, h2, h4⟩ := hP.triple a a.2 b b.2 c c.2 (v hab) (v hac) (v hbc)
      (ho a (by simp) b (by simp) hab) (ho a (by simp) c (by simp) hac) (ho b (by simp) c (by simp) hbc)
    rcases hhit _ (mem_pairs17 a.2 b.2) with ((h | h) | h) | h
    · dsimp only at h; rw [h1] at h; cases h
    · exact ⟨a, by simp, h⟩
    · exact ⟨b, by simp, h⟩
    · rcases h c c.2 with (h | h) | h
      · dsimp only at h; rw [h2] at h; cases h
      · dsimp only at h; rw [h4] at h; cases h
      · exact ⟨c, by simp, h⟩
  · have key : ∀ a b : Fin 17, (a : ℕ) ∈ g.chosen → (b : ℕ) ∈ g.chosen → (a : ℕ) < b → ⟪z a, z b⟫_ℝ ≠ 0 := by
      intro a b ha hb hab
      have hC := c1 (meet g.k (base g) (.ray a) (.ray b)) (List.mem_flatMap.2
        ⟨a, sel_mem a.2 ha, List.mem_map.2 ⟨b, List.mem_filter.2 ⟨sel_mem b.2 hb, by
          simpa only [Nat.blt_eq] using hab⟩, rfl⟩⟩)
      exact no_meet (u := p) (u' := p) hP hk hn (o := .ray a) (o' := .ray b) a.2 b.2 hC hP.state hP.state
        trivial trivial
    intro a ha b hb hab h
    rcases lt_or_gt_of_ne (fun e => hab (Fin.ext e) : (a : ℕ) ≠ b) with h1 | h1
    · exact key a b ha hb h1 h
    · exact key b a hb ha h1 (symm0 h)
  · have key : ∀ a b : Fin 17, (a : ℕ) ∈ g.chosen → (b : ℕ) ∈ g.chosen → (a : ℕ) < b → ∀ u k : E, u ≠ 0 →
        k ≠ 0 → ⟪u, p⟫_ℝ = 0 → ⟪k, p⟫_ℝ = 0 → ⟪u, z a⟫_ℝ = 0 → ⟪k, z b⟫_ℝ = 0 → ⟪u, k⟫_ℝ ≠ 0 := by
      intro a b ha hb hab u k hu hk' up kp ua kb
      have hC := c2 (meet g.k (base g) (.hor a) (.hor b)) (List.mem_flatMap.2
        ⟨a, sel_mem a.2 ha, List.mem_map.2 ⟨b, List.mem_filter.2 ⟨sel_mem b.2 hb, by
          simpa only [Nat.blt_eq] using hab⟩, rfl⟩⟩)
      exact no_meet hP hk hn (o := .hor a) (o' := .hor b) a.2 b.2 hC hu hk' ⟨ua, up⟩ ⟨kb, kp⟩
    intro a ha b hb hab u k hu hk' up kp ua kb h
    rcases lt_or_gt_of_ne (fun e => hab (Fin.ext e) : (a : ℕ) ≠ b) with h1 | h1
    · exact key a b ha hb h1 u k hu hk' up kp ua kb h
    · exact key b a hb ha h1 k u hk' hu kp up kb ua (symm0 h)
  · intro a ha b d hs hb hd u hu ub ud
    obtain ⟨b', d', -, hO, hok, hI⟩ := norm b d hs hb hd u ub ud
    have hC := c3 (meet g.k (base g) (.nor b' d') (.ray a)) (List.mem_flatMap.2
      ⟨a, sel_mem a.2 ha, List.mem_map.2 ⟨(b', d'), hO, rfl⟩⟩)
    exact no_meet (u' := p) hP hk hn (o := .nor b' d') (o' := .ray a) hok a.2 hC hu hP.state hI trivial
  · intro b d b' d' hs hs' hb hd hb' hd' n1 n2 n3 n4 u k hu hk' ub ud kb kd
    obtain ⟨e, f, hef, hO, hok, hI⟩ := norm b d hs hb hd u ub ud
    obtain ⟨e', f', hef', hO', hok', hI'⟩ := norm b' d' hs' hb' hd' k kb kd
    have v : ∀ {i j : Fin 17}, i ≠ j → (i : ℕ) ≠ j := fun h e => h (Fin.ext e)
    have n1 := v n1; have n2 := v n2; have n3 := v n3; have n4 := v n4
    have d1 : e ≠ e' ∧ e ≠ f' ∧ f ≠ e' ∧ f ≠ f' := by omega
    rcases lt_or_gt_of_ne d1.1 with h1 | h1
    · have hC := c4 (meet g.k (base g) (.nor e f) (.nor e' f')) (List.mem_flatMap.2
        ⟨(e, f), hO, List.mem_map.2 ⟨(e', f'), List.mem_filter.2 ⟨hO', by
          simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', Bool.eq_false_iff, Ne, Nat.beq_eq]
          exact ⟨⟨h1, d1.2.2.1⟩, d1.2.2.2⟩⟩, rfl⟩⟩)
      exact no_meet hP hk hn (o := .nor e f) (o' := .nor e' f') hok hok' hC hu hk' hI hI'
    · have hC := c4 (meet g.k (base g) (.nor e' f') (.nor e f)) (List.mem_flatMap.2
        ⟨(e', f'), hO', List.mem_map.2 ⟨(e, f), List.mem_filter.2 ⟨hO, by
          simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', Bool.eq_false_iff, Ne, Nat.beq_eq]
          exact ⟨⟨h1, fun h => d1.2.1 h.symm⟩, fun h => d1.2.2.2 h.symm⟩⟩, rfl⟩⟩)
      exact fun h => no_meet hP hk hn (o := .nor e' f') (o' := .nor e f) hok' hok hC hk' hu hI' hI (symm0 h)

end

end EighteenActive
