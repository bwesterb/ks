import CaseTrees.Bits

/-! # States, steps and covering: soundness -/

namespace CaseTrees

attribute [local irreducible] ones full tops meet tb part

theorem add_eq (a b : ℕ) : a +. b = a + b := rfl
theorem bif_some {α : Type} {b : Bool} {x : Option α} {y : α} (h : (bif b then x else none) = some y) : b = true ∧ x = some y := by cases b <;> simp_all
theorem dist_iff {a b : ℕ} : dist a b = true ↔ a ≠ b := by unfold dist; cases h : (a =. b) <;> simp_all [beq_iff, beq_false]

section
variable {P : Pat} {W : Type} [Fintype W] {C : Conf P W} {S T : State} {g : ℕ → W}

theorem Fits.card (h : Fits C S g) : S.o.length ≤ Fintype.card W := by
  have := Fintype.card_le_of_injective (fun i : Fin S.o.length => g i) fun i j e => Fin.ext (h.inj i j i.2 j.2 e)
  simpa using this

theorem upd_length : ∀ (l : List ℕ) (i v : ℕ), (upd l i v).length = l.length
  | [], _, _ => rfl
  | _ :: l, 0, v => rfl
  | a :: l, i + 1, v => by simp [upd, upd_length l i v]
theorem upd_getD : ∀ (l : List ℕ) (i v j : ℕ), i < l.length → (upd l i v).getD j 0 = if j = i then v else l.getD j 0
  | [], _, _, _, h => by simp at h
  | _ :: l, 0, v, j, _ => by cases j <;> simp [upd]
  | a :: l, i + 1, v, j, h => by
    cases j with
    | zero => simp [upd]
    | succ j => simpa [upd] using upd_getD l i v j (by simpa using h)

theorem restrict_good (h : Fits C S g) {i m : ℕ} (hi : i < S.o.length) (hm : m TB C.kind (g i) = true) : ∃ T, restrict S i m = some T ∧ Fits C T g ∧ T.o.length = S.o.length := by
  have b : (S.o.getD i 0 &. m) TB C.kind (g i) = true := by rw [tb_and, h.o i hi, hm]; rfl
  refine ⟨{ S with o := upd S.o i (S.o.getD i 0 &. m) }, ?_, ⟨?_, ?_, ?_, ?_, by simp only [upd_length]; exact h.M⟩, upd_length _ _ _⟩
  · simp only [restrict, fo_eq, ne_zero_of_tb b, cond_false]
  · intro a b ha hb; simp only [upd_length] at ha hb; exact h.inj a b ha hb
  · intro j hj
    simp only [upd_length] at hj
    simp only [upd_getD _ _ _ _ hi]
    split_ifs with e
    · rw [e]; exact b
    · exact h.o j hj
  · intro a b hb; simp only [upd_length]; exact h.e1 a b hb
  · intro a b hb; simp only [upd_length]; exact h.e0 a b hb

theorem bit2_tb {i j a b : ℕ} (hi : i < 8) (hj : j < 8) (hb : b < 8) (h : bit2 i j TB (8 * a + b) = true) : a = i ∧ b = j ∨ a = j ∧ b = i := by
  unfold bit2 at h
  rw [tb_or, tb_pow, tb_pow, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h
  simp only [mul_eq, add_eq] at h; omega

theorem adj_good (h : Fits C S g) (c8 : Fintype.card W ≤ 8) {i j : ℕ} (hi : i < S.o.length) (hj : j < S.o.length) (hH : C.H (g i) (g j)) :
    ∃ T, adj S i j = some T ∧ Fits C T g ∧ T.o.length = S.o.length := by
  have k := h.card
  have n : S.e0 TB (8 *. i +. j) = false := by by_contra x; exact (h.e0 i j (by omega) (by simpa using x)).2.2 hH
  refine ⟨{ S with e1 := S.e1 |. bit2 i j }, by simp only [adj, n, cond_false, fo_eq], ⟨h.inj, h.o, fun a b hb t => ?_, h.e0, h.M⟩, rfl⟩
  rw [tb_or, Bool.or_eq_true] at t
  rcases t with t | t
  · exact h.e1 a b hb t
  · rcases bit2_tb (by omega) (by omega) hb t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [⟨hi, hj, hH⟩, ⟨hj, hi, C.sym hH⟩]

theorem nadj_good (h : Fits C S g) (c8 : Fintype.card W ≤ 8) {i j : ℕ} (hi : i < S.o.length) (hj : j < S.o.length) (hH : ¬C.H (g i) (g j)) :
    ∃ T, nadj S i j = some T ∧ Fits C T g ∧ T.o.length = S.o.length := by
  have k := h.card
  have n : S.e1 TB (8 *. i +. j) = false := by by_contra x; exact hH (h.e1 i j (by omega) (by simpa using x)).2.2
  refine ⟨{ S with e0 := S.e0 |. bit2 i j }, by simp only [nadj, n, cond_false, fo_eq], ⟨h.inj, h.o, h.e1, fun a b hb t => ?_, h.M⟩, rfl⟩
  rw [tb_or, Bool.or_eq_true] at t
  rcases t with t | t
  · exact h.e0 a b hb t
  · rcases bit2_tb (by omega) (by omega) hb t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [⟨hi, hj, hH⟩, ⟨hj, hi, fun q => hH (C.sym q)⟩]

/-- `x` is the number of the ray `u`, or `u` is new and `x = k`. -/
def At (k n : ℕ) (g : ℕ → W) (x : ℕ) (u : W) : Prop := (x < k ∧ g x = u) ∨ (x = k ∧ ∀ i < n, g i ≠ u)

theorem place_good (h : Fits C S g) {k x m : ℕ} {u : W} (kl : k ≤ S.o.length) (hu : At k S.o.length g x u) (hm : m TB C.kind u = true) :
    ∃ T a g', place k S x m = some (T, a) ∧ Fits C T g' ∧ a < T.o.length ∧ g' a = u ∧ S.o.length ≤ T.o.length ∧ (∀ i < S.o.length, g' i = g i) ∧ ∀ i < T.o.length, i < S.o.length ∨ g' i = u := by
  rcases hu with ⟨hx, e⟩ | ⟨rfl, hu⟩
  · obtain ⟨T, h1, h2, h3⟩ := restrict_good h (hx.trans_le kl) (m := m) (by rw [e]; exact hm)
    refine ⟨T, x, g, ?_, h2, by rw [h3]; exact hx.trans_le kl, e, h3.ge, fun _ _ => rfl, fun i hi => Or.inl (h3 ▸ hi)⟩
    simp only [place, beq_false.2 hx.ne, cond_false, h1, Option.map_some]
  · let g' : ℕ → W := fun i => if i = S.o.length then u else g i
    have g1 : ∀ i < S.o.length, g' i = g i := fun i hi => if_neg hi.ne
    have g2 : g' S.o.length = u := if_pos rfl
    have len : (S.o ++ [m]).length = S.o.length + 1 := by simp
    refine ⟨⟨S.o ++ [m], S.e1, S.e0, S.M⟩, S.o.length, g', by simp only [place, beq_iff.2, cond_true, ne_zero_of_tb hm, cond_false], ⟨?_, ?_, ?_, ?_, ?_⟩, by simp, g2, by simp, g1, fun i hi => by
      simp only [len] at hi; rcases Nat.lt_succ_iff_lt_or_eq.1 hi with q | q; exacts [Or.inl q, Or.inr (by rw [q]; exact g2)]⟩
    · intro i j hi hj e
      simp only [len] at hi hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [g1 i hi, g1 j hj] at e; exact h.inj i j hi hj e
      · rw [g1 i hi, g2] at e; exact (hu i hi e).elim
      · rw [g1 j hj, g2] at e; exact (hu j hj e.symm).elim
      · rfl
    · intro i hi
      simp only [len] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [g1 i hi]; simp only [List.getD_append _ _ _ _ hi]; exact h.o i hi
      · rw [g2]; simpa using hm
    · intro i j hj t
      obtain ⟨a, b, c⟩ := h.e1 i j hj t
      rw [g1 i a, g1 j b]; simp only [len]; exact ⟨by omega, by omega, c⟩
    · intro i j hj t
      obtain ⟨a, b, c⟩ := h.e0 i j hj t
      rw [g1 i a, g1 j b]; simp only [len]; exact ⟨by omega, by omega, c⟩
    · intro q hq
      obtain ⟨a, b, c⟩ := h.M q hq
      rw [g1 _ a, g1 _ b]; simp only [len]; exact ⟨by omega, by omega, c⟩

/-- An entry `(i, j, A)` is true for `g`. -/
def True3 (C : Conf P W) (g : ℕ → W) (m : ℕ × ℕ × ℕ) : Prop := C.H (g m.1) (g m.2.1) ∧ ∃ a, m.2.2 TB a = true ∧ (P.su (C.kind (g m.1))) TB a = true ∧ (P.su (C.kind (g m.2.1))) TB a = true

theorem addM_good {n i j A a : ℕ} (hi : i < n) (hj : j < n) (hH : C.H (g i) (g j)) (hA : A TB a = true) (h1 : (P.su (C.kind (g i))) TB a = true) (h2 : (P.su (C.kind (g j))) TB a = true) :
    ∀ l : List (ℕ × ℕ × ℕ), (∀ m ∈ l, m.1 < n ∧ m.2.1 < n ∧ True3 C g m) → ∃ l', addM l i j A = some l' ∧ ∀ m ∈ l', m.1 < n ∧ m.2.1 < n ∧ True3 C g m
  | [], _ => ⟨_, rfl, fun m hm => by simp only [List.mem_singleton] at hm; subst hm; exact ⟨hi, hj, hH, a, hA, h1, h2⟩⟩
  | m :: l, h => by
    obtain ⟨p1, p2, p3, b, p4, p5, p6⟩ := h m (by simp)
    have rest := fun q hq => h q (List.mem_cons_of_mem m hq)
    cases c : (m.1 =. i && m.2.1 =. j) || (m.1 =. j && m.2.1 =. i)
    · obtain ⟨l', e, k⟩ := addM_good hi hj hH hA h1 h2 l rest
      refine ⟨m :: l', by simp only [addM, c, cond_false, e, Option.map_some], fun q hq => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq; exacts [h _ (by simp), k q hq]
    · have ab : b = a := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff] at c
        rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [C.one hH p5 p6 h1 h2, C.one hH p6 p5 h1 h2]
      subst ab
      have t : (m.2.2 &. A) TB b = true := by rw [tb_and, p4, hA]; rfl
      refine ⟨(m.1, m.2.1, m.2.2 &. A) :: l, by simp only [addM, c, cond_true, fo_eq, ne_zero_of_tb t, cond_false], fun q hq => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq; exacts [⟨p1, p2, p3, b, t, p5, p6⟩, rest q hq]

theorem getM_good (h : Fits C S g) {m : ℕ} (hm : m < S.M.length) (d : ℕ) : (getM S m d).1 < S.o.length ∧ (getM S m d).2.1 < S.o.length ∧ True3 C g (getM S m d) := by
  have k : S.M.getD m (0, 0, 0) ∈ S.M := by rw [List.getD_eq_getElem _ _ hm]; exact List.getElem_mem hm
  obtain ⟨a, b, c, x, d1, d2, d3⟩ := h.M _ k
  unfold getM
  split
  · exact ⟨a, b, c, x, d1, d2, d3⟩
  · exact ⟨b, a, C.sym c, x, d1, d3, d2⟩
theorem setM_good {n : ℕ} (A : ℕ) : ∀ (l : List (ℕ × ℕ × ℕ)) (o : List ℕ) (e1 e0 m : ℕ), (∀ q ∈ l, q.1 < n ∧ q.2.1 < n ∧ True3 C g q) → True3 C g ((l.getD m (0, 0, 0)).1, (l.getD m (0, 0, 0)).2.1, A) →
    ∀ q ∈ setM ⟨o, e1, e0, l⟩ m A, q.1 < n ∧ q.2.1 < n ∧ True3 C g q
  | [], _, _, _, _, _, _, q, hq => by simp [setM] at hq
  | x :: l, o, e1, e0, 0, h, t, q, hq => by
    simp only [setM, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨(h x (by simp)).1, (h x (by simp)).2.1, by simpa using t⟩
    · exact h q (by simp [hq])
  | x :: l, o, e1, e0, m + 1, h, t, q, hq => by
    simp only [setM, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact h _ (by simp)
    · exact setM_good A l o e1 e0 m (fun q hq => h q (by simp [hq])) (by simpa using t) q hq

theorem e_good (h : Fits C S g) {i j : ℕ} (hj : j < 8) (t : e S i j = true) : C.H (g i) (g j) := (h.e1 i j hj t).2.2

theorem joint_good {b A : ℕ} {u v : W} (hb : b TB C.kind v = true) (hH : C.H u v) {a : ℕ} (hA : A TB a = true) (h1 : (P.su (C.kind u)) TB a = true) (h2 : (P.su (C.kind v)) TB a = true) :
    joint P b 32 A 0 TB C.kind u = true := by
  have lu := C.lt u
  have key : ∀ (f m acc : ℕ), m TB a = true ∨ acc TB C.kind u = true → joint P b f m acc TB C.kind u = true := by
    intro f
    induction f with
    | zero =>
      intro m acc h
      show (bif m =. 0 then acc else Nat.pow 2 256 -. 1) TB C.kind u = true
      cases z : (m =. 0)
      · have := tb_compl (m := 0) (x := C.kind u) (by omega) (by positivity)
        rw [tb_zero] at this; exact this
      · rcases h with h | h
        · rw [ne_zero_of_tb h] at z; cases z
        · exact h
    | succ f ih =>
      intro m acc h
      show (bif m =. 0 then acc else fo (Nat.log2 m) fun a => fo (m ^. Nat.pow 2 a) fun m' => fo (P.ha a) fun h => fo (acc |. (meet (P.rows 2) (b &. h) &. h)) fun a' => joint P b f m' a') TB C.kind u = true
      cases z : (m =. 0)
      · simp only [fo_eq, cond_false]
        refine ih _ _ ?_
        rcases h with h | h
        · by_cases q : Nat.log2 m = a
          · right
            rw [q]
            have hu := (C.has h1).2; have hv := (C.has h2).2
            have r := tb_meet (R := P.rows 2) (b := b &. P.ha a) (x := C.kind u) (y := C.kind v) lu (by have := C.lt v; omega) (by rw [tb_and, hb, hv]; rfl) (C.r2 hH h1 h2)
            rw [tb_or, tb_and, r, hu]; simp
          · left; rw [tb_xor, tb_pow, h]; simp [q]
        · right; rw [tb_or, h]; rfl
      · rcases h with h | h
        · rw [ne_zero_of_tb h] at z; cases z
        · exact h
  exact key 32 A 0 (Or.inl hA)

theorem allowed_good (h : Fits C S g) (c8 : Fintype.card W ≤ 8) {t i j w : ℕ} (hi : i < S.o.length) (hj : j < S.o.length) (ij : i ≠ j) (a : allowed S t i j w = true) :
    (P.row t (C.kind (g i))) TB C.kind (g j) = true := by
  have k := h.card
  have gij : g i ≠ g j := fun e => ij (h.inj i j hi hj e)
  unfold allowed at a
  split at a <;> try simp only [Bool.and_eq_true, blt_iff] at a
  · exact C.r0 gij (h.e0 i j (by omega) a).2.2
  · exact C.r1 (e_good h (by omega) a)
  · exact C.r3 gij (h.e0 i j (by omega) a.1).2.2 (e_good h (by omega) a.2.1.2) (e_good h (by omega) a.2.2)
  · exact C.r4 (e_good h (by omega) a.1) (e_good h (by omega) a.2.1.2) (e_good h (by omega) a.2.2)
  · exact C.r5 gij
  · exact C.r6 gij (e_good h (by omega) a.1.2) (e_good h (by omega) a.2)
  · cases a

theorem common_aux (h : Fits C S g) {a b y A : ℕ} (h1 : (getM S a b).1 < S.o.length) (h3 : C.H (g (getM S a b).1) (g (getM S a b).2.1))
    (t : A TB y = true) (h5 : (P.su (C.kind (g (getM S a b).1))) TB y = true) (h6 : (P.su (C.kind (g (getM S a b).2.1))) TB y = true) :
    ∃ T, restrict { S with M := setM S a A } (getM S a b).1 (meet P.sup A) = some T ∧ Fits C T g ∧ T.o.length = S.o.length := by
  have u : True3 C g ((S.M.getD a (0, 0, 0)).1, (S.M.getD a (0, 0, 0)).2.1, A) := by
    cases b with
    | zero => exact ⟨h3, y, t, h5, h6⟩
    | succ b => exact ⟨C.sym h3, y, t, h6, h5⟩
  have F : Fits C { S with M := setM S a A } g := ⟨h.inj, h.o, h.e1, h.e0, setM_good A S.M S.o S.e1 S.e0 a h.M u⟩
  have r := tb_meet (R := P.sup) (x := C.kind (g (getM S a b).1)) (y := y) (C.lt _) (by have := (C.has h5).1; omega) t h5
  exact restrict_good F h1 r

theorem common_good (h : Fits C S g) {a b y : ℕ} (h2 : (getM S a b).2.1 < S.o.length)
    (h4 : (getM S a b).2.2 TB y = true) (h6 : (P.su (C.kind (g (getM S a b).2.1))) TB y = true) :
    (meet P.has (S.o.getD (getM S a b).2.1 0) &. (getM S a b).2.2) TB y = true := by
  have r := tb_meet (R := P.has) (x := y) (y := C.kind (g (getM S a b).2.1)) (by have := (C.has h6).1; omega) (by have := C.lt (g (getM S a b).2.1); omega) (h.o _ h2) (C.has h6).2
  rw [tb_and, r, h4]; rfl

/-- **Steps are sound.** -/
theorem step_good (h : Fits C S g) (c8 : Fintype.card W ≤ 8) {op a b c d : ℕ} {X : Option State} (s : step P S op a b c d = some X) : ∃ T, X = some T ∧ Fits C T g := by
  have k := h.card
  have fin : ∀ {Y : Option State}, (∃ T, Y = some T ∧ Fits C T g ∧ T.o.length = S.o.length) → Y = X → ∃ T, X = some T ∧ Fits C T g := fun ⟨T, h1, h2, _⟩ e => ⟨T, e ▸ h1, h2⟩
  have small : ∀ {i}, i < S.o.length → i < 8 := fun h => by omega
  have empty : ∀ {t i j}, i < S.o.length → j < S.o.length → (meet (P.rows t) (S.o.getD j 0) &. S.o.getD i 0 =. 0) = true → (P.row t (C.kind (g i))) TB C.kind (g j) = true → False := by
    intro t i j hi hj z r
    have q := tb_meet (R := P.rows t) (C.lt (g i)) (by have := C.lt (g j); omega) (h.o j hj) r
    have : (meet (P.rows t) (S.o.getD j 0) &. S.o.getD i 0) TB C.kind (g i) = true := by rw [tb_and, q, h.o i hi]; rfl
    rw [ne_zero_of_tb this] at z; cases z
  simp only [step, fo_eq] at s
  cases o9 : Nat.ble 9 op <;> rw [o9] at s
  · simp only [cond_false] at s
    obtain ⟨q, s⟩ := bif_some s
    simp only [Bool.and_eq_true, blt_iff, dist_iff] at q
    refine fin (restrict_good h q.1.1.1 ?_) (Option.some.inj s)
    exact tb_meet (C.lt _) (by have := C.lt (g b); omega) (h.o b q.1.1.2) (allowed_good h c8 q.1.1.1 q.1.1.2 q.1.2 q.2)
  · simp only [cond_true] at s
    split at s
    · obtain ⟨q, s⟩ := bif_some s
      simp only [Bool.and_eq_true, blt_iff] at q
      obtain ⟨h1, h2, h3, y, h4, h5, h6⟩ := getM_good h q.1.1 b
      exact fin (common_aux h h1 h3 (common_good h h2 h4 h6) h5 h6) (Option.some.inj s)
    · obtain ⟨q, s⟩ := bif_some s
      simp only [Bool.and_eq_true, blt_iff] at q
      obtain ⟨h1, h2, h3, y, h4, h5, h6⟩ := getM_good h q.1.1 b
      exact fin (restrict_good h h1 (joint_good (h.o _ h2) h3 h4 h5 h6)) (Option.some.inj s)
    · obtain ⟨q, s⟩ := bif_some s
      simp only [Bool.and_eq_true, blt_iff, dist_iff] at q
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, ad⟩, bc⟩, e1⟩, e2⟩, e3⟩ := q
      refine fin (nadj_good h c8 ha hb fun H => ?_) (Option.some.inj s)
      exact bc (h.inj _ _ hb hc (C.sq (u := g a) (v := g d) (fun e => ad (h.inj _ _ ha hd e)) H (e_good h (small hb) e3) (e_good h (small hc) e1) (C.sym (e_good h (small hd) e2))))
    · obtain ⟨q, s⟩ := bif_some s
      simp only [Bool.and_eq_true, blt_iff, dist_iff] at q
      refine fin (adj_good h c8 q.1.1.1 q.1.1.2 ?_) (Option.some.inj s)
      by_contra H
      exact empty q.1.1.1 q.1.1.2 q.2 (C.r0 (fun e => q.1.2 (h.inj _ _ q.1.1.1 q.1.1.2 e)) H)
    · obtain ⟨q, s⟩ := bif_some s
      simp only [Bool.and_eq_true, blt_iff, dist_iff] at q
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, ab⟩, cd⟩, e1⟩, e2⟩, e3⟩, e4⟩ := q
      exact (cd (h.inj _ _ hc hd (C.sq (fun e => ab (h.inj _ _ ha hb e)) (e_good h (small hc) e1) (e_good h (small hc) e2) (e_good h (small hd) e3) (e_good h (small hd) e4)))).elim
    · obtain ⟨q, s⟩ := bif_some s
      simp only [Bool.and_eq_true, blt_iff] at q
      obtain ⟨h1, h2, h3, y, h4, h5, h6⟩ := getM_good h q.1.1.1.1.1 0
      exact (C.alone h3 h5 h6 (e_good h (small q.1.1.1.1.2) q.1.2) (e_good h (small q.1.1.1.1.2) q.2)).elim
    · obtain ⟨q, s⟩ := bif_some s
      simp only [Bool.and_eq_true, blt_iff, dist_iff] at q
      exact fin (nadj_good h c8 q.1.1.1 q.1.1.2 fun H => empty q.1.1.1 q.1.1.2 q.2 (C.r1 H)) (Option.some.inj s)
    · cases s

/-! ### Covering -/

theorem allM_iff {f : ℕ × ℕ × ℕ → Bool} : ∀ {l : List (ℕ × ℕ × ℕ)}, allM l f = true → ∀ m ∈ l, f m = true
  | [], _, m, hm => by simp at hm
  | x :: l, h, m, hm => by
    simp only [allM, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hm with rfl | hm; exacts [h.1, allM_iff h.2 m hm]
theorem anyM_iff {f : ℕ × ℕ × ℕ → Bool} : ∀ {l : List (ℕ × ℕ × ℕ)}, anyM l f = true → ∃ m ∈ l, f m = true
  | [], h => by simp [anyM] at h
  | x :: l, h => by
    simp only [anyM, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨x, by simp, h⟩
    · obtain ⟨m, a, b⟩ := anyM_iff h; exact ⟨m, List.mem_cons_of_mem _ a, b⟩

/-- What the comparison of `i > j` gives. -/
def Row (S B : State) (i x j y : ℕ) : Prop := x ≠ y ∧ (e B i j = true → e S x y = true) ∧ (B.e0 TB (8 * i + j) = true → S.e0 TB (8 * x + y) = true) ∧ (e B j i = true → e S y x = true) ∧
  (B.e0 TB (8 * j + i) = true → S.e0 TB (8 * y + x) = true)

theorem imp_of {a b : Bool} (h : (!a || b) = true) : a = true → b = true := by cases a <;> simp_all

theorem rowOK_iff {S B : State} {i x : ℕ} : ∀ (l : List ℕ) (j : ℕ), rowOK S B i x l j = true → ∀ q, q < l.length → Row S B i x (j + q) (l.getD q 0)
  | [], _, _, q, hq => by simp at hq
  | y :: l, j, h, q, hq => by
    simp only [rowOK, Bool.and_eq_true, fo_eq, dist_iff] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    cases q with
    | zero => exact ⟨h1, imp_of h2, imp_of h3, imp_of h4, imp_of h5⟩
    | succ q =>
      have := rowOK_iff l (j +. 1) h6 q (by simpa using hq)
      rw [add_eq, show j + 1 + q = j + (q + 1) by omega] at this
      simpa using this

theorem coverO_iff {S B : State} {k : ℕ} {f : List ℕ} : ∀ (o l : List ℕ) (i : ℕ), f.drop i = l → coverO S B k f o l i = true → o.length = l.length ∧ ∀ q, q < o.length →
    f.getD (i + q) 0 < k ∧ (minus (S.o.getD (f.getD (i + q) 0) 0) (o.getD q 0) =. 0) = true ∧ e B (i + q) (i + q) = false ∧ B.e0 TB (8 * (i + q) + (i + q)) = false ∧
      ∀ j < i + q, Row S B (i + q) (f.getD (i + q) 0) j (f.getD j 0)
  | [], [], _, _, _ => ⟨rfl, fun q hq => by simp at hq⟩
  | [], _ :: _, _, _, h => by simp [coverO] at h
  | _ :: _, [], _, _, h => by simp [coverO] at h
  | b :: o, x :: l, i, hf, h => by
    simp only [coverO, Bool.and_eq_true, fo_eq, blt_iff, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    have il : i < f.length := by by_contra n; rw [List.drop_eq_nil_of_le (by omega)] at hf; cases hf
    have fx : f.getD i 0 = x := by
      have := List.drop_eq_getElem_cons il
      rw [hf] at this; rw [List.getD_eq_getElem _ _ il]; exact (List.cons.inj this).1.symm
    have fl : f.drop (i + 1) = l := by
      have := List.drop_eq_getElem_cons il
      rw [hf] at this; exact (List.cons.inj this).2.symm
    obtain ⟨n, r⟩ := coverO_iff o l (i + 1) fl h6
    refine ⟨by simp [n], fun q hq => ?_⟩
    cases q with
    | zero =>
      simp only [Nat.add_zero, fx]
      refine ⟨h1, by simpa using h2, h3, h4, fun j hj => ?_⟩
      have := rowOK_iff _ 0 h5 j (by simp; omega)
      rw [Nat.zero_add] at this
      have t : (f.take i).getD j 0 = f.getD j 0 := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega)]; simp
      rwa [t] at this
    | succ q =>
      have := r q (by simpa using hq)
      rw [show i + 1 + q = i + (q + 1) by omega] at this
      simpa using this

/-- **A covered state is an instance of the earlier one.** -/
theorem cover_good (h : Fits C S g) (c8 : Fintype.card W ≤ 8) {B : State} {f : List ℕ} (c : cover S B f = true) : Weak C B fun i => g (f.getD i 0) := by
  have k := h.card
  simp only [cover, Bool.and_eq_true] at c
  obtain ⟨-, r⟩ := coverO_iff B.o f 0 (by simp) c.1
  simp only [Nat.zero_add] at r
  have lt : ∀ i < B.o.length, f.getD i 0 < 8 := fun i hi => by have := (r i hi).1; omega
  refine ⟨fun i j hi hj e => ?_, fun i hi => minus_zero (r i hi).2.1 (h.o _ (r i hi).1), fun i j hi hj t => ?_, fun i j hi hj t => ?_, fun m hm => ?_⟩
  · have e' := h.inj _ _ (r i hi).1 (r j hj).1 e
    rcases lt_trichotomy i j with q | q | q
    exacts [((r j hj).2.2.2.2 i q).1 e'.symm |>.elim, q, ((r i hi).2.2.2.2 j q).1 e' |>.elim]
  · rcases lt_trichotomy i j with q | q | q
    · exact e_good h (lt j hj) (((r j hj).2.2.2.2 i q).2.2.2.1 t)
    · subst q; have := (r i hi).2.2.1; rw [show e B i i = true from t] at this; cases this
    · exact e_good h (lt j hj) (((r i hi).2.2.2.2 j q).2.1 t)
  · rcases lt_trichotomy i j with q | q | q
    · exact (h.e0 _ _ (lt j hj) (((r j hj).2.2.2.2 i q).2.2.2.2 t)).2.2
    · subst q; have := (r i hi).2.2.2.1; rw [t] at this; cases this
    · exact (h.e0 _ _ (lt j hj) (((r i hi).2.2.2.2 j q).2.2.1 t)).2.2
  · obtain ⟨q, hq, t⟩ := anyM_iff (allM_iff c.2 m hm)
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff (b := f.getD _ 0)] at t
    obtain ⟨-, -, a, x, b1, b2, b3⟩ := h.M q hq
    rcases t.2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp only [e1, e2] at a b2 b3
    · exact ⟨a, x, minus_zero t.1 b1, b2, b3⟩
    · exact ⟨C.sym a, x, minus_zero t.1 b1, b3, b2⟩

/-- **A reason is excluded** if its certificate is accepted. -/
theorem kid_good {N r : ℕ} {L : Bin} (c8 : Fintype.card W ≤ 8) (cN : Fintype.card W ≤ N) (H : ∀ q < r, Closed P N (decode P.w L q)) : ∀ (f : ℕ) (S : State) (n n' : ℕ), kid P L r f S n = some n' → Fits C S g → C.Ex
  | 0, _, _, _, h, _ => by simp [kid] at h
  | f + 1, S, n, n', h, F => by
    simp only [kid, fo_eq] at h
    cases o0 : (n %. 16 =. 0) <;> rw [o0] at h
    · simp only [cond_false] at h
      split at h
      · cases h
      · rename_i s; obtain ⟨T, e, -⟩ := step_good F c8 s; cases e
      · rename_i T s
        obtain ⟨T', e, F'⟩ := step_good F c8 s
        cases e
        exact kid_good c8 cN H f _ _ _ h F'
    · simp only [cond_true] at h
      obtain ⟨q, h⟩ := bif_some h
      obtain ⟨c, -⟩ := bif_some h
      exact H _ (blt_iff.1 q) W C _ cN (cover_good F c8 c)

end

end CaseTrees
