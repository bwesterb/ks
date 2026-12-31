import SwitchOffCap.Grow

/-!
# A refuted graph has no configuration

`Conf adj mk W L`: what the geometry gives for a smallest part `W` that cannot be coloured, with at most `L` normals (proved in `Core.lean`).
-/

namespace SwitchOffCap

variable {V : Type}

/-- `adj`: unmarked rays at a right angle; `mk a b p`: marked edge `ab` with the normal `p`. -/
structure Conf (adj : V → V → Prop) (mk : V → V → V → Prop) (W : Finset V) (L : ℕ) : Prop where
  four : FourFree adj
  mk_adj : ∀ a b p, mk a b p → adj a b
  mk_symm : ∀ a b p, mk a b p → mk b a p
  no_third : ∀ a b p c, mk a b p → adj a c → adj b c → False
  far : ∀ a b c d p u, mk a b p → mk c d p → adj a u → adj c u → c = a
  mate : ∀ a b d p, mk a b p → mk a d p → b = d
  ring : ∀ a b c d e p q r, adj a b → adj b c → adj c d → adj d e → adj e a → a ≠ c → a ≠ d → b ≠ d → b ≠ e → c ≠ e →
    mk a b p → mk b c q → mk d e r → False
  five : ∀ v p a a' w q b b' X Y, mk v p X → mk a a' X → mk w q Y → mk b b' Y → X ≠ Y → adj v w → adj a' q → adj b' p → adj a b →
    p ≠ w → q ≠ v → False
  second : L = 3 → (∀ a ∈ W, ∀ b ∈ W, ∀ d ∈ W, adj a b → adj b d → adj a d → False) → ∀ a ∈ W, ∀ b ∈ W, ∀ p, mk a b p →
    ∃ c ∈ W, ∃ d ∈ W, mk c d p ∧ c ≠ a ∧ c ≠ b
  few : ∀ l : List V, l.Nodup → (∀ p ∈ l, ∃ a ∈ W, ∃ b ∈ W, mk a b p) → l.length ≤ L
  core : ∀ v ∈ W, ∃ a ∈ W, ∃ b ∈ W, adj v a ∧ adj v b ∧ a ≠ b ∧ ¬adj a b
  stuck : ∀ c : Set V, (∀ a ∈ c, ∀ b ∈ c, ¬adj a b) →
    (∀ a ∈ W, ∀ b ∈ W, ∀ d ∈ W, adj a b → adj b d → adj a d → a ∈ c ∨ b ∈ c ∨ d ∈ c) →
    ¬∀ a ∈ W, ∀ b ∈ W, ∀ p, mk a b p → a ∈ c ∨ b ∈ c

/-! ### Lists of edges -/

theorem mem_pairs1 {e a k : ℕ} {l : List ℕ} {d : ℕ} (h : d ∈ l ∨ ∃ b < k, (row e a).testBit b = true ∧ d = 16 * a + b) : d ∈ pairs1 e a k l := by
  induction k generalizing l with
  | zero => rcases h with h | ⟨b, hb, -⟩; exacts [h, absurd hb (by omega)]
  | succ k ih =>
    rw [pairs1, tb_eq, force_eq]
    have e1 : Nat.add (Nat.mul 16 a) k = 16 * a + k := rfl
    cases t : (row e a).testBit k
    · refine ih (h.imp_right ?_)
      rintro ⟨b, hb, h1, h2⟩
      exact ⟨b, by rcases Nat.lt_succ_iff_lt_or_eq.1 hb with h' | rfl; exacts [h', by rw [t] at h1; exact absurd h1 (by decide)], h1, h2⟩
    · refine ih ?_
      rcases h with h | ⟨b, hb, h1, h2⟩
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hb with h' | rfl
        · exact Or.inr ⟨b, h', h1, h2⟩
        · exact Or.inl (by rw [h2, e1]; exact List.mem_cons_self)

theorem mem_pairs {e k : ℕ} {l : List ℕ} {d : ℕ} (h : d ∈ l ∨ ∃ a < k, ∃ b < a, (row e a).testBit b = true ∧ d = 16 * a + b) : d ∈ pairs e k l := by
  induction k generalizing l with
  | zero => rcases h with h | ⟨b, hb, -⟩; exacts [h, absurd hb (by omega)]
  | succ k ih =>
    rw [pairs]
    rcases h with h | ⟨a, ha, h⟩
    · exact ih (Or.inl (mem_pairs1 (Or.inl h)))
    · rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h' | rfl
      · exact ih (Or.inr ⟨a, h', h⟩)
      · exact ih (Or.inl (mem_pairs1 (Or.inr h)))

theorem mem_free {e d : ℕ} {l : List ℕ} (h : d ∈ l) (h0 : com e d = 0) : d ∈ free e l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [free]
    rcases List.mem_cons.1 h with rfl | h
    · rw [h0]; simp
    · cases Nat.beq (com e x) 0 <;> simp [ih h]

theorem mem_tris {e d : ℕ} {l : List ℕ} (h : d ∈ l) (h0 : com e d ≠ 0) : Nat.lor (com e d) (Nat.lor (bit (fst d)) (bit (snd d))) ∈ tris e l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [tris]
    rcases List.mem_cons.1 h with rfl | h
    · have : Nat.beq (com e d) 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h0
      rw [this]; simp
    · have := ih h
      cases Nat.beq (com e x) 0
      exacts [List.mem_cons_of_mem _ this, this]

theorem com_bit {e a b k : ℕ} (hb : b < 16) :
    (com e (16 * a + b)).testBit k = true ↔ (row e a).testBit k = true ∧ (row e b).testBit k = true := by
  rw [com, fst_eq hb, snd_eq hb, land_eq, Nat.testBit_and, Bool.and_eq_true]

theorem nb_bit {e a b k : ℕ} (hb : b < 16) :
    (nb e (16 * a + b)).testBit k = true ↔ (row e a).testBit k = true ∨ (row e b).testBit k = true := by
  rw [nb, fst_eq hb, snd_eq hb, lor_eq, Nat.testBit_or, Bool.or_eq_true]

/-! ### States -/

/-- `d` is a known marked edge with the normal `p`. -/
def Is (mk : V → V → V → Prop) (n : ℕ) (f : ℕ → V) (d : ℕ) (p : V) : Prop :=
  ∃ a < n, ∃ b < n, d = 16 * a + b ∧ mk (f a) (f b) p

/-- The group `g` consists of marked edges with the normal `p`. -/
def Rel (mk : V → V → V → Prop) (n : ℕ) (f : ℕ → V) (g : List ℕ) (p : V) : Prop := g ≠ [] ∧ ∀ d ∈ g, Is mk n f d p

/-- The configuration has the state: different groups have different normals. -/
def Sat (mk : V → V → V → Prop) (n : ℕ) (f : ℕ → V) (gs : State) : Prop := ∃ ps : List V, ps.Nodup ∧ List.Forall₂ (Rel mk n f) gs ps

section
variable {adj : V → V → Prop} {mk : V → V → V → Prop} {W : Finset V} {L n e : ℕ} {f : ℕ → V}

theorem subset_adds {d : ℕ} {pre gs : State} {acc : List State} {y : State} (h : y ∈ acc) : y ∈ adds e d pre gs acc := by
  induction gs generalizing pre with
  | nil => exact h
  | cons g gs ih => rw [adds]; cases compat e d g <;> simp [ih]

theorem adds_complete {d : ℕ} {p : V} (hd : Is mk n f d p) {gs : State} {ps : List V} (h : List.Forall₂ (Rel mk n f) gs ps) (hp : p ∈ ps)
    (hc : ∀ g ∈ gs, Rel mk n f g p → compat e d g = true) (pre : State) :
    ∃ gs', List.Forall₂ (Rel mk n f) gs' ps ∧ ∀ acc, pre.reverseAux gs' ∈ adds e d pre gs acc := by
  induction h generalizing pre with
  | nil => simp at hp
  | @cons g q gs ps hg h ih =>
    rcases List.mem_cons.1 hp with rfl | hp
    · refine ⟨(d :: g) :: gs, List.Forall₂.cons ⟨by simp, ?_⟩ h, ?_⟩
      · rintro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        exacts [hd, hg.2 x hx]
      · intro acc; rw [adds, hc g List.mem_cons_self hg]; simp
    · obtain ⟨gs', h1, h2⟩ := ih hp (fun g' hg' => hc g' (List.mem_cons_of_mem _ hg')) (g :: pre)
      refine ⟨g :: gs', List.Forall₂.cons hg h1, fun acc => ?_⟩
      rw [adds]
      have h2' : pre.reverseAux (g :: gs') ∈ adds e d (g :: pre) gs acc := h2 acc
      cases compat e d g
      · exact h2'
      · exact List.mem_cons_of_mem _ h2'

theorem second1_mem {pre : State} {g : List ℕ} {gs : State} {F : List ℕ} {d : ℕ} (h : d ∈ F) (hc : compat e d g = true) :
    pre.reverseAux ((d :: g) :: gs) ∈ second1 e pre g gs F := by
  induction F with
  | nil => simp at h
  | cons x F ih =>
    rw [second1]
    rcases List.mem_cons.1 h with rfl | h
    · rw [hc]; simp
    · have := ih h
      cases compat e x g
      exacts [this, List.mem_cons_of_mem _ this]

theorem seconds_complete {F : List ℕ} {gs : State} {ps : List V} (h : List.Forall₂ (Rel mk n f) gs ps)
    (hc : ∀ d p, Is mk n f d p → ∃ d' ∈ F, Is mk n f d' p ∧ compat e d' [d] = true) (pre : State) (k : ℕ) {l : List State}
    (hl : seconds e F pre gs k = some l) : ∃ gs', List.Forall₂ (Rel mk n f) gs' ps ∧ pre.reverseAux gs' ∈ l := by
  induction h generalizing pre k with
  | nil => simp [seconds] at hl
  | @cons g q gs ps hg h ih =>
    cases k with
    | succ k =>
      rw [seconds] at hl
      obtain ⟨gs', h1, h2⟩ := ih (g :: pre) k hl
      exact ⟨g :: gs', List.Forall₂.cons hg h1, h2⟩
    | zero =>
      match g, hg, hl with
      | [d], hg, hl =>
        rw [seconds] at hl
        obtain rfl := Option.some.inj hl
        obtain ⟨d', hd', h1, h2⟩ := hc d q (hg.2 d (by simp))
        exact ⟨[d', d] :: gs, List.Forall₂.cons ⟨by simp, by
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          exacts [h1, hg.2 x hx]⟩ h, second1_mem hd' h2⟩
      | [], hg, hl => exact absurd rfl hg.1
      | _ :: _ :: _, hg, hl => simp [seconds] at hl

theorem forall₂_left {gs : State} {ps : List V} (h : List.Forall₂ (Rel mk n f) gs ps) {g : List ℕ} (hg : g ∈ gs) : ∃ p ∈ ps, Rel mk n f g p := by
  induction h with
  | nil => simp at hg
  | cons a _ ih =>
    rcases List.mem_cons.1 hg with rfl | hg
    · exact ⟨_, List.mem_cons_self, a⟩
    · obtain ⟨p, h1, h2⟩ := ih hg; exact ⟨p, List.mem_cons_of_mem _ h1, h2⟩

theorem forall₂_right {gs : State} {ps : List V} (h : List.Forall₂ (Rel mk n f) gs ps) {p : V} (hp : p ∈ ps) : ∃ g ∈ gs, Rel mk n f g p := by
  induction h with
  | nil => simp at hp
  | cons a _ ih =>
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, List.mem_cons_self, a⟩
    · obtain ⟨p, h1, h2⟩ := ih hp; exact ⟨p, List.mem_cons_of_mem _ h1, h2⟩

/-- The groups at two different places have different normals. -/
theorem forall₂_two {gs : State} {ps : List V} (h : List.Forall₂ (Rel mk n f) gs ps) (nd : ps.Nodup) {i j : ℕ} (ne : i ≠ j)
    (hi : nthL gs i ≠ []) (hj : nthL gs j ≠ []) : ∃ p q, p ≠ q ∧ Rel mk n f (nthL gs i) p ∧ Rel mk n f (nthL gs j) q := by
  have mem : ∀ {gs : State} {i : ℕ}, nthL gs i ≠ [] → nthL gs i ∈ gs := by
    intro gs
    induction gs with
    | nil => intro i h; exact absurd rfl h
    | cons g gs ih => intro i h; cases i with
      | zero => exact List.mem_cons_self
      | succ i => exact List.mem_cons_of_mem _ (ih h)
  induction h generalizing i j with
  | nil => exact absurd rfl hi
  | @cons g q gs ps hg h ih =>
    rw [List.nodup_cons] at nd
    cases i with
    | zero => cases j with
      | zero => exact absurd rfl ne
      | succ j =>
        obtain ⟨p, hp, hr⟩ := forall₂_left h (mem hj)
        exact ⟨q, p, fun e => nd.1 (e ▸ hp), hg, hr⟩
    | succ i => cases j with
      | zero =>
        obtain ⟨p, hp, hr⟩ := forall₂_left h (mem hi)
        exact ⟨p, q, fun e => nd.1 (e ▸ hp), hr, hg⟩
      | succ j => exact ih nd.2 (by omega) hi hj

theorem inG_sound (C : Conf adj mk W L) (hn : n ≤ 16) {g : List ℕ} {p : V} (h : ∀ d ∈ g, Is mk n f d p) {a b : ℕ} (ha : a < 16) (hb : b < 16)
    (hg : inG g a b = true) : a < n ∧ b < n ∧ mk (f a) (f b) p := by
  induction g with
  | nil => simp [inG] at hg
  | cons d g ih =>
    rw [inG] at hg
    have e1 : Nat.add (Nat.mul 16 a) b = 16 * a + b := rfl
    have e2 : Nat.add (Nat.mul 16 b) a = 16 * b + a := rfl
    rw [e1, e2] at hg
    by_cases h1 : d = 16 * a + b
    · obtain ⟨a', ha', b', hb', h2, h3⟩ := h d List.mem_cons_self
      obtain ⟨rfl, rfl⟩ : a' = a ∧ b' = b := by omega
      exact ⟨ha', hb', h3⟩
    by_cases h1' : d = 16 * b + a
    · obtain ⟨a', ha', b', hb', h2, h3⟩ := h d List.mem_cons_self
      obtain ⟨rfl, rfl⟩ : a' = b ∧ b' = a := by omega
      exact ⟨hb', ha', C.mk_symm _ _ _ h3⟩
    · have k1 : Nat.beq d (16 * a + b) = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h1
      have k2 : Nat.beq d (16 * b + a) = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h1'
      rw [k1, k2] at hg
      exact ih (fun d hd => h d (List.mem_cons_of_mem _ hd)) hg

theorem marked_sound (C : Conf adj mk W L) (hn : n ≤ 16) {gs : State} (h : Sat mk n f gs) {a b : ℕ} (ha : a < 16) (hb : b < 16)
    (hg : marked gs a b = true) : ∃ p, a < n ∧ b < n ∧ mk (f a) (f b) p := by
  obtain ⟨ps, -, h⟩ := h
  induction h with
  | nil => simp [marked] at hg
  | @cons g q gs ps hr h ih =>
    rw [marked] at hg
    cases k : inG g a b
    · rw [k] at hg; exact ih hg
    · exact ⟨q, inG_sound C hn hr.2 ha hb k⟩

theorem compat_of (C : Conf adj mk W L) (R : Rep adj W n f e) (hn : n ≤ 16) {a b a' b' : ℕ} {p : V} (ha : a < n) (hb : b < n) (ha' : a' < n)
    (hb' : b' < n) (h : mk (f a) (f b) p) (h' : mk (f a') (f b') p) (n1 : f a' ≠ f a) (n2 : f a' ≠ f b) :
    dis (nb e (16 * a + b)) (nb e (16 * a' + b')) = true := by
  have hs := C.mk_symm _ _ _ h
  have hs' := C.mk_symm _ _ _ h'
  have m1 : f b' ≠ f b := fun e => n1 (C.mate _ _ _ _ (e ▸ hs') hs)
  have m2 : f b' ≠ f a := fun e => n2 (C.mate _ _ _ _ (e ▸ hs') h)
  refine dis_iff.2 fun k hk => ?_
  by_contra c
  have c : (nb e (16 * a' + b')).testBit k = true := by simpa using c
  rw [nb_bit (by omega)] at hk c
  rcases hk with hk | hk <;> rcases c with c | c
  · have := R.small a ha k hk; exact n1 (C.far _ _ _ _ _ _ h h' ((R.adj _ ha _ this).1 hk) ((R.adj _ ha' _ this).1 c))
  · have := R.small a ha k hk; exact m2 (C.far _ _ _ _ _ _ h hs' ((R.adj _ ha _ this).1 hk) ((R.adj _ hb' _ this).1 c))
  · have := R.small b hb k hk; exact n2 (C.far _ _ _ _ _ _ hs h' ((R.adj _ hb _ this).1 hk) ((R.adj _ ha' _ this).1 c))
  · have := R.small b hb k hk; exact m1 (C.far _ _ _ _ _ _ hs hs' ((R.adj _ hb _ this).1 hk) ((R.adj _ hb' _ this).1 c))

/-- A marked edge inside `W` is in the list of edges in no triangle. -/
theorem edge_mem (C : Conf adj mk W L) (R : Rep adj W n f e) (hn : n ≤ 16) {u v p : V} (hu : u ∈ W) (hv : v ∈ W) (h : mk u v p) :
    ∃ a < n, ∃ b < n, 16 * a + b ∈ free e (pairs e n []) ∧ mk (f a) (f b) p ∧ (f a = u ∧ f b = v ∨ f a = v ∧ f b = u) := by
  have main : ∀ a < n, ∀ b < a, mk (f a) (f b) p → 16 * a + b ∈ free e (pairs e n []) := by
    intro a ha b hb hm
    refine mem_free (mem_pairs (Or.inr ⟨a, ha, b, hb, (R.adj a ha b (by omega)).2 (C.mk_adj _ _ _ hm), rfl⟩)) ?_
    refine Nat.eq_of_testBit_eq fun k => ?_
    rw [Nat.zero_testBit, ← Bool.not_eq_true, com_bit (by omega)]
    rintro ⟨h1, h2⟩
    have hk := R.small a ha k h1
    exact C.no_third _ _ _ _ hm ((R.adj a ha k hk).1 h1) ((R.adj b (by omega) k hk).1 h2)
  obtain ⟨a, ha, rfl⟩ := R.surj u hu
  obtain ⟨b, hb, rfl⟩ := R.surj v hv
  rcases lt_trichotomy a b with k | k | k
  · exact ⟨b, hb, a, ha, main b hb a k (C.mk_symm _ _ _ h), C.mk_symm _ _ _ h, Or.inr ⟨rfl, rfl⟩⟩
  · subst k; exact absurd (C.mk_adj _ _ _ h) (C.four.irrefl _)
  · exact ⟨a, ha, b, hb, main a ha b k h, h, Or.inl ⟨rfl, rfl⟩⟩

/-- The triangles are in the list. -/
theorem tri_mem (C : Conf adj mk W L) (R : Rep adj W n f e) (hn : n ≤ 16) {a b k : ℕ} (ha : a < n) (hb : b < n) (hk : k < n)
    (h1 : adj (f a) (f b)) (h2 : adj (f b) (f k)) (h3 : adj (f a) (f k)) :
    ∃ t ∈ tris e (pairs e n []), ∀ m, t.testBit m = true → m = a ∨ m = b ∨ m = k := by
  have main : ∀ a < n, ∀ b < a, adj (f a) (f b) → adj (f b) (f k) → adj (f a) (f k) →
      ∃ t ∈ tris e (pairs e n []), ∀ m, t.testBit m = true → m = a ∨ m = b ∨ m = k := by
    intro a ha b hb h1 h2 h3
    have hb' : b < n := by omega
    refine ⟨_, mem_tris (mem_pairs (Or.inr ⟨a, ha, b, hb, (R.adj a ha b hb').2 h1, rfl⟩)) fun h0 => ?_, fun m hm => ?_⟩
    · have := (com_bit (e := e) (a := a) (b := b) (k := k) (by omega)).2 ⟨(R.adj a ha k hk).2 h3, (R.adj b hb' k hk).2 h2⟩
      rw [h0, Nat.zero_testBit] at this
      exact absurd this (by decide)
    · rw [lor_eq, lor_eq, fst_eq (by omega), snd_eq (by omega), Nat.testBit_or, Nat.testBit_or, tb_bit, tb_bit, Bool.or_eq_true, Bool.or_eq_true,
        com_bit (by omega), decide_eq_true_eq, decide_eq_true_eq] at hm
      rcases hm with ⟨c1, c2⟩ | rfl | rfl
      · have hm := R.small a ha m c1
        refine Or.inr (Or.inr (R.inj m hm k hk (C.four.one (f a) (f b) _ _ ?_ ((R.adj a ha m hm).1 c1) ((R.adj b hb' m hm).1 c2) h3 h2)))
        intro e; rw [e] at h1; exact C.four.irrefl _ h1
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  rcases lt_trichotomy a b with l | l | l
  · obtain ⟨t, ht, h⟩ := main b hb a l (C.four.symm _ _ h1) h3 h2
    exact ⟨t, ht, fun m hm => by have := h m hm; tauto⟩
  · subst l; exact absurd h1 (C.four.irrefl _)
  · exact main a ha b l h1 h2 h3

theorem mem_kids {gs : State} {s d : ℕ} {F : List ℕ} (h : d ∈ F) (hs : hits s d = false) :
    (∀ y, (∀ acc, y ∈ adds e d [] gs acc) → y ∈ kids e L gs s F) ∧ (len gs < L → ([d] :: gs) ∈ kids e L gs s F) := by
  induction F with
  | nil => simp at h
  | cons x F ih =>
    rw [kids]
    rcases List.mem_cons.1 h with rfl | h
    · rw [hs]
      refine ⟨fun y hy => hy _, fun hl => subset_adds ?_⟩
      have : Nat.blt (len gs) L = true := by rw [Nat.blt_eq]; exact hl
      rw [this]; simp
    · have up : ∀ y, y ∈ kids e L gs s F → y ∈ (bif hits s x then kids e L gs s F else
          adds e x [] gs (bif Nat.blt (len gs) L then ([x] :: gs) :: kids e L gs s F else kids e L gs s F)) := by
        intro y hy
        cases hits s x
        · refine subset_adds ?_
          cases Nat.blt (len gs) L <;> simp [hy]
        · exact hy
      exact ⟨fun y hy => up _ ((ih h).1 y hy), fun hl => up _ ((ih h).2 hl)⟩

theorem len_eq (gs : State) : len gs = gs.length := by induction gs with
  | nil => rfl
  | cons g gs ih => rw [len, ih]; rfl

/-- A selection that is independent misses a marked edge. -/
theorem kids_complete (C : Conf adj mk W L) (R : Rep adj W n f e) (hn : n ≤ 16) {gs : State} (S : Sat mk n f gs) {s : ℕ}
    (h : good n e (tris e (pairs e n [])) gs s = true) : ∃ gs' ∈ kids e L gs s (free e (pairs e n [])), Sat mk n f gs' := by
  simp only [good, Bool.cond_eq_ite] at h
  split_ifs at h with h1 h2
  rw [all_iff] at h1; rw [allL_iff] at h2; rw [allG_iff] at h
  have k := C.stuck {v | ∃ i < n, f i = v ∧ s.testBit i = true} (by
    rintro _ ⟨i, hi, rfl, si⟩ _ ⟨j, hj, rfl, sj⟩ a
    have := h1 i hi
    rw [tb_eq, ite_eq_left si, dis_iff] at this
    rw [this j ((R.adj i hi j hj).2 a)] at sj
    exact absurd sj (by decide)) (by
    intro a ha b hb d hd ab bd ad
    obtain ⟨a, ia, rfl⟩ := R.surj a ha
    obtain ⟨b, ib, rfl⟩ := R.surj b hb
    obtain ⟨d, id, rfl⟩ := R.surj d hd
    obtain ⟨t, ht, k⟩ := tri_mem C R hn ia ib id ab bd ad
    have := h2 t ht
    have : dis t s = false := by cases k : dis t s <;> simp_all
    obtain ⟨m, m1, m2⟩ := not_dis this
    rcases k m m1 with rfl | rfl | rfl
    exacts [Or.inl ⟨m, ia, rfl, m2⟩, Or.inr (Or.inl ⟨m, ib, rfl, m2⟩), Or.inr (Or.inr ⟨m, id, rfl, m2⟩)])
  push Not at k
  obtain ⟨u, hu, v, hv, p, hm, nu, nv⟩ := k
  obtain ⟨a, ha, b, hb, hF, hm, ho⟩ := edge_mem C R hn hu hv hm
  have sa : s.testBit a = false := by
    rw [← Bool.not_eq_true]; intro h
    rcases ho with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [nu ⟨a, ha, rfl, h⟩, nv ⟨a, ha, rfl, h⟩]
  have sb : s.testBit b = false := by
    rw [← Bool.not_eq_true]; intro h
    rcases ho with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [nv ⟨b, hb, rfl, h⟩, nu ⟨b, hb, rfl, h⟩]
  have hs : hits s (16 * a + b) = false := by rw [hits, fst_eq (by omega), snd_eq (by omega), tb_eq, tb_eq, sa, sb]; rfl
  obtain ⟨ps, nd, S⟩ := S
  have hd : Is mk n f (16 * a + b) p := ⟨a, ha, b, hb, rfl, hm⟩
  by_cases hp : p ∈ ps
  · have hc : ∀ g ∈ gs, Rel mk n f g p → compat e (16 * a + b) g = true := by
      intro g hg hr
      refine allL_iff.2 fun d hd => ?_
      obtain ⟨a', ha', b', hb', rfl, hm'⟩ := hr.2 d hd
      have hit := h g hg _ hd
      rw [hits, fst_eq (by omega), snd_eq (by omega), tb_eq, tb_eq] at hit
      refine compat_of C R hn ha hb ha' hb' hm hm' (fun e => ?_) fun e => ?_
      · obtain rfl := R.inj _ ha' _ ha e
        obtain rfl := R.inj _ hb' _ hb (C.mate _ _ _ _ hm' hm)
        rw [sa, sb] at hit; exact absurd hit (by decide)
      · obtain rfl := R.inj _ ha' _ hb e
        obtain rfl := R.inj _ hb' _ ha (C.mate _ _ _ _ hm' (C.mk_symm _ _ _ hm))
        rw [sa, sb] at hit; exact absurd hit (by decide)
    obtain ⟨gs', h1, h2⟩ := adds_complete hd S hp hc []
    exact ⟨gs', (mem_kids hF hs).1 gs' h2, ps, nd, h1⟩
  · refine ⟨[16 * a + b] :: gs, (mem_kids hF hs).2 ?_, p :: ps, List.nodup_cons.2 ⟨hp, nd⟩, List.Forall₂.cons ⟨by simp, ?_⟩ S⟩
    · rw [len_eq, S.length_eq]
      refine C.few (p :: ps) (List.nodup_cons.2 ⟨hp, nd⟩) fun q hq => ?_
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨_, R.mem a ha, _, R.mem b hb, hm⟩
      · obtain ⟨g, -, hg⟩ := forall₂_right S hq
        obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil g hg.1
        obtain ⟨a, ha, b, hb, -, hm⟩ := hg.2 d hd
        exact ⟨_, R.mem a ha, _, R.mem b hb, hm⟩
    · intro d hd'; rw [List.mem_singleton] at hd'; rw [hd']; exact hd

/-! ### The walk through the tree -/

theorem thr_sound {r : State → List ℕ → Option (List ℕ)} (hr : ∀ gs cs cs', r gs cs = some cs' → ¬Sat mk n f gs) {l : List State} {cs cs' : List ℕ}
    (h : thr r l cs = some cs') : ∀ gs ∈ l, ¬Sat mk n f gs := by
  induction l generalizing cs with
  | nil => simp
  | cons g l ih =>
    rw [thr] at h
    cases k : r g cs with
    | none => simp [k] at h
    | some c =>
      rw [k] at h
      intro gs hg
      rcases List.mem_cons.1 hg with rfl | hg
      exacts [hr _ _ _ k, ih h gs hg]

theorem adjB_iff (R : Rep adj W n f e) {a b : ℕ} (ha : a < n) (hb : b < n) (h : adjB e a b = true) : adj (f a) (f b) := by
  rw [adjB, tb_eq] at h; exact (R.adj a ha b hb).1 h

theorem nb_ne {a b : ℕ} (h : (!Nat.beq a b) = true) : a ≠ b := by
  intro e; rw [e] at h; simp at h

theorem run_sound (C : Conf adj mk W L) (R : Rep adj W n f e) (hn : n ≤ 16) (F T : List ℕ) (hF : F = free e (pairs e n []))
    (hT : T = tris e (pairs e n [])) (fuel : ℕ) : ∀ gs cs cs', run n L e F T fuel gs cs = some cs' → ¬Sat mk n f gs := by
  induction fuel with
  | zero => intro gs cs cs' h; simp [run] at h
  | succ fuel ih =>
    intro gs cs cs' h S
    cases cs with
    | nil => simp [run] at h
    | cons c cs =>
      rw [run, force_eq] at h
      generalize Nat.div c 4 = s at h
      have ne : ∀ {a b : ℕ}, a ≠ b → a < n → b < n → f a ≠ f b := fun k ha hb e => k (R.inj _ ha _ hb e)
      split at h
      · cases g : good n e T gs s
        · rw [g] at h; simp at h
        · rw [g, Bool.cond_true] at h
          obtain ⟨gs', h1, h2⟩ := kids_complete C R hn S (hT ▸ g)
          exact thr_sound ih h gs' (hF ▸ h1) h2
      · cases g : pentOk e gs s
        · rw [g] at h; simp at h
        · simp only [pentOk, Bool.and_eq_true] at g
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, n1⟩, n2⟩, n3⟩, n4⟩, n5⟩, m1⟩, m2⟩, m3⟩ := g
          obtain ⟨p, ha, hb, m1⟩ := marked_sound C hn S (dig_lt _ _) (dig_lt _ _) m1
          obtain ⟨q, -, hc, m2⟩ := marked_sound C hn S (dig_lt _ _) (dig_lt _ _) m2
          obtain ⟨r, hd, he, m3⟩ := marked_sound C hn S (dig_lt _ _) (dig_lt _ _) m3
          exact C.ring _ _ _ _ _ _ _ _ (adjB_iff R ha hb a1) (adjB_iff R hb hc a2) (adjB_iff R hc hd a3) (adjB_iff R hd he a4)
            (adjB_iff R he ha a5) (ne (nb_ne n1) ha hc) (ne (nb_ne n2) ha hd) (ne (nb_ne n3) hb hd) (ne (nb_ne n4) hb he) (ne (nb_ne n5) hc he) m1 m2 m3
      · cases g : secOk e gs s
        · rw [g] at h; simp at h
        · simp only [secOk, Bool.and_eq_true] at g
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨n0, m1⟩, m2⟩, m3⟩, m4⟩, a1⟩, a2⟩, a3⟩, a4⟩, n1⟩, n2⟩ := g
          obtain ⟨ps, nd, S⟩ := S
          obtain ⟨X, Y, XY, hX, hY⟩ := forall₂_two S nd (nb_ne n0) (by intro h; rw [h] at m1; simp [inG] at m1)
            (by intro h; rw [h] at m3; simp [inG] at m3)
          obtain ⟨hv, hp, m1⟩ := inG_sound C hn hX.2 (dig_lt _ _) (dig_lt _ _) m1
          obtain ⟨ha, ha', m2⟩ := inG_sound C hn hX.2 (dig_lt _ _) (dig_lt _ _) m2
          obtain ⟨hw, hq, m3⟩ := inG_sound C hn hY.2 (dig_lt _ _) (dig_lt _ _) m3
          obtain ⟨hb, hb', m4⟩ := inG_sound C hn hY.2 (dig_lt _ _) (dig_lt _ _) m4
          exact C.five _ _ _ _ _ _ _ _ _ _ m1 m2 m3 m4 XY (adjB_iff R hv hw a1) (adjB_iff R ha' hq a2) (adjB_iff R hb' hp a3) (adjB_iff R ha hb a4)
            (ne (nb_ne n1) hp hw) (ne (nb_ne n2) hq hv)
      · cases g : T.isEmpty && Nat.beq L 3
        · rw [g] at h; simp at h
        · rw [g, Bool.cond_true] at h
          rw [Bool.and_eq_true, List.isEmpty_iff, Nat.beq_eq] at g
          split at h
          · simp at h
          · rename_i l hl
            obtain ⟨ps, nd, S⟩ := S
            obtain ⟨gs', h1, h2⟩ := seconds_complete S (fun d p hd => by
              obtain ⟨a, ha, b, hb, rfl, hm⟩ := hd
              obtain ⟨u, hu, v, hv, hm', n1, n2⟩ := C.second g.2 (by
                intro a ha b hb d hd ab bd ad
                obtain ⟨a, ia, rfl⟩ := R.surj a ha
                obtain ⟨b, ib, rfl⟩ := R.surj b hb
                obtain ⟨d, id, rfl⟩ := R.surj d hd
                obtain ⟨t, ht, -⟩ := tri_mem C R hn ia ib id ab bd ad
                rw [← hT, g.1] at ht; simp at ht) _ (R.mem a ha) _ (R.mem b hb) p hm
              obtain ⟨a', ha', b', hb', hF', hm2, ho⟩ := edge_mem C R hn hu hv hm'
              refine ⟨16 * a' + b', hF ▸ hF', ⟨a', ha', b', hb', rfl, hm2⟩, ?_⟩
              have hs := C.mk_symm _ _ _ hm
              have hs' := C.mk_symm _ _ _ hm'
              have n3 : v ≠ f b := fun e => n1 (C.mate _ _ _ _ (e ▸ hs') hs)
              have n4 : v ≠ f a := fun e => n2 (C.mate _ _ _ _ (e ▸ hs') hm)
              have : dis (nb e (16 * a' + b')) (nb e (16 * a + b)) = true := by
                rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                exacts [compat_of C R hn ha' hb' ha hb hm2 hm n1.symm n4.symm, compat_of C R hn ha' hb' ha hb hm2 hm n4.symm n1.symm]
              simp [compat, allL, this]) [] s hl
            exact thr_sound ih h gs' h2 ⟨ps, nd, h1⟩

theorem core_of (C : Conf adj mk W L) (R : Rep adj W n f e) : core n e = true := by
  rw [core, all_iff]
  intro i hi
  rw [force_eq, any_iff]
  obtain ⟨a, ha, b, hb, h1, h2, h3, h4⟩ := C.core _ (R.mem i hi)
  obtain ⟨a, ia, rfl⟩ := R.surj a ha
  obtain ⟨b, ib, rfl⟩ := R.surj b hb
  refine ⟨a, ia, ?_⟩
  rw [tb_eq, (R.adj i hi a ia).2 h1, Bool.cond_true]
  have : Nat.beq (Nat.land (row e i) (Nat.lor (row e a) (bit a))) (row e i) = false := by
    rw [← Bool.not_eq_true, Nat.beq_eq]
    intro k
    have k := congrArg (·.testBit b) k
    simp only [land_eq, lor_eq, Nat.testBit_and, Nat.testBit_or, tb_bit, (R.adj i hi b ib).2 h2, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at k
    rcases k with k | k
    · exact h4 ((R.adj a ia b ib).1 k)
    · exact h3 (by rw [k])
  rw [this]; rfl

theorem refC_sound {l cs : List ℕ} (h : refC n L l cs = true) (hn : n ≤ 16) (he : e ∈ l) (C : Conf adj mk W L) (R : Rep adj W n f e) : False := by
  induction l generalizing cs with
  | nil => simp at he
  | cons x l ih =>
    rw [refC] at h
    simp only [forceL_eq] at h
    rcases List.mem_cons.1 he with rfl | he
    · rw [core_of C R, Bool.cond_true] at h
      split at h
      · simp at h
      · rename_i k
        exact run_sound C R hn _ _ rfl rfl _ _ _ _ k ⟨[], List.nodup_nil, List.Forall₂.nil⟩
    · cases c : core n x
      · rw [c] at h; exact ih h he
      · rw [c, Bool.cond_true] at h
        split at h
        · simp at h
        · exact ih h he

/-- **No configuration** of `n + 1` rays with at most `L` normals, if the check was successful. -/
theorem no_conf {N : ℕ} {l : List ℕ} {D : List (List ℕ)} (hn : n ≤ 9) (hl : Lists n N l) (h : ∀ i < N, ref n L l D i 1 = true)
    (hW : W.card = n + 1) : ¬Conf adj mk W L := by
  intro C
  have : Nonempty V := ⟨(Finset.card_pos.1 (by omega : 0 < W.card)).choose⟩
  obtain ⟨i, hi, e, he, f, R⟩ := exists_cand C.four hn (hl C.four) hW
  exact refC_sound (all_iff.1 (h i hi) 0 (by norm_num)) (by omega) he C R

end

end SwitchOffCap
