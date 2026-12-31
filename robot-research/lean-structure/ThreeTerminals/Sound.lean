import ThreeTerminals.Check

/-! # The checker is sound

`G` is a graph without a 4-cycle in which every vertex lies in a triangle.  If the data pass, no representative embeds in a graph
that violates the conclusion of `Search14`; the first representative has no edges, so there is no such graph. -/

namespace ThreeTerminals

theorem beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b := by rw [Nat.beq_eq]
theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := by rw [Nat.blt_eq]

/-! ### Meaning of the functions -/

theorem tb_eq (x k : ℕ) : tb x k = x.testBit k := by
  have h : ∀ y, Nat.beq (Nat.land y 1) 1 = y.testBit 0 := fun y => by
    change Nat.beq (y &&& 1) 1 = _
    rw [Nat.and_one_is_mod, Nat.testBit_zero, Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]
  rw [tb, h]
  change (x >>> k).testBit 0 = _
  rw [Nat.testBit_shiftRight, add_zero]

theorem tb_zero (k : ℕ) : tb 0 k = false := by rw [tb_eq, Nat.zero_testBit]
theorem tb_lor (x y k : ℕ) : tb (Nat.lor x y) k = (tb x k || tb y k) := by
  simp only [tb_eq]; exact Nat.testBit_or x y k
theorem tb_land (x y k : ℕ) : tb (Nat.land x y) k = (tb x k && tb y k) := by
  simp only [tb_eq]; exact Nat.testBit_and x y k
theorem tb_xor (x y k : ℕ) : tb (Nat.xor x y) k = (tb x k ^^ tb y k) := by
  simp only [tb_eq]; exact Nat.testBit_xor x y k
theorem tb_one (a k : ℕ) : tb (Nat.shiftLeft 1 a) k = decide (a = k) := by
  rw [tb_eq]; change (1 <<< a).testBit k = _; rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem eq_zero_iff {x : ℕ} : x = 0 ↔ ∀ k, tb x k = false :=
  ⟨fun h k => by rw [h, tb_zero], fun h => Nat.eq_of_testBit_eq fun k => by rw [← tb_eq, h, Nat.zero_testBit]⟩

theorem allB_iff {p : ℕ → Bool} {n : ℕ} : allB p n = true ↔ ∀ k < n, p k = true := by
  induction n with
  | zero => simp [allB]
  | succ n ih =>
    rw [allB, Bool.and_eq_true, ih]
    exact ⟨fun h k hk => by rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h' | rfl; exacts [h.2 k h', h.1],
      fun h => ⟨h n (by omega), fun k hk => h k (by omega)⟩⟩

theorem tb_orB {f : ℕ → ℕ} {n b : ℕ} : tb (orB f n) b = true ↔ ∃ k < n, tb (f k) b = true := by
  induction n with
  | zero => simp [orB, tb_zero]
  | succ n ih =>
    rw [orB, tb_lor, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨k, hk, h⟩)
      exacts [⟨n, by omega, h⟩, ⟨k, by omega, h⟩]
    · rintro ⟨k, hk, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h' | rfl
      exacts [Or.inr ⟨k, h', h⟩, Or.inl h]

theorem force_eq {α : Type} (f : ℕ → α) (x : ℕ) : force f x = f x := by cases x <;> rfl

theorem tb_nb {K i b : ℕ} : tb (nb K i) b = (decide (b < 16) && aj K i b) := by
  rw [nb, aj, tb_eq, tb_eq]
  change ((K >>> (16 * i)) % 2 ^ 16).testBit b = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  rfl

theorem tb_stp {K n x b : ℕ} : tb (stp K n x) b = true ↔ ∃ a < n, tb x a = true ∧ b < 16 ∧ aj K a b = true := by
  rw [stp, tb_orB]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  cases h : tb x a
  · simp [tb_zero]
  · simp [tb_nb]

/-- The digits read by `edges`. -/
def dig : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, x => if x % 256 = 0 then [] else x % 256 :: dig k (x / 256)

theorem dig_lt {e : ℕ} : ∀ {k x : ℕ}, e ∈ dig k x → e < 256
  | 0, _, h => by simp [dig] at h
  | k + 1, x, h => by
    rw [dig] at h
    split_ifs at h with h0
    · simp at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact Nat.mod_lt _ (by norm_num)
      · exact dig_lt h

theorem edges_spec {p : ℕ → Bool} : ∀ {k x : ℕ}, edges p k x = true → ∀ e ∈ dig k x, p e = true
  | 0, _, h => by simp [edges] at h
  | k + 1, x, h => by
    intro e he
    rw [dig] at he
    rw [edges, force_eq] at h
    change (bif Nat.beq (x % 256) 0 then true else p (x % 256) && edges p k (x / 256)) = true at h
    split_ifs at he with h0
    · simp at he
    · rw [show Nat.beq (x % 256) 0 = false from by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact h0, Bool.cond_false, Bool.and_eq_true] at h
      rcases List.mem_cons.1 he with rfl | he
      exacts [h.1, edges_spec h.2 e he]

theorem aj_ed {i j a b : ℕ} (hi : i < 16) (hj : j < 16) (_ha : a < 16) (hb : b < 16) :
    aj (ed i j) a b = true ↔ (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  rw [aj, ed, tb_lor, tb_one, tb_one, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]
  change 16 * i + j = 16 * a + b ∨ 16 * j + i = 16 * a + b ↔ _
  omega

theorem aj_lor {x y a b : ℕ} : aj (Nat.lor x y) a b = (aj x a b || aj y a b) := tb_lor _ _ _

theorem aj_graphOf {a b : ℕ} (ha : a < 16) (hb : b < 16) : ∀ {k x : ℕ}, aj (graphOf k x) a b = true ↔
    ∃ e ∈ dig k x, (a = e / 16 ∧ b = e % 16) ∨ (a = e % 16 ∧ b = e / 16)
  | 0, _ => by simp [graphOf, dig, aj, tb_zero]
  | k + 1, x => by
    rw [graphOf, force_eq, dig]
    change aj (bif Nat.beq (x % 256) 0 then 0 else Nat.lor (ed (x % 256 / 16) (x % 256 % 16)) (graphOf k (x / 256))) a b = true ↔ _
    by_cases h0 : x % 256 = 0
    · rw [ite_eq_left h0, h0]; simp [aj, tb_zero]
    · rw [ite_eq_right h0, show Nat.beq (x % 256) 0 = false from by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact h0, Bool.cond_false, aj_lor,
        Bool.or_eq_true, aj_ed (by omega) (by omega) ha hb, aj_graphOf ha hb]
      simp

theorem graphOf_symm {k x a b : ℕ} (ha : a < 16) (hb : b < 16) (h : aj (graphOf k x) a b = true) : aj (graphOf k x) b a = true := by
  obtain ⟨e, he, h⟩ := (aj_graphOf ha hb).1 h
  exact (aj_graphOf hb ha).2 ⟨e, he, by tauto⟩

theorem dg_lt (w a : ℕ) : dg w a < 16 := Nat.mod_lt _ (by norm_num)

theorem goJ_spec {c : ℕ → ℕ → Bool} {bad : ℕ} {cont : List ℕ → Bool} : ∀ {j : ℕ} {ws : List ℕ}, goJ c bad cont j ws = true →
    (∀ j' < j, tb bad j' = false → ∃ w, c j' w = true) ∧ ∃ ws', cont ws' = true
  | 0, ws, h => ⟨fun _ hj => absurd hj (by omega), ws, h⟩
  | j + 1, ws, h => by
    rw [goJ.eq_def] at h
    simp only at h
    cases hb : tb bad j
    · rw [hb, Bool.cond_false] at h
      match ws, h with
      | w :: ws, h =>
        rw [Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := goJ_spec h.2
        refine ⟨fun j' hj' hb' => ?_, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h' | rfl
        exacts [h1 j' h' hb', ⟨w, h.1⟩]
    · rw [hb, Bool.cond_true] at h
      obtain ⟨h1, h2⟩ := goJ_spec h
      refine ⟨fun j' hj' hb' => ?_, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h' | rfl
      · exact h1 j' h' hb'
      · rw [hb] at hb'; exact absurd hb' (by decide)

theorem goI_spec {c : ℕ → ℕ → ℕ → Bool} {bad : ℕ → ℕ} : ∀ {i : ℕ} {ws : List ℕ}, goI c bad i ws = true →
    ∀ i' < i, ∀ j < i', tb (bad i') j = false → ∃ w, c i' j w = true
  | 0, _, _ => fun _ hi => absurd hi (by omega)
  | i + 1, ws, h => by
    rw [goI, force_eq] at h
    obtain ⟨h1, ws', h2⟩ := goJ_spec h
    intro i' hi' j hj hb
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h' | rfl
    exacts [goI_spec h2 i' h' j hj hb, h1 j hj hb]

/-! ### Embeddings -/

variable {W : Type} {G : SimpleGraph W} {n : ℕ}

/-- `f` numbers the vertices of `G` by the labels below `n`, and `G` has the edges of the code `K`. -/
structure Emb (G : SimpleGraph W) (n K : ℕ) (f : ℕ → W) : Prop where
  inj : ∀ i < n, ∀ j < n, f i = f j → i = j
  surj : ∀ w, ∃ i < n, f i = w
  adj : ∀ i < n, ∀ j < n, aj K i j = true → G.Adj (f i) (f j)

theorem chk_sound {t : Tree} {d N q H w : ℕ} (hn : n ≤ 16) {f : ℕ → W} (hf : Emb G n H f) (h : chk t d N n q H w = true) :
    ∃ q', q < q' ∧ q' < N ∧ ∃ f', Emb G n (graphOf 64 (t.get d q')) f' := by
  rw [chk, force_eq, force_eq, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h1'⟩, h2⟩, h3⟩ := h
  have h2 : orB (fun a => Nat.shiftLeft 1 (dg w a)) n = 2 ^ n - 1 := by
    rw [beq_iff.1 h2]; change (1 <<< n) - 1 = _; rw [Nat.one_shiftLeft]
  have dn : ∀ a < n, dg w a < n := fun a ha => by
    have : tb (2 ^ n - 1) (dg w a) = true := by rw [← h2, tb_orB]; exact ⟨a, ha, by rw [tb_one]; simp⟩
    rw [tb_eq, Nat.testBit_two_pow_sub_one] at this; simpa using this
  have ds : ∀ b < n, ∃ a < n, dg w a = b := fun b hb => by
    have : tb (2 ^ n - 1) b = true := by rw [tb_eq, Nat.testBit_two_pow_sub_one]; simpa using hb
    rw [← h2, tb_orB] at this
    obtain ⟨a, ha, h⟩ := this
    exact ⟨a, ha, by rw [tb_one] at h; simpa using h⟩
  have di : ∀ a < n, ∀ b < n, dg w a = dg w b → a = b := by
    let g : Fin n → Fin n := fun a => ⟨dg w a, dn a a.2⟩
    have : Function.Injective g := Finite.injective_iff_surjective.2 fun b => by
      obtain ⟨a, ha, h⟩ := ds b b.2; exact ⟨⟨a, ha⟩, Fin.ext h⟩
    intro a ha b hb e
    exact congrArg Fin.val (this (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) (Fin.ext e))
  refine ⟨Nat.shiftRight w 64, blt_iff.1 h1, blt_iff.1 h1', fun a => f (dg w a), ⟨?_, ?_, ?_⟩⟩
  · intro i hi j hj e; exact di i hi j hj (hf.inj _ (dn i hi) _ (dn j hj) e)
  · intro v
    obtain ⟨b, hb, rfl⟩ := hf.surj v
    obtain ⟨a, ha, rfl⟩ := ds b hb
    exact ⟨a, ha, rfl⟩
  · intro i hi j hj h
    obtain ⟨e, he, h⟩ := (aj_graphOf (by omega) (by omega)).1 h
    have h3 := edges_spec h3 e he
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hf.adj _ (dn _ hi) _ (dn _ hj) h3
    · exact (hf.adj _ (dn _ hj) _ (dn _ hi) h3).symm

/-- A graph violating the conclusion of `Search14`. -/
def Goal (G : SimpleGraph W) (n : ℕ) : Prop := ∀ m : Fin 3 → W, PairFull (graphTyp G m) → s000 ∉ graphTyp G m →
  Has 13 g13a G ∨ Has 13 g13b G ∨ Has 13 g13c G ∨ n = 14 ∧ (s111 ∈ graphTyp G m ∨ Has 14 g14 G)

/-! ### A graph equal to a representative -/

/-- `G` is exactly the graph of the code. -/
def Exact (G : SimpleGraph W) (n K : ℕ) (f : ℕ → W) : Prop := ∀ i < n, ∀ j < n, G.Adj (f i) (f j) → aj K i j = true

theorem patOK_sound {K k : ℕ} {rows : List ℕ} {e : ℕ} {f : ℕ → W} (hf : Emb G n K f) (h : patOK K n k rows e = true) :
    Has k rows G := by
  rw [patOK, allB_iff] at h
  have h1 : ∀ a < k, dg e a < n ∧ ∀ b < k, (a = b ∨ dg e a ≠ dg e b) ∧ (bit rows a b = true → aj K (dg e a) (dg e b) = true) := by
    intro a ha
    have := h a ha
    rw [Bool.and_eq_true, allB_iff, Nat.blt_eq] at this
    refine ⟨this.1, fun b hb => ?_⟩
    have := this.2 b hb
    rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true', Bool.not_eq_true', Bool.eq_false_iff,
      ne_eq, Nat.beq_eq] at this
    exact ⟨this.1, fun hb => this.2.resolve_left (by rw [hb]; decide)⟩
  refine ⟨fun a => f (dg e a), fun a b hab => ?_, fun a b hb => ?_⟩
  · have := hf.inj _ (h1 a a.2).1 _ (h1 b b.2).1 hab
    exact Fin.ext ((((h1 a a.2).2 b b.2).1).resolve_right fun h => h this)
  · exact hf.adj _ (h1 a a.2).1 _ (h1 b b.2).1 (((h1 a a.2).2 b b.2).2 hb)

section leaf
variable {x : ℕ} {f : ℕ → W}

theorem triOK_sound {T : List ℕ} (h : triOK (graphOf 64 x) x n T = true) (hn : n ≤ 16) :
    (∀ i < 16, ∀ j < 16, aj (graphOf 64 x) i j = true → i < n ∧ j < n) ∧
    ∀ i < n, ∀ j < n, ∀ k < n, aj (graphOf 64 x) i j = true → aj (graphOf 64 x) i k = true → aj (graphOf 64 x) j k = true →
      ∃ t ∈ T, ∀ b, tb t b = true → b = i ∨ b = j ∨ (b < 16 ∧ aj (graphOf 64 x) i b = true ∧ aj (graphOf 64 x) j b = true) := by
  have key : ∀ e ∈ dig 64 x, e / 16 < n ∧ e % 16 < n ∧ (Nat.land (nb (graphOf 64 x) (e / 16)) (nb (graphOf 64 x) (e % 16)) = 0 ∨
      ∃ t ∈ T, t = Nat.lor (Nat.lor (Nat.shiftLeft 1 (e / 16)) (Nat.shiftLeft 1 (e % 16)))
        (Nat.land (nb (graphOf 64 x) (e / 16)) (nb (graphOf 64 x) (e % 16)))) := by
    intro e he
    have := edges_spec h e he
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.blt_eq, Nat.beq_eq, List.any_eq_true] at this
    refine ⟨this.1.1, this.1.2, this.2.imp id ?_⟩
    rintro ⟨t, ht, e⟩; exact ⟨t, ht, beq_iff.1 e⟩
  constructor
  · intro i hi j hj h
    obtain ⟨e, he, h⟩ := (aj_graphOf hi hj).1 h
    have := key e he
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨this.1, this.2.1⟩, ⟨this.2.1, this.1⟩]
  · intro i hi j hj k hk h1 h2 h3
    obtain ⟨e, he, h⟩ := (aj_graphOf (by omega) (by omega)).1 h1
    obtain ⟨-, -, h'⟩ := key e he
    have hz : tb (Nat.land (nb (graphOf 64 x) (e / 16)) (nb (graphOf 64 x) (e % 16))) k = true := by
      rw [tb_land, tb_nb, tb_nb]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h2, h3, show k < 16 by omega]
    rcases h' with h' | ⟨t, ht, rfl⟩
    · rw [h', tb_zero] at hz; exact absurd hz (by decide)
    · refine ⟨_, ht, fun b hb => ?_⟩
      rw [tb_lor, tb_lor, tb_one, tb_one, tb_land, tb_nb, tb_nb] at hb
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff] at hb
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hb with (hb | hb) | ⟨⟨hb, h4⟩, -, h5⟩
        exacts [Or.inl hb.symm, Or.inr (Or.inl hb.symm), Or.inr (Or.inr ⟨hb, h4, h5⟩)]
      · rcases hb with (hb | hb) | ⟨⟨hb, h4⟩, -, h5⟩
        exacts [Or.inr (Or.inl hb.symm), Or.inl hb.symm, Or.inr (Or.inr ⟨hb, h5, h4⟩)]

/-- The vertices with labels in `c`. -/
def setOf' (n : ℕ) (f : ℕ → W) (c : ℕ) : Set W := {w | ∃ i < n, tb c i = true ∧ f i = w}

theorem mem_setOf' {K : ℕ} (hf : Emb G n K f) {c i : ℕ} (hi : i < n) : f i ∈ setOf' n f c ↔ tb c i = true :=
  ⟨fun ⟨j, hj, h, e⟩ => hf.inj j hj i hi e ▸ h, fun h => ⟨i, hi, h, rfl⟩⟩

theorem colOK_sound {T : List ℕ} {c : ℕ} (hsq : SevenApart.NoSquare G) (hn : n ≤ 16) (hf : Emb G n (graphOf 64 x) f)
    (hx : Exact G n (graphOf 64 x) f) (hT : triOK (graphOf 64 x) x n T = true) (h : colOK (graphOf 64 x) n T c = true) :
    (∀ a ∈ setOf' n f c, ∀ b ∈ setOf' n f c, ¬G.Adj a b) ∧ ∀ t, G.IsNClique 3 t → ∃ a ∈ t, a ∈ setOf' n f c := by
  classical
  obtain ⟨T1, T2⟩ := triOK_sound hT hn
  rw [colOK, Bool.and_eq_true, allB_iff, List.all_eq_true] at h
  constructor
  · rintro _ ⟨i, hi, ci, rfl⟩ _ ⟨j, hj, cj, rfl⟩ hij
    have h1 := h.1 i hi
    rw [ci, Bool.not_true, Bool.false_or, Nat.beq_eq] at h1
    have := (eq_zero_iff.1 h1) j
    rw [tb_land, tb_nb, hx i hi j hj hij, cj] at this
    simp at this; omega
  · intro t ht
    obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
    obtain ⟨i, hi, rfl⟩ := hf.surj a
    obtain ⟨j, hj, rfl⟩ := hf.surj b
    obtain ⟨k, hk, rfl⟩ := hf.surj d
    obtain ⟨t, ht, h2⟩ := T2 i hi j hj k hk (hx i hi j hj ab) (hx i hi k hk ad) (hx j hj k hk bd)
    have h3 := h.2 t ht
    rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.beq_eq, eq_zero_iff] at h3
    push Not at h3
    obtain ⟨b, hb⟩ := h3
    rw [Bool.ne_false_iff, tb_land, Bool.and_eq_true] at hb
    rcases h2 b hb.1 with rfl | rfl | ⟨b16, h4, h5⟩
    · exact ⟨f b, by simp, b, hi, hb.2, rfl⟩
    · exact ⟨f b, by simp, b, hj, hb.2, rfl⟩
    · have bn := (T1 i (by omega) b b16 h4).2
      have : f b = f k := by
        by_contra hne
        exact hsq (f i) (f b) (f j) (f k) ab.ne hne (hf.adj i hi b bn h4) (hf.adj j hj b bn h5).symm bd ad.symm
      exact ⟨f k, by simp, b, bn, hb.2, this⟩

theorem meetW_spec {i j k : ℕ} (hk : k < 16) : ∀ {W : List ℕ}, tb (meetW i j W) k = false →
    ∃ c ∈ W, tb c i = false ∧ tb c j = false ∧ tb c k = false
  | [], h => by
    rw [meetW, tb_eq, show (65535 : ℕ) = 2 ^ 16 - 1 by norm_num, Nat.testBit_two_pow_sub_one] at h
    simp at h; omega
  | c :: W, h => by
    rw [meetW] at h
    cases hc : tb c i || tb c j
    · rw [hc, Bool.cond_false, tb_land, Bool.and_eq_false_iff] at h
      rw [Bool.or_eq_false_iff] at hc
      rcases h with h | h
      · exact ⟨c, by simp, hc.1, hc.2, h⟩
      · obtain ⟨c, hc, h⟩ := meetW_spec hk h; exact ⟨c, by simp [hc], h⟩
    · rw [hc, Bool.cond_true] at h
      obtain ⟨c, hc, h⟩ := meetW_spec hk h; exact ⟨c, by simp [hc], h⟩

theorem bit_rowsOf {K i j : ℕ} (hi : i < n) (hj : j < 16) : bit (rowsOf K n) i j = aj K i j := by
  rw [bit, rowsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some, ← tb_eq,
    tb_nb]
  simp [hj]

/-- Three labels, no two joined: one of the outcomes. -/
theorem leaf_triple {T Ws : List ℕ} {E : List (ℕ × ℕ × ℕ)} (hn : n ≤ 16) (h : leafOK (graphOf 64 x) x n T Ws E = true) {i j k : ℕ}
    (hi : i < n) (hj : j < i) (hk : k < j) (h1 : aj (graphOf 64 x) i j = false) (h2 : aj (graphOf 64 x) i k = false)
    (h3 : aj (graphOf 64 x) j k = false) :
    (∃ c ∈ Ws, tb c i = false ∧ tb c j = false ∧ tb c k = false) ∨ ∃ r e, excOK (graphOf 64 x) n T i j k r e = true := by
  rw [leafOK, Bool.and_eq_true, allB_iff] at h
  have h := allB_iff.1 (h.2 i hi) j hj
  rw [h1, Bool.false_or, Bool.or_eq_true] at h
  rcases h with h | h
  · left
    apply meetW_spec (by omega)
    have := eq_zero_iff.1 (beq_iff.1 h) k
    have e1 : tb (Nat.sub (Nat.shiftLeft 1 j) 1) k = true := by
      rw [tb_eq]; change ((1 <<< j) - 1).testBit k = true
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]; simpa using hk
    have e2 : tb 65535 k = true := by
      rw [tb_eq, show (65535 : ℕ) = 2 ^ 16 - 1 by norm_num, Nat.testBit_two_pow_sub_one]; simp; omega
    rw [tb_land, tb_land, tb_xor, tb_lor, tb_nb, tb_nb, h2, h3, e1, e2] at this
    simpa using this
  · have h := allB_iff.1 h k hk
    rw [h2, h3, Bool.or_false, Bool.or_false, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true] at h
    rcases h with h | ⟨e, -, h⟩
    · exact Or.inl (meetW_spec (by omega) h)
    · rw [Bool.and_eq_true] at h; exact Or.inr ⟨_, _, h.2⟩

theorem leaf_sound {T Ws : List ℕ} {E : List (ℕ × ℕ × ℕ)} (hsq : SevenApart.NoSquare G) (hn : n ≤ 16)
    (hf : Emb G n (graphOf 64 x) f) (hx : Exact G n (graphOf 64 x) f) (h : leafOK (graphOf 64 x) x n T Ws E = true) : Goal G n := by
  classical
  intro m hp h0
  have h' := h
  rw [leafOK, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hT, hW⟩, -⟩ := h
  -- the labels of the marks
  have hl : ∀ a, ∃ i < n, f i = m a := fun a => hf.surj _
  choose l ln le using hl
  have ne : ∀ a b, a ≠ b → l a ≠ l b := fun a b hab e => by
    obtain ⟨s, ⟨c, -, -, hs⟩, h1, h2⟩ := hp a b hab true false
    have := (hs b).2 (by rw [← le b, ← e, le a]; exact (hs a).1 h1)
    rw [h2] at this; exact absurd this (by decide)
  have na : ∀ a b, a ≠ b → aj (graphOf 64 x) (l a) (l b) = false := fun a b hab => by
    obtain ⟨s, ⟨c, hc, -, hs⟩, h1, h2⟩ := hp a b hab true true
    rw [Bool.eq_false_iff]; intro e
    have := hf.adj _ (ln a) _ (ln b) e
    rw [le, le] at this
    exact hc _ ((hs a).1 h1) _ ((hs b).1 h2) this
  -- in descending order
  obtain ⟨p, q, r, pq, pr, qr, hall, o1, o2⟩ : ∃ p q r : Fin 3, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ (∀ a, a = p ∨ a = q ∨ a = r) ∧ l q < l p ∧ l r < l q := by
    have h01 := ne 0 1 (by decide)
    have h02 := ne 0 2 (by decide)
    have h12 := ne 1 2 (by decide)
    rcases lt_or_gt_of_ne h01 with a | a <;> rcases lt_or_gt_of_ne h02 with b | b <;> rcases lt_or_gt_of_ne h12 with c | c
    · exact ⟨2, 1, 0, by decide, by decide, by decide, by decide, c, a⟩
    · exact ⟨1, 2, 0, by decide, by decide, by decide, by decide, c, b⟩
    · omega
    · exact ⟨1, 0, 2, by decide, by decide, by decide, by decide, a, b⟩
    · exact ⟨2, 0, 1, by decide, by decide, by decide, by decide, b, a⟩
    · omega
    · exact ⟨0, 2, 1, by decide, by decide, by decide, by decide, b, c⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, a, c⟩
  have z : ∀ a, s000 a = false := by decide
  have one : ∀ a, s111 a = true := by decide
  rcases leaf_triple hn h' (ln p) o1 o2 (na p q pq) (na p r pr) (na q r qr) with ⟨c, hc, c1, c2, c3⟩ | ⟨rr, e, he⟩
  · exfalso
    obtain ⟨k1, k2⟩ := colOK_sound hsq hn hf hx hT (hW c hc)
    refine h0 ⟨_, k1, k2, fun a => ?_⟩
    rw [z, ← le a, mem_setOf' hf (ln a)]
    rcases hall a with rfl | rfl | rfl
    exacts [by rw [c1], by rw [c2], by rw [c3]]
  · match rr, he with
    | 0, he => exact Or.inl (patOK_sound hf he)
    | 1, he => exact Or.inr (Or.inl (patOK_sound hf he))
    | 2, he => exact Or.inr (Or.inr (Or.inl (patOK_sound hf he)))
    | 3, he =>
      rw [excOK, Bool.and_eq_true, Nat.beq_eq] at he
      exact Or.inr (Or.inr (Or.inr ⟨he.1, Or.inr (patOK_sound hf he.2)⟩))
    | 4, he =>
      rw [excOK, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq] at he
      obtain ⟨⟨⟨⟨e14, k⟩, c1⟩, c2⟩, c3⟩ := he
      obtain ⟨k1, k2⟩ := colOK_sound hsq hn hf hx hT k
      refine Or.inr (Or.inr (Or.inr ⟨e14, Or.inl ⟨_, k1, k2, fun a => ?_⟩⟩))
      rw [one, ← le a, mem_setOf' hf (ln a)]
      rcases hall a with rfl | rfl | rfl
      exacts [by rw [c1], by rw [c2], by rw [c3]]
    | rr + 5, he =>
      exfalso
      simp only [excOK, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true', List.all_eq_true] at he
      obtain ⟨⟨⟨ha, hb⟩, hab⟩, hO⟩ := he
      have hab : e % 16 ≠ e / 16 % 16 := fun h => by
        rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq] at hab; exact hab h
      obtain ⟨a, ea⟩ : ∃ a, l a = e % 16 := by rcases ha with (h | h) | h <;> exact ⟨_, h.symm⟩
      obtain ⟨b, eb⟩ : ∃ b, l b = e / 16 % 16 := by rcases hb with (h | h) | h <;> exact ⟨_, h.symm⟩
      obtain ⟨s, ⟨c, k1, k2, hs⟩, s1, s2⟩ := hp a b (fun h => hab (by rw [← ea, ← eb, h])) (tb e 8) (tb e 9)
      have g : Good (rowsOf (graphOf 64 x) n) n {i | f i ∈ c} := by
        constructor
        · intro i hi j hj h1 h2
          rw [bit_rowsOf hi (by omega), Bool.eq_false_iff]
          exact fun h => k1 _ h1 _ h2 (hf.adj i hi j hj h)
        · intro i hi j hj k hk h1 h2 h3
          rw [bit_rowsOf hi (by omega)] at h1 h2
          rw [bit_rowsOf (by omega) (by omega)] at h3
          obtain ⟨v, hv, hc⟩ := k2 {f i, f j, f k} (SimpleGraph.is3Clique_iff.2 ⟨_, _, _, hf.adj i hi j (by omega) h1,
            hf.adj i hi k (by omega) h2, hf.adj j (by omega) k (by omega) h3, rfl⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          exacts [Or.inl hc, Or.inr (Or.inl hc), Or.inr (Or.inr hc)]
      obtain ⟨O, hO', -, hb⟩ := enum_complete n g
      have := hO O hO'
      have t1 : ∀ a, tb O (l a) = s a := fun a => by
        rw [tb_eq, Bool.eq_iff_iff, hb _ (ln a), hs]; change f (l a) ∈ c ↔ _; rw [le]
      rw [← ea, ← eb, t1, t1, s1, s2] at this
      simp at this

end leaf

/-! ### One representative -/

theorem adj_ed {K i j : ℕ} {f : ℕ → W} (hn : n ≤ 16) (hf : Emb G n K f) (hi : i < n) (hj : j < n) (h : G.Adj (f i) (f j)) :
    Emb G n (Nat.lor K (ed i j)) f := ⟨hf.inj, hf.surj, fun a ha b hb h' => by
  rw [aj_lor, Bool.or_eq_true, aj_ed (by omega) (by omega) (by omega) (by omega)] at h'
  rcases h' with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hf.adj a ha b hb h', h, h.symm]⟩

theorem repOK_sound {t : Tree} {d N q x : ℕ} {D : List ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ)} (hsq : SevenApart.NoSquare G)
    (hcov : Covered G) (hn : n ≤ 16) (hG : ¬Goal G n) (h : repOK t d N n q x D = true)
    (later : ∀ q', q < q' → q' < N → ∀ f, ¬Emb G n (graphOf 64 (t.get d q')) f) (f : ℕ → W) : ¬Emb G n (graphOf 64 x) f := by
  intro hf
  rw [repOK, force_eq, force_eq] at h
  generalize hK : graphOf 64 x = K at h hf
  have symK : ∀ i < 16, ∀ j < 16, aj K i j = true → aj K j i = true := by rw [← hK]; exact fun i hi j hj => graphOf_symm hi hj
  generalize firstFree K n n = v at h
  -- a walk i - a - b - j and an edge ij give a 4-cycle
  have path3 : ∀ i < n, ∀ j < n, G.Adj (f i) (f j) → aj K i j = false → tb (stp K n (stp K n (nb K i))) j = false := by
    intro i hi j hj hij h0
    rw [Bool.eq_false_iff]; intro hb
    obtain ⟨b, hb, hb', -, h3⟩ := tb_stp.1 hb
    obtain ⟨a, ha, ha', -, h2⟩ := tb_stp.1 hb'
    rw [tb_nb, Bool.and_eq_true] at ha'
    have h1 := ha'.2
    have ib : f i ≠ f b := fun e => by
      have := hf.inj i hi b hb e; subst this; rw [h0] at h3; exact absurd h3 (by decide)
    have aj' : f a ≠ f j := fun e => by
      have := hf.inj a ha j hj e; subst this; rw [h0] at h1; exact absurd h1 (by decide)
    exact hsq (f i) (f a) (f b) (f j) ib aj' (hf.adj i hi a ha h1) (hf.adj a ha b hb h2) (hf.adj b hb j hj h3) hij.symm
  cases hv : Nat.blt v n
  · -- every vertex is in a triangle: add an edge, or the graph is `G`
    rw [hv, Bool.cond_false, Bool.and_eq_true] at h
    by_cases hx : Exact G n K f
    · subst hK; exact hG (leaf_sound hsq hn hf hx h.2)
    · unfold Exact at hx
      push Not at hx
      obtain ⟨i, hi, j, hj, hij, h0⟩ := hx
      rw [ne_eq, Bool.not_eq_true] at h0
      have key : ∀ i < n, ∀ j < i, G.Adj (f i) (f j) → aj K i j = false → False := by
        intro i hi j hj hij h0
        obtain ⟨w, hw⟩ := goI_spec h.1 i hi j hj (by rw [force_eq]; exact path3 i hi j (by omega) hij h0)
        obtain ⟨q', hq, hq', f', hf'⟩ := chk_sound hn (adj_ed hn hf hi (by omega) hij) hw
        exact later q' hq hq' f' hf'
      rcases lt_trichotomy j i with l | rfl | l
      · exact key i hi j l hij h0
      · exact hij.ne rfl
      · exact key j hj i l hij.symm (by
          rw [Bool.eq_false_iff]; intro e; rw [symK j (by omega) i (by omega) e] at h0; exact absurd h0 (by decide))
  · -- `v` is in no edge: add a triangle
    rw [hv, Bool.cond_true, Bool.and_eq_true, Bool.and_eq_true] at h
    have hv := blt_iff.1 hv
    obtain ⟨⟨hv0, hT⟩, h⟩ := h
    have v0 : ∀ j < 16, aj K v j = false := fun j hj => by
      have := eq_zero_iff.1 (beq_iff.1 hv0) j
      rw [tb_nb] at this; simpa [hj] using this
    have v0' : ∀ j < 16, aj K j v = false := fun j hj => by
      rw [Bool.eq_false_iff]; intro e; have := symK j hj v (by omega) e; rw [v0 j hj] at this; exact absurd this (by decide)
    obtain ⟨t, ht, hvt⟩ := hcov (f v)
    obtain ⟨a, b, va, vb, ab, -⟩ := TriangleRules.tri_mem ht hvt
    obtain ⟨i, hi, rfl⟩ := hf.surj a
    obtain ⟨j, hj, rfl⟩ := hf.surj b
    have key : ∀ i < n, ∀ j < i, G.Adj (f v) (f i) → G.Adj (f v) (f j) → G.Adj (f i) (f j) → False := by
      intro i hi j hj vi vj ij
      have iv : i ≠ v := fun e => vi.ne (by rw [e])
      have jv : j ≠ v := fun e => vj.ne (by rw [e])
      -- a common neighbour of i and j in K
      have com : ∀ a < n, aj K i a = true → aj K a j = true → False := by
        intro a ha h1 h2
        have hav : f a ≠ f v := fun e => by
          have := hf.inj a ha v hv e; subst this; rw [v0 j (by omega)] at h2; exact absurd h2 (by decide)
        exact hsq (f i) (f a) (f j) (f v) ij.ne hav (hf.adj i hi a ha h1) (hf.adj a ha j (by omega) h2) vj.symm vi
      have h0 : aj K i j = false := by
        rw [Bool.eq_false_iff]; intro e
        have e' := e
        rw [← hK] at e'
        obtain ⟨e, he, h'⟩ := (aj_graphOf (by omega) (by omega)).1 e'
        have := edges_spec hT e he
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.beq_eq, eq_zero_iff] at this
        obtain ⟨-, h3⟩ := this
        push Not at h3
        obtain ⟨a, h3⟩ := h3
        rw [Bool.ne_false_iff, tb_land, tb_nb, tb_nb] at h3
        simp only [Bool.and_eq_true, decide_eq_true_iff] at h3
        obtain ⟨⟨a16, h4⟩, -, h5⟩ := h3
        have an : a < n := by
          rw [← hK] at h4
          obtain ⟨e2, he2, h6⟩ := (aj_graphOf (Nat.div_lt_of_lt_mul (dig_lt he)) a16).1 h4
          have := edges_spec hT e2 he2
          rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at this
          rcases h6 with ⟨-, rfl⟩ | ⟨-, rfl⟩
          exacts [this.1.2, this.1.1]
        rcases h' with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact com a an (by rw [e1]; exact h4) (symK j (by omega) a a16 (by rw [e2]; exact h5))
        · exact com a an (by rw [e1]; exact h5) (symK j (by omega) a a16 (by rw [e2]; exact h4))
      obtain ⟨w, hw⟩ := goI_spec h i hi j hj (by
        rw [show Nat.beq i v = false from by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact iv, Bool.cond_false, force_eq, tb_lor, tb_lor,
          path3 i hi j (by omega) ij h0, tb_one, Bool.or_false, Bool.or_eq_false_iff]
        refine ⟨?_, by simpa using fun e : v = j => jv e.symm⟩
        rw [Bool.eq_false_iff]; intro hb
        obtain ⟨a, ha, ha', -, h2⟩ := tb_stp.1 hb
        rw [tb_nb, Bool.and_eq_true] at ha'
        exact com a ha ha'.2 h2)
      obtain ⟨q', hq, hq', f', hf'⟩ := chk_sound hn (f := f) ⟨hf.inj, hf.surj, fun a ha b hb h' => by
        rw [aj_lor, aj_lor, aj_lor, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, aj_ed (by omega) (by omega) (by omega) (by omega),
          aj_ed (by omega) (by omega) (by omega) (by omega), aj_ed (by omega) (by omega) (by omega) (by omega)] at h'
        rcases h' with h' | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        exacts [hf.adj a ha b hb h', ij, ij.symm, vi.symm, vi, vj.symm, vj]⟩ hw
      exact later q' hq hq' f' hf'
    rcases lt_trichotomy j i with l | rfl | l
    · exact key i hi j l va vb ab
    · exact ab.ne rfl
    · exact key j hj i l vb va ab.symm

/-! ### All representatives -/

/-- What a checked piece of the list says: the representatives with the numbers `a ≤ q < b`. -/
def Piece (t : Tree) (d N n a b : ℕ) : Prop := ∀ q, a ≤ q → q < b → ∃ D, repOK t d N n q (t.get d q) D = true

theorem piece_of {t : Tree} {d N n : ℕ} : ∀ {L : List (List ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ))} {a b : ℕ},
    listOK t d N n a L = true → b = a + L.length → Piece t d N n a b
  | [], a, b, _, hb => fun q h1 h2 => by simp at hb; omega
  | D :: L, a, b, h, hb => fun q h1 h2 => by
    rw [listOK, force_eq, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact ⟨D, h.1⟩
    · exact piece_of h.2 (by rw [hb, List.length_cons]; omega) q h1 h2

theorem Piece.append {t : Tree} {d N n a b c : ℕ} (h : Piece t d N n a b) (h' : Piece t d N n b c) : Piece t d N n a c :=
  fun q h1 h2 => by
    rcases Nat.lt_or_ge q b with l | l
    exacts [h q h1 l, h' q l h2]

/-- **The search from the data**: if all representatives `0, ..., N-1` pass and the first has no edges, the conclusion of
`Search14` holds for all graphs on `n` vertices. -/
theorem goal_of {t : Tree} {d N : ℕ} (hn : n ≤ 16) (h : Piece t d N n 0 N) (hN : 0 < N) (h0 : t.get d 0 = 0)
    (G : SimpleGraph (Fin n)) (hsq : SevenApart.NoSquare G) (hcov : Covered G) : Goal G n := by
  by_contra hG
  have key : ∀ k q, N - q ≤ k → q < N → ∀ f, ¬Emb G n (graphOf 64 (t.get d q)) f := by
    intro k
    induction k with
    | zero => intro q h1 h2; omega
    | succ k ih =>
      intro q h1 h2
      obtain ⟨D, hD⟩ := h q (by omega) h2
      exact repOK_sound hsq hcov hn hG hD fun q' h3 h4 => ih q' (by omega) h4
  -- there is a vertex
  have pos : 0 < n := by
    unfold Goal at hG; push Not at hG
    obtain ⟨m, -⟩ := hG
    exact (Nat.zero_le _).trans_lt (m 0).2
  refine key N 0 (by omega) hN (fun i => if h : i < n then ⟨i, h⟩ else ⟨0, pos⟩) ?_
  rw [h0]
  refine ⟨fun i hi j hj e => ?_, fun w => ⟨w, w.2, by simp⟩, fun i _ j _ e => ?_⟩
  · simpa [hi, hj] using e
  · rw [show graphOf 64 0 = 0 from rfl, aj, tb_zero] at e; exact absurd e (by decide)

end ThreeTerminals
