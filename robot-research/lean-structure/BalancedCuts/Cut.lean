import BalancedCuts.Marks

/-! # Passing crossing bases to one side and gluing (084d, section 2) -/

open TriangleRules BowTies
open scoped Classical

namespace BalancedCuts

variable {V : Type} {x : V → E} {A B : Finset V} {n : ℕ} {p y z : Fin n → V}

/-- Two sides of at most 16 rays without a common KS colouring, such that each ray can be left out: a ray-critical system. -/
structure Setup (x : V → E) (A B : Finset V) : Prop where
  rays : IsRays x
  disj : Disjoint A B
  cA : A.card ≤ 16
  cB : B.card ≤ 16
  sum : A.card + B.card ≤ 31
  uncol : ∀ c, ¬IsColouring x (A ∪ B : Finset V) c
  crit : ∀ v ∈ A ∪ B, ∃ c, IsColouring x ((A ∪ B).erase v : Finset V) c

theorem Setup.swap (h : Setup x A B) : Setup x B A :=
  ⟨h.rays, h.disj.symm, h.cB, h.cA, by have := h.sum; omega, by rw [Finset.union_comm]; exact h.uncol, by rw [Finset.union_comm]; exact h.crit⟩

/-- The pair is at a right angle and in no base of `A ∪ B`. -/
def Extra (x : V → E) (A B : Finset V) (a b : V) : Prop := Orth x a b ∧ ¬∃ w ∈ A ∪ B, Orth x w a ∧ Orth x w b

/-- `a` is alone on its side, `b` and `c` are on the other side. -/
def Alone (A B : Finset V) (a b c : V) : Prop := a ∈ A ∧ b ∈ B ∧ c ∈ B ∨ a ∈ B ∧ b ∈ A ∧ c ∈ A

theorem Alone.swap {a b c : V} (h : Alone A B a b c) : Alone B A a b c := h.symm

/-- **The list of the crossing bases** `p i, y i, z i`, with the terminal `p i` alone on its side. -/
structure Fan (x : V → E) (A B : Finset V) (n : ℕ) (p y z : Fin n → V) : Prop where
  side : ∀ i, Alone A B (p i) (y i) (z i)
  base : ∀ i, Base x (p i) (y i) (z i)
  all : ∀ a b c, Base x a b c → Alone A B a b c → ∃ i, a = p i ∧ (b = y i ∧ c = z i ∨ b = z i ∧ c = y i)

theorem Fan.swap (h : Fan x A B n p y z) : Fan x B A n p y z := ⟨fun i => (h.side i).swap, h.base, fun a b c B s => h.all a b c B s.swap⟩

/-- The terminals. -/
noncomputable def ends (p : Fin n → V) : Finset V := Finset.univ.image p

theorem mem_ends (i : Fin n) : p i ∈ ends p := Finset.mem_image_of_mem p (Finset.mem_univ i)
theorem of_ends {v : V} (h : v ∈ ends p) : ∃ i, p i = v := by obtain ⟨i, -, h⟩ := Finset.mem_image.1 h; exact ⟨i, h⟩
theorem ends_card : (ends p).card ≤ n := by rw [ends]; simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := p)

theorem not_both (h : Setup x A B) {v : V} (a : v ∈ A) (b : v ∈ B) : False := Finset.disjoint_left.1 h.disj a b

/-- A crossing right angle that is no extra lies in a crossing base; so its ends are in the enlarged side of the end that is not alone. -/
theorem crossing (F : Fan x A B n p y z) {a b : V} (ha : a ∈ A) (hb : b ∈ B) (o : Orth x a b) (hn : ¬Extra x A B a b) :
    (∃ i, a = p i ∧ (b = y i ∨ b = z i)) ∨ ∃ i, b = p i ∧ (a = y i ∨ a = z i) := by
  have : ∃ w ∈ A ∪ B, Orth x w a ∧ Orth x w b := by by_contra k; exact hn ⟨o, k⟩
  obtain ⟨w, hw, wa, wb⟩ := this
  rcases Finset.mem_union.1 hw with hw | hw
  · obtain ⟨i, h1, h2⟩ := F.all b a w ⟨orth_symm o, orth_symm wb, orth_symm wa⟩ (Or.inr ⟨hb, ha, hw⟩)
    exact Or.inr ⟨i, h1, h2.imp And.left And.left⟩
  · obtain ⟨i, h1, h2⟩ := F.all a b w ⟨o, orth_symm wa, orth_symm wb⟩ (Or.inl ⟨ha, hb, hw⟩)
    exact Or.inl ⟨i, h1, h2.imp And.left And.left⟩

/-- **Gluing**: agreement on the terminals and avoiding all extras would give a KS colouring of `A ∪ B`. -/
theorem glue (h : Setup x A B) (F : Fan x A B n p y z) {c d : Set V} (hc : IsColouring x (A ∪ ends p : Finset V) c) (hd : IsColouring x (B ∪ ends p : Finset V) d)
    (e : ∀ i, p i ∈ c ↔ p i ∈ d) : ∃ a ∈ A, ∃ b ∈ B, Extra x A B a b ∧ a ∈ c ∧ b ∈ d := by
  by_contra k
  push Not at k
  have mA : ∀ {v}, v ∈ A → v ∈ A ∪ ends p := fun h => Finset.mem_union_left _ h
  have mB : ∀ {v}, v ∈ B → v ∈ B ∪ ends p := fun h => Finset.mem_union_left _ h
  have mA' : ∀ i, p i ∈ A ∪ ends p := fun i => Finset.mem_union_right _ (mem_ends i)
  have mB' : ∀ i, p i ∈ B ∪ ends p := fun i => Finset.mem_union_right _ (mem_ends i)
  have cross : ∀ {a b}, a ∈ A → a ∈ c → b ∈ B → b ∈ d → ¬Orth x a b := fun {a b} ha hac hb hbd o => by
    rcases crossing F ha hb o (fun h => k a ha b hb h hac hbd) with ⟨i, rfl, -⟩ | ⟨i, rfl, -⟩
    · exact apart h.rays hd ((e i).1 hac) hbd o
    · exact apart h.rays hc hac ((e i).2 hbd) o
  let g : Set V := {v | v ∈ A ∧ v ∈ c ∨ v ∈ B ∧ v ∈ d}
  have lone : ∀ {a b f}, Base x a b f → Alone A B a b f → a ∈ g ∨ b ∈ g ∨ f ∈ g := fun {a b f} T s => by
    obtain ⟨i, rfl, -⟩ := F.all a b f T s
    rcases s with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact (meet hd (mB' i) (mB h2) (mB h3) T).imp (fun k => Or.inl ⟨h1, (e i).2 k⟩) fun k => k.imp (fun k => Or.inr ⟨h2, k⟩) fun k => Or.inr ⟨h3, k⟩
    · exact (meet hc (mA' i) (mA h2) (mA h3) T).imp (fun k => Or.inr ⟨h1, (e i).1 k⟩) fun k => k.imp (fun k => Or.inl ⟨h2, k⟩) fun k => Or.inl ⟨h3, k⟩
  refine h.uncol g (mkCol ?_ ?_ fun a ha b hb f hf T => ?_)
  · rintro v (h | h)
    exacts [Finset.mem_union_left _ h.1, Finset.mem_union_right _ h.1]
  · rintro a (⟨ha, ha'⟩ | ⟨ha, ha'⟩) b (⟨hb, hb'⟩ | ⟨hb, hb'⟩) o
    exacts [apart h.rays hc ha' hb' o, cross ha ha' hb hb' o, cross hb hb' ha ha' (orth_symm o), apart h.rays hd ha' hb' o]
  · rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb <;> rcases Finset.mem_union.1 hf with hf | hf
    · exact (meet hc (mA ha) (mA hb) (mA hf) T).imp (fun k => Or.inl ⟨ha, k⟩) fun k => k.imp (fun k => Or.inl ⟨hb, k⟩) fun k => Or.inl ⟨hf, k⟩
    · have := lone T.swap.rot (Or.inr ⟨hf, ha, hb⟩); tauto
    · have := lone T.rot (Or.inr ⟨hb, ha, hf⟩); tauto
    · exact lone T (Or.inl ⟨ha, hb, hf⟩)
    · exact lone T (Or.inr ⟨ha, hb, hf⟩)
    · have := lone T.rot (Or.inl ⟨hb, ha, hf⟩); tauto
    · have := lone T.swap.rot (Or.inl ⟨hf, ha, hb⟩); tauto
    · exact (meet hd (mB ha) (mB hb) (mB hf) T).imp (fun k => Or.inr ⟨ha, k⟩) fun k => k.imp (fun k => Or.inr ⟨hb, k⟩) fun k => Or.inr ⟨hf, k⟩

/-! ### Degrees and bases in a critical system -/

theorem Setup.covered (h : Setup x A B) {v : V} (hv : v ∈ A ∪ B) : Covered x (A ∪ B) v := by
  by_contra k
  obtain ⟨c, hc⟩ := h.crit v hv
  refine h.uncol c (extend (Finset.erase_subset _ _) (fun w hw h => ?_) h.rays hc)
  have : w = v := by by_contra e; exact h (Finset.mem_erase.2 ⟨e, hw⟩)
  exact this ▸ k

theorem Setup.degree (h : Setup x A B) {v : V} (hv : v ∈ A ∪ B) : ¬LowDegree x (A ∪ B) v := by
  rintro ⟨r, s, hl⟩
  obtain ⟨c, hc⟩ := h.crit v hv
  obtain ⟨a, ha, b, hb, T⟩ := h.covered hv
  have ab := h.rays.ne_of_orth T.2.2
  obtain ⟨c', h4, -⟩ := restore h.rays (Finset.notMem_erase v _) T (Finset.mem_erase.2 ⟨(h.rays.ne_of_orth T.1).symm, ha⟩) (Finset.mem_erase.2 ⟨(h.rays.ne_of_orth T.2.1).symm, hb⟩)
    (fun w hw o => by
      have := hl w (Finset.mem_of_mem_erase hw) o
      have h1 := hl a ha T.1
      have h2 := hl b hb T.2.1
      clear hl
      rcases this with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all) hc
  rw [Finset.insert_erase hv] at h4
  exact h.uncol c' h4

/-- All rays of `A` but the terminals are covered in the enlarged side. -/
theorem covered_side (h : Setup x A B) (F : Fan x A B n p y z) {v : V} (hv : v ∈ A) (hn : v ∉ ends p) : Covered x (A ∪ ends p) v := by
  obtain ⟨a, ha, b, hb, T⟩ := h.covered (Finset.mem_union_left _ hv)
  have mA : ∀ {v}, v ∈ A → v ∈ A ∪ ends p := fun h => Finset.mem_union_left _ h
  have mE : ∀ {v i}, v = p i → v ∈ A ∪ ends p := fun e => e ▸ Finset.mem_union_right _ (mem_ends _)
  rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
  · exact ⟨a, mA ha, b, mA hb, T⟩
  · obtain ⟨i, e, -⟩ := F.all b v a T.swap.rot (Or.inr ⟨hb, hv, ha⟩)
    exact ⟨a, mA ha, b, mE e, T⟩
  · obtain ⟨i, e, -⟩ := F.all a v b T.rot (Or.inr ⟨ha, hv, hb⟩)
    exact ⟨a, mE e, b, mA hb, T⟩
  · obtain ⟨i, e, -⟩ := F.all v a b T (Or.inl ⟨hv, ha, hb⟩)
    exact absurd (e ▸ mem_ends i) hn

/-- A terminal of the other side is covered in the enlarged side. -/
theorem covered_end (h : Setup x A B) (F : Fan x A B n p y z) (i : Fin n) (hi : p i ∈ B) : Covered x (A ∪ ends p) (p i) := by
  rcases F.side i with s | s
  · exact (not_both h s.1 hi).elim
  · exact ⟨y i, Finset.mem_union_left _ s.2.1, z i, Finset.mem_union_left _ s.2.2, F.base i⟩

/-- A ray of `A` that is no terminal and in no extra has degree at least three in the enlarged side. -/
theorem degree_side (h : Setup x A B) (F : Fan x A B n p y z) {v : V} (hv : v ∈ A) (hn : v ∉ ends p) (hE : ∀ b ∈ B, ¬Extra x A B v b) : ¬LowDegree x (A ∪ ends p) v := by
  rintro ⟨r, s, hl⟩
  refine h.degree (Finset.mem_union_left _ hv) ⟨r, s, fun w hw o => hl w ?_ o⟩
  rcases Finset.mem_union.1 hw with hw | hw
  · exact Finset.mem_union_left _ hw
  · rcases crossing F hv hw o (hE w hw) with ⟨i, e, -⟩ | ⟨i, e, -⟩
    · exact absurd (e ▸ mem_ends i) hn
    · exact e ▸ Finset.mem_union_right _ (mem_ends i)

/-- The enlarged side has one ray more for each terminal of the other side. -/
theorem card_side (h : Setup x A B) (F : Fan x A B n p y z) : (A ∪ ends p).card = A.card + ((ends p).filter (· ∈ B)).card := by
  have : A ∪ ends p = A ∪ (ends p).filter (· ∈ B) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (k | k)
      · exact Or.inl k
      · obtain ⟨i, rfl⟩ := of_ends k
        exact (F.side i).imp (fun s => s.1) fun s => ⟨k, s.1⟩
    · rintro (k | k)
      exacts [Or.inl k, Or.inr k.1]
  rw [this, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.2 fun v a b => not_both h a (Finset.mem_filter.1 b).2

theorem ends_split (h : Setup x A B) (F : Fan x A B n p y z) : ((ends p).filter (· ∈ A)).card + ((ends p).filter (· ∈ B)).card = (ends p).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := ends p) (· ∈ A)]
  congr 2
  ext v
  simp only [Finset.mem_filter]
  refine and_congr_right fun k => ⟨fun b a => not_both h a b, fun a => ?_⟩
  obtain ⟨i, rfl⟩ := of_ends k
  exact (F.side i).elim (fun s => absurd s.1 a) fun s => s.1

/-! ### Two more prescriptions, with a common normal -/

/-- One of two rays at a right angle is one and a third ray is zero. -/
theorem one_of_two (h20 : ThreeLoose.ZeroNeeds 20) (h00 : OneCut.ZeroZeroNeeds 20) (hx : IsRays x) {S : Finset V} (hS : S.card ≤ 18) {a b r : V} (ha : a ∈ S) (hb : b ∈ S) (hr : r ∈ S) (o : Orth x a b) :
    ∃ c, IsColouring x S c ∧ r ∉ c ∧ (a ∈ c ∨ b ∈ c) := by
  obtain ⟨V', x', f, t, hx', hf, h1, h2⟩ := exists_normal hx o
  have m : ∀ a ∈ S, f a ∈ (insert t (S.map f) : Finset V') := fun a ha => Finset.mem_insert_of_mem (Finset.mem_map_of_mem f ha)
  obtain ⟨c, hc, k1, k2⟩ := two_zero h20 h00 hx' ((card_normal f t S).trans (by omega)) (Finset.mem_insert_self _ _) (m r hr)
  refine ⟨_, pull hf hc, fun k => k2 k.2, ?_⟩
  exact (meet hc (m a ha) (m b hb) (Finset.mem_insert_self _ _) ⟨(orth_map hf).2 o, h1, h2⟩).imp (fun k => ⟨ha, k⟩) fun k => ⟨hb, k.resolve_right k1⟩

/-- If a ray is one exactly when two rays at a right angle are both zero, on at most 15 rays, then it is their common normal. -/
theorem normal_of_equal (hE : EqualBits) (hx : IsRays x) {S : Finset V} (hS : S.card ≤ 15) {a b r : V} (ha : a ∈ S) (hb : b ∈ S) (hr : r ∈ S) (o : Orth x a b)
    (h : ∀ c, IsColouring x S c → (r ∈ c ↔ a ∉ c ∧ b ∉ c)) : Orth x r a ∧ Orth x r b := by
  obtain ⟨V', x', f, t, hx', hf, h1, h2⟩ := exists_normal hx o
  have m : ∀ a ∈ S, f a ∈ (insert t (S.map f) : Finset V') := fun a ha => Finset.mem_insert_of_mem (Finset.mem_map_of_mem f ha)
  by_contra k
  have tr : t ≠ f r := by
    rintro rfl
    exact k ⟨orth_symm ((orth_map hf).1 h1), orth_symm ((orth_map hf).1 h2)⟩
  have cS := card_normal f t S
  have := (hE x' (insert t (S.map f)) t (f r) hx' (Finset.mem_insert_self _ _) (m r hr) tr (fun c hc => by
    have := h _ (pull hf hc)
    simp only [Set.mem_ofPred_eq, hr, ha, hb, true_and] at this
    rw [this]
    refine ⟨fun k => ⟨fun k' => apart hx' hc k' k h1, fun k' => apart hx' hc k' k h2⟩, fun k => ?_⟩
    exact ((meet hc (m a ha) (m b hb) (Finset.mem_insert_self _ _) ⟨(orth_map hf).2 o, h1, h2⟩).resolve_left k.1).resolve_left k.2) (by omega)).1
  omega

/-! ### Two equal copies -/

/-- **Two terminals of degree two that are always equal** next to a side of at most 16 rays do not exist (section 4, by the second test). -/
theorem two_copies (hE : EqualBits) (hM : MarksTwo) (h20 : ThreeLoose.ZeroNeeds 20) (hx : IsRays x) {S : Finset V} (hS : S.card ≤ 16) {p q y z u v : V} (hp : p ∉ S) (hq : q ∉ S) (pq : p ≠ q)
    (no : ¬Orth x p q) (hy : y ∈ S) (hz : z ∈ S) (hu : u ∈ S) (hv : v ∈ S) (T1 : Base x p y z) (T2 : Base x q u v) (n1 : ∀ w ∈ S, Orth x p w → w = y ∨ w = z)
    (n2 : ∀ w ∈ S, Orth x q w → w = u ∨ w = v) (h : ∀ c, IsColouring x (insert p (insert q S) : Finset V) c → (p ∈ c ↔ q ∈ c)) : False := by
  have key : ∀ d, IsColouring x S d → (y ∈ d ∨ z ∈ d ↔ u ∈ d ∨ v ∈ d) := fun d hd => by
    obtain ⟨d1, a1, a2, a3⟩ := restore hx hq T2 hu hv n2 hd
    obtain ⟨d2, b1, b2, b3⟩ := restore (S := insert q S) hx (by simp [pq, hp]) T1 (Finset.mem_insert_of_mem hy) (Finset.mem_insert_of_mem hz)
      (fun w hw o => (Finset.mem_insert.1 hw).elim (fun e => absurd (e ▸ o) no) fun hw => n1 w hw o) a1
    have e := h d2 b1
    rw [b3, b2 q (Finset.mem_insert_self _ _), a3, a2 y hy, a2 z hz] at e
    tauto
  clear h
  have share : ∀ {y z u v}, y ∈ S → z ∈ S → u ∈ S → v ∈ S → Base x p y z → Base x q u v → (∀ d, IsColouring x S d → (y ∈ d ∨ z ∈ d ↔ u ∈ d ∨ v ∈ d)) → y ≠ u := by
    rintro y z u v hy hz hu hv T1 T2 key rfl
    have zv : z ≠ v := by
      rintro rfl
      exact pq (normal_unique hx (hx.ne_of_orth T1.2.2) T1.1 T1.2.1 T2.1 T2.2.1)
    have := (hE x S z v hx hz hv zv (fun c hc => by
      have := key c hc
      by_cases k : y ∈ c
      · exact iff_of_false (fun k' => apart hx hc k k' T1.2.2) fun k' => apart hx hc k k' T2.2.2
      · tauto) (by omega)).1
    omega
  have sw : ∀ {y z u v}, (∀ d, IsColouring x S d → (y ∈ d ∨ z ∈ d ↔ u ∈ d ∨ v ∈ d)) → ∀ d, IsColouring x S d → (z ∈ d ∨ y ∈ d ↔ u ∈ d ∨ v ∈ d) := fun k d hd => by rw [or_comm]; exact k d hd
  have sw' : ∀ {y z u v}, (∀ d, IsColouring x S d → (y ∈ d ∨ z ∈ d ↔ u ∈ d ∨ v ∈ d)) → ∀ d, IsColouring x S d → (y ∈ d ∨ z ∈ d ↔ v ∈ d ∨ u ∈ d) := fun k d hd => by rw [k d hd, or_comm]
  have yu := share hy hz hu hv T1 T2 key
  have yv := share hy hz hv hu T1 T2.swap (sw' key)
  have zu := share hz hy hu hv T1.swap T2 (sw key)
  have zv := share hz hy hv hu T1.swap T2.swap (sw' (sw key))
  have cov : ∀ {y z u v}, y ∈ S → Orth x y z → y ≠ u → y ≠ v → (∀ d, IsColouring x S d → (y ∈ d ∨ z ∈ d ↔ u ∈ d ∨ v ∈ d)) → Covered x S y := by
    intro y z u v hy o yu yv key
    by_contra k
    obtain ⟨c, hc, yc⟩ := one h20 hx (by omega) hy
    have k1 := (key _ (switch_off hx k hc)).2
    have k2 := (key c hc).1 (Or.inl yc)
    rcases k1 (k2.imp (fun k => ⟨k, fun e => yu e.symm⟩) fun k => ⟨k, fun e => yv e.symm⟩) with k | k
    exacts [k.2 rfl, apart hx hc yc k.1 o]
  let S0 := S.filter fun v => Covered x S v
  have m0 : ∀ v, v ∈ S0 ↔ v ∈ S ∧ Covered x S v := fun v => Finset.mem_filter
  refine hM x S0 p q y z u v hx (fun v hv => ?_) ((Finset.card_filter_le _ _).trans hS) (fun h => hp ((m0 p).1 h).1) (fun h => hq ((m0 q).1 h).1) pq no ((m0 y).2 ⟨hy, cov hy T1.2.2 yu yv key⟩)
    ((m0 z).2 ⟨hz, cov hz (orth_symm T1.2.2) zu zv (sw key)⟩) ((m0 u).2 ⟨hu, cov hu T2.2.2 yu.symm zu.symm fun d hd => (key d hd).symm⟩)
    ((m0 v).2 ⟨hv, cov hv (orth_symm T2.2.2) yv.symm zv.symm fun d hd => (sw' key d hd).symm⟩) yu yv zu zv T1 T2 (fun w hw => n1 w ((m0 w).1 hw).1) (fun w hw => n2 w ((m0 w).1 hw).1)
    fun d hd => key d (extend (Finset.filter_subset _ _) (fun v hv k hc => k ((m0 v).2 ⟨hv, hc⟩)) hx hd)
  obtain ⟨a, ha, b, hb, B⟩ := ((m0 v).1 hv).2
  have hv := ((m0 v).1 hv).1
  exact ⟨a, (m0 a).2 ⟨ha, v, hv, b, hb, B.rot⟩, b, (m0 b).2 ⟨hb, v, hv, a, ha, B.swap.rot⟩, B⟩

end BalancedCuts
