import SmallCuts.Basics

/-! # At most ten rays that forbid 11: the gadget of Clifton (054b, section 2, first part; by hand) -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut

namespace SmallCuts

variable {V : Type} {x : V → E}

/-- A base as a triangle. -/
theorem t3_of_base (hx : IsRays x) {T : Fin 3 → V} (hT : IsBase x T) : T3 (orthGraph x) (T 0) (T 1) (T 2) :=
  ⟨(adj_iff hx).2 (hT 0 1 (by decide)), (adj_iff hx).2 (hT 0 2 (by decide)), (adj_iff hx).2 (hT 1 2 (by decide))⟩

/-- A set without a right angle that meets every base, base by base. -/
theorem isColouring_of {S c : Set V} (h1 : c ⊆ S) (h2 : ∀ v ∈ c, ∀ w ∈ c, ¬Orth x v w)
    (h3 : ∀ a ∈ S, ∀ b ∈ S, ∀ d ∈ S, Orth x a b → Orth x a d → Orth x b d → a ∈ c ∨ b ∈ c ∨ d ∈ c) : IsColouring x S c :=
  ⟨h1, fun v hv w hw _ => h2 v hv w hw, fun T hT hS => by
    rcases h3 _ (hS 0) _ (hS 1) _ (hS 2) (hT 0 1 (by decide)) (hT 0 2 (by decide)) (hT 1 2 (by decide)) with h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]⟩

theorem not_orth_self (hx : IsRays x) (a : V) : ¬Orth x a a := fun h => hx.ne_of_orth h rfl

/-- **From some right angles to the whole picture.**  If all right angles of `L` are there and every other pair of labels closes a
path of three right angles of `L`, up to pairs known not to be at a right angle, then these are all right angles. -/
theorem picture_of (hx : IsRays x) {n : ℕ} {L : List (Finset (Fin n))} {f : Fin n → V} (inj : Function.Injective f)
    (h : ∀ i j, joined L i j → Orth x (f i) (f j)) (p q : Fin n) (hpq : ¬Orth x (f p) (f q))
    (hc : ∀ i j, i ≠ j → ¬joined L i j → (i = p ∧ j = q ∨ i = q ∧ j = p) ∨ ∃ a b, i ≠ b ∧ a ≠ j ∧ joined L i a ∧ joined L a b ∧ joined L b j) :
    Picture x (Set.range f) L f := by
  refine ⟨inj, rfl, fun i j => ⟨fun o => ?_, h i j⟩⟩
  by_contra hj
  rcases hc i j (fun e => not_orth_self hx _ (e ▸ o)) hj with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨a, b, ib, aj, h1, h2, h3⟩
  · exact hpq o
  · exact hpq (sym0 o)
  · exact no_ring_of_four hx (inj.ne ib) (inj.ne aj) (h _ _ h1) (h _ _ h2) (h _ _ h3) (sym0 o)

/-- Colourings of a picture come from sets of labels. -/
theorem Picture.colouring {S : Set V} {n : ℕ} {L : List (Finset (Fin n))} {f : Fin n → V} (h : Picture x S L f) (s : Finset (Fin n))
    (h1 : ∀ i ∈ s, ∀ j ∈ s, ¬joined L i j) (h2 : ∀ i j k, joined L i j → joined L i k → joined L j k → i ∈ s ∨ j ∈ s ∨ k ∈ s) :
    ∃ c, IsColouring x S c ∧ ∀ i, f i ∈ c ↔ i ∈ s := by
  obtain ⟨inj, rfl, ho⟩ := h
  have mem : ∀ i, f i ∈ f '' (s : Set (Fin n)) ↔ i ∈ s := fun i => by rw [inj.mem_set_image]; rfl
  refine ⟨f '' s, isColouring_of (Set.image_subset_range _ _) ?_ ?_, mem⟩
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ o
    exact h1 i hi j hj ((ho i j).1 o)
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ o1 o2 o3
    rw [mem, mem, mem]
    exact h2 i j k ((ho _ _).1 o1) ((ho _ _).1 o2) ((ho _ _).1 o3)

/-- One neighbour in a base that does not contain the ray. -/
theorem one_nb (hx : IsRays x) {p a b c : V} (h : T3 (orthGraph x) a b c) (pc : p ≠ c) (pa : Orth x p a) (pb : Orth x p b) : False :=
  no_ring_of_four hx pc h.1.ne pa h.2.1.2 (sym0 h.2.2.2) (sym0 pb)

theorem T3.swap {G : SimpleGraph V} {a b c : V} (h : T3 G a b c) : T3 G b a c := ⟨h.1.symm, h.2.2, h.2.1⟩
theorem T3.rot {G : SimpleGraph V} {a b c : V} (h : T3 G a b c) : T3 G b c a := ⟨h.2.2, h.1.symm, h.2.1.symm⟩

/-- **At most ten rays that forbid 11 on `p`, `q`, not at a right angle, contain the gadget of Clifton.**  No hypothesis on degrees. -/
theorem clifton_inside [Fintype V] (hx : IsRays x) {B : Set V} (hB : B.ncard ≤ 10) {p q : V} (pB : p ∈ B) (qB : q ∈ B) (pq : p ≠ q)
    (npq : ¬Orth x p q) (h : ∀ c, IsColouring x B c → p ∈ c → q ∉ c) :
    ∃ S ⊆ B, IsClifton x S p q := by
  have hD : (B \ {p, q}).ncard ≤ 8 := by
    have := Set.ncard_sdiff_add_ncard_of_subset (s := {p, q}) (t := B) (by rintro w (rfl | rfl) <;> assumption) (Set.toFinite _)
    rw [Set.ncard_pair pq] at this
    omega
  rcases leave_out_col hx hD {w | Orth x p w ∨ Orth x q w} with ⟨d, hd, h0⟩ | h0 | h0 | h0
  · -- a colouring with both
    exfalso
    have n0 : ∀ w ∈ d, ¬Orth x p w ∧ ¬Orth x q w := fun w hw => ⟨fun o => h0 w (Or.inl o) hw, fun o => h0 w (Or.inr o) hw⟩
    refine h (d ∪ {p, q}) (isColouring_of ?_ ?_ ?_) (by simp) (by simp)
    · rintro w (hw | rfl | rfl)
      exacts [(hd.subset hw).1, pB, qB]
    · rintro v (hv | rfl | rfl) w (hw | rfl | rfl) o
      · exact hd.not_orth v hv w hw (hx.ne_of_orth o) o
      · exact (n0 v hv).1 (sym0 o)
      · exact (n0 v hv).2 (sym0 o)
      · exact (n0 w hw).1 o
      · exact not_orth_self hx _ o
      · exact npq o
      · exact (n0 w hw).2 o
      · exact npq (sym0 o)
      · exact not_orth_self hx _ o
    · intro a ha b hb c hc ab ac bc
      by_cases k : (a = p ∨ a = q) ∨ (b = p ∨ b = q) ∨ (c = p ∨ c = q)
      · rcases k with k | k | k
        exacts [Or.inl (Or.inr k), Or.inr (Or.inl (Or.inr k)), Or.inr (Or.inr (Or.inr k))]
      · push Not at k
        obtain ⟨i, hi⟩ := hd.meets ![a, b, c] (by
          intro i j ij
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | assumption | exact sym0 (by assumption)) (by
          intro i; fin_cases i
          exacts [⟨ha, by simpa using k.1⟩, ⟨hb, by simpa using k.2.1⟩, ⟨hc, by simpa using k.2.2⟩])
        fin_cases i
        exacts [Or.inl (Or.inl hi), Or.inr (Or.inl (Or.inl hi)), Or.inr (Or.inr (Or.inl hi))]
  · -- a base has at most two rays joined to `p` or `q`
    exfalso
    obtain ⟨a, b, c, h1, ⟨aD, bD, cD⟩, a1, b1, c1⟩ := h0
    have np : ∀ {w}, w ∈ B \ {p, q} → p ≠ w ∧ q ≠ w := fun hw => ⟨fun e => hw.2 (by simp [← e]), fun e => hw.2 (by simp [← e])⟩
    rcases a1 with a1 | a1 <;> rcases b1 with b1 | b1 <;> rcases c1 with c1 | c1
    exacts [one_nb hx h1 (np cD).1 a1 b1, one_nb hx h1 (np cD).1 a1 b1, one_nb hx h1.rot.rot (np bD).1 c1 a1, one_nb hx h1.rot (np aD).2 b1 c1,
      one_nb hx h1.rot (np aD).1 b1 c1, one_nb hx h1.rot.rot (np bD).2 c1 a1, one_nb hx h1 (np cD).2 a1 b1, one_nb hx h1 (np cD).2 a1 b1]
  · obtain ⟨a₁, a₂, a, b₁, b₂, b, h1, h2, ab, ap, ⟨D1, D2, D3, D4, D5, D6⟩, m1, m2, m3, m4⟩ := h0
    have np : ∀ {w}, w ∈ B \ {p, q} → p ≠ w ∧ q ≠ w := fun hw => ⟨fun e => hw.2 (by simp [← e]), fun e => hw.2 (by simp [← e])⟩
    -- name the points so that `p` has `a₁`, `b₁`
    have key : ∀ a₁ a₂ b₁ b₂, T3 (orthGraph x) a₁ a₂ a → T3 (orthGraph x) b₁ b₂ b → Apart [a₁, a₂, a] [b₁, b₂, b] → a₁ ∈ B \ {p, q} → a₂ ∈ B \ {p, q} →
        b₁ ∈ B \ {p, q} → b₂ ∈ B \ {p, q} → Orth x p a₁ → Orth x q a₂ → Orth x p b₁ → Orth x q b₂ → ∃ S ⊆ B, IsClifton x S p q := by
      intro a₁ a₂ b₁ b₂ h1 h2 ap D1 D2 D4 D5 o1 o2 o3 o4
      let f : Fin 8 → V := ![p, q, a, b, b₂, a₂, b₁, a₁]
      have inj : Function.Injective f := by
        rw [← List.nodup_ofFn]
        have ap' : ∀ p ∈ [a₁, a₂, a], ∀ q ∈ [b₁, b₂, b], p ≠ q := ap
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at ap'
        have := (np D1); have := (np D2); have := (np D3); have := (np D4); have := (np D5); have := (np D6)
        have := h1.1.ne; have := h1.2.1.ne; have := h1.2.2.ne; have := h2.1.ne; have := h2.2.1.ne; have := h2.2.2.ne
        simp only [f, List.ofFn_succ, List.ofFn_zero, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one, Matrix.cons_val_one, List.nodup_nil, not_false_eq_true, and_true]
        grind
      have hp := picture_of (L := clifton) hx inj (fun i j hij => ?_) 0 1 npq (by decide +kernel)
      · refine ⟨_, ?_, f, hp, rfl, rfl⟩
        rintro _ ⟨i, rfl⟩
        fin_cases i
        exacts [pB, qB, D3.1, D6.1, D5.1, D2.1, D4.1, D1.1]
      · have : ∀ i j, joined clifton i j → (i, j) ∈ ([(2, 5), (2, 7), (5, 7), (3, 4), (3, 6), (4, 6), (0, 6), (0, 7), (1, 4), (1, 5), (2, 3)] : List (Fin 8 × Fin 8)) ∨
            (j, i) ∈ ([(2, 5), (2, 7), (5, 7), (3, 4), (3, 6), (4, 6), (0, 6), (0, 7), (1, 4), (1, 5), (2, 3)] : List (Fin 8 × Fin 8)) := by decide +kernel
        have all : ∀ e ∈ ([(2, 5), (2, 7), (5, 7), (3, 4), (3, 6), (4, 6), (0, 6), (0, 7), (1, 4), (1, 5), (2, 3)] : List (Fin 8 × Fin 8)), Orth x (f e.1) (f e.2) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨sym0 h1.2.2.2, sym0 h1.2.1.2, sym0 h1.1.2, sym0 h2.2.2.2, sym0 h2.2.1.2, sym0 h2.1.2, o3, o1, o4, o2, ab.2⟩
        rcases this i j hij with e | e
        exacts [all _ e, sym0 (all _ e)]
    rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2
    · exact (one_nb hx h1 (np D3).1 m1 m2).elim
    · rcases m3 with m3 | m3 <;> rcases m4 with m4 | m4
      · exact (one_nb hx h2 (np D6).1 m3 m4).elim
      · exact key a₁ a₂ b₁ b₂ h1 h2 ap D1 D2 D4 D5 m1 m2 m3 m4
      · exact key a₁ a₂ b₂ b₁ h1 h2.swap (fun u hu v hv => ap u hu v (by simp at hv ⊢; tauto)) D1 D2 D5 D4 m1 m2 m4 m3
      · exact (one_nb hx h2 (np D6).2 m3 m4).elim
    · rcases m3 with m3 | m3 <;> rcases m4 with m4 | m4
      · exact (one_nb hx h2 (np D6).1 m3 m4).elim
      · exact key a₂ a₁ b₁ b₂ h1.swap h2 (fun u hu v hv => ap u (by simp at hu ⊢; tauto) v hv) D2 D1 D4 D5 m2 m1 m3 m4
      · exact key a₂ a₁ b₂ b₁ h1.swap h2.swap (fun u hu v hv => ap u (by simp at hu ⊢; tauto) v (by simp at hv ⊢; tauto)) D2 D1 D5 D4 m2 m1 m4 m3
      · exact (one_nb hx h2 (np D6).2 m3 m4).elim
    · exact (one_nb hx h1 (np D3).2 m1 m2).elim
  · -- the fork: `z` and `a'` go to different ones of `p`, `q`, and so do `z` and `b'`: a ring of four
    exfalso
    obtain ⟨z, a', a, b', b, d', d₁, d₂, h1, h2, -, -, -, ap, -, ⟨D1, D2, D3, D4, D5, -⟩, m1, m2, m3, -⟩ := h0
    have np : ∀ {w}, w ∈ B \ {p, q} → p ≠ w ∧ q ≠ w := fun hw => ⟨fun e => hw.2 (by simp [← e]), fun e => hw.2 (by simp [← e])⟩
    have ab' : a' ≠ b' := ap _ (by simp) _ (by simp)
    rcases m1 with m1 | m1
    · have o1 := m2.resolve_left fun k => one_nb hx h1 (np D3).1 m1 k
      have o2 := m3.resolve_left fun k => one_nb hx h2 (np D5).1 m1 k
      exact no_ring_of_four hx (np D1).2 ab' o1 (sym0 h1.1.2) h2.1.2 (sym0 o2)
    · have o1 := m2.resolve_right fun k => one_nb hx h1 (np D3).2 m1 k
      have o2 := m3.resolve_right fun k => one_nb hx h2 (np D5).2 m1 k
      exact no_ring_of_four hx (np D1).1 ab' o1 (sym0 h1.1.2) h2.1.2 (sym0 o2)

/-- The type of the eight-ray side is exactly 00, 01, 10. -/
theorem IsClifton.typ {S : Set V} {p q : V} (h : IsClifton x S p q) : typ2 x S p q = {s | s ≠ (true, true)} := by
  obtain ⟨f, hf, rfl, rfl⟩ := h
  ext ⟨s, t⟩
  constructor
  · rintro ⟨c, hc, h1, h2⟩ e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have p1 := h1.1 rfl
    have p2 := h2.1 rfl
    have no : ∀ i j, joined clifton i j → f i ∈ c → f j ∉ c := fun i j hij hi hj =>
      hc.not_orth _ hi _ hj (hf.1.ne hij.1) ((hf.2.2 i j).2 hij)
    have base : ∀ i j k, joined clifton i j → joined clifton i k → joined clifton j k → f i ∈ c ∨ f j ∈ c ∨ f k ∈ c := by
      intro i j k h1 h2 h3
      obtain ⟨l, hl⟩ := hc.meets ![f i, f j, f k] (by
        intro a b ab
        have := (hf.2.2 i j).2 h1; have := (hf.2.2 i k).2 h2; have := (hf.2.2 j k).2 h3
        fin_cases a <;> fin_cases b <;> first | exact absurd rfl ab | assumption | exact sym0 (by assumption)) (by
        intro a; rw [hf.2.1]; fin_cases a <;> exact ⟨_, rfl⟩)
      fin_cases l
      exacts [Or.inl hl, Or.inr (Or.inl hl), Or.inr (Or.inr hl)]
    have n7 := no 0 7 (by decide) p1
    have n6 := no 0 6 (by decide) p1
    have n4 := no 1 4 (by decide) p2
    have n5 := no 1 5 (by decide) p2
    rcases base 2 5 7 (by decide) (by decide) (by decide) with k | k | k
    · rcases base 3 4 6 (by decide) (by decide) (by decide) with l | l | l
      exacts [no 2 3 (by decide) k l, n4 l, n6 l]
    · exact n5 k
    · exact n7 k
  · intro hst
    have key : ∀ s t : Bool, (s, t) ≠ (true, true) → ∃ u : Finset (Fin 8), (∀ i ∈ u, ∀ j ∈ u, ¬joined clifton i j) ∧
        (∀ i j k, joined clifton i j → joined clifton i k → joined clifton j k → i ∈ u ∨ j ∈ u ∨ k ∈ u) ∧ (s = true ↔ 0 ∈ u) ∧ (t = true ↔ 1 ∈ u) := by
      intro s t h
      cases s <;> cases t
      · exact ⟨{2, 4}, by decide +kernel, by decide +kernel, by decide, by decide⟩
      · exact ⟨{1, 2, 6}, by decide +kernel, by decide +kernel, by decide, by decide⟩
      · exact ⟨{0, 2, 4}, by decide +kernel, by decide +kernel, by decide, by decide⟩
      · exact absurd rfl h
    obtain ⟨u, h1, h2, h3, h4⟩ := key s t hst
    obtain ⟨c, hc, hm⟩ := hf.colouring u h1 h2
    exact ⟨c, hc, h3.trans (hm 0).symm, h4.trans (hm 1).symm⟩

end SmallCuts
