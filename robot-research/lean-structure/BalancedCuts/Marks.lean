import BalancedCuts.Basics

/-! # The four-mark theorem (084d, section 1) and covering a mark by a common normal (section 2) -/

open TriangleRules BowTies
open scoped InnerProductSpace

namespace BalancedCuts

variable {V : Type} {x : V → E} {S T M F : Finset V}

/-! ### Four marks -/

/-- Two rays that are short to each other are not both one. -/
theorem short_apart {Y : Type} {y : Y → E} (hy : IsRays y) {p q : Y} (h : YuOh.Short (orthGraph y) p q) {c : Set Y} (hc : IsColouring y Set.univ c) (hp : p ∈ c) (hq : q ∈ c) : False := by
  have ap : ∀ {a b}, a ∈ c → b ∈ c → ¬(orthGraph y).Adj a b := fun ha hb o => hc.not_orth _ ha _ hb o.1 o.2
  have tri : ∀ {a b d}, (orthGraph y).Adj a b → (orthGraph y).Adj a d → (orthGraph y).Adj b d → a ∉ c → b ∉ c → d ∈ c := by
    intro a b d ab ad bd ha hb
    obtain ⟨i, hi⟩ := hc.meets ![a, b, d] (by
      intro i j hij
      have := orth_symm (x := y) ab.2; have := orth_symm (x := y) ad.2; have := orth_symm (x := y) bd.2
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact ab.2 | exact ad.2 | exact bd.2 | assumption) fun _ => trivial
    fin_cases i
    exacts [absurd hi ha, absurd hi hb, hi]
  rcases h with h | ⟨a, b, d, a', b', e, G⟩
  · exact ap hp hq h
  · exact ap (tri G.ab G.ac G.bc (fun h => ap hp h G.pa) fun h => ap hq h G.qb) (tri G.ab' G.ad G.bd (fun h => ap hp h G.pa') fun h => ap hq h G.qb') G.cd

theorem isEmbedding_only (hx : IsRays x) (S : Finset V) : IsEmbedding (orthGraph (only x S)) (only x S) := ⟨(isRays_only hx S).ne_zero, (isRays_only hx S).not_parallel, fun _ _ h => h.2⟩

theorem bodyDiagonals_iff (hx : IsRays x) : BodyDiagonals x S F ↔ ∃ K : Set S, YuOh.ShortFour (orthGraph (only x S)) K ∧ Subtype.val '' K = (F : Set V) :=
  exists_congr fun K => by rw [YuOh.shortFour_iff (isEmbedding_only hx S) K]; exact ⟨fun ⟨W, h, h'⟩ => ⟨⟨W, h⟩, h'⟩, fun ⟨⟨W, h⟩, h'⟩ => ⟨W, h, h'⟩⟩

/-- **A KS colouring selects at most one body diagonal** of a Yu–Oh system in the family. -/
theorem diagonals_apart (hx : IsRays x) (h : BodyDiagonals x S F) {c : Set V} (hc : IsColouring x S c) {p q : V} (hp : p ∈ F) (hq : q ∈ F) (pc : p ∈ c) (qc : q ∈ c) : p = q := by
  obtain ⟨K, ⟨t, -, rfl, ht⟩, hK⟩ := (bodyDiagonals_iff hx).1 h
  obtain ⟨_, ⟨i, rfl⟩, rfl⟩ : p ∈ Subtype.val '' Set.range t := hK ▸ hp
  obtain ⟨_, ⟨j, rfl⟩, rfl⟩ : q ∈ Subtype.val '' Set.range t := hK ▸ hq
  by_contra e
  exact short_apart (isRays_only hx S) (ht i j fun e' => e (by rw [e'])) (col_only hc) pc qc

/-- **They cannot each be selected exactly once** by three KS colourings. -/
theorem not_thrice_of_diagonals (hx : IsRays x) (h : BodyDiagonals x S F) (h4 : F.card = 4) (hF : T = F) : ¬Thrice x S T M := by
  subst hF
  rintro ⟨c, h1, h2, -⟩
  choose! i hi using h2
  obtain ⟨p, hp, q, hq, pq, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := T) (t := Finset.univ) (f := i) (by simp [h4]) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  exact pq (diagonals_apart hx h (h1 (i p)) hp hq (hi p hp) (e ▸ hi q hq))

/-- Any three marks once, given that a colouring selects at most one of the four: then the fourth is never selected. -/
theorem never {f : V} [DecidableEq V] (ap : ∀ c, IsColouring x S c → ∀ p ∈ F, ∀ q ∈ F, p ∈ c → q ∈ c → p = q) (h4 : F.card = 4) (hf : f ∈ F) {c : Fin 3 → Set V} (h1 : ∀ i, IsColouring x S (c i))
    (h2 : ∀ v ∈ F.erase f, ∃ i, v ∈ c i) (i : Fin 3) : f ∉ c i := by
  intro hi
  choose! g hg using h2
  have inj : Set.InjOn g (F.erase f : Finset V) := fun p hp q hq e =>
    ap _ (h1 (g p)) p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq) (hg p hp) (by rw [e]; exact hg q hq)
  have : (F.erase f).image g = Finset.univ := Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn inj, Finset.card_erase_of_mem hf, h4]; rfl)
  obtain ⟨p, hp, e⟩ := Finset.mem_image.1 (this ▸ Finset.mem_univ i)
  exact Finset.ne_of_mem_erase hp (ap _ (h1 i) p (Finset.mem_of_mem_erase hp) f hf (e ▸ hg p hp) hi)

theorem test_diagonals [DecidableEq V] (hx : IsRays x) (hF : F ⊆ S) (h4 : F.card = 4) (h : ∀ p q : S, p.1 ∈ F → q.1 ∈ F → p ≠ q → YuOh.IsGadgetPair (orthGraph (only x S)) p q) : BodyDiagonals x S F := by
  refine (bodyDiagonals_iff hx).2 ⟨{v | v.1 ∈ F}, ?_, ?_⟩
  · let e := (F.equivFinOfCardEq h4).symm
    refine ⟨fun i => ⟨(e i).1, hF (e i).2⟩, fun i j hij => e.injective (Subtype.ext (congrArg (fun z : S => z.1) hij)), ?_, fun i j hij => Or.inr (h _ _ (e i).2 (e j).2 fun k => hij (e.injective (Subtype.ext (congrArg (fun z : S => z.1) k))))⟩
    ext v
    constructor
    · intro hv
      exact ⟨e.symm ⟨v.1, hv⟩, Subtype.ext (by simp)⟩
    · rintro ⟨i, rfl⟩; exact (e i).2
  · ext v
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hv; exact ⟨⟨v, hF hv⟩, hv, rfl⟩

/-- **The four-mark theorem.**  At most 18 covered rays, four marks `F`: three KS colourings select every mark exactly once, except precisely when the marks are the body diagonals of a Yu–Oh system
in the family. -/
theorem four_marks (h3 : ThreeColours16) (h4 : FourMarksTest) (hx : IsRays x) (hS : AllCovered x S) (hc : S.card ≤ 18) (hF : F ⊆ S) (hF4 : F.card = 4) :
    Thrice x S F ∅ ↔ ¬BodyDiagonals x S F := by
  classical
  refine ⟨fun h k => not_thrice_of_diagonals hx k hF4 rfl h, fun h => ?_⟩
  by_cases k : ∃ χ, Proper x S χ
  · obtain ⟨χ, k⟩ := k; exact thrice_of_proper k hF
  · exact (h4 x S F hx hS hc k hF hF4).resolve_right fun k => h (test_diagonals hx hF hF4 k.1)

/-- **In the exception** any three of the four marks can each be selected once, with the fourth never selected. -/
theorem four_marks_exception (h3 : ThreeColours16) (h4 : FourMarksTest) (hx : IsRays x) (hS : AllCovered x S) (hc : S.card ≤ 18) (hF : F ⊆ S) (hF4 : F.card = 4) (h : BodyDiagonals x S F)
    [DecidableEq V] {f : V} (hf : f ∈ F) : ∃ c : Fin 3 → Set V, (∀ i, IsColouring x S (c i)) ∧ (∀ v ∈ F, v ≠ f → ∃! i, v ∈ c i) ∧ ∀ i, f ∉ c i := by
  have k : ¬∃ χ, Proper x S χ := fun ⟨χ, k⟩ => not_thrice_of_diagonals (M := ∅) hx h hF4 rfl (thrice_of_proper k hF)
  rcases h4 x S F hx hS hc k hF hF4 with k | ⟨-, k⟩
  · exact absurd k (not_thrice_of_diagonals hx h hF4 rfl)
  · obtain ⟨c, h1, h2, h3⟩ := k f hf
    refine ⟨c, h1, fun v hv e => ?_, never (fun c hc p hp q hq => diagonals_apart hx h hc hp hq) hF4 hf h1 h2⟩
    have hv := Finset.mem_erase.2 ⟨e, hv⟩
    obtain ⟨i, hi⟩ := h2 v hv
    exact ⟨i, hi, fun j hj => h3 v (Or.inl hv) j i hj hi⟩

/-- **In particular** at most three marks exactly once and others at most once, at most four together. -/
theorem marks_covered (h3 : ThreeColours16) (h4 : FourMarksTest) (hx : IsRays x) (hS : AllCovered x S) (hc : S.card ≤ 18) (hT : T ⊆ S) (hT3 : T.card ≤ 3) (hM : T.card + M.card ≤ 4) :
    Thrice x S T M := by
  classical
  by_cases k : ∃ χ, Proper x S χ
  · obtain ⟨χ, k⟩ := k; exact thrice_of_proper k hT
  · have h17 : 17 ≤ S.card := by by_contra h; exact k (h3 x S hx hS (by omega))
    obtain ⟨F, h1, h2, hF4⟩ := Finset.exists_subsuperset_card_eq (s := T ∪ M ∩ S) (t := S) (n := 4) (Finset.union_subset hT Finset.inter_subset_right)
      ((Finset.card_union_le _ _).trans ((Nat.add_le_add_left (Finset.card_le_card Finset.inter_subset_left) _).trans hM)) (by omega)
    have hTF : T ⊆ F := Finset.subset_union_left.trans h1
    have hMF : ∀ v ∈ M, v ∈ S → v ∈ F := fun v h h' => h1 (Finset.mem_union_right _ (Finset.mem_inter.2 ⟨h, h'⟩))
    by_cases hb : BodyDiagonals x S F
    · obtain ⟨f, hf, hfT⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := T) (t := F) (by omega)
      obtain ⟨c, c1, c2, c3⟩ := four_marks_exception h3 h4 hx hS hc h2 hF4 hb hf
      refine ⟨c, c1, fun v hv => (c2 v (hTF hv) fun e => hfT (e ▸ hv)).exists, fun v hv i j hi hj => ?_⟩
      have hvF : v ∈ F := hv.elim (fun h => hTF h) fun h => hMF v h ((c1 i).subset hi)
      by_cases e : v = f
      · subst e; exact absurd hi (c3 i)
      · exact (c2 v hvF e).unique hi hj
    · obtain ⟨c, c1, c2, c3⟩ := (four_marks h3 h4 hx hS hc h2 hF4).2 hb
      exact ⟨c, c1, fun v hv => c2 v (hTF hv), fun v hv i j hi hj => c3 v (Or.inl (hv.elim (fun h => hTF h) fun h => hMF v h ((c1 i).subset hi))) i j hi hj⟩

/-! ### Uncovered marks -/

open Classical in
/-- **Covering the marks** (section 2): if every covered set of at most `N` rays has three such colourings, then so has every set `S` that has at most `N` rays together with one ray for each uncovered mark
of `T`: isolated marks are left out and added with any value, the others are covered by a common normal. -/
theorem thrice_cover (N K : ℕ) (H : ∀ {V : Type} (x : V → E) (S T M : Finset V), IsRays x → AllCovered x S → S.card ≤ N → T ⊆ S → T.card ≤ 3 → T.card + M.card ≤ K → Thrice x S T M) :
    ∀ (m : ℕ) {V : Type} (x : V → E) (S T M : Finset V), IsRays x → T ⊆ S → T.card ≤ 3 → T.card + M.card ≤ K → (T.filter fun v => ¬Covered x S v).card ≤ m → S.card + m ≤ N → Thrice x S T M := by
  intro m
  induction m with
  | zero =>
    intro V x S T M hx hT hT3 hK hu hS
    have hall : ∀ v ∈ T, Covered x S v := fun v hv => by
      by_contra k
      have := Finset.card_eq_zero.1 (Nat.le_zero.1 hu)
      exact Finset.notMem_empty v (this ▸ Finset.mem_filter.2 ⟨hv, k⟩)
    let S0 := S.filter fun v => Covered x S v
    have m0 : ∀ v, v ∈ S0 ↔ v ∈ S ∧ Covered x S v := fun v => Finset.mem_filter
    have h0 : AllCovered x S0 := fun v hv => by
      obtain ⟨a, ha, b, hb, B⟩ := ((m0 v).1 hv).2
      have hv := ((m0 v).1 hv).1
      exact ⟨a, (m0 a).2 ⟨ha, v, hv, b, hb, B.rot⟩, b, (m0 b).2 ⟨hb, v, hv, a, ha, B.swap.rot⟩, B⟩
    obtain ⟨c, h1, h2, h3⟩ := H x S0 T M hx h0 ((Finset.card_filter_le _ _).trans (by omega)) (fun v hv => (m0 v).2 ⟨hT hv, hall v hv⟩) hT3 hK
    exact ⟨c, fun i => extend (Finset.filter_subset _ _) (fun v hv k hc => k ((m0 v).2 ⟨hv, hc⟩)) hx (h1 i), h2, h3⟩
  | succ m ih =>
    intro V x S T M hx hT hT3 hK hu hS
    by_cases hp : ∃ p ∈ T, ¬Covered x S p
    swap
    · push Not at hp
      exact ih x S T M hx hT hT3 hK (by rw [Finset.filter_false_of_mem fun v hv => not_not.2 (hp v hv)]; simp) (by omega)
    obtain ⟨p, hpT, hp⟩ := hp
    have hpS := hT hpT
    have hpu : p ∈ T.filter fun v => ¬Covered x S v := Finset.mem_filter.2 ⟨hpT, hp⟩
    have cu := Finset.card_erase_of_mem hpu
    by_cases hn : ∃ n ∈ S, Orth x p n
    · obtain ⟨n, hn, o⟩ := hn
      obtain ⟨V', x', f, t, hx', hf, pt, nt⟩ := exists_normal hx o
      have mm : ∀ a ∈ S, f a ∈ insert t (S.map f) := fun a ha => Finset.mem_insert_of_mem (Finset.mem_map_of_mem f ha)
      have cov : ∀ v, Covered x S v → Covered x' (insert t (S.map f)) (f v) := fun v ⟨a, ha, b, hb, B⟩ =>
        ⟨f a, mm a ha, f b, mm b hb, (orth_map hf).2 B.1, (orth_map hf).2 B.2.1, (orth_map hf).2 B.2.2⟩
      have covp : Covered x' (insert t (S.map f)) (f p) := ⟨f n, mm n hn, t, Finset.mem_insert_self _ _, (orth_map hf).2 o, pt, nt⟩
      have := card_normal f t S
      obtain ⟨c, h1, h2, h3⟩ := ih x' (insert t (S.map f)) (T.map f) (M.map f) hx' (fun v hv => by obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hv; exact mm a (hT ha)) (by simpa using hT3) (by simpa using hK)
        (by
          refine le_trans (Finset.card_le_card (t := ((T.filter fun v => ¬Covered x S v).erase p).map f) fun v hv => ?_) (by rw [Finset.card_map]; omega)
          obtain ⟨hv, k⟩ := Finset.mem_filter.1 hv
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hv
          exact Finset.mem_map_of_mem f (Finset.mem_erase.2 ⟨fun e => k (e ▸ covp), Finset.mem_filter.2 ⟨ha, fun h => k (cov a h)⟩⟩)) (by omega)
      refine ⟨fun i => {v | v ∈ S ∧ f v ∈ c i}, fun i => pull hf (h1 i), fun v hv => ?_, fun v hv i j hi hj => h3 (f v) (hv.imp (Finset.mem_map_of_mem f) (Finset.mem_map_of_mem f)) i j hi.2 hj.2⟩
      obtain ⟨i, hi⟩ := h2 (f v) (Finset.mem_map_of_mem f hv)
      exact ⟨i, hT hv, hi⟩
    · push Not at hn
      have cs := Finset.card_erase_of_mem hpS
      have ct := Finset.card_erase_of_mem hpT
      have cm := Finset.card_erase_le (s := M) (a := p)
      have hpos := Finset.card_pos.2 ⟨p, hpS⟩
      have ne : ∀ {a b}, a ∈ S → Orth x a b → b ≠ p := fun ha o e => hn _ ha (orth_symm (e ▸ o))
      obtain ⟨c, h1, h2, h3⟩ := ih x (S.erase p) (T.erase p) (M.erase p) hx (Finset.erase_subset_erase _ hT) (by omega) (by omega)
        (by
          refine le_trans (Finset.card_le_card (t := (T.filter fun v => ¬Covered x S v).erase p) fun v hv => ?_) (by omega)
          obtain ⟨hv, k⟩ := Finset.mem_filter.1 hv
          obtain ⟨hvp, hv⟩ := Finset.mem_erase.1 hv
          refine Finset.mem_erase.2 ⟨hvp, Finset.mem_filter.2 ⟨hv, fun ⟨a, ha, b, hb, B⟩ => k ⟨a, Finset.mem_erase.2 ⟨ne (hT hv) B.1, ha⟩, b, Finset.mem_erase.2 ⟨ne (hT hv) B.2.1, hb⟩, B⟩⟩⟩) (by omega)
      have pc : ∀ i, p ∉ c i := fun i h => Finset.notMem_erase p S ((h1 i).subset h)
      refine ⟨fun i => if i = 0 then c 0 ∪ ({p} ∩ (S : Set V)) else c i, fun i => ?_, fun v hv => ?_, fun v hv i j hi hj => ?_⟩
      · dsimp only
        split_ifs with e
        · exact add_free hx hn (h1 0)
        · exact extend (Finset.erase_subset _ _) (fun v hv k => by
            have : v = p := by by_contra e; exact k (Finset.mem_erase.2 ⟨e, hv⟩)
            exact this ▸ hp) hx (h1 i)
      · by_cases e : v = p
        · exact ⟨0, by simp [e, hpS]⟩
        · obtain ⟨i, hi⟩ := h2 v (Finset.mem_erase.2 ⟨e, hv⟩)
          refine ⟨i, ?_⟩
          dsimp only
          split_ifs with e0
          exacts [Or.inl (e0 ▸ hi), hi]
      · by_cases e : v = p
        · subst e
          have : ∀ i, v ∈ (if i = 0 then c 0 ∪ ({v} ∩ (S : Set V)) else c i) → i = 0 := fun i h => by by_contra k; rw [ite_eq_right k] at h; exact pc i h
          rw [this i hi, this j hj]
        · have : ∀ i, v ∈ (if i = 0 then c 0 ∪ ({p} ∩ (S : Set V)) else c i) → v ∈ c i := fun i h => by
            split_ifs at h with k
            · subst k; exact h.resolve_right fun h => e h.1
            · exact h
          exact h3 v (hv.imp (fun h => Finset.mem_erase.2 ⟨e, h⟩) fun h => Finset.mem_erase.2 ⟨e, h⟩) i j (this i hi) (this j hj)

end BalancedCuts
