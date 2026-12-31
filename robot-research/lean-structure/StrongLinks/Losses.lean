import StrongLinks.Table

/-!
# 056bp25, section 1, and the reduction of 056bp28

READ THIS.  `four_choice`: four further bases with at most one lost place in all have a formal choice.  `some_colour`: if each of the four has more than 60 available places in 24 colourings, some colouring
has at most one loss, so a formal choice.  `four_more`: with the finite search `LowSearch`, four more bases.  `two_fail`: two further bases have no formal choice only if one has no available place or both
have a single one, in contact; `pole_more`: with `NoCover`, two more bases and a ray `v` at one.
-/

open scoped InnerProductSpace
open Classical TriangleRules Finset SevenAndThree

namespace StrongLinks

variable {V : Type} {G : SimpleGraph V}

/-! ### Lists of bases -/

/-- A list of `k` bases that includes all of `N`. -/
theorem pad_list {k : ℕ} {T0 : Finset V} (h0 : G.IsNClique 3 T0) (N : Finset (Finset V)) (hN : N.card ≤ k) (hc : ∀ T ∈ N, G.IsNClique 3 T) :
    ∃ F : Fin k → Finset V, (∀ i, G.IsNClique 3 (F i)) ∧ ∀ T ∈ N, ∃ i, F i = T := by
  let e := N.equivFin
  refine ⟨fun i => if h : i.val < N.card then (e.symm ⟨i, h⟩).1 else T0, fun i => ?_, fun T hT => ⟨⟨(e ⟨T, hT⟩).1, (e ⟨T, hT⟩).2.trans_le hN⟩, ?_⟩⟩
  · by_cases h : i.val < N.card
    · simp only [h, dite_true]; exact hc _ (Subtype.prop _)
    · simp only [h, dite_false]; exact h0
  · have h : (e ⟨T, hT⟩).1 < N.card := (e ⟨T, hT⟩).2
    change (if h : (e ⟨T, hT⟩).1 < N.card then (e.symm ⟨(e ⟨T, hT⟩).1, h⟩).1 else T0) = T
    rw [dif_pos h, Fin.eta, Equiv.symm_apply_apply]

/-- A formal choice for the list `F` gives a colouring that hits all of `N` (056bp24, section 2, for at most four bases). -/
theorem repair_list (sq : NoSquare G) {k : ℕ} {F : Fin k → Finset V} (hF : ∀ i, G.IsNClique 3 (F i)) {N : Finset (Finset V)} (hN : N.card ≤ 4) (sub : ∀ T ∈ N, ∃ i, F i = T) {c : Set V}
    (hc : Independent G c) {y : Fin k → V} (hy : Choice G F c y) : ∃ S, c ⊆ S ∧ Independent G S ∧ ∀ T ∈ N, ∃ v ∈ T, v ∈ S := by
  choose idx hidx using fun T : N => sub T.1 T.2
  obtain ⟨S, s1, -, s3, s4⟩ := repair (ι := N) (by rw [Fintype.card_coe]; exact hN) sq (F := fun T => T.1) (fun T => hidx T ▸ hF _) Subtype.val_injective hc (x := fun T => y (idx T))
    ⟨fun T => by have := hy.mem (idx T); rwa [hidx] at this, fun T => hy.free _, fun T T' d => hy.apart _ _ (by rw [hidx, hidx]; exact d)⟩
  exact ⟨S, s1, s3, fun T hT => s4 ⟨T, hT⟩⟩

/-! ### 056bp25, section 1: few losses -/

/-- The available places of a base. -/
noncomputable def places (G : SimpleGraph V) (c : Set V) (T : Finset V) : Finset V := T.filter fun a => Available G c a

/-- Two places of `T` that are not in conflict with `a`. -/
theorem two_left (sq : NoSquare G) {T T' : Finset V} (h : G.IsNClique 3 T) (h' : G.IsNClique 3 T') {c : Set V} (full : (places G c T').card = 3) {a : V} (ha : a ∈ T) :
    ∃ g : Bool → V, Function.Injective g ∧ ∀ s, g s ∈ T' ∧ Available G c (g s) ∧ ¬(Disjoint T T' ∧ G.Adj a (g s)) := by
  have all : ∀ b ∈ T', Available G c b := fun b hb => by
    have : places G c T' = T' := eq_of_subset_of_card_le (filter_subset _ _) (by rw [full, h'.card_eq])
    rw [← this] at hb; exact (mem_filter.1 hb).2
  have one : (T'.filter fun b => Disjoint T T' ∧ G.Adj a b).card ≤ 1 := card_le_one.2 fun b hb b' hb' => by
    rw [mem_filter] at hb hb'
    exact (one_contact sq h h' hb.2.1 ha hb.1 ha hb'.1 hb.2.2 hb'.2.2).2
  have two : 1 < (T'.filter fun b => ¬(Disjoint T T' ∧ G.Adj a b)).card := by
    have := card_filter_add_card_filter_not (s := T') fun b => Disjoint T T' ∧ G.Adj a b
    rw [h'.card_eq] at this; omega
  obtain ⟨b, hb, b', hb', ne⟩ := one_lt_card.1 two
  rw [mem_filter] at hb hb'
  refine ⟨fun s => if s then b else b', fun s t => ?_, fun s => ?_⟩
  · cases s <;> cases t <;> simp [ne, ne.symm]
  · cases s
    · exact ⟨hb'.1, all _ hb'.1, hb'.2⟩
    · exact ⟨hb.1, all _ hb.1, hb.2⟩

theorem fin4_rest : ∀ i : Fin 4, ∃ j k l, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ ∀ m, m = i ∨ m = j ∨ m = k ∨ m = l := by decide

/-- **At most one lost place in four bases**: a formal choice exists. -/
theorem four_choice (sq : NoSquare G) {F : Fin 4 → Finset V} (hF : ∀ i, G.IsNClique 3 (F i)) {c : Set V} (h : 11 ≤ ∑ i, (places G c (F i)).card) : ∃ y, Choice G F c y := by
  have le : ∀ i, (places G c (F i)).card ≤ 3 := fun i => (hF i).card_eq ▸ card_filter_le _ _
  obtain ⟨i, hi⟩ : ∃ i, ∀ j, j ≠ i → (places G c (F j)).card = 3 := by
    by_contra no; push Not at no
    obtain ⟨j, -, hj⟩ := no 0
    obtain ⟨k, kj, hk⟩ := no j
    have := le j; have := le k
    have s : ∑ i, (places G c (F i)).card ≤ ∑ i : Fin 4, (if i = j then 2 else if i = k then 2 else 3) := sum_le_sum fun i _ => by
      split_ifs with h1 h2
      · subst h1; omega
      · subst h2; omega
      · exact le i
    have t : ∀ j k : Fin 4, k ≠ j → ∑ i : Fin 4, (if i = j then 2 else if i = k then 2 else 3) = 10 := by decide
    rw [t j k kj] at s; omega
  obtain ⟨p, q, r, ip, iq, ir, pq, pr, qr, cov⟩ := fin4_rest i
  obtain ⟨a, ha⟩ : (places G c (F i)).Nonempty := by
    rw [← card_pos]
    have s : ∑ m, (places G c (F m)).card = (places G c (F i)).card + 9 := by
      rw [← add_sum_erase _ _ (mem_univ i), sum_congr rfl fun m hm => hi m (ne_of_mem_erase hm), sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; rfl
    omega
  obtain ⟨ha, av⟩ := mem_filter.1 ha
  obtain ⟨gp, jp, hp⟩ := two_left sq (hF i) (hF p) (hi p ip.symm) ha
  obtain ⟨gq, jq, hq⟩ := two_left sq (hF i) (hF q) (hi q iq.symm) ha
  obtain ⟨gr, jr, hr⟩ := two_left sq (hF i) (hF r) (hi r ir.symm) ha
  have uni : ∀ {j k : Fin 4} {g g' : Bool → V}, Function.Injective g → Function.Injective g' → (∀ s, g s ∈ F j) → (∀ s, g' s ∈ F k) → ∀ a b a' b', decide (Disjoint (F j) (F k) ∧ G.Adj (g a) (g' b)) = true →
      decide (Disjoint (F j) (F k) ∧ G.Adj (g a') (g' b')) = true → a = a' ∧ b = b' := fun {j k g g'} hg hg' m m' a b a' b' h1 h2 => by
    obtain ⟨d, e1⟩ := of_decide_eq_true h1; obtain ⟨-, e2⟩ := of_decide_eq_true h2
    have := one_contact sq (hF j) (hF k) d (m a) (m' b) (m a') (m' b') e1 e2
    exact ⟨hg this.1, hg' this.2⟩
  obtain ⟨s, t, u, h1, h2, h3⟩ := two_two_two _ _ _ (uni jp jq (fun s => (hp s).1) fun s => (hq s).1) (uni jp jr (fun s => (hp s).1) fun s => (hr s).1) (uni jq jr (fun s => (hq s).1) fun s => (hr s).1)
  have h1 := of_decide_eq_false h1; have h2 := of_decide_eq_false h2; have h3 := of_decide_eq_false h3
  let y : Fin 4 → V := fun m => if m = i then a else if m = p then gp s else if m = q then gq t else gr u
  have yi : y i = a := by simp [y]
  have yp : y p = gp s := by simp [y, ip.symm]
  have yq : y q = gq t := by simp [y, iq.symm, pq.symm]
  have yr : y r = gr u := by simp [y, ir.symm, pr.symm, qr.symm]
  have irr : ∀ m, Disjoint (F m) (F m) → False := fun m d => by
    obtain ⟨z, hz⟩ : (F m).Nonempty := card_pos.1 (by rw [(hF m).card_eq]; norm_num)
    exact disjoint_left.1 d hz hz
  have pair : ∀ {j k : Fin 4} {b d : V}, ¬(Disjoint (F j) (F k) ∧ G.Adj b d) → (Disjoint (F j) (F k) → ¬G.Adj b d) ∧ (Disjoint (F k) (F j) → ¬G.Adj d b) := fun h => ⟨fun d a => h ⟨d, a⟩, fun d a => h ⟨d.symm, a.symm⟩⟩
  have aip := pair (hp s).2.2; have aiq := pair (hq t).2.2; have air := pair (hr u).2.2; have apq := pair h1; have apr := pair h2; have aqr := pair h3
  refine ⟨y, fun m => ?_, fun m => ?_, fun m n d => ?_⟩
  · rcases cov m with rfl | rfl | rfl | rfl
    · rw [yi]; exact ha
    · rw [yp]; exact (hp s).1
    · rw [yq]; exact (hq t).1
    · rw [yr]; exact (hr u).1
  · rcases cov m with rfl | rfl | rfl | rfl
    · rw [yi]; exact av
    · rw [yp]; exact (hp s).2.1
    · rw [yq]; exact (hq t).2.1
    · rw [yr]; exact (hr u).2.1
  · by_cases mn : m = n
    · subst mn; exact (irr m d).elim
    rcases cov m with e | e | e | e <;> rcases cov n with e' | e' | e' | e' <;> first
      | exact absurd (e.trans e'.symm) mn
      | (rw [e, e'] at d ⊢; simp only [yi, yp, yq, yr]; first | exact aip.1 d | exact aip.2 d | exact aiq.1 d | exact aiq.2 d | exact air.1 d | exact air.2 d | exact apq.1 d | exact apq.2 d | exact apr.1 d | exact apr.2 d | exact aqr.1 d | exact aqr.2 d)

/-- **More than 60 available places at each base** (at most 11 of 72 lost, 44 in all, over 24 colourings): some colouring loses at most one place. -/
theorem some_colour (sq : NoSquare G) {F : Fin 4 → Finset V} (hF : ∀ i, G.IsNClique 3 (F i)) (c : Fin 24 → Set V) (h : ∀ i, 60 < ∑ k, (places G (c k) (F i)).card) : ∃ k y, Choice G F (c k) y := by
  by_contra no; push Not at no
  have le : ∀ k, ∑ i, (places G (c k) (F i)).card ≤ 10 := fun k => by
    by_contra m
    obtain ⟨y, hy⟩ := four_choice sq hF (c := c k) (by omega)
    exact no k y hy
  have s1 : ∑ k, ∑ i, (places G (c k) (F i)).card ≤ ∑ _k : Fin 24, 10 := sum_le_sum fun k _ => le k
  have s2 : ∑ _i : Fin 4, 61 ≤ ∑ i, ∑ k, (places G (c k) (F i)).card := sum_le_sum fun i _ => h i
  rw [sum_comm] at s2
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at s1 s2
  omega

variable {x : V → E}

/-- One of the seven bases as a set. -/
theorem base_clique (hx : RealRays x) {n : ℕ} {e : Fin n → Fin 3 → V} (inj : ∀ i, Function.Injective (e i)) (b : ∀ i a b, a ≠ b → ⟪x (e i a), x (e i b)⟫_ℝ = 0) (i : Fin n) : (orthGraph x).IsNClique 3 (setOf e i) := by
  refine ⟨fun v hv w hw ne => ?_, by rw [setOf, card_image_of_injective _ (inj i), card_univ, Fintype.card_fin]⟩
  obtain ⟨a, -, rfl⟩ := mem_image.1 (mem_coe.1 hv); obtain ⟨a', -, rfl⟩ := mem_image.1 (mem_coe.1 hw)
  exact adj_of hx (b i a a' fun h => ne (by rw [h]))

theorem Exactly.inj {n : ℕ} {e : Fin n → Fin 3 → V} {T : Table n} (h : Exactly x e T) (i : Fin n) : Function.Injective (e i) := fun _ _ k => (h.disjoint _ _ _ _ k).2

/-- **056bp25**: four more bases, from the finite search for a base with at most 60 available places. -/
theorem four_more (H : LowSearch) (hx : RealRays x) {e : Fin 7 → Fin 3 → V} (ex : Exactly x e full) {N : Finset (Finset V)} (hN : N.card ≤ 4) (bN : ∀ B ∈ N, (orthGraph x).IsNClique 3 B) :
    ∃ c S, picked e (fullPal c) ⊆ S ∧ Independent (orthGraph x) S ∧ ∀ B ∈ N, ∃ v ∈ B, v ∈ S := by
  have sq := SevenAndThree.noSquare hx.1 hx.2
  obtain ⟨F, hF, sub⟩ := pad_list (base_clique hx ex.inj ex.base 0) N hN bN
  have : ∃ c y, Choice (orthGraph x) F (picked e (fullPal c)) y := by
    by_cases low : ∃ i, ∑ c, (places (orthGraph x) (picked e (fullPal c)) (F i)).card ≤ 60
    · exact H V x e hx ex F hF low
    · push Not at low; exact some_colour sq hF _ low
  obtain ⟨c, y, hy⟩ := this
  obtain ⟨S, h1, h2, h3⟩ := repair_list sq hF hN sub (picked_independent hx ex fits_full c) hy
  exact ⟨c, S, h1, h2, h3⟩

/-! ### 056bp28, section 2 -/

/-- **When two bases have no formal choice** (056bp28, section 2); `j`, `k` is their contact, if they are disjoint and have one. -/
theorem two_fail (sq : NoSquare G) {F : Fin 2 → Finset V} (hF : ∀ i, G.IsNClique 3 (F i)) {j k : V} (con : Disjoint (F 0) (F 1) → ∀ a ∈ F 0, ∀ b ∈ F 1, G.Adj a b → a = j ∧ b = k) {c : Set V}
    (no : ¬∃ y, Choice G F c y) : (∀ a ∈ F 0, ¬Available G c a) ∨ (∀ a ∈ F 1, ¬Available G c a) ∨ Disjoint (F 0) (F 1) ∧ Forced G c (F 0) j ∧ Forced G c (F 1) k := by
  by_contra m; push Not at m
  obtain ⟨⟨a, ha, a'⟩, ⟨b, hb, b'⟩, m⟩ := m
  -- every pair of available places is the contact
  have all : ∀ a ∈ F 0, Available G c a → ∀ b ∈ F 1, Available G c b → Disjoint (F 0) (F 1) ∧ G.Adj a b := fun a ha a' b hb b' => by
    by_contra q
    refine no ⟨![a, b], fun i => ?_, fun i => ?_, fun i i' d => ?_⟩
    · fin_cases i; exacts [ha, hb]
    · fin_cases i; exacts [a', b']
    · have irr : ∀ m, Disjoint (F m) (F m) → False := fun m d => by
        obtain ⟨z, hz⟩ : (F m).Nonempty := card_pos.1 (by rw [(hF m).card_eq]; norm_num)
        exact disjoint_left.1 d hz hz
      fin_cases i <;> fin_cases i'
      · exact (irr _ d).elim
      · exact fun h => q ⟨d, h⟩
      · exact fun h => q ⟨d.symm, h.symm⟩
      · exact (irr _ d).elim
  obtain ⟨d, ab⟩ := all a ha a' b hb b'
  obtain ⟨rfl, rfl⟩ := con d a ha b hb ab
  exact m d ⟨⟨ha, a', fun z hz z' => (con d z hz b hb (all z hz z' b hb b').2).1⟩, fun h => b' a h ab.symm⟩ ⟨⟨hb, b', fun z hz z' => (con d a ha z hz (all a ha a' z hz z').2).2⟩, fun h => a' b h ab⟩

/-- **056bp28**: two more bases and the ray `v` at one, from the searches `NoCover`. -/
theorem pole_more (H : NoCover) (hx : RealRays x) {e : Fin 7 → Fin 3 → V} (ex : Exactly x e full) (v : V) {N : Finset (Finset V)} (hN : N.card ≤ 2) (bN : ∀ B ∈ N, (orthGraph x).IsNClique 3 B) :
    ∃ c S, picked e (fullPal c) ⊆ S ∧ v ∈ S ∧ Independent (orthGraph x) S ∧ ∀ B ∈ N, ∃ w ∈ B, w ∈ S := by
  have sq := SevenAndThree.noSquare hx.1 hx.2
  obtain ⟨F, hF, sub⟩ := pad_list (base_clique hx ex.inj ex.base 0) N hN bN
  -- the contact of the two bases; without one, names that are not in the bases
  obtain ⟨j, k, c1, c2⟩ : ∃ j k, (Disjoint (F 0) (F 1) → ∀ a ∈ F 0, ∀ b ∈ F 1, (orthGraph x).Adj a b → a = j ∧ b = k) ∧ (Disjoint (F 0) (F 1) → j ∈ F 0 → k ∈ F 1 → (orthGraph x).Adj j k) := by
    by_cases h : Disjoint (F 0) (F 1) ∧ ∃ a ∈ F 0, ∃ b ∈ F 1, (orthGraph x).Adj a b
    · obtain ⟨d, a, ha, b, hb, ab⟩ := h
      exact ⟨a, b, fun d a' ha' b' hb' h => one_contact sq (hF 0) (hF 1) d ha' hb' ha hb h ab, fun _ _ _ => ab⟩
    · obtain ⟨z, hz⟩ : (F 1).Nonempty := card_pos.1 (by rw [(hF 1).card_eq]; norm_num)
      exact ⟨z, z, fun d a ha b hb ab => absurd ⟨d, a, ha, b, hb, ab⟩ h, fun d h0 => absurd hz (disjoint_left.1 d h0)⟩
  obtain ⟨c, av, y, hy⟩ : ∃ c, Available (orthGraph x) (picked e (fullPal c)) v ∧ ∃ y, Choice (orthGraph x) F (insert v (picked e (fullPal c))) y := by
    by_contra n
    refine H V x e hx ex v (F 0) (F 1) (hF 0) (hF 1) j k c2 fun c av => two_fail sq hF c1 fun q => n ⟨c, av, q⟩
  have ind : Independent (orthGraph x) (insert v (picked e (fullPal c))) := by
    rintro a (rfl | ha) b (rfl | hb) h
    · exact (orthGraph x).loopless.irrefl _ h
    · exact av b hb h
    · exact av a ha h.symm
    · exact picked_independent hx ex fits_full c a ha b hb h
  obtain ⟨S, s1, s2, s3⟩ := repair_list sq hF (hN.trans (by norm_num)) sub ind hy
  exact ⟨c, S, (Set.subset_insert _ _).trans s1, s1 (Set.mem_insert _ _), s2, s3⟩

end StrongLinks
