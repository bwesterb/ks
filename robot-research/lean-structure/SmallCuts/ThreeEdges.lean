import SmallCuts.Basics

/-! # Cuts of three right angles (054c, section 2) -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut

namespace SmallCuts

variable {V : Type} {x : V → E} {S : Set V} {a b : Fin 3 → V}

theorem no_four_of_three : ∀ i j k l : Fin 3, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → False := by
  intro i j k l; simp only [ne_eq, Fin.ext_iff]; omega

/-- Exactly three right angles across, `a i`-`b i`, with six different ends. -/
structure Cut3 (x : V → E) (S : Set V) (a b : Fin 3 → V) : Prop where
  injA : Function.Injective a
  injB : Function.Injective b
  memA : ∀ i, a i ∈ S
  memB : ∀ i, b i ∉ S
  orth : ∀ i, Orth x (a i) (b i)
  all : ∀ p ∈ S, ∀ q ∉ S, Orth x p q → ∃ i, p = a i ∧ q = b i

theorem Cut3.symm (C : Cut3 x S a b) : Cut3 x Sᶜ b a :=
  ⟨C.injB, C.injA, C.memB, fun i h => h (C.memA i), fun i => sym0 (C.orth i), fun p hp q hq o => by
    obtain ⟨i, h1, h2⟩ := C.all q (not_not.1 hq) p hp (sym0 o)
    exact ⟨i, h2, h1⟩⟩

/-- No base crosses. -/
theorem Cut3.bases (C : Cut3 x S a b) (hx : IsRays x) (T : Fin 3 → V) (hT : IsBase x T) : (∀ i, T i ∈ S) ∨ ∀ i, T i ∈ Sᶜ := by
  by_contra h
  push Not at h
  have inj := IsBase.inj hx hT
  obtain ⟨i, j, k, ij, ik, jk, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ := crossing (S := S) (T := T) (by push Not; exact h.1) (by
    push Not; obtain ⟨i, hi⟩ := h.2; exact ⟨i, not_not.1 hi⟩)
  · obtain ⟨p, p1, p2⟩ := C.all _ h1 _ h2 (hT i j ij)
    obtain ⟨q, q1, q2⟩ := C.all _ h1 _ h3 (hT i k ik)
    exact jk (inj (by rw [p2, q2, C.injA (p1.symm.trans q1)]))
  · obtain ⟨p, p1, p2⟩ := C.all _ h2 _ h1 (hT j i ij.symm)
    obtain ⟨q, q1, q2⟩ := C.all _ h3 _ h1 (hT k i ik.symm)
    exact jk (inj (by rw [p1, q1, C.injB (p2.symm.trans q2)]))

/-- Colourings of the two parts never cover all three right angles by a 0. -/
theorem Cut3.no_glue (C : Cut3 x S a b) (hx : IsKS x) {c d : Set V} (hc : IsColouring x S c) (hd : IsColouring x Sᶜ d) :
    ∃ i, a i ∈ c ∧ b i ∈ d := by
  by_contra h
  push Not at h
  refine glue hx hc hd (fun w h1 h2 => absurd h1 h2) (fun p hp q hq _ _ o => ?_) (C.bases hx.isRays)
  obtain ⟨i, rfl, rfl⟩ := C.all p (hc.subset hp) q (hd.subset hq) o
  exact h i hp hq

variable [Fintype V]

/-- **The part with at least 19 rays forces its three ends to 1; the other part is a base.** -/
theorem Cut3.core (C : Cut3 x S a b) (hx : RayCritical x) (h20 : ThreeLoose.ZeroNeeds 20) (h23 : ForcedOne.OneNeeds 23)
    (hn : Fintype.card V ≤ 31) (big : 19 ≤ S.ncard) : PrivateBase x Sᶜ ∧ ∀ i, AllOne x S (a i) := by
  have hr := hx.ks.isRays
  have hcard : S.ncard + Sᶜ.ncard = Fintype.card V := by rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
  have forced : ∀ i, AllOne x S (a i) := by
    intro i c hc
    by_contra h
    obtain ⟨j, k, hjk⟩ : ∃ j k : Fin 3, ∀ l, l ≠ i → l = j ∨ l = k := by
      have : ∀ i : Fin 3, ∃ j k : Fin 3, ∀ l, l ≠ i → l = j ∨ l = k := by decide
      exact this i
    obtain ⟨d, hd, d1, d2⟩ := two_zeros (A := Sᶜ) hr h20 h23 (by omega) (C.memB j) (C.memB k)
    obtain ⟨l, h1, h2⟩ := C.no_glue hx.ks hc hd
    rcases hjk l (fun e => h (e ▸ h1)) with rfl | rfl
    exacts [d1 h2, d2 h2]
  have h23' := (forced 0).card hr h23 (C.memA 0)
  obtain ⟨c0, hc0⟩ := col hx (A := S) (C.memB 0)
  -- the three ends in the small part form a base
  have base : IsBase x b := by
    rcases leave_out_col (B := Sᶜ) hr (by omega) (Set.range b) with ⟨d, hd, h⟩ | h | h | h
    · obtain ⟨i, -, h2⟩ := C.no_glue hx.ks hc0 hd
      exact absurd h2 (h _ ⟨i, rfl⟩)
    · obtain ⟨p, q, r, ⟨h1, h2, h3⟩, -, ⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩⟩ := h
      have ij : i ≠ j := fun e => h1.ne (by rw [e])
      have ik : i ≠ k := fun e => h2.ne (by rw [e])
      have jk : j ≠ k := fun e => h3.ne (by rw [e])
      intro l m lm
      have : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ l m, l ≠ m → (l = i ∧ m = j ∨ l = j ∧ m = i) ∨ (l = i ∧ m = k ∨ l = k ∧ m = i) ∨
          (l = j ∧ m = k ∨ l = k ∧ m = j) := by decide
      rcases this i j k ij ik jk l m lm with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h1.2, sym0 h1.2, h2.2, sym0 h2.2, h3.2, sym0 h3.2]
    · exfalso
      obtain ⟨p, q, r, s, t, u, h1, h2, -, ap, -, ⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩, ⟨l, rfl⟩⟩ := h
      have e1 : i ≠ j := fun e => h1.1.ne (by rw [e])
      have e2 : k ≠ l := fun e => h2.1.ne (by rw [e])
      have e3 : i ≠ k := fun e => ap _ (by simp) _ (by simp) (congrArg b e)
      have e4 : i ≠ l := fun e => ap _ (by simp) _ (by simp) (congrArg b e)
      have e5 : j ≠ k := fun e => ap _ (by simp) _ (by simp) (congrArg b e)
      have e6 : j ≠ l := fun e => ap _ (by simp) _ (by simp) (congrArg b e)
      exact no_four_of_three i j k l e1 e3 e4 e5 e6 e2
    · exfalso
      obtain ⟨z, a', p, b', q, d', r, s, h1, h2, -, -, -, ap1, ap2, -, ⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩, ⟨l, rfl⟩⟩ := h
      have e1 : i ≠ j := fun e => h1.1.ne (by rw [e])
      have e2 : i ≠ k := fun e => h2.1.ne (by rw [e])
      have e3 : i ≠ l := fun e => ap2 _ (by simp) _ (by simp) (congrArg b e)
      have e4 : j ≠ k := fun e => ap1 _ (by simp) _ (by simp) (congrArg b e)
      have e5 : j ≠ l := fun e => ap2 _ (by simp) _ (by simp) (congrArg b e)
      have e6 : k ≠ l := fun e => ap2 _ (by simp) _ (by simp) (congrArg b e)
      exact no_four_of_three i j k l e1 e2 e3 e4 e5 e6
  -- the big part and this base have no colouring, so they are everything
  have all : Sᶜ = Set.range b := by
    refine Set.Subset.antisymm (fun w hw => ?_) (by rintro _ ⟨i, rfl⟩; exact C.memB i)
    have := full_of_uncol hx (A := S ∪ Set.range b) (fun c hc => ?_) w
    · exact this.resolve_left hw
    · have h1 := hc.restrict (C := S) Set.subset_union_left
      obtain ⟨i, hi⟩ := hc.meets b base fun i => Or.inr ⟨i, rfl⟩
      exact hc.not_orth _ (forced i _ h1).1 _ hi (hr.ne_of_orth (C.orth i)) (C.orth i)
  refine ⟨⟨b, a, base, all, C.injA, fun i h => h (C.memA i), fun i => ?_, by rwa [compl_compl]⟩, forced⟩
  ext w
  simp only [nbrs, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · intro o
    by_cases hw : w ∈ S
    · obtain ⟨j, h1, h2⟩ := C.all w hw _ (C.memB i) (sym0 o)
      exact Or.inr (by rw [h1, C.injB h2])
    · exact Or.inl ⟨hw, (hr.ne_of_orth o).symm⟩
  · rintro (⟨h1, h2⟩ | rfl)
    · rw [all] at h1
      obtain ⟨j, rfl⟩ := h1
      exact base i j fun e => h2 (by rw [e])
    · exact sym0 (C.orth i)

omit [Fintype V] in
/-- An injective list for a set of three pairs. -/
theorem three_list {s : Set (V × V)} (h : s.ncard = 3) : ∃ f : Fin 3 → V × V, Function.Injective f ∧ s = Set.range f := by
  obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := Set.ncard_eq_three.1 h
  refine ⟨![p, q, r], ?_, ?_⟩
  · intro i j e
    fin_cases i <;> fin_cases j <;> simp_all
  · ext w; simp [eq_comm]; tauto

/-- **At most three right angles across, at least two rays on both sides**: three right angles with six different ends. -/
theorem cut3_of (hx : RayCritical x) (h20 : ThreeLoose.ZeroNeeds 20) (h23 : ForcedOne.OneNeeds 23) (hn : Fintype.card V ≤ 31)
    (hS : ∀ v, ∃ a ∈ S, a ≠ v) (hS' : ∀ v, ∃ b ∉ S, b ≠ v) (h : (across x S).ncard ≤ 3) :
    (across x S).ncard = 3 ∧ ∃ a b, Cut3 x S a b := by
  have h3 : (across x S).ncard = 3 := by
    obtain ⟨e, he, -⟩ := still_across hx h20 h23 hn (hS (hS' (Classical.choice (by
      obtain ⟨u, -⟩ := hx.ks.uncolourable ∅ (by simp); exact ⟨u⟩))).choose).choose (Classical.choice (by
      obtain ⟨u, -⟩ := hx.ks.uncolourable ∅ (by simp); exact ⟨(u, u)⟩)) (hS _) (hS' _)
    have h1 := at_ray hx h20 h23 hn e.1 (hS _) (hS' _)
    have h2 : 0 < (across x S ∩ {f | f.1 = e.1 ∨ f.2 = e.1}).ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨e, he, Or.inl rfl⟩
    omega
  refine ⟨h3, ?_⟩
  obtain ⟨f, inj, e⟩ := three_list h3
  have mem : ∀ i, f i ∈ across x S := fun i => by rw [e]; exact ⟨i, rfl⟩
  refine ⟨fun i => (f i).1, fun i => (f i).2, ⟨fun i j h4 => ?_, fun i j h4 => ?_, fun i => (mem i).1, fun i => (mem i).2.1,
    fun i => (mem i).2.2, fun p hp q hq o => ?_⟩⟩
  · by_contra ij
    have := four_of_two hx h20 h23 hn (hS _) (hS' _) (mem i) (mem j) (inj.ne ij) (Or.inl rfl) (Or.inl h4.symm)
    omega
  · by_contra ij
    have := four_of_two hx h20 h23 hn (hS _) (hS' _) (mem i) (mem j) (inj.ne ij) (Or.inr rfl) (Or.inr h4.symm)
    omega
  · have : (p, q) ∈ across x S := ⟨hp, hq, o⟩
    rw [e] at this
    obtain ⟨i, hi⟩ := this
    exact ⟨i, by simp [hi], by simp [hi]⟩

/-- **Every cut of at most three right angles isolates a ray or a private base** (054c, item 1).  In particular every cut has at least
three right angles. -/
theorem three_edges (hx : RayCritical x) (h20 : ThreeLoose.ZeroNeeds 20) (h23 : ForcedOne.OneNeeds 23) (hn : Fintype.card V ≤ 31)
    (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) (h : (across x S).ncard ≤ 3) :
    (across x S).ncard = 3 ∧ ∃ T, (T = S ∨ T = Sᶜ) ∧ ((∃ v, T = {v}) ∨ PrivateBase x T) := by
  -- a part of one ray
  have single : ∀ {S : Set V}, (∃ v, S = {v}) → (across x S).ncard ≤ 3 → (across x S).ncard = 3 := by
    rintro _ ⟨v, rfl⟩ h
    refine le_antisymm h ((degree_ge hx v).trans ?_)
    refine Set.ncard_le_ncard_of_injOn (fun w => (v, w)) (fun w hw => ⟨rfl, ?_, hw⟩) (fun p _ q _ e => congrArg Prod.snd e) (Set.toFinite _)
    exact (hx.ks.isRays.ne_of_orth hw).symm
  have one : ∀ {S : Set V}, S.Nonempty → (¬∀ v, ∃ a ∈ S, a ≠ v) → ∃ v, S = {v} := by
    rintro S ⟨w, hw⟩ h
    push Not at h
    obtain ⟨v, hv⟩ := h
    exact ⟨v, Set.eq_singleton_iff_unique_mem.2 ⟨hv w hw ▸ hw, hv⟩⟩
  by_cases h1 : ∀ v, ∃ a ∈ S, a ≠ v
  swap; · exact ⟨single (one hS h1) h, S, Or.inl rfl, Or.inl (one hS h1)⟩
  by_cases h2 : ∀ v, ∃ b ∈ Sᶜ, b ≠ v
  swap
  · refine ⟨?_, Sᶜ, Or.inr rfl, Or.inl (one hS' h2)⟩
    rw [← across_compl_ncard]
    exact single (one hS' h2) (by rwa [across_compl_ncard])
  obtain ⟨h3, a, b, C⟩ := cut3_of hx h20 h23 hn h1 h2 h
  refine ⟨h3, ?_⟩
  have hr := hx.ks.isRays
  by_cases b1 : 19 ≤ S.ncard
  · exact ⟨_, Or.inr rfl, Or.inr (C.core hx h20 h23 hn b1).1⟩
  by_cases b2 : 19 ≤ Sᶜ.ncard
  · have := (C.symm.core hx h20 h23 hn b2).1
    rw [compl_compl] at this
    exact ⟨_, Or.inl rfl, Or.inr this⟩
  exfalso
  obtain ⟨c, hc, c1, c2⟩ := two_zeros (A := S) hr h20 h23 (by omega) (C.memA 0) (C.memA 1)
  obtain ⟨d, hd, d1⟩ := one_zero (A := Sᶜ) hr h23 (by omega) (C.memB 2)
  obtain ⟨i, h4, h5⟩ := C.no_glue hx.ks hc hd
  fin_cases i
  exacts [c1 h4, c2 h4, d1 h5]

/-- A private base occurs only with at least 26 rays. -/
theorem PrivateBase.card {T : Set V} (h : PrivateBase x T) (hx : IsRays x) (h23 : ForcedOne.OneNeeds 23) : T.ncard = 3 ∧ 26 ≤ Fintype.card V := by
  obtain ⟨b, a, h1, rfl, -, h2, -, h3⟩ := h
  have h4 := (h3 0).card hx h23 (h2 0)
  have h5 := Set.ncard_add_ncard_compl (Set.range b)
  have h6 : (Set.range b).ncard = 3 := by rw [← Set.image_univ, Set.ncard_image_of_injective _ (IsBase.inj hx h1), Set.ncard_univ]; simp
  rw [Nat.card_eq_fintype_card] at h5
  exact ⟨h6, by omega⟩

omit [Fintype V] in
/-- **The three rays of a private base are in no other base**: every base with a ray of `T` is `T`. -/
theorem PrivateBase.private {T : Set V} (h : PrivateBase x T) (hx : IsRays x) {B : Fin 3 → V} (hB : IsBase x B) (hT : ∃ i, B i ∈ T) :
    ∀ i, B i ∈ T := by
  obtain ⟨b, a, h1, rfl, h2, h3, h4, -⟩ := h
  -- a ray of the base outside `T` would be the outside neighbour of two rays of `T`, or two outside rays belong to one
  by_contra hn
  have inj := IsBase.inj hx hB
  have nb : ∀ {i w}, Orth x (b i) w → w ∉ Set.range b → w = a i := by
    intro i w o hw
    have : w ∈ nbrs x (b i) := o
    rw [h4] at this
    exact this.resolve_left fun k => hw k.1
  obtain ⟨i, j, k, ij, ik, jk, ⟨⟨p, k1⟩, k2, k3⟩ | ⟨k1, ⟨p, k2⟩, ⟨q, k3⟩⟩⟩ := crossing (S := Set.range b) (T := B) hn (by
    push Not; exact hT)
  · have e1 := nb (i := p) (by rw [k1]; exact hB i j ij) k2
    have e2 := nb (i := p) (by rw [k1]; exact hB i k ik) k3
    exact jk (inj (e1.trans e2.symm))
  · have e1 := nb (i := p) (by rw [k2]; exact hB j i ij.symm) k1
    have e2 := nb (i := q) (by rw [k3]; exact hB k i ik.symm) k1
    exact jk (inj (by rw [← k2, ← k3, h2 (e1.symm.trans e2)]))

end SmallCuts
