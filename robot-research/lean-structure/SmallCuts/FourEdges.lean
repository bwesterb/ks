import SmallCuts.FourTools

/-! # Cuts of four right angles (054c, sections 3 to 5): the three cases -/

open Classical
open scoped InnerProductSpace
open TriangleRules BowTies OneCut

namespace SmallCuts

variable {V : Type} {x : V → E} {S W L M : Set V}

/-! ### The two shapes -/

theorem inj_of_apart {a b c d e f : V} {G : SimpleGraph V} (h1 : T3 G a b c) (h2 : T3 G d e f) (ap : Apart [a, b, c] [d, e, f]) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧ c ≠ d ∧ c ≠ e ∧ c ≠ f := by
  refine ⟨h1.1.ne, h1.2.1.ne, h1.2.2.ne, h2.1.ne, h2.2.1.ne, h2.2.2.ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ap _ (by simp) _ (by simp)

theorem picture_joined (hx : IsRays x) {a₁ a₂ a b₁ b₂ b : V} (h1 : T3 (orthGraph x) a₁ a₂ a) (h2 : T3 (orthGraph x) b₁ b₂ b) (ab : (orthGraph x).Adj a b)
    (ap : Apart [a₁, a₂, a] [b₁, b₂, b]) : Picture x (Set.range ![a₁, a₂, b₁, b₂, a, b]) joinedPair ![a₁, a₂, b₁, b₂, a, b] := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, m1, m2, m3, m4, m5, m6⟩ := inj_of_apart h1 h2 ap
  refine picture_of hx ?_ ?_ 0 0 (not_orth_self hx _) (by decide +kernel)
  · rw [← List.nodup_ofFn]
    simp only [List.ofFn_succ, List.ofFn_zero, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one, Matrix.cons_val_one, List.nodup_nil, not_false_eq_true, and_true]
    grind
  · intro i j hij
    have : ∀ i j, joined joinedPair i j → (i, j) ∈ ([(0, 1), (0, 4), (1, 4), (2, 3), (2, 5), (3, 5), (4, 5)] : List (Fin 6 × Fin 6)) ∨
        (j, i) ∈ ([(0, 1), (0, 4), (1, 4), (2, 3), (2, 5), (3, 5), (4, 5)] : List (Fin 6 × Fin 6)) := by decide +kernel
    have all : ∀ e ∈ ([(0, 1), (0, 4), (1, 4), (2, 3), (2, 5), (3, 5), (4, 5)] : List (Fin 6 × Fin 6)),
        Orth x (![a₁, a₂, b₁, b₂, a, b] e.1) (![a₁, a₂, b₁, b₂, a, b] e.2) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨h1.1.2, h1.2.1.2, h1.2.2.2, h2.1.2, h2.2.1.2, h2.2.2.2, ab.2⟩
    rcases this i j hij with e | e
    exacts [all _ e, sym0 (all _ e)]

theorem picture_fork (hx : IsRays x) {z a' a b' b d' d₁ d₂ : V} (h1 : T3 (orthGraph x) z a' a) (h2 : T3 (orthGraph x) z b' b)
    (h3 : T3 (orthGraph x) d' d₁ d₂) (ad : (orthGraph x).Adj a d₁) (bd : (orthGraph x).Adj b d₂) (ap : Apart [a', a] [b', b])
    (ap' : Apart [z, a', a, b', b] [d', d₁, d₂]) :
    Picture x (Set.range ![a', b', d', b, a, d₁, d₂, z]) fork ![a', b', d', b, a, d₁, d₂, z] := by
  have ap1 : ∀ p ∈ [a', a], ∀ q ∈ [b', b], p ≠ q := ap
  have ap2 : ∀ p ∈ [z, a', a, b', b], ∀ q ∈ [d', d₁, d₂], p ≠ q := ap'
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at ap1 ap2
  have := h1.1.ne; have := h1.2.1.ne; have := h1.2.2.ne; have := h2.1.ne; have := h2.2.1.ne; have := h2.2.2.ne
  have := h3.1.ne; have := h3.2.1.ne; have := h3.2.2.ne
  refine picture_of hx ?_ ?_ 0 0 (not_orth_self hx _) (by decide +kernel)
  · rw [← List.nodup_ofFn]
    simp only [List.ofFn_succ, List.ofFn_zero, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one, Matrix.cons_val_one, List.nodup_nil, not_false_eq_true, and_true]
    grind
  · intro i j hij
    have : ∀ i j, joined fork i j → (i, j) ∈ ([(7, 0), (7, 4), (0, 4), (7, 1), (7, 3), (1, 3), (2, 5), (2, 6), (5, 6), (4, 5), (3, 6)] : List (Fin 8 × Fin 8)) ∨
        (j, i) ∈ ([(7, 0), (7, 4), (0, 4), (7, 1), (7, 3), (1, 3), (2, 5), (2, 6), (5, 6), (4, 5), (3, 6)] : List (Fin 8 × Fin 8)) := by decide +kernel
    have all : ∀ e ∈ ([(7, 0), (7, 4), (0, 4), (7, 1), (7, 3), (1, 3), (2, 5), (2, 6), (5, 6), (4, 5), (3, 6)] : List (Fin 8 × Fin 8)),
        Orth x (![a', b', d', b, a, d₁, d₂, z] e.1) (![a', b', d', b, a, d₁, d₂, z] e.2) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨h1.1.2, h1.2.1.2, h1.2.2.2, h2.1.2, h2.2.1.2, h2.2.2.2, h3.1.2, h3.2.1.2, h3.2.2.2, ad.2, bd.2⟩
    rcases this i j hij with e | e
    exacts [all _ e, sym0 (all _ e)]

theorem Picture.card {n : ℕ} {L : List (Finset (Fin n))} {f : Fin n → V} (h : Picture x S L f) : S.ncard = n := by
  obtain ⟨inj, rfl, -⟩ := h
  rw [← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ]; simp

/-- Four different elements. -/
theorem ncard4 {W : Type} {a b c d : W} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) : ({a, b, c, d} : Set W).ncard = 4 := by
  rw [Set.ncard_insert_of_notMem (by simp [h1, h2, h3]) (Set.toFinite _), Set.ncard_insert_of_notMem (by simp [h4, h5]) (Set.toFinite _), Set.ncard_pair h6]

theorem range4_le {b : Fin 4 → V} : (Set.range b).ncard ≤ 4 := by
  rw [← Set.image_univ]
  exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp)

/-- Four different values of a list of four are all values. -/
theorem four_marks {b : Fin 4 → V} {Z : Set V} (hZ : Z ⊆ Set.range b) {p q r s : V} (hp : p ∈ Z) (hq : q ∈ Z) (hr : r ∈ Z) (hs : s ∈ Z)
    (h1 : p ≠ q) (h2 : p ≠ r) (h3 : p ≠ s) (h4 : q ≠ r) (h5 : q ≠ s) (h6 : r ≠ s) : Set.range b = {p, q, r, s} := by
  have sub : ({p, q, r, s} : Set V) ⊆ Set.range b := by rintro w (rfl | rfl | rfl | rfl) <;> exact hZ (by assumption)
  exact (Set.eq_of_subset_of_ncard_le sub (by rw [ncard4 h1 h2 h3 h4 h5 h6]; exact range4_le) (Set.toFinite _)).symm

/-- At most one ray of a base is at a right angle to a ray outside. -/
theorem one_nb_set (hx : IsRays x) {v a b c : V} (h : T3 (orthGraph x) a b c) (ha : v ≠ a) (hb : v ≠ b) (hc : v ≠ c) :
    ∃ u, ∀ w, w = a ∨ w = b ∨ w = c → Orth x v w → w = u := by
  by_cases k1 : Orth x v a
  · refine ⟨a, ?_⟩
    rintro w (rfl | rfl | rfl) o
    exacts [rfl, (one_nb hx h hc k1 o).elim, (one_nb hx h.rot.rot hb o k1).elim]
  · by_cases k2 : Orth x v b
    · refine ⟨b, ?_⟩
      rintro w (rfl | rfl | rfl) o
      exacts [(k1 o).elim, rfl, (one_nb hx h.rot ha k2 o).elim]
    · refine ⟨c, ?_⟩
      rintro w (rfl | rfl | rfl) o
      exacts [(k1 o).elim, (k2 o).elim, rfl]

section finite
variable [Fintype V]

/-- A base with at most three right angles to other rays is a private base. -/
theorem private_cut (hx : RayCritical x) (h20 : ThreeLoose.ZeroNeeds 20) (h23 : ForcedOne.OneNeeds 23) (hn : Fintype.card V ≤ 31)
    {a b c : V} (h : T3 (orthGraph x) a b c) (cut : (across x {a, b, c}).ncard ≤ 3) : PrivateBase x {a, b, c} := by
  have c3 : ({a, b, c} : Set V).ncard = 3 := Set.ncard_eq_three.2 ⟨a, b, c, h.1.ne, h.2.1.ne, h.2.2.ne, rfl⟩
  have big : 4 ≤ ({a, b, c} : Set V)ᶜ.ncard := by
    by_contra k
    have h1 := Set.ncard_add_ncard_compl ({a, b, c} : Set V)
    rw [c3, Nat.card_eq_fintype_card] at h1
    obtain ⟨c, hc⟩ : ∃ c, IsColouring x Set.univ c := by
      by_contra k'
      have : AllOne x Set.univ a := fun c hc => (k' ⟨c, hc⟩).elim
      have := this.card hx.ks.isRays h23 trivial
      rw [Set.ncard_univ, Nat.card_eq_fintype_card] at this
      omega
    exact (isKS_iff.1 hx.ks).2 ⟨c, hc⟩
  obtain ⟨-, T, hT, k⟩ := three_edges hx h20 h23 hn (S := {a, b, c}) ⟨a, by simp⟩ (Set.nonempty_of_ncard_ne_zero (by omega)) cut
  rcases hT with rfl | rfl
  · rcases k with ⟨v, e⟩ | k
    · rw [e, Set.ncard_singleton] at c3; omega
    · exact k
  · rcases k with ⟨v, e⟩ | k
    · rw [e, Set.ncard_singleton] at big; omega
    · have := (k.card hx.ks.isRays h23).1; omega

theorem ncard3_le {W : Type} (a b c : W) : ({a, b, c} : Set W).ncard ≤ 3 :=
  (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans (by simp)))

/-! ### A small piece on which every colouring of the rest forbids the marks -/

/-- The triangle `p`, `q`, `r`, or one of the two shapes with the marks in `Z`. -/
def Exact3 (x : V → E) (M Z : Set V) : Prop :=
  (∃ p q r, T3 (orthGraph x) p q r ∧ M = {p, q, r} ∧ p ∈ Z ∧ q ∈ Z ∧ r ∈ Z) ∨
    (∃ f, Picture x M joinedPair f ∧ ∀ i ∈ ({0, 1, 2, 3} : Finset (Fin 6)), f i ∈ Z) ∨
    ∃ f, Picture x M fork f ∧ ∀ i ∈ ({0, 1, 2, 7} : Finset (Fin 8)), f i ∈ Z

theorem piece_full (hx : RayCritical x) {P : Set V} (dis : ∀ w ∈ M, w ∉ W) (hP : P ⊆ M) (h : ∀ c, ¬IsColouring x (W ∪ P) c) : M = P :=
  Set.Subset.antisymm (fun w hw => (full_of_uncol hx h w).resolve_left (dis w hw)) hP

/-- **Criticality**: if every colouring of `W` blocks all of `Z` and `Z` cannot be 0 in `M`, then `M` is one of the three shapes. -/
theorem exact_of (hx : RayCritical x) (hM : M.ncard ≤ 8) (dis : ∀ w ∈ M, w ∉ W) {Z : Set V}
    (block : ∀ c, IsColouring x W c → ∀ z ∈ Z, z ∈ M → ∃ u ∈ c, Orth x z u) (no : ¬∃ d, IsColouring x M d ∧ ∀ z ∈ Z, z ∉ d) : Exact3 x M Z := by
  have hr := hx.ks.isRays
  have zero : ∀ {P : Set V}, P ⊆ M → ∀ c, IsColouring x (W ∪ P) c → ∀ z ∈ Z, z ∈ M → z ∉ c := by
    intro P hP c hc z hz zM k
    obtain ⟨u, hu, o⟩ := block _ (hc.restrict (C := W) Set.subset_union_left) z hz zM
    exact hc.not_orth z k u hu.1 (hr.ne_of_orth o) o
  rcases leave_out_col hr hM Z with h | h | h | h
  · exact (no h).elim
  · obtain ⟨p, q, r, h1, ⟨pM, qM, rM⟩, pZ, qZ, rZ⟩ := h
    have sub : ({p, q, r} : Set V) ⊆ M := by rintro w (rfl | rfl | rfl) <;> assumption
    refine Or.inl ⟨p, q, r, h1, piece_full hx dis sub fun c hc => ?_, pZ, qZ, rZ⟩
    have z := zero sub c hc
    rcases meets3 hc h1 (Or.inr (by simp)) (Or.inr (by simp)) (Or.inr (by simp)) with k | k | k
    exacts [z _ pZ pM k, z _ qZ qM k, z _ rZ rM k]
  · obtain ⟨a₁, a₂, a, b₁, b₂, b, h1, h2, ab, ap, ⟨D1, D2, D3, D4, D5, D6⟩, m1, m2, m3, m4⟩ := h
    have hp := picture_joined hr h1 h2 ab ap
    have sub : Set.range ![a₁, a₂, b₁, b₂, a, b] ⊆ M := by
      rintro _ ⟨i, rfl⟩; fin_cases i
      exacts [D1, D2, D4, D5, D3, D6]
    have e := piece_full hx dis sub fun c hc => by
      have z := zero sub c hc
      have mem : ∀ i, ![a₁, a₂, b₁, b₂, a, b] i ∈ W ∪ Set.range ![a₁, a₂, b₁, b₂, a, b] := fun i => Or.inr ⟨i, rfl⟩
      have k1 := ((meets3 hc h1 (mem 0) (mem 1) (mem 4)).resolve_left (z _ m1 D1)).resolve_left (z _ m2 D2)
      have k2 := ((meets3 hc h2 (mem 2) (mem 3) (mem 5)).resolve_left (z _ m3 D4)).resolve_left (z _ m4 D5)
      exact hc.not_orth a k1 b k2 ab.ne ab.2
    refine Or.inr (Or.inl ⟨_, e ▸ hp, ?_⟩)
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    exacts [m1, m2, m3, m4]
  · obtain ⟨z, a', a, b', b, d', d₁, d₂, h1, h2, h3, ad, bd, ap, ap', ⟨D1, D2, D3, D4, D5, D6, D7, D8⟩, m1, m2, m3, m4⟩ := h
    have hp := picture_fork hr h1 h2 h3 ad bd ap ap'
    have sub : Set.range ![a', b', d', b, a, d₁, d₂, z] ⊆ M := by
      rintro _ ⟨i, rfl⟩; fin_cases i
      exacts [D2, D4, D6, D5, D3, D7, D8, D1]
    have e := piece_full hx dis sub fun c hc => by
      have zz := zero sub c hc
      have mem : ∀ i, ![a', b', d', b, a, d₁, d₂, z] i ∈ W ∪ Set.range ![a', b', d', b, a, d₁, d₂, z] := fun i => Or.inr ⟨i, rfl⟩
      have k1 := ((meets3 hc h1 (mem 7) (mem 0) (mem 4)).resolve_left (zz _ m1 D1)).resolve_left (zz _ m2 D2)
      have k2 := ((meets3 hc h2 (mem 7) (mem 1) (mem 3)).resolve_left (zz _ m1 D1)).resolve_left (zz _ m3 D4)
      rcases (meets3 hc h3 (mem 2) (mem 5) (mem 6)).resolve_left (zz _ m4 D6) with k3 | k3
      exacts [hc.not_orth a k1 _ k3 ad.ne ad.2, hc.not_orth b k2 _ k3 bd.ne bd.2]
    refine Or.inr (Or.inr ⟨_, e ▸ hp, ?_⟩)
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    exacts [m2, m3, m4, m1]

/-! ### No crossing base -/

/-- Four right angles across, `a i`-`b i`, and no base that meets both parts. -/
structure Cut4 (x : V → E) (S : Set V) (a b : Fin 4 → V) : Prop where
  inj : ∀ i j, a i = a j → b i = b j → i = j
  memA : ∀ i, a i ∈ S
  memB : ∀ i, b i ∉ S
  orth : ∀ i, Orth x (a i) (b i)
  all : ∀ p ∈ S, ∀ q ∉ S, Orth x p q → ∃ i, p = a i ∧ q = b i
  bases : ∀ T, IsBase x T → (∀ i, T i ∈ S) ∨ ∀ i, T i ∉ S

variable {a b : Fin 4 → V}

omit [Fintype V] in
theorem Cut4.symm (C : Cut4 x S a b) : Cut4 x Sᶜ b a :=
  ⟨fun i j h1 h2 => C.inj i j h2 h1, C.memB, fun i h => h (C.memA i), fun i => sym0 (C.orth i), fun p hp q hq o => by
    obtain ⟨i, h1, h2⟩ := C.all q (not_not.1 hq) p hp (sym0 o)
    exact ⟨i, h2, h1⟩, fun T hT => (C.bases T hT).symm.imp id fun h i k => k (h i)⟩

omit [Fintype V] in
theorem Cut4.no_glue (C : Cut4 x S a b) (hx : IsKS x) {c d : Set V} (hc : IsColouring x S c) (hd : IsColouring x Sᶜ d) :
    ∃ i, a i ∈ c ∧ b i ∈ d := by
  by_contra h
  push Not at h
  refine glue hx hc hd (fun w h1 h2 => absurd h1 h2) (fun p hp q hq _ _ o => ?_) C.bases
  obtain ⟨i, rfl, rfl⟩ := C.all p (hc.subset hp) q (hd.subset hq) o
  exact h i hp hq

/-- One of the two parts has at least 19 rays. -/
theorem Cut4.big (C : Cut4 x S a b) (hx : RayCritical x) (h20 : ThreeLoose.ZeroNeeds 20) (h23 : ForcedOne.OneNeeds 23) :
    19 ≤ S.ncard ∨ 19 ≤ Sᶜ.ncard := by
  by_contra h
  push Not at h
  obtain ⟨c, hc, c1, c2⟩ := two_zeros (A := S) hx.ks.isRays h20 h23 (by omega) (C.memA 0) (C.memA 1)
  obtain ⟨d, hd, d1, d2⟩ := two_zeros (A := Sᶜ) hx.ks.isRays h20 h23 (by omega) (C.memB 2) (C.memB 3)
  obtain ⟨i, h4, h5⟩ := C.no_glue hx.ks hc hd
  fin_cases i
  exacts [c1 h4, c2 h4, d1 h5, d2 h5]

/-- **Four right angles across and no crossing base**: the small part is one of the two shapes and contains a private base. -/
theorem Cut4.core (C : Cut4 x S a b) (hx : RayCritical x) (h20 : ThreeLoose.ZeroNeeds 20) (h23 : ForcedOne.OneNeeds 23)
    (hn : Fintype.card V ≤ 31) (big : 19 ≤ S.ncard) (M4 : 4 ≤ Sᶜ.ncard) :
    (IsJoinedPair x Sᶜ ∨ IsFork x Sᶜ) ∧ ∃ B ⊆ Sᶜ, PrivateBase x B := by
  have hr := hx.ks.isRays
  have hG := noSquare_orthGraph hr
  have hcard : S.ncard + Sᶜ.ncard = Fintype.card V := by rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
  -- one end in the large part is forced
  obtain ⟨i, d, hd, h0⟩ := three_of_four (B := Sᶜ) hr h20 h23 (by omega) (b := b) C.memB
  have forced : AllOne x S (a i) := fun c hc => by
    obtain ⟨j, h1, h2⟩ := C.no_glue hx.ks hc hd
    by_cases ji : j = i
    · exact ji ▸ h1
    · exact (h0 j ji h2).elim
  have h23' := forced.card hr h23 (C.memA i)
  have small : Sᶜ.ncard ≤ 8 := by omega
  -- the blocked marks
  let Z : Set V → Set V := fun c => {w | ∃ i, b i = w ∧ a i ∈ c}
  have ZR : ∀ c, Z c ⊆ Set.range b := by rintro c _ ⟨i, rfl, -⟩; exact ⟨i, rfl⟩
  have noZ : ∀ c, IsColouring x S c → ¬∃ d, IsColouring x Sᶜ d ∧ ∀ z ∈ Z c, z ∉ d := by
    rintro c hc ⟨d, hd, h⟩
    obtain ⟨j, h1, h2⟩ := C.no_glue hx.ks hc hd
    exact h _ ⟨j, rfl, h1⟩ h2
  have dis : ∀ w ∈ Sᶜ, w ∉ S := fun _ h => h
  have cases : ∀ c, IsColouring x S c → TriOb (orthGraph x) Sᶜ (Z c) ∨ Set.range b ⊆ Z c := by
    intro c hc
    rcases leave_out_col hr small (Z c) with h | h | h | h
    · exact (noZ c hc h).elim
    · exact Or.inl h
    · obtain ⟨a₁, a₂, a, b₁, b₂, b, h1, h2, ab, ap, -, m1, m2, m3, m4⟩ := h
      obtain ⟨n1, -, -, n4, -, -, n7, n8, -, k1, k2, -⟩ := inj_of_apart h1 h2 ap
      right
      rw [four_marks (ZR c) m1 m2 m3 m4 n1 n7 n8 k1 k2 n4]
      rintro w (rfl | rfl | rfl | rfl) <;> assumption
    · obtain ⟨z, a', a, b', b, d', d₁, d₂, h1, h2, h3, ad, bd, ap, ap', -, m1, m2, m3, m4⟩ := h
      right
      rw [four_marks (ZR c) m1 m2 m3 m4 h1.1.ne h2.1.ne (ap' _ (by simp) _ (by simp)) (ap _ (by simp) _ (by simp)) (ap' _ (by simp) _ (by simp))
        (ap' _ (by simp) _ (by simp))]
      rintro w (rfl | rfl | rfl | rfl) <;> assumption
  have blocked : ∀ c z, z ∈ Z c → ∃ u ∈ c, Orth x z u := by
    rintro c _ ⟨i, rfl, h⟩; exact ⟨_, h, sym0 (C.orth i)⟩
  by_cases tri : TriOb (orthGraph x) Sᶜ (Set.range b)
  · -- three marks form a base: this base is everything
    exfalso
    obtain ⟨p, q, r, h1, ⟨pM, qM, rM⟩, pZ, qZ, rZ⟩ := tri
    have sub : ({p, q, r} : Set V) ⊆ Sᶜ := by rintro w (rfl | rfl | rfl) <;> assumption
    have allT : ∀ c, IsColouring x S c → p ∈ Z c ∧ q ∈ Z c ∧ r ∈ Z c := by
      intro c hc
      rcases cases c hc with ⟨p', q', r', h2, -, p'Z, q'Z, r'Z⟩ | h
      · have t1 : Tri (orthGraph x) {p, q, r} := SimpleGraph.is3Clique_iff.2 ⟨p, q, r, h1.1, h1.2.1, h1.2.2, rfl⟩
        have t2 : Tri (orthGraph x) {p', q', r'} := SimpleGraph.is3Clique_iff.2 ⟨p', q', r', h2.1, h2.2.1, h2.2.2, rfl⟩
        have e : ({p, q, r} : Finset V) = {p', q', r'} := by
          have u4 : (({p, q, r} : Finset V) ∪ {p', q', r'}).card ≤ 4 := by
            have : ({p, q, r} : Finset V) ∪ {p', q', r'} ⊆ Finset.univ.image b := by
              intro w hw
              have : w ∈ Set.range b := by
                simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with (rfl | rfl | rfl) | (rfl | rfl | rfl)
                exacts [pZ, qZ, rZ, ZR c p'Z, ZR c q'Z, ZR c r'Z]
              obtain ⟨i, rfl⟩ := this
              exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
            exact (Finset.card_le_card this).trans (Finset.card_image_le.trans (by simp))
          have := Finset.card_union_add_card_inter ({p, q, r} : Finset V) {p', q', r'}
          rw [t1.2, t2.2] at this
          obtain ⟨u, hu, w, hw, uw⟩ := Finset.one_lt_card.1 (show 1 < (({p, q, r} : Finset V) ∩ {p', q', r'}).card by omega)
          rw [Finset.mem_inter] at hu hw
          exact hG.eq t1 t2 uw hu.1 hw.1 hu.2 hw.2
        have : ∀ w ∈ ({p, q, r} : Finset V), w ∈ Z c := by
          intro w hw
          rw [e] at hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        exact ⟨this _ (by simp), this _ (by simp), this _ (by simp)⟩
      · exact ⟨h pZ, h qZ, h rZ⟩
    have e := piece_full hx dis sub fun c hc => by
      have h := allT _ (hc.restrict (C := S) Set.subset_union_left)
      have z : ∀ w ∈ Z (c ∩ S), w ∉ c := fun w hw k => by
        obtain ⟨u, hu, o⟩ := blocked _ _ hw
        exact hc.not_orth w k u hu.1 (hr.ne_of_orth o) o
      rcases meets3 hc h1 (Or.inr (by simp)) (Or.inr (by simp)) (Or.inr (by simp)) with k | k | k
      exacts [z _ h.1 k, z _ h.2.1 k, z _ h.2.2 k]
    have := ncard3_le p q r
    rw [e] at M4
    omega
  -- all four marks are blocked in every colouring
  have allB : ∀ c, IsColouring x S c → Set.range b ⊆ Z c := fun c hc => (cases c hc).resolve_left fun ⟨p, q, r, h1, h2, h3, h4, h5⟩ =>
    tri ⟨p, q, r, h1, h2, ZR c h3, ZR c h4, ZR c h5⟩
  obtain ⟨c0, hc0⟩ := col hx (A := S) (C.memB 0)
  have ex := exact_of hx small dis (Z := Set.range b) (fun c hc z hz _ => blocked c z (allB c hc hz)) fun ⟨d, hd, h⟩ =>
    noZ c0 hc0 ⟨d, hd, fun z hz => h z (ZR c0 hz)⟩
  -- the ends in the small part are different
  have injb : (Set.range b).ncard = 4 → ∀ i j, b i = b j → i = j := fun h => by
    have : Function.Injective b := by
      rw [← Set.injOn_univ, ← Set.ncard_image_iff, Set.image_univ, h]; simp
    exact fun i j e => this e
  have uniq : (Set.range b).ncard = 4 → ∀ v ∈ Set.range b, ∃ u, ∀ w ∈ S, Orth x v w → w = u := by
    rintro h _ ⟨i, rfl⟩
    refine ⟨a i, fun w hw o => ?_⟩
    obtain ⟨j, rfl, e⟩ := C.all w hw _ (C.memB i) (sym0 o)
    rw [injb h _ _ e]
  have bd : ∀ v ∈ Sᶜ, (∃ w ∉ Sᶜ, Orth x v w) ↔ v ∈ Set.range b := by
    intro v hv
    constructor
    · rintro ⟨w, hw, o⟩
      obtain ⟨j, -, e⟩ := C.all w (not_not.1 hw) v hv (sym0 o)
      exact ⟨j, e.symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨a i, fun h => h (C.memA i), sym0 (C.orth i)⟩
  -- private bases from the picture
  have priv : ∀ {n : ℕ} {L : List (Finset (Fin n))} {f : Fin n → V}, Picture x Sᶜ L f → ∀ i j k, joined L i j → joined L i k → joined L j k →
      (∀ l, l = i ∨ l = j ∨ l = k → ∃ u, ∀ w, Orth x (f l) w → w = f i ∨ w = f j ∨ w = f k ∨ w = u) → PrivateBase x {f i, f j, f k} := by
    intro n L f hf i j k ij ik jk h
    obtain ⟨u1, h1⟩ := h i (Or.inl rfl)
    obtain ⟨u2, h2⟩ := h j (Or.inr (Or.inl rfl))
    obtain ⟨u3, h3⟩ := h k (Or.inr (Or.inr rfl))
    have ad : ∀ {i j}, joined L i j → (orthGraph x).Adj (f i) (f j) := fun h => (adj_iff hr).2 ((hf.2.2 _ _).2 h)
    exact private_of hx h20 h23 hn ⟨ad ij, ad ik, ad jk⟩ (a' := u1) (b' := u2) (c' := u3)
      (fun w o => (h1 w o).resolve_left fun e => not_orth_self hr _ (e ▸ o))
      (fun w o => by rcases h2 w o with e | e | e; exacts [Or.inl e, (not_orth_self hr _ (e ▸ o)).elim, Or.inr e])
      (fun w o => by rcases h3 w o with e | e | e | e; exacts [Or.inl e, Or.inr (Or.inl e), (not_orth_self hr _ (e ▸ o)).elim, Or.inr (Or.inr e)])
  rcases ex with ⟨p, q, r, -, e, -⟩ | ⟨f, hf, hm⟩ | ⟨f, hf, hm⟩
  · have := ncard3_le p q r
    rw [← e] at this; omega
  · have rb := four_marks subset_rfl (hm 0 (by decide)) (hm 1 (by decide)) (hm 2 (by decide)) (hm 3 (by decide)) (hf.1.ne (by decide)) (hf.1.ne (by decide))
      (hf.1.ne (by decide)) (hf.1.ne (by decide)) (hf.1.ne (by decide)) (hf.1.ne (by decide))
    have r4 : (Set.range b).ncard = 4 := by
      rw [rb]; exact ncard4 (hf.1.ne (by decide)) (hf.1.ne (by decide)) (hf.1.ne (by decide)) (hf.1.ne (by decide)) (hf.1.ne (by decide)) (hf.1.ne (by decide))
    have fM : ∀ i, f i ∈ Sᶜ := fun i => by rw [hf.2.1]; exact ⟨i, rfl⟩
    have mk : ∀ i, f i ∈ Set.range b ↔ i ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := fun i => by
      rw [rb]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hf.1.eq_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨Or.inl ⟨f, hf, fun i => (bd _ (fM i)).trans (mk i)⟩, {f 0, f 1, f 4}, by rintro w (rfl | rfl | rfl) <;> exact fM _,
      priv hf 0 1 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) fun l hl => ?_⟩
    by_cases l4 : l = 4
    · subst l4
      refine ⟨f 5, fun w o => ?_⟩
      by_cases hw : w ∈ S
      · exact absurd ((mk 4).1 ((bd _ (fM 4)).1 ⟨w, fun h => h hw, o⟩)) (by decide)
      · have hw : w ∈ Sᶜ := hw
        rw [hf.2.1] at hw
        obtain ⟨m, rfl⟩ := hw
        have : ∀ m, joined joinedPair 4 m → m = 0 ∨ m = 1 ∨ m = 4 ∨ m = 5 := by decide +kernel
        rcases this m ((hf.2.2 _ _).1 o) with rfl | rfl | rfl | rfl <;> simp
    · obtain ⟨u, hu⟩ := uniq r4 (f l) ((mk l).2 (by rcases hl with rfl | rfl | rfl; exacts [by decide, by decide, (l4 rfl).elim]))
      refine ⟨u, fun w o => ?_⟩
      by_cases hw : w ∈ S
      · exact Or.inr (Or.inr (Or.inr (hu w hw o)))
      · have hw : w ∈ Sᶜ := hw
        rw [hf.2.1] at hw
        obtain ⟨m, rfl⟩ := hw
        have : ∀ l m, l = 0 ∨ l = 1 → joined joinedPair l m → m = 0 ∨ m = 1 ∨ m = 4 := by decide +kernel
        rcases this l m (by tauto) ((hf.2.2 _ _).1 o) with rfl | rfl | rfl <;> simp
  · have rb := four_marks subset_rfl (hm 0 (by decide)) (hm 1 (by decide)) (hm 2 (by decide)) (hm 7 (by decide)) (hf.1.ne (by decide)) (hf.1.ne (by decide))
      (hf.1.ne (by decide)) (hf.1.ne (by decide)) (hf.1.ne (by decide)) (hf.1.ne (by decide))
    have r4 : (Set.range b).ncard = 4 := by
      rw [rb]; exact ncard4 (hf.1.ne (by decide)) (hf.1.ne (by decide)) (hf.1.ne (by decide)) (hf.1.ne (by decide)) (hf.1.ne (by decide)) (hf.1.ne (by decide))
    have fM : ∀ i, f i ∈ Sᶜ := fun i => by rw [hf.2.1]; exact ⟨i, rfl⟩
    have mk : ∀ i, f i ∈ Set.range b ↔ i ∈ ({0, 1, 2, 7} : Finset (Fin 8)) := fun i => by
      rw [rb]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hf.1.eq_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨Or.inr ⟨f, hf, fun i => (bd _ (fM i)).trans (mk i)⟩, {f 2, f 5, f 6}, by rintro w (rfl | rfl | rfl) <;> exact fM _,
      priv hf 2 5 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) fun l hl => ?_⟩
    by_cases l2 : l = 2
    · subst l2
      obtain ⟨u, hu⟩ := uniq r4 (f 2) ((mk 2).2 (by decide))
      refine ⟨u, fun w o => ?_⟩
      by_cases hw : w ∈ S
      · exact Or.inr (Or.inr (Or.inr (hu w hw o)))
      · have hw : w ∈ Sᶜ := hw
        rw [hf.2.1] at hw
        obtain ⟨m, rfl⟩ := hw
        have : ∀ m, joined fork 2 m → m = 2 ∨ m = 5 ∨ m = 6 := by decide +kernel
        rcases this m ((hf.2.2 _ _).1 o) with rfl | rfl | rfl <;> simp
    · have : ∀ l : Fin 8, l = 5 ∨ l = 6 → ∃ u, ∀ m, joined fork l m → m = 2 ∨ m = 5 ∨ m = 6 ∨ m = u := by decide +kernel
      obtain ⟨u, hu⟩ := this l (by tauto)
      refine ⟨f u, fun w o => ?_⟩
      by_cases hw : w ∈ S
      · exact absurd ((mk l).1 ((bd _ (fM l)).1 ⟨w, fun h => h hw, o⟩)) (by
          have : ∀ l : Fin 8, l = 5 ∨ l = 6 → l ∉ ({0, 1, 2, 7} : Finset (Fin 8)) := by decide
          exact this l (by tauto))
      · have hw : w ∈ Sᶜ := hw
        rw [hf.2.1] at hw
        obtain ⟨m, rfl⟩ := hw
        rcases hu m ((hf.2.2 _ _).1 o) with rfl | rfl | rfl | rfl <;> simp

/-! ### One crossing base -/

/-- Two pieces `W`, `L` with exactly the ray `v` in common, two right angles `a i`-`b i` between them besides, every base in one of them. -/
structure Cut1 (x : V → E) (v : V) (W L : Set V) (a b : Fin 2 → V) : Prop where
  cover : ∀ w, w ∈ W ∨ w ∈ L
  meet : ∀ w, w ∈ W ∧ w ∈ L ↔ w = v
  aW : ∀ i, a i ∈ W
  bL : ∀ i, b i ∈ L
  av : ∀ i, a i ≠ v
  bv : ∀ i, b i ≠ v
  orth : ∀ i, Orth x (a i) (b i)
  cross : ∀ p ∈ W, ∀ q ∈ L, p ≠ v → q ≠ v → Orth x p q → ∃ i, p = a i ∧ q = b i
  bases : ∀ T, IsBase x T → (∀ i, T i ∈ W) ∨ ∀ i, T i ∈ L

/-- In the piece `W` the ray `v` has only two neighbours, and they are at a right angle. -/
def Copy (x : V → E) (v : V) (W : Set V) : Prop := ∃ y ∈ W, ∃ z ∈ W, Orth x v y ∧ Orth x v z ∧ Orth x y z ∧ ∀ w ∈ W, Orth x v w → w = y ∨ w = z

variable {v : V} {a b : Fin 2 → V}

omit [Fintype V] in
theorem Cut1.symm (C : Cut1 x v W L a b) : Cut1 x v L W b a :=
  ⟨fun w => (C.cover w).symm, fun w => and_comm.trans (C.meet w), C.bL, C.aW, C.bv, C.av, fun i => sym0 (C.orth i), fun p hp q hq h1 h2 o => by
    obtain ⟨i, h3, h4⟩ := C.cross q hq p hp h2 h1 (sym0 o)
    exact ⟨i, h4, h3⟩, fun T hT => (C.bases T hT).symm⟩

omit [Fintype V] in
theorem Cut1.no_glue (C : Cut1 x v W L a b) (hx : IsKS x) {c d : Set V} (hc : IsColouring x W c) (hd : IsColouring x L d) (h : v ∈ c ↔ v ∈ d) :
    ∃ i, a i ∈ c ∧ b i ∈ d := by
  by_contra h'
  push Not at h'
  refine glue hx hc hd (fun w h1 h2 => ?_) (fun p hp q hq h1 h2 o => ?_) C.bases
  · rw [(C.meet w).1 ⟨h1, h2⟩]; exact h
  · obtain ⟨i, rfl, rfl⟩ := C.cross p (hc.subset hp) q (hd.subset hq) (fun e => h1 (e ▸ ((C.meet v).2 rfl).2)) (fun e => h2 (e ▸ ((C.meet v).2 rfl).1)) o
    exact h' i hp hq

theorem Cut1.card (C : Cut1 x v W L a b) : W.ncard + L.ncard = Fintype.card V + 1 := by
  have h1 : W ∪ L = Set.univ := Set.eq_univ_of_forall C.cover
  have h2 : W ∩ L = {v} := Set.ext fun w => C.meet w
  rw [← Set.ncard_union_add_ncard_inter W L, h1, h2, Set.ncard_univ, Set.ncard_singleton, Nat.card_eq_fintype_card]

theorem Cut1.big (C : Cut1 x v W L a b) (hx : RayCritical x) (h20 : ThreeLoose.ZeroNeeds 20) (h23 : ForcedOne.OneNeeds 23) :
    19 ≤ W.ncard ∨ 19 ≤ L.ncard := by
  by_contra h
  push Not at h
  have hv := (C.meet v).2 rfl
  obtain ⟨c, hc, c1, c2⟩ := two_zeros (A := W) hx.ks.isRays h20 h23 (by omega) hv.1 (C.aW 0)
  obtain ⟨d, hd, d1, d2⟩ := two_zeros (A := L) hx.ks.isRays h20 h23 (by omega) hv.2 (C.bL 1)
  obtain ⟨i, h4, h5⟩ := C.no_glue hx.ks hc hd (iff_of_false c1 d1)
  fin_cases i
  exacts [c2 h4, d2 h5]

/-- **One crossing base, the common part of the argument**: the large piece forces `v` and both ends to 1, and the small piece without `v` is
one of the three shapes. -/
theorem Cut1.core (C : Cut1 x v W L a b) (hx : RayCritical x) (h20 : ThreeLoose.ZeroNeeds 20) (h23 : ForcedOne.OneNeeds 23)
    (hn : Fintype.card V ≤ 31) (big : 19 ≤ W.ncard) (L4 : 4 ≤ L.ncard) :
    (∀ i, AllOne x W (a i)) ∧ Exact3 x (L \ {v}) ({w | Orth x v w} ∪ Set.range b) := by
  have hr := hx.ks.isRays
  have hcard := C.card
  obtain ⟨vW, vL⟩ := (C.meet v).2 rfl
  obtain ⟨q0, hq0⟩ : ∃ q, q ∉ W := by
    by_contra h
    push Not at h
    have : W.ncard = Fintype.card V := by
      rw [Set.eq_univ_of_forall (s := W) (fun w => h w), Set.ncard_univ, Nat.card_eq_fintype_card]
    omega
  obtain ⟨c0, hc0⟩ := col hx hq0
  have oth : ∀ i j k : Fin 2, j ≠ i → k ≠ i → j = k := by decide
  have ex2 : ∀ i : Fin 2, ∃ j, j ≠ i := by decide
  have h01 : AllOne x W v ∨ AllZero x W v := by
    by_contra h
    unfold AllOne AllZero at h
    push Not at h
    obtain ⟨⟨c1, hc1, v1⟩, c2, hc2, v2⟩ := h
    obtain ⟨d, hd, d1, d2⟩ := two_zeros (A := L) hr h20 h23 (by omega) (C.bL 0) (C.bL 1)
    have d' : ∀ i, b i ∉ d := by intro i; fin_cases i <;> assumption
    by_cases vd : v ∈ d
    · obtain ⟨i, -, h⟩ := C.no_glue hx.ks hc2 hd (iff_of_true v2 vd)
      exact d' i h
    · obtain ⟨i, -, h⟩ := C.no_glue hx.ks hc1 hd (iff_of_false v1 vd)
      exact d' i h
  rcases h01 with v1 | v0
  · have h23' := v1.card hr h23 vW
    have a1 : ∀ i, AllOne x W (a i) := by
      intro i c hc
      by_contra h
      obtain ⟨j, ji⟩ := ex2 i
      obtain ⟨d, hd, d1, d2⟩ := one_then_zero (A := L) hr (by omega) vL (C.bL j) (C.bv j).symm
      obtain ⟨k, h1, h2⟩ := C.no_glue hx.ks hc hd (iff_of_true (v1 c hc) d1)
      by_cases ki : k = i
      · exact h (ki ▸ h1)
      · exact d2 (oth i j k ji ki ▸ h2)
    refine ⟨a1, exact_of hx (W := W) ?_ (fun w hw hw' => hw.2 ((C.meet w).1 ⟨hw', hw.1⟩)) ?_ ?_⟩
    · have := Set.ncard_sdiff_singleton_add_one vL (Set.toFinite L)
      omega
    · rintro c hc z (hz | ⟨i, rfl⟩) -
      exacts [⟨v, v1 c hc, sym0 hz⟩, ⟨a i, a1 i c hc, sym0 (C.orth i)⟩]
    · rintro ⟨d, hd, h0⟩
      have hd' : IsColouring x L (insert v d) := by
        refine isColouring_of ?_ ?_ fun a ha b hb e he ab ae be => ?_
        · rintro w (rfl | hw)
          exacts [vL, (hd.subset hw).1]
        · rintro u (rfl | hu) w (rfl | hw) o
          exacts [not_orth_self hr _ o, h0 w (Or.inl o) hw, h0 u (Or.inl (sym0 o)) hu, hd.not_orth u hu w hw (hr.ne_of_orth o) o]
        · by_cases k1 : a = v
          · exact Or.inl (Or.inl k1)
          by_cases k2 : b = v
          · exact Or.inr (Or.inl (Or.inl k2))
          by_cases k3 : e = v
          · exact Or.inr (Or.inr (Or.inl k3))
          rcases meets3 hd ⟨(adj_iff hr).2 ab, (adj_iff hr).2 ae, (adj_iff hr).2 be⟩ ⟨ha, k1⟩ ⟨hb, k2⟩ ⟨he, k3⟩ with k | k | k
          exacts [Or.inl (Or.inr k), Or.inr (Or.inl (Or.inr k)), Or.inr (Or.inr (Or.inr k))]
      obtain ⟨i, -, h⟩ := C.no_glue hx.ks hc0 hd' (iff_of_true (v1 _ hc0) (Or.inl rfl))
      rcases h with h | h
      exacts [C.bv i h, h0 _ (Or.inr ⟨i, rfl⟩) h]
  · -- `v` is not forced to 0
    exfalso
    have a1 : ∀ i, AllOne x W (a i) := by
      intro i c hc
      by_contra h
      obtain ⟨j, ji⟩ := ex2 i
      obtain ⟨d, hd, d1, d2⟩ := two_zeros (A := L) hr h20 h23 (by omega) vL (C.bL j)
      obtain ⟨k, h1, h2⟩ := C.no_glue hx.ks hc hd (iff_of_false (v0 c hc) d1)
      by_cases ki : k = i
      · exact h (ki ▸ h1)
      · exact d2 (oth i j k ji ki ▸ h2)
    have h23' := (a1 0).card hr h23 (C.aW 0)
    have no : ∀ d, IsColouring x L d → v ∈ d ∨ b 0 ∈ d ∨ b 1 ∈ d := by
      intro d hd
      by_contra h
      push Not at h
      obtain ⟨i, -, h2⟩ := C.no_glue hx.ks hc0 hd (iff_of_false (v0 _ hc0) h.1)
      fin_cases i
      exacts [h.2.1 h2, h.2.2 h2]
    have b01 : b 0 ≠ b 1 := fun e => by
      obtain ⟨d, hd, d1, d2⟩ := two_zeros (A := L) hr h20 h23 (by omega) vL (C.bL 0)
      rcases no d hd with k | k | k
      exacts [d1 k, d2 k, d2 (e ▸ k)]
    have inj : Function.Injective ![v, b 0, b 1] := by
      intro i j e
      have := C.bv 0; have := C.bv 1
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    have base := triple_base (B := L) hr (by omega) (m := ![v, b 0, b 1]) inj (mem3 vL (C.bL 0) (C.bL 1)) fun d hd => by
      rcases no d hd with k | k | k
      exacts [⟨0, k⟩, ⟨1, k⟩, ⟨2, k⟩]
    have full := full_of_uncol hx (A := W ∪ {v, b 0, b 1}) fun c hc => by
      have hc' := hc.restrict (C := W) Set.subset_union_left
      obtain ⟨i, hi⟩ := hc.meets _ base (mem3 (Or.inr (by simp)) (Or.inr (by simp)) (Or.inr (by simp)))
      have nb : ∀ i, b i ∉ c := fun i k => hc.not_orth _ (a1 i _ hc').1 _ k (hr.ne_of_orth (C.orth i)) (C.orth i)
      fin_cases i
      exacts [v0 _ hc' ⟨hi, vW⟩, nb 0 hi, nb 1 hi]
    have : L ⊆ {v, b 0, b 1} := fun w hw => by
      rcases full w with k | k
      · exact Or.inl ((C.meet w).1 ⟨k, hw⟩)
      · exact k
    have := (Set.ncard_le_ncard this (Set.toFinite _)).trans (ncard3_le _ _ _)
    omega

/-- The copy of `v` is not in the small piece. -/
theorem Cut1.copy_small (C : Cut1 x v W L a b) (hx : RayCritical x) (h20 : ThreeLoose.ZeroNeeds 20) (h23 : ForcedOne.OneNeeds 23)
    (hn : Fintype.card V ≤ 31) (big : 19 ≤ W.ncard) (L5 : 5 ≤ L.ncard) (hc : Copy x v L) : False := by
  have hr := hx.ks.isRays
  obtain ⟨-, ex⟩ := C.core hx h20 h23 hn big (by omega)
  obtain ⟨-, vL⟩ := (C.meet v).2 rfl
  obtain ⟨y, yL, z, zL, vy, vz, yz, only⟩ := hc
  have hM := Set.ncard_sdiff_singleton_add_one vL (Set.toFinite L)
  -- `y` and `z` are marks with a common neighbour
  have key : ∀ {n : ℕ} {P : List (Finset (Fin n))} {f : Fin n → V} (i j k l : Fin n), Picture x (L \ {v}) P f → i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      (∀ m, m = i ∨ m = j ∨ m = k ∨ m = l → f m ∈ {w | Orth x v w} ∪ Set.range b) →
      (∀ m m', (m = i ∨ m = j ∨ m = k ∨ m = l) → (m' = i ∨ m' = j ∨ m' = k ∨ m' = l) → joined P m m' → ∃ o, joined P m o ∧ joined P m' o) → False := by
    intro n P f i j k l hf h1 h2 h3 h4 h5 h6 mk common
    have fM : ∀ i, f i ∈ L \ {v} := fun i => by rw [hf.2.1]; exact ⟨i, rfl⟩
    have sub : ∀ m, m = i ∨ m = j ∨ m = k ∨ m = l → f m ∈ Set.range ![y, z, b 0, b 1] := by
      intro m hm
      rcases mk m hm with o | ⟨t, ht⟩
      · rcases only _ (fM m).1 o with e | e
        exacts [⟨0, e.symm⟩, ⟨1, e.symm⟩]
      · fin_cases t
        exacts [⟨2, ht⟩, ⟨3, ht⟩]
    have e := four_marks (Z := Set.range ![y, z, b 0, b 1]) subset_rfl (sub i (by simp)) (sub j (by simp)) (sub k (by simp)) (sub l (by simp)) (hf.1.ne h1) (hf.1.ne h2) (hf.1.ne h3)
      (hf.1.ne h4) (hf.1.ne h5) (hf.1.ne h6)
    have get : ∀ w ∈ Set.range ![y, z, b 0, b 1], ∃ m, (m = i ∨ m = j ∨ m = k ∨ m = l) ∧ f m = w := by
      intro w hw
      rw [e] at hw
      rcases hw with rfl | rfl | rfl | rfl
      exacts [⟨i, by simp, rfl⟩, ⟨j, by simp, rfl⟩, ⟨k, by simp, rfl⟩, ⟨l, by simp, rfl⟩]
    obtain ⟨m, hm, e1⟩ := get y ⟨0, rfl⟩
    obtain ⟨m', hm', e2⟩ := get z ⟨1, rfl⟩
    obtain ⟨o, o1, o2⟩ := common m m' hm hm' ((hf.2.2 _ _).1 (by rw [e1, e2]; exact yz))
    have := base_unique hr yz (sym0 vy) (sym0 vz) (d := f o) (by rw [← e1]; exact (hf.2.2 _ _).2 o1) (by rw [← e2]; exact (hf.2.2 _ _).2 o2)
    exact (fM o).2 this.symm
  rcases ex with ⟨p, q, r, -, e, -⟩ | ⟨f, hf, hm⟩ | ⟨f, hf, hm⟩
  · have := ncard3_le p q r
    rw [← e] at this; omega
  · exact key 0 1 2 3 hf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun m h => hm m (by simpa using h)) (by decide +kernel)
  · exact key 0 1 2 7 hf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun m h => hm m (by simpa using h)) (by decide +kernel)

/-- **The copy in the large piece**: the small part is `v` and one or two private bases. -/
theorem Cut1.copy_large (C : Cut1 x v W L a b) (hx : RayCritical x) (h20 : ThreeLoose.ZeroNeeds 20) (h23 : ForcedOne.OneNeeds 23)
    (hn : Fintype.card V ≤ 31) (big : 19 ≤ W.ncard) (L4 : 4 ≤ L.ncard) (hc : Copy x v W) : IsRayAnd x L := by
  have hr := hx.ks.isRays
  obtain ⟨a1, ex⟩ := C.core hx h20 h23 hn big L4
  obtain ⟨vW, vL⟩ := (C.meet v).2 rfl
  obtain ⟨y, -, z, -, -, -, -, only⟩ := hc
  have hM := Set.ncard_sdiff_singleton_add_one vL (Set.toFinite L)
  have hcard := C.card
  -- without the copy the end is still forced
  have a1' : AllOne x (W \ {v}) (a 0) := fun c hc => by
    obtain ⟨d, hd, e⟩ := extend_ray hr vW only hc
    exact (e _ (C.av 0)).1 (a1 0 d hd)
  have h23' := a1'.card hr h23 ⟨C.aW 0, C.av 0⟩
  have hW := Set.ncard_sdiff_singleton_add_one vW (Set.toFinite W)
  -- the right angles from `L - v` to the rest
  have out : ∀ p ∈ L \ {v}, ∀ w, w ∉ L \ {v} → Orth x p w → w = v ∨ ∃ i, p = b i ∧ w = a i := by
    intro p hp w hw o
    by_cases wv : w = v
    · exact Or.inl wv
    · obtain ⟨i, h1, h2⟩ := C.cross w ((C.cover w).resolve_right fun k => hw ⟨k, wv⟩) p hp.1 wv hp.2 (sym0 o)
      exact Or.inr ⟨i, h2, h1⟩
  rcases ex with ⟨p, q, r, h1, e, -⟩ | ⟨f, hf, hm⟩ | ⟨f, hf, -⟩
  · refine ⟨v, vL, Or.inl ⟨?_, ?_⟩⟩
    · have vn : ∀ w ∈ ({p, q, r} : Set V), v ≠ w := fun w hw h => (e ▸ hw : w ∈ L \ {v}).2 h.symm
      obtain ⟨u, hu⟩ := one_nb_set hr h1 (vn p (by simp)) (vn q (by simp)) (vn r (by simp))
      rw [e]
      refine private_cut hx h20 h23 hn h1 ((Set.ncard_le_ncard (t := {(u, v), (b 0, a 0), (b 1, a 1)}) ?_ (Set.toFinite _)).trans (ncard3_le _ _ _))
      rintro ⟨s, w⟩ ⟨hs, hw, o⟩
      rcases out s (e ▸ hs) w (e ▸ hw) o with rfl | ⟨i, rfl, rfl⟩
      · exact Or.inl (Prod.ext (hu s hs (sym0 o)) rfl)
      · fin_cases i
        exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
    · have : (L \ {v}).ncard = 3 := by rw [e]; exact Set.ncard_eq_three.2 ⟨p, q, r, h1.1.ne, h1.2.1.ne, h1.2.2.ne, rfl⟩
      omega
  · have fM : ∀ i, f i ∈ L \ {v} := fun i => by rw [hf.2.1]; exact ⟨i, rfl⟩
    have T : ∀ i j k, joined joinedPair i j → joined joinedPair i k → joined joinedPair j k → T3 (orthGraph x) (f i) (f j) (f k) := fun i j k h1 h2 h3 =>
      ⟨(adj_iff hr).2 ((hf.2.2 _ _).2 h1), (adj_iff hr).2 ((hf.2.2 _ _).2 h2), (adj_iff hr).2 ((hf.2.2 _ _).2 h3)⟩
    -- one base; the other one takes one of the two right angles
    have key : ∀ i j k i' j' k', T3 (orthGraph x) (f i) (f j) (f k) → T3 (orthGraph x) (f i') (f j') (f k') → i' ∈ ({0, 1, 2, 3} : Finset (Fin 6)) →
        j' ∈ ({0, 1, 2, 3} : Finset (Fin 6)) → (∀ l m, (l = i ∨ l = j ∨ l = k) → joined joinedPair l m → m = i ∨ m = j ∨ m = k ∨ l = k ∧ m = k') →
        (∀ l, (l = i ∨ l = j ∨ l = k) → l ≠ i' ∧ l ≠ j') → PrivateBase x {f i, f j, f k} := by
      intro i j k i' j' k' h1 h2 mi mj inside dif
      have vn : ∀ i, v ≠ f i := fun i h => (fM i).2 h.symm
      obtain ⟨u, hu⟩ := one_nb_set hr h1 (vn i) (vn j) (vn k)
      obtain ⟨t, ht⟩ : ∃ t, b t = f i' ∨ b t = f j' := by
        rcases hm i' mi with o1 | ⟨t, ht⟩
        · rcases hm j' mj with o2 | ⟨t, ht⟩
          · exact (one_nb hr h2 (vn k') o1 o2).elim
          · exact ⟨t, Or.inr ht⟩
        · exact ⟨t, Or.inl ht⟩
      obtain ⟨t', ht'⟩ : ∃ t' : Fin 2, ∀ s, s ≠ t → s = t' := by
        have : ∀ t : Fin 2, ∃ t' : Fin 2, ∀ s, s ≠ t → s = t' := by decide
        exact this t
      refine private_cut hx h20 h23 hn h1 ((Set.ncard_le_ncard (t := {(u, v), (f k, f k'), (b t', a t')}) ?_ (Set.toFinite _)).trans (ncard3_le _ _ _))
      rintro ⟨s, w⟩ ⟨hs, hw, o⟩
      obtain ⟨l, hl, rfl⟩ : ∃ l, (l = i ∨ l = j ∨ l = k) ∧ f l = s := by
        rcases hs with e | e | e
        exacts [⟨i, by simp, e.symm⟩, ⟨j, by simp, e.symm⟩, ⟨k, by simp, e.symm⟩]
      by_cases wM : w ∈ L \ {v}
      · rw [hf.2.1] at wM
        obtain ⟨m, rfl⟩ := wM
        rcases inside l m hl ((hf.2.2 _ _).1 o) with rfl | rfl | rfl | ⟨rfl, rfl⟩
        exacts [(hw (by simp)).elim, (hw (by simp)).elim, (hw (by simp)).elim, Or.inr (Or.inl rfl)]
      · rcases out _ (fM l) w wM o with rfl | ⟨s, e, rfl⟩
        · exact Or.inl (Prod.ext (hu _ (by rcases hl with rfl | rfl | rfl <;> simp) (sym0 o)) rfl)
        · have st : s ≠ t := by
            rintro rfl
            rcases ht with h | h
            exacts [(dif l hl).1 (hf.1 (e.trans h)), (dif l hl).2 (hf.1 (e.trans h))]
          rw [e, ht' s st]
          exact Or.inr (Or.inr rfl)
    have c6 := hf.card
    have t1 := T 0 1 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have t2 := T 2 3 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact ⟨v, vL, Or.inr ⟨f, hf, key 0 1 4 2 3 5 t1 t2 (by decide) (by decide) (by decide +kernel) (by decide),
      key 2 3 5 0 1 4 t2 t1 (by decide) (by decide) (by decide +kernel) (by decide), by omega⟩⟩
  · have := hf.card
    omega

/-! ### Two crossing bases -/

/-- `p` and `q` are the single rays of two crossing bases, and every right angle across is at `p` or `q`. -/
structure Cut2 (x : V → E) (p q : V) (S : Set V) : Prop where
  ne : p ≠ q
  apex : ∀ r, r = p ∨ r = q → ∃ y z, Orth x r y ∧ Orth x r z ∧ Orth x y z ∧ (r ∈ S ↔ y ∉ S) ∧ (r ∈ S ↔ z ∉ S) ∧
    ∀ w, Orth x r w → (r ∈ S ↔ w ∉ S) → w = y ∨ w = z
  cross : ∀ u ∈ S, ∀ w ∉ S, Orth x u w → (u = p ∨ u = q) ∨ w = p ∨ w = q

variable {p q : V}

omit [Fintype V] in
theorem Cut2.swap (C : Cut2 x p q S) : Cut2 x q p S :=
  ⟨C.ne.symm, fun r h => C.apex r h.symm, fun u hu w hw o => (C.cross u hu w hw o).imp Or.symm Or.symm⟩

omit [Fintype V] in
theorem Cut2.symm (C : Cut2 x p q S) : Cut2 x p q Sᶜ := by
  refine ⟨C.ne, fun r h => ?_, fun u hu w hw o => (C.cross w (not_not.1 hw) u hu (sym0 o)).symm⟩
  obtain ⟨y, z, h1, h2, h3, h4, h5, h6⟩ := C.apex r h
  simp only [Set.mem_compl_iff, not_not]
  exact ⟨y, z, h1, h2, h3, by tauto, by tauto, fun w o hw => h6 w o (by tauto)⟩

theorem Cut2.sides (C : Cut2 x p q S) (h1 : 4 ≤ S.ncard) (h2 : 4 ≤ Sᶜ.ncard) : Sides2 x p q (Sᶜ ∪ {p, q}) (S ∪ {p, q}) := by
  have more : ∀ {S : Set V}, 4 ≤ S.ncard → ∃ a ∈ S, a ≠ p ∧ a ≠ q := by
    intro S h
    by_contra k
    push Not at k
    have : S ⊆ {p, q} := fun w hw => by
      by_cases e : w = p
      exacts [Or.inl e, Or.inr (k w hw e)]
    have := Set.ncard_le_ncard this (Set.toFinite _)
    rw [Set.ncard_pair C.ne] at this
    omega
  refine ⟨C.ne, fun w => ?_, fun w => ?_, ?_, ?_, ?_⟩
  · by_cases h : w ∈ S
    exacts [Or.inr (Or.inl h), Or.inl (Or.inl h)]
  · constructor
    · rintro ⟨h | h, h' | h'⟩
      exacts [absurd h' h, h', h, h]
    · exact fun h => ⟨Or.inr h, Or.inr h⟩
  · obtain ⟨a, h, k⟩ := more h2; exact ⟨a, Or.inl h, k⟩
  · obtain ⟨a, h, k⟩ := more h1; exact ⟨a, Or.inl h, k⟩
  · intro a ha b hb ab ba o
    have haS : a ∉ S := fun k => ab (Or.inl k)
    have hbS : b ∈ S := by_contra fun k => ba (Or.inl k)
    rcases C.cross b hbS a haS (sym0 o) with k | k
    exacts [ba (Or.inr k), ab (Or.inr k)]

/-- **Two crossing bases**: the small part has eight rays, or nine and then there are 31 rays. -/
theorem Cut2.core (C : Cut2 x p q S) (hx : RayCritical x) (h23 : ForcedOne.OneNeeds 23) (npq : ¬Orth x p q)
    (h : Table2 x p q (Sᶜ ∪ {p, q}) (S ∪ {p, q})) : S.ncard = 8 ∨ S.ncard = 9 ∧ Fintype.card V = 31 := by
  have hr := hx.ks.isRays
  -- a mark outside `S` lies in a base of the small side
  have inbase : ∀ {n : ℕ} {P : List (Finset (Fin n))} {f : Fin n → V} (i : Fin n), Picture x (S ∪ {p, q}) P f → (f i = p ∨ f i = q) →
      (∀ j k, joined P i j → joined P i k → ¬joined P j k) → f i ∈ S := by
    intro n P f i hf hi no
    by_contra k
    obtain ⟨y, z, h1, h2, h3, h4, h5, -⟩ := C.apex _ hi
    have yS : y ∈ S := by tauto
    have zS : z ∈ S := by tauto
    have yB : y ∈ S ∪ {p, q} := Or.inl yS
    have zB : z ∈ S ∪ {p, q} := Or.inl zS
    rw [hf.2.1] at yB zB
    obtain ⟨j, rfl⟩ := yB
    obtain ⟨l, rfl⟩ := zB
    exact no j l ((hf.2.2 _ _).1 h1) ((hf.2.2 _ _).1 h2) ((hf.2.2 _ _).1 h3)
  rcases h with ⟨-, -, ⟨f, hf, e1, e2⟩, h8, -⟩ | ⟨tA, -, ⟨f, hf, e1, e2⟩, h10, h31, hA⟩
  · left
    have pS : p ∈ S := e1 ▸ inbase 0 hf (Or.inl e1) (by decide +kernel)
    have qS : q ∈ S := e2 ▸ inbase 1 hf (Or.inr e2) (by decide +kernel)
    rwa [Set.union_eq_left.2 (by rintro w (rfl | rfl) <;> assumption)] at h8
  · right
    have pS : p ∈ S := e1 ▸ inbase 1 hf (Or.inl e1) (by decide +kernel)
    refine ⟨?_, h31⟩
    by_cases qS : q ∈ S
    · -- `q` is a copy in the large side: delete it
      exfalso
      obtain ⟨y, z, -, -, -, -, -, only⟩ := C.apex q (Or.inr rfl)
      have qA : q ∈ Sᶜ ∪ {p, q} := Or.inr (Or.inr rfl)
      have pA : p ∈ Sᶜ ∪ {p, q} := Or.inr (Or.inl rfl)
      have one : AllOne x ((Sᶜ ∪ {p, q}) \ {q}) p := fun c hc => by
        obtain ⟨d, hd, e⟩ := extend_ray hr (y₁ := y) (y₂ := z) qA (fun w hw o => by
          rcases hw with hw | rfl | rfl
          exacts [only w o (iff_of_true qS hw), (npq (sym0 o)).elim, (not_orth_self hr _ o).elim]) hc
        refine (e p C.ne).1 ?_
        have : (decide (p ∈ d), decide (q ∈ d)) ∈ typ2 x (Sᶜ ∪ {p, q}) p q := ⟨d, hd, by simp, by simp⟩
        rw [tA] at this
        simpa using congrArg Prod.fst this
      have h1 := one.card hr h23 ⟨pA, C.ne⟩
      have h2 := Set.ncard_sdiff_singleton_add_one qA (Set.toFinite _)
      omega
    · have : S ∪ {p, q} = insert q S := by
        ext w; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (h | rfl | rfl)
          exacts [Or.inr h, Or.inr pS, Or.inl rfl]
        · rintro (rfl | h)
          exacts [Or.inr (Or.inr rfl), Or.inl h]
      rw [this, Set.ncard_insert_of_notMem qS (Set.toFinite _)] at h10
      omega

end finite

end SmallCuts
