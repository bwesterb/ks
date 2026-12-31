import SixResidual.Octants

/-!
# At most five bases (math-model 056, section 3)

`side_count`, `many`: the numbers of the list in section 3.  `Move`: axis permutations and sign changes; they give the
renaming of the octants.  `few`: a family of at most five bases without an axis has a choice (from `ThreePatterns`).
-/

open TriangleRules TwelveInterior

namespace SixResidual

variable {κ : Type*} {c : κ → Fin 3 → Vec}

/-! ### Counting -/

section Count
open Finset

/-- Purely finite: `M` the absent octants, `P` the labels with signs that occur. -/
lemma types (M : Finset (Fin 4)) (P : Finset (Fin 3 × Bool)) (h : ∀ C a, C ∈ M ∨ (a, !pos C a) ∈ P) :
    (M.card ≤ 1 → 6 ≤ P.card) ∧ (M.card = 2 → 5 ≤ P.card) ∧ (M.card = 3 → 3 ≤ P.card) := by
  revert M P; decide +kernel

variable [Fintype κ]

/-- The number of side bases needed, by the number of octants that are absent from some triple. -/
theorem side_count {w : κ → Fin 4 ⊕ (Fin 3 × Bool)}
    (hb : ∀ C a, (∃ k, w k = .inl C) ∨ ∃ k, w k = .inr (a, !pos C a)) :
    let M := (univ.filter fun m => ∃ k, w k = .inl m).card
    let g := (univ.filter fun k => (w k).isLeft).card
    let s := (univ.filter fun k => (w k).isRight).card
    M ≤ g ∧ g + s = Fintype.card κ ∧ (M ≤ 1 → 6 ≤ s) ∧ (M = 2 → 5 ≤ s) ∧ (M = 3 → 3 ≤ s) := by
  classical
  intro M g s
  let P : Finset (Fin 3 × Bool) := univ.filter fun p => ∃ k, w k = .inr p
  have hM : M ≤ g := by
    have : (univ.filter fun m => ∃ k, w k = .inl m).map ⟨Sum.inl, Sum.inl_injective⟩ ⊆
        (univ.filter fun k => (w k).isLeft).image w := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := mem_map.1 hx
      obtain ⟨k, hk⟩ := (mem_filter.1 hm).2
      exact mem_image.2 ⟨k, by simp [hk], hk⟩
    have := card_le_card this
    rw [card_map] at this
    exact this.trans card_image_le
  have hP : P.card ≤ s := by
    have : P.map ⟨Sum.inr, Sum.inr_injective⟩ ⊆ (univ.filter fun k => (w k).isRight).image w := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := mem_map.1 hx
      obtain ⟨k, hk⟩ := (mem_filter.1 hm).2
      exact mem_image.2 ⟨k, by simp [hk], hk⟩
    have := card_le_card this
    rw [card_map] at this
    exact this.trans card_image_le
  have hs : g + s = Fintype.card κ := by
    have := card_filter_add_card_filter_not (s := (univ : Finset κ)) (fun k => (w k).isLeft = true)
    rw [card_univ] at this
    have e : (univ.filter fun k => (w k).isRight) = univ.filter fun k => ¬(w k).isLeft = true := by
      ext k; cases h : w k <;> simp [h]
    rw [← this, ← e]
  have := types (univ.filter fun m => ∃ k, w k = .inl m) P (fun C a => by simpa [P] using hb C a)
  exact ⟨hM, hs, fun h => (this.1 h).trans hP, fun h => (this.2.1 h).trans hP, fun h => (this.2.2 h).trans hP⟩

/-- **The list of section 3**: `g` triples among `t` bases without a choice. -/
theorem many {w : κ → Fin 4 ⊕ (Fin 3 × Bool)} (hw : ∀ k, HasKind (c k) (w k)) (h : ¬Selectable c) :
    let g := (univ.filter fun k => (w k).isLeft).card
    (g ≤ 1 → g + 6 ≤ Fintype.card κ) ∧ (g = 2 → 7 ≤ Fintype.card κ) ∧ (g = 3 → 6 ≤ Fintype.card κ) := by
  have := side_count (blockers hw h)
  dsimp only at this ⊢
  omega

/-- At most five bases without a choice: each octant is absent from some triple, and at most one base is left. -/
theorem all_absent {w : κ → Fin 4 ⊕ (Fin 3 × Bool)} (hw : ∀ k, HasKind (c k) (w k)) (h : ¬Selectable c)
    (h5 : Fintype.card κ ≤ 5) : ∃ k : Fin 4 → κ, (∀ m, w (k m) = .inl m) ∧
      ((∀ x, ∃ m, x = k m) ∨ ∃ y, ∀ x, x = y ∨ ∃ m, x = k m) := by
  classical
  have h1 := side_count (blockers hw h)
  dsimp only at h1
  have h2 : (univ.filter fun m => ∃ k, w k = .inl m).card = 4 := by
    have := card_le_univ (univ.filter fun m : Fin 4 => ∃ k, w k = .inl m)
    rw [Fintype.card_fin] at this
    omega
  have h3 : ∀ m, ∃ k, w k = .inl m := by
    have : (univ.filter fun m : Fin 4 => ∃ k, w k = .inl m) = univ := by
      rw [← card_eq_iff_eq_univ, h2, Fintype.card_fin]
    intro m
    have := this ▸ mem_univ m
    exact (mem_filter.1 this).2
  choose k hk using h3
  refine ⟨k, hk, ?_⟩
  by_contra hn
  push Not at hn
  obtain ⟨⟨y, hy⟩, hn⟩ := hn
  obtain ⟨z, hzy, hz⟩ := hn y
  have inj : Function.Injective k := fun m m' e => by
    have := (hk m).symm.trans (e ▸ hk m'); exact Sum.inl_injective this
  have := card_le_univ (insert z (insert y (univ.image k)))
  rw [card_insert_of_notMem (by simp [hzy]; exact fun m e => hz m e.symm),
    card_insert_of_notMem (by simp; exact fun m e => hy m e.symm), card_image_of_injective _ inj, card_univ,
    Fintype.card_fin] at this
  omega

end Count

/-! ### Renaming the octants -/

/-- `g` permutes the axes by `π`, changes signs, and renames the octants by `φ`. -/
structure Move (g : Vec → Vec) (π : Equiv.Perm (Fin 3)) (φ : Fin 4 → Fin 4) : Prop where
  dot : ∀ u v, dot (g u) (g v) = dot u v
  opp : ∀ i u v, Opp i (g u) (g v) ↔ Opp (π i) u v
  zero : ∀ i u, g u i = 0 ↔ u (π i) = 0
  oct : ∀ q u, InOct q u → InOct (φ q) (g u)
  inj : Function.Injective φ

lemma Move.comp {g g' : Vec → Vec} {π π' : Equiv.Perm (Fin 3)} {φ φ' : Fin 4 → Fin 4} (h : Move g π φ)
    (h' : Move g' π' φ') : Move (g' ∘ g) (π'.trans π) (φ' ∘ φ) where
  dot _ _ := (h'.dot _ _).trans (h.dot _ _)
  opp _ _ _ := (h'.opp _ _ _).trans (h.opp _ _ _)
  zero _ _ := (h'.zero _ _).trans (h.zero _ _)
  oct _ _ hu := h'.oct _ _ (h.oct _ _ hu)
  inj := h'.inj.comp h.inj

lemma Move.orth {g : Vec → Vec} {π : Equiv.Perm (Fin 3)} {φ : Fin 4 → Fin 4} (h : Move g π φ) {t : Fin 3 → Vec}
    (ht : Orth t) : Orth fun j => g (t j) := fun j k hjk => by rw [h.dot]; exact ht j k hjk

lemma Move.triple {g : Vec → Vec} {π : Equiv.Perm (Fin 3)} {φ : Fin 4 → Fin 4} (h : Move g π φ)
    {t : Fin 3 → Vec} {m : Fin 4} (ht : IsTriple m t) : IsTriple (φ m) fun j => g (t j) := by
  refine ⟨h.orth ht.1, fun q hq => ?_⟩
  obtain ⟨r, rfl⟩ := (Finite.injective_iff_surjective.1 h.inj) q
  obtain ⟨j, hj⟩ := ht.2 r (fun e => hq (by rw [e]))
  exact ⟨j, h.oct _ _ hj⟩

/-- Bitwise exclusive or on `0, 1, 2, 3`. -/
def xr (a b : Fin 4) : Fin 4 := (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] a) b

/-- Sign changes: octant `r` becomes `q xor r`. -/
lemma move_flip (q : Fin 4) : Move (fun u i => sg q i * u i) (Equiv.refl _) (xr q) where
  dot u v := by
    have e : ∀ i, sg q i * u i * (sg q i * v i) = u i * v i := fun i => by
      calc _ = (sg q i * sg q i) * (u i * v i) := by ring
        _ = _ := by rw [sg_sq, one_mul]
    simp only [TwelveInterior.dot, e]
  opp i u v := by
    have e : ∀ i, sg q i * u i * (sg q i * v i) = u i * v i := fun i => by
      calc _ = (sg q i * sg q i) * (u i * v i) := by ring
        _ = _ := by rw [sg_sq, one_mul]
    simp only [Opp, TwelveInterior.dot, e, Equiv.refl_apply]
  zero i u := by simp [sg_ne]
  oct r u h := by
    obtain ⟨s, hs⟩ := h
    have : ∃ d : ℝ, ∀ i, d * (sg (xr q r) i * sg q i) = sg r i := by
      fin_cases q <;> fin_cases r <;> first
        | (refine ⟨1, fun i => ?_⟩; fin_cases i <;> (simp [sg, xr]; done))
        | (refine ⟨-1, fun i => ?_⟩; fin_cases i <;> (simp [sg, xr]; done))
    obtain ⟨d, hd⟩ := this
    refine ⟨s * d, fun i => ?_⟩
    calc (0 : ℝ) < _ := hs i
      _ = s * ((d * (sg (xr q r) i * sg q i)) * u i) := by rw [hd]
      _ = _ := by ring
  inj := by revert q; decide

/-- Exchange of the axes 0 and `l`. -/
lemma move_swap (l : Fin 3) : Move (fun u i => u (Equiv.swap 0 l i)) (Equiv.swap 0 l) (Equiv.swap 1 l.succ) where
  dot u v := by
    fin_cases l
    · simp
    · simp [TwelveInterior.dot, Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide) (show (2 : Fin 3) ≠ 1 by decide)]; ring
    · simp [TwelveInterior.dot, Equiv.swap_apply_of_ne_of_ne (show (1 : Fin 3) ≠ 0 by decide) (show (1 : Fin 3) ≠ 2 by decide)]; ring
  opp i u v := by
    have : TwelveInterior.dot (fun i => u (Equiv.swap 0 l i)) (fun i => v (Equiv.swap 0 l i)) = TwelveInterior.dot u v := by
      fin_cases l
      · simp
      · simp [TwelveInterior.dot, Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide) (show (2 : Fin 3) ≠ 1 by decide)]; ring
      · simp [TwelveInterior.dot, Equiv.swap_apply_of_ne_of_ne (show (1 : Fin 3) ≠ 0 by decide) (show (1 : Fin 3) ≠ 2 by decide)]; ring
    simp only [Opp, this]
  zero i u := Iff.rfl
  oct q u h := by
    obtain ⟨s, hs⟩ := h
    refine ⟨s, fun i => ?_⟩
    have : sg (Equiv.swap 1 l.succ q) i = sg q (Equiv.swap 0 l i) := by
      have : (Equiv.swap 1 l.succ q = i.succ) = (q = (Equiv.swap 0 l i).succ) := by
        clear hs; apply propext; revert l q i; decide
      simp only [sg, this]
    rw [this]; exact hs _
  inj := (Equiv.swap _ _).injective

/-- A choice for a family that contains the moved bases gives a choice for the original one. -/
lemma Selectable.pull {κ' : Type*} {c' : κ' → Fin 3 → Vec} {g : Vec → Vec} {π : Equiv.Perm (Fin 3)}
    {φ : Fin 4 → Fin 4} (hg : Move g π φ) (h : ∀ k, ∃ k', ∀ j, ∃ j', c' k' j = g (c k j'))
    (hs : Selectable c') : Selectable c := by
  obtain ⟨a, f, h1, h2⟩ := hs
  choose K hK using h
  choose J hJ using hK
  refine ⟨π a, fun k => J k (f (K k)), fun k => ?_, fun k l => ?_⟩
  · have := h1 (K k)
    rw [hJ] at this
    exact fun e => this ((hg.zero _ _).2 e)
  · have := h2 (K k) (K l)
    rw [hJ, hJ, hg.dot] at this
    refine ⟨this.1, fun i hi h => ?_⟩
    obtain ⟨i, rfl⟩ := π.surjective i
    exact this.2 i (fun e => hi (by rw [e])) ((hg.opp _ _ _).2 h)

/-- A ray is in one open octant only. -/
lemma InOct.unique {p q : Fin 4} {u : Vec} (hp : InOct p u) (hq : InOct q u) : p = q := by
  obtain ⟨s, hs⟩ := hp
  obtain ⟨s', hs'⟩ := hq
  have e : ∀ l, 0 < (s * s') * (sg p l * sg q l) := fun l => by
    have h := mul_pos (hs l) (hs' l)
    have : s * (sg p l * u l) * (s' * (sg q l * u l)) = (s * s') * (sg p l * sg q l) * (u l * u l) := by ring
    rw [this] at h
    exact pos_of_mul_pos_left h (mul_self_nonneg _)
  by_contra h
  have g0 := e 0; have g1 := e 1; have g2 := e 2
  clear e hs hs'
  revert h g0 g1 g2
  fin_cases p <;> fin_cases q <;> simp [sg] <;> intros <;> linarith

/-- Put the rays of a triple in order. -/
lemma word_of {m p q r : Fin 4} {t : Fin 3 → Vec} (ht : IsTriple m t) (hp : p ≠ m) (hq : q ≠ m) (hr : r ≠ m)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) : ∃ A, Word p q r A ∧ ∀ j, ∃ j', A j = t j' := by
  obtain ⟨i, hi⟩ := ht.2 p hp
  obtain ⟨j, hj⟩ := ht.2 q hq
  obtain ⟨k, hk⟩ := ht.2 r hr
  have dif : ∀ {p q : Fin 4} {i j : Fin 3}, p ≠ q → InOct p (t i) → InOct q (t j) → i ≠ j := by
    rintro p q i _ h hi hj rfl; exact h (hi.unique hj)
  have ij := dif pq hi hj
  have ik := dif pr hi hk
  have jk := dif qr hj hk
  refine ⟨![t i, t j, t k], ⟨?_, hi, hj, hk⟩, fun l => ?_⟩
  · intro l l' hl
    fin_cases l <;> fin_cases l' <;> first
      | exact absurd rfl hl
      | exact ht.1 _ _ ij
      | exact ht.1 _ _ ik
      | exact ht.1 _ _ jk
      | exact ht.1 _ _ ij.symm
      | exact ht.1 _ _ ik.symm
      | exact ht.1 _ _ jk.symm
  · fin_cases l
    exacts [⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩]

/-- Four triples that miss `0, 1, 2, 3`, after a move, in order. -/
lemma four_words {k : Fin 4 → κ} (hk : ∀ m, IsTriple m (c (k m))) {g : Vec → Vec} {π : Equiv.Perm (Fin 3)}
    {φ : Fin 4 → Fin 4} (hg : Move g π φ) : ∃ A B C D, Word 0 1 2 A ∧ Word 0 1 3 B ∧ Word 0 2 3 C ∧
      Word 1 2 3 D ∧ ∀ m, ∃ l : Fin 4, ∀ j, ∃ j', (![A, B, C, D] : Fin 4 → Fin 3 → Vec) l j = g (c (k m) j') := by
  have sur := Finite.injective_iff_surjective.1 hg.inj
  obtain ⟨a, ha⟩ := sur 3
  obtain ⟨b, hb⟩ := sur 2
  obtain ⟨d, hd⟩ := sur 1
  obtain ⟨e, he⟩ := sur 0
  obtain ⟨A, hA, A'⟩ := word_of (ha ▸ hg.triple (hk a)) (p := 0) (q := 1) (r := 2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨B, hB, B'⟩ := word_of (hb ▸ hg.triple (hk b)) (p := 0) (q := 1) (r := 3) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨C, hC, C'⟩ := word_of (hd ▸ hg.triple (hk d)) (p := 0) (q := 2) (r := 3) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨D, hD, D'⟩ := word_of (he ▸ hg.triple (hk e)) (p := 1) (q := 2) (r := 3) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨A, B, C, D, hA, hB, hC, hD, fun m => ?_⟩
  have : φ m = 3 ∨ φ m = 2 ∨ φ m = 1 ∨ φ m = 0 := by
    generalize φ m = x; revert x; decide
  rcases this with h | h | h | h
  · obtain rfl := hg.inj (h.trans ha.symm); exact ⟨0, A'⟩
  · obtain rfl := hg.inj (h.trans hb.symm); exact ⟨1, B'⟩
  · obtain rfl := hg.inj (h.trans hd.symm); exact ⟨2, C'⟩
  · obtain rfl := hg.inj (h.trans he.symm); exact ⟨3, D'⟩

lemma append5 {A B C D F : Fin 3 → Vec} (l : Fin 4) :
    (![A, B, C, D, F] : Fin 5 → Fin 3 → Vec) l.castSucc = (![A, B, C, D] : Fin 4 → Fin 3 → Vec) l := by
  fin_cases l <;> rfl

/-- **At most five bases without an axis: some choice passes the test** (from the finite check). -/
theorem few (H : ThreePatterns) [Fintype κ] (h5 : Fintype.card κ ≤ 5) (hc : ∀ k, ∃ w, HasKind (c k) w) :
    Selectable c := by
  by_contra h
  choose w hw using hc
  obtain ⟨k, hk, hall⟩ := all_absent hw h h5
  have hk' : ∀ m, IsTriple m (c (k m)) := fun m => by have := hw (k m); rw [hk m] at this; exact this
  rcases hall with hall | ⟨y, hall⟩
  · obtain ⟨A, B, C, D, hA, hB, hC, hD, hm⟩ := four_words hk' (move_flip 0)
    refine h (Selectable.pull (move_flip 0) (fun x => ?_) (H A B C D hA hB hC hD).1)
    obtain ⟨m, rfl⟩ := hall x
    exact hm m
  -- a move that brings the last base into the standard position
  suffices hs : ∀ (g : Vec → Vec) (π : Equiv.Perm (Fin 3)) (φ : Fin 4 → Fin 4), Move g π φ →
      ∀ F : Fin 3 → Vec, (∀ j, ∃ j', F j = g (c y j')) → (SideWord F ∨ Word 0 1 2 F) → False by
    have hy := hw y
    rcases hwy : w y with m | ⟨i, b⟩ <;> rw [hwy] at hy <;> clear hwy
    · have h3 := (move_flip (xr 3 m)).triple hy
      have : ∀ m, xr (xr 3 m) m = 3 := by decide
      rw [this] at h3
      obtain ⟨F, hF, F'⟩ := word_of h3 (p := 0) (q := 1) (r := 2) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
      exact hs _ _ _ (move_flip _) F F' (Or.inr hF)
    · obtain ⟨ho, ⟨j, hj⟩, h2⟩ := hy
      obtain ⟨q, hq⟩ : ∃ q, pos q i = b := by clear hj h2; revert i b; decide
      have mv := (move_flip q).comp (move_swap i)
      have hq' : pos (xr q i.succ) i = b := by
        rw [← hq]; clear mv h2 hj hq; revert q i; decide
      have q1 : (Equiv.swap 1 i.succ ∘ xr q) q = 0 := by
        clear mv h2 hj hq hq'; revert q i; decide
      have q2 : (Equiv.swap 1 i.succ ∘ xr q) (xr q i.succ) = 1 := by
        clear mv h2 hj hq hq' q1; revert q i; decide
      obtain ⟨k0, hk0⟩ := h2 q hq
      obtain ⟨k1, hk1⟩ := h2 _ hq'
      have o0 := mv.oct _ _ hk0
      have o1 := mv.oct _ _ hk1
      rw [q1] at o0
      rw [q2] at o1
      have e01 : k0 ≠ k1 := by
        rintro rfl
        exact absurd (o0.unique o1) (by decide)
      have e0 : j ≠ k0 := by rintro rfl; exact hk0.ne i hj.1
      have e1 : j ≠ k1 := by rintro rfl; exact hk1.ne i hj.1
      have sw : ∀ l : Fin 3, l ≠ 0 → (Equiv.swap 0 i) l ≠ i := by
        clear mv h2 hj hq hq' q1 q2 hk0 hk1 o0 o1; revert i; decide
      let G : Vec → Vec := (fun u i_1 => u (Equiv.swap 0 i i_1)) ∘ fun u i => sg q i * u i
      have hG : ∀ u l, G u l = 0 ↔ u (Equiv.swap 0 i l) = 0 := fun u l => mv.zero l u
      refine hs G _ _ mv ![G (c y k0), G (c y k1), G (c y j)] (fun l => ?_) (Or.inl ⟨?_, o0, o1, ?_, ?_, ?_⟩)
      · fin_cases l
        exacts [⟨k0, rfl⟩, ⟨k1, rfl⟩, ⟨j, rfl⟩]
      · have O := mv.orth ho
        intro l l' hl
        fin_cases l <;> fin_cases l' <;> first
          | exact absurd rfl hl
          | exact O _ _ e01
          | exact O _ _ e01.symm
          | exact O _ _ e0
          | exact O _ _ e0.symm
          | exact O _ _ e1
          | exact O _ _ e1.symm
      · exact (hG _ _).2 (by rw [Equiv.swap_apply_left]; exact hj.1)
      · exact fun e => hj.2 _ (sw 1 (by decide)) ((hG _ _).1 e)
      · exact fun e => hj.2 _ (sw 2 (by decide)) ((hG _ _).1 e)
  intro g π φ hg F hF hor
  obtain ⟨A, B, C, D, hA, hB, hC, hD, hm⟩ := four_words hk' hg
  have hs : Selectable ![A, B, C, D, F] := by
    rcases hor with hF | hF
    exacts [(H A B C D hA hB hC hD).2.1 F hF, (H A B C D hA hB hC hD).2.2 F hF]
  refine h (Selectable.pull hg (fun x => ?_) hs)
  rcases hall x with rfl | ⟨m, rfl⟩
  · exact ⟨4, hF⟩
  · obtain ⟨l, hl⟩ := hm m
    refine ⟨l.castSucc, fun j => ?_⟩
    rw [append5]; exact hl j

end SixResidual
