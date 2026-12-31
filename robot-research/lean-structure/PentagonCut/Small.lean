import PentagonCut.Cut

/-!
# Sides with at most two bases (055, section 3)

`IsCut.two_le`: a side with one base does not occur.  `IsCut.small`: the shape of a side with two bases, `SmallSide`; its only row that can fail
is one pair row (`SmallSide.rows`).  `forced_one_ten`: forcing a ray to 1 (or having no colouring) needs ten bases, one of them through the ray.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace PentagonCut

variable {V : Type} {x : V → E} {c : Fin 5 → V} {A B : Set V}

/-- Two members of a base with contacts on the pentagon: the contacts are different and not consecutive. -/
theorem contacts_apart (hx : IsRays x) (hc : IsPentagon x c) {t : Finset V} (ht : IsBase x t) {p q : V} (hp : p ∈ t) (hq : q ∈ t) (hpq : p ≠ q)
    (op : ∀ i, p ≠ c i) (oq : ∀ i, q ≠ c i) {j k : Fin 5} (hj : c j ∉ t) (h1 : ⟪x p, x (c j)⟫_ℝ = 0) (h2 : ⟪x q, x (c k)⟫_ℝ = 0) :
    j ≠ k ∧ k ≠ j + 1 ∧ j ≠ k + 1 := by
  have sq : ∀ {j k : Fin 5}, j ≠ k → ⟪x p, x (c j)⟫_ℝ = 0 → ⟪x q, x (c k)⟫_ℝ = 0 → ⟪x (c k), x (c j)⟫_ℝ ≠ 0 := fun {j k} hjk h1 h2 h =>
    SevenApart.noSquare hx p q (c k) (c j) (op _) (oq _) ⟨hpq, (ht.isClique hp hq hpq).2⟩ ⟨oq _, h2⟩ ⟨hc.ne hjk.symm, h⟩
      ⟨(op _).symm, by rwa [real_inner_comm]⟩
  have hjk : j ≠ k := by
    rintro rfl
    exact no_second hx ht hj hp hq hpq (by rwa [real_inner_comm]) (by rwa [real_inner_comm])
  refine ⟨hjk, ?_, ?_⟩
  · rintro rfl; exact sq hjk h1 h2 (by rw [real_inner_comm]; exact hc.orth j)
  · rintro rfl; exact sq hjk h1 h2 (hc.orth k)

theorem no_three : ∀ i j k : Fin 5, (i ≠ j ∧ j ≠ i + 1 ∧ i ≠ j + 1) → (i ≠ k ∧ k ≠ i + 1 ∧ i ≠ k + 1) → (j ≠ k ∧ k ≠ j + 1 ∧ j ≠ k + 1) → False := by
  decide

/-- A base off the pentagon has a member without a contact. -/
theorem free_member (hx : IsRays x) (hc : IsPentagon x c) {t : Finset V} (ht : IsBase x t) (off : ∀ a ∈ t, ∀ i, a ≠ c i) :
    ∃ a ∈ t, ∀ i, ⟪x a, x (c i)⟫_ℝ ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨p, q, r, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
  obtain ⟨i, hi⟩ := hcon p (by simp)
  obtain ⟨j, hj⟩ := hcon q (by simp)
  obtain ⟨k, hk⟩ := hcon r (by simp)
  have out : ∀ i, c i ∉ ({p, q, r} : Finset V) := fun i h => off _ h i rfl
  exact no_three i j k
    (contacts_apart hx hc ht (by simp) (by simp) h1.ne (off p (by simp)) (off q (by simp)) (out _) hi hj)
    (contacts_apart hx hc ht (by simp) (by simp) h2.ne (off p (by simp)) (off r (by simp)) (out _) hi hk)
    (contacts_apart hx hc ht (by simp) (by simp) h3.ne (off q (by simp)) (off r (by simp)) (out _) hj hk)

variable [Fintype V]

theorem IsCut.side_of_mem (h : IsCut x c A B) (hx : IsRays x) (hc : IsPentagon x c) {t : Finset V} (ht : IsBase x t) {a : V} (hat : a ∈ t)
    (ha : a ∈ A) : t ∈ side x c A := by
  rcases h.side_or hx hc ht with h' | h'
  · exact h'.1
  · rcases (mem_side.1 h'.1).2 a hat with h4 | ⟨i, h4⟩
    · exact absurd h4 (h.off_left a ha).1
    · exact absurd h4 ((h.off_left a ha).2 i)

/-- Two contacts of a ray of `A` make a base of the side `A`. -/
theorem IsCut.contact_base (h : IsCut x c A B) (hx : IsRays x) (hc : IsPentagon x c) {a : V} (ha : a ∈ A) {i j : Fin 5} (hij : i ≠ j)
    (h1 : ⟪x a, x (c i)⟫_ℝ = 0) (h2 : ⟪x a, x (c j)⟫_ℝ = 0) : ∃ t ∈ side x c A, a ∈ t ∧ c i ∈ t ∧ c j ∈ t := by
  classical
  have o : ⟪x (c i), x (c j)⟫_ℝ = 0 := by
    rcases two_contacts hx hc (h.off_left a ha).2 hij h1 h2 with rfl | rfl
    · exact hc.orth i
    · rw [real_inner_comm]; exact hc.orth j
  have off := (h.off_left a ha).2
  exact ⟨{a, c i, c j}, h.side_of_mem hx hc (SimpleGraph.is3Clique_iff.2 ⟨a, c i, c j, ⟨off _, h1⟩, ⟨off _, h2⟩, ⟨hc.ne hij, o⟩, rfl⟩) (by simp) ha,
    by simp, by simp, by simp⟩

/-- **A side with one base does not occur.** -/
theorem IsCut.two_le (hK : RayCritical x) (h : IsCut x c A B) (hc : IsPentagon x c) : 2 ≤ (side x c A).card := by
  have hx := hK.rays
  by_contra hcon
  obtain ⟨a, ha⟩ := h.left
  obtain ⟨t, ht, hat⟩ := h.in_base hK hc ha
  have one : ∀ s ∈ side x c A, s = t := fun s hs => Finset.card_le_one.1 (by omega) s hs t ht
  have mem : ∀ a ∈ A, a ∈ t := fun a ha => by
    obtain ⟨s, hs, has⟩ := h.in_base hK hc ha
    rwa [one s hs] at has
  have con : ∀ a ∈ A, ∃ i, c i ∉ t ∧ ⟪x a, x (c i)⟫_ℝ = 0 := fun a ha => by
    obtain ⟨d, hd, h1, h2 | ⟨i, rfl⟩⟩ := h.degree hK ha ht (mem a ha)
    · exact absurd (mem d h2) hd
    · exact ⟨i, hd, h1⟩
  have off : ∀ a ∈ t, a ∈ A := fun b hb => by
    rcases (mem_side.1 ht).2 b hb with h' | ⟨j, rfl⟩
    · exact h'
    · obtain ⟨i, hi, h1⟩ := con a ha
      have hij : i ≠ j := fun e => hi (e ▸ hb)
      obtain ⟨s, hs, -, h3, -⟩ := h.contact_base hx hc ha hij h1 ((side_base t ht).isClique hat hb ((h.off_left a ha).2 j)).2
      exact absurd (one s hs ▸ h3) hi
  obtain ⟨p, hp, h'⟩ := free_member hx hc (side_base t ht) fun a ha => (h.off_left a (off a ha)).2
  obtain ⟨i, -, h1⟩ := con p (off p hp)
  exact h' i h1

open Classical in
/-- The other side has some row. -/
theorem IsCut.other_row (hK : RayCritical x) (h : IsCut x c A B) : ∃ S, Row x c (side x c B) S := by
  obtain ⟨a, ha⟩ := h.left
  obtain ⟨s, -, h1, h2⟩ := hK.crit.needed a
  refine ⟨Finset.univ.filter fun i => c i ∈ s, s, fun p hp q hq hne ho => h1 p hp q hq ⟨hne, ho⟩, fun t ht => ?_, fun i => by simp⟩
  refine h2 t (SimpleGraph.mem_cliqueFinset_iff.2 (side_base t ht)) fun hat => ?_
  rcases (mem_side.1 ht).2 a hat with h' | ⟨i, h'⟩
  · exact (h.off_left a ha).1 h'
  · exact (h.off_left a ha).2 i h'

omit [Fintype V] in
/-- The members of a row are not consecutive. -/
theorem Row.indep (hc : IsPentagon x c) {F : Finset (Finset V)} {S : Finset (Fin 5)} (h : Row x c F S) : ∀ i ∈ S, i + 1 ∉ S := fun i hi hi' => by
  obtain ⟨s, h1, -, h3⟩ := h
  have d : ∀ i : Fin 5, i ≠ i + 1 := by decide
  exact h1 _ ((h3 i).2 hi) _ ((h3 _).2 hi') (hc.ne (d i)) (hc.orth i)

/-- **The shape of a side with two bases** `U`, `W`: they have no common ray and there is exactly one right angle `u ⟂ w` between them; `W` has
no ray on the pentagon, `w` has no neighbour on it, and the two other rays `p`, `q` of `W` have exactly one neighbour on it each, `c i` and
`c (i + 2)`. -/
structure SmallSide (x : V → E) (c : Fin 5 → V) (A : Set V) (i : Fin 5) (U W : Finset V) (u w p q : V) : Prop where
  bases : ∀ t, t ∈ side x c A ↔ t = U ∨ t = W
  disj : ∀ a ∈ U, a ∉ W
  mem_u : u ∈ U
  uw : ⟪x u, x w⟫_ℝ = 0
  only : ∀ a ∈ U, ∀ b ∈ W, ⟪x a, x b⟫_ℝ = 0 → a = u ∧ b = w
  mem_W : ∀ a, a ∈ W ↔ a = w ∨ a = p ∨ a = q
  wp : w ≠ p
  wq : w ≠ q
  pq : p ≠ q
  off : ∀ a ∈ W, a ∈ A
  cw : ∀ j, ⟪x w, x (c j)⟫_ℝ ≠ 0
  cp : ∀ j, ⟪x p, x (c j)⟫_ℝ = 0 ↔ j = i
  cq : ∀ j, ⟪x q, x (c j)⟫_ℝ = 0 ↔ j = i + 2
  /-- `U` has no ray or two rays on the pentagon -/
  meet : (∀ a ∈ U, a ∈ A) ∨ ∃ j, ∃ a ∈ A, c j ∈ U ∧ c (j + 1) ∈ U ∧ a ∈ U ∧ ∀ b ∈ U, b = c j ∨ b = c (j + 1) ∨ b = a

omit [Fintype V] in
/-- The selection `S` on the pentagon with one or two more rays. -/
theorem row_add (hx : IsRays x) (hc : IsPentagon x c) {F : Finset (Finset V)} {S : Finset (Fin 5)} (hS : ∀ i ∈ S, i + 1 ∉ S) {s : Set V}
    (h1 : NoRightAngle x s) (off : ∀ a ∈ s, ∀ i, a ≠ c i) (h2 : ∀ a ∈ s, ∀ i ∈ S, ⟪x a, x (c i)⟫_ℝ ≠ 0)
    (h3 : ∀ t ∈ F, (∃ i ∈ S, c i ∈ t) ∨ ∃ a ∈ t, a ∈ s) : Row x c F S := by
  refine ⟨{v | ∃ i ∈ S, v = c i} ∪ s, noRight_union ?_ h1 ?_, fun t ht => ?_, fun i => ?_⟩
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne h
    rcases five i j with rfl | rfl | rfl | rfl | rfl
    · exact hne rfl
    · exact hS _ hi hj
    · exact hc.chord hx i h
    · exact hc.chord' hx i h
    · have := hS _ hj; rw [i41] at this; exact this hi
  · rintro _ ⟨i, hi, rfl⟩ a ha
    rw [real_inner_comm]; exact h2 a ha i hi
  · rcases h3 t ht with ⟨i, hi, h⟩ | ⟨a, ha, h⟩
    · exact ⟨_, h, Or.inl ⟨i, hi, rfl⟩⟩
    · exact ⟨a, ha, Or.inr h⟩
  · constructor
    · rintro (⟨j, hj, h⟩ | h)
      · rwa [hc.inj h]
      · exact absurd rfl (off _ h i)
    · exact fun h => Or.inl ⟨i, h, rfl⟩

/-- **Only one pair row can fail** on a side with two bases. -/
theorem SmallSide.rows (hx : IsRays x) (hc : IsPentagon x c) (h : IsCut x c A B) {i : Fin 5} {U W : Finset V} {u w p q : V}
    (hS : SmallSide x c A i U W u w p q) {S : Finset (Fin 5)} (hI : ∀ i ∈ S, i + 1 ∉ S) (hne : S ≠ {i, i + 2}) : Row x c (side x c A) S := by
  have hU : IsBase x U := side_base U ((hS.bases U).2 (Or.inl rfl))
  have hW : IsBase x W := side_base W ((hS.bases W).2 (Or.inr rfl))
  -- a ray `a` of `W`, not `w`, without a neighbour in `S`
  obtain ⟨a, haW, haw, haS⟩ : ∃ a ∈ W, a ≠ w ∧ ∀ j ∈ S, ⟪x a, x (c j)⟫_ℝ ≠ 0 := by
    by_cases h1 : i ∈ S
    · refine ⟨q, (hS.mem_W q).2 (by simp), hS.wq.symm, fun j hj h2 => ?_⟩
      rw [hS.cq] at h2
      subst h2
      have d : ∀ i : Fin 5, ∀ S : Finset (Fin 5), (∀ i ∈ S, i + 1 ∉ S) → i ∈ S → i + 2 ∈ S → S = {i, i + 2} := by decide +kernel
      exact hne (d i S hI h1 hj)
    · exact ⟨p, (hS.mem_W p).2 (by simp), hS.wp.symm, fun j hj h2 => h1 ((hS.cp j).1 h2 ▸ hj)⟩
  have offa := (h.off_left a (hS.off a haW)).2
  -- and one of `U`, if needed
  by_cases hm : ∃ j ∈ S, c j ∈ U
  · refine row_add hx hc hI (noRight_single a) (by rintro b rfl; exact offa) (by rintro b rfl; exact haS) fun t ht => ?_
    rcases (hS.bases t).1 ht with rfl | rfl
    · exact Or.inl hm
    · exact Or.inr ⟨a, haW, rfl⟩
  push Not at hm
  obtain ⟨b, hbU, hbA, hbS⟩ : ∃ b ∈ U, b ∈ A ∧ ∀ j ∈ S, ⟪x b, x (c j)⟫_ℝ ≠ 0 := by
    rcases hS.meet with hA | ⟨j, b, hbA, h1, h2, h3, -⟩
    · obtain ⟨b, hb, h'⟩ := free_member hx hc hU fun a ha => (h.off_left a (hA a ha)).2
      exact ⟨b, hb, hA b hb, fun j _ => h' j⟩
    · refine ⟨b, h3, hbA, fun k hk h' => ?_⟩
      have off := (h.off_left b hbA).2
      have o1 := (hU.isClique h3 h1 (off _)).2
      have d : ∀ j k : Fin 5, k = j ∨ k = j + 1 ∨ (k ≠ j ∧ ¬(j = k + 1) ∧ ¬(k = j + 1)) ∨ (k ≠ j + 1 ∧ ¬(j + 1 = k + 1) ∧ ¬(k = j + 1 + 1)) := by decide
      rcases d j k with rfl | rfl | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exact hm _ hk h1
      · exact hm _ hk h2
      · rcases two_contacts hx hc off e1 h' o1 with e | e
        · exact e2 e
        · exact e3 e
      · rcases two_contacts hx hc off e1 h' (hU.isClique h3 h2 (off _)).2 with e | e
        · exact e2 e
        · exact e3 e
  have hab : ⟪x a, x b⟫_ℝ ≠ 0 := fun h' => haw (hS.only b hbU a haW (by rwa [real_inner_comm])).2
  refine row_add hx hc hI (s := {a} ∪ {b}) (noRight_union (noRight_single a) (noRight_single b) (by rintro _ rfl _ rfl; exact hab)) ?_ ?_
    fun t ht => ?_
  · rintro _ (rfl | rfl)
    · exact offa
    · exact (h.off_left _ hbA).2
  · rintro _ (rfl | rfl)
    · exact haS
    · exact hbS
  · rcases (hS.bases t).1 ht with rfl | rfl
    · exact Or.inr ⟨b, hbU, Or.inr rfl⟩
    · exact Or.inr ⟨a, haW, Or.inl rfl⟩

/-- **A side with two bases** has the shape `SmallSide`. -/
theorem IsCut.small (hK : RayCritical x) (h : IsCut x c A B) (hc : IsPentagon x c) (h2 : (side x c A).card = 2) :
    ∃ i U W u w p q, SmallSide x c A i U W u w p q := by
  classical
  have hx := hK.rays
  obtain ⟨U, W, hUW, hF⟩ := Finset.card_eq_two.1 h2
  have mF : ∀ t, t ∈ side x c A ↔ t = U ∨ t = W := fun t => by rw [hF]; simp
  have offA : ∀ {a}, a ∈ A → ∀ i, a ≠ c i := fun ha => (h.off_left _ ha).2
  have inC : ∀ t ∈ side x c A, ∀ a ∈ t, a ∈ A ∨ ∃ i, a = c i := fun t ht => (mem_side.1 ht).2
  -- a ray of `A` that is only in the base `t`: if `t` meets the pentagon, its third neighbour is a ray of `A`
  have priv : ∀ t ∈ side x c A, ∀ a ∈ A, (∀ s ∈ side x c A, a ∈ s → s = t) → ∀ j, c j ∈ t → ∃ d ∈ A, d ∉ t ∧ ⟪x a, x d⟫_ℝ = 0 := by
    intro t ht a ha hu j hj
    obtain ⟨s, hs, has⟩ := h.in_base hK hc ha
    have hat : a ∈ t := hu s hs has ▸ has
    obtain ⟨d, hd, h1, h2 | ⟨i, rfl⟩⟩ := h.degree hK ha ht hat
    · exact ⟨d, h2, hd, h1⟩
    · have hij : i ≠ j := fun e => hd (e ▸ hj)
      obtain ⟨s, hs, h3, h4, -⟩ := h.contact_base hx hc ha hij h1 ((side_base t ht).isClique hat hj (offA ha j)).2
      exact absurd (hu s hs h3 ▸ h4) hd
  -- the two bases have no common ray
  have disj : ∀ a ∈ U, a ∉ W := by
    intro w hwU hwW
    -- the argument for one of the two bases
    have key : ∀ U W : Finset V, U ≠ W → (∀ t, t ∈ side x c A ↔ t = U ∨ t = W) → w ∈ U → w ∈ W → (∃ j, c j ∈ U) → False := by
      intro U W hUW mF hwU hwW ⟨j, hj⟩
      have hU := side_base U ((mF U).2 (Or.inl rfl))
      have hW := side_base W ((mF W).2 (Or.inr rfl))
      have shared : ∀ a, a ∈ U → a ∈ W → a = w := fun a h1 h2 => SevenApart.triangle_share (SevenApart.noSquare hx) hU hW hUW h1 hwU h2 hwW
      -- no right angle between private members
      have none : ∀ a ∈ U, a ≠ w → ∀ b ∈ W, b ≠ w → ⟪x a, x b⟫_ℝ ≠ 0 := fun a ha haw b hb hbw h' =>
        no_second hx hU (fun h => hbw (shared b h hb)) ha hwU haw (by rwa [real_inner_comm]) (hW.isClique hb hwW hbw).2
      -- a base that meets the pentagon has no private member in `A`
      have pr : ∀ U W : Finset V, (∀ t, t ∈ side x c A ↔ t = U ∨ t = W) → (∀ a, a ∈ U → a ∈ W → a = w) →
          (∀ a ∈ U, a ≠ w → ∀ b ∈ W, b ≠ w → ⟪x a, x b⟫_ℝ ≠ 0) → w ∈ U → (∃ j, c j ∈ U) → ∀ a ∈ U, a ≠ w → ∃ i, a = c i := by
        intro U W mF shared none hwU ⟨j, hj⟩ a haU haw
        rcases inC U ((mF U).2 (Or.inl rfl)) a haU with ha | ha
        swap; · exact ha
        obtain ⟨d, hdA, hdU, h1⟩ := priv U ((mF U).2 (Or.inl rfl)) a ha (fun s hs has => by
          rcases (mF s).1 hs with rfl | rfl
          · rfl
          · exact absurd (shared a haU has) haw) j hj
        obtain ⟨s, hs, hds⟩ := h.in_base hK hc hdA
        rcases (mF s).1 hs with rfl | rfl
        · exact absurd hds hdU
        · exact absurd h1 (none a haU haw d hds (fun e => hdU (e ▸ hwU)))
      have pU := pr U W mF shared none hwU ⟨j, hj⟩
      -- the two other members of `U`
      obtain ⟨u₁, hu₁, w1, -⟩ := SevenApart.third_of hU w w
      obtain ⟨u₂, hu₂, w2, u12⟩ := SevenApart.third_of hU w u₁
      obtain ⟨i₁, rfl⟩ := pU u₁ hu₁ w1.symm
      obtain ⟨i₂, rfl⟩ := pU u₂ hu₂ w2.symm
      have hwA : w ∈ A := by
        obtain ⟨a, ha, hac⟩ := outside hx hc hU
        by_cases e : a = w
        · subst e; exact (inC U ((mF U).2 (Or.inl rfl)) a hwU).resolve_right fun ⟨i, h⟩ => hac i h
        · obtain ⟨i, h⟩ := pU a ha e; exact absurd h (hac i)
      have oU := (hU.isClique hu₁ hu₂ u12).2
      have hne : i₁ ≠ i₂ := fun e => u12 (by rw [e])
      have o1 := (hU.isClique hwU hu₁ w1).2
      have o2 := (hU.isClique hwU hu₂ w2).2
      have cons := two_contacts hx hc (offA hwA) hne o1 o2
      -- the two other members of `W`
      obtain ⟨v₁, hv₁, y1, -⟩ := SevenApart.third_of hW w w
      obtain ⟨v₂, hv₂, y2, v12⟩ := SevenApart.third_of hW w v₁
      have hWA : ∀ b ∈ W, b ≠ w → b ∈ A := by
        intro b hb hbw
        rcases inC W ((mF W).2 (Or.inr rfl)) b hb with h' | ⟨k, rfl⟩
        · exact h'
        · exfalso
          have ob := (hW.isClique hwW hb (Ne.symm hbw)).2
          have k1 : i₁ ≠ k := fun e => hbw (shared _ (e ▸ hu₁) hb)
          have k2 : i₂ ≠ k := fun e => hbw (shared _ (e ▸ hu₂) hb)
          have d : ∀ i j k : Fin 5, (j = i + 1 ∨ i = j + 1) → (k = i + 1 ∨ i = k + 1) → (k = j + 1 ∨ j = k + 1) → False := by decide
          exact d i₁ i₂ k cons (two_contacts hx hc (offA hwA) k1 o1 ob) (two_contacts hx hc (offA hwA) k2 o2 ob)
      -- their contacts are opposite to the edge
      have con : ∀ b ∈ W, b ≠ w → ∃ k, c k ∉ W ∧ ⟪x b, x (c k)⟫_ℝ = 0 ∧ (k ≠ i₁ ∧ k ≠ i₁ + 1 ∧ i₁ ≠ k + 1) ∧ (k ≠ i₂ ∧ k ≠ i₂ + 1 ∧ i₂ ≠ k + 1) := by
        intro b hb hbw
        have hbA := hWA b hb hbw
        obtain ⟨d, hd, h1, h2⟩ := h.degree hK hbA ((mF W).2 (Or.inr rfl)) hb
        rcases h2 with h2 | ⟨k, rfl⟩
        · exfalso
          obtain ⟨s, hs, hds⟩ := h.in_base hK hc h2
          rcases (mF s).1 hs with rfl | rfl
          · exact none d hds (fun e => hd (e ▸ hwW)) b hb hbw (by rwa [real_inner_comm])
          · exact hd hds
        · refine ⟨k, hd, h1, ?_, ?_⟩
          · have := contacts_apart hx hc hW hb hwW hbw (offA hbA) (offA hwA) hd h1 o1
            exact ⟨this.1, this.2.2, this.2.1⟩
          · have := contacts_apart hx hc hW hb hwW hbw (offA hbA) (offA hwA) hd h1 o2
            exact ⟨this.1, this.2.2, this.2.1⟩
      obtain ⟨k₁, n1, a1, b1, c1⟩ := con v₁ hv₁ y1.symm
      obtain ⟨k₂, -, a2, b2, c2⟩ := con v₂ hv₂ y2.symm
      have d : ∀ i j k l : Fin 5, (j = i + 1 ∨ i = j + 1) → (k ≠ i ∧ k ≠ i + 1 ∧ i ≠ k + 1) → (k ≠ j ∧ k ≠ j + 1 ∧ j ≠ k + 1) →
          (l ≠ i ∧ l ≠ i + 1 ∧ i ≠ l + 1) → (l ≠ j ∧ l ≠ j + 1 ∧ j ≠ l + 1) → k = l := by decide +kernel
      exact (contacts_apart hx hc hW hv₁ hv₂ v12 (offA (hWA _ hv₁ y1.symm)) (offA (hWA _ hv₂ y2.symm)) n1 a1 a2).1 (d i₁ i₂ k₁ k₂ cons b1 c1 b2 c2)
    have mF' : ∀ t, t ∈ side x c A ↔ t = W ∨ t = U := fun t => by rw [mF]; tauto
    by_cases hj : ∃ j, c j ∈ U
    · exact key U W hUW mF hwU hwW hj
    by_cases hj' : ∃ j, c j ∈ W
    · exact key W U hUW.symm mF' hwW hwU hj'
    push Not at hj hj'
    have hU := side_base U ((mF U).2 (Or.inl rfl))
    have hW := side_base W ((mF W).2 (Or.inr rfl))
    have shared : ∀ a, a ∈ U → a ∈ W → a = w := fun a h1 h2 => SevenApart.triangle_share (SevenApart.noSquare hx) hU hW hUW h1 hwU h2 hwW
    have UA : ∀ a ∈ U, a ∈ A := fun a ha => (inC U ((mF U).2 (Or.inl rfl)) a ha).resolve_right fun ⟨i, h⟩ => hj i (h ▸ ha)
    -- the private members of `U` have contacts, so `w` has none
    have con : ∀ a ∈ U, a ≠ w → ∃ k, ⟪x a, x (c k)⟫_ℝ = 0 := by
      intro a ha haw
      obtain ⟨d, hd, h1, h2 | ⟨k, rfl⟩⟩ := h.degree hK (UA a ha) ((mF U).2 (Or.inl rfl)) ha
      · exfalso
        obtain ⟨s, hs, hds⟩ := h.in_base hK hc h2
        rcases (mF s).1 hs with rfl | rfl
        · exact hd hds
        · exact no_second hx hU hd ha hwU haw (by rwa [real_inner_comm]) (hW.isClique hds hwW (fun e => hd (e ▸ hwU))).2
      · exact ⟨k, h1⟩
    obtain ⟨f, hf, h'⟩ := free_member hx hc hU fun a ha => offA (UA a ha)
    have fw : f = w := by
      by_contra hne
      obtain ⟨k, hk⟩ := con f hf hne
      exact h' k hk
    subst fw
    obtain ⟨S, hS⟩ := h.other_row hK
    refine disjoint_rows hK h hc ?_ hS
    refine row_add hx hc (hS.indep hc) (noRight_single f) (by rintro _ rfl; exact offA (UA _ hf)) (by rintro _ rfl; exact fun i _ => h' i) fun t ht => ?_
    rcases (mF t).1 ht with rfl | rfl
    · exact Or.inr ⟨f, hwU, rfl⟩
    · exact Or.inr ⟨f, hwW, rfl⟩
  -- at most one right angle between the two bases
  have hU := side_base U ((mF U).2 (Or.inl rfl))
  have hW := side_base W ((mF W).2 (Or.inr rfl))
  have disj' : ∀ a ∈ W, a ∉ U := fun a h1 h2 => disj a h2 h1
  have one : ∀ a ∈ U, ∀ b ∈ W, ∀ a' ∈ U, ∀ b' ∈ W, ⟪x a, x b⟫_ℝ = 0 → ⟪x a', x b'⟫_ℝ = 0 → a = a' ∧ b = b' := by
    intro a ha b hb a' ha' b' hb' h1 h2
    have nab : ∀ {a b}, a ∈ U → b ∈ W → a ≠ b := fun ha hb e => disj _ ha (e ▸ hb)
    by_cases e : a = a'
    · subst e
      refine ⟨rfl, ?_⟩
      by_contra hne
      exact no_second hx hW (disj a ha) hb hb' hne h1 h2
    by_cases e' : b = b'
    · subst e'
      exact (no_second hx hU (disj' b hb) ha ha' e (by rwa [real_inner_comm]) (by rwa [real_inner_comm])).elim
    exact (SevenApart.noSquare hx a a' b' b (nab ha hb') (nab ha' hb) (hU.isClique ha ha' e) ⟨nab ha' hb', h2⟩ (hW.isClique hb' hb (Ne.symm e'))
      ⟨(nab ha hb).symm, by rwa [real_inner_comm]⟩).elim
  -- a base that meets the pentagon has two rays on it, and its third ray has a neighbour in the other base
  have twice : ∀ U W : Finset V, (∀ t, t ∈ side x c A ↔ t = U ∨ t = W) → (∀ a ∈ U, a ∉ W) →
      (∀ a ∈ U, ∀ b ∈ W, ∀ a' ∈ U, ∀ b' ∈ W, ⟪x a, x b⟫_ℝ = 0 → ⟪x a', x b'⟫_ℝ = 0 → a = a' ∧ b = b') → (∃ j, c j ∈ U) →
      ∃ j, ∃ a ∈ A, c j ∈ U ∧ c (j + 1) ∈ U ∧ a ∈ U ∧ (∀ b ∈ U, b = c j ∨ b = c (j + 1) ∨ b = a) ∧ ∃ d ∈ A, d ∈ W ∧ ⟪x a, x d⟫_ℝ = 0 := by
    intro U W mF disj one ⟨j, hj⟩
    have hU := side_base U ((mF U).2 (Or.inl rfl))
    have out : ∀ a ∈ U, a ∈ A → ∃ d ∈ A, d ∈ W ∧ ⟪x a, x d⟫_ℝ = 0 := by
      intro a haU haA
      obtain ⟨d, hdA, hdU, h1⟩ := priv U ((mF U).2 (Or.inl rfl)) a haA (fun s hs has => by
        rcases (mF s).1 hs with rfl | rfl
        · rfl
        · exact absurd has (disj a haU)) j hj
      obtain ⟨s, hs, hds⟩ := h.in_base hK hc hdA
      rcases (mF s).1 hs with rfl | rfl
      · exact absurd hds hdU
      · exact ⟨d, hdA, hds, h1⟩
    obtain ⟨a, haU, hac⟩ := outside hx hc hU
    have haA : a ∈ A := (inC U ((mF U).2 (Or.inl rfl)) a haU).resolve_right fun ⟨i, h⟩ => hac i h
    obtain ⟨b, hbU, b1, b2⟩ := SevenApart.third_of hU a (c j)
    obtain ⟨d, hd⟩ := out a haU haA
    rcases inC U ((mF U).2 (Or.inl rfl)) b hbU with hbA | ⟨k, rfl⟩
    · obtain ⟨d', hd'⟩ := out b hbU hbA
      exact absurd (one a haU d hd.2.1 b hbU d' hd'.2.1 hd.2.2 hd'.2.2).1 b1
    have hjk : j ≠ k := fun e => b2 (by rw [e])
    have all : ∀ q ∈ U, q = c j ∨ q = c k ∨ q = a := by
      have hs : ({c j, c k, a} : Finset V) ⊆ U := by
        intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> assumption
      have := Finset.eq_of_subset_of_card_le hs (by rw [hU.card_eq, Finset.card_eq_three.2 ⟨_, _, _, b2, (hac j).symm, b1.symm, rfl⟩])
      intro q hq; rw [← this] at hq; simpa using hq
    rcases two_contacts hx hc hac hjk (hU.isClique haU hj (hac j)).2 (hU.isClique haU hbU b1).2 with rfl | rfl
    · exact ⟨j, a, haA, hj, hbU, haU, all, d, hd⟩
    · exact ⟨k, a, haA, hbU, hj, haU, fun q hq => by rcases all q hq with h | h | h <;> tauto, d, hd⟩
  -- one of the two bases misses the pentagon
  have fin : ∀ U W : Finset V, (∀ t, t ∈ side x c A ↔ t = U ∨ t = W) → (∀ a ∈ U, a ∉ W) →
      (∀ a ∈ U, ∀ b ∈ W, ∀ a' ∈ U, ∀ b' ∈ W, ⟪x a, x b⟫_ℝ = 0 → ⟪x a', x b'⟫_ℝ = 0 → a = a' ∧ b = b') → (∀ j, c j ∉ W) →
      ∃ i U W u w p q, SmallSide x c A i U W u w p q := by
    intro U W mF disj one miss
    have hW := side_base W ((mF W).2 (Or.inr rfl))
    have WA : ∀ a ∈ W, a ∈ A := fun a ha => (inC W ((mF W).2 (Or.inr rfl)) a ha).resolve_right fun ⟨i, h⟩ => miss i (h ▸ ha)
    have nb : ∀ a ∈ W, (∃ k, ⟪x a, x (c k)⟫_ℝ = 0) ∨ ∃ u ∈ U, ⟪x u, x a⟫_ℝ = 0 := by
      intro a ha
      obtain ⟨d, hd, h1, h2 | ⟨k, rfl⟩⟩ := h.degree hK (WA a ha) ((mF W).2 (Or.inr rfl)) ha
      · obtain ⟨s, hs, hds⟩ := h.in_base hK hc h2
        rcases (mF s).1 hs with rfl | rfl
        · exact Or.inr ⟨d, hds, by rwa [real_inner_comm]⟩
        · exact absurd hds hd
      · exact Or.inl ⟨k, h1⟩
    obtain ⟨w, hwW, hw⟩ := free_member hx hc hW fun a ha => offA (WA a ha)
    obtain ⟨u, huU, huw⟩ := (nb w hwW).resolve_left fun ⟨k, h⟩ => hw k h
    have only : ∀ a ∈ U, ∀ b ∈ W, ⟪x a, x b⟫_ℝ = 0 → a = u ∧ b = w := fun a ha b hb h' => one a ha b hb u huU w hwW h' huw
    have uniq : ∀ a ∈ W, ∀ j k, ⟪x a, x (c j)⟫_ℝ = 0 → ⟪x a, x (c k)⟫_ℝ = 0 → k = j := by
      intro a ha j k h1 h2
      by_contra hne
      obtain ⟨s, hs, h3, h4, -⟩ := h.contact_base hx hc (WA a ha) (Ne.symm hne) h1 h2
      rcases (mF s).1 hs with rfl | rfl
      · exact disj a h3 ha
      · exact miss _ h4
    obtain ⟨p, hpW, wp, -⟩ := SevenApart.third_of hW w w
    obtain ⟨q, hqW, wq, pq⟩ := SevenApart.third_of hW w p
    obtain ⟨j, hj⟩ := (nb p hpW).resolve_right fun ⟨a, ha, h'⟩ => wp (only a ha p hpW h').2.symm
    obtain ⟨k, hk⟩ := (nb q hqW).resolve_right fun ⟨a, ha, h'⟩ => wq (only a ha q hqW h').2.symm
    have hjk := contacts_apart hx hc hW hpW hqW pq (offA (WA p hpW)) (offA (WA q hqW)) (miss j) hj hk
    have all : ∀ a, a ∈ W ↔ a = w ∨ a = p ∨ a = q := by
      have hs : ({w, p, q} : Finset V) ⊆ W := by
        intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> assumption
      have := Finset.eq_of_subset_of_card_le hs (by rw [hW.card_eq, Finset.card_eq_three.2 ⟨_, _, _, wp, wq, pq, rfl⟩])
      intro a; rw [← this]; simp
    have meet : (∀ a ∈ U, a ∈ A) ∨ ∃ j, ∃ a ∈ A, c j ∈ U ∧ c (j + 1) ∈ U ∧ a ∈ U ∧ ∀ b ∈ U, b = c j ∨ b = c (j + 1) ∨ b = a := by
      by_cases hm : ∃ j, c j ∈ U
      · obtain ⟨j, a, ha, h1, h2, h3, h4, -⟩ := twice U W mF disj one hm
        exact Or.inr ⟨j, a, ha, h1, h2, h3, h4⟩
      · push Not at hm
        exact Or.inl fun a ha => (inC U ((mF U).2 (Or.inl rfl)) a ha).resolve_right fun ⟨i, h⟩ => hm i (h ▸ ha)
    rcases five j k with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hjk.1
    · exact absurd rfl hjk.2.1
    · exact ⟨j, U, W, u, w, p, q, ⟨mF, disj, huU, huw, only, all, wp, wq, pq, WA, hw, fun i => ⟨fun h' => uniq p hpW _ _ hj h', fun e => e ▸ hj⟩,
        fun i => ⟨fun h' => uniq q hqW _ _ hk h', fun e => e ▸ hk⟩, meet⟩⟩
    · exact ⟨j + 3, U, W, u, w, q, p, ⟨mF, disj, huU, huw, only, fun a => by rw [all]; tauto, wq, wp, pq.symm, WA, hw,
        fun i => ⟨fun h' => uniq q hqW _ _ hk h', fun e => e ▸ hk⟩, fun i => by rw [i32]; exact ⟨fun h' => uniq p hpW _ _ hj h', fun e => e ▸ hj⟩, meet⟩⟩
    · exact absurd (i41 j).symm hjk.2.2
  by_cases mW : ∃ j, c j ∈ W
  swap
  · exact fin U W mF disj one (not_exists.1 mW)
  have mF' : ∀ t, t ∈ side x c A ↔ t = W ∨ t = U := fun t => by rw [mF]; tauto
  have one' : ∀ a ∈ W, ∀ b ∈ U, ∀ a' ∈ W, ∀ b' ∈ U, ⟪x a, x b⟫_ℝ = 0 → ⟪x a', x b'⟫_ℝ = 0 → a = a' ∧ b = b' := fun a ha b hb a' ha' b' hb' h1 h2 =>
    (one b hb a ha b' hb' a' ha' (by rwa [real_inner_comm]) (by rwa [real_inner_comm])).symm
  by_cases mU : ∃ j, c j ∈ U
  swap
  · exact fin W U mF' disj' one' (not_exists.1 mU)
  -- both bases complete edges of the pentagon
  exfalso
  obtain ⟨j, a, haA, j1, j2, haU, allU, d, hdA, hdW, h1⟩ := twice U W mF disj one mU
  obtain ⟨k, b, hbA, k1, k2, hbW, allW, -⟩ := twice W U mF' disj' one' mW
  obtain rfl : d = b := by
    rcases allW d hdW with h | h | h
    · exact absurd h (offA hdA _)
    · exact absurd h (offA hdA _)
    · exact h
  have ne : ∀ {j k}, c j ∈ U → c k ∈ W → j ≠ k := fun h1 h2 e => disj _ h1 (e ▸ h2)
  have dd : ∀ j k : Fin 5, j ≠ k → j ≠ k + 1 → j + 1 ≠ k → j + 1 ≠ k + 1 → k = j + 1 + 1 ∨ j = k + 1 + 1 := by decide
  have ab : a ≠ d := fun e => disj a haU (e ▸ hdW)
  have fin' : ∀ j k, c j ∈ U → c k ∈ W → ⟪x (c j), x (c k)⟫_ℝ = 0 → False := fun j k h2 h3 h4 =>
    SevenApart.noSquare hx a (c j) (c k) d (offA haA _) (offA hdA _).symm (hU.isClique haU h2 (offA haA _)) ⟨hc.ne (ne h2 h3), h4⟩
      (hW.isClique h3 hdW (offA hdA _).symm) ⟨ab.symm, by rwa [real_inner_comm]⟩
  rcases dd j k (ne j1 k1) (ne j1 k2) (ne j2 k1) (ne j2 k2) with e | e
  · exact fin' (j + 1) k j2 k1 (by rw [e]; exact hc.orth _)
  · exact fin' j (k + 1) j1 k2 (by rw [e, real_inner_comm]; exact hc.orth _)

end PentagonCut
