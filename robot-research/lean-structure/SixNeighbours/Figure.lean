import SixNeighbours.Coordinates

/-! Section 1: the first shape with a fifth horizontal `s`, in coordinates. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches FifthNeighbour

set_option linter.unusedSectionVars false

namespace SixNeighbours

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E}

/-- **The five bases when the repeated rays occur together, with five horizontals.**  `h ⟂ h'` and `k ⟂ k'` are the primary horizontals, `s` is
the unpaired one.  `X i` has a slope of length `1 / A i` in direction `90° i`, `Y j` a slope in direction `90° j + δ`; `D` is the cotangent of
`δ`, in the text `1 / H`.  The bases are `X 0, Y 2, I` and `X i, Y (i+1), O i`; the repeated rays are `X 0` and `Y 2`.  In the text
`A 0 = A`, `A 1 = H A`, `A 2 = B A`, `A 3 = G A`. -/
structure Fig (x : V → E) (T : Finset (Finset V)) (p a b : E) (h h' k k' s : V) (X Y O : ZMod 4 → V) (I : V) (A : ZMod 4 → ℝ) (D : ℝ) :
    Prop where
  ax : Axes p a b
  hor : Horizontal x p h ∧ Horizontal x p h' ∧ Horizontal x p k ∧ Horizontal x p k'
  hs : Horizontal x p s
  mate : Orth x h h' ∧ Orth x k k'
  cross : ¬Orth x h k ∧ ¬Orth x h k' ∧ ¬Orth x h' k ∧ ¬Orth x h' k'
  alone : ∀ g, Horizontal x p g → ¬Orth x s g
  only : ∀ g, Horizontal x p g → g = h ∨ g = h' ∨ g = k ∨ g = k' ∨ g = s
  footX : Orth x h (X 0) ∧ Orth x h (X 2) ∧ Orth x h' (X 1) ∧ Orth x h' (X 3)
  footY : Orth x k (Y 0) ∧ Orth x k (Y 2) ∧ Orth x k' (Y 1) ∧ Orth x k' (Y 3)
  D0 : 0 < D
  A0 : ∀ i, 0 < A i
  top : A 1 * D = A 0
  acX : ∀ i, Active x p (X i)
  acY : ∀ i, Active x p (Y i)
  acO : ∀ i, Active x p (O i)
  acI : Active x p I
  sX : ∀ i, slope p a b (x (X i)) = rot i (1 / A i, 0)
  sY : ∀ i, slope p a b (x (Y (i + 1))) = rot (i + 1) (A i * D, A i)
  sO : ∀ i, slope p a b (x (O i)) = rot i (-A i, -((A i + 1 / A i) / D))
  sI : slope p a b (x I) = (-A 0, D * (A 0 + 1 / A 0))
  /-- the third members have no horizontal neighbour, except possibly `s` -/
  freeO : ∀ i g, Horizontal x p g → Orth x g (O i) → g = s
  freeI : ∀ g, Horizontal x p g → Orth x g I → g = s
  bases : ∀ t ∈ untouched x T p, t = {X 0, Y 2, I} ∨ t = {X 0, Y 1, O 0} ∨ t = {X 1, Y 2, O 1} ∨ t = {X 2, Y 3, O 2} ∨ t = {X 3, Y 0, O 3}
  memI : ({X 0, Y 2, I} : Finset V) ∈ untouched x T p
  memO : ∀ i, ({X i, Y (i + 1), O i} : Finset V) ∈ untouched x T p

/-- In the second shape no base has two different rays that occur twice and have a horizontal neighbour. -/
theorem apart_out {h h' k k' : V} {X Y I O : ZMod 4 → V} {A g : ZMod 4 → ℝ} {D : ℝ} (C : Conf x T p a b h h' k k' X Y A g D)
    (S : Apart x T p X Y I O) {t : Finset V} (ht : t ∈ untouched x T p) {u w : V} (n : u ≠ w) (hu : u ∈ t) (hw : w ∈ t)
    (mu : mult x T p u = 2) (mw : mult x T p w = 2) (lu : ¬Lonely x p u) (lw : ¬Lonely x p w) : False := by
  obtain ⟨i0, o0, i1, o2, o3, all⟩ := S
  -- which `X i`, `Y j` occur twice
  have tx : ∀ i, mult x T p (X i) = 2 → i = 0 := by
    intro i e; by_contra c; rw [C.once i c] at e; omega
  have two : ∀ j, mult x T p (Y j) = 2 → ∃ t ∈ untouched x T p, ∃ t' ∈ untouched x T p, t ≠ t' ∧ Y j ∈ t ∧ Y j ∈ t' := by
    intro j e
    obtain ⟨t, t', n, e⟩ := Finset.card_eq_two.1 e
    have ht := Finset.mem_filter.1 (e ▸ (by simp : t ∈ ({t, t'} : Finset _)))
    have ht' := Finset.mem_filter.1 (e ▸ (by simp : t' ∈ ({t, t'} : Finset _)))
    exact ⟨t, ht.1, t', ht'.1, n, ht.2, ht'.2⟩
  have idx : ∀ j, ∀ t ∈ untouched x T p, Y j ∈ t → (j = 2 ∧ t = {X 0, Y 2, I 0}) ∨ (j = 1 ∧ t = {X 0, Y 1, O 0}) ∨
      (j = 3 ∧ (t = {X 1, Y 3, I 1} ∨ t = {X 2, Y 3, O 2})) ∨ (j = 0 ∧ t = {X 3, Y 0, O 3}) := by
    intro j t ht hj
    rcases all t ht with e | e | e | e | e
    · exact Or.inl ⟨C.oneY t ht _ _ hj (by rw [e]; simp), e⟩
    · exact Or.inr (Or.inl ⟨C.oneY t ht _ _ hj (by rw [e]; simp), e⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨C.oneY t ht _ _ hj (by rw [e]; simp), Or.inl e⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨C.oneY t ht _ _ hj (by rw [e]; simp), Or.inr e⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨C.oneY t ht _ _ hj (by rw [e]; simp), e⟩))
  have ty : ∀ j, mult x T p (Y j) = 2 → j = 3 := by
    intro j e
    obtain ⟨t, ht, t', ht', n, y, y'⟩ := two j e
    have z : ¬(2 : ZMod 4) = 1 ∧ ¬(2 : ZMod 4) = 0 ∧ ¬(1 : ZMod 4) = 2 ∧ ¬(1 : ZMod 4) = 0 ∧ ¬(0 : ZMod 4) = 2 ∧ ¬(0 : ZMod 4) = 1 := by decide
    obtain ⟨z1, z2, z3, z4, z5, z6⟩ := z
    rcases idx j t ht y with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
    · rcases idx j t' ht' y' with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩
      exacts [absurd (a2.trans b2.symm) n, absurd (a1.symm.trans b1) z1, b1, absurd (a1.symm.trans b1) z2]
    · rcases idx j t' ht' y' with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩
      exacts [absurd (a1.symm.trans b1) z3, absurd (a2.trans b2.symm) n, b1, absurd (a1.symm.trans b1) z4]
    · exact a1
    · rcases idx j t' ht' y' with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩
      exacts [absurd (a1.symm.trans b1) z5, absurd (a1.symm.trans b1) z6, b1, absurd (a2.trans b2.symm) n]
  obtain ⟨i, j, z, e, -, -, -, l, -⟩ := C.bases t ht
  have pick : ∀ y ∈ t, ¬Lonely x p y → mult x T p y = 2 → (y = X i ∧ i = 0) ∨ y = Y j ∧ j = 3 := by
    intro y hy ly my
    rw [e] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact Or.inl ⟨rfl, tx _ my⟩
    · exact Or.inr ⟨rfl, ty _ my⟩
    · exact absurd l ly
  have both : i = 0 ∧ j = 3 := by
    rcases pick u hu lu mu with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases pick w hw lw mw with ⟨b1, b2⟩ | ⟨b1, b2⟩
    exacts [absurd (a1.trans b1.symm) n, ⟨a2, b2⟩, ⟨b2, a2⟩, absurd (a1.trans b1.symm) n]
  obtain ⟨rfl, rfl⟩ := both
  have x0 : X 0 ∈ t := by rw [e]; simp
  have y3 : Y 3 ∈ t := by rw [e]; simp
  have z : ¬(3 : ZMod 4) = 2 ∧ ¬(3 : ZMod 4) = 1 ∧ ¬(3 : ZMod 4) = 0 ∧ ¬(0 : ZMod 4) = 1 ∧ ¬(0 : ZMod 4) = 2 := by decide
  rcases idx 3 t ht y3 with ⟨b1, -⟩ | ⟨b1, -⟩ | ⟨-, b2 | b2⟩ | ⟨b1, -⟩
  · exact z.1 b1
  · exact z.2.1 b1
  · exact z.2.2.2.1 (C.oneX t ht 0 1 x0 (by rw [b2]; simp))
  · exact z.2.2.2.2 (C.oneX t ht 0 2 x0 (by rw [b2]; simp))
  · exact z.2.2.1 b1

/-- **Section 1**: five horizontals, one of them, `s`, unpaired; five untouched bases; two rays occur twice and lie in a common base. -/
theorem exists_fig (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (h5 : (untouched x T p).card = 5)
    (hn : (Finset.univ.filter fun h => Horizontal x p h).card ≤ 5) {s : V} (hs : Horizontal x p s)
    (alone : ∀ g, Horizontal x p g → ¬Orth x s g) {u w : V} (n : u ≠ w) (hu : mult x T p u = 2) (hw : mult x T p w = 2)
    {t₀ : Finset V} (ht₀ : t₀ ∈ untouched x T p) (ut : u ∈ t₀) (wt : w ∈ t₀) :
    ∃ a b h h' k k' X Y O I A D, Fig x T p a b h h' k k' s X Y O I A D := by
  have hu3 : mult x T p u + 3 = (untouched x T p).card := by omega
  have hw3 : mult x T p w + 3 = (untouched x T p).card := by omega
  have au := mult_active hx hT (by omega : mult x T p u ≠ 0)
  have aw := mult_active hx hT (by omega : mult x T p w ≠ 0)
  obtain ⟨a, b, AX, q0, r0⟩ := axes_at hp au
  obtain ⟨h, h', y, z, z', hh, hh', m, o1, -, -, -, -, -, dy, dz, dz', only, -⟩ := top_structure hx hT hp hB hu3
  obtain ⟨k, k', -, -, -, hk, hk', m', o1', -, -, -, -, -, -, -, -, -, -⟩ := top_structure hx hT hp hB hw3
  have ng : ¬SameGroup x p u w := by
    intro s
    rcases only w s (by omega) with e | e | e | e
    · exact n e.symm
    all_goals subst e; omega
  have nm : ¬Mates x p h k := fun M => ng ⟨au, aw, Or.inr ⟨h, k, M, o1, o1'⟩⟩
  have hhm : Mates x p h h' := ⟨hh, hh', Or.inr m⟩
  have hkm : Mates x p k k' := ⟨hk, hk', Or.inr m'⟩
  have sh : h ≠ s := fun e => alone h' hh' (e ▸ m)
  have sh' : h' ≠ s := fun e => alone h hh (e ▸ osymm m)
  have sk : k ≠ s := fun e => alone k' hk' (e ▸ m')
  have sk' : k' ≠ s := fun e => alone k hk (e ▸ osymm m')
  have only5 : ∀ g, Horizontal x p g → g = h ∨ g = h' ∨ g = k ∨ g = k' ∨ g = s := by
    have n1 : h ≠ h' := orth_ne hx m
    have n2 : k ≠ k' := orth_ne hx m'
    have n3 : h ≠ k := by rintro rfl; exact nm (Mates.refl hh)
    have n4 : h ≠ k' := by rintro rfl; exact nm hkm.symm
    have n5 : h' ≠ k := by rintro rfl; exact nm hhm
    have n6 : h' ≠ k' := by rintro rfl; exact nm (hhm.trans hx hp hkm.symm)
    have c : ({h, h', k, k', s} : Finset V).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [n1, n3, n4, sh]), Finset.card_insert_of_notMem (by simp [n5, n6, sh']),
        Finset.card_insert_of_notMem (by simp [n2, sk]), Finset.card_pair sk']
    have sub : ({h, h', k, k', s} : Finset V) ⊆ Finset.univ.filter fun h => Horizontal x p h := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> assumption
    have e := Finset.eq_of_subset_of_card_le sub (by rw [c]; exact hn)
    intro g hg
    have : g ∈ ({h, h', k, k', s} : Finset V) := by rw [e]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩
    simpa using this
  obtain ⟨X, X1, X2, X3, X4, X5⟩ := four_of hx hT hp hB AX hu3
  obtain ⟨Y, Y1, Y2, Y3, Y4, Y5⟩ := four_of hx hT hp hB AX hw3
  rw [q0] at X3 X4
  -- the system without `s` and with the untouched bases only
  let ι : {u // u ≠ s} ↪ V := Function.Embedding.subtype _
  let x' : {u // u ≠ s} → E := fun u => x u
  let T' : Finset (Finset {u // u ≠ s}) := Finset.univ.filter fun t => t.map ι ∈ untouched x T p
  have hx' : IsRays x' := ⟨fun u => hx.ne_zero u, fun u w n => hx.not_parallel u w fun e => n (Subtype.ext e)⟩
  have mem' : ∀ {t : Finset {u // u ≠ s}}, t ∈ T' ↔ t.map ι ∈ untouched x T p := by intro t; simp [T']
  have hT' : Bases x' T' := by
    intro t ht
    have b := hT _ (mem_untouched.1 (mem'.1 ht)).1
    refine ⟨fun u hu w hw n => ?_, by rw [← b.2, Finset.card_map]⟩
    have n' : (u : V) ≠ w := fun e => n (Subtype.ext e)
    exact ⟨n, (b.1 (Finset.mem_coe.2 (Finset.mem_map_of_mem ι hu)) (Finset.mem_coe.2 (Finset.mem_map_of_mem ι hw)) n').2⟩
  have unt : ∀ {t : Finset {u // u ≠ s}}, t ∈ untouched x' T' p ↔ t.map ι ∈ untouched x T p := by
    intro t
    refine ⟨fun h => mem'.1 (mem_untouched.1 h).1, fun h => mem_untouched.2 ⟨mem'.2 h, fun u hu => ?_⟩⟩
    exact (mem_untouched.1 h).2 _ (Finset.mem_map_of_mem ι hu)
  have lift : ∀ t ∈ untouched x T p, ∃ t' : Finset {u // u ≠ s}, t'.map ι = t := by
    intro t ht
    refine ⟨t.subtype _, ?_⟩
    rw [Finset.subtype_map]
    refine Finset.filter_true_of_mem fun u hu e => (mem_untouched.1 ht).2 u hu ?_
    rw [e]; exact hs
  have mul : ∀ y : {u // u ≠ s}, mult x' T' p y = mult x T p y := by
    intro y
    unfold mult
    rw [← Finset.card_map (Finset.mapEmbedding ι).toEmbedding]
    congr 1
    ext t
    simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨t', ⟨h1, h2⟩, rfl⟩
      exact ⟨unt.1 h1, Finset.mem_map_of_mem ι h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨t', rfl⟩ := lift t h1
      refine ⟨t', ⟨unt.2 h1, ?_⟩, rfl⟩
      obtain ⟨y', hy', e⟩ := Finset.mem_map.1 h2
      rwa [← Subtype.ext e]
  have act : ∀ {y}, Active x p y → y ≠ s := fun h e => h.1 (e ▸ hs)
  -- groups
  have grp : ∀ {g g' u}, Mates x p g g' → g ≠ s → Horizontal x p g → Active x p u → Orth x g u → ∀ {y}, (sy : SameGroup x p u y) →
      (au : u ≠ s) → (ay : y ≠ s) → SameGroup x' p ⟨u, au⟩ ⟨y, ay⟩ := by
    intro g g' u _ gs hg au o y sy us ys
    obtain ⟨ay, g₁, M, o₁⟩ := (group_eq_around hx hp hg au o y).1 sy
    have g1s : g₁ ≠ s := by
      rcases M.2.2 with e | e
      · exact e ▸ gs
      · rintro rfl; exact alone g hg (osymm e)
    refine ⟨au, ay, Or.inr ⟨⟨g, gs⟩, ⟨g₁, g1s⟩, ⟨M.1, M.2.1, M.2.2.imp (fun e => Subtype.ext e) id⟩, o, o₁⟩⟩
  have aX : ∀ i, Active x p (X i) := fun i => (X1 i).2.1
  have aY : ∀ i, Active x p (Y i) := fun i => (Y1 i).2.1
  obtain ⟨a, b, h, h', k, k', X, Y, A, g, D, C⟩ := conf_of (x := x') (T := T') (p := p) hx' hT' hp AX (h := ⟨h, sh⟩) (h' := ⟨h', sh'⟩)
    (k := ⟨k, sk⟩) (k' := ⟨k', sk'⟩) (u := ⟨u, act au⟩) (w := ⟨w, act aw⟩) hh hh' m hk hk' m'
    (fun M => nm ⟨M.1, M.2.1, M.2.2.imp (fun e => congrArg Subtype.val e) id⟩)
    (fun g hg => by
      rcases only5 g hg with e | e | e | e | e
      exacts [Or.inl (Subtype.ext e), Or.inr (Or.inl (Subtype.ext e)), Or.inr (Or.inr (Or.inl (Subtype.ext e))),
        Or.inr (Or.inr (Or.inr (Subtype.ext e))), absurd e g.2])
    au aw o1 o1' (by
      rintro ⟨-, -, e | ⟨g, g', M, o, o'⟩⟩
      · exact n (congrArg Subtype.val e)
      · exact ng ⟨au, aw, Or.inr ⟨g, g', ⟨M.1, M.2.1, M.2.2.imp (fun e => congrArg Subtype.val e) id⟩, o, o'⟩⟩)
    r0 ((mul _).trans hu) ((mul _).trans hw) (X := fun i => ⟨X i, act (aX i)⟩) (Y := fun i => ⟨Y i, act (aY i)⟩)
    (fun i => grp hhm sh hh au o1 (X1 i) _ _) X2 (Subtype.ext X3) (fun i hi => (mul _).trans (X4 i hi))
    (fun t ht => by
      obtain ⟨i, hi⟩ := X5 _ (unt.1 ht)
      obtain ⟨y, hy, e⟩ := Finset.mem_map.1 hi
      exact ⟨i, by convert hy using 1; exact Subtype.ext e.symm⟩)
    (fun i => grp hkm sk hk aw o1' (Y1 i) _ _) Y2 (Subtype.ext Y3) (fun i hi => (mul _).trans (Y4 i hi))
    (fun t ht => by
      obtain ⟨i, hi⟩ := Y5 _ (unt.1 ht)
      obtain ⟨y, hy, e⟩ := Finset.mem_map.1 hi
      exact ⟨i, by convert hy using 1; exact Subtype.ext e.symm⟩)
  obtain ⟨b, k, k', X, Y, A, g, D, I, O, C, S | S⟩ := C.shapes hx' hT' hp
  swap
  · exfalso
    obtain ⟨t, rfl⟩ := lift t₀ ht₀
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.1 ut
    obtain ⟨w', hw', rfl⟩ := Finset.mem_map.1 wt
    exact apart_out C S (unt.2 ht₀) (fun e => n (congrArg ι e)) hu' hw' ((mul _).trans hu) ((mul _).trans hw)
      (fun l => l ⟨_, sh⟩ hh o1) fun l => l ⟨_, sk⟩ hk o1'
  obtain ⟨i0, o0, o1, o2, o3, all⟩ := S
  have f0 := C.out_slope hp o0
  have f1 := C.out_slope hp o1
  have f2 := C.out_slope hp o2
  have f3 := C.out_slope hp o3
  have fi := C.inn_slope hp i0
  have gi : ∀ i, g (i + 1) = A i := by intro i; rcases four i with rfl | rfl | rfl | rfl; exacts [f0.1, f1.1, f2.1, f3.1]
  have D0 := C.D0
  have hO : ∀ i, Out x' T' p X Y i (O i) := by intro i; rcases four i with rfl | rfl | rfl | rfl <;> assumption
  have ft := C.feet hp
  have lo : ∀ {z : {u // u ≠ s}}, Lonely x' p z → ∀ g, Horizontal x p g → Orth x g z → g = s := by
    intro z l g hg o
    by_contra c
    exact l ⟨g, c⟩ hg o
  refine ⟨a, b, h, h', k, k', fun i => X i, fun i => Y i, fun i => O i, I 0, A, D, C.ax, C.hor, hs, C.mate, C.crossed hp, alone, ?_, ft.1, ft.2, D0, C.A0,
    ?_, C.acX, C.acY, fun i => (hO i).2.2.2.2.2, i0.2.2.2.2.2, C.sX, ?_, ?_, ?_, fun i => lo (hO i).2.2.2.2.1, lo i0.2.2.2.2.1, ?_, ?_, ?_⟩
  · intro g hg
    by_cases c : g = s
    · simp [c]
    · rcases C.only ⟨g, c⟩ hg with e | e | e | e <;> simp [← e]
  · rw [← gi 1]; exact fi.1
  · intro i; rw [← gi i]; exact C.sY (i + 1)
  · intro i
    obtain ⟨-, H, -, e, q⟩ := C.out_slope hp (hO i)
    have : (A i + 1 / A i) / D = H := by rw [← e]; field_simp
    rw [this]; exact q
  · exact fi.2
  · intro t ht
    obtain ⟨t, rfl⟩ := lift t ht
    rcases all t (unt.2 ht) with e | e | e | e | e <;> rw [e] <;> simp [ι]
  · have := unt.1 i0.1
    simpa [ι] using this
  · intro i
    have := unt.1 (hO i).1
    simpa [ι] using this

end SixNeighbours
