import AnyDeletion.Eleven

/-!
# The closure has at least twelve rays, seen from inside (064j sections 1 to 4 together)
-/

open scoped InnerProductSpace
open TriangleRules CosineField OneFailure SignField

namespace AnyDeletion

variable {V : Type} {x : V → E} {T : Set V} {v : V} {F : Fin 3 → V}

theorem Pair.swap {s y z : V} (P : Pair x T F s y z) : Pair x T F s z y := ⟨P.mem, Base.swap P.base, P.right, P.left⟩

/-- The leaves of a pair in either order. -/
theorem Pair.turn {s y z : V} (P : Pair x T F s y z) (b : Bool) : Pair x T F s (cond b y z) (cond (!b) y z) := by cases b; exacts [P.swap, P]

/-- With at most eleven rays: four in `T`, the three axes, and four interior rays `W`, the leaves of three pairs. -/
theorem Inside.eleven [Fintype V] (h : Inside x T v) (o : IsOneFailure (orthGraph x) T F) (e : F 0 = v) (lt : Fintype.card V < 12) :
    ∃ (D : V) (s y z : Fin 3 → V) (W : Finset V), Setting x T v F D s ∧ (∀ i, Pair x T F (s i) (y i) (z i)) ∧ W.card = 4 ∧ (∀ w, w ∈ W ↔ ∃ i, w = y i ∨ w = z i) ∧
      Covers x T F (fun w => w ∈ W) := by
  classical
  choose s y z bl P using inside_pair h o e
  have inj : Function.Injective s := fun i j e => by
    by_contra hij
    exact blocker_one h.sq o (P i).mem hij (bl i) (e ▸ bl j)
  obtain ⟨D, DT, nD⟩ := fourth h o e (u := s) fun i => ⟨(P i).mem, bl i⟩
  let T' : Finset V := insert D (Finset.univ.image s)
  let A : Finset V := Finset.univ.image F
  let W : Finset V := (Finset.univ.image y) ∪ (Finset.univ.image z)
  have Fi : Function.Injective F := fun i j e => by by_contra ij; exact (o.base i j ij).ne e
  have cT : T'.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ inj]
    · simp
    · intro k; obtain ⟨i, -, k⟩ := Finset.mem_image.1 k; exact nD i k.symm
  have cA : A.card = 3 := by rw [Finset.card_image_of_injective _ Fi]; simp
  have mT : ∀ t ∈ T', t ∈ T := fun t ht => by
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact DT
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht; exact (P i).mem
  have mW : ∀ w ∈ W, w ∉ T ∧ Interior (orthGraph x) F w := fun w hw => by
    rcases Finset.mem_union.1 hw with k | k <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 k
    exacts [(P i).left, (P i).right]
  have yW : ∀ i, y i ∈ W := fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have zW : ∀ i, z i ∈ W := fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have cW : 4 ≤ W.card := four_leaves h o inj P (fun i => ⟨yW i, zW i⟩) mW
  have d1 : Disjoint T' A := Finset.disjoint_left.2 fun t ht ha => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha; exact o.out i (mT _ ht)
  have d2 : Disjoint (T' ∪ A) W := Finset.disjoint_left.2 fun t ht hw => by
    rcases Finset.mem_union.1 ht with k | k
    · exact (mW t hw).1 (mT t k)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 k; exact ((mW _ hw).2 i).1 rfl
  have cU : ((T' ∪ A) ∪ W).card = 7 + W.card := by rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, cT, cA]
  have le := Finset.card_le_univ ((T' ∪ A) ∪ W)
  have cW4 : W.card = 4 := by omega
  have full : (T' ∪ A) ∪ W = Finset.univ := Finset.eq_univ_of_card _ (by omega)
  have cov : ∀ w, w ∈ T' ∨ (∃ i, w = F i) ∨ w ∈ W := fun w => by
    have : w ∈ (T' ∪ A) ∪ W := full ▸ Finset.mem_univ w
    rcases Finset.mem_union.1 this with k | k
    · rcases Finset.mem_union.1 k with k | k
      · exact Or.inl k
      · obtain ⟨i, -, k⟩ := Finset.mem_image.1 k; exact Or.inr (Or.inl ⟨i, k.symm⟩)
    · exact Or.inr (Or.inr k)
  have Z : Setting x T v F D s := ⟨h, o, e, bl, fun i => (P i).mem, DT, nD, fun t ht => by
    rcases cov t with k | ⟨i, rfl⟩ | k
    · rcases Finset.mem_insert.1 k with k | k
      · exact Or.inl k
      · obtain ⟨i, -, k⟩ := Finset.mem_image.1 k; exact Or.inr ⟨i, k.symm⟩
    · exact absurd ht (o.out i)
    · exact absurd ht (mW t k).1⟩
  refine ⟨D, s, y, z, W, Z, P, cW4, fun w => ⟨fun hw => ?_, ?_⟩, fun w => (cov w).imp (mT w) id, mW⟩
  · rcases Finset.mem_union.1 hw with k | k <;> obtain ⟨i, -, k⟩ := Finset.mem_image.1 k
    exacts [⟨i, Or.inl k.symm⟩, ⟨i, Or.inr k.symm⟩]
  · rintro ⟨i, rfl | rfl⟩; exacts [yW i, zW i]

section
variable {D : V} {s y z : Fin 3 → V} {W : Finset V} (Z : Setting x T v F D s) (P : ∀ i, Pair x T F (s i) (y i) (z i)) (cW : W.card = 4) (iW : ∀ w, w ∈ W ↔ ∃ i, w = y i ∨ w = z i)
  (hW : Covers x T F fun w => w ∈ W)

include cW hW in
/-- Four different members of `W` are all of it. -/
theorem allW {a b c d : V} (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W) (hd : d ∈ W) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    Covers x T F fun w => w = a ∨ w = b ∨ w = c ∨ w = d := by
  classical
  have : ({a, b, c, d} : Finset V) = W := Finset.eq_of_subset_of_card_le (fun w hw => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl | rfl <;> assumption) (by
    rw [cW, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair cd] <;> simp [ab, ac, ad, bc, bd])
  have mem : ∀ w, (w = a ∨ w = b ∨ w = c ∨ w = d) ↔ w ∈ W := fun w => by rw [← this]; simp
  exact ⟨fun w => (hW.1 w).imp_right (Or.imp_right (mem w).2), fun w hw => hW.2 w ((mem w).1 hw)⟩

include Z in
/-- Two pairs have at most one common leaf. -/
theorem Setting.ne2 {i j : Fin 3} {a b : V} (ij : i ≠ j) (p : Pair x T F (s i) a b) (q : Pair x T F (s j) a b) : False :=
  ij (Z.inj (apex Z.ins.sq p.base.2.2 p.base.1 p.base.2.1 q.base.1 q.base.2.1))

theorem split_leaf (p : Bool) (a b : V) : (a = cond p a b ∨ a = cond (!p) a b) ∧ (b = cond p a b ∨ b = cond (!p) a b) := by cases p <;> simp

include iW in
theorem leaf_mem (p : Bool) (i : Fin 3) : cond p (y i) (z i) ∈ W := (iW _).2 ⟨i, by cases p; exacts [Or.inr rfl, Or.inl rfl]⟩

include Z P cW iW hW in
/-- Three pairs that meet one after the other. -/
theorem Setting.not_path (i j k : Fin 3) (ix : i ≠ j ∧ i ≠ k ∧ j ≠ k) (p q r : Bool) (e1 : cond p (y i) (z i) = cond q (y j) (z j)) (e2 : cond (!q) (y j) (z j) = cond r (y k) (z k)) : False := by
  classical
  have p1 := (P i).turn (!p); have p2 := (P j).turn q; have p3 := (P k).turn r
  rw [Bool.not_not, e1] at p1
  rw [← e2] at p3
  have m1 := leaf_mem iW (!p) i; have m2 := leaf_mem iW q j; have m3 := leaf_mem iW (!q) j; have m4 := leaf_mem iW (!r) k
  have s1 := split_leaf p (y i) (z i); have s2 := split_leaf q (y j) (z j); have s3 := split_leaf r (y k) (z k)
  rw [e1] at s1; rw [← e2] at s3
  have tr : ∀ l, l = i ∨ l = j ∨ l = k := fun l => by omega
  generalize cond (!p) (y i) (z i) = w1 at *
  generalize cond q (y j) (z j) = w2 at *
  generalize cond (!q) (y j) (z j) = w3 at *
  generalize cond (!r) (y k) (z k) = w4 at *
  have n13 : w1 ≠ w3 := fun e => by rw [e] at p1; exact Z.ne2 ix.1 p1.swap p2
  have n24 : w2 ≠ w4 := fun e => by rw [← e] at p3; exact Z.ne2 ix.2.2 p2 p3.swap
  have n14 : w1 ≠ w4 := fun e => by
    have go : ∀ {l : Fin 3} {a b : V}, (y l = a ∨ y l = b) ∧ (z l = a ∨ z l = b) → a ∈ ({w1, w2, w3} : Finset V) → b ∈ ({w1, w2, w3} : Finset V) →
        y l ∈ ({w1, w2, w3} : Finset V) ∧ z l ∈ ({w1, w2, w3} : Finset V) := fun {l a b} h ha hb =>
      ⟨h.1.elim (fun k => k ▸ ha) (fun k => k ▸ hb), h.2.elim (fun k => k ▸ ha) (fun k => k ▸ hb)⟩
    rw [← e] at s3
    have i1 : w1 ∈ ({w1, w2, w3} : Finset V) := by simp
    have i2 : w2 ∈ ({w1, w2, w3} : Finset V) := by simp
    have i3 : w3 ∈ ({w1, w2, w3} : Finset V) := by simp
    have := four_leaves Z.ins Z.one Z.inj P (U := {w1, w2, w3}) (fun l => by
      rcases tr l with rfl | rfl | rfl
      exacts [go s1 i2 i1, go s2 i2 i3, go s3 i3 i1]) (fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl <;> exact hW.2 _ (by assumption))
    have := Finset.card_le_three (a := w1) (b := w2) (c := w3)
    omega
  exact Z.no_path (allW cW hW m1 m2 m3 m4 p1.base.2.2.ne n13 n14 p2.base.2.2.ne n24 p3.base.2.2.ne) ix p1 p2 p3 n13 n14 n24

include Z P cW iW hW in
/-- Three pairs with a common leaf. -/
theorem Setting.not_star (p q r : Bool) (k1 : cond p (y 0) (z 0) = cond q (y 1) (z 1)) (k2 : cond q (y 1) (z 1) = cond r (y 2) (z 2)) : False := by
  have p0 := (P 0).turn (!p); have p1 := (P 1).turn (!q); have p2 := (P 2).turn (!r)
  rw [Bool.not_not] at p0 p1 p2
  rw [k1] at p0; rw [← k2] at p2
  have n01 : cond (!p) (y 0) (z 0) ≠ cond (!q) (y 1) (z 1) := fun e => by rw [e] at p0; exact Z.ne2 (by decide) p0 p1
  have n02 : cond (!p) (y 0) (z 0) ≠ cond (!r) (y 2) (z 2) := fun e => by rw [e] at p0; exact Z.ne2 (by decide) p0 p2
  have n12 : cond (!q) (y 1) (z 1) ≠ cond (!r) (y 2) (z 2) := fun e => by rw [e] at p1; exact Z.ne2 (by decide) p1 p2
  exact Z.no_star (allW cW hW (leaf_mem iW q 1) (leaf_mem iW (!p) 0) (leaf_mem iW (!q) 1) (leaf_mem iW (!r) 2) p0.base.2.2.ne.symm p1.base.2.2.ne.symm p2.base.2.2.ne.symm n01 n02 n12) p0 p1 p2 n01

include Z P cW iW hW in
theorem Setting.absurd : False := by
  have φ := W.equivFinOfCardEq cW
  have φc : ∀ (p : Bool) i, cond p (φ ⟨y i, leaf_mem iW true i⟩) (φ ⟨z i, leaf_mem iW false i⟩) = φ ⟨cond p (y i) (z i), leaf_mem iW p i⟩ := fun p i => by cases p <;> rfl
  have φi : ∀ {a b : V} (ha : a ∈ W) (hb : b ∈ W), φ ⟨a, ha⟩ = φ ⟨b, hb⟩ → a = b := fun ha hb e => congrArg Subtype.val (φ.injective e)
  have ceq : ∀ {p q : Bool} {i j}, cond p (φ ⟨y i, leaf_mem iW true i⟩) (φ ⟨z i, leaf_mem iW false i⟩) = cond q (φ ⟨y j, leaf_mem iW true j⟩) (φ ⟨z j, leaf_mem iW false j⟩) →
      cond p (y i) (z i) = cond q (y j) (z j) := fun {p q i j} e => by rw [φc, φc] at e; exact φi _ _ e
  have nyz : ∀ i, y i ≠ z i := fun i => (P i).base.2.2.ne
  have nn : ∀ i j, i ≠ j → ¬(φ ⟨y i, leaf_mem iW true i⟩ = φ ⟨y j, leaf_mem iW true j⟩ ∧ φ ⟨z i, leaf_mem iW false i⟩ = φ ⟨z j, leaf_mem iW false j⟩) ∧
      ¬(φ ⟨y i, leaf_mem iW true i⟩ = φ ⟨z j, leaf_mem iW false j⟩ ∧ φ ⟨z i, leaf_mem iW false i⟩ = φ ⟨y j, leaf_mem iW true j⟩) := fun i j ij => by
    refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_⟩
    · have a := φi _ _ a; have b := φi _ _ b; have p := P i; rw [a, b] at p; exact Z.ne2 ij p (P j)
    · have a := φi _ _ a; have b := φi _ _ b; have p := P i; rw [a, b] at p; exact Z.ne2 ij p (P j).swap
  have three : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  obtain ⟨p, q, r, k⟩ := star_or_path _ _ _ _ _ _
    (fun e => nyz 0 (φi _ _ e)) (fun e => nyz 1 (φi _ _ e)) (fun e => nyz 2 (φi _ _ e)) (fun w => by
      obtain ⟨⟨u, hu⟩, rfl⟩ := φ.surjective w
      obtain ⟨i, k⟩ := (iW u).1 hu
      rcases three i with rfl | rfl | rfl <;> rcases k with rfl | rfl <;> simp)
    (nn 0 1 (by decide)).1 (nn 0 1 (by decide)).2 (nn 0 2 (by decide)).1 (nn 0 2 (by decide)).2 (nn 1 2 (by decide)).1 (nn 1 2 (by decide)).2
  rcases k with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
  · exact Z.not_star P cW iW hW p q r (ceq k1) (ceq k2)
  · exact Z.not_path P cW iW hW 0 1 2 (by decide) p q r (ceq k1) (ceq k2)
  · exact Z.not_path P cW iW hW 1 0 2 (by decide) p q r (ceq k1) (ceq k2)
  · exact Z.not_path P cW iW hW 0 2 1 (by decide) p q r (ceq k1) (ceq k2)

end

/-- **One missed base: at least twelve rays.** -/
theorem Inside.twelve_of_one [Fintype V] (h : Inside x T v) (o : IsOneFailure (orthGraph x) T F) (e : F 0 = v) : 12 ≤ Fintype.card V := by
  by_contra lt
  obtain ⟨D, s, y, z, W, Z, P, cW, iW, hW⟩ := h.eleven o e (not_le.1 lt)
  exact Z.absurd P cW iW hW

/-- **The theorem from inside.** -/
theorem Inside.twelve [Fintype V] (h : Inside x T v) : 12 ≤ Fintype.card V := by
  rcases h.one_or_twelve with k | ⟨F, e, o⟩
  exacts [k, h.twelve_of_one o e]

end AnyDeletion
