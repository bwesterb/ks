import FiveLabels.Core

/-! # Five labels: one in each part (081c, section 2) and what must be joined at label 1 (081c, section 3) -/

namespace FiveLabels

open FiveClasses

variable {V : Type}

/-- Each part has one label: `1, a, c, d, b` for A, B, C, D, W. -/
structure Five {R : V → V → Prop} {l : V → G} {c2 c3 : G} (P : Par8 R l c2 c3) (a c d b : G) : Prop where
  hA : ∀ v, P.A v → l v = 1
  hB : ∀ v, P.B v → l v = a
  hC : ∀ v, P.C v → l v = c
  hD : ∀ v, P.D v → l v = d
  hW : ∀ v, P.W v → l v = b
  exA : ∃ v, P.A v
  exB : ∃ v, P.B v
  exC : ∃ v, P.C v
  exD : ∃ v, P.D v
  exW : ∃ v, P.W v

namespace Par8
variable {R : V → V → Prop} {l : V → G} {c2 c3 : G} (P : Par8 R l c2 c3)
include P

/-- Rays with one label lie in one part. -/
theorem part_eq {v w : V} (h : l v = l w) : P.t v = P.t w ∧ P.e v = P.e w := ⟨P.same _ _ h, P.same8 _ _ h⟩

theorem exA (hn : NoCol R) : ∃ v, P.A v := by
  obtain ⟨u, v, w, uv, uw, vw, tu, tv, tw⟩ := P.exUUU hn
  have := P.uuu8 _ _ _ uv uw vw tu tv tw
  cases h : P.e u
  · cases h' : P.e v
    · exact ⟨w, tw, by rw [this, h, h']; rfl⟩
    · exact ⟨v, tv, h'⟩
  · exact ⟨u, tu, h⟩

/-- **081c, section 2**: with five labels each part has exactly one. -/
theorem five_parts [DecidableEq G] (T : Tight R) (L : Finset G) (hL : ∀ v, l v ∈ L) (h5 : L.card ≤ 5) :
    ∃ a c d b, Five P a c d b := by
  have hn := T.nocol
  obtain ⟨p, hp⟩ := P.exA hn
  obtain ⟨u, v, w, uv, uw, vw, hu, hv, hw, -, -⟩ := P.exWCD hn 0
  -- five rays with different labels carry all labels
  have full : ∀ r, l r ≠ l p → l r ≠ l u → l r ≠ l v → l r ≠ l w → ∀ x, l x = l p ∨ l x = l r ∨ l x = l v ∨ l x = l w ∨ l x = l u := by
    intro r r1 r2 r3 r4 x
    have n : ∀ {x y}, l x = l y → P.t x = P.t y ∧ P.e x = P.e y := fun h => P.part_eq h
    parts
    have e : ({l p, l r, l v, l w, l u} : Finset G) = L := by
      apply Finset.eq_of_subset_of_card_le
      · intro g hg
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact hL _
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · omega
        all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        · intro h; have := n h; grind
        · exact ⟨fun h => by have := n h; grind, fun h => by have := n h; grind⟩
        · exact ⟨r3, r4, r2⟩
        · exact ⟨fun h => r1 h.symm, fun h => by have := n h; grind, fun h => by have := n h; grind,
            fun h => by have := n h; grind⟩
    have := hL x
    rw [← e] at this
    simpa using this
  have ne : ∀ {x y}, ¬(P.t x = P.t y ∧ P.e x = P.e y) → l x ≠ l y := fun h k => h (P.part_eq k)
  by_cases hB : ∃ q, P.B q
  · obtain ⟨q, hq⟩ := hB
    have f := full q (ne (by parts; grind)) (ne (by parts; grind)) (ne (by parts; grind)) (ne (by parts; grind))
    have key : ∀ x y, (P.A x ∧ P.A y) ∨ (P.B x ∧ P.B y) ∨ (P.C x ∧ P.C y) ∨ (P.D x ∧ P.D y) ∨ (P.W x ∧ P.W y) → l x = l y := by
      have sing : ∀ x z, (P.A x ∧ P.A z) ∨ (P.B x ∧ P.B z) ∨ (P.C x ∧ P.C z) ∨ (P.D x ∧ P.D z) ∨ (P.W x ∧ P.W z) →
          (z = p ∨ z = q ∨ z = v ∨ z = w ∨ z = u) → l x = l z := by
        intro x z h hz
        rcases f x with k | k | k | k | k <;> have m := P.part_eq k <;>
          rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | exact k | (exfalso; parts; grind)
      intro x y h
      rcases h with h | h | h | h | h
      · exact (sing x p (Or.inl ⟨h.1, hp⟩) (by simp)).trans (sing y p (Or.inl ⟨h.2, hp⟩) (by simp)).symm
      · exact (sing x q (Or.inr (Or.inl ⟨h.1, hq⟩)) (by simp)).trans (sing y q (Or.inr (Or.inl ⟨h.2, hq⟩)) (by simp)).symm
      · exact (sing x v (Or.inr (Or.inr (Or.inl ⟨h.1, hv⟩))) (by simp)).trans
          (sing y v (Or.inr (Or.inr (Or.inl ⟨h.2, hv⟩))) (by simp)).symm
      · exact (sing x w (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, hw⟩)))) (by simp)).trans
          (sing y w (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, hw⟩)))) (by simp)).symm
      · exact (sing x u (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, hu⟩)))) (by simp)).trans
          (sing y u (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2, hu⟩)))) (by simp)).symm
    -- the A label is 1
    have one : l p = 1 := by
      obtain ⟨r, s, z, rs, rz, sz, tr, ts, tz⟩ := P.exUUU hn
      have k := P.uuu8 _ _ _ rs rz sz tr ts tz
      have m := P.base _ _ _ rs rz sz
      have m' := P.base _ _ _ rz rs (P.symm _ _ sz)
      have m2 := P.base _ _ _ sz (P.symm _ _ rs) (P.symm _ _ rz)
      cases h : P.e r <;> cases h' : P.e s <;> rw [h, h'] at k
      · rw [key r s (Or.inr (Or.inl ⟨⟨tr, h⟩, ts, h'⟩)), self_mul] at m
        rw [m]; exact key p z (Or.inl ⟨hp, tz, k⟩)
      · rw [key r z (Or.inr (Or.inl ⟨⟨tr, h⟩, tz, k⟩)), self_mul] at m'
        rw [m']; exact key p s (Or.inl ⟨hp, ts, h'⟩)
      · rw [key s z (Or.inr (Or.inl ⟨⟨ts, h'⟩, tz, k⟩)), self_mul] at m2
        rw [m2]; exact key p r (Or.inl ⟨hp, tr, h⟩)
      · rw [key r s (Or.inl ⟨⟨tr, h⟩, ts, h'⟩), self_mul] at m
        rw [m]; exact key p z (Or.inl ⟨hp, tz, k⟩)
    exact ⟨l q, l v, l w, l u, fun x h => (key x p (Or.inl ⟨h, hp⟩)).trans one, fun x h => key x q (Or.inr (Or.inl ⟨h, hq⟩)),
      fun x h => key x v (Or.inr (Or.inr (Or.inl ⟨h, hv⟩))), fun x h => key x w (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hw⟩)))),
      fun x h => key x u (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hu⟩)))), ⟨p, hp⟩, ⟨q, hq⟩, ⟨v, hv⟩, ⟨w, hw⟩, ⟨u, hu⟩⟩
  · -- no B ray: D has two labels, but only one product of a W label and a C label
    exfalso
    push Not at hB
    by_cases hD : ∀ r, P.D r → l r = l w
    · obtain ⟨q, -, -, hq, -⟩ := P.edgeBD hn (P.D_indep T fun r s hr hs => (hD r hr).trans (hD s hs).symm) 0
      exact hB q hq
    push Not at hD
    obtain ⟨r, hr, hrw⟩ := hD
    have f := full r (ne (by parts; grind)) (ne (by parts; grind)) (ne (by parts; grind)) hrw
    have fW : ∀ x, P.W x → l x = l u := by
      intro x hx
      rcases f x with k | k | k | k | k <;> have m := P.part_eq k <;> first | exact k | (exfalso; parts; grind)
    have fC : ∀ x, P.C x → l x = l v := by
      intro x hx
      rcases f x with k | k | k | k | k <;> have m := P.part_eq k <;> first | exact k | (exfalso; parts; grind)
    rcases P.baseD T hr with ⟨x, y, xy, xr, yr, hx, hy⟩ | ⟨x, y, -, -, -, hx, -⟩
    · apply hrw
      rw [← P.base _ _ _ xy xr yr, ← P.base _ _ _ uv uw vw, fW x hx, fC y hy]
    · exact hB x hx

end Par8

namespace Five
variable {R : V → V → Prop} {l : V → G} {c2 c3 : G} {P : Par8 R l c2 c3} {a c d b : G} (F : Five P a c d b)
include F

theorem ne {x y : V} (h : ¬(P.t x = P.t y ∧ P.e x = P.e y)) : l x ≠ l y := fun k => h (P.part_eq k)

/-- The five labels are different. -/
theorem distinct : a ≠ 1 ∧ c ≠ 1 ∧ a ≠ c ∧ d ≠ 1 ∧ b ≠ 1 ∧ a ≠ d ∧ a ≠ b ∧ c ≠ d ∧ c ≠ b ∧ d ≠ b := by
  obtain ⟨p, hp⟩ := F.exA; obtain ⟨q, hq⟩ := F.exB; obtain ⟨v, hv⟩ := F.exC; obtain ⟨w, hw⟩ := F.exD; obtain ⟨u, hu⟩ := F.exW
  rw [← F.hB q hq, ← F.hC v hv, ← F.hD w hw, ← F.hW u hu, ← F.hA p hp]
  parts
  refine ⟨F.ne ?_, F.ne ?_, F.ne ?_, F.ne ?_, F.ne ?_, F.ne ?_, F.ne ?_, F.ne ?_, F.ne ?_, F.ne ?_⟩ <;> grind

/-- There is no BDD base. -/
theorem noBDD {u v w : V} (uv : R u v) (uw : R u w) (vw : R v w) (hu : P.B u) (hv : P.D v) (hw : P.D w) : False := by
  have := P.base v w u vw (P.symm _ _ uv) (P.symm _ _ uw)
  rw [F.hD v hv, F.hD w hw, self_mul] at this
  have := P.one8 u this.symm
  parts; grind

/-- **The four types of bases.** -/
theorem types {x y z : V} (xy : R x y) (xz : R x z) (yz : R y z) :
    ∃ u v w, ({u, v, w} : Multiset V) = {x, y, z} ∧ R u v ∧ R u w ∧ R v w ∧
      ((P.A u ∧ P.A v ∧ P.A w) ∨ (P.A u ∧ P.B v ∧ P.B w) ∨ (P.A u ∧ P.C v ∧ P.C w) ∨ (P.W u ∧ P.C v ∧ P.D w)) := by
  obtain ⟨u, v, w, h, uv, uw, vw, k | k | k | k | k⟩ := P.types8 xy xz yz
  · exact ⟨u, v, w, h, uv, uw, vw, Or.inl k⟩
  · exact ⟨u, v, w, h, uv, uw, vw, Or.inr (Or.inl k)⟩
  · exact ⟨u, v, w, h, uv, uw, vw, Or.inr (Or.inr (Or.inl k))⟩
  · exact (F.noBDD uv uw vw k.1 k.2.1 k.2.2).elim
  · exact ⟨u, v, w, h, uv, uw, vw, Or.inr (Or.inr (Or.inr k))⟩

/-- ABB is compulsory. -/
theorem exABB (T : Tight R) : ∃ u v w, R u v ∧ R u w ∧ R v w ∧ P.A u ∧ P.B v ∧ P.B w := by
  obtain ⟨q, hq⟩ := F.exB
  obtain ⟨y, z, qy, qz, yz⟩ := T.base q
  obtain ⟨u, v, w, h, uv, uw, vw, k⟩ := F.types qy qz yz
  have m : q ∈ ({u, v, w} : Multiset V) := by rw [h]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at m
  refine ⟨u, v, w, uv, uw, vw, ?_⟩
  parts
  rcases m with rfl | rfl | rfl <;> grind

/-- ACC is compulsory, and occurs at an index different from any given one. -/
theorem exACC (hn : NoCol R) (i : Fin 3) : ∃ u v w, R u v ∧ R u w ∧ R v w ∧ P.A u ∧ P.C v ∧ P.C w ∧
    P.i u ≠ i ∧ P.i v = P.i u ∧ P.i w = P.i u := by
  obtain ⟨u, v, w, uv, uw, vw, tu, tv, tw, hi⟩ := P.exUVV_ne hn i
  have r1 := P.rule uv; have r2 := P.rule uw
  have nb := F.noBDD uv uw vw
  refine ⟨u, v, w, uv, uw, vw, ?_⟩
  parts
  cases h : P.e u <;> grind

/-- The product rule: `b = c d`. -/
theorem prod (hn : NoCol R) : c * d = b := by
  obtain ⟨u, v, w, uv, uw, vw, hu, hv, hw, -⟩ := P.exWCD hn 0
  rw [← F.hC v hv, ← F.hD w hw, ← F.hW u hu]
  exact P.base _ _ _ vw (P.symm _ _ uv) (P.symm _ _ uw)

/-- **At every index there is a right angle between B and D.** -/
theorem edge (T : Tight R) (i : Fin 3) : ∃ v w, R v w ∧ P.B v ∧ P.D w ∧ P.i v = i ∧ P.i w = i :=
  P.edgeBD T.nocol (P.D_indep T fun v w hv hw => (F.hD v hv).trans (F.hD w hw).symm) i

/-- A right angle between B and D is outside all bases. -/
theorem edge_outside {v w z : V} (vw : R v w) (hv : P.B v) (hw : P.D w) (vz : R v z) (wz : R w z) : False := by
  obtain ⟨x, y, u, h, xy, xu, yu, k⟩ := F.types vw vz wz
  have m : v ∈ ({x, y, u} : Multiset V) := by rw [h]; simp
  have m' : w ∈ ({x, y, u} : Multiset V) := by rw [h]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at m m'
  parts
  rcases m with rfl | rfl | rfl <;> rcases m' with rfl | rfl | rfl <;> grind

/-- `a` is a sum of two squares. -/
theorem sosa (T : Tight R) : P.S a := by
  obtain ⟨u, v, w, uv, -, -, hu, hv, -⟩ := F.exABB T
  rw [← F.hB v hv]; exact P.rep1 _ _ uv (F.hA u hu)

/-- `c` is a sum of two squares. -/
theorem sosc (hn : NoCol R) : P.S c := by
  obtain ⟨u, v, w, uv, -, -, hu, hv, -⟩ := F.exACC hn 0
  rw [← F.hC v hv]; exact P.rep1 _ _ uv (F.hA u hu)

/-! ### Section 3: no label of 1, a, c is isolated at the pivots in A -/

theorem noDD {v w : V} (vw : R v w) (hv : P.D v) (hw : P.D w) : False := by
  obtain ⟨u, hu⟩ := F.exW
  exact P.dw v w u u vw hv.1 hv.2 hu hu (by rw [F.hD v hv, F.hD w hw, self_mul, self_mul])

/-- The label 1 is joined to `a` or `c`. -/
theorem join1 (hn : NoCol R) : ∃ v y z, P.A v ∧ R v y ∧ R v z ∧ P.A y ∧ (P.B z ∨ P.C z) := by
  by_contra h
  push Not at h
  let N : V → Prop := fun v => ∃ y, R v y ∧ P.A y
  have hN : ∀ v w, R v w → P.A w → N v := fun v w a b => ⟨w, a, b⟩
  have hN' : ∀ v z, P.A v → N v → R v z → ¬P.B z ∧ ¬P.C z := fun v z a ⟨y, b, c⟩ d => h v y z a b d c
  refine P.meet8 hn {v | (P.A v ∧ N v ∧ P.i v = 0) ∨ (P.A v ∧ ¬N v) ∨ P.W v} ?_ ?_ ?_ ?_ ?_ ?_
  · rintro v hv w hw vw
    have r := P.rule vw
    have a := hN v w vw; have b := hN w v (P.symm _ _ vw)
    simp only [Set.mem_ofPred_eq] at hv hw
    parts; grind
  · intro u v w uv uw vw hu hv hw
    have a := hN u v uv hv; have b := hN v w vw hw; have d := hN w u (P.symm _ _ uw) hu
    have m := P.idx 0 uv uw vw hu.1 hv.1 hw.1
    simp only [Set.mem_ofPred_eq]
    tauto
  · intro u v w uv uw vw hu hv hw
    exact Or.inl (Or.inr (Or.inl ⟨hu, fun k => (hN' u v hu k uv).1 hv⟩))
  · intro u v w uv uw vw hu hv hw
    exact Or.inl (Or.inr (Or.inl ⟨hu, fun k => (hN' u v hu k uv).2 hv⟩))
  · intro u v w uv uw vw hu hv hw
    exact (F.noBDD uv uw vw hu hv hw).elim
  · intro u v w uv uw vw hu hv hw
    exact Or.inl (Or.inr (Or.inr hu))

/-- The label `c` is joined to 1 or `a`. -/
theorem joinc (hn : NoCol R) : ∃ v y z, P.A v ∧ R v y ∧ R v z ∧ P.C y ∧ (P.A z ∨ P.B z) := by
  by_contra h
  push Not at h
  let N : V → Prop := fun v => ∃ y, R v y ∧ P.C y
  have hN : ∀ v w, R v w → P.C w → N v := fun v w a b => ⟨w, a, b⟩
  have hN' : ∀ v z, P.A v → N v → R v z → ¬P.A z ∧ ¬P.B z := fun v z a ⟨y, b, c⟩ d => h v y z a b d c
  refine P.meet8 hn {v | (P.A v ∧ N v) ∨ (P.t v = 1 ∧ P.i v = 0) ∨ P.W v} ?_ ?_ ?_ ?_ ?_ ?_
  · rintro v hv w hw vw
    have r := P.rule vw
    have a := hN' v w; have b := hN' w v
    have s := P.symm _ _ vw
    simp only [Set.mem_ofPred_eq] at hv hw
    parts; grind
  · intro u v w uv uw vw hu hv hw
    have m := P.idx 0 uv uw vw hu.1 hv.1 hw.1
    simp only [Set.mem_ofPred_eq]
    parts; grind
  · intro u v w uv uw vw hu hv hw
    have m := P.idx 0 uv uw vw hu.1 hv.1 hw.1
    simp only [Set.mem_ofPred_eq]
    parts; grind
  · intro u v w uv uw vw hu hv hw
    exact Or.inl (Or.inl ⟨hu, hN u v uv hv⟩)
  · intro u v w uv uw vw hu hv hw
    exact (F.noBDD uv uw vw hu hv hw).elim
  · intro u v w uv uw vw hu hv hw
    exact Or.inl (Or.inr (Or.inr hu))

/-- The label `a` is joined to 1 or `c`. -/
theorem joina (hn : NoCol R) : ∃ v y z, P.A v ∧ R v y ∧ R v z ∧ P.B y ∧ (P.A z ∨ P.C z) := by
  by_contra h
  push Not at h
  let N : V → Prop := fun v => ∃ y, R v y ∧ P.B y
  have hN : ∀ v w, R v w → P.B w → N v := fun v w a b => ⟨w, a, b⟩
  have hN' : ∀ v z, P.A v → N v → R v z → ¬P.A z ∧ ¬P.C z := fun v z a ⟨y, b, c⟩ d => h v y z a b d c
  refine P.meet8 hn {v | (P.A v ∧ N v) ∨ (P.A v ∧ P.i v = 0) ∨ (P.D v ∧ P.i v = 0) ∨ (P.t v = 2 ∧ P.i v ≠ 0 ∧ P.s v = true)}
    ?_ ?_ ?_ ?_ ?_ ?_
  · rintro v hv w hw vw
    have r := P.rule vw
    have a := hN' v w; have b := hN' w v
    have s := P.symm _ _ vw
    have dd := F.noDD vw
    simp only [Set.mem_ofPred_eq] at hv hw
    parts; grind
  · intro u v w uv uw vw hu hv hw
    have m := P.idx 0 uv uw vw hu.1 hv.1 hw.1
    simp only [Set.mem_ofPred_eq]
    parts; grind
  · intro u v w uv uw vw hu hv hw
    exact Or.inl (Or.inl ⟨hu, hN u v uv hv⟩)
  · intro u v w uv uw vw hu hv hw
    have r := P.rule uv; have r' := P.rule uw; have r2 := P.rule vw
    simp only [Set.mem_ofPred_eq]
    parts; grind
  · intro u v w uv uw vw hu hv hw
    exact (F.noBDD uv uw vw hu hv hw).elim
  · intro u v w uv uw vw hu hv hw
    have r2 := P.rule vw
    simp only [Set.mem_ofPred_eq]
    parts; grind

end Five
end FiveLabels
