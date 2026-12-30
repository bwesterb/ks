import ForcedOne.Avoid
import ForcedOne.Degree

/-! # From the rays without `u` and its mates to all rays (math-model 037b, "The mates of a forced one") -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive

namespace ForcedOne

variable {Y : Type} {y : Y → E} {u : Y}

/-- `u, a, b` is a base: `a` and `b` are mates at `u`. -/
def Mates (y : Y → E) (u a b : Y) : Prop := ⟪y a, y u⟫_ℝ = 0 ∧ ⟪y b, y u⟫_ℝ = 0 ∧ ⟪y a, y b⟫_ℝ = 0

/-- The rays without `u` and the mates at `u`. -/
def Rest (y : Y → E) (u : Y) (w : Y) : Prop := w ≠ u ∧ ∀ b, ¬Mates y u w b

lemma Mates.symm {a b : Y} (h : Mates y u a b) : Mates y u b a := ⟨h.2.1, h.1, symm0 h.2.2⟩

lemma ne_of_orth (hy : IsRays y) {a b : Y} (h : ⟪y a, y b⟫_ℝ = 0) : a ≠ b := by
  rintro rfl; exact hy.ne_zero a (inner_self_eq_zero.1 h)

/-- Two different rays have at most one common perpendicular. -/
lemma perp_eq (hy : IsRays y) {a b v w : Y} (hab : a ≠ b) (h1 : ⟪y v, y a⟫_ℝ = 0) (h2 : ⟪y v, y b⟫_ℝ = 0)
    (h3 : ⟪y w, y a⟫_ℝ = 0) (h4 : ⟪y w, y b⟫_ℝ = 0) : v = w :=
  (not_dir hy.not_parallel (dir_perp' (hy.ne_zero b) (hy.not_parallel b a hab.symm) (hy.ne_zero v)
    (hy.ne_zero w) h1 h2 h3 h4)).symm

lemma Mates.unique (hy : IsRays y) {a b b' : Y} (h : Mates y u a b) (h' : Mates y u a b') : b = b' :=
  perp_eq hy (ne_of_orth hy h.1) (symm0 h.2.2) h.2.1 (symm0 h'.2.2) h'.2.1

/-- A mate with at most three neighbours has at most one outside its base. -/
lemma one_extra [Fintype Y] (hy : IsRays y) {a b z z' : Y} (h : Mates y u a b) (hd : (sides y a).card ≤ 3)
    (z1 : z ≠ u) (z2 : z ≠ b) (z1' : z' ≠ u) (z2' : z' ≠ b) (o : ⟪y a, y z⟫_ℝ = 0) (o' : ⟪y a, y z'⟫_ℝ = 0) :
    z = z' := by
  classical
  by_contra hne
  have hs : ({u, b, z, z'} : Finset Y) ⊆ sides y a := by
    intro w hw
    simp only [sides, Finset.mem_filter, Finset.mem_univ, true_and]
    have : ⟪y a, y w⟫_ℝ = 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      exacts [h.1, h.2.2, o, o']
    exact ⟨(ne_of_orth hy this).symm, symm0 this⟩
  have hc : ({u, b, z, z'} : Finset Y).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_eq_three.2 ⟨b, z, z', z2.symm, z2'.symm, hne, rfl⟩]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(ne_of_orth hy h.2.1).symm, z1.symm, z1'.symm⟩
  have := Finset.card_le_card hs
  omega

/-- `isColouring_of` for a part `S` of the rays. -/
lemma isColouring_part {S c : Set Y} (hy : IsRays y) (hS : c ⊆ S)
    (h1 : ∀ a ∈ c, ∀ b ∈ c, a ≠ b → ⟪y a, y b⟫_ℝ ≠ 0) (h2 : ∀ t ∈ bases y, (∀ a ∈ t, a ∈ S) → ∃ a ∈ t, a ∈ c) :
    IsColouring y S c := by
  classical
  refine ⟨hS, h1, fun T hT hTS => ?_⟩
  have hinj : Function.Injective T := by
    intro i j e
    by_contra h
    exact ne_of_orth hy (hT i j h) e
  obtain ⟨a, ha, hac⟩ := h2 (Finset.univ.image T) ⟨by
    rw [Finset.card_image_of_injective _ hinj]; simp, by
    intro a ha b hb hab
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    exact hT i j fun e => hab (by rw [e])⟩ (by
    intro a ha; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha; exact hTS i)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
  exact ⟨i, hac⟩

/-- **The step.**  At most 22 rays; every mate at `u` has at most three neighbours; on fewer rays no ray is
forced to one.  Then `u` is 0 in some colouring. -/
theorem step (h : Enumeration) (h5 : FivePairs) [Fintype Y] (hy : IsRays y) (hn : Fintype.card Y ≤ 22)
    (hd : ∀ a b, Mates y u a b → (sides y a).card ≤ 3)
    (hmin : ∀ (Z : Type) [Fintype Z] (z : Z → E) (w : Z), IsRays z → Fintype.card Z < Fintype.card Y →
      ¬AlwaysOne z w) : ∃ c, Col y c ∧ u ∉ c := by
  classical
  let e := Fintype.equivFin Y
  let W := {w // Rest y u w}
  let yW : W → E := fun w => y w.1
  have hyW : IsRays yW := ⟨fun w => hy.ne_zero _, fun a b hab r => hy.not_parallel _ _
    (fun e => hab (Subtype.ext e)) r⟩
  -- the mistakes
  let J := {q : Y × Y // Mates y u q.1 q.2 ∧ e q.1 < e q.2 ∧ (∃ w : W, ⟪y q.1, y w.1⟫_ℝ = 0) ∧
    ∃ w : W, ⟪y q.2, y w.1⟫_ℝ = 0}
  let mt : J → Bool → Y := fun k b => bif b then k.1.2 else k.1.1
  have hmt : ∀ k b, Mates y u (mt k b) (mt k (!b)) := by
    intro k b; cases b; exacts [k.2.1, k.2.1.symm]
  have ex : ∀ (k : J) b, ∃ w : W, ⟪y (mt k b), y w.1⟫_ℝ = 0 := by
    intro k b; cases b; exacts [k.2.2.2.1, k.2.2.2.2]
  choose z hz using ex
  have mti : Function.Injective fun q : J × Bool => mt q.1 q.2 := by
    rintro ⟨k, b⟩ ⟨k', b'⟩ hq
    have hq : mt k b = mt k' b' := hq
    have h2 : mt k (!b) = mt k' (!b') := (hmt k b).unique hy (hq ▸ hmt k' b')
    have l := k.2.2.1; have l' := k'.2.2.1
    cases b <;> cases b' <;> simp only [mt, Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false] at hq h2
    · rw [show k = k' from Subtype.ext (Prod.ext hq h2)]
    · rw [hq, h2] at l; exact absurd l (lt_asymm l')
    · rw [hq, h2] at l; exact absurd l (lt_asymm l')
    · rw [show k = k' from Subtype.ext (Prod.ext h2 hq)]
  have zi : Function.Injective fun q : J × Bool => z q.1 q.2 := by
    rintro ⟨k, b⟩ ⟨k', b'⟩ hq
    have hq : z k b = z k' b' := hq
    by_contra hne
    have hm : mt k b ≠ mt k' b' := fun e => hne (mti e)
    exact (z k b).2.1 (perp_eq hy hm (symm0 (hz k b)) (by rw [hq]; exact symm0 (hz k' b'))
      (symm0 (hmt k b).1) (symm0 (hmt k' b').1))
  have count : Fintype.card W + 2 * Fintype.card J ≤ 21 := by
    have c1 : (insert u (Finset.univ.image fun q : J × Bool => mt q.1 q.2)).card = Fintype.card J * 2 + 1 := by
      rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ mti, Finset.card_univ, Fintype.card_prod,
        Fintype.card_bool]
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      rintro ⟨k, b⟩ e; exact ne_of_orth hy (hmt k b).1 e
    have c2 : Fintype.card W = (Finset.univ.filter fun w => Rest y u w).card := Fintype.card_subtype _
    have c3 : ((Finset.univ.filter fun w => Rest y u w) ∪
        insert u (Finset.univ.image fun q : J × Bool => mt q.1 q.2)).card ≤ Fintype.card Y := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint, c1, ← c2] at c3
    · omega
    · rw [Finset.disjoint_left]
      intro w hw hw'
      have hw : Rest y u w := by simpa using hw
      rcases Finset.mem_insert.1 hw' with rfl | hw'
      · exact hw.1 rfl
      · obtain ⟨⟨k, b⟩, -, rfl⟩ := Finset.mem_image.1 hw'
        exact hw.2 _ (hmt k b)
  have cW : Fintype.card W < Fintype.card Y := Fintype.card_subtype_lt (x := u) fun h => h.1 rfl
  obtain ⟨c, ⟨c1, c2⟩, c3⟩ := avoid h h5 (y := yW) (u := y u) (z := z) (m := fun k b => y (mt k b)) hyW
    (hy.ne_zero u) (fun w r => hy.not_parallel _ _ w.2.1.symm r) zi (fun k b => hy.ne_zero _)
    (fun k b => (hmt k b).1) (fun k => (hmt k false).2.2) hz count (by
      intro w
      have := hmin W yW w hyW cW
      simp only [AlwaysOne, not_forall] at this
      obtain ⟨c, hc, hw⟩ := this
      exact ⟨c, ⟨hc.not_orth, fun t ht => IsColouring.hits hc ht⟩, hw⟩)
  -- extend
  let F : Y → Prop := fun a => ∀ w ∈ c, ⟪y a, y w.1⟫_ℝ ≠ 0
  refine ⟨{a | (∃ h : Rest y u a, (⟨a, h⟩ : W) ∈ c) ∨ ∃ b, Mates y u a b ∧ F a ∧ (e a < e b ∨ ¬F b)}, ⟨?_, ?_⟩, ?_⟩
  · rintro a (⟨ha, hac⟩ | ⟨b, hab, fa, la⟩) a' (⟨ha', hac'⟩ | ⟨b', hab', fa', la'⟩) hne
    · exact c1 _ hac _ hac' fun e => hne (congrArg Subtype.val e)
    · exact fun h0 => fa' _ hac (symm0 h0)
    · exact fa _ hac'
    · intro h0
      have hm : Mates y u a a' := ⟨hab.1, hab'.1, h0⟩
      obtain rfl := hab.unique hy hm
      obtain rfl := hab'.unique hy hm.symm
      rcases la with la | la
      · rcases la' with la' | la'
        · exact absurd la (lt_asymm la')
        · exact la' fa
      · exact la fa'
  · intro t ht
    by_cases hut : u ∈ t
    · -- a base through `u`
      obtain ⟨a, b, hab, hat, hbt⟩ : ∃ a b, Mates y u a b ∧ a ∈ t ∧ b ∈ t := by
        obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.1 ht.1
        have o := ht.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hut o ⊢
        rcases hut with rfl | rfl | rfl
        · exact ⟨q, r, ⟨o _ (by simp) _ (by simp) hpq.symm, o _ (by simp) _ (by simp) hpr.symm,
            o _ (by simp) _ (by simp) hqr⟩, by simp, by simp⟩
        · exact ⟨p, r, ⟨o _ (by simp) _ (by simp) hpq, o _ (by simp) _ (by simp) hqr.symm,
            o _ (by simp) _ (by simp) hpr⟩, by simp, by simp⟩
        · exact ⟨p, q, ⟨o _ (by simp) _ (by simp) hpr, o _ (by simp) _ (by simp) hqr,
            o _ (by simp) _ (by simp) hpq⟩, by simp, by simp⟩
      wlog hlt : e a < e b generalizing a b
      · have hne : e a ≠ e b := fun h => ne_of_orth hy hab.2.2 (e.injective h)
        exact this b a hab.symm hbt hat (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
      by_cases fa : F a
      · exact ⟨a, hat, Or.inr ⟨b, hab, fa, Or.inl hlt⟩⟩
      by_cases fb : F b
      · exact ⟨b, hbt, Or.inr ⟨a, hab.symm, fb, Or.inr fa⟩⟩
      exfalso
      simp only [F, not_forall, not_not] at fa fb
      obtain ⟨w, hw, ow⟩ := fa
      obtain ⟨w', hw', ow'⟩ := fb
      let k : J := ⟨(a, b), hab, hlt, ⟨w, ow⟩, ⟨w', ow'⟩⟩
      have out : ∀ (w : W) {a b}, Mates y u a b → w.1 ≠ b := fun w a b hm e => w.2.2 a (e ▸ hm.symm)
      have k0 : z k false = w := Subtype.ext (one_extra hy hab (hd _ _ hab) (z k false).2.1 (out _ hab)
        w.2.1 (out _ hab) (hz k false) ow)
      have k1 : z k true = w' := Subtype.ext (one_extra hy hab.symm (hd _ _ hab.symm) (z k true).2.1
        (out _ hab.symm) w'.2.1 (out _ hab.symm) (hz k true) ow')
      exact c3 k ⟨k0 ▸ hw, k1 ▸ hw'⟩
    · -- a base without `u` has no mate
      have hr : ∀ a ∈ t, Rest y u a := by
        intro a hat
        refine ⟨fun e => hut (e ▸ hat), fun b hab => ?_⟩
        obtain ⟨p, q, hpq, hpt, hqt, hpa, hqa⟩ : ∃ p q, p ≠ q ∧ p ∈ t ∧ q ∈ t ∧ p ≠ a ∧ q ≠ a := by
          have : 1 < (t.erase a).card := by rw [Finset.card_erase_of_mem hat, ht.1]; norm_num
          obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 this
          exact ⟨p, q, hpq, Finset.mem_of_mem_erase hp, Finset.mem_of_mem_erase hq, Finset.ne_of_mem_erase hp,
            Finset.ne_of_mem_erase hq⟩
        have oap := ht.2 _ hat _ hpt hpa.symm
        have oaq := ht.2 _ hat _ hqt hqa.symm
        have opq := ht.2 _ hpt _ hqt hpq
        have pu : p ≠ u := fun e => hut (e ▸ hpt)
        have qu : q ≠ u := fun e => hut (e ▸ hqt)
        have hne := ne_of_orth hy hab.2.2
        have pb : p ≠ b := by
          rintro rfl
          exact qu (perp_eq hy hne (symm0 oaq) (symm0 opq) (symm0 hab.1) (symm0 hab.2.1))
        have qb : q ≠ b := by
          rintro rfl
          exact pu (perp_eq hy hne (symm0 oap) opq (symm0 hab.1) (symm0 hab.2.1))
        exact hpq (one_extra hy hab (hd _ _ hab) pu pb qu qb oap oaq)
      obtain ⟨a, ha, hac⟩ := c2 (t.subtype (Rest y u)) ⟨by
        rw [Finset.card_subtype, Finset.filter_true_of_mem hr, ht.1], fun a ha b hb hab =>
          ht.2 _ (Finset.mem_subtype.1 ha) _ (Finset.mem_subtype.1 hb) fun e => hab (Subtype.ext e)⟩
      exact ⟨a.1, Finset.mem_subtype.1 ha, Or.inl ⟨a.2, hac⟩⟩
  · rintro (⟨hr, -⟩ | ⟨b, hab, -⟩)
    · exact hr.1 rfl
    · exact ne_of_orth hy hab.1 rfl

/-- **The induction.**  If on fewer than `N ≤ 23` rays the mates of a forced one have at most three neighbours,
a forced one needs `N` rays. -/
theorem oneNeeds_of (h : Enumeration) (h5 : FivePairs) {N : ℕ} (hN : N ≤ 23)
    (hd : ∀ (Y : Type) [Fintype Y] (y : Y → E) (u : Y), IsRays y → AlwaysOne y u → Fintype.card Y < N →
      ∀ a b, Mates y u a b → (sides y a).card ≤ 3) : OneNeeds N := by
  suffices H : ∀ (n : ℕ) (Y : Type) [Fintype Y] (y : Y → E) (u : Y), Fintype.card Y = n → IsRays y →
      AlwaysOne y u → N ≤ Fintype.card Y from fun Y _ y u hy hu => H _ Y y u rfl hy hu
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Y _ y u hc hy hu
    by_contra hlt
    push Not at hlt
    obtain ⟨c, ⟨c1, c2⟩, c3⟩ := step h h5 hy (by omega) (hd Y y u hy hu hlt) (u := u) fun Z _ z w hz hZ hw => by
      have := ih _ (by omega) Z z w rfl hz hw
      omega
    exact c3 (hu.no hy c1 c2)

end ForcedOne
